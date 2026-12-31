import ImplicitAtlas.Impl.Full.EQ.OpenOrientationIdentification.Lines
import ImplicitAtlas.Impl.Full.HA.LocalCross.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.SheafSection.Basic

/-!
Pardon, arXiv:1309.2370v6, A.6.2 and (A.6.7). A relative cycle on a chart pulls back along an
open embedding of regular loci, by excision in the interior and on the boundary. The chain
argument adapts XP.Completion.VirtualCycle.Boundary.Union.SideL to an arbitrary open
embedding.
-/

open CategoryTheory TopologicalSpace Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.HA.SmallChains ImplicitAtlas.Full.HA.PointHomology
open ImplicitAtlas.Full.HA.Impl.LocalExcision
open ImplicitAtlas.Full.GA.Impl.ReliefStalk hiding Rel
open ImplicitAtlas.Full.GA.Impl.ReliefStalk renaming Rel → RelC
open ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.Frame
open ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.SheafCross
open ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.SheafSection
open ImplicitAtlas.Full.GA.UniversalIdent (heq_eqToHom)
open ImplicitAtlas.Full.EQ.OpenOrientation (ChartPair)

noncomputable section

namespace ImplicitAtlas.Impl.Full.EQ.OpenOrientationIdentification

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 4096

/-! ### Transport of degrees -/

section Degrees

variable {R : Type} [CommRing R]

theorem isClassOf_heq {P : ChainComplex (ModuleCat.{0} R) ℕ} {n m : ℕ} (h : n = m)
    {b : P.X n} {b' : P.X m} (hb : HEq b b') {v : P.homology n} {v' : P.homology m}
    (hv : HEq v v') (hc : GA.IsClassOf P n b v) : GA.IsClassOf P m b' v' := by
  subst h
  obtain rfl := eq_of_heq hb
  obtain rfl := eq_of_heq hv
  exact hc

theorem map_f_heq {P Q : ChainComplex (ModuleCat.{0} R) ℕ} (φ : P ⟶ Q) {n m : ℕ} (h : n = m)
    {b : P.X n} {b' : P.X m} (hb : HEq b b') : HEq (φ.f n b) (φ.f m b') := by
  subst h
  obtain rfl := eq_of_heq hb
  rfl

end Degrees

/-! ### One point -/

theorem point_repr {U Z : Type} [TopologicalSpace U] [TopologicalSpace Z] [T2Space Z]
    (f : C(U, Z)) (hf : IsOpenEmbedding f) (u : U) (z : Z) (hz : f u = z) (n : ℕ)
    (b' : singularChain ℤ U n) (b : singularChain ℤ Z n)
    (hb' : RelC ℤ ({u}ᶜ : Set U) n b') (hb : RelC ℤ ({z}ᶜ : Set Z) n b)
    (he : cl ℤ ({z}ᶜ : Set Z) n (push ℤ n f b') = cl ℤ ({z}ᶜ : Set Z) n b)
    {k : ℕ} (hk : k = n) (v : HA.pointH ℤ u k) (w : HA.pointH ℤ z n)
    (hw : ∀ hm : Set.MapsTo f {u}ᶜ {z}ᶜ, HEq (HA.pointMap ℤ u z k f hm v) w)
    (hc : GA.IsClassOf (HA.singularPair ℤ ({z}ᶜ : Set Z)) n (pr ℤ ({z}ᶜ : Set Z) n b) w)
    (q : (HA.singularPair ℤ ({u}ᶜ : Set U)).X k)
    (hq : HEq (pr ℤ ({u}ᶜ : Set U) n b') q) :
    GA.IsClassOf (HA.singularPair ℤ ({u}ᶜ : Set U)) k q v := by
  subst hk
  obtain rfl := eq_of_heq hq
  subst hz
  have mf : Set.MapsTo f {u}ᶜ {f u}ᶜ := fun a ha e => ha (hf.injective e)
  have hw' := eq_of_heq (hw mf)
  have hc2 := (isClassOf_pr (R := ℤ) _ _ _ _).1 hc
  refine (isClassOf_pr _ _ _ _).2 ⟨hb', ?_⟩
  have hbij := HA.Impl.LocalCross.pointMap_bijective (R := ℤ) f hf u (f u) rfl k mf
  refine hbij.1 (hw'.trans (hc2.2.trans ?_))
  have h4 := pm_cl (R := ℤ) f mf hb'
  exact he.symm.trans h4.2.symm

/-! ### Excision of relative cycles -/

section Excision

variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] {ι κ : Type} [DecidableEq ι]
  [DecidableEq κ] {d m : ℤ} {A : GA.Atlas X ι d} {I : Finset ι} {B : GA.Atlas Y κ m}
  {J : Finset κ} (g : C(A.Regular I, B.Regular J)) (hg : IsOpenEmbedding g)
  (hbd : ∀ y : A.Regular I, y.val ∈ A.charts.bd I ↔ (g y).val ∈ B.charts.bd J)

/-- The map of boundary subsets. -/
def gbd : C(↥(bdSet A I), ↥(bdSet B J)) :=
  ⟨fun y => ⟨g y.1, (hbd y.1).1 y.2⟩, (g.continuous.comp continuous_subtype_val).subtype_mk _⟩

include hg hbd in
theorem excise_chains (n : ℕ) (hn0 : n = 0 → IsEmpty ↥(bdSet B J))
    (K : KSet (A.Regular I))
    (a : singularChain ℤ ↥(bdSet B J) (n - 1)) (b : singularChain ℤ (B.Regular J) n)
    (ha : RelC ℤ (bdSetIncl B J ⁻¹' (g '' K.1))ᶜ (n - 1) a)
    (hb : (HA.singularPair ℤ (g '' K.1)ᶜ).d n (n - 1) (pr ℤ (g '' K.1)ᶜ n b) =
      -((HA.pairMap ℤ (bdSetIncl B J ⁻¹' (g '' K.1))ᶜ (g '' K.1)ᶜ (bdSetIncl B J)
        (fun _ hy => hy)).f (n - 1) (pr ℤ _ (n - 1) a))) :
    ∃ (a' : singularChain ℤ ↥(bdSet A I) (n - 1)) (b' : singularChain ℤ (A.Regular I) n),
      RelC ℤ (reliefBdSet A I K)ᶜ (n - 1) a' ∧
      (HA.singularPair ℤ K.1ᶜ).d n (n - 1) (pr ℤ K.1ᶜ n b') =
        -((HA.pairMap ℤ (reliefBdSet A I K)ᶜ K.1ᶜ (bdSetIncl A I)
          (fun _ hy => hy)).f (n - 1) (pr ℤ _ (n - 1) a')) ∧
      (∀ y ∈ K.1, y.val ∉ A.charts.bd I →
        RelC ℤ ({y}ᶜ : Set (A.Regular I)) n b' ∧
        RelC ℤ ({g y}ᶜ : Set (B.Regular J)) n b ∧
        cl ℤ ({g y}ᶜ : Set (B.Regular J)) n (push ℤ n g b') =
          cl ℤ ({g y}ᶜ : Set (B.Regular J)) n b) ∧
      (∀ x : ↥(bdSet A I), x.1 ∈ K.1 →
        RelC ℤ ({gbd g hbd x}ᶜ : Set ↥(bdSet B J)) (n - 1) a ∧
        cl ℤ ({gbd g hbd x}ᶜ : Set ↥(bdSet B J)) (n - 1) (push ℤ (n - 1) (gbd g hbd) a') =
          cl ℤ ({gbd g hbd x}ᶜ : Set ↥(bdSet B J)) (n - 1) a) := by
  have hC : IsCompact (g '' K.1) := K.2.image g.continuous
  have hT : IsOpen (Set.range g) := hg.isOpen_range
  have hCT : g '' K.1 ⊆ Set.range g := Set.image_subset_range _ _
  let h := (embHomeo _ hg.toIsEmbedding)
  let φ : C(↥(Set.range g), A.Regular I) := ⟨h.symm, h.symm.continuous⟩
  have hgφ : ∀ t, g (φ t) = t.1 := fun t => congrArg Subtype.val (h.apply_symm_apply t)
  have hgc : g.comp φ = incl (Set.range g) := ContinuousMap.ext hgφ
  have hφC : ∀ t, t.1 ∉ g '' K.1 → φ t ∉ K.1 := fun t ht hc => ht ⟨φ t, hc, hgφ t⟩
  have mφ : Set.MapsTo φ (incl (Set.range g) ⁻¹' (g '' K.1)ᶜ) K.1ᶜ := fun t ht => hφC t ht
  cases n with
  | zero =>
    haveI : IsEmpty ↥(bdSet B J) := hn0 rfl
    obtain ⟨bT, hbT, hpt⟩ := excision_lift (R := ℤ) _ hT _ hC hCT 0 b (rel_zero _ _)
    refine ⟨0, push ℤ 0 φ bT, rel_zero _ _, ?_, ?_, ?_⟩
    · rw [HomologicalComplex.shape _ 0 (0 - 1) (by simp), map_zero]
      erw [map_zero, neg_zero]
      rfl
    · intro y hy _
      obtain ⟨p1, _, p3⟩ := hpt (g y) ⟨y, hy, rfl⟩
      refine ⟨rel_zero _ _, p1, ?_⟩
      rw [← push_comp, hgc]
      exact p3
    · intro x _
      exact (IsEmpty.false (gbd g hbd x)).elim
  | succ k =>
    let j := bdSetIncl B J
    let jT : C(↥(j ⁻¹' Set.range g), ↥(Set.range g)) :=
      ⟨fun v => ⟨j v.1, v.2⟩,
        Continuous.subtype_mk (j.continuous.comp continuous_subtype_val) _⟩
    have hb' : bd ℤ k b + push ℤ k j a ∈ supp ℤ (g '' K.1)ᶜ k := by
      rw [← pr_eq_zero, map_add]
      have e1 : (HA.singularPair ℤ (g '' K.1)ᶜ).d (k+1) k (pr ℤ (g '' K.1)ᶜ (k+1) b) =
          pr ℤ (g '' K.1)ᶜ k (bd ℤ k b) := proj_d ℤ _ k b
      have e2 : (HA.pairMap ℤ (j ⁻¹' (g '' K.1))ᶜ (g '' K.1)ᶜ j (fun _ hy => hy)).f k
          (pr ℤ _ k a) = pr ℤ (g '' K.1)ᶜ k (push ℤ k j a) :=
        ImplicitAtlas.Full.GA.Impl.ReliefStalk.pairMap_pr ℤ _ _ j _ k a
      rw [← e1, ← e2]
      exact add_eq_zero_iff_eq_neg.2 hb
    obtain ⟨aT, bT, haT, hcone, hpint, hpbd⟩ := cone_excision (R := ℤ) j _ hT _ hC hCT jT
      (fun _ => rfl) k a b ha hb'
    let ψ : C(↥(j ⁻¹' Set.range g), ↥(bdSet A I)) :=
      ⟨fun t => ⟨φ (jT t), (hbd _).2 (by rw [hgφ]; exact t.1.2)⟩,
        continuous_induced_rng.2 (φ.continuous.comp jT.continuous)⟩
    have mψ : Set.MapsTo ψ (incl (j ⁻¹' Set.range g) ⁻¹' (j ⁻¹' (g '' K.1))ᶜ)
        (reliefBdSet A I K)ᶜ := fun t ht => hφC (jT t) ht
    have hψ : (bdSetIncl A I).comp ψ = φ.comp jT := rfl
    have hψg : (gbd g hbd).comp ψ = incl (j ⁻¹' Set.range g) :=
      ContinuousMap.ext fun t => Subtype.ext (hgφ (jT t))
    have htot : bd ℤ k (push ℤ (k+1) φ bT) +
        push ℤ k (bdSetIncl A I) (push ℤ k ψ aT) ∈ supp ℤ K.1ᶜ k := by
      rw [push_bd, ← push_comp, hψ, push_comp, ← map_add]
      exact push_supp φ mφ hcone
    have ha' : RelC ℤ (reliefBdSet A I K)ᶜ k (push ℤ k ψ aT) := (pm_cl (R := ℤ) ψ mψ haT).1
    refine ⟨push ℤ k ψ aT, push ℤ (k+1) φ bT, ha', ?_, ?_, ?_⟩
    · have e1 : (HA.singularPair ℤ K.1ᶜ).d (k+1) k (pr ℤ K.1ᶜ (k+1) (push ℤ (k+1) φ bT)) =
          pr ℤ K.1ᶜ k (bd ℤ k (push ℤ (k+1) φ bT)) := proj_d ℤ _ k _
      have e2 : (HA.pairMap ℤ (reliefBdSet A I K)ᶜ K.1ᶜ
          (bdSetIncl A I) (fun _ hy => hy)).f k (pr ℤ _ k (push ℤ k ψ aT)) =
          pr ℤ K.1ᶜ k (push ℤ k (bdSetIncl A I) (push ℤ k ψ aT)) :=
        ImplicitAtlas.Full.GA.Impl.ReliefStalk.pairMap_pr ℤ _ _ _ _ k _
      refine e1.trans (Eq.trans ?_ (congrArg Neg.neg e2).symm)
      rw [← add_eq_zero_iff_eq_neg, ← map_add, pr_eq_zero]
      exact htot
    · intro y hy hyb
      have hp : g y ∉ Set.range j := by
        rintro ⟨w, hw⟩
        refine hyb ((hbd y).2 ?_)
        rw [← hw]
        exact w.2
      obtain ⟨p1, _, p3, _⟩ := hpint (g y) ⟨y, hy, rfl⟩ hp
      refine ⟨?_, p1, ?_⟩
      · rw [rel_succ]
        have h1 : push ℤ k (bdSetIncl A I) (push ℤ k ψ aT) ∈
            supp ℤ ({y}ᶜ : Set (A.Regular I)) k := by
          have h0 := push_supp (R := ℤ) (bdSetIncl A I)
            (A := Set.univ) (B := {y}ᶜ) (fun w _ hw => hyb (by
              have e : w.1 = y := hw
              rw [← e]
              exact w.2)) (supp_univ_mem k (push ℤ k ψ aT))
          exact h0
        have h2 : bd ℤ k (push ℤ (k+1) φ bT) +
            push ℤ k (bdSetIncl A I) (push ℤ k ψ aT) ∈
              supp ℤ ({y}ᶜ : Set (A.Regular I)) k :=
          ImplicitAtlas.Full.GA.Impl.ReliefStalk.supp_mono
            (Set.compl_subset_compl.2 (Set.singleton_subset_iff.2 hy)) k htot
        have h3 := sub_mem h2 h1
        rwa [add_sub_cancel_right] at h3
      · rw [← push_comp, hgc]
        exact p3
    · intro x hx
      have hjx : j (gbd g hbd x) ∈ g '' K.1 := ⟨x.1, hx, rfl⟩
      obtain ⟨p1, _, p3⟩ := hpbd (gbd g hbd x) hjx
      refine ⟨p1, ?_⟩
      erw [← push_comp, hψg]
      exact p3

include hg hbd in
/-- A relative cycle of the target chart pulls back to the source chart. -/
theorem excise_cycle (β : C(GA.BoundaryRegular A I, GA.BoundaryRegular B J))
    (hβ : IsOpenEmbedding β) (hβg : ∀ z, (β z).val = g z.val)
    (hn : GA.regDim A I = GA.regDim B J)
    (K : KSet (B.Regular J)) (K' : KSet (A.Regular I)) (hKK : g '' K'.1 ⊆ K.1)
    (c : ReliefCycle B J ℤ K) :
    ∃ c' : ReliefCycle A I ℤ K', ∀ (y : A.Regular I) (hy : y ∈ K'.1)
      (v : GA.chartLine A I y ℤ) (w : GA.chartLine B J (g y) ℤ),
      (⟨g, β⟩ : ChartPair A I B J).At y (g y) v w →
      c.Represents (g y) (hKK ⟨y, hy, rfl⟩) w → c'.Represents y hy v := by
  obtain ⟨a, ha⟩ := pr_surj (R := ℤ) (reliefBdSet B J K)ᶜ (regDim B J - 1) c.bdChain
  obtain ⟨b, hb⟩ := pr_surj (R := ℤ) K.1ᶜ (regDim B J) c.chain
  have mbd : Set.MapsTo (ContinuousMap.id ↥(bdSet B J)) (reliefBdSet B J K)ᶜ
      (bdSetIncl B J ⁻¹' (g '' K'.1))ᶜ := fun w hw h => hw (hKK h)
  have mch : Set.MapsTo (ContinuousMap.id (B.Regular J)) K.1ᶜ (g '' K'.1)ᶜ :=
    fun w hw h => hw (hKK h)
  have ha0 : RelC ℤ (reliefBdSet B J K)ᶜ (regDim B J - 1) a := by
    unfold ImplicitAtlas.Full.GA.Impl.ReliefStalk.Rel
    rw [ha]
    exact c.bd_closed
  have ha1 : RelC ℤ (bdSetIncl B J ⁻¹' (g '' K'.1))ᶜ (regDim B J - 1) a :=
    rel_mono (Set.compl_subset_compl.2 (Set.preimage_mono hKK)) ha0
  have hb1 : (HA.singularPair ℤ (g '' K'.1)ᶜ).d (regDim B J) (regDim B J - 1)
        (pr ℤ (g '' K'.1)ᶜ (regDim B J) b) =
      -((HA.pairMap ℤ (bdSetIncl B J ⁻¹' (g '' K'.1))ᶜ (g '' K'.1)ᶜ (bdSetIncl B J)
        (fun _ hy => hy)).f (regDim B J - 1) (pr ℤ _ (regDim B J - 1) a)) := by
    have sq : HA.pairMap ℤ (reliefBdSet B J K)ᶜ K.1ᶜ (bdSetIncl B J) (fun _ hy => hy) ≫
          HA.pairMap ℤ K.1ᶜ (g '' K'.1)ᶜ (ContinuousMap.id _) mch =
        HA.pairMap ℤ (reliefBdSet B J K)ᶜ (bdSetIncl B J ⁻¹' (g '' K'.1))ᶜ
          (ContinuousMap.id _) mbd ≫
        HA.pairMap ℤ (bdSetIncl B J ⁻¹' (g '' K'.1))ᶜ (g '' K'.1)ᶜ (bdSetIncl B J)
          (fun _ hy => hy) := by
      rw [HA.pairMap_comp, HA.pairMap_comp]
      rfl
    have sq' := ConcreteCategory.congr_hom
      (congrArg (fun f => f.f (regDim B J - 1)) sq) c.bdChain
    simp only [HomologicalComplex.comp_f, ConcreteCategory.comp_apply] at sq'
    have eb : (HA.pairMap ℤ K.1ᶜ (g '' K'.1)ᶜ (ContinuousMap.id _) mch).f (regDim B J) c.chain =
        pr ℤ (g '' K'.1)ᶜ (regDim B J) b := by
      rw [← hb]
      refine (ImplicitAtlas.Full.GA.Impl.ReliefStalk.pairMap_pr ℤ _ _ _ _ _ b).trans ?_
      rw [push_id]
    have ea : (HA.pairMap ℤ (reliefBdSet B J K)ᶜ (bdSetIncl B J ⁻¹' (g '' K'.1))ᶜ
          (ContinuousMap.id _) mbd).f (regDim B J - 1) c.bdChain =
        pr ℤ _ (regDim B J - 1) a := by
      rw [← ha]
      refine (ImplicitAtlas.Full.GA.Impl.ReliefStalk.pairMap_pr ℤ _ _ _ _ _ a).trans ?_
      rw [push_id]
    rw [← eb, ← ea]
    refine (chain_map_d _ _ _ _).trans ?_
    refine (congrArg _ c.boundary_eq).trans ?_
    exact (map_neg _ _).trans (congrArg Neg.neg sq')
  have hn0 : regDim B J = 0 → IsEmpty ↥(bdSet B J) := by
    intro h0
    refine ⟨fun w => ?_⟩
    have h1 := (B.regular_dimension J w.1.val w.1.property).2 w.2
    unfold regDim at h0
    omega
  obtain ⟨a', b', ha', hb', hint, hbdry⟩ :=
    excise_chains g hg hbd (regDim B J) hn0 K' a b ha1 hb1
  have mk : ∀ (n : ℕ) (p : (HA.singularPair ℤ (reliefBdSet A I K')ᶜ).X (n - 1))
      (q : (HA.singularPair ℤ K'.1ᶜ).X n),
      (HA.singularPair ℤ (reliefBdSet A I K')ᶜ).d (n - 1)
        ((ComplexShape.down ℕ).next (n - 1)) p = 0 →
      (HA.singularPair ℤ K'.1ᶜ).d n (n - 1) q =
        -((HA.pairMap ℤ (reliefBdSet A I K')ᶜ K'.1ᶜ (bdSetIncl A I)
          (fun _ hy => hy)).f (n - 1) p) →
      regDim A I = n → ∃ c' : ReliefCycle A I ℤ K', HEq p c'.bdChain ∧ HEq q c'.chain := by
    intro n p q h1 h2 e
    subst e
    exact ⟨⟨p, q, h1, h2⟩, HEq.rfl, HEq.rfl⟩
  obtain ⟨c', hc1, hc2⟩ := mk (regDim B J) (pr ℤ _ (regDim B J - 1) a')
    (pr ℤ _ (regDim B J) b') ha' hb' hn
  refine ⟨c', ?_⟩
  intro y hy v w hat hc
  unfold ReliefCycle.Represents at hc ⊢
  by_cases hyb : y.val ∈ A.charts.bd I
  · have hyb' : (g y).val ∈ B.charts.bd J := (hbd y).1 hyb
    rw [dif_pos hyb'] at hc
    rw [dif_pos hyb]
    let x : ↥(bdSet A I) := ⟨y, hyb⟩
    obtain ⟨p1, p3⟩ := hbdry x hy
    have mid' : Set.MapsTo (bdSetIdent A I) (reliefBdSet A I K')ᶜ
        ({(⟨y, hyb⟩ : BoundaryRegular A I)}ᶜ) := mapsTo_bd_singleton y hyb hy
    have mid : Set.MapsTo (bdSetIdent B J) ({gbd g hbd x}ᶜ)
        ({(⟨g y, hyb'⟩ : BoundaryRegular B J)}ᶜ) :=
      fun w hw e => hw (Subtype.ext (congrArg (fun u : BoundaryRegular B J => u.1) e))
    have hrel : RelC ℤ ({(⟨y, hyb⟩ : BoundaryRegular A I)}ᶜ) (regDim B J - 1)
        (push ℤ (regDim B J - 1) (bdSetIdent A I) a') := (pm_cl (R := ℤ) _ mid' ha').1
    have h5 := pm_cl (R := ℤ) (bdSetIdent B J) mid p1
    have mg : Set.MapsTo (gbd g hbd) (reliefBdSet A I K')ᶜ ({gbd g hbd x}ᶜ) := by
      intro w hw e
      have e1 : w.1 = y := hg.injective (congrArg (fun u : ↥(bdSet B J) => u.1) e)
      exact hw (show w.1 ∈ K'.1 by rw [e1]; exact hy)
    have h6 : RelC ℤ ({gbd g hbd x}ᶜ) (regDim B J - 1)
        (push ℤ (regDim B J - 1) (gbd g hbd) a') := (pm_cl (R := ℤ) _ mg ha').1
    have h7 := pm_cl (R := ℤ) (bdSetIdent B J) mid h6
    have hcond : (ContinuousMap.comp (bdSetIdent B J) (gbd g hbd)) =
        β.comp (bdSetIdent A I) :=
      ContinuousMap.ext fun u => Subtype.ext (hβg ⟨u.1, u.2⟩).symm
    have he : cl ℤ ({(⟨g y, hyb'⟩ : BoundaryRegular B J)}ᶜ) (regDim B J - 1)
          (push ℤ (regDim B J - 1) β (push ℤ (regDim B J - 1) (bdSetIdent A I) a')) =
        cl ℤ ({(⟨g y, hyb'⟩ : BoundaryRegular B J)}ᶜ) (regDim B J - 1)
          (push ℤ (regDim B J - 1) (bdSetIdent B J) a) := by
      rw [← push_comp, ← hcond, push_comp, ← h7.2, p3, h5.2]
    have e0 : c.pointBdChain (g y) hyb' (hKK ⟨y, hy, rfl⟩) =
        pr ℤ ({(⟨g y, hyb'⟩ : BoundaryRegular B J)}ᶜ) (regDim B J - 1)
          (push ℤ (regDim B J - 1) (bdSetIdent B J) a) := by
      unfold ReliefCycle.pointBdChain
      rw [← ha]
      exact ImplicitAtlas.Full.GA.Impl.ReliefStalk.pairMap_pr ℤ _ _ _ _ _ a
    rw [e0] at hc
    have e' : HEq (pr ℤ ({(⟨y, hyb⟩ : BoundaryRegular A I)}ᶜ) (regDim B J - 1)
        (push ℤ (regDim B J - 1) (bdSetIdent A I) a')) (c'.pointBdChain y hyb hy) := by
      have e1 := ImplicitAtlas.Full.GA.Impl.ReliefStalk.pairMap_pr ℤ _ _ (bdSetIdent A I) mid'
        (regDim B J - 1) a'
      refine HEq.trans (heq_of_eq e1.symm) ?_
      exact map_f_heq _ (by rw [hn]) hc1
    have hz : β ⟨y, hyb⟩ = ⟨g y, hyb'⟩ := Subtype.ext (hβg ⟨y, hyb⟩)
    exact point_repr β hβ ⟨y, hyb⟩ ⟨g y, hyb'⟩ hz (regDim B J - 1) _ _ hrel
      ((pm_cl (R := ℤ) (bdSetIdent B J) mid p1).1) he (by rw [hn]) _ _
      (fun hm => (hat.2.2 hyb).2 hm) hc _ e'
  · have hyb' : (g y).val ∉ B.charts.bd J := mt (hbd y).2 hyb
    rw [dif_neg hyb'] at hc
    rw [dif_neg hyb]
    obtain ⟨p0, p1, p3⟩ := hint y hy hyb
    have e' : HEq (pr ℤ ({y}ᶜ : Set (A.Regular I)) (regDim B J) b') (c'.pointChain y hy) := by
      have e1 := ImplicitAtlas.Full.GA.Impl.ReliefStalk.pairMap_pr ℤ _ _ (ContinuousMap.id _)
        (mapsTo_compl_singleton y hy) (regDim B J) b'
      rw [push_id] at e1
      refine HEq.trans (heq_of_eq e1.symm) ?_
      exact map_f_heq _ hn.symm hc2
    have e0 : c.pointChain (g y) (hKK ⟨y, hy, rfl⟩) =
        pr ℤ ({g y}ᶜ : Set (B.Regular J)) (regDim B J) b := by
      unfold ReliefCycle.pointChain
      rw [← hb]
      refine (ImplicitAtlas.Full.GA.Impl.ReliefStalk.pairMap_pr ℤ _ _ _ _ _ b).trans ?_
      rw [push_id]
    rw [e0] at hc
    exact point_repr g hg y (g y) rfl (regDim B J) _ _ p0 p1 p3 hn _ _
      (fun hm => (hat.2.1 hyb).2 hm) hc _ e'

end Excision

/-! ### The chart pair of the restriction -/

section Pair

variable {X X₀ : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace X₀]
  [CompactSpace X₀] [T2Space X₀] {ι ι₀ : Type} [DecidableEq ι] [DecidableEq ι₀] {d d₀ : ℤ}
  {M : GA.Atlas X ι d} {N : GA.Atlas X₀ ι₀ d₀} {r : ι₀ ≃ ι} {j : X₀ → X}
  {V : ∀ I, Set (M.charts.space I)} (H : GA.OpenRestriction M r N.toPre j V) (hd : d₀ = d)

/-- The pair of chart maps of the restriction. -/
def pairOf (I : Finset ι₀) : ChartPair N I M (I.image r) := ⟨chi H I, beta H I⟩

theorem at_chartEq (I : Finset ι₀) (y : N.Regular I) (v : GA.chartLine N I y ℤ) :
    (pairOf H I).At y (chi H I y) v (chartEq H hd I y v) := by
  refine ⟨rfl, fun h => ?_, fun h => ?_⟩
  · refine ⟨mt (chi_bd H I y).2 h, fun hm => ?_⟩
    exact (chartEq_heq_int H hd I y h v).symm.trans (heq_eqToHom _ _).symm
  · refine ⟨(chi_bd H I y).1 h, fun hm => ?_⟩
    exact (chartEq_heq_bd H hd I y h v).symm.trans (heq_eqToHom _ _).symm

end Pair

end ImplicitAtlas.Impl.Full.EQ.OpenOrientationIdentification
end
