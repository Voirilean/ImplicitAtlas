import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional.ShrinkFrames.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.SheafSection.Basic

/-!
# The sheaf condition for the frames of a shrunken atlas

Relative cycles of the shrunken chart are pushed forward along the open embedding of regular
loci; relative cycles of the original chart are excised into its open image.
-/

open CategoryTheory TopologicalSpace Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.VA ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.HA.SmallChains ImplicitAtlas.Full.HA.PointHomology
open ImplicitAtlas.Full.HA.Impl.LocalExcision
open ImplicitAtlas.Full.GA.Impl.ReliefStalk hiding Rel
open ImplicitAtlas.Full.GA.Impl.ReliefStalk renaming Rel → RelC
open ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.Frame
open ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.SheafCross
open ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.SheafSection

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional.Shr

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {ι : Type} [DecidableEq ι]
  {d : ℤ} {A : GA.Atlas X ι d} {Sh : GA.Shrinking A} {hv : GA.ShrinkValid Sh}
  {R : Type} [CommRing R] {I : Finset ι}

/-- The inclusion of the boundary of the shrunken regular locus. -/
def gbd (I : Finset ι) : C(↥(bdSet (A.shrink Sh hv) I), ↥(bdSet A I)) :=
  ⟨fun y => ⟨g I y.1, y.2⟩, ((g I).continuous.comp continuous_subtype_val).subtype_mk _⟩

/-! ## Push-forward of relative cycles -/

/-- The image of a compact set of the shrunken regular locus. -/
def imK (K : KSet ((A.shrink Sh hv).Regular I)) : KSet (A.Regular I) :=
  ⟨g I '' K.1, K.2.image (g I).continuous⟩

theorem mapsTo_imK (K : KSet ((A.shrink Sh hv).Regular I)) :
    Set.MapsTo (g (hv := hv) I) K.1ᶜ (imK K).1ᶜ := by
  rintro y hy ⟨z, hz, e⟩
  exact hy (g_injective I e ▸ hz)

theorem mapsTo_imK_bd (K : KSet ((A.shrink Sh hv).Regular I)) :
    Set.MapsTo (gbd (hv := hv) I) (reliefBdSet (A.shrink Sh hv) I K)ᶜ
      (reliefBdSet A I (imK K))ᶜ := by
  intro y hy h
  obtain ⟨z, hz, e⟩ := h
  have e' : z = y.1 := g_injective I e
  exact hy (show y.1 ∈ K.1 from e' ▸ hz)

/-- The push-forward of a relative cycle of the shrunken chart. -/
def pushCycle {K : KSet ((A.shrink Sh hv).Regular I)} (c : ReliefCycle (A.shrink Sh hv) I R K) :
    ReliefCycle A I R (imK K) where
  bdChain := (HA.pairMap R (reliefBdSet (A.shrink Sh hv) I K)ᶜ (reliefBdSet A I (imK K))ᶜ
    (gbd I) (mapsTo_imK_bd K)).f (regDim A I - 1) c.bdChain
  chain := (HA.pairMap R K.1ᶜ (imK K).1ᶜ (g I) (mapsTo_imK K)).f (regDim A I) c.chain
  bd_closed := by
    refine (chain_map_d _ _ _ _).trans ?_
    exact (congrArg _ c.bd_closed).trans (map_zero _)
  boundary_eq := by
    have sq : HA.pairMap R (reliefBdSet (A.shrink Sh hv) I K)ᶜ (reliefBdSet A I (imK K))ᶜ
          (gbd I) (mapsTo_imK_bd K) ≫
        HA.pairMap R (reliefBdSet A I (imK K))ᶜ (imK K).1ᶜ (bdSetIncl A I) (fun _ hy => hy) =
        HA.pairMap R (reliefBdSet (A.shrink Sh hv) I K)ᶜ K.1ᶜ (bdSetIncl (A.shrink Sh hv) I)
          (fun _ hy => hy) ≫
        HA.pairMap R K.1ᶜ (imK K).1ᶜ (g I) (mapsTo_imK K) := by
      rw [HA.pairMap_comp, HA.pairMap_comp]
      rfl
    have sq' := ConcreteCategory.congr_hom
      (congrArg (fun f => f.f (regDim A I - 1)) sq) c.bdChain
    simp only [HomologicalComplex.comp_f, ConcreteCategory.comp_apply] at sq'
    refine (chain_map_d _ _ _ _).trans ?_
    refine (congrArg _ c.boundary_eq).trans ?_
    refine (map_neg _ _).trans ?_
    exact congrArg Neg.neg sq'.symm

theorem pointChain_pushCycle {K : KSet ((A.shrink Sh hv).Regular I)}
    (c : ReliefCycle (A.shrink Sh hv) I R K) (y : (A.shrink Sh hv).Regular I) (hy : y ∈ K.1)
    (hy' : g I y ∈ (imK K).1) :
    (pushCycle c).pointChain (g I y) hy' =
      (HA.pairMap R ({y}ᶜ : Set ((A.shrink Sh hv).Regular I)) ({g I y}ᶜ : Set (A.Regular I))
        (g I) (g_mapsTo I y)).f (regDim A I) (c.pointChain y hy) := by
  have sq : HA.pairMap R K.1ᶜ (imK K).1ᶜ (g I) (mapsTo_imK K) ≫
      HA.pairMap R (imK K).1ᶜ ({g I y}ᶜ : Set (A.Regular I)) (ContinuousMap.id _)
        (mapsTo_compl_singleton (g I y) hy') =
      HA.pairMap R K.1ᶜ ({y}ᶜ : Set ((A.shrink Sh hv).Regular I)) (ContinuousMap.id _)
        (mapsTo_compl_singleton y hy) ≫
      HA.pairMap R ({y}ᶜ : Set ((A.shrink Sh hv).Regular I)) ({g I y}ᶜ : Set (A.Regular I))
        (g I) (g_mapsTo I y) := by
    rw [HA.pairMap_comp, HA.pairMap_comp]
    rfl
  have sq' := ConcreteCategory.congr_hom (congrArg (fun f => f.f (regDim A I)) sq) c.chain
  simp only [HomologicalComplex.comp_f, ConcreteCategory.comp_apply] at sq'
  exact sq'

theorem pointBdChain_pushCycle {K : KSet ((A.shrink Sh hv).Regular I)}
    (c : ReliefCycle (A.shrink Sh hv) I R K) (y : (A.shrink Sh hv).Regular I)
    (hb : y.val ∈ (A.shrink Sh hv).charts.bd I) (hy : y ∈ K.1) (hy' : g I y ∈ (imK K).1) :
    (pushCycle c).pointBdChain (g I y) hb hy' =
      (HA.pairMap R ({(⟨y, hb⟩ : BoundaryRegular (A.shrink Sh hv) I)}ᶜ)
        ({(⟨g I y, hb⟩ : BoundaryRegular A I)}ᶜ)
        (boundaryRegularMap (A.shrink Sh hv) A I (g I) (g_bd I)) (gb_mapsTo I y hb)).f
        (regDim A I - 1) (c.pointBdChain y hb hy) := by
  have sq : HA.pairMap R (reliefBdSet (A.shrink Sh hv) I K)ᶜ (reliefBdSet A I (imK K))ᶜ
        (gbd I) (mapsTo_imK_bd K) ≫
      HA.pairMap R (reliefBdSet A I (imK K))ᶜ ({(⟨g I y, hb⟩ : BoundaryRegular A I)}ᶜ)
        (bdSetIdent A I) (mapsTo_bd_singleton (g I y) hb hy') =
      HA.pairMap R (reliefBdSet (A.shrink Sh hv) I K)ᶜ
        ({(⟨y, hb⟩ : BoundaryRegular (A.shrink Sh hv) I)}ᶜ) (bdSetIdent (A.shrink Sh hv) I)
        (mapsTo_bd_singleton y hb hy) ≫
      HA.pairMap R ({(⟨y, hb⟩ : BoundaryRegular (A.shrink Sh hv) I)}ᶜ)
        ({(⟨g I y, hb⟩ : BoundaryRegular A I)}ᶜ)
        (boundaryRegularMap (A.shrink Sh hv) A I (g I) (g_bd I)) (gb_mapsTo I y hb) := by
    rw [HA.pairMap_comp, HA.pairMap_comp]
    rfl
  have sq' := ConcreteCategory.congr_hom
    (congrArg (fun f => f.f (regDim A I - 1)) sq) c.bdChain
  simp only [HomologicalComplex.comp_f, ConcreteCategory.comp_apply] at sq'
  exact sq'

theorem represents_pushCycle {K : KSet ((A.shrink Sh hv).Regular I)}
    (c : ReliefCycle (A.shrink Sh hv) I R K) (y : (A.shrink Sh hv).Regular I) (hy : y ∈ K.1)
    (v : chartLine (A.shrink Sh hv) I y R) (hc : c.Represents y hy v) :
    (pushCycle c).Represents (g I y) ⟨y, hy, rfl⟩ (kappa R I y v) := by
  unfold ReliefCycle.Represents at hc ⊢
  by_cases hb : y.val ∈ (A.shrink Sh hv).charts.bd I
  · have hb' : (g (hv := hv) I y).val ∈ A.charts.bd I := hb
    rw [dif_pos hb] at hc
    rw [dif_pos hb', pointBdChain_pushCycle c y hb hy, kappa_of_bd I y hb v, eqToHom_cancel]
    exact isClassOf_map R _ _ hc
  · have hb' : (g (hv := hv) I y).val ∉ A.charts.bd I := hb
    rw [dif_neg hb] at hc
    rw [dif_neg hb', pointChain_pushCycle c y hy, kappa_of_not_bd I y hb v, eqToHom_cancel]
    exact isClassOf_map R _ _ hc

/-! ## Excision of relative cycles -/

theorem excise_chains (I : Finset ι) (n : ℕ) (hn0 : n = 0 → IsEmpty ↥(bdSet A I))
    (K : KSet ((A.shrink Sh hv).Regular I))
    (a : singularChain R ↥(bdSet A I) (n - 1)) (b : singularChain R (A.Regular I) n)
    (ha : RelC R (bdSetIncl A I ⁻¹' (g I '' K.1))ᶜ (n - 1) a)
    (hb : (HA.singularPair R (g I '' K.1)ᶜ).d n (n - 1) (pr R (g I '' K.1)ᶜ n b) =
      -((HA.pairMap R (bdSetIncl A I ⁻¹' (g I '' K.1))ᶜ (g I '' K.1)ᶜ (bdSetIncl A I)
        (fun _ hy => hy)).f (n - 1) (pr R _ (n - 1) a))) :
    ∃ (a' : singularChain R ↥(bdSet (A.shrink Sh hv) I) (n - 1))
      (b' : singularChain R ((A.shrink Sh hv).Regular I) n),
      RelC R (reliefBdSet (A.shrink Sh hv) I K)ᶜ (n - 1) a' ∧
      (HA.singularPair R K.1ᶜ).d n (n - 1) (pr R K.1ᶜ n b') =
        -((HA.pairMap R (reliefBdSet (A.shrink Sh hv) I K)ᶜ K.1ᶜ (bdSetIncl (A.shrink Sh hv) I)
          (fun _ hy => hy)).f (n - 1) (pr R _ (n - 1) a')) ∧
      (∀ y ∈ K.1, y.val ∉ (A.shrink Sh hv).charts.bd I →
        RelC R ({y}ᶜ : Set ((A.shrink Sh hv).Regular I)) n b' ∧
        RelC R ({g I y}ᶜ : Set (A.Regular I)) n b ∧
        cl R ({g I y}ᶜ : Set (A.Regular I)) n (push R n (g I) b') =
          cl R ({g I y}ᶜ : Set (A.Regular I)) n b) ∧
      (∀ x : ↥(bdSet (A.shrink Sh hv) I), x.1 ∈ K.1 →
        RelC R ({gbd I x}ᶜ : Set ↥(bdSet A I)) (n - 1) a ∧
        cl R ({gbd I x}ᶜ : Set ↥(bdSet A I)) (n - 1) (push R (n - 1) (gbd I) a') =
          cl R ({gbd I x}ᶜ : Set ↥(bdSet A I)) (n - 1) a) := by
  have hC : IsCompact (g (hv := hv) I '' K.1) := K.2.image (g I).continuous
  have hT : IsOpen (Set.range (g (hv := hv) I)) := (g_openEmbedding I).isOpen_range
  have hCT : g (hv := hv) I '' K.1 ⊆ Set.range (g (hv := hv) I) := Set.image_subset_range _ _
  let h := (embHomeo _ (g_openEmbedding (hv := hv) I).toIsEmbedding)
  let φ : C(↥(Set.range (g (hv := hv) I)), (A.shrink Sh hv).Regular I) :=
    ⟨h.symm, h.symm.continuous⟩
  have hgφ : ∀ t, g I (φ t) = t.1 := fun t => congrArg Subtype.val (h.apply_symm_apply t)
  have hgc : (g (hv := hv) I).comp φ = incl (Set.range (g (hv := hv) I)) :=
    ContinuousMap.ext hgφ
  have hφC : ∀ t, t.1 ∉ g I '' K.1 → φ t ∉ K.1 :=
    fun t ht hc => ht ⟨φ t, hc, hgφ t⟩
  have mφ : Set.MapsTo φ (incl (Set.range (g (hv := hv) I)) ⁻¹' (g I '' K.1)ᶜ) K.1ᶜ :=
    fun t ht => hφC t ht
  cases n with
  | zero =>
    haveI : IsEmpty ↥(bdSet A I) := hn0 rfl
    obtain ⟨bT, hbT, hpt⟩ := excision_lift (R := R) _ hT _ hC hCT 0 b (rel_zero _ _)
    refine ⟨0, push R 0 φ bT, rel_zero _ _, ?_, ?_, ?_⟩
    · rw [HomologicalComplex.shape _ 0 (0 - 1) (by simp), map_zero]
      erw [map_zero, neg_zero]
      rfl
    · intro y hy _
      obtain ⟨p1, _, p3⟩ := hpt (g I y) ⟨y, hy, rfl⟩
      refine ⟨rel_zero _ _, p1, ?_⟩
      rw [← push_comp, hgc]
      exact p3
    · intro x _
      exact (IsEmpty.false (gbd I x)).elim
  | succ k =>
    let j := bdSetIncl A I
    let jT : C(↥(j ⁻¹' Set.range (g (hv := hv) I)), ↥(Set.range (g (hv := hv) I))) :=
      ⟨fun v => ⟨j v.1, v.2⟩,
        Continuous.subtype_mk (j.continuous.comp continuous_subtype_val) _⟩
    have hb' : bd R k b + push R k j a ∈ supp R (g I '' K.1)ᶜ k := by
      rw [← pr_eq_zero, map_add]
      have e1 : (HA.singularPair R (g I '' K.1)ᶜ).d (k+1) k (pr R (g I '' K.1)ᶜ (k+1) b) =
          pr R (g I '' K.1)ᶜ k (bd R k b) := proj_d R _ k b
      have e2 : (HA.pairMap R (j ⁻¹' (g I '' K.1))ᶜ (g I '' K.1)ᶜ j (fun _ hy => hy)).f k
          (pr R _ k a) = pr R (g I '' K.1)ᶜ k (push R k j a) := ImplicitAtlas.Full.GA.Impl.ReliefStalk.pairMap_pr R _ _ j _ k a
      rw [← e1, ← e2]
      exact add_eq_zero_iff_eq_neg.2 hb
    obtain ⟨aT, bT, haT, hcone, hpint, hpbd⟩ := cone_excision (R := R) j _ hT _ hC hCT jT
      (fun _ => rfl) k a b ha hb'
    let ψ : C(↥(j ⁻¹' Set.range (g (hv := hv) I)), ↥(bdSet (A.shrink Sh hv) I)) :=
      ⟨fun t => ⟨φ (jT t), by
        show (g I (φ (jT t))).val ∈ A.charts.bd I
        rw [hgφ]
        exact t.1.2⟩, continuous_induced_rng.2 (φ.continuous.comp jT.continuous)⟩
    have mψ : Set.MapsTo ψ (incl (j ⁻¹' Set.range (g (hv := hv) I)) ⁻¹' (j ⁻¹' (g I '' K.1))ᶜ)
        (reliefBdSet (A.shrink Sh hv) I K)ᶜ :=
      fun t ht => hφC (jT t) ht
    have hψ : (bdSetIncl (A.shrink Sh hv) I).comp ψ = φ.comp jT := rfl
    have hψg : (gbd (hv := hv) I).comp ψ = incl (j ⁻¹' Set.range (g (hv := hv) I)) :=
      ContinuousMap.ext fun t => Subtype.ext (hgφ (jT t))
    have htot : bd R k (push R (k+1) φ bT) +
        push R k (bdSetIncl (A.shrink Sh hv) I) (push R k ψ aT) ∈ supp R K.1ᶜ k := by
      rw [push_bd, ← push_comp, hψ, push_comp, ← map_add]
      exact push_supp φ mφ hcone
    have ha' : RelC R (reliefBdSet (A.shrink Sh hv) I K)ᶜ k (push R k ψ aT) :=
      (pm_cl (R := R) ψ mψ haT).1
    refine ⟨push R k ψ aT, push R (k+1) φ bT, ha', ?_, ?_, ?_⟩
    · have e1 : (HA.singularPair R K.1ᶜ).d (k+1) k (pr R K.1ᶜ (k+1) (push R (k+1) φ bT)) =
          pr R K.1ᶜ k (bd R k (push R (k+1) φ bT)) := proj_d R _ k _
      have e2 : (HA.pairMap R (reliefBdSet (A.shrink Sh hv) I K)ᶜ K.1ᶜ
          (bdSetIncl (A.shrink Sh hv) I) (fun _ hy => hy)).f k (pr R _ k (push R k ψ aT)) =
          pr R K.1ᶜ k (push R k (bdSetIncl (A.shrink Sh hv) I) (push R k ψ aT)) :=
        ImplicitAtlas.Full.GA.Impl.ReliefStalk.pairMap_pr R _ _ _ _ k _
      refine e1.trans (Eq.trans ?_ (congrArg Neg.neg e2).symm)
      rw [← add_eq_zero_iff_eq_neg, ← map_add, pr_eq_zero]
      exact htot
    · intro y hy hyb
      have hp : g I y ∉ Set.range j := by
        rintro ⟨w, hw⟩
        apply hyb
        show (g (hv := hv) I y).val ∈ A.charts.bd I
        rw [← hw]
        exact w.2
      obtain ⟨p1, _, p3, _⟩ := hpint (g I y) ⟨y, hy, rfl⟩ hp
      refine ⟨?_, p1, ?_⟩
      · rw [rel_succ]
        have h1 : push R k (bdSetIncl (A.shrink Sh hv) I) (push R k ψ aT) ∈
            supp R ({y}ᶜ : Set ((A.shrink Sh hv).Regular I)) k := by
          have h0 := push_supp (R := R) (bdSetIncl (A.shrink Sh hv) I)
            (A := Set.univ) (B := {y}ᶜ) (fun w _ hw => hyb (by
              have e : w.1 = y := hw
              rw [← e]
              exact w.2)) (supp_univ_mem k (push R k ψ aT))
          exact h0
        have h2 : bd R k (push R (k+1) φ bT) +
            push R k (bdSetIncl (A.shrink Sh hv) I) (push R k ψ aT) ∈
              supp R ({y}ᶜ : Set ((A.shrink Sh hv).Regular I)) k :=
          ImplicitAtlas.Full.GA.Impl.ReliefStalk.supp_mono
            (Set.compl_subset_compl.2 (Set.singleton_subset_iff.2 hy)) k htot
        have h3 := sub_mem h2 h1
        rwa [add_sub_cancel_right] at h3
      · rw [← push_comp, hgc]
        exact p3
    · intro x hx
      have hjx : j (gbd I x) ∈ g (hv := hv) I '' K.1 := ⟨x.1, hx, rfl⟩
      obtain ⟨p1, _, p3⟩ := hpbd (gbd I x) hjx
      refine ⟨p1, ?_⟩
      erw [← push_comp, hψg]
      exact p3

theorem excise_cycle (K : KSet (A.Regular I)) (K' : KSet ((A.shrink Sh hv).Regular I))
    (hKK : g I '' K'.1 ⊆ K.1) (c : ReliefCycle A I R K) :
    ∃ c' : ReliefCycle (A.shrink Sh hv) I R K',
      ∀ (y : (A.shrink Sh hv).Regular I) (hy : y ∈ K'.1)
        (v : chartLine (A.shrink Sh hv) I y R),
        c.Represents (g I y) (hKK ⟨y, hy, rfl⟩) (kappa R I y v) → c'.Represents y hy v := by
  obtain ⟨a, ha⟩ := pr_surj (R := R) (reliefBdSet A I K)ᶜ (regDim A I - 1) c.bdChain
  obtain ⟨b, hb⟩ := pr_surj (R := R) K.1ᶜ (regDim A I) c.chain
  have mbd : Set.MapsTo (ContinuousMap.id ↥(bdSet A I)) (reliefBdSet A I K)ᶜ
      (bdSetIncl A I ⁻¹' (g I '' K'.1))ᶜ := fun w hw h => hw (hKK h)
  have mch : Set.MapsTo (ContinuousMap.id (A.Regular I)) K.1ᶜ (g (hv := hv) I '' K'.1)ᶜ :=
    fun w hw h => hw (hKK h)
  have ha0 : RelC R (reliefBdSet A I K)ᶜ (regDim A I - 1) a := by
    unfold ImplicitAtlas.Full.GA.Impl.ReliefStalk.Rel
    rw [ha]
    exact c.bd_closed
  have ha1 : RelC R (bdSetIncl A I ⁻¹' (g I '' K'.1))ᶜ (regDim A I - 1) a :=
    rel_mono (Set.compl_subset_compl.2 (Set.preimage_mono hKK)) ha0
  have hb1 : (HA.singularPair R (g (hv := hv) I '' K'.1)ᶜ).d (regDim A I) (regDim A I - 1)
        (pr R (g I '' K'.1)ᶜ (regDim A I) b) =
      -((HA.pairMap R (bdSetIncl A I ⁻¹' (g I '' K'.1))ᶜ (g I '' K'.1)ᶜ (bdSetIncl A I)
        (fun _ hy => hy)).f (regDim A I - 1) (pr R _ (regDim A I - 1) a)) := by
    have sq : HA.pairMap R (reliefBdSet A I K)ᶜ K.1ᶜ (bdSetIncl A I) (fun _ hy => hy) ≫
          HA.pairMap R K.1ᶜ (g I '' K'.1)ᶜ (ContinuousMap.id _) mch =
        HA.pairMap R (reliefBdSet A I K)ᶜ (bdSetIncl A I ⁻¹' (g I '' K'.1))ᶜ
          (ContinuousMap.id _) mbd ≫
        HA.pairMap R (bdSetIncl A I ⁻¹' (g I '' K'.1))ᶜ (g I '' K'.1)ᶜ (bdSetIncl A I)
          (fun _ hy => hy) := by
      rw [HA.pairMap_comp, HA.pairMap_comp]
      rfl
    have sq' := ConcreteCategory.congr_hom
      (congrArg (fun f => f.f (regDim A I - 1)) sq) c.bdChain
    simp only [HomologicalComplex.comp_f, ConcreteCategory.comp_apply] at sq'
    have eb : (HA.pairMap R K.1ᶜ (g I '' K'.1)ᶜ (ContinuousMap.id _) mch).f (regDim A I) c.chain =
        pr R (g I '' K'.1)ᶜ (regDim A I) b := by
      rw [← hb]
      refine (ImplicitAtlas.Full.GA.Impl.ReliefStalk.pairMap_pr R _ _ _ _ _ b).trans ?_
      rw [push_id]
    have ea : (HA.pairMap R (reliefBdSet A I K)ᶜ (bdSetIncl A I ⁻¹' (g I '' K'.1))ᶜ
          (ContinuousMap.id _) mbd).f (regDim A I - 1) c.bdChain =
        pr R _ (regDim A I - 1) a := by
      rw [← ha]
      refine (ImplicitAtlas.Full.GA.Impl.ReliefStalk.pairMap_pr R _ _ _ _ _ a).trans ?_
      rw [push_id]
    rw [← eb, ← ea]
    refine (chain_map_d _ _ _ _).trans ?_
    refine (congrArg _ c.boundary_eq).trans ?_
    exact (map_neg _ _).trans (congrArg Neg.neg sq')
  have hn0 : regDim A I = 0 → IsEmpty ↥(bdSet A I) := by
    intro h0
    refine ⟨fun w => ?_⟩
    have h1 := (A.regular_dimension I w.1.val w.1.property).2 w.2
    unfold regDim at h0
    omega
  obtain ⟨a', b', ha', hb', hint, hbdry⟩ :=
    excise_chains (hv := hv) I (regDim A I) hn0 K' a b ha1 hb1
  refine ⟨⟨pr R _ (regDim A I - 1) a', pr R _ (regDim A I) b', ha', hb'⟩, ?_⟩
  intro y hy v hc
  unfold ReliefCycle.Represents at hc ⊢
  by_cases hyb : y.val ∈ (A.shrink Sh hv).charts.bd I
  · have hyb' : (g (hv := hv) I y).val ∈ A.charts.bd I := hyb
    rw [dif_pos hyb'] at hc
    rw [dif_pos hyb]
    rw [kappa_of_bd I y hyb v, eqToHom_cancel] at hc
    let x : ↥(bdSet (A.shrink Sh hv) I) := ⟨y, hyb⟩
    obtain ⟨p1, p3⟩ := hbdry x hy
    have mid' : Set.MapsTo (bdSetIdent (A.shrink Sh hv) I) (reliefBdSet (A.shrink Sh hv) I K')ᶜ
        ({(⟨y, hyb⟩ : BoundaryRegular (A.shrink Sh hv) I)}ᶜ) := mapsTo_bd_singleton y hyb hy
    have mid : Set.MapsTo (bdSetIdent A I) ({gbd (hv := hv) I x}ᶜ)
        ({(⟨g I y, hyb'⟩ : BoundaryRegular A I)}ᶜ) :=
      fun w hw e => hw (Subtype.ext (congrArg (fun u : BoundaryRegular A I => u.1) e))
    have e' : (⟨pr R _ (regDim A I - 1) a', pr R _ (regDim A I) b', ha', hb'⟩ :
          ReliefCycle (A.shrink Sh hv) I R K').pointBdChain y hyb hy =
        pr R _ (regDim A I - 1) (push R (regDim A I - 1) (bdSetIdent (A.shrink Sh hv) I) a') :=
      ImplicitAtlas.Full.GA.Impl.ReliefStalk.pairMap_pr R _ _ _ _ _ a'
    have hrel : RelC R ({(⟨y, hyb⟩ : BoundaryRegular (A.shrink Sh hv) I)}ᶜ) (regDim A I - 1)
        (push R (regDim A I - 1) (bdSetIdent (A.shrink Sh hv) I) a') :=
      (pm_cl (R := R) _ mid' ha').1
    have hcond : (ContinuousMap.comp (bdSetIdent A I) (gbd (hv := hv) I)) =
        (boundaryRegularMap (A.shrink Sh hv) A I (g I) (g_bd I)).comp
          (bdSetIdent (A.shrink Sh hv) I) := rfl
    have e0 : c.pointBdChain (g I y) hyb' (hKK ⟨y, hy, rfl⟩) =
        pr R ({(⟨g I y, hyb'⟩ : BoundaryRegular A I)}ᶜ) (regDim A I - 1)
          (push R (regDim A I - 1) (bdSetIdent A I) a) := by
      unfold ReliefCycle.pointBdChain
      rw [← ha]
      exact ImplicitAtlas.Full.GA.Impl.ReliefStalk.pairMap_pr R _ _ _ _ _ a
    rw [e0] at hc
    have hc2 := (isClassOf_pr (R := R) _ _ _ _).1 hc
    rw [e']
    refine (isClassOf_pr _ _ _ _).2 ⟨hrel, ?_⟩
    have hbij := HA.Impl.LocalCross.pointMap_bijective (R := R) _ (gb_openEmbedding (hv := hv) I)
      (⟨y, hyb⟩ : BoundaryRegular (A.shrink Sh hv) I) (⟨g I y, hyb⟩ : BoundaryRegular A I) rfl
      (regDim A I - 1) (gb_mapsTo I y hyb)
    refine hbij.1 (hc2.2.trans ?_)
    have h4 := pm_cl (R := R) (boundaryRegularMap (A.shrink Sh hv) A I (g I) (g_bd I))
      (gb_mapsTo I y hyb) hrel
    refine Eq.trans ?_ h4.2.symm
    have h5 := pm_cl (R := R) (bdSetIdent A I) mid p1
    have h6 : RelC R ({gbd (hv := hv) I x}ᶜ) (regDim A I - 1)
        (push R (regDim A I - 1) (gbd I) a') := by
      have mg : Set.MapsTo (gbd (hv := hv) I) (reliefBdSet (A.shrink Sh hv) I K')ᶜ
          ({gbd I x}ᶜ) := by
        intro w hw e
        have e1 : w.1 = y := g_injective I (congrArg (fun u : ↥(bdSet A I) => u.1) e)
        exact hw (show w.1 ∈ K'.1 by rw [e1]; exact hy)
      exact (pm_cl (R := R) _ mg ha').1
    have h7 := pm_cl (R := R) (bdSetIdent A I) mid h6
    rw [← push_comp, ← hcond, push_comp, ← h7.2, p3, h5.2]
  · have hyb' : (g (hv := hv) I y).val ∉ A.charts.bd I := hyb
    rw [dif_neg hyb'] at hc
    rw [dif_neg hyb]
    rw [kappa_of_not_bd I y hyb v, eqToHom_cancel] at hc
    obtain ⟨p0, p1, p3⟩ := hint y hy hyb
    have e' : (⟨pr R _ (regDim A I - 1) a', pr R _ (regDim A I) b', ha', hb'⟩ :
          ReliefCycle (A.shrink Sh hv) I R K').pointChain y hy =
        pr R _ (regDim A I) b' := by
      refine (ImplicitAtlas.Full.GA.Impl.ReliefStalk.pairMap_pr R _ _ _ _ _ b').trans ?_
      rw [push_id]
    have e0 : c.pointChain (g I y) (hKK ⟨y, hy, rfl⟩) =
        pr R ({g I y}ᶜ : Set (A.Regular I)) (regDim A I) b := by
      unfold ReliefCycle.pointChain
      rw [← hb]
      refine (ImplicitAtlas.Full.GA.Impl.ReliefStalk.pairMap_pr R _ _ _ _ _ b).trans ?_
      rw [push_id]
    rw [e0] at hc
    have hc2 := (isClassOf_pr (R := R) _ _ _ _).1 hc
    rw [e']
    refine (isClassOf_pr _ _ _ _).2 ⟨p0, ?_⟩
    have hbij := HA.Impl.LocalCross.pointMap_bijective (R := R) _ (g_openEmbedding (hv := hv) I)
      y (g I y) rfl (regDim A I) (g_mapsTo I y)
    refine hbij.1 (hc2.2.trans ?_)
    have h4 := pm_cl (R := R) (g I) (g_mapsTo (hv := hv) I y) p0
    exact p3.symm.trans h4.2.symm

/-! ## The sheaf condition -/

/-- The inclusion of regular zero sets. -/
def zmap (I : Finset ι) (z : RegularZero (A.shrink Sh hv) I) : RegularZero A I :=
  ⟨z.base, g I z.chart, down I z.base z.chart z.foot⟩

theorem rz_ext (z w : RegularZero A I) (h1 : z.base = w.base) (h2 : z.chart = w.chart) :
    z = w := by
  cases z
  cases w
  cases h1
  cases h2
  rfl

theorem rz_ext' (z w : RegularZero (A.shrink Sh hv) I) (h1 : z.base = w.base)
    (h2 : z.chart = w.chart) : z = w := by
  cases z
  cases w
  cases h1
  cases h2
  rfl

theorem zmap_injective : Function.Injective (zmap (hv := hv) I) := by
  intro z w h
  refine rz_ext' z w ?_ (g_injective I ?_)
  · exact congrArg (fun u : RegularZero A I => u.base) h
  · exact congrArg (fun u : RegularZero A I => u.chart) h

theorem zmap_continuous : Continuous (zmap (hv := hv) I) := by
  apply continuous_induced_rng.2
  have h := RegularZero.continuous_toProd (A.shrink Sh hv) I
  exact (continuous_fst.comp h).prod_mk ((g I).continuous.comp (continuous_snd.comp h))

/-- A regular zero of the chart lying in the image of the shrunken regular locus. -/
def zinv (z : RegularZero A I)
    (hz : z.chart ∈ Set.range (g (hv := hv) I)) : RegularZero (A.shrink Sh hv) I :=
  ⟨z.base, (embHomeo _ (g_openEmbedding (hv := hv) I).toIsEmbedding).symm ⟨z.chart, hz⟩, by
    refine foot_of_shrink ∅ I _ ((A.shrink Sh hv).base z.base) ?_
    have e : g I ((embHomeo _ (g_openEmbedding (hv := hv) I).toIsEmbedding).symm ⟨z.chart, hz⟩) =
        z.chart := congrArg Subtype.val
      ((embHomeo _ (g_openEmbedding (hv := hv) I).toIsEmbedding).apply_symm_apply _)
    have e' := congrArg Subtype.val e
    change GA.Foot A.transitions ∅ I
      (g I ((embHomeo _ (g_openEmbedding (hv := hv) I).toIsEmbedding).symm ⟨z.chart, hz⟩)).val
      (A.base z.base)
    rw [e']
    exact z.foot⟩

theorem g_zinv (z : RegularZero A I) (hz : z.chart ∈ Set.range (g (hv := hv) I)) :
    g I (zinv z hz).chart = z.chart :=
  congrArg Subtype.val ((embHomeo _ (g_openEmbedding (hv := hv) I).toIsEmbedding).apply_symm_apply _)

theorem zmap_zinv (z : RegularZero A I) (hz : z.chart ∈ Set.range (g (hv := hv) I)) :
    zmap I (zinv z hz) = z :=
  rz_ext _ _ rfl (g_zinv z hz)

theorem zmap_isOpenMap : IsOpenMap (zmap (hv := hv) I) := by
  intro U hU
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
  have hm : IsOpenMap (Prod.map (id : X → X) (g (hv := hv) I)) :=
    IsOpenMap.id.prodMap (g_openEmbedding (hv := hv) I).isOpenMap
  have key : zmap (hv := hv) I '' ((fun z : RegularZero (A.shrink Sh hv) I =>
        (z.base, z.chart)) ⁻¹' V) =
      (fun z : RegularZero A I => (z.base, z.chart)) ⁻¹' (Prod.map id (g (hv := hv) I) '' V) := by
    ext z
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨_, hu, rfl⟩
    · rintro ⟨⟨x, c⟩, hxc, e⟩
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      have hz : z.chart ∈ Set.range (g (hv := hv) I) := ⟨c, e2⟩
      refine ⟨zinv z hz, ?_, zmap_zinv z hz⟩
      have hc : (zinv z hz).chart = c :=
        g_injective I ((g_zinv z hz).trans e2.symm)
      show ((zinv z hz).base, (zinv z hz).chart) ∈ V
      rw [hc]
      change (z.base, c) ∈ V
      rw [← e1]
      exact hxc
  rw [key]
  exact (hm V hV).preimage (RegularZero.continuous_toProd A I)

theorem represents_congr {K : KSet (A.Regular I)} (c : ReliefCycle A I R K) {y y' : A.Regular I}
    (h : y = y') (hy : y ∈ K.1) (hy' : y' ∈ K.1) (v : chartLine A I y R)
    (hc : c.Represents y hy v) :
    c.Represents y' hy' ((eqToHom (chartLine_congr A I h)).hom v) := by
  subst h
  exact hc

theorem sheaf_shrink {O : OrientationSystem X R} (e : ChartIdentification A R O)
    (he : SheafIdentification A R O e) :
    SheafIdentification (A.shrink Sh hv) R O (frames hv e) := by
  intro I S hS
  let S1 : Set (RegularZero A I) := zmap (hv := hv) I '' S
  have hS1 : IsOpen S1 := zmap_isOpenMap S hS
  have hr : ∀ z : S1, z.1.chart ∈ Set.range (g (hv := hv) I) := by
    rintro ⟨_, u, _, rfl⟩
    exact ⟨u.chart, rfl⟩
  have hmem : ∀ z : S1, zinv (hv := hv) z.1 (hr z) ∈ S := by
    intro z
    obtain ⟨u, hu, hue⟩ := z.2
    have h1 : zinv (hv := hv) z.1 (hr z) = u :=
      zmap_injective ((zmap_zinv z.1 (hr z)).trans hue.symm)
    rw [h1]
    exact hu
  have hcont : Continuous (fun z : S1 => zinv (hv := hv) z.1 (hr z)) := by
    apply continuous_induced_rng.2
    have h := (RegularZero.continuous_toProd A I).comp (continuous_subtype_val (p := (· ∈ S1)))
    refine (continuous_fst.comp h).prod_mk ?_
    exact (embHomeo _ (g_openEmbedding (hv := hv) I).toIsEmbedding).symm.continuous.comp
      (Continuous.subtype_mk (continuous_snd.comp h) _)
  let ψ : C(S1, S) := ⟨fun z => ⟨zinv z.1 (hr z), hmem z⟩, hcont.subtype_mk _⟩
  let φ : C(S, S1) := ⟨fun z => ⟨zmap I z.1, ⟨z.1, z.2, rfl⟩⟩,
    (zmap_continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hψφ : ∀ z : S, ψ (φ z) = z := fun z =>
    Subtype.ext (zmap_injective (zmap_zinv _ (hr (φ z))))
  obtain ⟨h1, h2⟩ := he I S1 hS1
  refine ⟨?_, ?_⟩
  · intro s hs
    have hs' : IsPulledBackSection O (fun z : S1 => z.1.base) (fun z => s (ψ z)) :=
      IsPulledBackSection.comap O hs ψ ψ.continuous
    have hreg := h1 _ hs'
    intro z0
    obtain ⟨K, hK, H⟩ := hreg (φ z0)
    obtain ⟨K', hK'c, hK'y, hK'V⟩ := exists_compact_nhd_in (A.shrink Sh hv) I z0.1.chart
      (g I ⁻¹' interior K.1) (isOpen_interior.preimage (g I).continuous) hK
    refine ⟨⟨K', hK'c⟩, hK'y, fun w => ?_⟩
    obtain ⟨c, hc⟩ := H w
    have hKK : g (hv := hv) I '' K' ⊆ K.1 := by
      rintro _ ⟨x, hx, rfl⟩
      exact interior_subset (s := K.1) (hK'V hx)
    obtain ⟨c', hc'⟩ := excise_cycle (hv := hv) K ⟨K', hK'c⟩ hKK c
    refine ⟨c', fun z hz => hc' z.1.chart hz _ ?_⟩
    rw [frames_apply]
    have hs_eq : (s (ψ (φ z)) : O.fiber z.1.base) = s z := by
      have aux : ∀ u : S, u = z → HEq (s u) (s z) := by
        rintro u rfl
        rfl
      exact eq_of_heq (aux _ (hψφ z))
    have h3 := hc (φ z) (hKK ⟨z.1.chart, hz, rfl⟩)
    rw [← hs_eq]
    exact h3
  · intro t ht
    have hgψ : ∀ x : S1, g I (ψ x).1.chart = x.1.chart := fun x => g_zinv x.1 (hr x)
    let t1 : ∀ x : S1, ObsLine A.lab I R →ₗ[R] chartLine A I x.1.chart R := fun x =>
      (eqToHom (chartLine_congr A I (hgψ x))).hom ∘ₗ
        (kappa R I (ψ x).1.chart).toLinearMap ∘ₗ t (ψ x)
    have ht1 : IsRegularSection A I R S1 t1 := by
      intro x0
      obtain ⟨K', hK', H⟩ := ht (ψ x0)
      have hmemK : x0.1.chart ∈ interior (imK K').1 := by
        rw [← hgψ x0]
        exact interior_maximal (Set.image_subset _ interior_subset)
          ((g_openEmbedding (hv := hv) I).isOpenMap _ isOpen_interior) ⟨_, hK', rfl⟩
      refine ⟨imK K', hmemK, fun w => ?_⟩
      obtain ⟨c', hc'⟩ := H w
      refine ⟨pushCycle c', fun x hx => ?_⟩
      have hx' : (ψ x).1.chart ∈ K'.1 := by
        obtain ⟨y, hy, ey⟩ := hx
        have : y = (ψ x).1.chart := g_injective I (ey.trans (hgψ x).symm)
        exact this ▸ hy
      exact represents_congr (pushCycle c') (hgψ x) ⟨_, hx', rfl⟩ hx _
        (represents_pushCycle c' _ hx' _ (hc' (ψ x) hx'))
    have h3 := IsPulledBackSection.comap O (h2 t1 ht1) φ φ.continuous
    have key : ∀ z : S, t1 (φ z) = (kappa R I z.1.chart).toLinearMap ∘ₗ t z := by
      intro z
      have aux : ∀ u : S, u = z → ∀ h : g (hv := hv) I u.1.chart = g I z.1.chart,
          (eqToHom (chartLine_congr A I h)).hom ∘ₗ (kappa R I u.1.chart).toLinearMap ∘ₗ t u =
            (kappa R I z.1.chart).toLinearMap ∘ₗ t z := by
        rintro u rfl h
        rfl
      exact aux (ψ (φ z)) (hψφ z) (hgψ (φ z))
    have this : (fun z : S => (frames hv e I z.1.base z.1.chart z.1.foot).symm (t z)) =
        fun z : S => (e I (φ z).1.base (φ z).1.chart (φ z).1.foot).symm (t1 (φ z)) := by
      funext z
      rw [key z]
      rfl
    rw [this]
    exact h3

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional.Shr
