import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Fibres
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.Frame.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.SheafLocal.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.Transfer.Basic

/-!
# The stalks of the glued orientation presheaf (Pardon, Def. 4.1.3, A.6)

The stalk of `gluedOpen` at `x` is the algebraic fibre `F.fibre x`.

* Injectivity is the local constancy of regular sections: in one chart `I` a section is near a
  point `y₀` over `x` a constant multiple of a local frame `τ`.
* Surjectivity needs a section near `x` with a prescribed value.  The frame `τ` is made
  equivariant near `y₀`: translating relief cycles by `g ∈ Γ I` shows that translates of regular
  sections are regular, so the translate of `τ` by a stabilizer element is a multiple of `τ`, and
  the multiple is `1` because stabilizers act trivially on the fibre at `y₀`.  The frame then
  descends to a family of fibre elements over a neighbourhood of `x`, which is regular in the chart
  `I`, and by ascent and descent along `I ⊆ I ∪ J ⊇ J` in every chart `J`.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite
open ImplicitAtlas.Full ImplicitAtlas.Full.GA
open ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence
open ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.Frame

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1600000

namespace ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.Stalk

variable {ι : Type} [DecidableEq ι] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {d : ℤ} (A : ImplicitAtlas.Full.GA.Atlas X ι d) (R : Type) [CommRing R]

/-! ## The group action on the regular locus and on relief cycles -/

theorem act_act_inv (I : Finset ι) (g : Gamma A.lab I) (y : A.Regular I) :
    A.regularAct I g (A.regularAct I g⁻¹ y) = y := by
  have h := regularAct_inv_cancel A I y g⁻¹
  rwa [inv_inv] at h

/-- The action of `g` on the regular locus, as a homeomorphism. -/
def regHomeo (I : Finset ι) (g : Gamma A.lab I) : A.Regular I ≃ₜ A.Regular I where
  toFun := regCont A I g
  invFun := regCont A I g⁻¹
  left_inv y := regularAct_inv_cancel A I y g
  right_inv y := act_act_inv A I g y
  continuous_toFun := (regCont A I g).continuous
  continuous_invFun := (regCont A I g⁻¹).continuous

/-- The action of `g` on the boundary subset of the regular locus. -/
def bdSetCont (I : Finset ι) (g : Gamma A.lab I) : C(↥(bdSet A I), ↥(bdSet A I)) :=
  ⟨fun y => ⟨A.regularAct I g y.1, A.charts.bd_act I g y.1.val y.2⟩,
    ((regCont A I g).continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- A compact set of the regular locus moved by `g`. -/
def moveK (I : Finset ι) (g : Gamma A.lab I) (K : KSet (A.Regular I)) : KSet (A.Regular I) :=
  ⟨regCont A I g '' K.1, K.2.image (regCont A I g).continuous⟩

theorem mapsTo_compl_image (I : Finset ι) (g : Gamma A.lab I) (K : Set (A.Regular I)) :
    Set.MapsTo (regCont A I g) Kᶜ (regCont A I g '' K)ᶜ := by
  intro y hy h
  obtain ⟨z, hz, e⟩ := h
  exact hy (regCont_injective A I g e ▸ hz)

theorem mapsTo_bd_compl_image (I : Finset ι) (g : Gamma A.lab I) (K : KSet (A.Regular I)) :
    Set.MapsTo (bdSetCont A I g) (reliefBdSet A I K)ᶜ (reliefBdSet A I (moveK A I g K))ᶜ := by
  intro y hy h
  obtain ⟨z, hz, e⟩ := h
  exact hy (show y.1 ∈ K.1 from regCont_injective A I g e ▸ hz)

/-- Push-forward of a relief cycle along `g`. -/
def reliefPush (I : Finset ι) (g : Gamma A.lab I) {K : KSet (A.Regular I)}
    (c : ReliefCycle A I R K) : ReliefCycle A I R (moveK A I g K) where
  bdChain := (ImplicitAtlas.Full.HA.pairMap R (reliefBdSet A I K)ᶜ
    (reliefBdSet A I (moveK A I g K))ᶜ (bdSetCont A I g)
    (mapsTo_bd_compl_image A I g K)).f (regDim A I - 1) c.bdChain
  chain := (ImplicitAtlas.Full.HA.pairMap R K.1ᶜ (moveK A I g K).1ᶜ (regCont A I g)
    (mapsTo_compl_image A I g K.1)).f (regDim A I) c.chain
  bd_closed := by
    rw [chain_map_d, c.bd_closed, map_zero]
  boundary_eq := by
    have sq : ImplicitAtlas.Full.HA.pairMap R (reliefBdSet A I K)ᶜ
          (reliefBdSet A I (moveK A I g K))ᶜ (bdSetCont A I g) (mapsTo_bd_compl_image A I g K) ≫
        ImplicitAtlas.Full.HA.pairMap R (reliefBdSet A I (moveK A I g K))ᶜ (moveK A I g K).1ᶜ
          (bdSetIncl A I) (fun _ hy => hy) =
        ImplicitAtlas.Full.HA.pairMap R (reliefBdSet A I K)ᶜ K.1ᶜ (bdSetIncl A I)
          (fun _ hy => hy) ≫
        ImplicitAtlas.Full.HA.pairMap R K.1ᶜ (moveK A I g K).1ᶜ (regCont A I g)
          (mapsTo_compl_image A I g K.1) := by
      rw [ImplicitAtlas.Full.HA.pairMap_comp, ImplicitAtlas.Full.HA.pairMap_comp]
      rfl
    have sq' := ConcreteCategory.congr_hom
      (congrArg (fun f => f.f (regDim A I - 1)) sq) c.bdChain
    simp only [HomologicalComplex.comp_f, ConcreteCategory.comp_apply] at sq'
    rw [chain_map_d, c.boundary_eq, map_neg]
    exact congrArg Neg.neg sq'.symm

theorem isClassOf_map {P Q : ChainComplex (ModuleCat.{0} R) ℕ} (φ : P ⟶ Q) (k : ℕ)
    {b : P.X k} {v : P.homology k} (h : IsClassOf P k b v) :
    IsClassOf Q k (φ.f k b) (HomologicalComplex.homologyMap φ k v) := by
  obtain ⟨hb, rfl⟩ := h
  have hs : Q.d k ((ComplexShape.down ℕ).next k) (φ.f k b) = 0 := by
    rw [chain_map_d, hb, map_zero]
  exact ⟨hs, ImplicitAtlas.Full.GA.Impl.ReliefStalk.chainClass_map P k φ b hb hs⟩

theorem mapsTo_compl_point (I : Finset ι) (g : Gamma A.lab I) (z : A.Regular I) :
    Set.MapsTo (regCont A I g) ({z}ᶜ : Set (A.Regular I))
      ({A.regularAct I g z}ᶜ : Set (A.Regular I)) := by
  intro y hy h
  exact hy (regCont_injective A I g (Set.mem_singleton_iff.mp h))

theorem mapsTo_compl_bdPoint (I : Finset ι) (g : Gamma A.lab I) (z : A.Regular I)
    (hb : z.val ∈ A.charts.bd I) (hb' : (A.regularAct I g z).val ∈ A.charts.bd I) :
    Set.MapsTo (bdCont A I g) ({⟨z, hb⟩}ᶜ : Set (BoundaryRegular A I))
      ({⟨A.regularAct I g z, hb'⟩}ᶜ : Set (BoundaryRegular A I)) := by
  intro y hy h
  exact hy (bdCont_injective A I g (Set.mem_singleton_iff.mp h))

/-- Two factorisations of one continuous map induce the same map on relative chains. -/
theorem pairMap_square {X1 X2 Y2 X3 : Type} [TopologicalSpace X1] [TopologicalSpace X2]
    [TopologicalSpace Y2] [TopologicalSpace X3] (S1 : Set X1) (S2 : Set X2) (T2 : Set Y2)
    (S3 : Set X3) (f : C(X1,X2)) (g : C(X2,X3)) (f' : C(X1,Y2)) (g' : C(Y2,X3))
    (hf : Set.MapsTo f S1 S2) (hg : Set.MapsTo g S2 S3) (hf' : Set.MapsTo f' S1 T2)
    (hg' : Set.MapsTo g' T2 S3) (e : g.comp f = g'.comp f') (k : ℕ)
    (b : (ImplicitAtlas.Full.HA.singularPair R S1).X k) :
    (ImplicitAtlas.Full.HA.pairMap R S2 S3 g hg).f k
        ((ImplicitAtlas.Full.HA.pairMap R S1 S2 f hf).f k b) =
      (ImplicitAtlas.Full.HA.pairMap R T2 S3 g' hg').f k
        ((ImplicitAtlas.Full.HA.pairMap R S1 T2 f' hf').f k b) := by
  have congr : ∀ (φ ψ : C(X1,X3)) (_ : φ = ψ) (hφ : Set.MapsTo φ S1 S3)
      (hψ : Set.MapsTo ψ S1 S3),
      ImplicitAtlas.Full.HA.pairMap R S1 S3 φ hφ =
        ImplicitAtlas.Full.HA.pairMap R S1 S3 ψ hψ := by
    rintro φ ψ rfl _ _
    rfl
  have h : ImplicitAtlas.Full.HA.pairMap R S1 S2 f hf ≫
        ImplicitAtlas.Full.HA.pairMap R S2 S3 g hg =
      ImplicitAtlas.Full.HA.pairMap R S1 T2 f' hf' ≫
        ImplicitAtlas.Full.HA.pairMap R T2 S3 g' hg' := by
    rw [ImplicitAtlas.Full.HA.pairMap_comp, ImplicitAtlas.Full.HA.pairMap_comp]
    exact congr _ _ e _ _
  have k' := ConcreteCategory.congr_hom (congrArg (fun φ => φ.f k) h) b
  simpa only [HomologicalComplex.comp_f, ConcreteCategory.comp_apply] using k'

theorem pointBdChain_push (I : Finset ι) (g : Gamma A.lab I) {K : KSet (A.Regular I)}
    (c : ReliefCycle A I R K) (z : A.Regular I) (hb : z.val ∈ A.charts.bd I) (hz : z ∈ K.1)
    (hb' : (A.regularAct I g z).val ∈ A.charts.bd I)
    (hz' : A.regularAct I g z ∈ (moveK A I g K).1) :
    (reliefPush A R I g c).pointBdChain (A.regularAct I g z) hb' hz' =
      (ImplicitAtlas.Full.HA.pairMap R ({⟨z, hb⟩} : Set (BoundaryRegular A I))ᶜ
        ({⟨A.regularAct I g z, hb'⟩} : Set (BoundaryRegular A I))ᶜ (bdCont A I g)
        (mapsTo_compl_bdPoint A I g z hb hb')).f (regDim A I - 1) (c.pointBdChain z hb hz) := by
  have e : (bdSetIdent A I).comp (bdSetCont A I g) = (bdCont A I g).comp (bdSetIdent A I) := by
    apply ContinuousMap.ext
    intro y
    rfl
  exact pairMap_square R _ _ _ _ (bdSetCont A I g) (bdSetIdent A I) (bdSetIdent A I)
    (bdCont A I g) (mapsTo_bd_compl_image A I g K) (mapsTo_bd_singleton _ hb' hz')
    (mapsTo_bd_singleton z hb hz) (mapsTo_compl_bdPoint A I g z hb hb') e _ c.bdChain

theorem pointChain_push (I : Finset ι) (g : Gamma A.lab I) {K : KSet (A.Regular I)}
    (c : ReliefCycle A I R K) (z : A.Regular I) (hz : z ∈ K.1)
    (hz' : A.regularAct I g z ∈ (moveK A I g K).1) :
    (reliefPush A R I g c).pointChain (A.regularAct I g z) hz' =
      (ImplicitAtlas.Full.HA.pairMap R ({z}ᶜ : Set (A.Regular I))
        ({A.regularAct I g z}ᶜ : Set (A.Regular I)) (regCont A I g)
        (mapsTo_compl_point A I g z)).f (regDim A I) (c.pointChain z hz) := by
  have e : (ContinuousMap.id (A.Regular I)).comp (regCont A I g) =
      (regCont A I g).comp (ContinuousMap.id (A.Regular I)) := by
    apply ContinuousMap.ext
    intro y
    rfl
  exact pairMap_square R _ _ _ _ (regCont A I g) (ContinuousMap.id _) (ContinuousMap.id _)
    (regCont A I g) (mapsTo_compl_image A I g K.1) (mapsTo_compl_singleton _ hz')
    (mapsTo_compl_singleton z hz) (mapsTo_compl_point A I g z) e _ c.chain

theorem chartMap_of_bd (I : Finset ι) (g : Gamma A.lab I) (z : A.Regular I)
    (hb : z.val ∈ A.charts.bd I) (hb' : (A.regularAct I g z).val ∈ A.charts.bd I)
    (v : chartLine A I z R) :
    (eqToHom (chartLine_of_bd A I _ hb' R)).hom
        ((chartMap A R I g z (A.regularAct I g z) rfl).hom v) =
      (boundaryMap A R I g z (A.regularAct I g z) rfl hb hb').hom
        ((eqToHom (chartLine_of_bd A I z hb R)).hom v) := by
  have e : chartMap A R I g z (A.regularAct I g z) rfl ≫
        eqToHom (chartLine_of_bd A I _ hb' R) =
      eqToHom (chartLine_of_bd A I z hb R) ≫
        boundaryMap A R I g z (A.regularAct I g z) rfl hb hb' := by
    unfold chartMap
    rw [dif_pos hb]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  exact ConcreteCategory.congr_hom e v

theorem chartMap_of_not_bd (I : Finset ι) (g : Gamma A.lab I) (z : A.Regular I)
    (hb : z.val ∉ A.charts.bd I) (hb' : (A.regularAct I g z).val ∉ A.charts.bd I)
    (v : chartLine A I z R) :
    (eqToHom (chartLine_of_not_bd A I _ hb' R)).hom
        ((chartMap A R I g z (A.regularAct I g z) rfl).hom v) =
      (interiorMap A R I g z (A.regularAct I g z) rfl).hom
        ((eqToHom (chartLine_of_not_bd A I z hb R)).hom v) := by
  have e : chartMap A R I g z (A.regularAct I g z) rfl ≫
        eqToHom (chartLine_of_not_bd A I _ hb' R) =
      eqToHom (chartLine_of_not_bd A I z hb R) ≫
        interiorMap A R I g z (A.regularAct I g z) rfl := by
    unfold chartMap
    rw [dif_neg hb]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  exact ConcreteCategory.congr_hom e v

/-- The pushed cycle represents the transported value at the moved point. -/
theorem represents_push (I : Finset ι) (g : Gamma A.lab I) {K : KSet (A.Regular I)}
    {c : ReliefCycle A I R K} {z z' : A.Regular I} (h : A.regularAct I g z = z') {hz : z ∈ K.1}
    (hz' : z' ∈ (moveK A I g K).1) {v : chartLine A I z R} (hc : c.Represents z hz v) :
    (reliefPush A R I g c).Represents z' hz' ((chartMap A R I g z z' h).hom v) := by
  subst h
  unfold ReliefCycle.Represents at hc ⊢
  by_cases hb : z.val ∈ A.charts.bd I
  · have hb' : (A.regularAct I g z).val ∈ A.charts.bd I := (regularAct_mem_bd_iff A I z g).2 hb
    rw [dif_pos hb] at hc
    rw [dif_pos hb', pointBdChain_push A R I g c z hb hz hb' hz',
      chartMap_of_bd A R I g z hb hb' v]
    exact isClassOf_map R _ _ hc
  · have hb' : (A.regularAct I g z).val ∉ A.charts.bd I :=
      (regularAct_mem_bd_iff A I z g).not.2 hb
    rw [dif_neg hb] at hc
    rw [dif_neg hb', pointChain_push A R I g c z hz hz', chartMap_of_not_bd A R I g z hb hb' v]
    exact isClassOf_map R _ _ hc

/-! ## Translation of regular sections -/

/-- A regular zero moved by `g`. -/
def actZero (I : Finset ι) (g : Gamma A.lab I) (z : RegularZero A I) : RegularZero A I :=
  ⟨z.base, A.regularAct I g z.chart, by
    have h := ImplicitAtlas.Full.GA.Foot.act A.transitions (Finset.empty_subset I) z.foot g
    simpa only [Charts.resAct, Charts.act_empty] using h⟩

theorem over_act (I : Finset ι) (g : Gamma A.lab I) {x : X} {y : A.Regular I}
    (p : OverPt A x I y) : OverPt A x I (A.regularAct I g y) :=
  (actZero A I g ⟨x, y, p⟩).foot

/-- The translates of a regular section are regular. -/
theorem isRegularSection_translate (I : Finset ι) (g : Gamma A.lab I) {S : Set (RegularZero A I)}
    {t : ∀ z : S, ObsLine A.lab I R →ₗ[R] chartLine A I z.1.chart R}
    (ht : IsRegularSection A I R S t) :
    IsRegularSection A I R (actZero A I g⁻¹ ⁻¹' S) (fun w =>
      tauAux A R I g (A.regularAct I g⁻¹ w.1.chart) w.1.chart (act_act_inv A I g w.1.chart)
        (t ⟨actZero A I g⁻¹ w.1, w.2⟩)) := by
  intro w0
  obtain ⟨K, hK, hc⟩ := ht ⟨actZero A I g⁻¹ w0.1, w0.2⟩
  refine ⟨moveK A I g K, ?_, fun ω => ?_⟩
  · have h : w0.1.chart ∈ regHomeo A I g '' interior K.1 :=
      ⟨A.regularAct I g⁻¹ w0.1.chart, hK, act_act_inv A I g w0.1.chart⟩
    rw [(regHomeo A I g).image_interior] at h
    exact h
  · obtain ⟨c, hc'⟩ := hc ((obsLineAction (R := R) A.lab I g⁻¹).hom ω)
    refine ⟨reliefPush A R I g c, fun w hw => ?_⟩
    have hzK : A.regularAct I g⁻¹ w.1.chart ∈ K.1 := by
      obtain ⟨y, hy, e⟩ := hw
      have h : A.regularAct I g⁻¹ w.1.chart = y := by
        rw [← e]
        exact regularAct_inv_cancel A I y g
      rw [h]
      exact hy
    exact represents_push A R I g (act_act_inv A I g w.1.chart) hw
      (hc' ⟨actZero A I g⁻¹ w.1, w.2⟩ hzK)

/-- Regularity is local on the chart. -/
theorem isRegularSection_of_local (I : Finset ι) {S : Set (RegularZero A I)}
    {t : ∀ z : S, ObsLine A.lab I R →ₗ[R] chartLine A I z.1.chart R}
    (h : ∀ z0 : S, ∃ O : Set (A.Regular I), IsOpen O ∧ z0.1.chart ∈ O ∧
      ∃ (S' : Set (RegularZero A I))
        (t' : ∀ z : S', ObsLine A.lab I R →ₗ[R] chartLine A I z.1.chart R),
        IsRegularSection A I R S' t' ∧
          ∀ z : S, z.1.chart ∈ O → ∃ hz : z.1 ∈ S', t z = t' ⟨z.1, hz⟩) :
    IsRegularSection A I R S t := by
  intro z0
  obtain ⟨O, hO, h0, S', t', ht', heq⟩ := h z0
  obtain ⟨h0', _⟩ := heq z0 h0
  obtain ⟨K, hK, hc⟩ := ht' ⟨z0.1, h0'⟩
  obtain ⟨L, hLc, hLi, hL⟩ := SheafCross.exists_compact_nhd_in A I z0.1.chart (O ∩ interior K.1)
    (hO.inter isOpen_interior) ⟨h0, hK⟩
  refine ⟨⟨L, hLc⟩, hLi, fun ω => ?_⟩
  obtain ⟨c, hc'⟩ := hc ω
  have hsub : L ⊆ K.1 := fun y hy => interior_subset (hL hy).2
  refine ⟨reliefRestrict (K := K) (K' := ⟨L, hLc⟩) hsub c, fun z hz => ?_⟩
  obtain ⟨hz', e⟩ := heq z (hL hz).1
  rw [e]
  exact represents_restrict (K := K) (K' := ⟨L, hLc⟩) hsub hz (hc' ⟨z.1, hz'⟩ (hsub hz))

/-! ## An equivariant local frame -/

/-- Near a point over `x` there is a local frame which is equivariant under the group. -/
theorem exists_equivariant_frame (hlines : LocalOrientationLineFacts A R) (I : Finset ι) {x : X}
    (y0 : A.Regular I) (p0 : OverPt A x I y0) :
    ∃ N : Set (A.Regular I), IsOpen N ∧ y0 ∈ N ∧
      ∃ τ : ∀ y : A.Regular I, y ∈ N → HomLine A R I y,
        (∀ y (hy : y ∈ N), Function.Bijective (fun r : R => r • τ y hy)) ∧
        IsRegularSection A I R {z : RegularZero A I | z.chart ∈ N}
          (fun z => τ z.1.chart z.2) ∧
        ∀ (y y' : A.Regular I) (hy : y ∈ N) (hy' : y' ∈ N) (x' : X), OverPt A x' I y →
          ∀ (g : Gamma A.lab I) (h : A.regularAct I g y = y'),
            tauAux A R I g y y' h (τ y hy) = τ y' hy' := by
  obtain ⟨W, hW, hy0, τ, free, reg, loc⟩ := SheafLocal.exists_local_frame A R hlines I y0
  have hO : LocallyOrientableOver A R := hlines.2.2.1
  have key : ∀ g : Gamma A.lab I, ∃ N : Set (A.Regular I), IsOpen N ∧ y0 ∈ N ∧
      ∀ (y y' : A.Regular I) (hy : y ∈ W) (hy' : y' ∈ W), y ∈ N → y' ∈ N → ∀ x' : X,
        OverPt A x' I y → ∀ h : A.regularAct I g y = y',
          tauAux A R I g y y' h (τ y hy) = τ y' hy' := by
    intro g
    by_cases hg : A.regularAct I g y0 = y0
    · have hinv : A.regularAct I g⁻¹ y0 = y0 := by
        have h := regularAct_inv_cancel A I y0 g
        rwa [hg] at h
      have hz0 : (⟨x, y0, p0⟩ : RegularZero A I) ∈
          actZero A I g⁻¹ ⁻¹' {z : RegularZero A I | z.chart ∈ W} := by
        show A.regularAct I g⁻¹ y0 ∈ W
        rw [hinv]
        exact hy0
      obtain ⟨N, hN, hy0N, r, hr⟩ := loc _ _
        (isRegularSection_translate A R I g reg) ⟨⟨x, y0, p0⟩, hz0⟩ hy0
      have at0 : ∀ (y : A.Regular I) (hy : y ∈ W) (h : A.regularAct I g y = y0), y = y0 →
          tauAux A R I g y y0 h (τ y hy) = τ y0 hy0 := by
        intro y hy h e
        subst e
        exact tauAux_stab A R hO I g y p0 h (τ y hy)
      have hr1 : r = 1 := by
        refine (free y0 hy0).injective ?_
        show r • τ y0 hy0 = (1 : R) • τ y0 hy0
        rw [one_smul]
        exact (hr ⟨⟨x, y0, p0⟩, hz0⟩ hy0N hy0).symm.trans (at0 _ _ _ hinv)
      refine ⟨N, hN, hy0N, fun y y' hy hy' _ hy'N x' p h => ?_⟩
      have p' : OverPt A x' I y' := h ▸ over_act A I g p
      have hyinv : A.regularAct I g⁻¹ y' = y := by
        rw [← h]
        exact regularAct_inv_cancel A I y g
      have hw : (⟨x', y', p'⟩ : RegularZero A I) ∈
          actZero A I g⁻¹ ⁻¹' {z : RegularZero A I | z.chart ∈ W} := by
        show A.regularAct I g⁻¹ y' ∈ W
        rw [hyinv]
        exact hy
      have move : ∀ (y1 : A.Regular I) (h1 : y1 ∈ W) (e1 : A.regularAct I g y1 = y'), y1 = y →
          tauAux A R I g y1 y' e1 (τ y1 h1) = tauAux A R I g y y' h (τ y hy) := by
        intro y1 h1 e1 e
        subst e
        rfl
      have k := hr ⟨⟨x', y', p'⟩, hw⟩ hy'N hy'
      rw [hr1, one_smul] at k
      exact (move _ _ _ hyinv).symm.trans k
    · haveI := A.charts.hausdorff I
      obtain ⟨U, V, hU, hV, hy0U, hgV, hUV⟩ := t2_separation (Ne.symm hg)
      refine ⟨U ∩ regCont A I g ⁻¹' V, hU.inter (hV.preimage (regCont A I g).continuous),
        ⟨hy0U, hgV⟩, fun y y' _ _ hyN hy'N _ _ h => ?_⟩
      have h1 : y' ∈ V := h ▸ hyN.2
      exact absurd h1 (Set.disjoint_left.mp hUV hy'N.1)
  choose N hN hy0N hN' using key
  refine ⟨W ∩ ⋂ g, N g, hW.inter (isOpen_iInter_of_finite hN),
    ⟨hy0, Set.mem_iInter.mpr hy0N⟩, fun y hy => τ y hy.1, fun y hy => free y hy.1, ?_, ?_⟩
  · exact isRegularSection_mono (S := {z : RegularZero A I | z.chart ∈ W})
      (S' := {z : RegularZero A I | z.chart ∈ W ∩ ⋂ g, N g}) (fun _ hz => hz.1) reg
  · intro y y' hy hy' x' p g h
    exact hN' g y y' hy.1 hy'.1 (Set.mem_iInter.mp hy.2 g) (Set.mem_iInter.mp hy'.2 g) x' p h

/-! ## Sections of the glued presheaf -/

/-- The points of `X` below an open set of regular chart points form an open set. -/
theorem isOpen_over (I : Finset ι) (N : Set (A.Regular I)) (hN : IsOpen N) :
    IsOpen {x : X | ∃ y ∈ N, OverPt A x I y} := by
  have h := Finset.empty_subset I
  have hN' : IsOpen (Subtype.val '' N : Set (A.charts.space I)) :=
    (A.reg_open I).isOpenMap_subtype_val N hN
  let U : Set ↥(ImplicitAtlas.Full.GA.extraZero A.charts ∅ I) :=
    Subtype.val ⁻¹' (Subtype.val '' N : Set (A.charts.space I))
  have hu : IsOpen U := hN'.preimage continuous_subtype_val
  have ho := A.transitions.opn ∅ I h U hu
  have hs := (A.charts.foot_open ∅ I h).isOpenMap_subtype_val _ ho
  convert hs.preimage A.base.continuous using 1
  ext x
  constructor
  · rintro ⟨y, hy, _, hz, he⟩
    exact ⟨_, ⟨⟨y.val, hz⟩, ⟨y, hy, rfl⟩, rfl⟩, he⟩
  · rintro ⟨_, ⟨w, ⟨y, hy, hyw⟩, rfl⟩, he⟩
    refine ⟨y, hy, ?_⟩
    show ImplicitAtlas.Full.GA.Foot A.transitions ∅ I y.val (A.base x)
    rw [hyw]
    exact ⟨h, w.property, he⟩

variable {u : NormalComparisonLaws A R} (F : OrientationFibreData A R u)

/-- The transport law of the fibre data, written with `tauAux`. -/
theorem identify_tauAux (I : Finset ι) (x : X) (y : A.Regular I) (p : OverPt A x I y)
    (g : Gamma A.lab I) (y' : A.Regular I) (h : A.regularAct I g y = y') (p' : OverPt A x I y')
    (v : F.fibre x) :
    F.identify I x y' p' v = tauAux A R I g y y' h (F.identify I x y p v) := by
  subst h
  apply LinearMap.ext
  intro w
  have e := F.transport I x y p g p' v ((obsLineAction (R := R) A.lab I g⁻¹).hom w)
  have hw := LinearMap.congr_fun (obsLineAction_inv_comp A R I g) w
  rw [LinearMap.comp_apply, LinearMap.id_apply] at hw
  rw [hw] at e
  rw [e]
  unfold tauAux
  rw [conjHom_apply, chartTransport_eq_chartMap]
  rfl

variable (hU : ImplicitAtlas.Full.GA.UnitsAt A.lab R)
  (hO : ImplicitAtlas.Full.GA.LocallyOrientable A)
  (hm : NormalModelExistence A) (hlines : LocalOrientationLineFacts A R)
  (hF : OrientationNormalFacts A R)

/-- A section which vanishes at `x` vanishes near `x`. -/
theorem exists_vanishing (V : Opens X)
    (a : (gluedOpen A R hU hO hm hlines u hF F).obj V) (x : X) (hx : x ∈ V)
    (h0 : gluedValue A R hU hO hm hlines u hF F V x hx a = 0) :
    ∃ (W : Opens X) (_ : x ∈ W) (_ : W ≤ V), ∀ (x' : X) (hx' : x' ∈ W) (hV : x' ∈ V),
      gluedValue A R hU hO hm hlines u hF F V x' hV a = 0 := by
  let I := baseIndex A x
  let y0 : A.Regular I := pt A (base_good A x)
  have p0 : OverPt A x I y0 := pt_over A (base_good A x)
  obtain ⟨W, hW, hy0, τ, free, _, loc⟩ := SheafLocal.exists_local_frame A R hlines I y0
  obtain ⟨N, hN, hy0N, r, hr⟩ := loc _ _ (a.2 I) ⟨⟨x, y0, p0⟩, hx⟩ hy0
  have hr0 : r = 0 := by
    refine (free y0 hy0).injective ?_
    show r • τ y0 hy0 = (0 : R) • τ y0 hy0
    rw [zero_smul]
    have k := hr ⟨⟨x, y0, p0⟩, hx⟩ hy0N hy0
    refine k.symm.trans ?_
    show F.identify I x y0 p0 (a.1 ⟨x, hx⟩) = 0
    have e : a.1 ⟨x, hx⟩ = 0 := h0
    rw [e, map_zero]
  let W' : Opens X := ⟨{x' | ∃ y ∈ N ∩ W, OverPt A x' I y},
    isOpen_over A I (N ∩ W) (hN.inter hW)⟩
  refine ⟨W' ⊓ V, ⟨⟨y0, ⟨hy0N, hy0⟩, p0⟩, hx⟩, inf_le_right, fun x' hx' hV => ?_⟩
  obtain ⟨y, hy, p⟩ := hx'.1
  have k := hr ⟨⟨x', y, p⟩, hV⟩ hy.1 hy.2
  rw [hr0, zero_smul] at k
  change F.identify I x' y p (a.1 ⟨x', hV⟩) = 0 at k
  exact (F.identify I x' y p).map_eq_zero_iff.mp k

include hm hlines hF in
/-- Every element of the fibre at `x` is the value of a compatible family near `x`. -/
theorem exists_compatible (x : X) (v : F.fibre x) :
    ∃ (V : Opens X) (hx : x ∈ V) (σ : ∀ x' : V, F.fibre x'.1),
      σ ∈ compatibleFamilies A R F V ∧ σ ⟨x, hx⟩ = v := by
  let I := baseIndex A x
  let y0 : A.Regular I := pt A (base_good A x)
  have p0 : OverPt A x I y0 := pt_over A (base_good A x)
  obtain ⟨N, hN, hy0, τ, free, reg, equi⟩ := exists_equivariant_frame A R hlines I y0 p0
  let V : Opens X := ⟨{x' | ∃ y ∈ N, OverPt A x' I y}, isOpen_over A I N hN⟩
  have hx : x ∈ V := ⟨y0, hy0, p0⟩
  have hV : ∀ x' : V, ∃ y : A.Regular I, y ∈ N ∧ OverPt A x'.1 I y := fun x' => x'.2
  choose yv hyv pv using hV
  let σ : ∀ x' : V, F.fibre x'.1 := fun x' =>
    (F.identify I x'.1 (yv x') (pv x')).symm (τ (yv x') (hyv x'))
  have key : ∀ (x' : V) (y : A.Regular I) (hy : y ∈ N) (p : OverPt A x'.1 I y),
      F.identify I x'.1 y p (σ x') = τ y hy := by
    intro x' y hy p
    obtain ⟨g, hg⟩ := exists_act A (pv x') p
    rw [identify_tauAux A R F I x'.1 (yv x') (pv x') g y hg p]
    have e : F.identify I x'.1 (yv x') (pv x') (σ x') = τ (yv x') (hyv x') :=
      (F.identify I x'.1 (yv x') (pv x')).apply_symm_apply _
    rw [e]
    exact equi _ _ (hyv x') hy x'.1 (pv x') g hg
  have regI : IsRegularSection A I R (overSet A I V) (chartFamily A R F V σ I) := by
    refine isRegularSection_of_local A R I (fun z0 => ?_)
    let y := yv ⟨z0.1.base, z0.2⟩
    have hy : y ∈ N := hyv _
    have p : OverPt A z0.1.base I y := pv _
    obtain ⟨g, hg⟩ := exists_act A p z0.1.foot
    refine ⟨regHomeo A I g '' N, (regHomeo A I g).isOpenMap N hN, ⟨y, hy, hg⟩,
      _, _, isRegularSection_translate A R I g reg, fun z hz => ?_⟩
    obtain ⟨y1, hy1, e1⟩ := hz
    have hinv : A.regularAct I g⁻¹ z.1.chart = y1 := by
      rw [← e1]
      exact regularAct_inv_cancel A I y1 g
    have hmem : A.regularAct I g⁻¹ z.1.chart ∈ N := by
      rw [hinv]
      exact hy1
    refine ⟨hmem, ?_⟩
    have p1 : OverPt A z.1.base I (A.regularAct I g⁻¹ z.1.chart) := over_act A I g⁻¹ z.1.foot
    show F.identify I z.1.base z.1.chart z.1.foot (σ ⟨z.1.base, z.2⟩) =
      tauAux A R I g (A.regularAct I g⁻¹ z.1.chart) z.1.chart (act_act_inv A I g z.1.chart)
        (τ (A.regularAct I g⁻¹ z.1.chart) hmem)
    rw [identify_tauAux A R F I z.1.base _ p1 g z.1.chart (act_act_inv A I g z.1.chart) z.1.foot]
    exact congrArg _ (key ⟨z.1.base, z.2⟩ _ hmem p1)
  have value : ∀ (J : Finset ι) (a b : V), a = b → ∀ (y : A.Regular J) (pa : OverPt A a.1 J y)
      (pb : OverPt A b.1 J y), F.identify J a.1 y pa (σ a) = F.identify J b.1 y pb (σ b) := by
    rintro J a b rfl y pa pb
    rfl
  have comp : ∀ (J1 J2 : Finset ι) (h : J1 ⊆ J2), Transfer.Comparable A R u J1 J2 h (V : Set X)
      (chartFamily A R F V σ J1) (chartFamily A R F V σ J2) := by
    intro J1 J2 h z w hb p c
    have pw : OverPt A z.1.base J2 w.1.chart := hb ▸ w.1.foot
    have sq := F.square J1 J2 h z.1.chart w.1.chart z.1.base z.1.foot p c (σ ⟨z.1.base, z.2⟩)
    have e : chartFamily A R F V σ J2 w =
        F.identify J2 z.1.base w.1.chart pw (σ ⟨z.1.base, z.2⟩) :=
      value J2 ⟨w.1.base, w.2⟩ ⟨z.1.base, z.2⟩ (Subtype.ext hb) w.1.chart w.1.foot pw
    rw [e]
    exact sq.symm
  have hVI : (V : Set X) ⊆ A.regularImage I := by
    rintro x' ⟨y, _, p⟩
    exact ⟨y.val, y.property, p⟩
  have hσ : σ ∈ compatibleFamilies A R F V := by
    intro J
    have hK : IsRegularSection A (I ∪ J) R (overSet A (I ∪ J) V)
        (chartFamily A R F V σ (I ∪ J)) :=
      Transfer.ascent A R hm hlines u hF I (I ∪ J) Finset.subset_union_left (V : Set X)
        (chartFamily A R F V σ I) (chartFamily A R F V σ (I ∪ J))
        (comp I (I ∪ J) Finset.subset_union_left) hVI regI
    have hlift : ∀ z : {z : RegularZero A J | z.base ∈ (V : Set X)},
        z.1.base ∈ A.regularImage (I ∪ J) := by
      intro z
      obtain ⟨w, pw⟩ := good_union A (x := z.1.base) (I := I) (J := J)
        ⟨yv ⟨z.1.base, z.2⟩, pv ⟨z.1.base, z.2⟩⟩
        ⟨z.1.chart, z.1.foot⟩
      exact ⟨w.val, w.property, pw⟩
    exact Transfer.descent A R hm hlines u hF J (I ∪ J) Finset.subset_union_right (V : Set X)
      (chartFamily A R F V σ J) (chartFamily A R F V σ (I ∪ J))
      (comp J (I ∪ J) Finset.subset_union_right) hlift hK
  obtain ⟨r, hr⟩ := (free y0 hy0).surjective (F.identify I x y0 p0 v)
  have hv : r • σ ⟨x, hx⟩ = v := by
    apply (F.identify I x y0 p0).injective
    rw [map_smul, key ⟨x, hx⟩ y0 hy0 p0]
    exact hr
  exact ⟨V, hx, r • σ, (compatibleFamilies A R F V).smul_mem r hσ, hv⟩

/-! ## The stalks -/

/-- Evaluation at `x`, as a map from the stalk to the fibre. -/
def stalkValue (x : X) :
    ImplicitAtlas.Full.HA.openStalk (gluedOpen A R hU hO hm hlines u hF F) x ⟶ F.fibre x :=
  colimit.desc
    (ImplicitAtlas.Full.HA.openAroundDiagram (gluedOpen A R hU hO hm hlines u hF F) {x})
    { pt := F.fibre x
      ι :=
        { app := fun U => ModuleCat.ofHom
            (gluedValue A R hU hO hm hlines u hF F (unop U).1 x
              ((unop U).2 (Set.mem_singleton x)))
          naturality := by
            intro U V f
            apply ModuleCat.hom_ext
            apply LinearMap.ext
            intro a
            rfl } }

theorem stalkValue_germ (V : Opens X) (x : X) (hx : x ∈ V)
    (a : (gluedOpen A R hU hO hm hlines u hF F).obj V) :
    stalkValue A R F hU hO hm hlines hF x
        (ImplicitAtlas.Full.HA.openGerm (gluedOpen A R hU hO hm hlines u hF F) V x hx a) =
      gluedValue A R hU hO hm hlines u hF F V x hx a := by
  unfold stalkValue ImplicitAtlas.Full.HA.openGerm
  rw [← ModuleCat.comp_apply, colimit.ι_desc]
  rfl

theorem stalkValue_bijective (x : X) :
    Function.Bijective (stalkValue A R F hU hO hm hlines hF x).hom := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro v hv
    obtain ⟨V, hx, a, rfl⟩ := ImplicitAtlas.Full.GA.Impl.ReliefStalk.germ_surj
      (gluedOpen A R hU hO hm hlines u hF F) x v
    have h0 : gluedValue A R hU hO hm hlines u hF F V x hx a = 0 :=
      (stalkValue_germ A R F hU hO hm hlines hF V x hx a).symm.trans hv
    obtain ⟨W, hxW, hWV, hzero⟩ := exists_vanishing A R F hU hO hm hlines hF V a x hx h0
    refine (ImplicitAtlas.Full.HA.Impl.StalkKernel.openGerm_eq_zero_iff
      (gluedOpen A R hU hO hm hlines u hF F) V x hx a).mpr ⟨W, hxW, hWV, ?_⟩
    apply gluedValue_ext
    intro x' hx'
    rw [gluedValue_res, map_zero]
    exact hzero x' hx' (hWV hx')
  · intro v
    obtain ⟨V, hx, σ, hσ, hv⟩ := exists_compatible A R F hm hlines hF x v
    let a : (gluedOpen A R hU hO hm hlines u hF F).obj V := ⟨σ, hσ⟩
    exact ⟨ImplicitAtlas.Full.HA.openGerm (gluedOpen A R hU hO hm hlines u hF F) V x hx a,
      (stalkValue_germ A R F hU hO hm hlines hF V x hx a).trans hv⟩

/-- The stalk of the glued presheaf at `x` is the fibre at `x`. -/
def gluedStalk (A : ImplicitAtlas.Full.GA.Atlas X ι d) (R : Type) [CommRing R]
    (hU : ImplicitAtlas.Full.GA.UnitsAt A.lab R)
    (hO : ImplicitAtlas.Full.GA.LocallyOrientable A)
    (hm : NormalModelExistence A) (hlines : LocalOrientationLineFacts A R)
    (u : NormalComparisonLaws A R) (hF : OrientationNormalFacts A R)
    (F : OrientationFibreData A R u) (x : X) :
    ImplicitAtlas.Full.HA.openStalk (gluedOpen A R hU hO hm hlines u hF F) x ≃ₗ[R]
      F.fibre x :=
  LinearEquiv.ofBijective (stalkValue A R F hU hO hm hlines hF x).hom
    (stalkValue_bijective A R F hU hO hm hlines hF x)

/-- The identification of the stalk with the line of a chart. -/
def gluedE (A : ImplicitAtlas.Full.GA.Atlas X ι d) (R : Type) [CommRing R]
    (hU : ImplicitAtlas.Full.GA.UnitsAt A.lab R)
    (hO : ImplicitAtlas.Full.GA.LocallyOrientable A)
    (hm : NormalModelExistence A) (hlines : LocalOrientationLineFacts A R)
    (u : NormalComparisonLaws A R) (hF : OrientationNormalFacts A R)
    (F : OrientationFibreData A R u) (I : Finset ι) (x : X) (y : A.Regular I)
    (p : ImplicitAtlas.Full.GA.Foot A.transitions ∅ I y.val (A.base x)) :
    ImplicitAtlas.Full.HA.openStalk (gluedOpen A R hU hO hm hlines u hF F) x ≃ₗ[R]
      (ObsLine A.lab I R →ₗ[R] chartLine A I y R) :=
  (gluedStalk A R hU hO hm hlines u hF F x).trans (F.identify I x y p)

/-- On germs the identification reads the chart component of the section. -/
theorem gluedE_germ (A : ImplicitAtlas.Full.GA.Atlas X ι d) (R : Type) [CommRing R]
    (hU : ImplicitAtlas.Full.GA.UnitsAt A.lab R)
    (hO : ImplicitAtlas.Full.GA.LocallyOrientable A)
    (hm : NormalModelExistence A) (hlines : LocalOrientationLineFacts A R)
    (u : NormalComparisonLaws A R) (hF : OrientationNormalFacts A R)
    (F : OrientationFibreData A R u) (I : Finset ι) (x : X) (y : A.Regular I)
    (p : ImplicitAtlas.Full.GA.Foot A.transitions ∅ I y.val (A.base x)) (V : Opens X)
    (hx : x ∈ V) (a : (gluedOpen A R hU hO hm hlines u hF F).obj V) :
    gluedE A R hU hO hm hlines u hF F I x y p
        (ImplicitAtlas.Full.HA.openGerm (gluedOpen A R hU hO hm hlines u hF F) V x hx a) =
      F.identify I x y p (gluedValue A R hU hO hm hlines u hF F V x hx a) :=
  congrArg (F.identify I x y p) (stalkValue_germ A R F hU hO hm hlines hF V x hx a)

end ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.Stalk

end
