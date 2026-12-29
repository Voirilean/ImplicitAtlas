import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCorner.StrataFaces
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugQiso.LeftGrow

/-!
# Stratified left-grow quasi-isomorphism `(I, J) → (J, J)` for `StepCorner`
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Set
open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.Impl.LocalExcision ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.VA.PartialPurity ImplicitAtlas.Full.VA.StratumTotal
open ImplicitAtlas.Full.HA.PureGluingProof
open ImplicitAtlas.Impl.Full.VA.PartialPurity
open ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Off
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugQiso
open ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCorner.StrataFaces
open scoped Classical TensorProduct

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 800000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCorner.QuotLeft

variable {X S ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [PartialOrder S] [Fintype S] [DecidableEq ι] [Fintype ι] {d : ℤ}
  (SA : StratifiedAtlas X S ι d) (hv : ClosedStratumValid SA) (s1 : S)
  (R : Type) [CommRing R]

/-! ## Helper: lifting degree-`ℕ` bijectivity on `strataChains` to `HA.isQuasiIso` on `strataDiagram` -/

theorem isQuasiIso_regrade_of_bijective {K L : ChainComplex (ModuleCat.{0} R) ℕ}
    (m0 : ℤ) (φ : K ⟶ L) (hbij : ∀ n : ℕ, Function.Bijective (HomologicalComplex.homologyMap φ n)) :
    HA.isQuasiIso ((HA.regradeFunctor R m0).map φ) := by
  intro q
  by_cases hq : ∃ n : ℕ, (chainIndex m0).f n = q
  · obtain ⟨n, hn⟩ := hq
    have h1 : QuasiIsoAt φ n :=
      (quasiIsoAt_iff_isIso_homologyMap φ n).2
        ((ConcreteCategory.isIso_iff_bijective (HomologicalComplex.homologyMap φ n)).2 (hbij n))
    have h2 : QuasiIsoAt (HomologicalComplex.extendMap φ (chainIndex m0)) q :=
      (HomologicalComplex.quasiIsoAt_extendMap_iff φ (chainIndex m0) hn).2 h1
    rw [quasiIsoAt_iff_isIso_homologyMap] at h2
    exact (ConcreteCategory.isIso_iff_bijective _).1 h2
  · have hsubK : Subsingleton (((HA.regradeFunctor R m0).obj K).homology q) := by
      have hX := regrade_subsingleton (R := R) m0 K q hq
      refine ⟨fun a b => ?_⟩
      obtain ⟨ca, rfl⟩ := (ModuleCat.epi_iff_surjective _).mp
        (inferInstance : Epi (((HA.regradeFunctor R m0).obj K).homologyπ q)) a
      obtain ⟨cb, rfl⟩ := (ModuleCat.epi_iff_surjective _).mp
        (inferInstance : Epi (((HA.regradeFunctor R m0).obj K).homologyπ q)) b
      congr 1
      exact (ModuleCat.mono_iff_injective _).mp
        (inferInstance : Mono (((HA.regradeFunctor R m0).obj K).iCycles q)) (hX.elim _ _)
    have hsubL : Subsingleton (((HA.regradeFunctor R m0).obj L).homology q) := by
      have hX := regrade_subsingleton (R := R) m0 L q hq
      refine ⟨fun a b => ?_⟩
      obtain ⟨ca, rfl⟩ := (ModuleCat.epi_iff_surjective _).mp
        (inferInstance : Epi (((HA.regradeFunctor R m0).obj L).homologyπ q)) a
      obtain ⟨cb, rfl⟩ := (ModuleCat.epi_iff_surjective _).mp
        (inferInstance : Epi (((HA.regradeFunctor R m0).obj L).homologyπ q)) b
      congr 1
      exact (ModuleCat.mono_iff_injective _).mp
        (inferInstance : Mono (((HA.regradeFunctor R m0).obj L).iCycles q)) (hX.elim _ _)
    exact ⟨fun a b _ => hsubK.elim a b, fun b => ⟨0, hsubL.elim _ _⟩⟩

theorem isQuasiIso_smul_regrade_of_bijective {K L : ChainComplex (ModuleCat.{0} R) ℕ}
    (m0 : ℤ) (w : R) (hw : IsUnit w) (φ : K ⟶ L)
    (hbij : ∀ n : ℕ, Function.Bijective (HomologicalComplex.homologyMap φ n)) :
    HA.isQuasiIso (w • (HA.regradeFunctor R m0).map φ) := by
  intro q
  have hq := isQuasiIso_regrade_of_bijective R m0 φ hbij q
  have hsm : ∀ v, (HomologicalComplex.homologyMap (w • (HA.regradeFunctor R m0).map φ) q).hom v =
      w • (HomologicalComplex.homologyMap ((HA.regradeFunctor R m0).map φ) q).hom v := fun v =>
    homologyMap_of_smul _ _ w (fun _ _ => rfl) q v
  refine ⟨fun a b hab => hq.1 (hw.smul_left_cancel.1 ((hsm a).symm.trans (hab.trans (hsm b)))), fun b => ?_⟩
  obtain ⟨a, ha⟩ := hq.2 ((↑hw.unit⁻¹ : R) • b)
  exact ⟨a, (hsm a).trans (by rw [ha, smul_smul, IsUnit.mul_val_inv, one_smul])⟩

/-! ## Stratified Left-Grow Quasi-Isomorphism `(I, J) → (J, J)` -/

/-- A `SliceLift` whose lifting map `Φ` preserves `SA.chartLevel J`. -/
structure StratSliceLift (I J : Finset ι) (hIJ : I ⊆ J)
    (x1 : ↥(closedStratum SA.baseStrata s1)) extends
    SliceLift (closedAtlas SA hv s1) I J hIJ x1 where
  level_eq : ∀ p ∈ D, SA.chartLevel J (Φ p).val = SA.chartLevel J p.1.val

theorem nonempty_stratSliceLift (I J : Finset ι) (hIJ : I ⊆ J)
    (x1 : ↥(closedStratum SA.baseStrata s1)) :
    Nonempty (StratSliceLift SA hv s1 I J hIJ x1) := by
  classical
  let A1 := closedAtlas SA hv s1
  haveI := A1.charts.hausdorff J
  have hfin : (zset A1 I J x1).Finite := finite_slice_supp A1 I J x1
  haveI : Finite ↥(zset A1 I J x1) := hfin.to_subtype
  let v : ↥(zset A1 I J x1) → A1.charts.space J := fun w => slicePoint A1 I J w.val
  have hv0 : ∀ w, GA.added A1.charts I J (v w) = 0 := fun w =>
    added_eq_zero A1 I J (slice_extraZero A1 I J w.val)
  have hinj : Function.Injective v := by
    intro a b h
    refine Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext (a.2.1.trans b.2.1.symm)
      (Prod.ext ?_ h))))
    rw [slice_time A1 I J a.val, slice_time A1 I J b.val]
  obtain ⟨Ssep, hSsep, hSd⟩ := (Set.finite_range v).t2_separation
  have hchart : ∀ w : ↥(zset A1 I J x1),
      ∃ (Y0 : Type) (_ : MetricSpace Y0) (τ : Stratification Y0 S)
        (e : PartialHomeomorph (A1.charts.space J)
          ({y : Y0 | τ.level y ≤ s1} × GA.E A1.lab (J \ I)))
        (U : Set (A1.charts.space J)),
        IsOpen U ∧ v w ∈ U ∧ v w ∈ e.source ∧
        (∀ y ∈ e.source, (e y).2 = GA.added A1.charts I J y) ∧
        (∀ y ∈ e.source, SA.chartLevel J y.val = τ.level (e y).1.val) ∧
        U ⊆ A1.charts.reg J ∧
        (∀ z ∈ U, ∀ hz : z ∈ GA.extraZero A1.charts I J,
          (A1.transitions.psi I J hIJ ⟨z, hz⟩).val ∈ A1.charts.reg I) := by
    intro w
    obtain ⟨_, _, U, hUo, hvU, hUr, hUf⟩ := exists_shrunk A1 I J hIJ w.val
    obtain ⟨y_foot, hy_foot, hfoot⟩ := slice_foot A1 I J w.val
    have hfoot_SA : GA.Foot SA.atlas.transitions I J (v w).val y_foot.val :=
      (foot_closed SA hv s1 I J _ _).mp hfoot
    rcases SA.stratified_lifts I J hIJ (v w).val y_foot.val hfoot_SA hy_foot with
      ⟨n0, _, e0, hve0, hadd0, τ, _, _, _, hlev0⟩ |
      ⟨n0, _, e0, hve0, _, hadd0, τ, _, _, _, hlev0⟩
    · let e := restrictChartToClosed SA hv s1 I J e0 τ hlev0 (v w) hve0
      refine ⟨VFC.Rn n0, inferInstance, τ, e, U, hUo, hvU, hve0, ?_, ?_, hUr, hUf⟩
      · intro y hy
        rw [restrictChartToClosed_snd SA hv s1 I J e0 τ hlev0 (v w) hve0 y hy]
        exact (hadd0 y.val hy).1
      · intro y hy
        rw [restrictChartToClosed_fst SA hv s1 I J e0 τ hlev0 (v w) hve0 y hy]
        exact hlev0 y.val hy
    · let e := restrictChartToClosed SA hv s1 I J e0 τ hlev0 (v w) hve0
      refine ⟨↥(Set.Ici (0 : ℝ)) × VFC.Rn n0, inferInstance, τ, e, U, hUo, hvU, hve0, ?_, ?_, hUr, hUf⟩
      · intro y hy
        rw [restrictChartToClosed_snd SA hv s1 I J e0 τ hlev0 (v w) hve0 y hy]
        exact (hadd0 y.val hy).1
      · intro y hy
        rw [restrictChartToClosed_fst SA hv s1 I J e0 τ hlev0 (v w) hve0 y hy]
        exact hlev0 y.val hy
  choose Y0 hM0 τ e U hUo hvU hve hadd hlev hUr hUf using hchart
  have hr : ∀ w, ∃ r > 0, Metric.ball (e w (v w)) r ⊆
      (e w).target ∩ (e w).symm ⁻¹' (U w ∩ Ssep (v w)) := by
    intro w
    letI := hM0 w
    have ho : IsOpen ((e w).target ∩ (e w).symm ⁻¹' (U w ∩ Ssep (v w))) :=
      (e w).isOpen_inter_preimage_symm ((hUo w).inter (hSsep _).2)
    refine Metric.isOpen_iff.1 ho _ ⟨(e w).map_source (hve w), ?_⟩
    show (e w).symm (e w (v w)) ∈ U w ∩ Ssep (v w)
    rw [(e w).left_inv (hve w)]
    exact ⟨hvU w, (hSsep _).1⟩
  choose r hr0 hr using hr
  let V : ↥(zset A1 I J x1) → Set (A1.charts.space J) := fun w =>
    letI := hM0 w
    (e w).source ∩ (e w) ⁻¹' Metric.ball (e w (v w)) (r w)
  have hVo : ∀ w, IsOpen (V w) := fun w => by
    letI := hM0 w
    exact (e w).isOpen_inter_preimage Metric.isOpen_ball
  have hVsub : ∀ w, ∀ y ∈ V w, y ∈ U w ∧ y ∈ Ssep (v w) := by
    intro w y hy
    letI := hM0 w
    have h := (hr w hy.2).2
    change (e w).symm (e w y) ∈ U w ∩ Ssep (v w) at h
    rwa [(e w).left_inv hy.1] at h
  have huniq : ∀ w w' y, y ∈ V w → y ∈ V w' → w = w' := by
    intro w w' y h h'
    apply hinj
    by_contra hne
    exact Set.disjoint_left.1 (hSd (mem_range_self w) (mem_range_self w') hne)
      (hVsub w y h).2 (hVsub w' y h').2
  let Φ : A1.charts.space J × GA.E A1.lab (J \ I) → A1.charts.space J := fun p =>
    if h : ∃ w, p.1 ∈ V w then (e h.choose).symm ((e h.choose p.1).1, p.2) else p.1
  have hΦ : ∀ w (p : A1.charts.space J × GA.E A1.lab (J \ I)), p.1 ∈ V w →
      Φ p = (e w).symm ((e w p.1).1, p.2) := by
    intro w p hp
    have h : ∃ w, p.1 ∈ V w := ⟨w, hp⟩
    have key : ∀ z, z = w →
        (e z).symm ((e z p.1).1, p.2) = (e w).symm ((e w p.1).1, p.2) := by
      intro z hz; subst hz; rfl
    exact (dif_pos h).trans (key _ (huniq _ _ _ h.choose_spec hp))
  have hz : ∀ w, e w (v w) = ((e w (v w)).1, (0 : GA.E A1.lab (J \ I))) := fun w =>
    Prod.ext rfl ((hadd w _ (hve w)).trans (hv0 w))
  have hmem : ∀ w (p : A1.charts.space J × GA.E A1.lab (J \ I)), p.1 ∈ V w →
      p.2 ∈ Metric.ball (0 : GA.E A1.lab (J \ I)) (r w) →
      letI := hM0 w
      ((e w p.1).1, p.2) ∈ Metric.ball (e w (v w)) (r w) := by
    intro w p h1 h2
    letI := hM0 w
    have hball : Metric.ball (e w (v w)) (r w) =
        Metric.ball (e w (v w)).1 (r w) ×ˢ Metric.ball (0 : GA.E A1.lab (J \ I)) (r w) := by
      rw [ball_prod_same, ← hz w]
    have h3 : e w p.1 ∈ Metric.ball (e w (v w)) (r w) := h1.2
    rw [hball] at h3 ⊢
    exact ⟨h3.1, h2⟩
  have hsnd : ∀ w y, y ∈ V w →
      GA.added A1.charts I J y ∈ Metric.ball (0 : GA.E A1.lab (J \ I)) (r w) := by
    intro w y hy
    letI := hM0 w
    have hball : Metric.ball (e w (v w)) (r w) =
        Metric.ball (e w (v w)).1 (r w) ×ˢ Metric.ball (0 : GA.E A1.lab (J \ I)) (r w) := by
      rw [ball_prod_same, ← hz w]
    have h3 : e w y ∈ Metric.ball (e w (v w)) (r w) := hy.2
    rw [hball] at h3
    rw [← hadd w y hy.1]
    exact h3.2
  have hΦV : ∀ w (p : A1.charts.space J × GA.E A1.lab (J \ I)), p.1 ∈ V w →
      p.2 ∈ Metric.ball (0 : GA.E A1.lab (J \ I)) (r w) →
      Φ p ∈ V w ∧ e w (Φ p) = ((e w p.1).1, p.2) := by
    intro w p h1 h2
    letI := hM0 w
    have h3 := hmem w p h1 h2
    have h4 := (hr w h3).1
    have h5 : e w (Φ p) = ((e w p.1).1, p.2) := by rw [hΦ w p h1, (e w).right_inv h4]
    refine ⟨⟨?_, ?_⟩, h5⟩
    · rw [hΦ w p h1]; exact (e w).map_target h4
    · show e w (Φ p) ∈ Metric.ball (e w (v w)) (r w); rw [h5]; exact h3
  let domD : Set (A1.charts.space J × GA.E A1.lab (J \ I)) :=
    ⋃ w, V w ×ˢ Metric.ball (0 : GA.E A1.lab (J \ I)) (r w)
  have hD : ∀ p, p ∈ domD ↔ ∃ w, p.1 ∈ V w ∧ p.2 ∈ Metric.ball (0 : GA.E A1.lab (J \ I)) (r w) :=
    fun p => by simp only [domD, mem_iUnion, mem_prod]
  refine ⟨{
    W := ⋃ w, V w
    isOpen_W := isOpen_iUnion hVo
    D := domD
    isOpen_D := isOpen_iUnion fun w => (hVo w).prod Metric.isOpen_ball
    Φ := Φ
    cont := ?_
    memW := ?_
    mapW := ?_
    add := ?_
    dom := ?_
    comp := ?_
    self := ?_
    star := ?_
    reg := ?_
    regfoot := ?_
    cover := ?_
    level_eq := ?_ }⟩
  · intro p hp
    obtain ⟨w, h1, h2⟩ := (hD p).1 hp
    letI := hM0 w
    have h3 := hmem w p h1 h2
    have hloc : Φ =ᶠ[𝓝 p] fun q => (e w).symm ((e w q.1).1, q.2) := by
      filter_upwards [((hVo w).preimage continuous_fst).mem_nhds h1] with q hq
      exact hΦ w q hq
    refine (ContinuousAt.congr ?_ hloc.symm).continuousWithinAt
    have h4 : ContinuousAt (fun q : A1.charts.space J × GA.E A1.lab (J \ I) =>
        ((e w q.1).1, q.2)) p :=
      (continuous_fst.continuousAt.comp (((e w).continuousAt h1.1).comp
        continuous_fst.continuousAt)).prod continuous_snd.continuousAt
    exact ContinuousAt.comp (g := (e w).symm)
      (f := fun q : A1.charts.space J × GA.E A1.lab (J \ I) => ((e w q.1).1, q.2))
      ((e w).continuousAt_symm (hr w h3).1) h4
  · intro p hp; obtain ⟨w, h1, _⟩ := (hD p).1 hp; exact mem_iUnion.2 ⟨w, h1⟩
  · intro p hp; obtain ⟨w, h1, h2⟩ := (hD p).1 hp; exact mem_iUnion.2 ⟨w, (hΦV w p h1 h2).1⟩
  · intro p hp; obtain ⟨w, h1, h2⟩ := (hD p).1 hp; obtain ⟨h3, h4⟩ := hΦV w p h1 h2
    rw [← hadd w _ h3.1, h4]
  · intro p hp ε; obtain ⟨w, h1, h2⟩ := (hD p).1 hp; have h3 := (hΦV w p h1 h2).1
    rw [hD, hD]
    constructor
    · rintro ⟨w', h4, h5⟩; obtain rfl := huniq w' w _ h4 h3; exact ⟨w', h1, h5⟩
    · rintro ⟨w', h4, h5⟩; obtain rfl := huniq w' w _ h4 h1; exact ⟨w', h3, h5⟩
  · intro p hp ε hε; obtain ⟨w, h1, h2⟩ := (hD p).1 hp; obtain ⟨h3, h4⟩ := hΦV w p h1 h2
    rw [hΦ w (Φ p, ε) h3, hΦ w (p.1, ε) h1, h4]
  · intro y hy; obtain ⟨w, hw⟩ := mem_iUnion.1 hy
    refine ⟨(hD _).2 ⟨w, hw, hsnd w y hw⟩, ?_⟩
    rw [hΦ w (y, GA.added A1.charts I J y) hw]
    show (e w).symm ((e w y).1, GA.added A1.charts I J y) = y
    rw [← hadd w y hw.1]; exact (e w).left_inv hw.1
  · intro p hp s; obtain ⟨w, h1, h2⟩ := (hD p).1 hp
    refine (hD _).2 ⟨w, h1, ?_⟩
    rw [mem_ball_zero_iff] at h2 ⊢
    refine lt_of_le_of_lt ?_ h2
    show ‖(s : ℝ) • p.2‖ ≤ ‖p.2‖
    rw [norm_smul, Real.norm_of_nonneg s.2.1]
    exact mul_le_of_le_one_left (norm_nonneg _) s.2.2
  · intro y hy; obtain ⟨w, hw⟩ := mem_iUnion.1 hy; exact hUr w (hVsub w y hw).1
  · intro z hz' hz''; obtain ⟨w, hw⟩ := mem_iUnion.1 hz'; exact hUf w z (hVsub w z hw).1 hz''
  · intro w hw
    letI := hM0 ⟨w, hw⟩
    exact mem_iUnion.2 ⟨⟨w, hw⟩, hve ⟨w, hw⟩, Metric.mem_ball_self (hr0 ⟨w, hw⟩)⟩
  · intro p hp
    obtain ⟨w, h1, h2⟩ := (hD p).1 hp
    obtain ⟨h3, h4⟩ := hΦV w p h1 h2
    rw [hlev w (Φ p) h3.1, h4, ← hlev w p.1 h1.1]

/-- Raw left-grow inclusion `(I, J) → (J, J)` on `strataDeform D` is a homology isomorphism in
ALL degrees `n : ℕ`. -/
theorem raw_bij_grow_strata (D : Set S) (I J : Finset ι) (hIJ : I ⊆ J)
    (x1 : ↥(closedStratum SA.baseStrata s1))
    (hxI : x1 ∈ (closedAtlas SA hv s1).regularImage I) (n : ℕ)
    (hdm : Set.MapsTo (strataDeformMap SA hv s1 D I J hIJ (Finset.Subset.refl J) (Finset.Subset.refl J))
      (strataSupport SA hv s1 D I J (ptK x1))ᶜ
      (strataSupport SA hv s1 D J J (ptK x1))ᶜ) :
    Function.Bijective (Hm R
      (strataSupport SA hv s1 D I J (ptK x1))ᶜ
      (strataSupport SA hv s1 D J J (ptK x1))ᶜ
      (strataDeformMap SA hv s1 D I J hIJ (Finset.Subset.refl J) (Finset.Subset.refl J)) hdm n) := by
  let A1 := closedAtlas SA hv s1
  obtain ⟨L⟩ := nonempty_stratSliceLift SA hv s1 I J hIJ x1
  let L0 : SliceLift A1 I J hIJ x1 := L.toSliceLift
  let toSlI : C(↥(strataSlice SA hv s1 D I J), Slice A1 I J) :=
    ⟨fun w => ⟨w.val.val, w.property⟩, (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let toSlJ : C(↥(strataSlice SA hv s1 D J J), Slice A1 J J) :=
    ⟨fun q => ⟨q.val.val, q.property⟩, (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let ZI : Set ↥(strataSlice SA hv s1 D I J) :=
    iotaStrata SA hv s1 D I J ⁻¹' strataSupport SA hv s1 D I J (ptK x1)
  let ZJ : Set ↥(strataSlice SA hv s1 D J J) :=
    iotaStrata SA hv s1 D J J ⁻¹' strataSupport SA hv s1 D J J (ptK x1)
  have hZI_eq : ZI = toSlI ⁻¹' zset A1 I J x1 := rfl
  have hZJ_eq : ZJ = toSlJ ⁻¹' zset A1 J J x1 := rfl
  let N_s : Set ↥(strataSlice SA hv s1 D I J) := toSlI ⁻¹' Nset L0
  let M_s : Set ↥(strataSlice SA hv s1 D J J) := toSlJ ⁻¹' Mset L0
  have hNo : IsOpen N_s := (isOpen_Nset L0).preimage toSlI.continuous
  have hMo : IsOpen M_s := (isOpen_Mset L0).preimage toSlJ.continuous
  have hZIc : IsClosed ZI := (isClosed_zset A1 I J x1).preimage toSlI.continuous
  have hZJc : IsClosed ZJ := (isClosed_zset A1 J J x1).preimage toSlJ.continuous
  have hZIN : ZI ⊆ N_s := fun w hw => zset_subset_Nset L0 hw
  have hZJM : ZJ ⊆ M_s := fun q hq => zset_subset_Mset L0 hxI hq
  let NA : Set ↥N_s := Subtype.val ⁻¹' ZIᶜ
  let MA : Set ↥M_s := Subtype.val ⁻¹' ZJᶜ
  let toN : C(↥N_s, ↥(Nset L0)) :=
    ⟨fun w => ⟨toSlI w.val, w.property⟩, (toSlI.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let toM : C(↥M_s, ↥(Mset L0)) :=
    ⟨fun q => ⟨toSlJ q.val, q.property⟩, (toSlJ.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hslide_mem : ∀ (w : ↥N_s) (s : unitInterval),
      slide L0 (toN w, s) ∈ strataDeform SA hv s1 D J J := by
    intro w s
    change SA.chartLevel J (slidePoint L0 (toN w) s).val ∈ D
    have hdom := slide_dom L0 (toN w) s
    unfold slidePoint
    rw [L.level_eq _ hdom]
    exact w.val.val.property
  let slide_s : C(↥N_s × unitInterval, ↥(strataDeform SA hv s1 D J J)) :=
    ⟨fun p => ⟨slide L0 (toN p.1, p.2), hslide_mem p.1 p.2⟩,
      ((slide L0).continuous.comp
        ((toN.continuous.comp continuous_fst).prod_mk continuous_snd)).subtype_mk _⟩
  have hforth_mem : ∀ w : ↥N_s,
      (forth L0 (toN w)).val.val ∈ strataDeform SA hv s1 D J J :=
    fun w => hslide_mem w 1
  let forth_s : C(↥N_s, ↥M_s) :=
    ⟨fun w => ⟨⟨⟨(forth L0 (toN w)).val.val, hforth_mem w⟩,
        (forth L0 (toN w)).val.property⟩, (forth L0 (toN w)).property⟩,
      Continuous.subtype_mk (Continuous.subtype_mk (Continuous.subtype_mk
        (continuous_subtype_val.comp (continuous_subtype_val.comp
          ((forth L0).continuous.comp toN.continuous))) _) _) _⟩
  have hback_mem : ∀ q : ↥M_s,
      (back L0 (toM q)).val.val ∈ strataDeform SA hv s1 D I J := by
    intro q
    change SA.chartLevel J (backPoint L0 (toM q)).val ∈ D
    unfold backPoint
    rw [L.level_eq _ (base_dom L0 (toM q))]
    exact q.val.val.property
  let back_s : C(↥M_s, ↥N_s) :=
    ⟨fun q => ⟨⟨⟨(back L0 (toM q)).val.val, hback_mem q⟩,
        (back L0 (toM q)).val.property⟩, (back L0 (toM q)).property⟩,
      Continuous.subtype_mk (Continuous.subtype_mk (Continuous.subtype_mk
        (continuous_subtype_val.comp (continuous_subtype_val.comp
          ((back L0).continuous.comp toM.continuous))) _) _) _⟩
  have hbf_inv : ∀ w : ↥N_s, back_s (forth_s w) = w := by
    intro w
    have h := congrArg (fun u : ↥(Nset L0) => u.val.val) (back_forth L0 (toN w))
    exact Subtype.ext (Subtype.ext (Subtype.ext h))
  have hfb_inv : ∀ q : ↥M_s, forth_s (back_s q) = q := by
    intro q
    have h := congrArg (fun u : ↥(Mset L0) => u.val.val) (forth_back L0 (toM q))
    exact Subtype.ext (Subtype.ext (Subtype.ext h))
  have hmI : Set.MapsTo (iotaStrata SA hv s1 D I J) ZIᶜ
      (strataSupport SA hv s1 D I J (ptK x1))ᶜ := fun _ h => h
  have hmJ : Set.MapsTo (iotaStrata SA hv s1 D J J) ZJᶜ
      (strataSupport SA hv s1 D J J (ptK x1))ᶜ := fun _ h => h
  have hN : Set.MapsTo (incl N_s) NA ZIᶜ := fun _ h => h
  have hM : Set.MapsTo (incl M_s) MA ZJᶜ := fun _ h => h
  have hf : Set.MapsTo forth_s NA MA := fun w hw hz =>
    hw (mem_zset_of_slide L0 (toN w) 1 (show slide L0 (toN w, 1) ∈ _ from hz))
  have hg : Set.MapsTo back_s MA NA := fun q hq hz => by
    apply hq
    have h := forth_mem_zset L0 (back L0 (toM q)) hz
    rwa [forth_back] at h
  have hbN := closedExcision R N_s ZI hNo hZIc hZIN n hN
  have hbM := closedExcision R M_s ZJ hMo hZJc hZJM n hM
  have hbf : Function.Bijective (Hm R NA MA forth_s hf n) :=
    Function.bijective_iff_has_inverse.2 ⟨Hm R MA NA back_s hg n,
      fun y => Hm_inv NA MA _ _ hf hg hbf_inv n y,
      fun y => Hm_inv MA NA _ _ hg hf hfb_inv n y⟩
  have hbI := iota_bij_strata SA hv s1 R D I J hIJ x1 n hmI
  have hbJ := iota_bij_strata SA hv s1 R D J J (Finset.Subset.refl J) x1 n hmJ
  have key : ∀ y,
      Hm R _ _ (strataDeformMap SA hv s1 D I J hIJ (Finset.Subset.refl J) (Finset.Subset.refl J)) hdm n
        (Hm R ZIᶜ _ (iotaStrata SA hv s1 D I J) hmI n
          (Hm R NA ZIᶜ (incl N_s) hN n y)) =
      Hm R ZJᶜ _ (iotaStrata SA hv s1 D J J) hmJ n
        (Hm R MA ZJᶜ (incl M_s) hM n (Hm R NA MA forth_s hf n y)) := by
    intro y
    rw [Hm_comp, Hm_comp, Hm_comp, Hm_comp]
    refine Hm_homotopy NA (strataSupport SA hv s1 D J J (ptK x1))ᶜ n slide_s _ _
      (fun w => ?_) (fun w => ?_) (fun w hw s h => hw (mem_zset_of_slide L0 (toN w) s h)) _ _ y
    · refine Subtype.ext (Subtype.ext (Eq.trans ?_ (slide_zero L0 (toN w)).symm))
      refine Prod.ext rfl (Prod.ext rfl ?_)
      exact (A1.compatible.1 J _ _).1
        (VA.deform_foot_proj A1 I J hIJ (Finset.Subset.refl J) (Finset.Subset.refl J) w.val.val.val)
    · rfl
  have h1 : Function.Bijective
      ((Hm R _ _ (strataDeformMap SA hv s1 D I J hIJ (Finset.Subset.refl J) (Finset.Subset.refl J)) hdm n) ∘
        ((Hm R ZIᶜ _ (iotaStrata SA hv s1 D I J) hmI n) ∘
          (Hm R NA ZIᶜ (incl N_s) hN n))) := by
    exact Eq.mpr (congrArg Function.Bijective (funext key)) (hbJ.comp (hbM.comp hbf))
  exact (Function.Bijective.of_comp_iff _ (hbI.comp hbN)).1 h1

/-- Left-grow transfer `(I, J) → (J, J)` in `strataDiagram` is a quasi-isomorphism in all degrees. -/
theorem leftGrow_quasiIso_strata (D : Set S)
    (hU : GA.UnitsAt (closedAtlas SA hv s1).lab R)
    (I J : Finset ι) (hIJ : I ⊆ J)
    (x1 : ↥(closedStratum SA.baseStrata s1))
    (hxI : x1 ∈ (closedAtlas SA hv s1).regularImage I) :
    HA.isQuasiIso ((strataDiagram SA hv s1 R D hU (ptK x1)).map
      hIJ (Finset.Subset.refl J) hIJ (Finset.Subset.refl J)) := by
  let A1 := closedAtlas SA hv s1
  let m0 : ℤ := SA.baseStrata.dim s1 + (GA.dimE SA.atlas.lab Finset.univ : ℤ)
  refine isQuasiIso_smul_regrade_of_bijective R m0
    (VA.transitionWeight A1.lab R hU J J) (VA.transitionWeight_unit A1.lab R hU J J)
    (strataChainTransfer SA hv s1 R D I J hIJ (Finset.Subset.refl J) (Finset.Subset.refl J) (ptK x1))
    (fun n => ?_)
  obtain ⟨e⟩ := obsLine_free A1.lab Finset.univ R
  let θ : Module.Dual R (GA.ObsLine A1.lab Finset.univ R) ≃ₗ[R] R :=
    e.symm.dualMap.trans (LinearMap.ringLmapEquivSelf R R R)
  have hu := unit_card A1 R hU
  let raw := strataRawTransfer SA hv s1 R D I J hIJ (Finset.Subset.refl J) (Finset.Subset.refl J) (ptK x1)
  let tw := strataChainTransfer SA hv s1 R D I J hIJ (Finset.Subset.refl J) (Finset.Subset.refl J) (ptK x1)
  let inI := fixedIncl R A1.lab Finset.univ _ (strataChainAct SA hv s1 R D I J (ptK x1)) θ
  let inJ := fixedIncl R A1.lab Finset.univ _ (strataChainAct SA hv s1 R D J J (ptK x1)) θ
  let avI := fixedAvg R A1.lab Finset.univ _ (strataChainAct SA hv s1 R D I J (ptK x1)) θ
    (strataChainAct_mul SA hv s1 R D I J (ptK x1)) hu
  let avJ := fixedAvg R A1.lab Finset.univ _ (strataChainAct SA hv s1 R D J J (ptK x1)) θ
    (strataChainAct_mul SA hv s1 R D J J (ptK x1)) hu
  have hn1 : tw ≫ inJ = inI ≫ raw :=
    fixedIncl_naturality R A1.lab Finset.univ _ _ _ _ raw θ
      (strataChain_natural SA hv s1 R D I J hIJ (Finset.Subset.refl J) (Finset.Subset.refl J) (ptK x1))
  have hn2 : avI ≫ tw = raw ≫ avJ :=
    fixedAvg_naturality R A1.lab Finset.univ _ _ _ _ raw θ
      (strataChainAct_mul SA hv s1 R D I J (ptK x1)) hu
      (strataChain_natural SA hv s1 R D I J hIJ (Finset.Subset.refl J) (Finset.Subset.refl J) (ptK x1))
      (strataChainAct_mul SA hv s1 R D J J (ptK x1))
  have hiaI : inI ≫ avI = 𝟙 _ := fixedIncl_avg R A1.lab Finset.univ _ _ θ
    (strataChainAct_mul SA hv s1 R D I J (ptK x1)) hu
  have hiaJ : inJ ≫ avJ = 𝟙 _ := fixedIncl_avg R A1.lab Finset.univ _ _ θ
    (strataChainAct_mul SA hv s1 R D J J (ptK x1)) hu
  have hdm : Set.MapsTo (strataDeformMap SA hv s1 D I J hIJ (Finset.Subset.refl J) (Finset.Subset.refl J))
      (strataSupport SA hv s1 D I J (ptK x1))ᶜ
      (strataSupport SA hv s1 D J J (ptK x1))ᶜ := fun p hp h =>
    hp ((VA.deformMap_mem_supp_iff A1 I J hIJ (Finset.Subset.refl J) (Finset.Subset.refl J) (ptK x1) p.val).1 h)
  have hraw : Function.Bijective (HomologicalComplex.homologyMap raw n) :=
    raw_bij_grow_strata SA hv s1 R D I J hIJ x1 hxI n hdm
  have happ : ∀ {P Q S' : ChainComplex (ModuleCat.{0} R) ℕ} (f : P ⟶ Q) (g : Q ⟶ S')
      (v : P.homology n), HomologicalComplex.homologyMap g n
        (HomologicalComplex.homologyMap f n v) = HomologicalComplex.homologyMap (f ≫ g) n v := by
    intro P Q S' f g v; rw [HomologicalComplex.homologyMap_comp]; rfl
  have hid : ∀ {P : ChainComplex (ModuleCat.{0} R) ℕ} (v : P.homology n),
      HomologicalComplex.homologyMap (𝟙 P) n v = v := by
    intro P v; rw [HomologicalComplex.homologyMap_id]; rfl
  refine ⟨?_, fun z => ?_⟩
  swap
  · obtain ⟨w, hw⟩ := hraw.2 (HomologicalComplex.homologyMap inJ n z)
    refine ⟨HomologicalComplex.homologyMap avI n w, ?_⟩
    change HomologicalComplex.homologyMap tw n (HomologicalComplex.homologyMap avI n w) = z
    refine (happ avI tw w).trans ?_
    rw [hn2]
    refine (happ raw avJ w).symm.trans ?_
    rw [hw]
    refine (happ inJ avJ z).trans ?_
    rw [hiaJ]; exact hid z
  refine (injective_iff_map_eq_zero (HomologicalComplex.homologyMap tw n).hom).2 fun v hv => ?_
  change HomologicalComplex.homologyMap tw n v = 0 at hv
  have h1 : HomologicalComplex.homologyMap raw n (HomologicalComplex.homologyMap inI n v) = 0 := by
    refine (happ inI raw v).trans ?_
    rw [← hn1]
    refine (happ tw inJ v).symm.trans ?_
    rw [hv, map_zero]
  have h2 : HomologicalComplex.homologyMap inI n v = 0 :=
    hraw.1 (h1.trans (map_zero (HomologicalComplex.homologyMap raw n).hom).symm)
  have h3 : HomologicalComplex.homologyMap avI n (HomologicalComplex.homologyMap inI n v) = v := by
    refine (happ inI avI v).trans ?_
    rw [hiaI]; exact hid v
  rw [← h3, h2, map_zero]

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCorner.QuotLeft

end
