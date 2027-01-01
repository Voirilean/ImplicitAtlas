import ImplicitAtlas.Specs.Full.EL.NormalizedElliptic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Representative.Basic
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.Basic
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op.Core
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up.SmoothSobolev

/-!
Three analytic facts used to compare the compact model of the linearized operator with the
operator of the chart: smooth compatible families are Sobolev sections, a weak solution which is
a.e. equal to a function differentiable off a finite set is computed classically, and a
continuous linear map out of a finite dimensional space is compact.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula

open MeasureTheory Set Filter
open ImplicitAtlas.Full.EL
open scoped ContDiff ENNReal Topology

/-- A family of chartwise `C^k` functions which transforms by the cocycle is a Sobolev
section. -/
lemma mem_sobolevSections_of_smooth {Surf A ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : ChartSystem Surf A) (T : BundleCocycle S ι) (k : ℕ) (p : ℝ≥0∞)
    (s : SectionFamily A ι) (hov : ∀ a b, IsOpen (S.overlap a b))
    (hs : ∀ a, ContDiffOn ℝ k (s a) (S.chart a).target)
    (hc : ∀ a b, ∀ y ∈ S.overlap a b,
      s b (S.change a b y) = Matrix.mulVec (T.trans a b ((S.chart a).symm y)) (s a y)) :
    s ∈ sobolevSections S T k p :=
  ⟨fun a b => ae_restrict_of_forall_mem (hov a b).measurableSet fun y hy => hc a b y hy,
   fun a i =>
    ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up.isChartSobolev_of_contDiffOn
      (S.isOpen_core a) (S.isOpen_target a) (S.relCompact_core a).1 (S.relCompact_core a).2
      (contDiffOn_pi.1 (hs a) i)⟩

lemma chartWeakDeriv_congr_right {U : Set PlaneCoord} (hU : IsOpen U) {v : PlaneCoord}
    {f g g' : PlaneCoord → ℝ} (h : chartWeakDeriv U v f g) (hg : EqOn g g' U) :
    chartWeakDeriv U v f g' := by
  refine ⟨h.1, ?_, fun φ hφ => ?_⟩
  · have h2 := h.2.1
    rw [locallyIntegrableOn_iff hU.isLocallyClosed] at h2 ⊢
    intro K hKU hK
    exact (h2 K hKU hK).congr_fun (fun x hx => hg (hKU hx)) hK.measurableSet
  · rw [h.2.2 φ hφ]
    congr 1
    refine integral_congr_ae (ae_restrict_of_forall_mem hU.measurableSet fun x hx => ?_)
    show g x * φ x = g' x * φ x
    rw [hg hx]

/-- If a `W^{k,2}` function solves `P v = η` weakly and agrees a.e. with a function `u` which is
differentiable off a finite set, then `η` is the classical expression of `P u` a.e. -/
theorem ae_eq_applySmooth {ι : Type} [Fintype ι] [DecidableEq ι] (P : ChartFirstOrder ι)
    {U : Set PlaneCoord} (hU : IsOpen U) (hP : P.SmoothEllipticOn U)
    {v η u : PlaneCoord → ι → ℝ} {k : ℕ} (hk : 6 ≤ k)
    (hv : IsChartSobolevVec U k 2 v) (h : P.WeakEquation U v η)
    {Z : Set PlaneCoord} (hZ : Z.Finite) (hu : ∀ y ∈ U, y ∉ Z → DifferentiableAt ℝ u y)
    (hvu : v =ᵐ[volume.restrict U] u) :
    η =ᵐ[volume.restrict U] P.applySmooth u := by
  have hcond : ChartSobolevPointwiseCondition k 1 2 := by
    have h6 : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    unfold ChartSobolevPointwiseCondition
    rw [h2, Nat.cast_one]
    linarith
  have hrep : ∀ i, HasChartCkRepresentative U 1 (fun x => v x i) := fun i =>
    ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Representative.representativeEmbedding
      U hU k 1 2 ⟨by norm_num, by norm_num⟩ hcond _ (hv i)
  choose F hF hFe using hrep
  let G : PlaneCoord → ι → ℝ := fun x i => F i x
  have hG : ContDiffOn ℝ (1 : ℕ) G U := contDiffOn_pi.2 hF
  have hvG : v =ᵐ[volume.restrict U] G := by
    have hall : ∀ᵐ x ∂volume.restrict U, ∀ i, v x i = F i x := ae_all_iff.2 hFe
    filter_upwards [hall] with x hx
    exact funext hx
  have hUZ : IsOpen (U \ Z) := hU.sdiff hZ.isClosed
  have heq : EqOn u G (U \ Z) :=
    Measure.eqOn_open_of_ae_eq (μ := volume)
      (ae_restrict_of_ae_restrict_of_subset diff_subset (hvu.symm.trans hvG)) hUZ
      (fun y hy => (hu y hy.1 hy.2).continuousAt.continuousWithinAt)
      (hG.continuousOn.mono diff_subset)
  have hd : ∀ (d : Fin 2) (i : ι), chartWeakDeriv U (planeDir d) (fun x => G x i)
      (fun x => fderiv ℝ G x (planeDir d) i) := by
    intro d i
    refine chartWeakDeriv_congr_right hU
      (ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up.chartWeakDeriv_of_contDiffOn
        hU hU subset_rfl (hF i) (planeDir d)) (fun x hx => ?_)
    have hdx : ∀ j, DifferentiableAt ℝ (F j) x := fun j =>
      ((hF j).differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hx)
    have hpi : fderiv ℝ G x = ContinuousLinearMap.pi fun j => fderiv ℝ (F j) x :=
      fderiv_pi hdx
    show fderiv ℝ (F i) x (planeDir d) = fderiv ℝ G x (planeDir d) i
    rw [hpi, ContinuousLinearMap.pi_apply]
  have hw : P.WeakEquation U G (P.applySmooth G) :=
    ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op.weakEquation_of_weakDeriv
      P hU hP G (fun d x => fderiv ℝ G x (planeDir d)) _ hd (Eventually.of_forall fun _ => rfl)
  have h' : P.WeakEquation U G η :=
    ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.weakEquation_congr
      P hU h hvG (EventuallyEq.refl _ η)
  refine (ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.weakEquation_unique
    P hU h' hw).trans ?_
  have hZ0 : ∀ᵐ y ∂volume.restrict U, y ∉ Z :=
    ae_restrict_of_ae (compl_mem_ae_iff.2 (hZ.measure_zero volume))
  filter_upwards [ae_restrict_mem hU.measurableSet, hZ0] with y hyU hyZ
  have hn : G =ᶠ[𝓝 y] u :=
    eventuallyEq_of_mem (hUZ.mem_nhds ⟨hyU, hyZ⟩) heq.symm
  unfold ChartFirstOrder.applySmooth
  rw [hn.fderiv_eq, hn.eq_of_nhds]

lemma isCompactOperator_of_properSpace {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [ProperSpace F] [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G) :
    IsCompactOperator L :=
  ⟨L '' Metric.closedBall 0 1, (isCompact_closedBall 0 1).image L.continuous,
    Filter.mem_of_superset (Metric.closedBall_mem_nhds 0 one_pos) (subset_preimage_image _ _)⟩

/-- A finite sum of rank one maps is compact. -/
lemma isCompactOperator_sum_smulRight {W Y κ : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Fintype κ] (lam : κ → W →L[ℝ] ℝ) (y : κ → Y) :
    IsCompactOperator (∑ k, (lam k).smulRight (y k) : W →L[ℝ] Y) := by
  have h : (∑ k, (lam k).smulRight (y k) : W →L[ℝ] Y) =
      (∑ k, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) k).smulRight (y k)).comp
        (ContinuousLinearMap.pi lam) := by
    ext w
    simp
  rw [h]
  exact (isCompactOperator_of_properSpace _).comp_clm _

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula

end
