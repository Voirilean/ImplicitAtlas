import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Compare.Defs
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.Basic
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op.Core
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up.SmoothSobolev

/-!
# Sobolev section membership, weak-to-classical operators, and finite-rank compactness
-/

noncomputable section

open scoped ContDiff Topology ENNReal
open Set Filter MeasureTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Compare

set_option maxHeartbeats 1200000

/-- A smooth compatible family on `B.bundle` lies in `sobolevSections`. -/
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

/-- If `v ∈ W^{k,2}` solves `P v = η` weakly and agrees a.e. with a `C¹` function `u`,
then `η = P.applySmooth u` a.e. -/
theorem ae_eq_applySmooth_of_contDiffOn {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : ChartFirstOrder ι) {U : Set PlaneCoord} (hU : IsOpen U) (hP : P.SmoothEllipticOn U)
    {v η u : PlaneCoord → ι → ℝ} (hu : ContDiffOn ℝ 1 u U)
    (h : P.WeakEquation U v η) (hvu : v =ᵐ[volume.restrict U] u) :
    η =ᵐ[volume.restrict U] P.applySmooth u := by
  have hd : ∀ (d : Fin 2) (i : ι), chartWeakDeriv U (planeDir d) (fun x => u x i)
      (fun x => fderiv ℝ u x (planeDir d) i) := by
    intro d i
    have hwd := ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up.chartWeakDeriv_of_contDiffOn
      hU hU subset_rfl (contDiffOn_pi.1 hu i) (planeDir d)
    have hEq : EqOn (fun x => fderiv ℝ (fun y => u y i) x (planeDir d))
        (fun x => fderiv ℝ u x (planeDir d) i) U := by
      intro x hx
      have hdx : ∀ j, DifferentiableAt ℝ (fun y => u y j) x := fun j =>
        ((contDiffOn_pi.1 hu j).differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hx)
      have hpi : fderiv ℝ u x = ContinuousLinearMap.pi fun j => fderiv ℝ (fun y => u y j) x :=
        fderiv_pi hdx
      dsimp only
      rw [hpi, ContinuousLinearMap.pi_apply]
    refine ⟨hwd.1, ?_, fun φ hφ => ?_⟩
    · have h2 := hwd.2.1
      rw [locallyIntegrableOn_iff hU.isLocallyClosed] at h2 ⊢
      intro K hKU hK
      exact (h2 K hKU hK).congr_fun (fun x hx => hEq (hKU hx)) hK.measurableSet
    · rw [hwd.2.2 φ hφ]
      congr 1
      refine integral_congr_ae (ae_restrict_of_forall_mem hU.measurableSet fun x hx => ?_)
      have hx' := hEq hx
      dsimp only at hx'
      show fderiv ℝ (fun y => u y i) x (planeDir d) * φ x = fderiv ℝ u x (planeDir d) i * φ x
      rw [hx']
  have hw : P.WeakEquation U u (P.applySmooth u) :=
    ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op.weakEquation_of_weakDeriv
      P hU hP u (fun d x => fderiv ℝ u x (planeDir d)) _ hd (Eventually.of_forall fun _ => rfl)
  have h' : P.WeakEquation U u η :=
    ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.weakEquation_congr
      P hU h hvu (EventuallyEq.refl _ η)
  exact ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.weakEquation_unique P hU h' hw

lemma isCompactOperator_of_properSpace {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [ProperSpace F] [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G) :
    IsCompactOperator L :=
  ⟨L '' Metric.closedBall 0 1, (isCompact_closedBall 0 1).image L.continuous,
    Filter.mem_of_superset (Metric.closedBall_mem_nhds 0 one_pos) (subset_preimage_image _ _)⟩

/-- A finite sum of rank-one continuous linear maps is compact. -/
lemma isCompactOperator_sum_smulRight {W Y κ : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Fintype κ] (lam : κ → W →L[ℝ] ℝ) (y : κ → Y) :
    IsCompactOperator (∑ k, (lam k).smulRight (y k) : W →L[ℝ] Y) := by
  have h : (∑ k, (lam k).smulRight (y k) : W →L[ℝ] Y) =
      (∑ k, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) k).smulRight (y k)).comp
        (ContinuousLinearMap.pi lam) := by
    ext w; simp
  rw [h]
  exact (isCompactOperator_of_properSpace _).comp_clm _

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Compare
end
