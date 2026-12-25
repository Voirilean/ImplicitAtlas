import Mathlib
import ImplicitAtlas.Specs.Full.EL.EllipticLocal
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Fourier.Plane.Defs
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Fourier.OneD.Basic

/-!
# Fubini–Tonelli on the plane in the coordinates `planePt`

The map `x ↦ (x 0, x 1)` is a measure preserving equivalence from `PlaneCoord` to `ℝ × ℝ` with
inverse `(a, b) ↦ planePt a b`.  Tonelli and Fubini on the plane follow, and the plane Fourier
transform is an iterated one-dimensional transform (Folland, *Real Analysis*, Theorems 2.37,
2.39 and 8.22).
-/

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Fourier

open MeasureTheory
open Real
open ImplicitAtlas.Full.EL

/-- The coordinates of a point of the plane, as a measurable equivalence. -/
noncomputable def planeCoordEquiv : PlaneCoord ≃ᵐ ℝ × ℝ :=
  (EuclideanSpace.measurableEquiv (Fin 2)).trans MeasurableEquiv.finTwoArrow

lemma measurePreserving_planeCoordEquiv :
    MeasurePreserving planeCoordEquiv (volume : Measure PlaneCoord)
      (volume : Measure (ℝ × ℝ)) :=
  (volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_measurableEquiv (Fin 2))

lemma planeCoordEquiv_planePt (a b : ℝ) : planeCoordEquiv (planePt a b) = (a, b) := by
  have h0 : planePt a b 0 = a := by
    simp [planePt, planeDir, EuclideanSpace.single_apply]
  have h1 : planePt a b 1 = b := by
    simp [planePt, planeDir, EuclideanSpace.single_apply]
  exact Prod.ext h0 h1

lemma planeCoordEquiv_symm_apply (p : ℝ × ℝ) : planeCoordEquiv.symm p = planePt p.1 p.2 := by
  have h := planeCoordEquiv.symm_apply_apply (planePt p.1 p.2)
  rwa [planeCoordEquiv_planePt] at h

lemma measurePreserving_planeCoordEquiv_symm :
    MeasurePreserving planeCoordEquiv.symm ((volume : Measure ℝ).prod volume)
      (volume : Measure PlaneCoord) :=
  measurePreserving_planeCoordEquiv.symm planeCoordEquiv

/-- **Tonelli on the plane** in the coordinates `planePt`. -/
theorem plane_lintegral_iterated {F : PlaneCoord → ℝ} (hF : Measurable F) :
    ∫⁻ x, ENNReal.ofReal (F x) ∂volume =
      ∫⁻ a, ∫⁻ b, ENNReal.ofReal (F (planePt a b)) ∂volume ∂volume := by
  have hg : Measurable fun x => ENNReal.ofReal (F x) := ENNReal.measurable_ofReal.comp hF
  have h := measurePreserving_planeCoordEquiv_symm.lintegral_comp hg
  rw [← h, lintegral_prod]
  · simp only [planeCoordEquiv_symm_apply]
  · exact (hg.comp planeCoordEquiv.symm.measurable).aemeasurable

/-- **Fubini on the plane** in the coordinates `planePt`. -/
theorem plane_integral_iterated {F : PlaneCoord → ℝ} (hF : Integrable F volume) :
    ∫ x, F x ∂volume = ∫ a, ∫ b, F (planePt a b) ∂volume ∂volume := by
  have hm := measurePreserving_planeCoordEquiv_symm
  have hi : Integrable (fun p => F (planeCoordEquiv.symm p))
      ((volume : Measure ℝ).prod volume) :=
    (hm.integrable_comp_emb planeCoordEquiv.symm.measurableEmbedding).2 hF
  rw [← hm.integral_comp planeCoordEquiv.symm.measurableEmbedding F, integral_prod _ hi]
  simp only [planeCoordEquiv_symm_apply]

/-- Fubini on the plane for complex valued functions. -/
private lemma plane_integral_iterated_complex {F : PlaneCoord → ℂ} (hF : Integrable F volume) :
    ∫ x, F x ∂volume = ∫ b, ∫ a, F (planePt a b) ∂volume ∂volume := by
  have hm := measurePreserving_planeCoordEquiv_symm
  have hi : Integrable (fun p => F (planeCoordEquiv.symm p))
      ((volume : Measure ℝ).prod volume) :=
    (hm.integrable_comp_emb planeCoordEquiv.symm.measurableEmbedding).2 hF
  rw [← hm.integral_comp planeCoordEquiv.symm.measurableEmbedding F, integral_prod_symm _ hi]
  simp only [planeCoordEquiv_symm_apply]

/-- **The plane Fourier transform is an iterated one-dimensional transform.** -/
theorem planeFourier_iterated {v : PlaneCoord → ℝ}
    (hv : Integrable (fun x => (v x : ℂ)) volume) (ξ : PlaneCoord) :
    planeFourier v ξ =
      fourier1D (fun b => fourier1D (fun a => (v (planePt a b) : ℂ)) (ξ 0)) (ξ 1) := by
  unfold planeFourier fourier1D
  rw [plane_integral_iterated_complex (integrable_planeFourier_integrand hv ξ)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun b => ?_)
  simp only
  rw [← integral_mul_left]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  have h0 : planePt a b 0 = a := congrArg Prod.fst (planeCoordEquiv_planePt a b)
  have h1 : planePt a b 1 = b := congrArg Prod.snd (planeCoordEquiv_planePt a b)
  have hs : (∑ d, planePt a b d * ξ d : ℝ) = a * ξ 0 + b * ξ 1 := by
    rw [Fin.sum_univ_two, h0, h1]
  simp only [hs]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Fourier
