import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Lightweight Complex Measure and Norm Helpers

Isolates `volume.InnerRegularCompactLTTop` on `ℂ` away from manifold/charted-space typeclass
graphs so downstream modules obtain the instance immediately without typeclass search blowup.
-/

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitInteriorEquation

theorem complex_volume_innerRegularCompactLTTop :
    (MeasureTheory.volume : MeasureTheory.Measure ℂ).InnerRegularCompactLTTop :=
  inferInstance

theorem complex_norm_le_abs_re_add_abs_im (z : ℂ) : ‖z‖ ≤ |z.re| + |z.im| := by
  calc ‖z‖ = ‖(z.re : ℂ) + (z.im : ℂ) * Complex.I‖ := congrArg norm (Complex.re_add_im z).symm
    _ ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = |z.re| + |z.im| := by simp [norm_mul, Complex.norm_real]

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitInteriorEquation
