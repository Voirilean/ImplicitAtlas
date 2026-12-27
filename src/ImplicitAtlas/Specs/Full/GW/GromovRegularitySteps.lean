import Mathlib

/-!
# The two analytic steps behind regularity at a puncture

McDuff–Salamon, *J-holomorphic curves and symplectic topology* (2nd ed.),
proof of Theorem 4.1.2 and Theorem B.4.1, written in a coordinate chart: `E` is the
chart model, `A y` the almost complex structure at the point `y`, and the
Cauchy–Riemann equation reads `∂ₜv = A(v) ∂ₛv` on a disc of the complex plane.
-/

noncomputable section
open scoped ContDiff

namespace ImplicitAtlas.Full.GW

/-- A continuous solution on the unit disc, smooth off the origin, whose derivative
is bounded by `C ‖z‖ ^ (β - 1)` with `β > 0`, is `C¹` near the origin. -/
def PunctureRegularityC1 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (A : E → E →L[ℝ] E) (V : Set E), IsOpen V → ContDiffOn ℝ ∞ A V →
    (∀ y ∈ V, ∀ w : E, A y (A y w) = -w) →
    ∀ v : ℂ → E, ContinuousOn v (Metric.ball 0 1) → Set.MapsTo v (Metric.ball 0 1) V →
    ContDiffOn ℝ ∞ v (Metric.ball 0 1 \ {0}) →
    (∀ z ∈ Metric.ball (0 : ℂ) 1 \ {0},
      fderiv ℝ v z Complex.I = A (v z) (fderiv ℝ v z 1)) →
    (∃ C β : ℝ, 0 < β ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1 \ {0},
      ‖fderiv ℝ v z‖ ≤ C * ‖z‖ ^ (β - 1)) →
    ∃ r : ℝ, 0 < r ∧ ContDiffOn ℝ 1 v (Metric.ball 0 r)

/-- A `C¹` solution of the equation with smooth coefficients is smooth near the origin. -/
def C1SolutionSmooth : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (A : E → E →L[ℝ] E) (V : Set E), IsOpen V → ContDiffOn ℝ ∞ A V →
    (∀ y ∈ V, ∀ w : E, A y (A y w) = -w) →
    ∀ v : ℂ → E, Set.MapsTo v (Metric.ball 0 1) V → ContDiffOn ℝ 1 v (Metric.ball 0 1) →
    (∀ z ∈ Metric.ball (0 : ℂ) 1, fderiv ℝ v z Complex.I = A (v z) (fderiv ℝ v z 1)) →
    ∃ r : ℝ, 0 < r ∧ ContDiffOn ℝ ∞ v (Metric.ball 0 r)

end ImplicitAtlas.Full.GW
