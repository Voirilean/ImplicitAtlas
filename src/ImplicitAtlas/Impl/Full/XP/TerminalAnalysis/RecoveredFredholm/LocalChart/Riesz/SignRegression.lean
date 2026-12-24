import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Riesz.Basic

/-!
# Sign regression for the planar Riesz representation formula

The first statement of card `PR_ANALYSIS_EL2-LC-R1` carried the prefactor `-(2π)⁻¹`.  That is
false: the kernel `(x - z) / ‖x - z‖²` points from `z` towards `x`, so for a bump centred at `x`
the integrand `Dg(z) (K (x - z))` is nonnegative along each ray and its integral equals `2π g x`.
The two signs therefore differ by `2 g x`, which is nonzero as soon as `g x ≠ 0`.

This file machine checks both signs against a nonzero `C^∞` bump with compact support (a Mathlib
`ContDiffBump` centred at the origin): the positive prefactor `(2π)⁻¹` is `rieszRepresentation`,
the negative prefactor is refuted by `not_wrongSignRepresentation`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Riesz

open MeasureTheory Metric Set Filter
open ImplicitAtlas.Full.EL

/-! ### The wrong sign -/

/-- The representation formula with the **wrong** (negative) prefactor, exactly as it appeared
in the original statement of `PR_ANALYSIS_EL2-LC-R1`. -/
def WrongSignRepresentation : Prop :=
  ∀ g : PlaneCoord → ℝ, ContDiff ℝ 1 g → HasCompactSupport g → ∀ x : PlaneCoord,
    g x = -(1 / (2 * Real.pi)) *
      ∫ z, fderiv ℝ g z ((‖x - z‖ ^ 2)⁻¹ • (x - z)) ∂volume

/-- The correct formula evaluates the kernel integral: it is `2π g x`, with the sign of `g x`. -/
theorem integral_kernel_eq_two_pi_mul (g : PlaneCoord → ℝ) (hg : ContDiff ℝ 1 g)
    (hgcs : HasCompactSupport g) (x : PlaneCoord) :
    ∫ z, fderiv ℝ g z ((‖x - z‖ ^ 2)⁻¹ • (x - z)) ∂volume = 2 * Real.pi * g x := by
  rw [rieszRepresentation g hg hgcs x, ← mul_assoc, one_div, mul_inv_cancel₀ (by positivity),
    one_mul]

/-- Consequently the wrong-sign right-hand side is `-g x`, never `g x` unless `g x = 0`. -/
theorem wrongSign_rhs_eq_neg (g : PlaneCoord → ℝ) (hg : ContDiff ℝ 1 g)
    (hgcs : HasCompactSupport g) (x : PlaneCoord) :
    -(1 / (2 * Real.pi)) *
      ∫ z, fderiv ℝ g z ((‖x - z‖ ^ 2)⁻¹ • (x - z)) ∂volume = -g x := by
  rw [neg_mul, rieszRepresentation g hg hgcs x]

/-- **The old negative sign is refuted** by any compactly supported `C¹` function that does not
vanish at the reference point: the two prefactors would force `g x = -g x`. -/
theorem not_wrongSignRepresentation_of_ne_zero (g : PlaneCoord → ℝ) (hg : ContDiff ℝ 1 g)
    (hgcs : HasCompactSupport g) (x : PlaneCoord) (hgx : g x ≠ 0) :
    ¬ WrongSignRepresentation := by
  intro h
  have h1 : g x = -g x := (h g hg hgcs x).trans (wrongSign_rhs_eq_neg g hg hgcs x)
  have h2 : g x = 0 := by linarith
  exact hgx h2

/-! ### A nonzero smooth compactly supported bump -/

/-- The Mathlib `C^∞` bump centred at the origin with radii `1 < 2`: it equals `1` on the unit
ball, is nonnegative everywhere, and vanishes outside the ball of radius `2`. -/
def regressionBump : ContDiffBump (0 : PlaneCoord) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The bump does not vanish at its centre: the centre lies in its support. -/
theorem regressionBump_nonzero : (regressionBump : PlaneCoord → ℝ) 0 ≠ 0 := by
  have h1 : (0 : PlaneCoord) ∈ Function.support (regressionBump : PlaneCoord → ℝ) := by
    rw [ContDiffBump.support_eq]
    exact mem_ball_self (lt_trans zero_lt_one regressionBump.rIn_lt_rOut)
  exact mem_setOf.1 h1

/-- **The old negative prefactor is false**, refuted by the nonzero `C^∞` compactly supported
bump `regressionBump` at its centre. -/
theorem not_wrongSignRepresentation : ¬ WrongSignRepresentation :=
  not_wrongSignRepresentation_of_ne_zero (regressionBump : PlaneCoord → ℝ)
    regressionBump.contDiff regressionBump.hasCompactSupport 0 regressionBump_nonzero

/-! ### The correct sign -/

/-- **The correct positive prefactor** `(2π)⁻¹`: the regression anchor, i.e. `rieszRepresentation`
with the two sides swapped. -/
theorem rieszRepresentation_positive (g : PlaneCoord → ℝ) (hg : ContDiff ℝ 1 g)
    (hgcs : HasCompactSupport g) (x : PlaneCoord) :
    (1 / (2 * Real.pi)) *
      ∫ z, fderiv ℝ g z ((‖x - z‖ ^ 2)⁻¹ • (x - z)) ∂volume = g x :=
  (rieszRepresentation g hg hgcs x).symm

/-- At the centre of the bump the kernel integral is exactly `2π` times the (nonzero) value of the
bump, so the correct right-hand side evaluates to `regressionBump 0` and the wrong one to
`-regressionBump 0`. -/
theorem regressionBump_rightSign :
    (1 / (2 * Real.pi)) *
      ∫ z, fderiv ℝ (regressionBump : PlaneCoord → ℝ) z
        ((‖(0 : PlaneCoord) - z‖ ^ 2)⁻¹ • ((0 : PlaneCoord) - z)) ∂volume =
      (regressionBump : PlaneCoord → ℝ) 0 :=
  rieszRepresentation_positive _ regressionBump.contDiff regressionBump.hasCompactSupport 0

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Riesz
