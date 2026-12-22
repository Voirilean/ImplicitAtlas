import Mathlib
import ImplicitAtlas.Specs.Full.AN.NeckDecay

/-!
# Basic facts for AN07-B: the standard complex structure, the asymptotic operator, the cylinder bound.

Elementary consequences of the definitions of `ImplicitAtlas.Full.AN.NeckDecay`:
`J_std² = −id` and `‖J_std x‖ = ‖x‖` (so `J_std` is an isometry for the sup norm on
`ℝ^{2n} = ℝ^n × ℝ^n`), the asymptotic operator `A_γ ξ = J (∂_t ξ + Γ ξ)` is ℝ-linear on differentiable
sections, the bound of C.11.1 (b) is symmetric under `s ↔ N − s`, `l ↔ r` and nonnegative, and the decay
estimates of C.11.1 are stable under enlarging the constant `c_k`.
-/

noncomputable section
namespace ImplicitAtlas.Full.AN
open MeasureTheory

/-! ### The standard complex structure on `ℝ^{2n}` -/

/-- `J_std² = −id`. -/
@[simp] theorem Jstd_comp_Jstd (n : ℕ) (x : NeckTarget n) : Jstd n (Jstd n x) = -x := rfl

/-- `J_std` is an isometry for the sup norm on `ℝ^{2n} = ℝ^n × ℝ^n`. -/
@[simp] theorem Jstd_norm (n : ℕ) (x : NeckTarget n) : ‖Jstd n x‖ = ‖x‖ := by
  simp [Jstd_apply, Prod.norm_def, norm_neg, max_comm]

/-- `J_std` sends the unit ball into itself. -/
theorem Jstd_ball (n : ℕ) {x : NeckTarget n} (hx : ‖x‖ < 1) : ‖Jstd n x‖ < 1 := by
  rw [Jstd_norm]; exact hx

section ConnectingCylinder
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ### The asymptotic operator is linear -/

/-- `A_γ (ξ + η) = A_γ ξ + A_γ η` at points where `ξ`, `η` are differentiable. -/
theorem asymptoticOperator_add (J Γ : ℝ → (V →L[ℝ] V)) (ξ η : ℝ → V) (t : ℝ)
    (hξ : DifferentiableAt ℝ ξ t) (hη : DifferentiableAt ℝ η t) :
    asymptoticOperator J Γ (ξ + η) t = asymptoticOperator J Γ ξ t + asymptoticOperator J Γ η t := by
  have h : deriv (ξ + η) t = deriv ξ t + deriv η t := deriv_add hξ hη
  have h' : (ξ + η) t = ξ t + η t := rfl
  simp only [asymptoticOperator, h, h', map_add]
  abel

/-- `A_γ (c • ξ) = c • A_γ ξ` at points where `ξ` is differentiable. -/
theorem asymptoticOperator_const_smul (J Γ : ℝ → (V →L[ℝ] V)) (ξ : ℝ → V) (c : ℝ) (t : ℝ)
    (hξ : DifferentiableAt ℝ ξ t) :
    asymptoticOperator J Γ (c • ξ) t = c • asymptoticOperator J Γ ξ t := by
  have h1 := deriv_const_smul c hξ
  show J t (deriv (fun y => c • ξ y) t + Γ t (c • ξ t)) = c • J t (deriv ξ t + Γ t (ξ t))
  rw [h1]
  simp only [map_add, _root_.map_smul, smul_add]

/-- `A_γ 0 = 0`. -/
@[simp] theorem asymptoticOperator_zero (J Γ : ℝ → (V →L[ℝ] V)) :
    asymptoticOperator J Γ 0 = 0 := by
  funext t
  have h0 : deriv (𝕜 := ℝ) (0 : ℝ → V) t = 0 := deriv_const (c := (0 : V)) (𝕜 := ℝ) t
  simp [asymptoticOperator, h0]

/-! ### Nonnegativity and symmetry of the bounds -/

/-- The bound of C.11.1 (b) is symmetric under `s ↔ N − s`, `l ↔ r`. -/
theorem cylinderBound_symm (μ δ s N l r : ℝ) :
    cylinderBound μ δ s N l r = cylinderBound μ δ (N - s) N r l := by
  simp only [cylinderBound, sub_sub_cancel]
  ring

theorem cylinderBound_nonneg (μ δ s N l r : ℝ) (hl : 0 ≤ l) (hr : 0 ≤ r) :
    0 ≤ cylinderBound μ δ s N l r :=
  add_nonneg (mul_nonneg (Real.exp_pos _).le hl) (mul_nonneg (Real.exp_pos _).le hr)

theorem neckBoundaryEnergy_nonneg (n : ℕ) (u : ℝ × ℝ → NeckTarget n) (R : ℝ) :
    0 ≤ neckBoundaryEnergy n u R :=
  add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)

omit [NormedSpace ℝ V] in
theorem cylinderL2Norm_nonneg (ξ : ℝ → V) : 0 ≤ cylinderL2Norm ξ :=
  Real.sqrt_nonneg _

/-! ### The decay estimates are stable under enlarging the constant -/

theorem HasHalfLineDecay.mono {ξ : ℝ × ℝ → V} {μ δ : ℝ} {k : ℕ} {c c' : ℝ}
    (h : HasHalfLineDecay ξ μ δ k c) (hc : c ≤ c') : HasHalfLineDecay ξ μ δ k c' := by
  intro t s hs
  refine le_trans (h t s hs) ?_
  simp only [mul_assoc]
  exact mul_le_mul_of_nonneg_right hc (mul_nonneg (Real.exp_pos _).le (cylinderL2Norm_nonneg _))

theorem HasNegativeHalfLineDecay.mono {ξ : ℝ × ℝ → V} {μ δ : ℝ} {k : ℕ} {c c' : ℝ}
    (h : HasNegativeHalfLineDecay ξ μ δ k c) (hc : c ≤ c') : HasNegativeHalfLineDecay ξ μ δ k c' := by
  intro t s hs
  refine le_trans (h t s hs) ?_
  simp only [mul_assoc]
  exact mul_le_mul_of_nonneg_right hc (mul_nonneg (Real.exp_pos _).le (cylinderL2Norm_nonneg _))

theorem HasIntervalDecay.mono {ξ : ℝ × ℝ → V} {μ δ : ℝ} {k : ℕ} {c c' N : ℝ}
    (h : HasIntervalDecay ξ μ δ k c N) (hc : c ≤ c') : HasIntervalDecay ξ μ δ k c' N := by
  intro t s hs hsN
  refine le_trans (h t s hs hsN) ?_
  exact mul_le_mul_of_nonneg_right hc
    (cylinderBound_nonneg μ δ s N _ _ (cylinderL2Norm_nonneg _) (cylinderL2Norm_nonneg _))

/-- The bound of C.11.1 (b) specialized at the left end `s = 0`: `‖ξ (·, 0)‖_{L²} + e^{−μ δ N} ‖ξ (·, N)‖_{L²}`. -/
theorem cylinderBound_zero (μ δ N l r : ℝ) : cylinderBound μ δ 0 N l r = l + Real.exp (-μ * δ * N) * r := by
  simp [cylinderBound]

end ConnectingCylinder

end ImplicitAtlas.Full.AN
end
