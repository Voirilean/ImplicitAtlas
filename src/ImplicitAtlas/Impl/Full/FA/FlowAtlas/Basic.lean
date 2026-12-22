import ImplicitAtlas.Specs.Full.FA.FlowAtlas
import ImplicitAtlas.Impl.Full.FA.CoherentOrientation.Basic

/-!
Bridges between the FA03 sign `FA.flowSign` (`(−1)^{k+g}`, the sign of (7.2.4)–(7.2.5) in
Pardon's Definition 7.2.6, with factor position `k ∈ ℕ` and degree `g ∈ ℤ`), the FA03C sign
`FA.paritySign` and the graded shift sign `HA.shiftSign ℤ` of the `HA` layer, together with the
elementary properties of `flowSign` needed for the sign bookkeeping in the orientation laws.
-/

namespace ImplicitAtlas.Full.FA

/-- `flowSign k g` is the parity sign `paritySign ((k : ℤ) + g)` of FA03C (by definition). -/
theorem flowSign_eq_paritySign (k : ℕ) (g : ℤ) : flowSign k g = paritySign ((k : ℤ) + g) := rfl

/-- `flowSign k g` is the graded shift sign `(-1)^{HA.parityOf ((k : ℤ) + g)}` of the `HA` layer
(`FA ↔ HA` sign hook, through `paritySign_eq_shiftSign` of FA03C). -/
theorem flowSign_eq_shiftSign (k : ℕ) (g : ℤ) : flowSign k g = HA.shiftSign ℤ ((k : ℤ) + g) := by
  rw [flowSign_eq_paritySign]
  exact paritySign_eq_shiftSign _

/-- `flowSign k g ≠ 0`. -/
theorem flowSign_ne_zero (k : ℕ) (g : ℤ) : flowSign k g ≠ 0 := by
  rw [flowSign_eq_paritySign]
  exact paritySign_ne_zero _

/-- `flowSign k g` is its own inverse: `(−1)^{k+g} (−1)^{k+g} = 1`. -/
theorem flowSign_mul_self (k : ℕ) (g : ℤ) : flowSign k g * flowSign k g = 1 := by
  rw [flowSign_eq_paritySign]
  exact paritySign_mul_self _

/-- Multiplicativity in the factor position and in the degree:
`(−1)^{k₁+g₁} (−1)^{k₂+g₂} = (−1)^{(k₁+k₂)+(g₁+g₂)}`. -/
theorem flowSign_mul (k₁ k₂ : ℕ) (g₁ g₂ : ℤ) :
    flowSign k₁ g₁ * flowSign k₂ g₂ = flowSign (k₁ + k₂) (g₁ + g₂) := by
  have h : (((k₁ + k₂ : ℕ) : ℤ) + (g₁ + g₂)) = ((k₁ : ℤ) + g₁) + ((k₂ : ℤ) + g₂) := by
    push_cast
    ring
  rw [flowSign_eq_paritySign, flowSign_eq_paritySign, flowSign_eq_paritySign, h]
  exact (paritySign_mul _ _).symm

end ImplicitAtlas.Full.FA
