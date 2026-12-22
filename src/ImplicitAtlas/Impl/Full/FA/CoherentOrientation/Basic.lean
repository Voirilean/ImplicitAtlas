import ImplicitAtlas.Specs.Full.FA.CoherentOrientation
import ImplicitAtlas.Specs.Full.HA.GradedCoefficients

/-!
Elementary lemmas on `FA.paritySign` (`(−1)^k`, the signs `(−1)^{k+gr(p)}` of (7.2.4)–(7.2.5) in
Pardon, Definition 7.2.6) and its identification with `HA.shiftSign ℤ`, i.e. with the parity
`(−1)^{HA.parityOf k}` used by the graded coefficient complexes.
-/

namespace ImplicitAtlas.Full.FA

theorem paritySign_ne_zero (k : ℤ) : paritySign k ≠ 0 := by
  unfold paritySign
  split <;> norm_num

theorem paritySign_zero : paritySign 0 = 1 := by
  norm_num [paritySign]

theorem paritySign_one : paritySign 1 = -1 := by
  norm_num [paritySign]

/-- `(−1)^{a+b} = (−1)^a (−1)^b`. -/
theorem paritySign_mul (a b : ℤ) : paritySign (a + b) = paritySign a * paritySign b := by
  unfold paritySign
  have h1 : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have h2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
  have h3 : (a + b) % 2 = (a % 2 + b % 2) % 2 := by omega
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h3, h1, h2] <;> norm_num

/-- `(−1)^{-k} = (−1)^k`. -/
theorem paritySign_neg (k : ℤ) : paritySign (-k) = paritySign k := by
  have h : (-k) % 2 = k % 2 := by omega
  simp [paritySign, h]

theorem paritySign_mul_self (k : ℤ) : paritySign k * paritySign k = 1 := by
  rw [← paritySign_mul]
  have h : (k + k) % 2 = 0 := by omega
  simp [paritySign, h]

/-- `FA.paritySign` is `HA.shiftSign ℤ`: the sign `(−1)^{HA.parityOf k}`. -/
theorem paritySign_eq_shiftSign (k : ℤ) : paritySign k = HA.shiftSign ℤ k := by
  have hk : k % 2 = 0 ∨ k % 2 = 1 := by omega
  have hcast : (k : ZMod 2) = ((k % 2 : ℤ) : ZMod 2) := by
    have h1 : ((k % 2 + 2 * (k / 2) : ℤ) : ZMod 2) = (k : ZMod 2) := by
      rw [show k % 2 + 2 * (k / 2) = k by omega]
    have h2 : ((2 : ℤ) : ZMod 2) = 0 := by decide
    rw [Int.cast_add, Int.cast_mul, h2, zero_mul, add_zero] at h1
    exact h1.symm
  simp only [HA.shiftSign, HA.parityOf, paritySign]
  rcases hk with hk | hk
  · have hcast0 : (k : ZMod 2) = 0 := by rw [hcast, hk, Int.cast_zero]
    rw [if_pos hcast0, if_pos hk]
  · have hk1 : ¬ (k : ZMod 2) = 0 := by
      rw [hcast, hk, Int.cast_one]
      exact (by decide : ¬ (1 : ZMod 2) = 0)
    have hk1' : ¬ (k % 2 : ℤ) = 0 := by
      rw [hk]
      exact (by decide : ¬ (1 : ℤ) = 0)
    rw [if_neg hk1, if_neg hk1']

end ImplicitAtlas.Full.FA
