import Mathlib

noncomputable section
open scoped Topology Real
open Set Filter TopologicalSpace
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {F : Type*} (P : Equiv.Perm F)

theorem perm_iterate (n : ℕ) (i : F) : (P ^ n) i = (P : F → F)^[n] i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ,Function.iterate_succ_apply]
    exact ih (P i)

def degreeAt (i : F) := Function.minimalPeriod (P : F → F) i

theorem degreeAt_pos [Finite F] (i : F) : 0 < degreeAt P i := by
  have h : Function.IsPeriodicPt (P : F → F) (orderOf P) i := by
    change (P : F → F)^[orderOf P] i = i
    rw [← perm_iterate,pow_orderOf_eq_one]
    rfl
  exact h.minimalPeriod_pos (orderOf_pos P)

theorem power_return (n : ℕ) (i : F) : (P ^ n) i = i ↔ degreeAt P i ∣ n := by
  constructor
  · intro h
    rw [perm_iterate] at h
    exact Function.IsPeriodicPt.minimalPeriod_dvd
      (show Function.IsPeriodicPt (P : F → F) n i from h)
  rintro ⟨k,rfl⟩
  have he : (P ^ degreeAt P i) i = i := by
    rw [perm_iterate]
    exact Function.isPeriodicPt_minimalPeriod _ _
  rw [pow_mul]
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ]
    change ((P ^ degreeAt P i) ^ k) ((P ^ degreeAt P i) i) = _
    rw [he,ih]

theorem zpower_return (k : ℤ) (i : F) : (P ^ k) i = i ↔ (degreeAt P i : ℤ) ∣ k := by
  have h : ∀ n : ℕ, (P ^ (n : ℤ)) i = i ↔ (degreeAt P i : ℤ) ∣ (n : ℤ) := by
    intro n
    rw [zpow_natCast,power_return]
    norm_cast
  cases k with
  | ofNat n => exact h n
  | negSucc n =>
    change (P ^ (-((n + 1 : ℕ) : ℤ))) i = i ↔ _ ∣ -((n+1 : ℕ) : ℤ)
    rw [zpow_neg,dvd_neg,← h]
    let Q := P ^ ((n+1 : ℕ) : ℤ)
    change Q.symm i = i ↔ Q i = i
    rw [Equiv.symm_apply_eq,eq_comm]

def shift (k : ℤ) (z : ℂ) := z + (k : ℂ) * (2 * Real.pi * Complex.I)

theorem exp_shift (k : ℤ) (z : ℂ) : Complex.exp (shift k z) = Complex.exp z :=
  Complex.exp_periodic.int_mul k z

theorem shift_iff {z w : ℂ} :
    Complex.exp z = Complex.exp w ↔ ∃ k : ℤ, z = shift k w :=
  Complex.exp_eq_exp_iff_exists_int

theorem shift_add (m n : ℤ) (z : ℂ) :
    shift (m+n) z = shift m (shift n z) := by
  simp only [shift,Int.cast_add]
  ring

@[simp] theorem shift_zero (z : ℂ) : shift 0 z = z := by simp [shift]

theorem shift_cont (k : ℤ) : Continuous (shift k) := continuous_id.add continuous_const

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
