import ImplicitAtlas.Specs.Full.GW.SmoothOrientStages

/-!
# Determinant Sign Units & Elementary Linear Algebra Helpers

Small shared utility module for `detSign : ℝ → ℤˣ`, `scaleUnit : ℤˣ → (ℤ ≃ₗ[ℤ] ℤ)`,
and inverse-determinant helpers for unit-determinant linear automorphisms.
-/

noncomputable section

open ImplicitAtlas.Full.GW.SmoothOrient

namespace ImplicitAtlas.Impl.Full.GW.AtlasOrientGeom

/-- Sign of a nonzero real number as a unit of `ℤ` (`1` if `0 < r`, else `-1`). -/
def detSign (r : ℝ) : ℤˣ := if 0 < r then 1 else -1

lemma detSign_pos {r : ℝ} (hr : 0 < r) : detSign r = 1 := if_pos hr

lemma detSign_neg {r : ℝ} (hr : r < 0) : detSign r = -1 := if_neg (not_lt.mpr hr.le)

lemma detSign_mul {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    detSign (a * b) = detSign a * detSign b := by
  rcases lt_or_gt_of_ne ha with h1 | h1 <;> rcases lt_or_gt_of_ne hb with h2 | h2
  · simp [detSign_pos (mul_pos_of_neg_of_neg h1 h2), detSign_neg h1, detSign_neg h2]
  · simp [detSign_neg (mul_neg_of_neg_of_pos h1 h2), detSign_neg h1, detSign_pos h2]
  · simp [detSign_neg (mul_neg_of_pos_of_neg h1 h2), detSign_pos h1, detSign_neg h2]
  · simp [detSign_pos (mul_pos h1 h2), detSign_pos h1, detSign_pos h2]

lemma detSign_inv {a : ℝ} (ha : a ≠ 0) : detSign a⁻¹ = detSign a := by
  rcases lt_or_gt_of_ne ha with h | h
  · rw [detSign_neg (inv_lt_zero.mpr h), detSign_neg h]
  · rw [detSign_pos (inv_pos.mpr h), detSign_pos h]

lemma detSign_mul_self_int (a : ℝ) : (detSign a : ℤ) * (detSign a : ℤ) = 1 := by
  rcases Int.units_eq_one_or (detSign a) with h | h <;> simp [h]

lemma detSign_mul_pos {a : ℝ} (ha : a ≠ 0) : 0 < ((detSign a : ℤ) : ℝ) * a := by
  rcases lt_or_gt_of_ne ha with h | h
  · rw [detSign_neg h]; simp; linarith
  · rw [detSign_pos h]; simpa

/-- Multiplication by a unit `u : ℤˣ` as a `ℤ`-linear equivalence `ℤ ≃ₗ[ℤ] ℤ`. -/
def scaleUnit (u : ℤˣ) : ℤ ≃ₗ[ℤ] ℤ where
  toFun v := (u : ℤ) * v
  invFun v := (u : ℤ) * v
  left_inv v := by rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  right_inv v := by rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  map_add' _ _ := mul_add _ _ _
  map_smul' c v := by simp [mul_left_comm]

lemma units_sq_real (u : ℤˣ) : ((u : ℤ) : ℝ) * ((u : ℤ) : ℝ) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

lemma units_sq_int (u : ℤˣ) : (u : ℤ) * (u : ℤ) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

lemma units_coe_ne_zero (u : ℤˣ) : ((u : ℤ) : ℝ) ≠ 0 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num

lemma units_eq_of_pos_mul {a b : ℤˣ} (h : (0 : ℝ) < ((a : ℤ) : ℝ) * ((b : ℤ) : ℝ)) :
    a = b := by
  rcases Int.units_eq_one_or a with rfl | rfl <;>
    rcases Int.units_eq_one_or b with rfl | rfl <;> norm_num at h ⊢

lemma detSign_eq_of_pos_mul {u : ℤˣ} {r : ℝ} (h : (0 : ℝ) < ((u : ℤ) : ℝ) * r) :
    detSign r = u := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp at h; exact detSign_pos h
  · simp at h; exact detSign_neg h

lemma det_symm_eq_unit {k : ℕ} (ρ : Par k ≃L[ℝ] Par k) {u : ℤˣ}
    (hdet : LinearMap.det (ρ.toLinearEquiv : Par k →ₗ[ℝ] Par k) = ((u : ℤ) : ℝ)) :
    LinearMap.det (ρ.symm.toLinearEquiv : Par k →ₗ[ℝ] Par k) = ((u : ℤ) : ℝ) := by
  have hprod : LinearMap.det (ρ.toLinearEquiv : Par k →ₗ[ℝ] Par k) *
      LinearMap.det (ρ.symm.toLinearEquiv : Par k →ₗ[ℝ] Par k) = 1 := by
    rw [← LinearMap.det_comp]
    have : (ρ.toLinearEquiv : Par k →ₗ[ℝ] Par k).comp
        (ρ.symm.toLinearEquiv : Par k →ₗ[ℝ] Par k) = LinearMap.id := by
      ext v; simp
    rw [this, LinearMap.det_id]
  rw [hdet] at hprod
  calc LinearMap.det (ρ.symm.toLinearEquiv : Par k →ₗ[ℝ] Par k)
      = (((u : ℤ) : ℝ) * ((u : ℤ) : ℝ)) *
          LinearMap.det (ρ.symm.toLinearEquiv : Par k →ₗ[ℝ] Par k) := by
        rw [units_sq_real, one_mul]
    _ = ((u : ℤ) : ℝ) := by rw [mul_assoc, hprod, mul_one]

end ImplicitAtlas.Impl.Full.GW.AtlasOrientGeom
end
