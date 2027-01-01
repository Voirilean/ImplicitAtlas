import ImplicitAtlas.Specs.Full.EL.IntegralOrientation
import ImplicitAtlas.Specs.Full.GW.SmoothOrientIndexFrame

/-!
# Pardon B.13 — Basis-Change Sign Formula for `ModelAt.rebase`

Proves the change-of-basis sign lemma for `ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame.ModelAt`:
for any `a : ModelAt m d` and `F : Q m d ≃ₗ[ℝ] Q m d`,
`(a.rebase F).value = orientationRayValue a.value (LinearMap.det F.toLinearMap)`.

Also exports basic corollaries (`value_eq_one_or_neg_one`, `sign_coe_eq_value`,
`value_rebase_of_det_pos`, `value_rebase_of_det_neg`, `sign_rebase_mul_det_pos`)
used in the `XT3_GW_REG_SMOOTH_ORIENT_SIGN` assembly.
-/

noncomputable section

open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferAlgebra
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Core

namespace ImplicitAtlas.Impl.Full.GW.SmoothOrientSignRebase.Main

private lemma axis_symm_rebase {m d : ℕ} (a : ModelAt m d) (F : Q m d ≃ₗ[ℝ] Q m d) :
    (a.rebase F).axis.symm 1 = LinearMap.det F.toLinearMap • a.axis.symm 1 := by
  letI : FiniteDimensional ℝ (operatorCokernel a.M.D) := a.M.hD.2.2
  let b := DetFrame.push (orderedFrame m d) a.M.frame
  let b' := DetFrame.push (orderedFrame m d) (F.trans a.M.frame)
  let c := Module.finBasis ℝ (operatorCokernel a.M.D)
  have hdet : b.det b' = LinearMap.det F.toLinearMap := by
    change (DetFrame.push (orderedFrame m d) a.M.frame).det
        (DetFrame.push (orderedFrame m d) (F.trans a.M.frame)) = _
    rw [det_push_push]
    congr 1
    exact LinearMap.ext fun q => by simp
  refine LinearMap.ext fun ω => ?_
  change (DetFrame.coord b' c).symm 1 ω =
    LinearMap.det F.toLinearMap • ((DetFrame.coord b c).symm 1 ω)
  rw [coord_symm_apply, coord_symm_apply, one_mul, one_mul, ← hdet]
  have hω : ω b' = ω b * b.det b' := by
    have h := AlternatingMap.eq_smul_basis_det b (ω : topRealForms (operatorKernel a.M.D))
    have h' := congrArg (fun f : topRealForms (operatorKernel a.M.D) => f b') h
    simpa [AlternatingMap.smul_apply, smul_eq_mul] using h'
  rw [smul_smul, mul_comm]
  exact congrArg (· • c.det) hω

/-- Basis-change sign formula for `ModelAt.rebase`: rebasing the real kernel frame by
`F : Q m d ≃ₗ[ℝ] Q m d` scales the determinant-line evaluation ray by `LinearMap.det F.toLinearMap`,
so `(a.rebase F).value = orientationRayValue a.value (LinearMap.det F.toLinearMap)`. -/
theorem proved :
    ∀ {m d : ℕ} (a : ModelAt m d) (F : Q m d ≃ₗ[ℝ] Q m d),
      (a.rebase F).value =
        orientationRayValue a.value (LinearMap.det F.toLinearMap) := by
  intro m d a F
  change (a.generator 1).val ((a.rebase F).axis.symm 1) =
    orientationRayValue ((a.generator 1).val (a.axis.symm 1)) (LinearMap.det F.toLinearMap)
  rw [axis_symm_rebase, orientation_on_axis]

/-- The integral orientation value of any `ModelAt m d` is a unit `±1`. -/
theorem value_eq_one_or_neg_one {m d : ℕ} (a : ModelAt m d) :
    a.value = 1 ∨ a.value = -1 := by
  haveI : FiniteDimensional ℝ (determinantModel a.M.D) := a.axis.symm.finiteDimensional
  have hrank : Module.finrank ℝ (determinantModel a.M.D) = 1 := by
    rw [a.axis.finrank_eq, Module.finrank_self]
  have hne : a.axis.symm 1 ≠ 0 := by
    intro h
    have h1 := congrArg a.axis h
    rw [a.axis.apply_symm_apply, map_zero] at h1
    exact one_ne_zero h1
  let e : ℤ ≃ₗ[ℤ] ℤ := a.generator.trans (orientationEvalEquiv hrank (a.axis.symm 1) hne)
  have he1 : e 1 = a.value := rfl
  have hmul : a.value * e.symm 1 = 1 := by
    calc a.value * e.symm 1 = e.symm (a.value • (1 : ℤ)) := by
          rw [map_smul, smul_eq_mul]
      _ = e.symm (e 1) := by rw [smul_eq_mul, mul_one, he1]
      _ = 1 := e.symm_apply_apply 1
  exact (Int.mul_eq_one_iff_eq_one_or_neg_one.mp hmul).imp And.left And.left

/-- The coerced unit sign `(a.sign : ℤ)` coincides with `a.value`. -/
theorem sign_coe_eq_value {m d : ℕ} (a : ModelAt m d) :
    (a.sign : ℤ) = a.value := by
  rcases value_eq_one_or_neg_one a with h | h <;> simp [ModelAt.sign, h]

/-- Positive-determinant rebasing preserves `ModelAt.value`. -/
theorem value_rebase_of_det_pos {m d : ℕ} (a : ModelAt m d) (F : Q m d ≃ₗ[ℝ] Q m d)
    (h : 0 < LinearMap.det F.toLinearMap) :
    (a.rebase F).value = a.value := by
  rw [proved, orientationRayValue, if_pos h]

/-- Negative-determinant rebasing negates `ModelAt.value`. -/
theorem value_rebase_of_det_neg {m d : ℕ} (a : ModelAt m d) (F : Q m d ≃ₗ[ℝ] Q m d)
    (h : LinearMap.det F.toLinearMap < 0) :
    (a.rebase F).value = -a.value := by
  rw [proved, orientationRayValue, if_neg (not_lt.mpr h.le), if_pos h]

/-- Sign compatibility inequality between `a` and `a.rebase F`. -/
theorem sign_rebase_mul_det_pos {m d : ℕ} (a : ModelAt m d) (F : Q m d ≃ₗ[ℝ] Q m d) :
    0 < ((a.sign : ℤ) : ℝ) * (((a.rebase F).sign : ℤ) : ℝ) * LinearMap.det F.toLinearMap := by
  have hdet_ne : LinearMap.det F.toLinearMap ≠ 0 := (LinearEquiv.isUnit_det' F).ne_zero
  rw [sign_coe_eq_value, sign_coe_eq_value]
  rcases lt_or_gt_of_ne hdet_ne with hneg | hpos
  · rw [value_rebase_of_det_neg a F hneg]
    rcases value_eq_one_or_neg_one a with h | h <;>
      simp only [h, Int.cast_one, Int.cast_neg, neg_neg] <;> linarith
  · rw [value_rebase_of_det_pos a F hpos]
    rcases value_eq_one_or_neg_one a with h | h <;>
      simp only [h, Int.cast_one, Int.cast_neg] <;> linarith

end ImplicitAtlas.Impl.Full.GW.SmoothOrientSignRebase.Main
end
