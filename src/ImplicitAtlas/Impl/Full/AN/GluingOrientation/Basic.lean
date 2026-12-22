/-
Basic definitional lemmas for the AN08 specification module
`ImplicitAtlas.Specs.Full.AN.GluingOrientation` (Pardon v6, Thm B.1.1, B.13, Prop. C.13.2).

The specification itself is a transparent `Prop` (`GluingAnalysis`); the existence, estimate,
orientation and compatibility statements it collects are proved in the downstream cards (GW / HF /
MC series).  This file only records the definitional behaviour of the locked definitions, so that
downstream proofs can rewrite with named lemmas instead of unfolding.
-/
import ImplicitAtlas.Specs.Full.AN.GluingOrientation

open ImplicitAtlas.Full.EL (integralOrientation orientationRightDual orientationEval)

noncomputable section

namespace ImplicitAtlas.Full.AN

/-! ### The chart dimension `gwRegularDimension` (B.1.1 (ii)) -/

/-- Unfolding lemma for the locked definition. -/
theorem gwRegularDimension_eq (m g d c e ℓ : ℤ) :
    gwRegularDimension m g d c e ℓ = m + (1 - g) * d + 2 * c + e - 2 * ℓ := rfl

/-- For a glued point (`g = 1`, `m = 0`) the chart dimension is `2 c + e − 2 ℓ` (B.1.1 (ii)). -/
theorem gwRegularDimension_glued (d c e ℓ : ℤ) :
    gwRegularDimension 0 1 d c e ℓ = 2 * c + e - 2 * ℓ := by
  rw [gwRegularDimension_eq]; ring

/-- The integer `gwRegularDimension` is independent of the analytic data `d` on the smooth locus
(`g = 0` only through the summand `d`). -/
theorem gwRegularDimension_smooth (m d c e ℓ : ℤ) :
    gwRegularDimension m 0 d c e ℓ = m + d + 2 * c + e - 2 * ℓ := by
  rw [gwRegularDimension_eq]; ring

/-! ### The boundary signs (Remark C.13.1) -/

/-- `concatSign` at the first vertex is `−1`. -/
theorem concatSign_zero (n : ℕ) : concatSign n 0 = -1 := by
  simp [concatSign]

/-- `concatSign` only depends on the value of the vertex. -/
theorem concatSign_comp_val (n : ℕ) (i : Fin (n + 1)) : concatSign n i = (-1 : ℤ) ^ (i.val + 1) := rfl

/-- `deletionSign` only depends on the value of the vertex. -/
theorem deletionSign_comp_val (n : ℕ) (i : {j : Fin (n + 1) // 0 < j.val ∧ j.val < n}) :
    deletionSign n i = (-1 : ℤ) ^ i.val.val := rfl

/-! ### The kernel projection (C.13.18) -/

/-- Unfolding lemma for the locked definition. -/
theorem kernelProjection_apply {W Y : Type} [AddCommGroup W] (D : W → Y) (Q : Y → W) (w : W) :
    kernelProjection D Q w = w - Q (D w) := rfl

/-- (C.13.18): on the kernel of `D` the correction is the identity (for a linear `Q`, `Q 0 = 0`
holds, so this covers the situation of C.13.18). -/
theorem kernelProjection_eq_of_mem_kernel {W Y : Type} [AddCommGroup W] [Zero Y] (D : W → Y) (Q : Y → W)
    (hQ0 : Q 0 = 0) {w : W} (hw : D w = 0) : kernelProjection D Q w = w := by
  rw [kernelProjection_apply, hw, hQ0, sub_zero]

/-- The correction on the pregluing kernel is the correction of the preglued vector. -/
theorem kernelProjectionOnKernel_apply {K W Y : Type} [AddCommGroup W] (D : W → Y) (Q : Y → W)
    (preglue : K → W) (κ : K) :
    kernelProjectionOnKernel D Q preglue κ = preglue κ - Q (D (preglue κ)) := rfl

/-! ### The orientation line of a simplex (C.13.1, Remark C.13.1) -/

/-- In dimension `0` the line is `o_ℝ^∨` with its standard generator `orientationEval 1`. -/
theorem simplexOrientation_zero :
    simplexOrientation 0 = OrientationLine.mk (orientationRightDual (integralOrientation ℝ)) 1 := rfl

theorem standardGenerator_zero : standardGenerator 0 = orientationEval (1 : ℝ) := rfl

end ImplicitAtlas.Full.AN

end
