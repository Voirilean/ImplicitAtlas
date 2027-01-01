import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.Ends
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.KernelRange.Charts

/-!
# Two smooth logarithm branches inverting `endToDisc` on annuli

Covers any closed sub-annulus of `{z | exp(-b) < ‖z‖ < exp(-a)}` by two open slit annuli
`slitAnnulus a b 0` and `slitAnnulus a b 1` with smooth logarithm branches `logBranch 0`,
`logBranch 1` mapping into open rectangles `cylRect a b 0`, `cylRect a b 1` and inverted by
`endToDisc`.
-/

noncomputable section
open scoped Topology ContDiff
open Set Metric
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.KernelRange
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus (HasSmoothChartInverse)

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.SrcNorm.Upper

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

def logBranch0 (z : PlaneCoord) : PlaneCoord :=
  !₂[-(Complex.log (planeToC z)).im / (2 * Real.pi), -(Complex.log (planeToC z)).re]

def logBranch1 (z : PlaneCoord) : PlaneCoord :=
  logBranch0 (-z) + (1 / 2 : ℝ) • planeDir 0

def logBranch (j : Fin 2) : PlaneCoord → PlaneCoord :=
  if j = 0 then logBranch0 else logBranch1

def slitAnnulus (a b : ℝ) (j : Fin 2) : Set PlaneCoord :=
  if j = 0 then
    {z : PlaneCoord | Real.exp (-b) < ‖z‖ ∧ ‖z‖ < Real.exp (-a) ∧ planeToC z ∈ Complex.slitPlane}
  else
    {z : PlaneCoord | Real.exp (-b) < ‖z‖ ∧ ‖z‖ < Real.exp (-a) ∧ -planeToC z ∈ Complex.slitPlane}

def cylRect (a b : ℝ) (j : Fin 2) : Set PlaneCoord :=
  if j = 0 then
    {y : PlaneCoord | -(1 / 2 : ℝ) < y 0 ∧ y 0 < 1 / 2 ∧ a < y 1 ∧ y 1 < b}
  else
    {y : PlaneCoord | 0 < y 0 ∧ y 0 < 1 ∧ a < y 1 ∧ y 1 < b}

lemma planeToC_endToDisc_eq_exp (y : PlaneCoord) :
    planeToC (endToDisc y) = Complex.exp (⟨-y 1, -(2 * Real.pi * y 0)⟩ : ℂ) := by
  apply Complex.ext
  · simp [planeToC, endToDisc, Complex.exp_re, Real.cos_neg]
  · simp [planeToC, endToDisc, Complex.exp_im, Real.sin_neg]

lemma endToDisc_add_half (y : PlaneCoord) :
    endToDisc (y + (1 / 2 : ℝ) • planeDir 0) = -endToDisc y := by
  have hpi : 2 * Real.pi * (y 0 + 2⁻¹) = 2 * Real.pi * y 0 + Real.pi := by ring
  ext i; fin_cases i
  · simp [endToDisc, planeDir, EuclideanSpace.single_apply, hpi, Real.cos_add_pi]
  · simp [endToDisc, planeDir, EuclideanSpace.single_apply, hpi, Real.sin_add_pi]

lemma endToDisc_logBranch0 {z : PlaneCoord} (hz : z ≠ 0) : endToDisc (logBranch0 z) = z := by
  have hcz : planeToC z ≠ 0 := fun h => hz (planeToC.injective (by simpa using h))
  have h1 : logBranch0 z = plane (-Real.log ‖planeToC z‖) (-Complex.arg (planeToC z) / (2 * Real.pi)) := by
    ext i; fin_cases i <;> simp [logBranch0, plane, Complex.log_re, Complex.log_im]
  rw [h1, endToDisc_plane_log_arg hcz, planeToC.symm_apply_apply]

lemma endToDisc_logBranch {a b : ℝ} (j : Fin 2) {z : PlaneCoord} (hz : z ∈ slitAnnulus a b j) :
    endToDisc (logBranch j z) = z := by
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · have hzne : z ≠ 0 := by
      intro h0; subst h0
      simp only [slitAnnulus, ↓reduceIte, mem_setOf_eq, norm_zero] at hz
      linarith [Real.exp_pos (-b)]
    simpa [logBranch] using endToDisc_logBranch0 hzne
  · have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hzne : z ≠ 0 := by
      intro h0; subst h0
      simp only [slitAnnulus, h10, ↓reduceIte, mem_setOf_eq, norm_zero] at hz
      linarith [Real.exp_pos (-b)]
    simp only [logBranch, h10, ↓reduceIte, logBranch1, endToDisc_add_half,
      endToDisc_logBranch0 (neg_ne_zero.2 hzne), neg_neg]

lemma logBranch0_endToDisc {y : PlaneCoord} (hy0 : -(1 / 2 : ℝ) < y 0) (hy1 : y 0 < 1 / 2) :
    logBranch0 (endToDisc y) = y := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have him1 : -Real.pi < -(2 * Real.pi * y 0) := by nlinarith
  have him2 : -(2 * Real.pi * y 0) ≤ Real.pi := by nlinarith
  have hlog : Complex.log (planeToC (endToDisc y)) = ⟨-y 1, -(2 * Real.pi * y 0)⟩ := by
    rw [planeToC_endToDisc_eq_exp]
    exact Complex.log_exp him1 him2
  ext i; fin_cases i
  · simp only [logBranch0, Fin.isValue, Matrix.cons_val_zero, hlog, neg_neg]
    field_simp [Real.pi_ne_zero]
  · simp [logBranch0, hlog]

lemma logBranch_endToDisc {a b : ℝ} (j : Fin 2) {y : PlaneCoord} (hy : y ∈ cylRect a b j) :
    logBranch j (endToDisc y) = y := by
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · simp only [cylRect, ↓reduceIte, mem_setOf_eq] at hy
    simpa [logBranch] using logBranch0_endToDisc hy.1 hy.2.1
  · have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [cylRect, h10, ↓reduceIte, mem_setOf_eq] at hy
    simp only [logBranch, h10, ↓reduceIte, logBranch1]
    have hy' : endToDisc y = -endToDisc (y - (1 / 2 : ℝ) • planeDir 0) := by
      have := endToDisc_add_half (y - (1 / 2 : ℝ) • planeDir 0)
      simpa [sub_add_cancel] using this
    rw [hy', neg_neg, logBranch0_endToDisc]
    · exact sub_add_cancel y _
    · simp only [PiLp.sub_apply, PiLp.smul_apply, planeDir, EuclideanSpace.single_apply,
        ↓reduceIte, smul_eq_mul, mul_one]; linarith [hy.1]
    · simp only [PiLp.sub_apply, PiLp.smul_apply, planeDir, EuclideanSpace.single_apply,
        ↓reduceIte, smul_eq_mul, mul_one]; linarith [hy.2.1]

lemma mapsTo_logBranch (a b : ℝ) (j : Fin 2) :
    MapsTo (logBranch j) (slitAnnulus a b j) (cylRect a b j) := by
  intro z hz
  have hpi : 0 < Real.pi := Real.pi_pos
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · simp only [slitAnnulus, ↓reduceIte, mem_setOf_eq] at hz
    have harg : -Real.pi < Complex.arg (planeToC z) ∧ Complex.arg (planeToC z) < Real.pi :=
      ⟨Complex.neg_pi_lt_arg _, Complex.arg_lt_pi_iff.2 (by
        rcases hz.2.2 with hre | him
        · exact Or.inl (le_of_lt hre)
        · exact Or.inr him)⟩
    have hlog1 : a < -Real.log ‖planeToC z‖ := by
      rw [norm_planeToC, lt_neg, Real.log_lt_iff_lt_exp (lt_trans (Real.exp_pos _) hz.1)]
      exact hz.2.1
    have hlog2 : -Real.log ‖planeToC z‖ < b := by
      rw [norm_planeToC, neg_lt, Real.lt_log_iff_exp_lt (lt_trans (Real.exp_pos _) hz.1)]
      exact hz.1
    have h0 : logBranch0 z 0 = -(Complex.arg (planeToC z)) / (2 * Real.pi) := by
      simp [logBranch0, Complex.log_im]
    simp only [cylRect, logBranch, ↓reduceIte, mem_setOf_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [h0, lt_div_iff₀ (by positivity)]; nlinarith [harg.2]
    · rw [h0, div_lt_iff₀ (by positivity)]; nlinarith [harg.1]
    · simpa [logBranch0, Complex.log_re] using hlog1
    · simpa [logBranch0, Complex.log_re] using hlog2
  · have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [slitAnnulus, h10, ↓reduceIte, mem_setOf_eq] at hz
    have harg : -Real.pi < Complex.arg (planeToC (-z)) ∧ Complex.arg (planeToC (-z)) < Real.pi := by
      rw [map_neg]
      exact ⟨Complex.neg_pi_lt_arg _, Complex.arg_lt_pi_iff.2 (by
        rcases hz.2.2 with hre | him
        · exact Or.inl (le_of_lt hre)
        · exact Or.inr him)⟩
    have hlog1 : a < -Real.log ‖planeToC (-z)‖ := by
      rw [norm_planeToC, norm_neg, lt_neg, Real.log_lt_iff_lt_exp (lt_trans (Real.exp_pos _) hz.1)]
      exact hz.2.1
    have hlog2 : -Real.log ‖planeToC (-z)‖ < b := by
      rw [norm_planeToC, norm_neg, neg_lt, Real.lt_log_iff_exp_lt (lt_trans (Real.exp_pos _) hz.1)]
      exact hz.1
    have h0 : logBranch1 z 0 = -(Complex.arg (planeToC (-z))) / (2 * Real.pi) + 1 / 2 := by
      simp [logBranch1, logBranch0, planeDir, EuclideanSpace.single_apply, Complex.log_im]
    simp only [cylRect, logBranch, h10, ↓reduceIte, mem_setOf_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [h0, div_eq_mul_inv]; nlinarith [inv_pos.2 (mul_pos two_pos hpi),
        mul_inv_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero)]
    · rw [h0, div_eq_mul_inv]; nlinarith [inv_pos.2 (mul_pos two_pos hpi),
        mul_inv_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero)]
    · simpa [logBranch1, logBranch0, planeDir, EuclideanSpace.single_apply, Complex.log_re] using hlog1
    · simpa [logBranch1, logBranch0, planeDir, EuclideanSpace.single_apply, Complex.log_re] using hlog2

lemma isOpen_slitAnnulus (a b : ℝ) (j : Fin 2) : IsOpen (slitAnnulus a b j) := by
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · exact (isOpen_lt continuous_const continuous_norm).inter
      ((isOpen_lt continuous_norm continuous_const).inter
        (Complex.isOpen_slitPlane.preimage planeToC.continuous))
  · exact (isOpen_lt continuous_const continuous_norm).inter
      ((isOpen_lt continuous_norm continuous_const).inter
        (Complex.isOpen_slitPlane.preimage planeToC.continuous.neg))

lemma isOpen_cylRect (a b : ℝ) (j : Fin 2) : IsOpen (cylRect a b j) := by
  have h0 : Continuous fun y : PlaneCoord => y 0 := (EuclideanSpace.proj (0 : Fin 2)).continuous
  have h1 : Continuous fun y : PlaneCoord => y 1 := (EuclideanSpace.proj (1 : Fin 2)).continuous
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;>
    exact (isOpen_lt continuous_const h0).inter ((isOpen_lt h0 continuous_const).inter
      ((isOpen_lt continuous_const h1).inter (isOpen_lt h1 continuous_const)))

lemma isCompact_closure_cylRect (a b : ℝ) (j : Fin 2) : IsCompact (closure (cylRect a b j)) := by
  let M : ℝ := max (|a| + 1) (|b| + 1)
  let R : ℝ := M + 2
  have hM0 : 0 ≤ M := by dsimp [M]; positivity
  have hsub : cylRect a b j ⊆ closedBall (0 : PlaneCoord) R := by
    intro y hy
    simp only [mem_closedBall, dist_zero_right]
    have h01 : |y 0| ≤ 1 ∧ |y 1| ≤ M := by
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · simp only [cylRect, ↓reduceIte, mem_setOf_eq] at hy
        exact ⟨abs_le.2 ⟨by linarith, by linarith⟩,
          abs_le.2 ⟨by linarith [neg_le_abs a, le_max_left (|a| + 1) (|b| + 1)],
            by linarith [le_abs_self b, le_max_right (|a| + 1) (|b| + 1)]⟩⟩
      · have h10 : (1 : Fin 2) ≠ 0 := by decide
        simp only [cylRect, h10, ↓reduceIte, mem_setOf_eq] at hy
        exact ⟨abs_le.2 ⟨by linarith, by linarith⟩,
          abs_le.2 ⟨by linarith [neg_le_abs a, le_max_left (|a| + 1) (|b| + 1)],
            by linarith [le_abs_self b, le_max_right (|a| + 1) (|b| + 1)]⟩⟩
    have hsq : ‖y‖ ^ 2 = (y 0) ^ 2 + (y 1) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    have hR_def : R = M + 2 := rfl
    nlinarith [sq_abs (y 0), sq_abs (y 1), norm_nonneg y, abs_nonneg (y 0), abs_nonneg (y 1),
      h01.1, h01.2]
  exact (isCompact_closedBall (0 : PlaneCoord) R).of_isClosed_subset isClosed_closure
    (closure_minimal hsub (isCompact_closedBall (0 : PlaneCoord) R).isClosed)

lemma contDiffOn_logBranch (a b : ℝ) (j : Fin 2) (r : ℕ) :
    ContDiffOn ℝ r (logBranch j) (slitAnnulus a b j) := by
  have hlog0 : ∀ z : PlaneCoord, planeToC z ∈ Complex.slitPlane → ContDiffAt ℝ r logBranch0 z := by
    intro z hz
    have hl : ContDiffAt ℝ r (fun w : PlaneCoord => Complex.log (planeToC w)) z :=
      ((Complex.contDiffAt_log hz).restrict_scalars ℝ).comp z planeToC.contDiff.contDiffAt
    have hre : ContDiffAt ℝ r (fun w : PlaneCoord => -(Complex.log (planeToC w)).re) z :=
      (Complex.reCLM.contDiff.contDiffAt.comp z hl).neg
    have him : ContDiffAt ℝ r (fun w : PlaneCoord => -(Complex.log (planeToC w)).im / (2 * Real.pi)) z :=
      (Complex.imCLM.contDiff.contDiffAt.comp z hl).neg.div_const _
    have heq : logBranch0 = fun w =>
        (-(Complex.log (planeToC w)).im / (2 * Real.pi)) • planeDir 0 +
        (-(Complex.log (planeToC w)).re) • planeDir 1 := by
      funext w; ext i; fin_cases i <;> simp [logBranch0, planeDir, EuclideanSpace.single_apply]
    rw [heq]
    exact (him.smul contDiffAt_const).add (hre.smul contDiffAt_const)
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · exact fun z hz => (hlog0 z hz.2.2).contDiffWithinAt
  · intro z hz
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [slitAnnulus, h10, ↓reduceIte, mem_setOf_eq] at hz
    have hneg : planeToC (-z) ∈ Complex.slitPlane := by rw [map_neg]; exact hz.2.2
    have h1 : ContDiffAt ℝ r (fun w => logBranch0 (-w) + (1 / 2 : ℝ) • planeDir 0) z :=
      ((hlog0 (-z) hneg).comp z contDiffAt_id.neg).add contDiffAt_const
    exact h1.contDiffWithinAt

lemma hasSmoothChartInverse_logBranch (a b : ℝ) (j : Fin 2) :
    HasSmoothChartInverse (slitAnnulus a b j) (logBranch j) :=
  restrict_inverse (isOpen_cylRect a b j)
    (fun _ => endToDisc_contDiff.contDiffOn.of_le (by exact_mod_cast le_top))
    (mapsTo_logBranch a b j)
    (fun _ hz => endToDisc_logBranch j hz)
    (fun _ hy => logBranch_endToDisc j hy)
    (isOpen_slitAnnulus a b j) Subset.rfl

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.SrcNorm.Upper
