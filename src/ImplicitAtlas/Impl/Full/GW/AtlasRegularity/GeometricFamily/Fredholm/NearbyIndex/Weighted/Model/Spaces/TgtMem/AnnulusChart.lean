import Mathlib
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtMem.Compat
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtMem.AnnulusSeam

/-!
# Periodic-cylinder to annulus `W^{k,2}` transfer

Transfers a `1`-periodic cylindrical function `F` with weak covariant jet `G` (and `L^2`
control on `(0, 1) × (s₁, s₂)`) and a smooth matrix multiplier `M` to
`IsChartSobolevVec {z | r₁ < ‖z‖ ∧ ‖z‖ < r₂} k 2 H` where `H (endToDisc y) = (M y).mulVec (F y)`.
-/

noncomputable section
open scoped Manifold ContDiff Topology ENNReal
open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas
open MeasureTheory Set Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtMem

set_option maxHeartbeats 4000000

/-! ### 1. Two-sector smooth log charts on an annulus -/

def endExpArgInv : ℂ →L[ℝ] PlaneCoord :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => !₂[-z.im / (2 * Real.pi), -z.re]
      map_add' := fun x y => by ext i; fin_cases i <;> (simp [add_div, neg_add]; ring)
      map_smul' := fun c x => by ext i; fin_cases i <;> (simp; try ring) }

lemma endExpArg_endExpArgInv (z : ℂ) : endExpArg (endExpArgInv z) = z := by
  apply Complex.ext
  · simp [endExpArg_re, endExpArgInv]
  · simp only [endExpArg_im, endExpArgInv, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.cons_val_zero]
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    field_simp [h2pi]

lemma endExpArgInv_endExpArg (y : PlaneCoord) : endExpArgInv (endExpArg y) = y := by
  ext i; fin_cases i
  · simp only [endExpArgInv, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, endExpArg_im, Matrix.cons_val_zero]
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    field_simp [h2pi]
  · simp [endExpArgInv, endExpArg_re]

def logChart1 (z : PlaneCoord) : PlaneCoord := endExpArgInv (Complex.log (planeToC z))
def logChart2 (z : PlaneCoord) : PlaneCoord :=
  endExpArgInv (Complex.log (-planeToC z)) + (1 / 2 : ℝ) • planeDir 0

lemma endToDisc_logChart1 {z : PlaneCoord} (hz : planeToC z ≠ 0) :
    endToDisc (logChart1 z) = z := by
  apply planeToC.injective
  rw [planeToC_endToDisc_eq_exp, logChart1, endExpArg_endExpArgInv, Complex.exp_log hz]

lemma endToDisc_logChart2 {z : PlaneCoord} (hz : planeToC z ≠ 0) :
    endToDisc (logChart2 z) = z := by
  apply planeToC.injective
  rw [planeToC_endToDisc_eq_exp, logChart2, map_add, _root_.map_smul, Complex.exp_add,
    endExpArg_endExpArgInv, Complex.exp_log (neg_ne_zero.mpr hz)]
  have hhalf : (1 / 2 : ℝ) • endExpArg (planeDir 0) = -((Real.pi : ℂ) * Complex.I) := by
    rw [endExpArg_apply]
    simp only [planeDir, EuclideanSpace.single_apply, Fin.isValue, one_ne_zero, ↓reduceIte,
      Complex.ofReal_zero, neg_zero, mul_one, zero_sub, Complex.real_smul]
    push_cast; ring
  rw [hhalf, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  ring

lemma logChart1_smooth {U : Set PlaneCoord} (hU : ∀ z ∈ U, planeToC z ∈ Complex.slitPlane) :
    ∀ r : ℕ, ContDiffOn ℝ r logChart1 U := by
  intro r z hz
  have hlog : ContDiffAt ℝ r Complex.log (planeToC z) :=
    ((DifferentiableOn.contDiffOn
        (fun w hw => (Complex.hasDerivAt_log hw).differentiableAt.differentiableWithinAt)
        Complex.isOpen_slitPlane).contDiffAt
      (Complex.isOpen_slitPlane.mem_nhds (hU z hz))).restrict_scalars ℝ
  exact (endExpArgInv.contDiff.contDiffAt.comp z (hlog.comp z planeToC.contDiff.contDiffAt)).contDiffWithinAt

lemma logChart2_smooth {U : Set PlaneCoord} (hU : ∀ z ∈ U, -planeToC z ∈ Complex.slitPlane) :
    ∀ r : ℕ, ContDiffOn ℝ r logChart2 U := by
  intro r z hz
  have hlog : ContDiffAt ℝ r Complex.log (-planeToC z) :=
    ((DifferentiableOn.contDiffOn
        (fun w hw => (Complex.hasDerivAt_log hw).differentiableAt.differentiableWithinAt)
        Complex.isOpen_slitPlane).contDiffAt
      (Complex.isOpen_slitPlane.mem_nhds (hU z hz))).restrict_scalars ℝ
  exact ((endExpArgInv.contDiff.contDiffAt.comp z
    (hlog.comp z planeToC.contDiff.neg.contDiffAt)).add contDiffAt_const).contDiffWithinAt

lemma logChart1_image {r₁' r₂' : ℝ} (hr₁' : 0 < r₁') (hr₂' : 0 < r₂') :
    let U₁ := {z : PlaneCoord | r₁' < ‖z‖ ∧ ‖z‖ < r₂' ∧ planeToC z ∈ Complex.slitPlane}
    logChart1 '' U₁ = rect (-1 / 2) (1 / 2) (-Real.log r₂') (-Real.log r₁') := by
  intro U₁
  ext y; constructor
  · rintro ⟨z, ⟨h1, h2, hslit⟩, rfl⟩
    have hpos : 0 < ‖z‖ := lt_trans hr₁' h1
    have hlt := Complex.neg_pi_lt_arg (planeToC z)
    have hle := Complex.arg_le_pi (planeToC z)
    have hlt_pi : (planeToC z).arg < Real.pi := by
      rcases lt_or_eq_of_le hle with h | heq
      · exact h
      · exfalso
        have hnorm_pos : 0 < ‖planeToC z‖ := by rw [norm_planeToC]; exact hpos
        have hre : (planeToC z).re < 0 := by
          have hcos := Complex.cos_arg (Complex.slitPlane_ne_zero hslit)
          rw [heq, Real.cos_pi, ← Complex.norm_eq_abs, eq_div_iff hnorm_pos.ne'] at hcos
          linarith
        have him : (planeToC z).im = 0 := by
          have hsin := Complex.sin_arg (planeToC z)
          rw [heq, Real.sin_pi, ← Complex.norm_eq_abs, eq_div_iff hnorm_pos.ne'] at hsin
          linarith
        rcases Complex.mem_slitPlane_iff.mp hslit with hpos_re | hne_im
        · linarith
        · exact hne_im him
    refine ⟨?_, ?_, ?_, ?_⟩
    · change -1 / 2 < -(Complex.log (planeToC z)).im / (2 * Real.pi)
      rw [Complex.log_im, lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)]
      linarith [Real.pi_pos]
    · change -(Complex.log (planeToC z)).im / (2 * Real.pi) < 1 / 2
      rw [Complex.log_im, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)]
      linarith [Real.pi_pos]
    · change -Real.log r₂' < -(Complex.log (planeToC z)).re
      rw [Complex.log_re, ← Complex.norm_eq_abs, norm_planeToC]
      exact neg_lt_neg (Real.log_lt_log hpos h2)
    · change -(Complex.log (planeToC z)).re < -Real.log r₁'
      rw [Complex.log_re, ← Complex.norm_eq_abs, norm_planeToC]
      exact neg_lt_neg (Real.log_lt_log hr₁' h1)
  · rintro ⟨hy0a, hy0b, hy1a, hy1b⟩
    refine ⟨endToDisc y, ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [norm_endToDisc]
      calc r₁' = Real.exp (Real.log r₁') := (Real.exp_log hr₁').symm
        _ < Real.exp (-y 1) := Real.exp_lt_exp.mpr (by linarith)
    · rw [norm_endToDisc]
      calc Real.exp (-y 1) < Real.exp (Real.log r₂') := Real.exp_lt_exp.mpr (by linarith)
        _ = r₂' := Real.exp_log hr₂'
    · rw [planeToC_endToDisc_eq_exp, Complex.mem_slitPlane_iff]
      by_cases h0 : y 0 = 0
      · left; rw [Complex.exp_re, endExpArg_re, endExpArg_im, h0]; simp [Real.exp_pos]
      · right; rw [Complex.exp_im, endExpArg_re, endExpArg_im, Real.sin_neg, mul_neg, neg_ne_zero]
        refine mul_ne_zero (Real.exp_pos _).ne' ?_
        intro hsin
        obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
        have hk0 : (k : ℝ) = 2 * y 0 := mul_right_cancel₀ Real.pi_ne_zero (by linarith)
        have h1 : (-1 : ℤ) < k := by exact_mod_cast (show (-1 : ℝ) < (k : ℝ) by linarith)
        have h2 : k < (1 : ℤ) := by exact_mod_cast (show (k : ℝ) < 1 by linarith)
        have hk_int : k = 0 := by omega
        rw [hk_int] at hk0; push_cast at hk0; exact h0 (by linarith)
    · rw [logChart1, planeToC_endToDisc_eq_exp, Complex.log_exp]
      · exact endExpArgInv_endExpArg y
      · rw [endExpArg_im]; nlinarith [Real.pi_pos]
      · rw [endExpArg_im]; nlinarith [Real.pi_pos]

lemma logChart2_image {r₁' r₂' : ℝ} (hr₁' : 0 < r₁') (hr₂' : 0 < r₂') :
    let U₂ := {z : PlaneCoord | r₁' < ‖z‖ ∧ ‖z‖ < r₂' ∧ -planeToC z ∈ Complex.slitPlane}
    logChart2 '' U₂ = rect 0 1 (-Real.log r₂') (-Real.log r₁') := by
  intro U₂
  have h1 := logChart1_image hr₁' hr₂'
  ext y; constructor
  · rintro ⟨z, ⟨hz1, hz2, hslit⟩, rfl⟩
    have hmem : logChart1 (-z) ∈ rect (-1 / 2) (1 / 2) (-Real.log r₂') (-Real.log r₁') := by
      rw [← h1]
      exact ⟨-z, ⟨by simpa using hz1, by simpa using hz2, by simpa [map_neg] using hslit⟩, rfl⟩
    have heq : logChart2 z = logChart1 (-z) + (1 / 2 : ℝ) • planeDir 0 := by
      simp [logChart2, logChart1, map_neg]
    rw [heq]
    have h0 : (logChart1 (-z) + (1 / 2 : ℝ) • planeDir 0) 0 = logChart1 (-z) 0 + 1 / 2 := by
      change logChart1 (-z) 0 + (1 / 2 : ℝ) * (planeDir 0) 0 = logChart1 (-z) 0 + 1 / 2
      simp [planeDir, EuclideanSpace.single_apply]
    have h1' : (logChart1 (-z) + (1 / 2 : ℝ) • planeDir 0) 1 = logChart1 (-z) 1 := by
      change logChart1 (-z) 1 + (1 / 2 : ℝ) * (planeDir 0) 1 = logChart1 (-z) 1
      simp [planeDir, EuclideanSpace.single_apply]
    refine ⟨by rw [h0]; linarith [hmem.1], by rw [h0]; linarith [hmem.2.1],
      by rw [h1']; exact hmem.2.2.1, by rw [h1']; exact hmem.2.2.2⟩
  · intro hy
    have h0 : (y - (1 / 2 : ℝ) • planeDir 0) 0 = y 0 - 1 / 2 := by
      change y 0 - (1 / 2 : ℝ) * (planeDir 0) 0 = y 0 - 1 / 2
      simp [planeDir, EuclideanSpace.single_apply]
    have h1' : (y - (1 / 2 : ℝ) • planeDir 0) 1 = y 1 := by
      change y 1 - (1 / 2 : ℝ) * (planeDir 0) 1 = y 1
      simp [planeDir, EuclideanSpace.single_apply]
    have hy' : y - (1 / 2 : ℝ) • planeDir 0 ∈ rect (-1 / 2) (1 / 2) (-Real.log r₂') (-Real.log r₁') :=
      ⟨by rw [h0]; linarith [hy.1], by rw [h0]; linarith [hy.2.1],
        by rw [h1']; exact hy.2.2.1, by rw [h1']; exact hy.2.2.2⟩
    rw [← h1] at hy'
    rcases hy' with ⟨w, ⟨hw1, hw2, hslit⟩, hlogw⟩
    refine ⟨-w, ⟨by simpa using hw1, by simpa using hw2, by simpa [map_neg] using hslit⟩, ?_⟩
    have heq : logChart2 (-w) = logChart1 w + (1 / 2 : ℝ) • planeDir 0 := by
      simp [logChart2, logChart1, map_neg]
    rw [heq, hlogw, sub_add_cancel]

/-! ### 2. Main annulus Sobolev transfer theorem -/

theorem annulus_isChartSobolevVec
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {U : Set PlaneCoord} (hU : IsOpen U) (hshift : ∀ y, y + planeDir 0 ∈ U ↔ y ∈ U)
    {r₁ r₂ r₁' r₂' : ℝ}
    (hr₁'_pos : 0 < r₁') (hr₁' : r₁' < r₁) (hr₁₂ : r₁ < r₂) (hr₂' : r₂ < r₂')
    (hsub : rect (-1 / 2) 1 (-Real.log r₂') (-Real.log r₁') ⊆ U)
    {k : ℕ} {F : PlaneCoord → ι → ℝ} {G : List (Fin 2) → PlaneCoord → ι → ℝ}
    (hper : (fun y => F (y + planeDir 0)) =ᵐ[volume.restrict U] F)
    (hF_meas : ∀ i, AEStronglyMeasurable (fun y => F y i) (volume.restrict U))
    (hjet : ∀ i : ι, ∀ w : List (Fin 2), w.length ≤ k →
      chartWeakDerivWord U (w.map planeDir) (fun y => F y i) (fun y => G w y i))
    (hG_int : ∀ i : ι, ∀ w : List (Fin 2), w.length ≤ k →
      IntegrableOn (fun y => (G w y i) ^ 2)
        (rect 0 1 (-Real.log r₂') (-Real.log r₁')) volume)
    {M : PlaneCoord → Matrix ι ι ℝ}
    (hM_smooth : ContDiff ℝ ∞ (fun y : PlaneCoord => fun i j => M y i j))
    {H : PlaneCoord → ι → ℝ}
    (hH : ∀ y : PlaneCoord, -Real.log r₂' < y 1 → y 1 < -Real.log r₁' →
      H (endToDisc y) = (M y).mulVec (F y)) :
    IsChartSobolevVec {z : PlaneCoord | r₁ < ‖z‖ ∧ ‖z‖ < r₂} k 2 H := by
  have hp : IsSobolevExponent 2 := ⟨by norm_num, by norm_num⟩
  set s₁' := -Real.log r₂'
  set s₂' := -Real.log r₁'
  have ⟨hsob0, hsobM⟩ :=
    isChartSobolevVec_rects_of_periodic hU hshift hsub hper hF_meas hjet hG_int
  let Ann : Set PlaneCoord := {z | r₁ < ‖z‖ ∧ ‖z‖ < r₂}
  let U₁ : Set PlaneCoord := {z | r₁' < ‖z‖ ∧ ‖z‖ < r₂' ∧ planeToC z ∈ Complex.slitPlane}
  let U₂ : Set PlaneCoord := {z | r₁' < ‖z‖ ∧ ‖z‖ < r₂' ∧ -planeToC z ∈ Complex.slitPlane}
  let W₁ : Set PlaneCoord := Ann ∩ {z | -(1 / 2 : ℝ) * ‖z‖ < z 0}
  let W₂ : Set PlaneCoord := Ann ∩ {z | z 0 < (1 / 2 : ℝ) * ‖z‖}
  have hAnn_open : IsOpen Ann :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hU₁_open : IsOpen U₁ :=
    (isOpen_lt continuous_const continuous_norm).inter
      ((isOpen_lt continuous_norm continuous_const).inter
        (Complex.isOpen_slitPlane.preimage planeToC.continuous))
  have hU₂_open : IsOpen U₂ :=
    (isOpen_lt continuous_const continuous_norm).inter
      ((isOpen_lt continuous_norm continuous_const).inter
        (Complex.isOpen_slitPlane.preimage planeToC.continuous.neg))
  have hW₁_open : IsOpen W₁ :=
    hAnn_open.inter (isOpen_lt (continuous_const.mul continuous_norm)
      (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous)
  have hW₂_open : IsOpen W₂ :=
    hAnn_open.inter (isOpen_lt (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
      (continuous_const.mul continuous_norm))
  have hrc1 : IsChartRelCompact W₁ U₁ := by
    let K : Set PlaneCoord := {z | r₁ ≤ ‖z‖ ∧ ‖z‖ ≤ r₂ ∧ -(1 / 2 : ℝ) * ‖z‖ ≤ z 0}
    have hK_cl : IsClosed K :=
      (isClosed_le continuous_const continuous_norm).inter
        ((isClosed_le continuous_norm continuous_const).inter
          (isClosed_le (continuous_const.mul continuous_norm)
            (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous))
    have hcl_sub : closure W₁ ⊆ K :=
      closure_minimal (fun z ⟨⟨h1, h2⟩, h3⟩ => ⟨h1.le, h2.le, h3.le⟩) hK_cl
    have hK_cpt : IsCompact K := (isCompact_closedBall (0 : PlaneCoord) r₂).of_isClosed_subset hK_cl
      (fun z hz => by simp only [Metric.mem_closedBall, dist_zero_right]; exact hz.2.1)
    refine ⟨hK_cpt.of_isClosed_subset isClosed_closure hcl_sub, fun z hz => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hcl_sub hz
    refine ⟨lt_of_lt_of_le hr₁' h1, lt_of_le_of_lt h2 hr₂', Complex.mem_slitPlane_iff.mpr ?_⟩
    by_cases him : z 1 = 0
    · left
      have hnorm : ‖z‖ = |z 0| := by
        rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two, him, Real.sqrt_sq_eq_abs]
      have hpos : 0 < ‖z‖ := lt_of_lt_of_le (lt_trans hr₁'_pos hr₁') h1
      rcases le_or_lt 0 (z 0) with hnn | hneg
      · rw [abs_of_nonneg hnn] at hnorm; change 0 < z 0; linarith
      · rw [abs_of_neg hneg] at hnorm; linarith
    · right; exact him
  have hrc2 : IsChartRelCompact W₂ U₂ := by
    let K : Set PlaneCoord := {z | r₁ ≤ ‖z‖ ∧ ‖z‖ ≤ r₂ ∧ z 0 ≤ (1 / 2 : ℝ) * ‖z‖}
    have hK_cl : IsClosed K :=
      (isClosed_le continuous_const continuous_norm).inter
        ((isClosed_le continuous_norm continuous_const).inter
          (isClosed_le (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
            (continuous_const.mul continuous_norm)))
    have hcl_sub : closure W₂ ⊆ K :=
      closure_minimal (fun z ⟨⟨h1, h2⟩, h3⟩ => ⟨h1.le, h2.le, h3.le⟩) hK_cl
    have hK_cpt : IsCompact K := (isCompact_closedBall (0 : PlaneCoord) r₂).of_isClosed_subset hK_cl
      (fun z hz => by simp only [Metric.mem_closedBall, dist_zero_right]; exact hz.2.1)
    refine ⟨hK_cpt.of_isClosed_subset isClosed_closure hcl_sub, fun z hz => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hcl_sub hz
    refine ⟨lt_of_lt_of_le hr₁' h1, lt_of_le_of_lt h2 hr₂', Complex.mem_slitPlane_iff.mpr ?_⟩
    by_cases him : z 1 = 0
    · left
      have hnorm : ‖z‖ = |z 0| := by
        rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two, him, Real.sqrt_sq_eq_abs]
      have hpos : 0 < ‖z‖ := lt_of_lt_of_le (lt_trans hr₁'_pos hr₁') h1
      rcases le_or_lt 0 (z 0) with hnn | hneg
      · rw [abs_of_nonneg hnn] at hnorm; linarith
      · rw [abs_of_neg hneg] at hnorm; change 0 < -(z 0); linarith
    · right; change -(z 1) ≠ 0; exact neg_ne_zero.mpr him
  have hsobSector : ∀ (U_s R_s W_s : Set PlaneCoord) (φ : PlaneCoord → PlaneCoord),
      IsOpen U_s → IsOpen R_s → IsOpen W_s → IsChartRelCompact W_s U_s →
      (∀ r : ℕ, ContDiffOn ℝ r φ U_s) → φ '' U_s = R_s →
      (∀ z ∈ U_s, endToDisc (φ z) = z) →
      (∀ y ∈ R_s, s₁' < y 1 ∧ y 1 < s₂') →
      IsChartSobolevVec R_s k 2 F → IsChartSobolevVec W_s k 2 H := by
    intro U_s R_s W_s φ hUs hRs hWs hrc hφ him hinv hs12 hsobR
    have hmaps : MapsTo φ U_s R_s := fun z hz => him ▸ mem_image_of_mem _ hz
    have hinv' : HasSmoothChartInverse U_s φ :=
      ⟨him ▸ hRs, endToDisc, fun r => (endToDisc_contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn, hinv⟩
    obtain ⟨_, _, V', hV'_open, hV'_rc, _, hpull⟩ :=
      chartCalculus.2.1 ι U_s R_s hUs hRs φ hφ hmaps hinv' k 2 hp W_s hWs hrc
    have hFV' : IsChartSobolevVec V' k 2 F := fun i => by
      obtain ⟨G', hG'⟩ := hsobR i
      exact ⟨G', fun ab hab => ⟨chartWeakDerivWord_mono_open hV'_open hRs
        (subset_closure.trans hV'_rc.2) (hG' ab hab).1,
        (hG' ab hab).2.mono_measure (Measure.restrict_mono (subset_closure.trans hV'_rc.2) le_rfl)⟩⟩
    obtain ⟨_, _, hmul⟩ := chartCalculus.2.2.1 ι R_s hRs M
      (fun r => (hM_smooth.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn) k 2 hp V' hV'_open hV'_rc
    have hMF := (hpull _ (hmul F hFV').1).1
    intro i
    refine (chartCalculus.1 W_s hWs k 2 hp _ _ ?_ (hMF i)).1
    refine (ae_restrict_iff' hWs.measurableSet).mpr (Eventually.of_forall fun z hz => ?_)
    have hzU : z ∈ U_s := hrc.2 (subset_closure hz)
    have hy := hs12 (φ z) (hmaps hzU)
    have hEq := hH (φ z) hy.1 hy.2
    rw [hinv z hzU] at hEq
    exact (congrFun hEq i).symm
  have hr₂'_pos : 0 < r₂' := by linarith
  have hsobW₁ : IsChartSobolevVec W₁ k 2 H :=
    hsobSector U₁ (rect (-1 / 2) (1 / 2) s₁' s₂') W₁ logChart1 hU₁_open (isOpen_rect _ _ _ _)
      hW₁_open hrc1 (logChart1_smooth fun _ hz => hz.2.2) (logChart1_image hr₁'_pos hr₂'_pos)
      (fun _ hz => endToDisc_logChart1 (Complex.slitPlane_ne_zero hz.2.2))
      (fun _ hy => ⟨hy.2.2.1, hy.2.2.2⟩) hsobM
  have hsobW₂ : IsChartSobolevVec W₂ k 2 H :=
    hsobSector U₂ (rect 0 1 s₁' s₂') W₂ logChart2 hU₂_open (isOpen_rect _ _ _ _)
      hW₂_open hrc2 (logChart2_smooth fun _ hz => hz.2.2) (logChart2_image hr₁'_pos hr₂'_pos)
      (fun _ hz => endToDisc_logChart2 (neg_ne_zero.mp (Complex.slitPlane_ne_zero hz.2.2)))
      (fun _ hy => ⟨hy.2.2.1, hy.2.2.2⟩) hsob0
  -- Glue W₁ and W₂ on Ann via `finiteCover`
  have hcov : Ann ⊆ ⋃ b : Bool, if b then W₁ else W₂ := by
    intro z hz
    have hpos : 0 < ‖z‖ := lt_trans (lt_trans hr₁'_pos hr₁') hz.1
    by_cases h0 : 0 ≤ z 0
    · exact mem_iUnion.mpr ⟨true, ⟨hz, show -(1 / 2) * ‖z‖ < z 0 by linarith⟩⟩
    · exact mem_iUnion.mpr ⟨false, ⟨hz, show z 0 < 1 / 2 * ‖z‖ by linarith⟩⟩
  intro i
  exact (chartCalculus.2.2.2 Bool Ann hAnn_open (fun b => if b then W₁ else W₂)
    (fun b => by cases b <;> assumption) hcov k 2 hp
    (fun _ z => H z i) (fun b => by cases b; exact hsobW₂ i; exact hsobW₁ i)
    (fun z => H z i) (fun _ => EventuallyEq.rfl)).1

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtMem
