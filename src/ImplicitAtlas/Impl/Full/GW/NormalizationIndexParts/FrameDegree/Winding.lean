import ImplicitAtlas.Specs.Full.AN.GWModuli
import ImplicitAtlas.Impl.Full.GW.FirstChernPairing.Basic

/-!
# Explicit positive affine triangle and winding number

For any center `w₀ : ℂ` and radius `r > 0`, the affine triangle with vertices
`w₀ + r`, `w₀ + r i`, `w₀ + r (-1 - i)` is positively oriented, contains `w₀` in its
interior, fits in `Metric.ball w₀ (2 * r)`, and has total boundary winding number `m`
for the map `z ↦ (z - w₀)^m` (`m : ℤ`).
-/

noncomputable section

open scoped Topology
open Set Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.AN.SingHom
open ImplicitAtlas.Full.GW.Chern
open ImplicitAtlas.Impl.Full.GW.FirstChernPairing.Basic

namespace ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.FrameDegree

/-- First vertex of the explicit positive triangle around `w₀` of scale `r`. -/
def triA (w₀ : ℂ) (r : ℝ) : ℂ := w₀ + (r : ℂ)

/-- Second vertex of the explicit positive triangle around `w₀` of scale `r`. -/
def triB (w₀ : ℂ) (r : ℝ) : ℂ := w₀ + (r : ℂ) * Complex.I

/-- Third vertex of the explicit positive triangle around `w₀` of scale `r`. -/
def triC (w₀ : ℂ) (r : ℝ) : ℂ := w₀ + (r : ℂ) * (-1 - Complex.I)

theorem isPositiveTriangle_tri (w₀ : ℂ) {r : ℝ} (hr : 0 < r) :
    IsPositiveTriangle (triA w₀ r) (triB w₀ r) (triC w₀ r) := by
  unfold IsPositiveTriangle triA triB triC
  have hba : w₀ + (r : ℂ) * Complex.I - (w₀ + (r : ℂ)) = (r : ℂ) * (Complex.I - 1) := by ring
  have hca : w₀ + (r : ℂ) * (-1 - Complex.I) - (w₀ + (r : ℂ)) = (r : ℂ) * (-2 - Complex.I) := by ring
  rw [hba, hca]
  simp only [map_mul, Complex.conj_ofReal, map_sub, Complex.conj_I, map_one,
    Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
    Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
    Complex.re_ofNat, Complex.im_ofNat]
  nlinarith

theorem mem_interior_tri (w₀ : ℂ) {r : ℝ} (hr : 0 < r) :
    w₀ ∈ interior (convexHull ℝ ({triA w₀ r, triB w₀ r, triC w₀ r} : Set ℂ)) := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨r / 6, by linarith, fun z hz => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm, Complex.norm_eq_abs] at hz
  have hre : |(z - w₀).re| < r / 6 := lt_of_le_of_lt (Complex.abs_re_le_abs _) hz
  have him : |(z - w₀).im| < r / 6 := lt_of_le_of_lt (Complex.abs_im_le_abs _) hz
  rw [abs_lt] at hre him
  set u := (z - w₀).re / r with hu
  set v := (z - w₀).im / r with hv
  have hu1 : -(1 / 6 : ℝ) < u := by
    rw [hu, lt_div_iff₀ hr]; linarith
  have hu2 : u < 1 / 6 := by
    rw [hu, div_lt_iff₀ hr]; linarith
  have hv1 : -(1 / 6 : ℝ) < v := by
    rw [hv, lt_div_iff₀ hr]; linarith
  have hv2 : v < 1 / 6 := by
    rw [hv, div_lt_iff₀ hr]; linarith
  set t : ℝ := (1 - u - v) / 3 with ht
  set x : ℝ := t + u with hx
  set y : ℝ := t + v with hy
  have ht0 : 0 ≤ t := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hy0 : 0 ≤ y := by linarith
  have hsum : x + y + t = 1 := by rw [hx, hy, ht]; ring
  have hcomb : x • triA w₀ r + y • triB w₀ r + t • triC w₀ r = z := by
    apply Complex.ext
    · simp only [triA, triB, triC, Complex.real_smul, Complex.add_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.sub_re, Complex.neg_re, Complex.one_re, Complex.one_im,
        Complex.sub_im, Complex.neg_im, zero_mul, mul_zero, mul_one, sub_zero, add_zero]
      have hru : r * u = z.re - w₀.re := by
        simpa [Complex.sub_re] using mul_div_cancel₀ (z - w₀).re hr.ne'
      linear_combination w₀.re * hsum + r * hx + hru
    · simp only [triA, triB, triC, Complex.real_smul, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.sub_re, Complex.neg_re, Complex.one_re, Complex.one_im,
        Complex.sub_im, Complex.neg_im, zero_mul, mul_zero, mul_one, sub_zero, add_zero]
      have hrv : r * v = z.im - w₀.im := by
        simpa [Complex.sub_im] using mul_div_cancel₀ (z - w₀).im hr.ne'
      linear_combination w₀.im * hsum + r * hy + hrv
  rw [← hcomb]
  have hmemA : triA w₀ r ∈ convexHull ℝ ({triA w₀ r, triB w₀ r, triC w₀ r} : Set ℂ) :=
    subset_convexHull ℝ _ (by simp)
  have hmemB : triB w₀ r ∈ convexHull ℝ ({triA w₀ r, triB w₀ r, triC w₀ r} : Set ℂ) :=
    subset_convexHull ℝ _ (by simp)
  have hmemC : triC w₀ r ∈ convexHull ℝ ({triA w₀ r, triB w₀ r, triC w₀ r} : Set ℂ) :=
    subset_convexHull ℝ _ (by simp)
  have hconv := convex_convexHull ℝ ({triA w₀ r, triB w₀ r, triC w₀ r} : Set ℂ)
  by_cases hxy : x + y = 0
  · have hx' : x = 0 := by linarith
    have hy' : y = 0 := by linarith
    have ht' : t = 1 := by linarith
    simpa [hx', hy', ht'] using hmemC
  · have hxy_pos : 0 < x + y := lt_of_le_of_ne (by linarith) (Ne.symm hxy)
    have hAB : (x / (x + y)) • triA w₀ r + (y / (x + y)) • triB w₀ r ∈
        convexHull ℝ ({triA w₀ r, triB w₀ r, triC w₀ r} : Set ℂ) :=
      hconv hmemA hmemB (div_nonneg hx0 hxy_pos.le) (div_nonneg hy0 hxy_pos.le) (by field_simp)
    have hABC := hconv hAB hmemC hxy_pos.le ht0 (by linarith)
    have heq : (x + y) • ((x / (x + y)) • triA w₀ r + (y / (x + y)) • triB w₀ r) + t • triC w₀ r =
        x • triA w₀ r + y • triB w₀ r + t • triC w₀ r := by
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hxy, mul_div_cancel₀ _ hxy]
    rwa [heq] at hABC

theorem triangleMap_tri_mem_ball (w₀ : ℂ) {r : ℝ} (hr : 0 < r) (p : stdSimplex ℝ (Fin 3)) :
    triangleMap (triA w₀ r) (triB w₀ r) (triC w₀ r) p ∈ Metric.ball w₀ (2 * r) := by
  rw [Metric.mem_ball, dist_eq_norm]
  have hsum : p.1 0 + p.1 1 + p.1 2 = 1 := by
    simpa [Fin.sum_univ_three] using p.2.2
  have hdiff : triangleMap (triA w₀ r) (triB w₀ r) (triC w₀ r) p - w₀ =
      p.1 0 • (r : ℂ) + p.1 1 • ((r : ℂ) * Complex.I) + p.1 2 • ((r : ℂ) * (-1 - Complex.I)) := by
    unfold triangleMap triA triB triC
    simp only [Complex.real_smul]
    have hw : (p.1 0 : ℂ) * w₀ + (p.1 1 : ℂ) * w₀ + (p.1 2 : ℂ) * w₀ = w₀ := by
      rw [← add_mul, ← add_mul, ← Complex.ofReal_add, ← Complex.ofReal_add, hsum,
        Complex.ofReal_one, one_mul]
    linear_combination hw
  rw [hdiff]
  have h1 : ‖(r : ℂ)‖ = r := by simp [abs_of_pos hr]
  have h2 : ‖(r : ℂ) * Complex.I‖ = r := by simp [abs_of_pos hr]
  have h3 : ‖(r : ℂ) * (-1 - Complex.I)‖ < 2 * r := by
    rw [norm_mul, h1]
    have hsq : ‖(-1 - Complex.I : ℂ)‖ ^ 2 = 2 := by
      rw [Complex.norm_eq_abs, Complex.sq_abs, Complex.normSq_apply]
      norm_num
    have hlt : ‖(-1 - Complex.I : ℂ)‖ < 2 := by
      nlinarith [norm_nonneg (-1 - Complex.I : ℂ)]
    nlinarith
  have hp0 := p.2.1 0
  have hp1 := p.2.1 1
  have hp2 := p.2.1 2
  calc ‖p.1 0 • (r : ℂ) + p.1 1 • ((r : ℂ) * Complex.I) + p.1 2 • ((r : ℂ) * (-1 - Complex.I))‖
      ≤ ‖p.1 0 • (r : ℂ) + p.1 1 • ((r : ℂ) * Complex.I)‖ +
          ‖p.1 2 • ((r : ℂ) * (-1 - Complex.I))‖ := norm_add_le _ _
    _ ≤ ‖p.1 0 • (r : ℂ)‖ + ‖p.1 1 • ((r : ℂ) * Complex.I)‖ +
          ‖p.1 2 • ((r : ℂ) * (-1 - Complex.I))‖ := by
        linarith [norm_add_le (p.1 0 • (r : ℂ)) (p.1 1 • ((r : ℂ) * Complex.I))]
    _ = p.1 0 * r + p.1 1 * r + p.1 2 * ‖(r : ℂ) * (-1 - Complex.I)‖ := by
        simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hp0, abs_of_nonneg hp1,
          abs_of_nonneg hp2, h1, h2]
    _ < p.1 0 * (2 * r) + p.1 1 * (2 * r) + p.1 2 * (2 * r) := by
        by_cases h2z : p.1 2 = 0
        · rw [h2z]; nlinarith
        · have h2p : 0 < p.1 2 := lt_of_le_of_ne hp2 (Ne.symm h2z)
          nlinarith
    _ = 2 * r := by rw [← add_mul, ← add_mul, hsum, one_mul]

private theorem arg_one_add_I : Complex.arg (1 + Complex.I) = Real.pi / 4 := by
  have hsq : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have h : (1 + Complex.I : ℂ) = Real.sqrt 2 * Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    apply Complex.ext <;> simp [hsq]
  rw [h, Complex.arg_real_mul _ (Real.sqrt_pos.mpr (by norm_num)),
    Complex.arg_exp_mul_I, toIocMod_eq_self]
  constructor <;> linarith [Real.pi_pos]

private theorem arg_one_sub_I : Complex.arg (1 - Complex.I) = -(Real.pi / 4) := by
  have hsq : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have h : (1 - Complex.I : ℂ) = Real.sqrt 2 * Complex.exp ((-(Real.pi / 4) : ℝ) * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
    apply Complex.ext <;> simp [hsq]
  rw [h, Complex.arg_real_mul _ (Real.sqrt_pos.mpr (by norm_num)),
    Complex.arg_exp_mul_I, toIocMod_eq_self]
  constructor <;> linarith [Real.pi_pos]

private theorem edge_offset_0 (w₀ : ℂ) (r : ℝ) (t : Delta 1) :
    triangleMap (triA w₀ r) (triB w₀ r) (triC w₀ r) (faceMap 1 0 t) - w₀ =
      (r : ℂ) * (-(t.1 1 : ℂ) + ((t.1 0 - t.1 1 : ℝ) : ℂ) * Complex.I) := by
  have hsum : t.1 0 + t.1 1 = 1 := by simpa [Fin.sum_univ_two] using t.2.2
  have h0 : (faceMap 1 0 t).1 0 = 0 := rfl
  have h1 : (faceMap 1 0 t).1 1 = t.1 0 := rfl
  have h2 : (faceMap 1 0 t).1 2 = t.1 1 := rfl
  unfold triangleMap triA triB triC
  rw [h0, h1, h2]
  simp only [Complex.real_smul, zero_mul, zero_add]
  have hw : (t.1 0 : ℂ) * w₀ + (t.1 1 : ℂ) * w₀ = w₀ := by
    rw [← add_mul, ← Complex.ofReal_add, hsum, Complex.ofReal_one, one_mul]
  push_cast
  linear_combination hw

private theorem edge_offset_1 (w₀ : ℂ) (r : ℝ) (t : Delta 1) :
    triangleMap (triA w₀ r) (triB w₀ r) (triC w₀ r) (faceMap 1 1 t) - w₀ =
      (r : ℂ) * (((t.1 0 - t.1 1 : ℝ) : ℂ) - (t.1 1 : ℂ) * Complex.I) := by
  have hsum : t.1 0 + t.1 1 = 1 := by simpa [Fin.sum_univ_two] using t.2.2
  have h0 : (faceMap 1 1 t).1 0 = t.1 0 := rfl
  have h1 : (faceMap 1 1 t).1 1 = 0 := rfl
  have h2 : (faceMap 1 1 t).1 2 = t.1 1 := rfl
  unfold triangleMap triA triB triC
  rw [h0, h1, h2]
  simp only [Complex.real_smul, zero_mul, add_zero]
  have hw : (t.1 0 : ℂ) * w₀ + (t.1 1 : ℂ) * w₀ = w₀ := by
    rw [← add_mul, ← Complex.ofReal_add, hsum, Complex.ofReal_one, one_mul]
  push_cast
  linear_combination hw

private theorem edge_offset_2 (w₀ : ℂ) (r : ℝ) (t : Delta 1) :
    triangleMap (triA w₀ r) (triB w₀ r) (triC w₀ r) (faceMap 1 2 t) - w₀ =
      (r : ℂ) * ((t.1 0 : ℂ) + (t.1 1 : ℂ) * Complex.I) := by
  have hsum : t.1 0 + t.1 1 = 1 := by simpa [Fin.sum_univ_two] using t.2.2
  have h0 : (faceMap 1 2 t).1 0 = t.1 0 := rfl
  have h1 : (faceMap 1 2 t).1 1 = t.1 1 := rfl
  have h2 : (faceMap 1 2 t).1 2 = 0 := rfl
  unfold triangleMap triA triB triC
  rw [h0, h1, h2]
  simp only [Complex.real_smul, zero_mul, add_zero]
  have hw : (t.1 0 : ℂ) * w₀ + (t.1 1 : ℂ) * w₀ = w₀ := by
    rw [← add_mul, ← Complex.ofReal_add, hsum, Complex.ofReal_one, one_mul]
  push_cast
  linear_combination hw

private theorem continuous_edge_offset (w₀ : ℂ) (r : ℝ) (i : Fin 3) :
    Continuous (fun t : Delta 1 =>
      triangleMap (triA w₀ r) (triB w₀ r) (triC w₀ r) (faceMap 1 i t) - w₀) := by
  have hc : Continuous (triangleMap (triA w₀ r) (triB w₀ r) (triC w₀ r)) := by
    unfold triangleMap
    have hi : ∀ k : Fin 3, Continuous (fun p : stdSimplex ℝ (Fin 3) => p.1 k) :=
      fun k => (continuous_apply k).comp continuous_subtype_val
    exact (((hi 0).smul continuous_const).add ((hi 1).smul continuous_const)).add
      ((hi 2).smul continuous_const)
  exact (hc.comp (faceMap 1 i).continuous).sub continuous_const

/-- Winding number of `(z - w₀)^m` along the boundary of the explicit positive triangle
`triA w₀ r, triB w₀ r, triC w₀ r` equals `m`. -/
theorem tri_winding_sum (w₀ : ℂ) {r : ℝ} (hr : 0 < r) (m : ℤ)
    (L : Fin 3 → C(Delta 1, ℂ))
    (hL : ∀ i t, Complex.exp (L i t) =
      (triangleMap (triA w₀ r) (triB w₀ r) (triC w₀ r) (faceMap 1 i t) - w₀) ^ m) :
    (∑ i : Fin 3, (-1 : ℝ) ^ i.val * (wd (L i)).im) / (2 * Real.pi) = (m : ℝ) := by
  let g : Fin 3 → Delta 1 → ℂ := fun i t =>
    triangleMap (triA w₀ r) (triB w₀ r) (triC w₀ r) (faceMap 1 i t) - w₀
  -- Standard continuous logarithms for the three edges
  have hslit0 : ∀ t : Delta 1, -g 0 t ∈ Complex.slitPlane := by
    intro t
    have hsum : t.1 0 + t.1 1 = 1 := by simpa [Fin.sum_univ_two] using t.2.2
    rw [Complex.mem_slitPlane_iff]
    have hg0 : -g 0 t = (r : ℂ) * ((t.1 1 : ℂ) + ((t.1 1 - t.1 0 : ℝ) : ℂ) * Complex.I) := by
      dsimp only [g]; rw [edge_offset_0]; push_cast; ring
    rw [hg0]
    by_cases h1 : t.1 1 = 0
    · right
      have h0 : t.1 0 = 1 := by linarith
      simp [h1, h0, hr.ne']
    · left
      have h1p : 0 < t.1 1 := lt_of_le_of_ne (t.2.1 1) (Ne.symm h1)
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
        Complex.I_re, Complex.I_im, Complex.add_im]
      nlinarith
  have hslit1 : ∀ t : Delta 1, Complex.I * g 1 t ∈ Complex.slitPlane := by
    intro t
    have hsum : t.1 0 + t.1 1 = 1 := by simpa [Fin.sum_univ_two] using t.2.2
    rw [Complex.mem_slitPlane_iff]
    have hg1 : Complex.I * g 1 t =
        (r : ℂ) * ((t.1 1 : ℂ) + ((t.1 0 - t.1 1 : ℝ) : ℂ) * Complex.I) := by
      dsimp only [g]; rw [edge_offset_1]
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      push_cast; linear_combination -(r : ℂ) * (t.1 1 : ℂ) * hI2
    rw [hg1]
    by_cases h1 : t.1 1 = 0
    · right
      have h0 : t.1 0 = 1 := by linarith
      simp [h1, h0, hr.ne']
    · left
      have h1p : 0 < t.1 1 := lt_of_le_of_ne (t.2.1 1) (Ne.symm h1)
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
        Complex.I_re, Complex.I_im, Complex.add_im]
      nlinarith
  have hslit2 : ∀ t : Delta 1, g 2 t ∈ Complex.slitPlane := by
    intro t
    have hsum : t.1 0 + t.1 1 = 1 := by simpa [Fin.sum_univ_two] using t.2.2
    rw [Complex.mem_slitPlane_iff]
    have hg2 : g 2 t = (r : ℂ) * ((t.1 0 : ℂ) + (t.1 1 : ℂ) * Complex.I) := edge_offset_2 w₀ r t
    rw [hg2]
    by_cases h0 : t.1 0 = 0
    · right
      have h1 : t.1 1 = 1 := by linarith
      simp [h0, h1, hr.ne']
    · left
      have h0p : 0 < t.1 0 := lt_of_le_of_ne (t.2.1 0) (Ne.symm h0)
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
        Complex.I_re, Complex.I_im, Complex.add_im]
      nlinarith
  let L0 : C(Delta 1, ℂ) :=
    ⟨fun t => Complex.log (-g 0 t) + (Real.pi : ℂ) * Complex.I,
      (continuous_iff_continuousAt.mpr fun t =>
        ContinuousAt.comp (g := Complex.log) (f := fun t => -g 0 t)
          (Complex.hasDerivAt_log (hslit0 t)).continuousAt
          (continuous_edge_offset w₀ r 0).neg.continuousAt).add continuous_const⟩
  let L1 : C(Delta 1, ℂ) :=
    ⟨fun t => Complex.log (Complex.I * g 1 t) - ((Real.pi / 2 : ℝ) : ℂ) * Complex.I,
      (continuous_iff_continuousAt.mpr fun t =>
        ContinuousAt.comp (g := Complex.log) (f := fun t => Complex.I * g 1 t)
          (Complex.hasDerivAt_log (hslit1 t)).continuousAt
          (continuous_const.mul (continuous_edge_offset w₀ r 1)).continuousAt).sub continuous_const⟩
  let L2 : C(Delta 1, ℂ) :=
    ⟨fun t => Complex.log (g 2 t),
      continuous_iff_continuousAt.mpr fun t =>
        ContinuousAt.comp (g := Complex.log) (f := fun t => g 2 t)
          (Complex.hasDerivAt_log (hslit2 t)).continuousAt
          (continuous_edge_offset w₀ r 2).continuousAt⟩
  have hexp0 : ∀ t, Complex.exp (L0 t) = g 0 t := fun t => by
    change Complex.exp (Complex.log (-g 0 t) + (Real.pi : ℂ) * Complex.I) = g 0 t
    rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero (hslit0 t)),
      Complex.exp_pi_mul_I]
    ring
  have hexp_half : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
    rw [Complex.exp_mul_I]
    apply Complex.ext <;> simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hexp1 : ∀ t, Complex.exp (L1 t) = g 1 t := fun t => by
    change Complex.exp (Complex.log (Complex.I * g 1 t) - ((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = g 1 t
    rw [Complex.exp_sub, Complex.exp_log (Complex.slitPlane_ne_zero (hslit1 t)), hexp_half]
    field_simp [Complex.I_ne_zero]
  have hexp2 : ∀ t, Complex.exp (L2 t) = g 2 t := fun t => by
    change Complex.exp (Complex.log (g 2 t)) = g 2 t
    exact Complex.exp_log (Complex.slitPlane_ne_zero (hslit2 t))
  -- Compare `L i` with `m * L_std i` using `wd_eq`
  have hscale : ∀ (f₁ f₂ : C(Delta 1, ℂ)) (i : Fin 3),
      (∀ t, Complex.exp (f₁ t) = (g i t) ^ m) →
      (∀ t, Complex.exp (f₂ t) = g i t) →
      (wd f₁).im = (m : ℝ) * (wd f₂).im := by
    intro f₁ f₂ i h₁ h₂
    let mf₂ : C(Delta 1, ℂ) := ⟨fun t => (m : ℂ) * f₂ t, continuous_const.mul f₂.continuous⟩
    have heq : wd f₁ = wd mf₂ := wd_eq f₁ mf₂ fun t => by
      rw [h₁ t]
      change (g i t) ^ m = Complex.exp ((m : ℂ) * f₂ t)
      rw [Complex.exp_int_mul, h₂ t]
    rw [heq]
    change ((m : ℂ) * f₂ (endpoint 1) - (m : ℂ) * f₂ (endpoint 0)).im = (m : ℝ) * (wd f₂).im
    rw [← mul_sub]
    change ((m : ℝ) * (wd f₂)).im = _
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  have hw0 : (wd (L 0)).im = (m : ℝ) * (wd L0).im := hscale (L 0) L0 0 (hL 0) hexp0
  have hw1 : (wd (L 1)).im = (m : ℝ) * (wd L1).im := hscale (L 1) L1 1 (hL 1) hexp1
  have hw2 : (wd (L 2)).im = (m : ℝ) * (wd L2).im := hscale (L 2) L2 2 (hL 2) hexp2
  -- Compute `(wd L0).im`, `(wd L1).im`, `(wd L2).im`
  have he00 : (endpoint 0).1 0 = 1 := by simp [endpoint]
  have he01 : (endpoint 0).1 1 = 0 := by simp [endpoint]
  have he10 : (endpoint 1).1 0 = 0 := by simp [endpoint]
  have he11 : (endpoint 1).1 1 = 1 := by simp [endpoint]
  have hval0 : (wd L0).im = 3 * Real.pi / 4 := by
    have ha : -g 0 (endpoint 1) = (r : ℂ) * (1 + Complex.I) := by
      dsimp only [g]; rw [edge_offset_0, he10, he11]; push_cast; ring
    have hb : -g 0 (endpoint 0) = (r : ℂ) * (-Complex.I) := by
      dsimp only [g]; rw [edge_offset_0, he00, he01]; push_cast; ring
    change (Complex.log (-g 0 (endpoint 1)) + (Real.pi : ℂ) * Complex.I -
      (Complex.log (-g 0 (endpoint 0)) + (Real.pi : ℂ) * Complex.I)).im = _
    rw [add_sub_add_right_eq_sub, Complex.sub_im, Complex.log_im, Complex.log_im, ha, hb,
      Complex.arg_real_mul _ hr, Complex.arg_real_mul _ hr, arg_one_add_I, Complex.arg_neg_I]
    ring
  have hval1 : (wd L1).im = -(3 * Real.pi / 4) := by
    have ha : Complex.I * g 1 (endpoint 1) = (r : ℂ) * (1 - Complex.I) := by
      dsimp only [g]; rw [edge_offset_1, he10, he11]
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      push_cast; linear_combination -(r : ℂ) * hI2
    have hb : Complex.I * g 1 (endpoint 0) = (r : ℂ) * Complex.I := by
      dsimp only [g]; rw [edge_offset_1, he00, he01]; push_cast; ring
    change (Complex.log (Complex.I * g 1 (endpoint 1)) - ((Real.pi / 2 : ℝ) : ℂ) * Complex.I -
      (Complex.log (Complex.I * g 1 (endpoint 0)) - ((Real.pi / 2 : ℝ) : ℂ) * Complex.I)).im = _
    rw [sub_sub_sub_cancel_right, Complex.sub_im, Complex.log_im, Complex.log_im, ha, hb,
      Complex.arg_real_mul _ hr, Complex.arg_real_mul _ hr, arg_one_sub_I, Complex.arg_I]
    ring
  have hval2 : (wd L2).im = Real.pi / 2 := by
    have ha : g 2 (endpoint 1) = (r : ℂ) * Complex.I := by
      dsimp only [g]; rw [edge_offset_2, he10, he11]; push_cast; ring
    have hb : g 2 (endpoint 0) = (r : ℂ) * 1 := by
      dsimp only [g]; rw [edge_offset_2, he00, he01]; push_cast; ring
    change (Complex.log (g 2 (endpoint 1)) - Complex.log (g 2 (endpoint 0))).im = _
    rw [Complex.sub_im, Complex.log_im, Complex.log_im, ha, hb,
      Complex.arg_real_mul _ hr, Complex.arg_real_mul _ hr, Complex.arg_I, Complex.arg_one]
    ring
  simp only [Fin.sum_univ_three, hw0, hw1, hw2, hval0, hval1, hval2,
    Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  field_simp [hpi]
  ring

end ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.FrameDegree
end
