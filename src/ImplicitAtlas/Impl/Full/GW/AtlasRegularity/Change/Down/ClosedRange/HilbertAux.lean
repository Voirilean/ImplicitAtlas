import Mathlib

/-!
Auxiliary analytic lemmas for the 1D `L^p` boundedness of the Poisson-regularized Hilbert
transform `hilbertReg ε f`:
1. `poissonReg_lp_le`: `L^p` contraction of the Poisson integral (`p ≥ 1`).
2. `cpow_re_bound`: elementary polar inequality for `Re(w^p)` on the right half-plane (`1 < p ≤ 2`).
3. `cauchyTransform`: real/imaginary decomposition and positive real part on the upper half-plane.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange

open MeasureTheory Set Filter Topology Real

/-- Poisson kernel `ε / (π (s² + ε²))` on `ℝ`. -/
def poissonKernel (ε s : ℝ) : ℝ :=
  Real.pi⁻¹ * (ε / (s ^ 2 + ε ^ 2))

/-- Poisson integral of `f` at height `ε > 0`. -/
def poissonReg (ε : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t : ℝ, poissonKernel ε (x - t) * f t

/-- Poisson-regularized Hilbert transform (conjugate Poisson integral) of `f` at height `ε > 0`. -/
def hilbertReg (ε : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.pi⁻¹ * ∫ t : ℝ, ((x - t) / ((x - t) ^ 2 + ε ^ 2)) * f t

/-- Analytic Cauchy-Poisson transform on the upper half-plane `{z : ℂ | 0 < z.im}`. -/
def cauchyTransform (f : ℝ → ℝ) (z : ℂ) : ℂ :=
  ((Real.pi : ℂ)⁻¹) * ∫ t : ℝ, (f t : ℂ) / (Complex.I * ((t : ℂ) - z))

lemma poissonKernel_pos {ε : ℝ} (hε : 0 < ε) (s : ℝ) : 0 < poissonKernel ε s := by
  unfold poissonKernel
  exact mul_pos (inv_pos.mpr Real.pi_pos) (div_pos hε (by positivity))

lemma poissonKernel_nonneg {ε : ℝ} (hε : 0 < ε) (s : ℝ) : 0 ≤ poissonKernel ε s :=
  (poissonKernel_pos hε s).le

lemma poissonKernel_continuous {ε : ℝ} (hε : 0 < ε) : Continuous (poissonKernel ε) := by
  unfold poissonKernel
  exact continuous_const.mul (continuous_const.div
    ((continuous_id.pow 2).add continuous_const) (fun _ => by positivity))

lemma integral_poissonKernel {ε : ℝ} (hε : 0 < ε) :
    ∫ s : ℝ, poissonKernel ε s = 1 := by
  have h1 : ∀ s : ℝ, poissonKernel ε s = Real.pi⁻¹ * (ε⁻¹ * (1 + (ε⁻¹ * s) ^ 2)⁻¹) := by
    intro s
    unfold poissonKernel
    have hε0 : ε ≠ 0 := hε.ne'
    have hd : s ^ 2 + ε ^ 2 ≠ 0 := by positivity
    have hd2 : 1 + (ε⁻¹ * s) ^ 2 ≠ 0 := by positivity
    field_simp [hε0, hd, hd2]
    ring
  simp_rw [h1, integral_mul_left]
  rw [Measure.integral_comp_mul_left (g := fun u => (1 + u ^ 2)⁻¹) ε⁻¹]
  simp only [abs_of_pos (inv_pos.mpr hε), smul_eq_mul, inv_inv, integral_univ_inv_one_add_sq,
    abs_of_pos hε]
  field_simp [hε.ne', Real.pi_pos.ne']

lemma integrable_poissonKernel {ε : ℝ} (hε : 0 < ε) : Integrable (poissonKernel ε) :=
  integrable_of_integral_eq_one (integral_poissonKernel hε)

lemma poissonReg_eq_conv (ε : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    poissonReg ε f x = ∫ s : ℝ, poissonKernel ε s * f (x - s) := by
  unfold poissonReg
  have h := integral_sub_left_eq_self (fun t => poissonKernel ε (x - t) * f t) volume x
  simpa only [sub_sub_cancel] using h.symm

lemma poissonReg_rpow_le {ε p : ℝ} (hε : 0 < ε) (hp : 1 ≤ p)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_supp : HasCompactSupport f)
    (hf_nn : ∀ t, 0 ≤ f t) (x : ℝ) :
    (poissonReg ε f x) ^ p ≤ ∫ s : ℝ, poissonKernel ε s * (f (x - s)) ^ p := by
  rw [poissonReg_eq_conv]
  let K : ℝ → NNReal := fun s => ⟨poissonKernel ε s, poissonKernel_nonneg hε s⟩
  have hK_meas : Measurable K := (poissonKernel_continuous hε).measurable.subtype_mk
  let μ : Measure ℝ := volume.withDensity (fun s => (K s : ENNReal))
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    have hEq : (fun s => (K s : ENNReal)) = fun s => ENNReal.ofReal (poissonKernel ε s) := by
      funext s
      exact (ENNReal.ofReal_eq_coe_nnreal (poissonKernel_nonneg hε s)).symm
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hEq,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_poissonKernel hε)
        (ae_of_all _ (poissonKernel_nonneg hε)), integral_poissonKernel hε, ENNReal.ofReal_one]
  obtain ⟨M, hM_norm⟩ := hf_cont.bounded_above_of_compact_support hf_supp
  have hM : ∀ t, f t ≤ M := fun t => le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using hM_norm t)
  have hint_g : Integrable (fun s => f (x - s)) μ := by
    rw [integrable_withDensity_iff_integrable_smul hK_meas]
    have hcont_sm : Continuous (fun s => K s • f (x - s)) :=
      (poissonKernel_continuous hε).mul (hf_cont.comp (continuous_const.sub continuous_id))
    refine ((integrable_poissonKernel hε).mul_const M).mono' hcont_sm.aestronglyMeasurable
      (ae_of_all _ fun s => ?_)
    change |poissonKernel ε s * f (x - s)| ≤ poissonKernel ε s * M
    rw [abs_of_nonneg (mul_nonneg (poissonKernel_nonneg hε s) (hf_nn (x - s)))]
    exact mul_le_mul_of_nonneg_left (hM (x - s)) (poissonKernel_nonneg hε s)
  have hint_fg : Integrable (fun s => (f (x - s)) ^ p) μ := by
    rw [integrable_withDensity_iff_integrable_smul hK_meas]
    have hcont_sm : Continuous (fun s => K s • (f (x - s)) ^ p) :=
      (poissonKernel_continuous hε).mul
        ((hf_cont.comp (continuous_const.sub continuous_id)).rpow_const (fun _ => Or.inr (by linarith)))
    refine ((integrable_poissonKernel hε).mul_const (M ^ p)).mono' hcont_sm.aestronglyMeasurable
      (ae_of_all _ fun s => ?_)
    change |poissonKernel ε s * (f (x - s)) ^ p| ≤ poissonKernel ε s * M ^ p
    rw [abs_of_nonneg (mul_nonneg (poissonKernel_nonneg hε s) (rpow_nonneg (hf_nn (x - s)) p))]
    exact mul_le_mul_of_nonneg_left
      (rpow_le_rpow (hf_nn (x - s)) (hM (x - s)) (by linarith)) (poissonKernel_nonneg hε s)
  have hjensen := (convexOn_rpow hp).map_integral_le
    (continuous_rpow_const (by linarith)).continuousOn isClosed_Ici
    (ae_of_all _ fun s => hf_nn (x - s)) hint_g hint_fg
  have h_eq1 : ∫ s, f (x - s) ∂μ = ∫ s, poissonKernel ε s * f (x - s) := by
    rw [integral_withDensity_eq_integral_smul hK_meas]; rfl
  have h_eq2 : ∫ s, (f (x - s)) ^ p ∂μ = ∫ s, poissonKernel ε s * (f (x - s)) ^ p := by
    rw [integral_withDensity_eq_integral_smul hK_meas]; rfl
  rwa [h_eq1, h_eq2] at hjensen

/-- `L^p` contraction of the Poisson integral for `p ≥ 1` and nonnegative compactly supported `f`. -/
theorem poissonReg_lp_le {ε p : ℝ} (hε : 0 < ε) (hp : 1 ≤ p)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_supp : HasCompactSupport f)
    (hf_nn : ∀ t, 0 ≤ f t) :
    Integrable (fun x => (poissonReg ε f x) ^ p) ∧
    ∫ x : ℝ, (poissonReg ε f x) ^ p ≤ ∫ t : ℝ, (f t) ^ p := by
  have hfp_cont : Continuous (fun t => (f t) ^ p) :=
    hf_cont.rpow_const (fun _ => Or.inr (by linarith))
  have hfp_supp : HasCompactSupport (fun t => (f t) ^ p) :=
    hf_supp.comp_left (g := fun y : ℝ => y ^ p) (Real.zero_rpow (by linarith))
  have hfp_int : Integrable (fun t => (f t) ^ p) := hfp_cont.integrable_of_hasCompactSupport hfp_supp
  have hprod_cont : Continuous (fun q : ℝ × ℝ => poissonKernel ε q.2 * (f (q.1 - q.2)) ^ p) :=
    ((poissonKernel_continuous hε).comp continuous_snd).mul
      (hfp_cont.comp (continuous_fst.sub continuous_snd))
  have hprod_int : Integrable (fun q : ℝ × ℝ => poissonKernel ε q.2 * (f (q.1 - q.2)) ^ p)
      (volume.prod volume) := by
    rw [integrable_prod_iff' hprod_cont.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun s => (hfp_int.comp_sub_right s).const_mul (poissonKernel ε s), ?_⟩
    have hnorm_eq : (fun s : ℝ => ∫ x : ℝ, ‖poissonKernel ε s * (f (x - s)) ^ p‖) =
        fun s => poissonKernel ε s * ∫ t : ℝ, (f t) ^ p := by
      funext s
      have hnn : ∀ x, ‖poissonKernel ε s * (f (x - s)) ^ p‖ =
          poissonKernel ε s * (f (x - s)) ^ p := fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg
          (mul_nonneg (poissonKernel_nonneg hε s) (rpow_nonneg (hf_nn (x - s)) p))]
      simp_rw [hnn, integral_mul_left]
      rw [integral_sub_right_eq_self (fun t => (f t) ^ p) s]
    rw [hnorm_eq]
    exact (integrable_poissonKernel hε).mul_const _
  have hupper_int : Integrable (fun x : ℝ => ∫ s : ℝ, poissonKernel ε s * (f (x - s)) ^ p) :=
    hprod_int.integral_prod_left
  have hp_cont : Continuous (poissonReg ε f) := by
    refine continuous_of_dominated (bound := fun t => Real.pi⁻¹ * ε⁻¹ * |f t|)
      (fun x => ((poissonKernel_continuous hε).comp (continuous_const.sub continuous_id)
        |>.mul hf_cont).aestronglyMeasurable)
      (fun x => ae_of_all _ fun t => ?_) ?_
      (ae_of_all _ fun t => ((poissonKernel_continuous hε).comp (continuous_id.sub continuous_const)
        |>.mul continuous_const))
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (poissonKernel_pos hε (x - t))]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      unfold poissonKernel
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr Real.pi_pos.le)
      rw [div_le_iff₀ (by positivity)]
      have hε_eq : ε = ε⁻¹ * ε ^ 2 := by field_simp [hε.ne']; ring
      have hsq : 0 ≤ ε⁻¹ * (x - t) ^ 2 := mul_nonneg (inv_nonneg.mpr hε.le) (sq_nonneg _)
      linarith
    · exact (hf_cont.abs.integrable_of_hasCompactSupport hf_supp.abs).const_mul _
  have hreg_nn : ∀ x, 0 ≤ poissonReg ε f x := fun x =>
    integral_nonneg fun t => mul_nonneg (poissonKernel_nonneg hε (x - t)) (hf_nn t)
  have hint_lhs : Integrable (fun x => (poissonReg ε f x) ^ p) := by
    have hcont_pow : Continuous (fun x => (poissonReg ε f x) ^ p) :=
      hp_cont.rpow_const (fun _ => Or.inr (by linarith))
    refine hupper_int.mono' hcont_pow.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (hreg_nn x) p)]
    exact poissonReg_rpow_le hε hp hf_cont hf_supp hf_nn x
  refine ⟨hint_lhs, ?_⟩
  calc ∫ x : ℝ, (poissonReg ε f x) ^ p
      ≤ ∫ x : ℝ, ∫ s : ℝ, poissonKernel ε s * (f (x - s)) ^ p :=
        integral_mono hint_lhs hupper_int (poissonReg_rpow_le hε hp hf_cont hf_supp hf_nn)
    _ = ∫ s : ℝ, ∫ x : ℝ, poissonKernel ε s * (f (x - s)) ^ p :=
        integral_integral_swap hprod_int
    _ = ∫ s : ℝ, poissonKernel ε s * ∫ t : ℝ, (f t) ^ p := by
        refine integral_congr_ae (ae_of_all _ fun s => ?_)
        dsimp only
        rw [integral_mul_left, integral_sub_right_eq_self (fun t => (f t) ^ p) s]
    _ = ∫ t : ℝ, (f t) ^ p := by
        rw [integral_mul_right, integral_poissonKernel hε, one_mul]

/-- Elementary polar inequality for `Re(w^p)` on the right half-plane `0 < w.re` when `1 < p ≤ 2`. -/
theorem cpow_re_bound {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧
      ∀ w : ℂ, 0 < w.re → α * |w.im| ^ p ≤ -(w ^ (p : ℂ)).re + C * w.re ^ p := by
  have hcos_neg : Real.cos (p * (Real.pi / 2)) < 0 := by
    apply Real.cos_neg_of_pi_div_two_lt_of_lt <;> nlinarith [Real.pi_pos]
  let α : ℝ := -Real.cos (p * (Real.pi / 2)) / 2
  have hα : 0 < α := by unfold α; linarith
  let h : ℝ → ℝ := fun θ => α * |Real.sin θ| ^ p + Real.cos (p * θ)
  have hh_cont : Continuous h := by
    unfold h
    exact (continuous_const.mul ((Real.continuous_sin.abs).rpow_const
      (fun _ => Or.inr (by linarith)))).add (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hh_pi2 : h (Real.pi / 2) < 0 := by
    simp only [h, Real.sin_pi_div_two, abs_one, Real.one_rpow, mul_one, α]; linarith
  have hnhds : ∀ᶠ θ in 𝓝 (Real.pi / 2), h θ < 0 :=
    hh_cont.continuousAt.eventually (Iio_mem_nhds hh_pi2)
  rw [Metric.eventually_nhds_iff] at hnhds
  obtain ⟨δ₀, hδ₀, hδ₀_prop⟩ := hnhds
  let δ : ℝ := min (δ₀ / 2) (Real.pi / 4)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀) (by positivity)
  have hδ_lt_pi2 : δ < Real.pi / 2 := lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos])
  have hsin_pos : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ_pos (by linarith [Real.pi_pos])
  let C : ℝ := (α + 1) / (Real.sin δ) ^ p
  have hC : 0 < C := div_pos (by linarith) (rpow_pos_of_pos hsin_pos p)
  refine ⟨α, C, hα, hC, fun w hw => ?_⟩
  have hw0 : w ≠ 0 := by intro h0; rw [h0] at hw; simp at hw
  have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  set θ := w.arg
  have hcos_eq : Real.cos θ = w.re / ‖w‖ := by
    rw [Complex.cos_arg hw0, Complex.norm_eq_abs]
  have hsin_eq : Real.sin θ = w.im / ‖w‖ := by
    rw [Complex.sin_arg, Complex.norm_eq_abs]
  have hre_eq : w.re = ‖w‖ * Real.cos θ := by rw [hcos_eq, mul_div_cancel₀ _ hnorm_pos.ne']
  have him_eq : w.im = ‖w‖ * Real.sin θ := by rw [hsin_eq, mul_div_cancel₀ _ hnorm_pos.ne']
  have hcos_pos : 0 < Real.cos θ := by rw [hcos_eq]; exact div_pos hw hnorm_pos
  have hθ_abs : |θ| < Real.pi / 2 := by
    have h1 : |θ| ≤ Real.pi := by
      rw [abs_le]; exact ⟨(Complex.neg_pi_lt_arg w).le, Complex.arg_le_pi w⟩
    by_contra hge
    push_neg at hge
    have hcos_le : Real.cos |θ| ≤ 0 := by
      have : Real.cos |θ| ≤ Real.cos (Real.pi / 2) :=
        Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) h1 hge
      simpa [Real.cos_pi_div_two] using this
    rw [Real.cos_abs] at hcos_le
    linarith
  have hcpow_re : (w ^ (p : ℂ)).re = ‖w‖ ^ p * Real.cos (p * θ) := by
    rw [Complex.cpow_def_of_ne_zero hw0, Complex.exp_re]
    simp only [Complex.mul_re, Complex.log_re, Complex.ofReal_re, Complex.log_im,
      Complex.ofReal_im, mul_zero, sub_zero, Complex.mul_im, zero_add]
    rw [Real.rpow_def_of_pos hnorm_pos, Complex.norm_eq_abs, mul_comm (Real.log (Complex.abs w)) p,
      mul_comm θ p]
  have htrig : h θ ≤ C * (Real.cos θ) ^ p := by
    by_cases hcase : |θ| ≤ Real.pi / 2 - δ
    · have hcos_ge : Real.sin δ ≤ Real.cos θ := by
        rw [← Real.cos_pi_div_two_sub, ← Real.cos_abs θ]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) (by linarith) hcase
      have h1 : h θ ≤ α + 1 := by
        unfold h
        have hsin1 : |Real.sin θ| ^ p ≤ 1 := by
          calc |Real.sin θ| ^ p ≤ 1 ^ p := rpow_le_rpow (abs_nonneg _) (abs_sin_le_one θ) (by linarith)
            _ = 1 := Real.one_rpow p
        nlinarith [Real.cos_le_one (p * θ)]
      have h2 : α + 1 ≤ C * (Real.cos θ) ^ p := by
        unfold C
        rw [div_mul_eq_mul_div, le_div_iff₀ (rpow_pos_of_pos hsin_pos p)]
        exact mul_le_mul_of_nonneg_left
          (rpow_le_rpow hsin_pos.le hcos_ge (by linarith)) (by linarith)
      exact h1.trans h2
    · push_neg at hcase
      have hdist : dist |θ| (Real.pi / 2) < δ₀ := by
        rw [Real.dist_eq, abs_of_neg (by linarith)]
        have : δ ≤ δ₀ / 2 := min_le_left _ _
        linarith
      have hneg : h |θ| < 0 := hδ₀_prop hdist
      have heven : h |θ| = h θ := by
        unfold h
        rcases le_total 0 θ with h0 | h0
        · rw [abs_of_nonneg h0]
        · rw [abs_of_nonpos h0, Real.sin_neg, abs_neg, mul_neg, Real.cos_neg]
      rw [heven] at hneg
      exact le_trans hneg.le (mul_nonneg hC.le (rpow_nonneg hcos_pos.le p))
  have hscaled := mul_le_mul_of_nonneg_left htrig (rpow_nonneg hnorm_pos.le p)
  have hlhs : ‖w‖ ^ p * h θ = α * |w.im| ^ p + (w ^ (p : ℂ)).re := by
    rw [hcpow_re, him_eq, abs_mul, abs_of_pos hnorm_pos,
      Real.mul_rpow hnorm_pos.le (abs_nonneg _)]
    dsimp only [h]; ring
  have hrhs : ‖w‖ ^ p * (C * (Real.cos θ) ^ p) = C * w.re ^ p := by
    rw [hre_eq, Real.mul_rpow hnorm_pos.le hcos_pos.le]; ring
  linarith

lemma cauchyTransform_re_im {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_supp : HasCompactSupport f)
    {z : ℂ} (hz : 0 < z.im) :
    (cauchyTransform f z).re = poissonReg z.im f z.re ∧
    (cauchyTransform f z).im = hilbertReg z.im f z.re := by
  have hint : Integrable (fun t : ℝ => (f t : ℂ) / (Complex.I * ((t : ℂ) - z))) := by
    have hcont : Continuous (fun t : ℝ => (f t : ℂ) / (Complex.I * ((t : ℂ) - z))) := by
      refine (Complex.continuous_ofReal.comp hf_cont).div ?_ fun t => ?_
      · exact continuous_const.mul (Complex.continuous_ofReal.sub continuous_const)
      · refine mul_ne_zero Complex.I_ne_zero ?_
        intro h0; have := congrArg Complex.im h0; simp at this; linarith
    have hsupp : HasCompactSupport (fun t : ℝ => (f t : ℂ) / (Complex.I * ((t : ℂ) - z))) :=
      hf_supp.mono' fun t ht => subset_tsupport f (by
        intro hft
        exact ht (by simp [hft]))
    exact hcont.integrable_of_hasCompactSupport hsupp
  have hterm : ∀ t : ℝ,
      ((f t : ℂ) / (Complex.I * ((t : ℂ) - z))).re =
        (z.im / ((z.re - t) ^ 2 + z.im ^ 2)) * f t ∧
      ((f t : ℂ) / (Complex.I * ((t : ℂ) - z))).im =
        ((z.re - t) / ((z.re - t) ^ 2 + z.im ^ 2)) * f t := by
    intro t
    have hden : Complex.normSq (Complex.I * ((t : ℂ) - z)) = (z.re - t) ^ 2 + z.im ^ 2 := by
      rw [Complex.normSq_mul, Complex.normSq_I, one_mul, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, zero_sub]
      ring
    have h1 : (Complex.I * ((t : ℂ) - z)).re = z.im := by simp [Complex.mul_re]
    have h2 : (Complex.I * ((t : ℂ) - z)).im = t - z.re := by simp [Complex.mul_im]
    constructor
    · rw [Complex.div_re, hden, h1, h2]
      simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]; ring
    · rw [Complex.div_im, hden, h1, h2]
      simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_sub]; ring
  have hre_int : (∫ t : ℝ, (f t : ℂ) / (Complex.I * ((t : ℂ) - z))).re =
      ∫ t : ℝ, ((f t : ℂ) / (Complex.I * ((t : ℂ) - z))).re :=
    (Complex.reCLM.integral_comp_comm hint).symm
  have him_int : (∫ t : ℝ, (f t : ℂ) / (Complex.I * ((t : ℂ) - z))).im =
      ∫ t : ℝ, ((f t : ℂ) / (Complex.I * ((t : ℂ) - z))).im :=
    (Complex.imCLM.integral_comp_comm hint).symm
  unfold cauchyTransform poissonReg hilbertReg poissonKernel
  rw [show ((Real.pi : ℂ)⁻¹) = ((Real.pi⁻¹ : ℝ) : ℂ) by simp]
  rw [Complex.mul_re, Complex.mul_im]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, zero_add, add_zero]
  rw [hre_int, him_int]
  constructor
  · rw [← integral_mul_left]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only; rw [(hterm t).1]; ring
  · congr 1
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    exact (hterm t).2

lemma cauchyTransform_re_pos {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_supp : HasCompactSupport f)
    (hf_nn : ∀ t, 0 ≤ f t) (hf_pos : ∃ t₀, 0 < f t₀) {z : ℂ} (hz : 0 < z.im) :
    0 < (cauchyTransform f z).re := by
  rw [(cauchyTransform_re_im hf_cont hf_supp hz).1]
  unfold poissonReg
  obtain ⟨t₀, ht₀⟩ := hf_pos
  have hg_cont : Continuous (fun t => poissonKernel z.im (z.re - t) * f t) :=
    ((poissonKernel_continuous hz).comp (continuous_const.sub continuous_id)).mul hf_cont
  have hg_int : Integrable (fun t => poissonKernel z.im (z.re - t) * f t) :=
    hg_cont.integrable_of_hasCompactSupport hf_supp.mul_left
  exact integral_pos_of_integrable_nonneg_nonzero hg_cont hg_int
    (fun t => mul_nonneg (poissonKernel_nonneg hz _) (hf_nn t))
    (mul_ne_zero (poissonKernel_pos hz _).ne' ht₀.ne')

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange

end
