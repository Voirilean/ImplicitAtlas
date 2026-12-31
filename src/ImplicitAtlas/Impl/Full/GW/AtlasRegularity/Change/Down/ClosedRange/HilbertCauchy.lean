import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange.HilbertAux

/-!
Holomorphicity, `O(1 / ‖z‖)` decay, and rectangle Cauchy integral vanishing for
`(cauchyTransform f z)^p` on the upper half-plane (`1 < p`).
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange

open MeasureTheory Set Filter Topology Real

lemma cauchyTransform_differentiableOn {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_supp : HasCompactSupport f) :
    DifferentiableOn ℂ (cauchyTransform f) {z : ℂ | 0 < z.im} := by
  intro z₀ hz₀
  refine DifferentiableAt.differentiableWithinAt ?_
  unfold cauchyTransform
  refine DifferentiableAt.const_mul ?_ _
  let δ : ℝ := z₀.im / 2
  have hδ : 0 < δ := half_pos hz₀
  let F : ℂ → ℝ → ℂ := fun z t => (f t : ℂ) / (Complex.I * ((t : ℂ) - z))
  let F' : ℂ → ℝ → ℂ := fun z t => (f t : ℂ) / (Complex.I * ((t : ℂ) - z) ^ 2)
  let bound : ℝ → ℝ := fun t => |f t| / δ ^ 2
  have hdist_im : ∀ z ∈ Metric.ball z₀ δ, |z.im - z₀.im| < δ := fun z hz => by
    calc |z.im - z₀.im| = |(z - z₀).im| := by simp
      _ ≤ Complex.abs (z - z₀) := Complex.abs_im_le_abs _
      _ = dist z z₀ := by rw [← Complex.norm_eq_abs, dist_eq_norm]
      _ < δ := Metric.mem_ball.mp hz
  have hsub_ne : ∀ z ∈ Metric.ball z₀ δ, ∀ t : ℝ, (t : ℂ) - z ≠ 0 := by
    intro z hz t h0
    have him := congrArg Complex.im h0
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.zero_im, zero_sub, neg_eq_zero] at him
    have h1 := hdist_im z hz
    rw [him, zero_sub, abs_neg, abs_of_pos hz₀] at h1
    have hzim_pos : 0 < z₀.im := hz₀
    dsimp only [δ] at h1
    linarith
  have hnorm_ge : ∀ z ∈ Metric.ball z₀ δ, ∀ t : ℝ, δ ≤ ‖(t : ℂ) - z‖ := by
    intro z hz t
    have h1 := hdist_im z hz
    have hzim : δ < z.im := by
      have h2 := (abs_lt.mp h1).1
      dsimp only [δ] at h2 ⊢
      linarith
    calc δ ≤ z.im := hzim.le
      _ = |((t : ℂ) - z).im| := by simp [abs_of_pos (lt_trans hδ hzim)]
      _ ≤ Complex.abs ((t : ℂ) - z) := Complex.abs_im_le_abs _
      _ = ‖(t : ℂ) - z‖ := (Complex.norm_eq_abs _).symm
  have hF_int : ∀ z ∈ Metric.ball z₀ δ, Integrable (F z) := by
    intro z hz
    have hcont : Continuous (F z) :=
      (Complex.continuous_ofReal.comp hf_cont).div
        (continuous_const.mul (Complex.continuous_ofReal.sub continuous_const))
        (fun t => mul_ne_zero Complex.I_ne_zero (hsub_ne z hz t))
    have hsupp : HasCompactSupport (F z) :=
      hf_supp.mono' fun t ht => subset_tsupport f (fun hft => ht (by simp [F, hft]))
    exact hcont.integrable_of_hasCompactSupport hsupp
  have hbound_int : Integrable bound :=
    (hf_cont.abs.integrable_of_hasCompactSupport hf_supp.abs).div_const (δ ^ 2)
  have hderiv : ∀ t : ℝ, ∀ z ∈ Metric.ball z₀ δ, HasDerivAt (fun w => F w t) (F' z t) z := by
    intro t z hz
    have h1 : HasDerivAt (fun w : ℂ => Complex.I * ((t : ℂ) - w)) (-Complex.I) z := by
      have := (hasDerivAt_const z (t : ℂ)).sub (hasDerivAt_id z)
      simpa using this.const_mul Complex.I
    have h2 := (hasDerivAt_const z (f t : ℂ)).div h1
      (mul_ne_zero Complex.I_ne_zero (hsub_ne z hz t))
    convert h2 using 1
    have hne : (t : ℂ) - z ≠ 0 := hsub_ne z hz t
    field_simp [F', Complex.I_ne_zero, hne]
    ring
  have hmeas_F' : AEStronglyMeasurable (F' z₀) volume := by
    have hcont : Continuous (F' z₀) :=
      (Complex.continuous_ofReal.comp hf_cont).div
        (continuous_const.mul ((Complex.continuous_ofReal.sub continuous_const).pow 2))
        (fun t => mul_ne_zero Complex.I_ne_zero (pow_ne_zero 2 (hsub_ne z₀ (Metric.mem_ball_self hδ) t)))
    exact hcont.aestronglyMeasurable
  have hF_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (F z) volume := by
    filter_upwards [Metric.ball_mem_nhds z₀ hδ] with z hz
    exact (hF_int z hz).aestronglyMeasurable
  have hF'_bound : ∀ᵐ t ∂volume, ∀ z ∈ Metric.ball z₀ δ, ‖F' z t‖ ≤ bound t :=
    ae_of_all _ fun t z hz => by
      simp only [F', bound, norm_div, Complex.norm_real, Real.norm_eq_abs, norm_mul,
        Complex.norm_I, one_mul, norm_pow]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
        (pow_le_pow_left₀ hδ.le (hnorm_ge z hz t) 2)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hδ
    hF_meas (hF_int z₀ (Metric.mem_ball_self hδ)) hmeas_F' hF'_bound hbound_int
    (ae_of_all _ hderiv)).2.differentiableAt

lemma hilbertReg_continuous {ε : ℝ} (hε : 0 < ε) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_supp : HasCompactSupport f) :
    Continuous (hilbertReg ε f) := by
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hF_cont : Continuous (fun x : ℝ => (cauchyTransform f (x + ε * Complex.I)).im) :=
    Complex.continuous_im.comp (continuous_iff_continuousAt.2 fun x => by
      have hz : (x : ℂ) + ε * Complex.I ∈ {z : ℂ | 0 < z.im} := by simp [hε]
      have h1 := (cauchyTransform_differentiableOn hf_cont hf_supp _ hz).continuousWithinAt.continuousAt
        (hopen.mem_nhds hz)
      exact h1.comp (f := fun x : ℝ => (x : ℂ) + ε * Complex.I)
        (Complex.continuous_ofReal.add continuous_const).continuousAt)
  refine hF_cont.congr fun x => ?_
  have hrim := cauchyTransform_re_im hf_cont hf_supp (z := (x : ℂ) + ε * Complex.I) (by simp [hε])
  simpa using hrim.2

lemma cauchyTransform_decay {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_supp : HasCompactSupport f) :
    ∃ M C : ℝ, 0 < M ∧ 0 ≤ C ∧
      ∀ z : ℂ, 0 < z.im → 2 * M ≤ ‖z‖ → ‖cauchyTransform f z‖ ≤ C / ‖z‖ := by
  obtain ⟨M₀, hM₀⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hf_supp.isBounded
  let M : ℝ := max M₀ 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let C : ℝ := Real.pi⁻¹ * (2 * ∫ t : ℝ, |f t|)
  have hC : 0 ≤ C := mul_nonneg (inv_nonneg.mpr Real.pi_pos.le)
    (mul_nonneg zero_le_two (integral_nonneg fun _ => abs_nonneg _))
  refine ⟨M, C, hM, hC, fun z hz hMz => ?_⟩
  have hz_pos : 0 < ‖z‖ := by linarith
  have hbound : ∀ t : ℝ, ‖(f t : ℂ) / (Complex.I * ((t : ℂ) - z))‖ ≤ (2 / ‖z‖) * |f t| := by
    intro t
    by_cases ht : t ∈ tsupport f
    · have htM : |t| ≤ M := by
        have h1 := hM₀ ht
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at h1
        exact h1.trans (le_max_left _ _)
      have hsub : ‖z‖ / 2 ≤ ‖(t : ℂ) - z‖ := by
        have h1 : ‖z‖ - ‖(t : ℂ)‖ ≤ ‖z - (t : ℂ)‖ := norm_sub_norm_le z (t : ℂ)
        rw [norm_sub_rev, Complex.norm_real, Real.norm_eq_abs] at h1
        linarith
      simp only [norm_div, Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul]
      rw [div_mul_eq_mul_div, mul_comm 2 |f t|, div_le_div_iff₀ (by linarith) hz_pos]
      nlinarith [abs_nonneg (f t)]
    · have hft : f t = 0 := image_eq_zero_of_nmem_tsupport ht
      simp [hft]
  unfold cauchyTransform
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have hint_rhs : Integrable (fun t : ℝ => (2 / ‖z‖) * |f t|) :=
    (hf_cont.abs.integrable_of_hasCompactSupport hf_supp.abs).const_mul _
  have hint_lhs : Integrable (fun t : ℝ => (f t : ℂ) / (Complex.I * ((t : ℂ) - z))) := by
    have hcont : Continuous (fun t : ℝ => (f t : ℂ) / (Complex.I * ((t : ℂ) - z))) := by
      refine (Complex.continuous_ofReal.comp hf_cont).div
        (continuous_const.mul (Complex.continuous_ofReal.sub continuous_const)) fun t => ?_
      refine mul_ne_zero Complex.I_ne_zero ?_
      intro h0; have := congrArg Complex.im h0; simp at this; linarith
    exact hcont.integrable_of_hasCompactSupport
      (hf_supp.mono' fun t ht => subset_tsupport f (fun hft => ht (by simp [hft])))
  have h1 : ‖∫ t : ℝ, (f t : ℂ) / (Complex.I * ((t : ℂ) - z))‖ ≤
      ∫ t : ℝ, (2 / ‖z‖) * |f t| :=
    (norm_integral_le_integral_norm _).trans (integral_mono hint_lhs.norm hint_rhs hbound)
  rw [integral_mul_left] at h1
  calc Real.pi⁻¹ * ‖∫ t : ℝ, (f t : ℂ) / (Complex.I * ((t : ℂ) - z))‖
      ≤ Real.pi⁻¹ * ((2 / ‖z‖) * ∫ t : ℝ, |f t|) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr Real.pi_pos.le)
    _ = C / ‖z‖ := by unfold C; ring

lemma cauchy_integral_cpow_eq_zero {p ε : ℝ} (hp : 1 < p) (hε : 0 < ε)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_supp : HasCompactSupport f)
    (hf_nn : ∀ t, 0 ≤ f t) (hf_pos : ∃ t₀, 0 < f t₀) :
    Integrable (fun x : ℝ => (cauchyTransform f (x + ε * Complex.I) ^ (p : ℂ)).re) ∧
    ∫ x : ℝ, (cauchyTransform f (x + ε * Complex.I) ^ (p : ℂ)).re = 0 := by
  let G : ℂ → ℂ := fun z => cauchyTransform f z ^ (p : ℂ)
  have hF_diff : DifferentiableOn ℂ (cauchyTransform f) {z : ℂ | 0 < z.im} :=
    cauchyTransform_differentiableOn hf_cont hf_supp
  have hG_diff : DifferentiableOn ℂ G {z : ℂ | 0 < z.im} := by
    intro z hz
    have hre : 0 < (cauchyTransform f z).re :=
      cauchyTransform_re_pos hf_cont hf_supp hf_nn hf_pos hz
    have hcp : DifferentiableAt ℂ (fun w : ℂ => w ^ (p : ℂ)) (cauchyTransform f z) :=
      differentiableAt_id.cpow_const (Or.inl hre)
    exact hcp.comp_differentiableWithinAt z (hF_diff z hz)
  obtain ⟨M, C, hM, hC, hdecay⟩ := cauchyTransform_decay hf_cont hf_supp
  have hG_norm : ∀ z : ℂ, 0 < z.im → 2 * M ≤ ‖z‖ → ‖G z‖ ≤ C ^ p / ‖z‖ ^ p := by
    intro z hz hMz
    have hz_pos : 0 < ‖z‖ := by linarith
    have hre : 0 < (cauchyTransform f z).re :=
      cauchyTransform_re_pos hf_cont hf_supp hf_nn hf_pos hz
    have hne : cauchyTransform f z ≠ 0 := fun h0 => by rw [h0] at hre; simp at hre
    calc ‖G z‖ = ‖cauchyTransform f z‖ ^ p := by
          simp only [G, Complex.norm_eq_abs]
          rw [Complex.cpow_def_of_ne_zero hne, Complex.abs_exp, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.log_re,
            Real.rpow_def_of_pos (Complex.abs.pos hne), mul_comm]
      _ ≤ (C / ‖z‖) ^ p := rpow_le_rpow (norm_nonneg _) (hdecay z hz hMz) (by linarith)
      _ = C ^ p / ‖z‖ ^ p := Real.div_rpow hC hz_pos.le p
  have hline_cont : Continuous (fun x : ℝ => G (x + ε * Complex.I)) := by
    have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
    refine continuous_iff_continuousAt.2 fun x => ?_
    have hz : (x : ℂ) + ε * Complex.I ∈ {z : ℂ | 0 < z.im} := by simp [hε]
    have h1 := (hG_diff _ hz).continuousWithinAt.continuousAt (hopen.mem_nhds hz)
    exact h1.comp (f := fun x : ℝ => (x : ℂ) + ε * Complex.I)
      (Complex.continuous_ofReal.add continuous_const).continuousAt
  have hline_int : Integrable (fun x : ℝ => G (x + ε * Complex.I)) := by
    have htail : IntegrableOn (fun x : ℝ => G (x + ε * Complex.I)) (Icc (-2 * M) (2 * M))ᶜ := by
      have hdom : IntegrableOn (fun x : ℝ => C ^ p * |x| ^ (-p)) (Icc (-2 * M) (2 * M))ᶜ := by
        have hpos : IntegrableOn (fun x : ℝ => |x| ^ (-p)) (Ioi (2 * M)) := by
          have := integrableOn_Ioi_rpow_of_lt (show -p < -1 by linarith) (show 0 < 2 * M by linarith)
          refine this.congr_fun (fun x hx => ?_) measurableSet_Ioi
          rw [abs_of_pos (lt_trans (by linarith) hx)]
        have hneg : IntegrableOn (fun x : ℝ => |x| ^ (-p)) (Iio (-2 * M)) := by
          have hpre : (fun x : ℝ => -x) ⁻¹' Ioi (2 * M) = Iio (-2 * M) := by
            ext x; simp only [mem_preimage, mem_Ioi, mem_Iio]; constructor <;> intro h <;> linarith
          have h1 := (Measure.measurePreserving_neg volume).integrableOn_comp_preimage
            (f := fun x : ℝ => |x| ^ (-p)) (s := Ioi (2 * M)) (MeasurableEquiv.neg ℝ).measurableEmbedding
          rw [hpre] at h1
          have h2 := h1.mpr hpos
          exact h2.congr_fun (fun x _ => by simp) measurableSet_Iio
        have hcov : (Icc (-2 * M) (2 * M))ᶜ = Iio (-2 * M) ∪ Ioi (2 * M) := by
          ext x
          simp only [mem_compl_iff, mem_Icc, mem_union, mem_Iio, mem_Ioi, not_and_or, not_le]
        rw [hcov]
        exact (hneg.union hpos).const_mul (C ^ p)
      refine hdom.mono' hline_cont.aestronglyMeasurable.restrict ?_
      filter_upwards [ae_restrict_mem isClosed_Icc.isOpen_compl.measurableSet] with x hx
      have hx2M : 2 * M ≤ |x| := by
        simp only [mem_compl_iff, mem_Icc, not_and_or, not_le] at hx
        rcases hx with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      have hx_le : |x| ≤ ‖(x : ℂ) + ε * Complex.I‖ := by
        calc |x| = |((x : ℂ) + ε * Complex.I).re| := by simp
          _ ≤ Complex.abs ((x : ℂ) + ε * Complex.I) := Complex.abs_re_le_abs _
          _ = ‖(x : ℂ) + ε * Complex.I‖ := (Complex.norm_eq_abs _).symm
      have hz_im : 0 < ((x : ℂ) + ε * Complex.I).im := by simp [hε]
      calc ‖G (x + ε * Complex.I)‖
          ≤ C ^ p / ‖(x : ℂ) + ε * Complex.I‖ ^ p := hG_norm _ hz_im (hx2M.trans hx_le)
        _ ≤ C ^ p / |x| ^ p :=
            div_le_div_of_nonneg_left (rpow_nonneg hC p) (rpow_pos_of_pos (by linarith) p)
              (rpow_le_rpow (by linarith) hx_le (by linarith))
        _ = C ^ p * |x| ^ (-p) := by rw [rpow_neg (abs_nonneg x), div_eq_mul_inv]
    have hcomp : IntegrableOn (fun x : ℝ => G (x + ε * Complex.I)) (Icc (-2 * M) (2 * M)) :=
      hline_cont.continuousOn.integrableOn_Icc
    exact integrableOn_univ.mp (by rw [← union_compl_self (Icc (-2 * M) (2 * M))]; exact hcomp.union htail)
  have hrect_zero : ∀ R : ℝ, max (2 * M) (ε + 1) ≤ R →
      ((∫ x in (-R)..R, G (x + ε * Complex.I)) - (∫ x in (-R)..R, G (x + R * Complex.I)) +
        Complex.I * (∫ y in ε..R, G (R + y * Complex.I)) -
        Complex.I * (∫ y in ε..R, G (-R + y * Complex.I))) = 0 := by
    intro R hR
    have hεR : ε ≤ R := by linarith [le_max_right (2 * M) (ε + 1)]
    let z₁ : ℂ := (-R : ℝ) + ε * Complex.I
    let z₂ : ℂ := (R : ℝ) + R * Complex.I
    have hz₁_re : z₁.re = -R := by simp [z₁]
    have hz₁_im : z₁.im = ε := by simp [z₁]
    have hz₂_re : z₂.re = R := by simp [z₂]
    have hz₂_im : z₂.im = R := by simp [z₂]
    have hsub : Set.uIcc z₁.re z₂.re ×ℂ Set.uIcc z₁.im z₂.im ⊆ {z : ℂ | 0 < z.im} := by
      intro z hz
      rw [hz₁_im, hz₂_im, Set.uIcc_of_le hεR] at hz
      exact lt_of_lt_of_le hε hz.2.1
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn G z₁ z₂ (hG_diff.mono hsub)
    simpa only [hz₁_re, hz₁_im, hz₂_re, hz₂_im, smul_eq_mul, Complex.ofReal_neg] using h
  have h_outer : Tendsto (fun R : ℝ =>
      (∫ x in (-R)..R, G (x + R * Complex.I)) -
      Complex.I * (∫ y in ε..R, G (R + y * Complex.I)) +
      Complex.I * (∫ y in ε..R, G (-R + y * Complex.I))) atTop (𝓝 0) := by
    have hbound_R : ∀ᶠ R : ℝ in atTop,
        ‖(∫ x in (-R)..R, G (x + R * Complex.I)) -
          Complex.I * (∫ y in ε..R, G (R + y * Complex.I)) +
          Complex.I * (∫ y in ε..R, G (-R + y * Complex.I))‖ ≤ 4 * C ^ p * R ^ (1 - p) := by
      filter_upwards [eventually_ge_atTop (max (2 * M) (ε + 1))] with R hR
      have hR_2M : 2 * M ≤ R := (le_max_left _ _).trans hR
      have hR_ε : ε ≤ R := by linarith [le_max_right (2 * M) (ε + 1)]
      have hR_pos : 0 < R := by linarith
      have htop : ‖∫ x in (-R)..R, G (x + R * Complex.I)‖ ≤ 2 * C ^ p * R ^ (1 - p) := by
        have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -R) (b := R)
          (C := C ^ p / R ^ p) (f := fun x => G (x + R * Complex.I)) fun x _ => by
            have hnormR : R ≤ ‖(x : ℂ) + R * Complex.I‖ := by
              calc R = |((x : ℂ) + R * Complex.I).im| := by simp [abs_of_pos hR_pos]
                _ ≤ Complex.abs ((x : ℂ) + R * Complex.I) := Complex.abs_im_le_abs _
                _ = ‖(x : ℂ) + R * Complex.I‖ := (Complex.norm_eq_abs _).symm
            exact (hG_norm _ (by simp [hR_pos]) (hR_2M.trans hnormR)).trans
              (div_le_div_of_nonneg_left (rpow_nonneg hC p) (rpow_pos_of_pos hR_pos p)
                (rpow_le_rpow hR_pos.le hnormR (by linarith)))
        have habs : |R - -R| = 2 * R := by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity)]
        rw [habs] at h1
        calc ‖∫ x in (-R)..R, G (x + R * Complex.I)‖ ≤ C ^ p / R ^ p * (2 * R) := h1
          _ = 2 * C ^ p * R ^ (1 - p) := by rw [rpow_sub hR_pos, rpow_one]; ring
      have hside : ∀ s : ℝ, |s| = R →
          ‖∫ y in ε..R, G (s + y * Complex.I)‖ ≤ C ^ p * R ^ (1 - p) := by
        intro s hs
        have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := ε) (b := R)
          (C := C ^ p / R ^ p) (f := fun y => G (s + y * Complex.I)) fun y hy => by
            rw [Set.uIoc_of_le hR_ε] at hy
            have hy_pos : 0 < y := lt_trans hε hy.1
            have hnormR : R ≤ ‖(s : ℂ) + y * Complex.I‖ := by
              calc R = |((s : ℂ) + y * Complex.I).re| := by simp [hs]
                _ ≤ Complex.abs ((s : ℂ) + y * Complex.I) := Complex.abs_re_le_abs _
                _ = ‖(s : ℂ) + y * Complex.I‖ := (Complex.norm_eq_abs _).symm
            exact (hG_norm _ (by simp [hy_pos]) (hR_2M.trans hnormR)).trans
              (div_le_div_of_nonneg_left (rpow_nonneg hC p) (rpow_pos_of_pos hR_pos p)
                (rpow_le_rpow hR_pos.le hnormR (by linarith)))
        have habs : |R - ε| ≤ R := by rw [abs_of_nonneg (by linarith)]; linarith
        calc ‖∫ y in ε..R, G (s + y * Complex.I)‖ ≤ C ^ p / R ^ p * |R - ε| := h1
          _ ≤ C ^ p / R ^ p * R := mul_le_mul_of_nonneg_left habs (by positivity)
          _ = C ^ p * R ^ (1 - p) := by rw [rpow_sub hR_pos, rpow_one]; ring
      have hright := hside R (abs_of_pos hR_pos)
      have hleft : ‖∫ y in ε..R, G (-↑R + ↑y * Complex.I)‖ ≤ C ^ p * R ^ (1 - p) := by
        simpa only [Complex.ofReal_neg] using hside (-R) (by rw [abs_neg, abs_of_pos hR_pos])
      calc ‖(∫ x in (-R)..R, G (x + R * Complex.I)) -
              Complex.I * (∫ y in ε..R, G (R + y * Complex.I)) +
              Complex.I * (∫ y in ε..R, G (-R + y * Complex.I))‖
          ≤ ‖(∫ x in (-R)..R, G (x + R * Complex.I)) -
              Complex.I * (∫ y in ε..R, G (R + y * Complex.I))‖ +
            ‖Complex.I * (∫ y in ε..R, G (-R + y * Complex.I))‖ := norm_add_le _ _
        _ ≤ ‖∫ x in (-R)..R, G (x + R * Complex.I)‖ +
            ‖Complex.I * (∫ y in ε..R, G (R + y * Complex.I))‖ +
            ‖Complex.I * (∫ y in ε..R, G (-R + y * Complex.I))‖ := by
              gcongr; exact norm_sub_le _ _
        _ = ‖∫ x in (-R)..R, G (x + R * Complex.I)‖ +
            ‖∫ y in ε..R, G (R + y * Complex.I)‖ +
            ‖∫ y in ε..R, G (-R + y * Complex.I)‖ := by simp
        _ ≤ 2 * C ^ p * R ^ (1 - p) + C ^ p * R ^ (1 - p) + C ^ p * R ^ (1 - p) := by linarith
        _ = 4 * C ^ p * R ^ (1 - p) := by ring
    have htend0 : Tendsto (fun R : ℝ => 4 * C ^ p * R ^ (1 - p)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (show 0 < p - 1 by linarith)).const_mul (4 * C ^ p)
    exact squeeze_zero_norm' hbound_R htend0
  have hint_tend : Tendsto (fun R : ℝ => ∫ x in (-R)..R, G (x + ε * Complex.I))
      atTop (𝓝 (∫ x : ℝ, G (x + ε * Complex.I))) :=
    intervalIntegral_tendsto_integral hline_int tendsto_neg_atTop_atBot tendsto_id
  have heq_ev : (fun R : ℝ => ∫ x in (-R)..R, G (x + ε * Complex.I)) =ᶠ[atTop]
      (fun R : ℝ => (∫ x in (-R)..R, G (x + R * Complex.I)) -
        Complex.I * (∫ y in ε..R, G (R + y * Complex.I)) +
        Complex.I * (∫ y in ε..R, G (-R + y * Complex.I))) := by
    filter_upwards [eventually_ge_atTop (max (2 * M) (ε + 1))] with R hR
    linear_combination hrect_zero R hR
  have hzero : ∫ x : ℝ, G (x + ε * Complex.I) = 0 :=
    tendsto_nhds_unique hint_tend (h_outer.congr' heq_ev.symm)
  refine ⟨Complex.reCLM.integrable_comp hline_int, ?_⟩
  have hcomm := Complex.reCLM.integral_comp_comm hline_int
  rw [hzero, map_zero] at hcomm
  exact hcomm

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange

end
