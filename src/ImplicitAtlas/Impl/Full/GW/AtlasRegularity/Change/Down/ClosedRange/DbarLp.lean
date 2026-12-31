import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange.DbarLpAux

/-!
`L^p(ℝ²)` Calderón-Zygmund estimate for `∂̄ = ∂₁ + i ∂₂` on compactly supported smooth functions
`u : ℝ × ℝ → ℂ`:
`(∫ ‖∂₁ u‖^p) + (∫ ‖∂₂ u‖^p) ≤ C_p ∫ ‖∂̄ u‖^p` for all `1 < p < ∞`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange

open MeasureTheory Set Filter Topology Real FourierTransform

/-- 2D Fourier inversion for `C_c^4` functions via iterated 1D Fourier inversion. -/
lemma fourierSynth_fourier2 {g : ℝ × ℝ → ℂ} (hg : ContDiff ℝ 4 g) (hsupp : HasCompactSupport g) (x : ℝ × ℝ) :
    fourierSynth (fourier2 g) x = g x := by
  obtain ⟨M, _, hM⟩ := fourier2_decay_bound hg hsupp
  have hint_g : Integrable (fourier2 g) volume := integrable_fourier2 hg hsupp
  have hint_syn : Integrable (fun ξ : ℝ × ℝ =>
      Complex.exp (2 * Real.pi * Complex.I * ((x.1 * ξ.1 + x.2 * ξ.2 : ℝ) : ℂ)) * fourier2 g ξ) volume :=
    hint_g.norm.mono'
      (((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))))).aestronglyMeasurable).mul
        hint_g.aestronglyMeasurable)
      (ae_of_all _ fun ξ => by rw [norm_mul, norm_exp_two_pi_I, one_mul])
  unfold fourierSynth
  rw [Measure.volume_eq_prod, integral_prod _ (by rwa [← Measure.volume_eq_prod])]
  have hinner : ∀ ξ₁ : ℝ, ∫ ξ₂ : ℝ,
      Complex.exp (2 * Real.pi * Complex.I * ((x.1 * ξ₁ + x.2 * ξ₂ : ℝ) : ℂ)) * fourier2 g (ξ₁, ξ₂) =
      Complex.exp (2 * Real.pi * Complex.I * ((x.1 * ξ₁ : ℝ) : ℂ)) * 𝓕 (fun s : ℝ => g (s, x.2)) ξ₁ := fun ξ₁ => by
    have hstep : ∀ ξ₂ : ℝ,
        Complex.exp (2 * Real.pi * Complex.I * ((x.1 * ξ₁ + x.2 * ξ₂ : ℝ) : ℂ)) * fourier2 g (ξ₁, ξ₂) =
        Complex.exp (2 * Real.pi * Complex.I * ((x.1 * ξ₁ : ℝ) : ℂ)) *
          (Complex.exp (2 * Real.pi * Complex.I * ((x.2 * ξ₂ : ℝ) : ℂ)) * fourier2 g (ξ₁, ξ₂)) := fun ξ₂ => by
      rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    simp_rw [hstep, integral_mul_left]; congr 1
    let h1 : ℝ → ℂ := fun t => 𝓕 (fun s : ℝ => g (s, t)) ξ₁
    have h1_eq : ∀ ξ₂ : ℝ, fourier2 g (ξ₁, ξ₂) = 𝓕 h1 ξ₂ := fun ξ₂ => by
      unfold fourier2
      rw [Measure.volume_eq_prod,
          integral_prod_symm _ (by rw [← Measure.volume_eq_prod]; exact integrable_exp_mul_2d hg.continuous hsupp (ξ₁, ξ₂)),
          fourierIntegral_eq_exp]
      congr 1; ext t; simp only [h1, fourierIntegral_eq_exp, ← integral_mul_left]
      congr 1; ext s; rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    simp_rw [h1_eq, ← fourierIntegralInv_eq_exp]
    have h1_cont : Continuous h1 := by
      have hEq : h1 = fun t => ∫ s : ℝ, Complex.exp (-2 * Real.pi * Complex.I * ((s * ξ₁ : ℝ) : ℂ)) * g (s, t) :=
        funext fun t => fourierIntegral_eq_exp _ ξ₁
      rw [hEq]
      obtain ⟨C, hC⟩ := hsupp.isCompact.exists_bound_of_continuousOn hg.continuous.continuousOn
      obtain ⟨R, hR⟩ := (hsupp.isCompact.image continuous_fst).isBounded.subset_closedBall (0 : ℝ)
      exact continuous_of_dominated (bound := (Metric.closedBall (0 : ℝ) R).indicator (fun _ => max C 0))
        (fun t => ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_id.mul continuous_const)))).mul (hg.continuous.comp (continuous_id.prod_mk continuous_const))).aestronglyMeasurable)
        (fun t => ae_of_all _ fun s => by
          rw [norm_mul, norm_exp_neg_two_pi_I, one_mul]
          by_cases hs : s ∈ Metric.closedBall (0 : ℝ) R
          · rw [indicator_of_mem hs]
            by_cases hm : (s, t) ∈ tsupport g
            · exact (hC (s, t) hm).trans (le_max_left _ _)
            · rw [image_eq_zero_of_nmem_tsupport hm, norm_zero]; exact le_max_right _ _
          · rw [indicator_of_not_mem hs]
            have hm : (s, t) ∉ tsupport g := fun hmem => hs (hR ⟨(s, t), hmem, rfl⟩)
            rw [image_eq_zero_of_nmem_tsupport hm, norm_zero])
        ((integrableOn_const.mpr (Or.inr measure_closedBall_lt_top)).integrable_indicator measurableSet_closedBall)
        (ae_of_all _ fun s => continuous_const.mul (hg.continuous.comp (continuous_const.prod_mk continuous_id)))
    have h1_supp : HasCompactSupport h1 :=
      HasCompactSupport.of_support_subset_isCompact (hsupp.isCompact.image continuous_snd) fun t ht => by
        by_contra hnot; apply ht; simp only [h1, fourierIntegral_eq_exp]
        exact integral_eq_zero_of_ae (ae_of_all _ fun s => by
          have hm : (s, t) ∉ tsupport g := fun hmem => hnot ⟨(s, t), hmem, rfl⟩
          simp [image_eq_zero_of_nmem_tsupport hm])
    have h1_ft_int : Integrable (𝓕 h1) volume := by
      have hEq : 𝓕 h1 = fun ξ₂ => fourier2 g (ξ₁, ξ₂) := funext fun ξ₂ => (h1_eq ξ₂).symm
      rw [hEq]
      refine (integrable_inv_one_add_twopi_sq.const_mul M).mono'
        ((continuous_fourier2 hg.continuous hsupp).comp (continuous_const.prod_mk continuous_id)).aestronglyMeasurable
        (ae_of_all _ fun ξ₂ => (hM (ξ₁, ξ₂)).trans (by
          rw [← div_eq_mul_inv]; gcongr
          calc 1 + (2 * Real.pi * ξ₂) ^ 2 = 1 * (1 + (2 * Real.pi * ξ₂) ^ 2) := (one_mul _).symm
            _ ≤ (1 + (2 * Real.pi * ξ₁) ^ 2) * (1 + (2 * Real.pi * ξ₂) ^ 2) := by
                gcongr; linarith [sq_nonneg (2 * Real.pi * ξ₁)]))
    exact congr_fun (h1_cont.fourier_inversion (h1_cont.integrable_of_hasCompactSupport h1_supp) h1_ft_int) x.2
  simp_rw [hinner, ← fourierIntegralInv_eq_exp]
  have hgx_cd : ContDiff ℝ 2 (fun s : ℝ => g (s, x.2)) :=
    (hg.of_le (by exact_mod_cast (show (2 : ℕ) ≤ 4 by omega))).comp (contDiff_id.prod contDiff_const)
  have hgx_supp : HasCompactSupport (fun s : ℝ => g (s, x.2)) :=
    HasCompactSupport.of_support_subset_isCompact (hsupp.isCompact.image continuous_fst)
      fun s hs => ⟨(s, x.2), subset_tsupport g hs, rfl⟩
  exact congr_fun (hgx_cd.continuous.fourier_inversion (hgx_cd.continuous.integrable_of_hasCompactSupport hgx_supp)
    (integrable_fourier_1d hgx_cd hgx_supp)) x.1

private lemma norm_rpow_sum_le {p : ℝ} (hp1 : 1 < p) {a b c : ℂ} (h : ‖a‖ ≤ ‖b‖ + ‖c‖) :
    ‖a‖ ^ p ≤ 2 ^ p * (‖b‖ ^ p + ‖c‖ ^ p) := by
  refine (rpow_le_rpow (norm_nonneg _) h (by linarith)).trans ?_
  have hm : ‖b‖ + ‖c‖ ≤ 2 * max ‖b‖ ‖c‖ := by linarith [le_max_left ‖b‖ ‖c‖, le_max_right ‖b‖ ‖c‖]
  calc (‖b‖ + ‖c‖) ^ p ≤ (2 * max ‖b‖ ‖c‖) ^ p := rpow_le_rpow (by positivity) hm (by linarith)
    _ = 2 ^ p * (max ‖b‖ ‖c‖) ^ p := mul_rpow (by norm_num) (le_max_of_le_left (norm_nonneg _))
    _ ≤ 2 ^ p * (‖b‖ ^ p + ‖c‖ ^ p) := by
        gcongr; rcases max_choice ‖b‖ ‖c‖ with h' | h' <;> rw [h']
        · linarith [rpow_nonneg (norm_nonneg c) p]
        · linarith [rpow_nonneg (norm_nonneg b) p]

private lemma integrable_norm_rpow_of_compact {p : ℝ} (hp1 : 1 < p) {f : ℝ × ℝ → ℂ}
    (hfc : Continuous f) (hfs : HasCompactSupport f) :
    Integrable (fun x : ℝ × ℝ => ‖f x‖ ^ p) volume :=
  (hfc.norm.rpow_const (fun _ => Or.inr (by linarith))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hfs.isCompact fun x hx => by
      by_contra hnot; exact hx (by simp [image_eq_zero_of_nmem_tsupport hnot, Real.zero_rpow (by linarith : p ≠ 0)]))

/-- `L^p(ℝ²)` Calderón-Zygmund estimate for `∂̄ = ∂₁ + i ∂₂` on `C_c^5(ℝ², ℂ)`. -/
theorem dbarC_lp_le {p : ℝ} (hp1 : 1 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : ℝ × ℝ → ℂ}, ContDiff ℝ 5 u → HasCompactSupport u →
      (∫ x : ℝ × ℝ, ‖d1C u x‖ ^ p) + (∫ x : ℝ × ℝ, ‖d2C u x‖ ^ p) ≤
        C * ∫ x : ℝ × ℝ, ‖dbarC u x‖ ^ p := by
  obtain ⟨C, hC, hB⟩ := beurling_fourierSynth_lp_le hp1
  refine ⟨2 * (2 ^ p * (1 + C)), by positivity, fun {u} hu hsupp => ?_⟩
  have hd1_cd : ContDiff ℝ 4 (d1C u) := contDiff_d1C (n := 4) hu
  have hd2_cd : ContDiff ℝ 4 (d2C u) := contDiff_d2C (n := 4) hu
  have hd1_supp : HasCompactSupport (d1C u) := hasCompactSupport_d1C hsupp
  have hd2_supp : HasCompactSupport (d2C u) := hasCompactSupport_d2C hsupp
  have hdbar_cd : ContDiff ℝ 4 (dbarC u) := hd1_cd.add (contDiff_const.mul hd2_cd)
  have hdhol_cd : ContDiff ℝ 4 (dholC u) := hd1_cd.sub (contDiff_const.mul hd2_cd)
  have hdbar_supp : HasCompactSupport (dbarC u) := hd1_supp.add hd2_supp.mul_left
  have hdhol_supp : HasCompactSupport (dholC u) :=
    HasCompactSupport.of_support_subset_isCompact (hd1_supp.isCompact.union hd2_supp.isCompact) fun x hx => by
      by_contra hnot
      have h10 : d1C u x = 0 := image_eq_zero_of_nmem_tsupport fun h => hnot (Or.inl h)
      have h20 : d2C u x = 0 := image_eq_zero_of_nmem_tsupport fun h => hnot (Or.inr h)
      exact hx (by simp [dholC, h10, h20])
  have hφ_int : Integrable (fourier2 (dbarC u)) volume := integrable_fourier2 hdbar_cd hdbar_supp
  have hsyn_dbar : fourierSynth (fourier2 (dbarC u)) = dbarC u := funext (fourierSynth_fourier2 hdbar_cd hdbar_supp)
  have hsyn_dhol : fourierSynth (fourier2 (dholC u)) = dholC u := funext (fourierSynth_fourier2 hdhol_cd hdhol_supp)
  have hbeurl_ae : (fun ξ => beurlingSymb ξ * fourier2 (dbarC u) ξ) =ᵐ[volume] fourier2 (dholC u) := by
    have hne0 : ∀ᵐ ξ : ℝ × ℝ ∂volume, ξ ≠ 0 := by rw [ae_iff]; simp only [not_not]; exact measure_singleton (0 : ℝ × ℝ)
    filter_upwards [hne0] with ξ hξ
    have hden_ne : (ξ.1 : ℂ) + Complex.I * (ξ.2 : ℂ) ≠ 0 := fun h => by
      have hre := congr_arg Complex.re h; have him := congr_arg Complex.im h
      simp at hre him; exact hξ (Prod.ext hre him)
    have h2m : (∫ x : ℝ × ℝ, Complex.exp (-2 * Real.pi * Complex.I * ((x.1 * ξ.1 + x.2 * ξ.2 : ℝ) : ℂ)) * (Complex.I * d2C u x)) =
        Complex.I * fourier2 (d2C u) ξ := by
      unfold fourier2; rw [← integral_mul_left]; congr 1; ext x; ring
    have hlin_bar : fourier2 (dbarC u) ξ =
        (2 * Real.pi * Complex.I) * ((ξ.1 : ℂ) + Complex.I * (ξ.2 : ℂ)) * fourier2 u ξ := by
      have hadd : fourier2 (dbarC u) ξ = fourier2 (d1C u) ξ + Complex.I * fourier2 (d2C u) ξ := by
        show (∫ x : ℝ × ℝ, Complex.exp (-2 * Real.pi * Complex.I * ((x.1 * ξ.1 + x.2 * ξ.2 : ℝ) : ℂ)) * (d1C u x + Complex.I * d2C u x)) = _
        simp_rw [mul_add]
        rw [integral_add (integrable_exp_mul_2d hd1_cd.continuous hd1_supp ξ)
              (integrable_exp_mul_2d (continuous_const.mul hd2_cd.continuous) hd2_supp.mul_left ξ), h2m]; rfl
      rw [hadd, fourier2_d1C (hu.of_le (by norm_num)) hsupp ξ, fourier2_d2C (hu.of_le (by norm_num)) hsupp ξ]; ring
    have hlin_hol : fourier2 (dholC u) ξ =
        (2 * Real.pi * Complex.I) * ((ξ.1 : ℂ) - Complex.I * (ξ.2 : ℂ)) * fourier2 u ξ := by
      have hsub : fourier2 (dholC u) ξ = fourier2 (d1C u) ξ - Complex.I * fourier2 (d2C u) ξ := by
        show (∫ x : ℝ × ℝ, Complex.exp (-2 * Real.pi * Complex.I * ((x.1 * ξ.1 + x.2 * ξ.2 : ℝ) : ℂ)) * (d1C u x - Complex.I * d2C u x)) = _
        simp_rw [mul_sub]
        rw [integral_sub (integrable_exp_mul_2d hd1_cd.continuous hd1_supp ξ)
              (integrable_exp_mul_2d (continuous_const.mul hd2_cd.continuous) hd2_supp.mul_left ξ), h2m]; rfl
      rw [hsub, fourier2_d1C (hu.of_le (by norm_num)) hsupp ξ, fourier2_d2C (hu.of_le (by norm_num)) hsupp ξ]; ring
    rw [hlin_bar, hlin_hol, beurlingSymb]; field_simp [hden_ne]; ring
  have hsyn_beurl : fourierSynth (fun ξ => beurlingSymb ξ * fourier2 (dbarC u) ξ) = dholC u := by
    ext x; rw [← hsyn_dhol]; unfold fourierSynth
    exact integral_congr_ae (hbeurl_ae.mono fun ξ hξ => by dsimp only at hξ ⊢; rw [hξ])
  have hdbar_int : Integrable (fun x : ℝ × ℝ => ‖dbarC u x‖ ^ p) volume :=
    integrable_norm_rpow_of_compact hp1 hdbar_cd.continuous hdbar_supp
  have hdhol_int : Integrable (fun x : ℝ × ℝ => ‖dholC u x‖ ^ p) volume :=
    integrable_norm_rpow_of_compact hp1 hdhol_cd.continuous hdhol_supp
  have hdhol_le : ∫ x : ℝ × ℝ, ‖dholC u x‖ ^ p ≤ C * ∫ x : ℝ × ℝ, ‖dbarC u x‖ ^ p := by
    have hres := (hB hφ_int (by rwa [hsyn_dbar])).2
    rwa [hsyn_beurl, hsyn_dbar] at hres
  have hpt1 : ∀ x, ‖d1C u x‖ ^ p ≤ 2 ^ p * (‖dbarC u x‖ ^ p + ‖dholC u x‖ ^ p) := fun x =>
    norm_rpow_sum_le hp1 (by
      have heq : d1C u x = (2 : ℂ)⁻¹ * (dbarC u x + dholC u x) := by unfold dbarC dholC; ring
      calc ‖d1C u x‖ = (2 : ℝ)⁻¹ * ‖dbarC u x + dholC u x‖ := by rw [heq, norm_mul, norm_inv, Complex.norm_ofNat]
        _ ≤ 1 * (‖dbarC u x‖ + ‖dholC u x‖) := by gcongr; norm_num; exact norm_add_le _ _
        _ = ‖dbarC u x‖ + ‖dholC u x‖ := one_mul _)
  have hpt2 : ∀ x, ‖d2C u x‖ ^ p ≤ 2 ^ p * (‖dbarC u x‖ ^ p + ‖dholC u x‖ ^ p) := fun x =>
    norm_rpow_sum_le hp1 (by
      have heq : d2C u x = (2 * Complex.I)⁻¹ * (dbarC u x - dholC u x) := by
        unfold dbarC dholC; field_simp [Complex.I_ne_zero]; ring
      calc ‖d2C u x‖ = (2 : ℝ)⁻¹ * ‖dbarC u x - dholC u x‖ := by
            rw [heq, norm_mul, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
        _ ≤ 1 * (‖dbarC u x‖ + ‖dholC u x‖) := by gcongr; norm_num; exact norm_sub_le _ _
        _ = ‖dbarC u x‖ + ‖dholC u x‖ := one_mul _)
  have hi1 : ∫ x : ℝ × ℝ, ‖d1C u x‖ ^ p ≤ 2 ^ p * (1 + C) * ∫ x : ℝ × ℝ, ‖dbarC u x‖ ^ p := by
    calc ∫ x, ‖d1C u x‖ ^ p
        ≤ ∫ x, 2 ^ p * (‖dbarC u x‖ ^ p + ‖dholC u x‖ ^ p) :=
          integral_mono (integrable_norm_rpow_of_compact hp1 hd1_cd.continuous hd1_supp)
            ((hdbar_int.add hdhol_int).const_mul _) hpt1
      _ = 2 ^ p * ((∫ x, ‖dbarC u x‖ ^ p) + (∫ x, ‖dholC u x‖ ^ p)) := by
          rw [integral_mul_left, integral_add hdbar_int hdhol_int]
      _ ≤ 2 ^ p * ((∫ x, ‖dbarC u x‖ ^ p) + C * ∫ x, ‖dbarC u x‖ ^ p) := by gcongr
      _ = 2 ^ p * (1 + C) * ∫ x, ‖dbarC u x‖ ^ p := by ring
  have hi2 : ∫ x : ℝ × ℝ, ‖d2C u x‖ ^ p ≤ 2 ^ p * (1 + C) * ∫ x : ℝ × ℝ, ‖dbarC u x‖ ^ p := by
    calc ∫ x, ‖d2C u x‖ ^ p
        ≤ ∫ x, 2 ^ p * (‖dbarC u x‖ ^ p + ‖dholC u x‖ ^ p) :=
          integral_mono (integrable_norm_rpow_of_compact hp1 hd2_cd.continuous hd2_supp)
            ((hdbar_int.add hdhol_int).const_mul _) hpt2
      _ = 2 ^ p * ((∫ x, ‖dbarC u x‖ ^ p) + (∫ x, ‖dholC u x‖ ^ p)) := by
          rw [integral_mul_left, integral_add hdbar_int hdhol_int]
      _ ≤ 2 ^ p * ((∫ x, ‖dbarC u x‖ ^ p) + C * ∫ x, ‖dbarC u x‖ ^ p) := by gcongr
      _ = 2 ^ p * (1 + C) * ∫ x, ‖dbarC u x‖ ^ p := by ring
  linarith

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange

end
