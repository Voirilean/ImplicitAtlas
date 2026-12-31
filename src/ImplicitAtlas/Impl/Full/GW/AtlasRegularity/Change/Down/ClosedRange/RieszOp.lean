import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange.RieszLp

noncomputable section

open MeasureTheory Set Filter Topology Real

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange

/-- For `f` continuous with compact support, `(x, θ) ↦ dirHilbert ε θ f x` is jointly continuous. -/
lemma dirHilbert_continuous_of_hasCompactSupport {ε : ℝ} (hε : 0 < ε) {f : ℝ × ℝ → ℝ}
    (hf_cont : Continuous f) (hf_supp : HasCompactSupport f) :
    Continuous (fun p : (ℝ × ℝ) × ℝ => dirHilbert ε p.2 f p.1) := by
  have hrot_cont : Continuous (fun q : ((ℝ × ℝ) × ℝ) × ℝ =>
      rot2 q.1.2 (q.2, (rot2 (-q.1.2) q.1.1).2)) := by
    simp only [rot2, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]; fun_prop
  have hs_cont : Continuous (fun p : (ℝ × ℝ) × ℝ => (rot2 (-p.2) p.1).1) := by
    simp only [rot2, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]; fun_prop
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)).mp hf_supp.isBounded
  have hR_nn : 0 ≤ max R 0 := le_max_right _ _
  obtain ⟨M, hM⟩ := hf_supp.isCompact.exists_bound_of_continuousOn hf_cont.continuousOn
  have hM_bd : ∀ y : ℝ × ℝ, |f y| ≤ max M 0 := fun y => by
    by_cases hy : y ∈ tsupport f
    · exact le_trans (by simpa [Real.norm_eq_abs] using hM y hy) (le_max_left _ _)
    · rw [image_eq_zero_of_nmem_tsupport hy, abs_zero]; exact le_max_right _ _
  have hsub : Continuous (fun p : (ℝ × ℝ) × ℝ =>
      ∫ t : ℝ, (((rot2 (-p.2) p.1).1 - t) / (((rot2 (-p.2) p.1).1 - t) ^ 2 + ε ^ 2)) *
        f (rot2 p.2 (t, (rot2 (-p.2) p.1).2))) := by
    refine continuous_iff_continuousAt.2 fun p₀ => ?_
    let R₁ : ℝ := 2 * max R 0 + 1
    let bd : ℝ → ℝ := (Icc (-R₁) R₁).indicator (fun _ => (2 * ε)⁻¹ * max M 0)
    refine continuousAt_of_dominated (bound := bd) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun p =>
        (((continuous_const.sub continuous_id).div
          (((continuous_const.sub continuous_id).pow 2).add continuous_const)
          (fun _ => by positivity)).mul
          (hf_cont.comp (hrot_cont.comp (continuous_const.prod_mk continuous_id)))).aestronglyMeasurable
    · refine Eventually.of_forall fun p => ae_of_all _ fun t => ?_
      dsimp only [bd]
      by_cases ht : t ∈ Icc (-R₁) R₁
      · rw [Set.indicator_of_mem ht, Real.norm_eq_abs, abs_mul]
        have hker : |((rot2 (-p.2) p.1).1 - t) / (((rot2 (-p.2) p.1).1 - t) ^ 2 + ε ^ 2)| ≤ (2 * ε)⁻¹ := by
          set u := (rot2 (-p.2) p.1).1 - t
          rw [abs_div, abs_of_pos (by positivity : 0 < u ^ 2 + ε ^ 2), div_le_iff₀ (by positivity)]
          have h2 : 2 * ε * |u| ≤ u ^ 2 + ε ^ 2 := by nlinarith [sq_nonneg (|u| - ε), sq_abs u]
          rw [show |u| = (2 * ε)⁻¹ * (2 * ε * |u|) by field_simp [hε.ne']]
          exact mul_le_mul_of_nonneg_left h2 (by positivity)
        exact mul_le_mul hker (hM_bd _) (abs_nonneg _) (by positivity)
      · have hnot : rot2 p.2 (t, (rot2 (-p.2) p.1).2) ∉ tsupport f := by
          intro hmem
          have hnorm := hR hmem
          rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] at hnorm
          have h1 : |(rot2 p.2 (t, (rot2 (-p.2) p.1).2)).1| ≤ max R 0 :=
            le_trans (le_trans (le_max_left _ _) hnorm) (le_max_left _ _)
          have h2 : |(rot2 p.2 (t, (rot2 (-p.2) p.1).2)).2| ≤ max R 0 :=
            le_trans (le_trans (le_max_right _ _) hnorm) (le_max_left _ _)
          have ht_eq : t = (rot2 p.2 (t, (rot2 (-p.2) p.1).2)).1 * Real.cos p.2 +
              (rot2 p.2 (t, (rot2 (-p.2) p.1).2)).2 * Real.sin p.2 := by
            have := congrArg Prod.fst ((rot2 p.2).left_inv (t, (rot2 (-p.2) p.1).2))
            simpa [rot2] using this.symm
          have ht_le : |t| ≤ 2 * max R 0 := by
            rw [ht_eq]
            calc |((rot2 p.2 (t, (rot2 (-p.2) p.1).2)).1 * Real.cos p.2 +
                    (rot2 p.2 (t, (rot2 (-p.2) p.1).2)).2 * Real.sin p.2)|
                ≤ |(rot2 p.2 (t, (rot2 (-p.2) p.1).2)).1 * Real.cos p.2| +
                  |(rot2 p.2 (t, (rot2 (-p.2) p.1).2)).2 * Real.sin p.2| := abs_add _ _
              _ = |(rot2 p.2 (t, (rot2 (-p.2) p.1).2)).1| * |Real.cos p.2| +
                  |(rot2 p.2 (t, (rot2 (-p.2) p.1).2)).2| * |Real.sin p.2| := by rw [abs_mul, abs_mul]
              _ ≤ max R 0 * 1 + max R 0 * 1 := by
                  gcongr; exact Real.abs_cos_le_one _; exact Real.abs_sin_le_one _
              _ = 2 * max R 0 := by ring
          exact ht ⟨by dsimp only [R₁]; linarith [(abs_le.mp ht_le).1],
            by dsimp only [R₁]; linarith [(abs_le.mp ht_le).2]⟩
        rw [Set.indicator_of_not_mem ht, image_eq_zero_of_nmem_tsupport hnot, mul_zero, norm_zero]
    · exact (integrableOn_const.mpr (Or.inr measure_Icc_lt_top)).integrable_indicator measurableSet_Icc
    · refine ae_of_all _ fun t =>
        (((hs_cont.sub continuous_const).div
          (((hs_cont.sub continuous_const).pow 2).add continuous_const)
          (fun _ => by positivity)).mul
          (hf_cont.comp (hrot_cont.comp (continuous_id.prod_mk continuous_const)))).continuousAt
  exact continuous_const.mul hsub

/-- For `f` continuous with compact support, `rieszReg ε j f` is continuous on `ℝ × ℝ`. -/
lemma rieszReg_continuous_of_hasCompactSupport {ε : ℝ} (hε : 0 < ε) (j : Fin 2) {f : ℝ × ℝ → ℝ}
    (hf_cont : Continuous f) (hf_supp : HasCompactSupport f) :
    Continuous (rieszReg ε j f) := by
  have hH_cont := dirHilbert_continuous_of_hasCompactSupport hε hf_cont hf_supp
  have hw_cont : Continuous (rieszWeight j) := by
    unfold rieszWeight; split_ifs <;> [exact Real.continuous_cos; exact Real.continuous_sin]
  unfold rieszReg
  refine continuous_const.mul (continuous_iff_continuousAt.2 fun x₀ => ?_)
  have hcomp : IsCompact (Metric.closedBall x₀ 1 ×ˢ Icc 0 Real.pi) :=
    (isCompact_closedBall x₀ 1).prod isCompact_Icc
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn
    ((hw_cont.comp continuous_snd).mul hH_cont).continuousOn
  refine continuousAt_of_dominated (bound := fun _ => max M 0) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun x =>
      (hw_cont.mul (hH_cont.comp (continuous_const.prod_mk continuous_id))).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds x₀ zero_lt_one] with x hx
    filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
    exact le_trans (hM (x, θ) ⟨(Metric.mem_ball.mp hx).le, hθ⟩) (le_max_left _ _)
  · exact integrableOn_const.mpr (Or.inr measure_Icc_lt_top)
  · exact ae_of_all _ fun θ =>
      (continuous_const.mul (hH_cont.comp (continuous_id.prod_mk continuous_const))).continuousAt

/-- Uniform `L^p(ℝ²)` bound for `rieszReg ε j` for all `1 < p < ∞`, `ε > 0`, `j : Fin 2`,
and all continuous `f ∈ L^p(ℝ²)`. -/
theorem rieszReg_lp_le {p : ℝ} (hp1 : 1 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ε : ℝ}, 0 < ε → ∀ (j : Fin 2) {f : ℝ × ℝ → ℝ}, Continuous f →
      Integrable (fun x : ℝ × ℝ => |f x| ^ p) →
      Integrable (fun x : ℝ × ℝ => |rieszReg ε j f x| ^ p) ∧
      ∫ x : ℝ × ℝ, |rieszReg ε j f x| ^ p ≤ C * ∫ x : ℝ × ℝ, |f x| ^ p := by
  obtain ⟨C₀, hC₀, hdir⟩ := dirHilbert_lp_le hp1
  obtain ⟨_, _, h1d⟩ := hilbertReg_lp_le_of_integrable hp1
  refine ⟨2 ^ (-p) * Real.pi ^ p * C₀, by positivity, fun {ε} hε j {f} hf_cont hfp_int => ?_⟩
  let μθ : Measure ℝ := volume.restrict (Icc 0 Real.pi)
  have hrot_cont : Continuous (fun q : ((ℝ × ℝ) × ℝ) × ℝ =>
      rot2 q.1.2 (q.2, (rot2 (-q.1.2) q.1.1).2)) := by
    simp only [rot2, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]; fun_prop
  -- Joint measurability of `(x, θ) ↦ dirHilbert ε θ f x` on `volume.prod μθ`
  have hH_meas : AEStronglyMeasurable (fun q : (ℝ × ℝ) × ℝ => dirHilbert ε q.2 f q.1) (volume.prod μθ) := by
    let χ : ℕ → ℝ × ℝ → ℝ := fun n y => max 0 (min 1 ((n : ℝ) + 1 - ‖y‖))
    let fn : ℕ → ℝ × ℝ → ℝ := fun n y => χ n y * f y
    have hfn_cont : ∀ n, Continuous (fn n) := fun n =>
      (continuous_const.max (continuous_const.min (continuous_const.sub continuous_norm))).mul hf_cont
    have hfn_supp : ∀ n, HasCompactSupport (fn n) := fun n => by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ × ℝ) ((n : ℝ) + 1)) ?_
      intro y hy
      rw [Function.mem_support] at hy
      have hχne : χ n y ≠ 0 := fun h0 => hy (by simp [fn, h0])
      have hlt : 0 < (n : ℝ) + 1 - ‖y‖ := by
        by_contra h; push_neg at h
        exact hχne (max_eq_left (le_trans (min_le_right _ _) h))
      rw [Metric.mem_closedBall, dist_zero_right]; linarith
    have hF_meas : Measurable (fun q : ((ℝ × ℝ) × ℝ) × ℝ =>
        ENNReal.ofReal (|f (rot2 q.1.2 (q.2, (rot2 (-q.1.2) q.1.1).2))| ^ p)) :=
      ((hf_cont.comp hrot_cont).abs.rpow_const (fun _ => Or.inr (by linarith))).measurable.ennreal_ofReal
    let I : (ℝ × ℝ) × ℝ → ENNReal := fun q =>
      ∫⁻ t : ℝ, ENNReal.ofReal (|f (rot2 q.2 (t, (rot2 (-q.2) q.1).2))| ^ p)
    have hI_meas : Measurable I := hF_meas.lintegral_prod_right'
    have hI_fin_ae : ∀ᵐ q : (ℝ × ℝ) × ℝ ∂(volume.prod μθ), I q < ⊤ := by
      have hswap : ∀ᵐ q : ℝ × (ℝ × ℝ) ∂(μθ.prod volume), I (q.2, q.1) < ⊤ := by
        refine (Measure.ae_prod_iff_ae_ae (p := fun q : ℝ × (ℝ × ℝ) => I (q.2, q.1) < ⊤)
          (measurableSet_lt (hI_meas.comp measurable_swap) measurable_const)).mpr ?_
        refine ae_of_all _ fun θ => ?_
        have hgp_int : Integrable (fun z : ℝ × ℝ => |f (rot2 θ z)| ^ p) :=
          (measurePreserving_rot2 θ).integrable_comp_emb
            (rot2 θ).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding |>.mpr hfp_int
        have hslice : ∀ᵐ r : ℝ ∂volume, Integrable (fun t : ℝ => |f (rot2 θ (t, r))| ^ p) :=
          hgp_int.prod_left_ae
        have hprod : ∀ᵐ z : ℝ × ℝ ∂volume, Integrable (fun t : ℝ => |f (rot2 θ (t, z.2))| ^ p) := by
          rw [Measure.volume_eq_prod]; exact Measure.quasiMeasurePreserving_snd.ae hslice
        have hpush := (measurePreserving_rot2 (-θ)).quasiMeasurePreserving.ae hprod
        filter_upwards [hpush] with x hx
        exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => rpow_nonneg (abs_nonneg _) _)).mp hx.2
      exact (Measure.measurePreserving_swap (μ := volume) (ν := μθ)).quasiMeasurePreserving.ae hswap
    have hae_lim : ∀ᵐ q : (ℝ × ℝ) × ℝ ∂(volume.prod μθ),
        Tendsto (fun n => dirHilbert ε q.2 (fn n) q.1) atTop (𝓝 (dirHilbert ε q.2 f q.1)) := by
      filter_upwards [hI_fin_ae] with q hq
      have hslice_c : Continuous (fun t : ℝ => f (rot2 q.2 (t, (rot2 (-q.2) q.1).2))) :=
        hf_cont.comp ((rot2 q.2).toContinuousLinearEquiv.continuous.comp (continuous_id.prod_mk continuous_const))
      have hslice_int : Integrable (fun t : ℝ => |f (rot2 q.2 (t, (rot2 (-q.2) q.1).2))| ^ p) :=
        ⟨(hslice_c.abs.rpow_const (fun _ => Or.inr (by linarith))).aestronglyMeasurable,
          (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => rpow_nonneg (abs_nonneg _) _)).mpr hq⟩
      obtain ⟨hint_q, _, _⟩ := h1d hε hslice_c hslice_int
      unfold dirHilbert hilbertReg
      refine Tendsto.const_mul Real.pi⁻¹ ?_
      refine tendsto_integral_of_dominated_convergence
        (fun t => |((rot2 (-q.2) q.1).1 - t) / (((rot2 (-q.2) q.1).1 - t) ^ 2 + ε ^ 2) *
          f (rot2 q.2 (t, (rot2 (-q.2) q.1).2))|) ?_ (hint_q (rot2 (-q.2) q.1).1).abs ?_ ?_
      · intro n
        exact (((continuous_const.sub continuous_id).div
          (((continuous_const.sub continuous_id).pow 2).add continuous_const)
          (fun _ => by positivity)).mul
          ((hfn_cont n).comp ((rot2 q.2).toContinuousLinearEquiv.continuous.comp
            (continuous_id.prod_mk continuous_const)))).aestronglyMeasurable
      · intro n; refine ae_of_all _ fun t => ?_
        dsimp only [fn]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (le_max_left (0 : ℝ) _),
          mul_comm (χ n _), ← mul_assoc]
        exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (max_le zero_le_one (min_le_left _ _))
      · refine ae_of_all _ fun t => Tendsto.const_mul _ ?_
        obtain ⟨N, hN⟩ := exists_nat_gt ‖rot2 q.2 (t, (rot2 (-q.2) q.1).2)‖
        refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
        have hge : (1 : ℝ) ≤ (n : ℝ) + 1 - ‖rot2 q.2 (t, (rot2 (-q.2) q.1).2)‖ := by
          have : (N : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
        simp [fn, χ, min_eq_left hge, max_eq_right zero_le_one]
    exact aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (dirHilbert_continuous_of_hasCompactSupport hε (hfn_cont n) (hfn_supp n)).aestronglyMeasurable) hae_lim
  -- Tonelli bound on `∫⁻ x, ∫⁻ θ in [0, π], |dirHilbert ε θ f x|^p`
  have htonelli : ∫⁻ x : ℝ × ℝ, ∫⁻ θ : ℝ, ENNReal.ofReal (|dirHilbert ε θ f x| ^ p) ∂μθ ≤
      ENNReal.ofReal (Real.pi * C₀ * ∫ x : ℝ × ℝ, |f x| ^ p) := by
    have hmeas_p : AEMeasurable (fun q : (ℝ × ℝ) × ℝ => ENNReal.ofReal (|dirHilbert ε q.2 f q.1| ^ p))
        (volume.prod μθ) :=
      ((continuous_abs.rpow_const (fun _ => Or.inr (by linarith))).comp_aestronglyMeasurable hH_meas).aemeasurable.ennreal_ofReal
    rw [← lintegral_prod _ hmeas_p, lintegral_prod_symm _ hmeas_p]
    have hθ_le : ∀ θ : ℝ, ∫⁻ x : ℝ × ℝ, ENNReal.ofReal (|dirHilbert ε θ f x| ^ p) ≤
        ENNReal.ofReal (C₀ * ∫ x : ℝ × ℝ, |f x| ^ p) := fun θ => by
      obtain ⟨hi, hle⟩ := hdir hε θ hf_cont hfp_int
      rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => rpow_nonneg (abs_nonneg _) _)]
      exact ENNReal.ofReal_le_ofReal hle
    calc ∫⁻ θ : ℝ, (∫⁻ x : ℝ × ℝ, ENNReal.ofReal (|dirHilbert ε θ f x| ^ p)) ∂μθ
        ≤ ∫⁻ _ : ℝ, ENNReal.ofReal (C₀ * ∫ x : ℝ × ℝ, |f x| ^ p) ∂μθ := lintegral_mono hθ_le
      _ = ENNReal.ofReal (C₀ * ∫ x : ℝ × ℝ, |f x| ^ p) * μθ univ := lintegral_const _
      _ = ENNReal.ofReal (Real.pi * C₀ * ∫ x : ℝ × ℝ, |f x| ^ p) := by
          simp only [μθ, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero]
          rw [← ENNReal.ofReal_mul (mul_nonneg hC₀.le (integral_nonneg fun _ => rpow_nonneg (abs_nonneg _) _))]
          congr 1; ring
  have hfin_ae : ∀ᵐ x : ℝ × ℝ ∂volume,
      ∫⁻ θ : ℝ, ENNReal.ofReal (|dirHilbert ε θ f x| ^ p) ∂μθ < ⊤ := by
    have hmeas_p : AEMeasurable (fun q : (ℝ × ℝ) × ℝ => ENNReal.ofReal (|dirHilbert ε q.2 f q.1| ^ p))
        (volume.prod μθ) :=
      ((continuous_abs.rpow_const (fun _ => Or.inr (by linarith))).comp_aestronglyMeasurable hH_meas).aemeasurable.ennreal_ofReal
    have hae_int : (fun x : ℝ × ℝ => ∫⁻ θ : ℝ, hmeas_p.mk _ (x, θ) ∂μθ) =ᵐ[volume]
        (fun x : ℝ × ℝ => ∫⁻ θ : ℝ, ENNReal.ofReal (|dirHilbert ε θ f x| ^ p) ∂μθ) := by
      filter_upwards [Measure.ae_ae_of_ae_prod hmeas_p.ae_eq_mk] with x hx
      exact lintegral_congr_ae (hx.mono fun _ h => h.symm)
    exact ae_lt_top' (hmeas_p.measurable_mk.lintegral_prod_right'.aemeasurable.congr hae_int)
      (lt_of_le_of_lt htonelli ENNReal.ofReal_lt_top).ne
  have hslice_meas_ae : ∀ᵐ x : ℝ × ℝ ∂volume,
      AEStronglyMeasurable (fun θ : ℝ => dirHilbert ε θ f x) μθ := hH_meas.prod_mk_left
  -- Pointwise Jensen bound for a.e. `x`
  have hpt_ae : ∀ᵐ x : ℝ × ℝ ∂volume,
      ENNReal.ofReal (|rieszReg ε j f x| ^ p) ≤
        ENNReal.ofReal (2 ^ (-p) * Real.pi ^ (p - 1)) *
          ∫⁻ θ : ℝ, ENNReal.ofReal (|dirHilbert ε θ f x| ^ p) ∂μθ := by
    let ν : Measure ℝ := (ENNReal.ofReal Real.pi)⁻¹ • μθ
    have hν_prob : IsProbabilityMeasure ν := ⟨by
      simp [ν, μθ, Real.volume_Icc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr Real.pi_pos).ne' ENNReal.ofReal_ne_top]⟩
    filter_upwards [hfin_ae, hslice_meas_ae] with x hfin hsm
    have hp_int_θ : Integrable (fun θ : ℝ => |dirHilbert ε θ f x| ^ p) μθ :=
      ⟨(continuous_abs.rpow_const (fun _ => Or.inr (by linarith))).comp_aestronglyMeasurable hsm,
        (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => rpow_nonneg (abs_nonneg _) _)).mpr hfin⟩
    have h1_int_θ : Integrable (fun θ : ℝ => |dirHilbert ε θ f x|) μθ := by
      refine (hp_int_θ.add ((integrableOn_const (C := (1 : ℝ))).mpr (Or.inr measure_Icc_lt_top))).mono'
        (continuous_abs.comp_aestronglyMeasurable hsm) (ae_of_all _ fun θ => ?_)
      rw [Real.norm_eq_abs, abs_abs]
      simp only [Pi.add_apply]
      by_cases h1 : |dirHilbert ε θ f x| ≤ 1
      · linarith [rpow_nonneg (abs_nonneg (dirHilbert ε θ f x)) p]
      · push_neg at h1
        have := Real.rpow_le_rpow_of_exponent_le h1.le hp1.le
        rw [Real.rpow_one] at this; linarith
    have hw_bd : ∀ θ, |rieszWeight j θ| ≤ 1 := fun θ => by
      unfold rieszWeight; split_ifs <;> [exact Real.abs_cos_le_one θ; exact Real.abs_sin_le_one θ]
    have habs_le : |rieszReg ε j f x| ≤ (2 : ℝ)⁻¹ * ∫ θ : ℝ, |dirHilbert ε θ f x| ∂μθ := by
      unfold rieszReg
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2⁻¹)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc |∫ θ : ℝ, rieszWeight j θ * dirHilbert ε θ f x ∂μθ|
          ≤ ∫ θ : ℝ, |rieszWeight j θ * dirHilbert ε θ f x| ∂μθ := by
              simpa only [Real.norm_eq_abs] using
                norm_integral_le_integral_norm (fun θ : ℝ => rieszWeight j θ * dirHilbert ε θ f x) (μ := μθ)
        _ ≤ ∫ θ : ℝ, |dirHilbert ε θ f x| ∂μθ := by
              refine integral_mono ?_ h1_int_θ fun θ => ?_
              · exact h1_int_θ.mono' (continuous_abs.comp_aestronglyMeasurable
                  ((by unfold rieszWeight; split_ifs <;> [exact Real.continuous_cos; exact Real.continuous_sin] : Continuous (rieszWeight j)).aestronglyMeasurable.mul hsm))
                  (ae_of_all _ fun θ => by
                    rw [Real.norm_eq_abs, abs_abs, abs_mul]
                    exact mul_le_of_le_one_left (abs_nonneg _) (hw_bd θ))
              · rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hw_bd θ)
    have hjensen : (∫ θ : ℝ, |dirHilbert ε θ f x| ∂ν) ^ p ≤ ∫ θ : ℝ, |dirHilbert ε θ f x| ^ p ∂ν :=
      (convexOn_rpow (by linarith : 1 ≤ p)).map_integral_le
        (continuous_id.rpow_const (fun _ => Or.inr (by linarith))).continuousOn
        isClosed_Ici (ae_of_all _ fun _ => mem_Ici.mpr (abs_nonneg _))
        (h1_int_θ.smul_measure (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr Real.pi_pos).ne'))
        (hp_int_θ.smul_measure (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr Real.pi_pos).ne'))
    have hν_eq : ∀ g : ℝ → ℝ, ∫ θ : ℝ, g θ ∂ν = Real.pi⁻¹ * ∫ θ : ℝ, g θ ∂μθ := fun g => by
      simp [ν, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal Real.pi_pos.le]
    rw [hν_eq, hν_eq, Real.mul_rpow (inv_nonneg.mpr Real.pi_pos.le) (integral_nonneg fun _ => abs_nonneg _)] at hjensen
    have hpow_le : |rieszReg ε j f x| ^ p ≤
        2 ^ (-p) * Real.pi ^ (p - 1) * ∫ θ : ℝ, |dirHilbert ε θ f x| ^ p ∂μθ := by
      calc |rieszReg ε j f x| ^ p
          ≤ ((2 : ℝ)⁻¹ * ∫ θ : ℝ, |dirHilbert ε θ f x| ∂μθ) ^ p := rpow_le_rpow (abs_nonneg _) habs_le (by linarith)
        _ = 2 ^ (-p) * (∫ θ : ℝ, |dirHilbert ε θ f x| ∂μθ) ^ p := by
            rw [Real.mul_rpow (by positivity) (integral_nonneg fun _ => abs_nonneg _),
              Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two]
        _ = 2 ^ (-p) * Real.pi ^ p * ((Real.pi⁻¹) ^ p * (∫ θ : ℝ, |dirHilbert ε θ f x| ∂μθ) ^ p) := by
            rw [Real.inv_rpow Real.pi_pos.le]; field_simp [(rpow_pos_of_pos Real.pi_pos p).ne']; ring
        _ ≤ 2 ^ (-p) * Real.pi ^ p * (Real.pi⁻¹ * ∫ θ : ℝ, |dirHilbert ε θ f x| ^ p ∂μθ) := by
            gcongr
        _ = 2 ^ (-p) * Real.pi ^ (p - 1) * ∫ θ : ℝ, |dirHilbert ε θ f x| ^ p ∂μθ := by
            rw [Real.rpow_sub Real.pi_pos, Real.rpow_one]; ring
    rw [← ofReal_integral_eq_lintegral_ofReal hp_int_θ (ae_of_all _ fun _ => rpow_nonneg (abs_nonneg _) _),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hpow_le
  have hR_meas : AEStronglyMeasurable (rieszReg ε j f) volume := by
    have hw_cont : Continuous (rieszWeight j) := by
      unfold rieszWeight; split_ifs <;> [exact Real.continuous_cos; exact Real.continuous_sin]
    have hprod_m : AEStronglyMeasurable (fun q : (ℝ × ℝ) × ℝ => rieszWeight j q.2 * dirHilbert ε q.2 f q.1)
        (volume.prod μθ) :=
      (hw_cont.comp continuous_snd).aestronglyMeasurable.mul hH_meas
    exact (hprod_m.integral_prod_right').const_mul (2 : ℝ)⁻¹
  have hlint_R : ∫⁻ x : ℝ × ℝ, ENNReal.ofReal (|rieszReg ε j f x| ^ p) ≤
      ENNReal.ofReal (2 ^ (-p) * Real.pi ^ p * C₀ * ∫ x : ℝ × ℝ, |f x| ^ p) := by
    calc ∫⁻ x : ℝ × ℝ, ENNReal.ofReal (|rieszReg ε j f x| ^ p)
        ≤ ∫⁻ x : ℝ × ℝ, ENNReal.ofReal (2 ^ (-p) * Real.pi ^ (p - 1)) *
            ∫⁻ θ : ℝ, ENNReal.ofReal (|dirHilbert ε θ f x| ^ p) ∂μθ := lintegral_mono_ae hpt_ae
      _ = ENNReal.ofReal (2 ^ (-p) * Real.pi ^ (p - 1)) *
            ∫⁻ x : ℝ × ℝ, ∫⁻ θ : ℝ, ENNReal.ofReal (|dirHilbert ε θ f x| ^ p) ∂μθ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (2 ^ (-p) * Real.pi ^ (p - 1)) *
            ENNReal.ofReal (Real.pi * C₀ * ∫ x : ℝ × ℝ, |f x| ^ p) := mul_le_mul_left' htonelli _
      _ = ENNReal.ofReal (2 ^ (-p) * Real.pi ^ p * C₀ * ∫ x : ℝ × ℝ, |f x| ^ p) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            rw [Real.rpow_sub Real.pi_pos, Real.rpow_one]
            field_simp [Real.pi_pos.ne']; ring
  have hint_R : Integrable (fun x : ℝ × ℝ => |rieszReg ε j f x| ^ p) :=
    ⟨(continuous_abs.rpow_const (fun _ => Or.inr (by linarith))).comp_aestronglyMeasurable hR_meas, by
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => rpow_nonneg (abs_nonneg _) _)]
      exact lt_of_le_of_lt hlint_R ENNReal.ofReal_lt_top⟩
  refine ⟨hint_R, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (integral_nonneg fun _ => rpow_nonneg (abs_nonneg _) _)),
    ofReal_integral_eq_lintegral_ofReal hint_R (ae_of_all _ fun _ => rpow_nonneg (abs_nonneg _) _)]
  exact hlint_R

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange

end
