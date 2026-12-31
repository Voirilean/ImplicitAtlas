import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange.RieszFourier

/-!
Beurling-Ahlfors `L^p(ℝ²)` multiplier bound (`1 < p < ∞`) on Fourier-synthesized functions:
taking `-(R_{0,ε} - i R_{1,ε})²` and letting `ε → 0⁺` via Dominated Convergence + Fatou yields
`‖fourierSynth (beurlingSymb * φ)‖_{L^p} ≤ C_p ‖fourierSynth φ‖_{L^p}`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange

open MeasureTheory Set Filter Topology Real

/-- Beurling-Ahlfors Fourier symbol `(ξ₁ - i ξ₂) / (ξ₁ + i ξ₂)`. -/
def beurlingSymb (ξ : ℝ × ℝ) : ℂ :=
  ((ξ.1 : ℂ) - Complex.I * (ξ.2 : ℂ)) / ((ξ.1 : ℂ) + Complex.I * (ξ.2 : ℂ))

/-- Beurling-Ahlfors `L^p(ℝ²)` bound: `‖fourierSynth (beurlingSymb * φ)‖_{L^p} ≤ C_p ‖fourierSynth φ‖_{L^p}`. -/
theorem beurling_fourierSynth_lp_le {p : ℝ} (hp1 : 1 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {φ : ℝ × ℝ → ℂ}, Integrable φ volume →
      Integrable (fun x : ℝ × ℝ => ‖fourierSynth φ x‖ ^ p) volume →
      Integrable (fun x : ℝ × ℝ => ‖fourierSynth (fun ξ => beurlingSymb ξ * φ ξ) x‖ ^ p) volume ∧
      ∫ x : ℝ × ℝ, ‖fourierSynth (fun ξ => beurlingSymb ξ * φ ξ) x‖ ^ p ≤
        C * ∫ x : ℝ × ℝ, ‖fourierSynth φ x‖ ^ p := by
  obtain ⟨C₁, hC₁, hR⟩ := rieszMult_fourierSynth_lp_le hp1
  refine ⟨4 ^ p * (1 + 2 ^ p + 1) * C₁ ^ 2, by positivity, fun {φ} hφ hfp_int => ?_⟩
  let ε : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have hε_pos : ∀ n, 0 < ε n := fun n => inv_pos.mpr (by positivity)
  let B : ℕ → ℝ × ℝ → ℂ := fun n ξ => -((rieszMult (ε n) 0 ξ - Complex.I * rieszMult (ε n) 1 ξ) ^ 2)
  have hB_bound : ∀ n, Integrable (fun ξ => B n ξ * φ ξ) volume ∧
      Integrable (fun x => ‖fourierSynth (fun ξ => B n ξ * φ ξ) x‖ ^ p) volume ∧
      ∫ x, ‖fourierSynth (fun ξ => B n ξ * φ ξ) x‖ ^ p ≤
        (4 ^ p * (1 + 2 ^ p + 1) * C₁ ^ 2) * ∫ x, ‖fourierSynth φ x‖ ^ p := fun n => by
    have hM_int : ∀ j, Integrable (fun ξ => rieszMult (ε n) j ξ * φ ξ) volume := fun j =>
      (hφ.norm.const_mul (Real.pi / 2)).mono'
        ((measurable_rieszMult (ε n) j).aestronglyMeasurable.mul hφ.aestronglyMeasurable)
        (ae_of_all _ fun ξ => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (rieszMult_norm_le (hε_pos n) j ξ) (norm_nonneg _))
    obtain ⟨h0_int, h0_le⟩ := hR (hε_pos n) 0 hφ hfp_int
    obtain ⟨h1_int, h1_le⟩ := hR (hε_pos n) 1 hφ hfp_int
    obtain ⟨h00_int, h00_le⟩ := hR (hε_pos n) 0 (hM_int 0) h0_int
    obtain ⟨h01_int, h01_le⟩ := hR (hε_pos n) 0 (hM_int 1) h1_int
    obtain ⟨h11_int, h11_le⟩ := hR (hε_pos n) 1 (hM_int 1) h1_int
    have hMM_int : ∀ j k, Integrable (fun ξ => rieszMult (ε n) j ξ * (rieszMult (ε n) k ξ * φ ξ)) volume := fun j k =>
      ((hM_int k).norm.const_mul (Real.pi / 2)).mono'
        ((measurable_rieszMult (ε n) j).aestronglyMeasurable.mul (hM_int k).aestronglyMeasurable)
        (ae_of_all _ fun ξ => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (rieszMult_norm_le (hε_pos n) j ξ) (norm_nonneg _))
    have hB_exp : (fun ξ => B n ξ * φ ξ) = fun ξ =>
        ((-1 : ℂ) * (rieszMult (ε n) 0 ξ * (rieszMult (ε n) 0 ξ * φ ξ)) +
         (2 * Complex.I) * (rieszMult (ε n) 0 ξ * (rieszMult (ε n) 1 ξ * φ ξ))) +
         (rieszMult (ε n) 1 ξ * (rieszMult (ε n) 1 ξ * φ ξ)) := by
      ext ξ; simp only [B]; ring_nf; simp [Complex.I_sq]; ring
    have hB_int : Integrable (fun ξ => B n ξ * φ ξ) volume := by
      rw [hB_exp]; exact (((hMM_int 0 0).const_mul (-1)).add ((hMM_int 0 1).const_mul (2 * Complex.I))).add (hMM_int 1 1)
    have hB_pt : ∀ x, ‖fourierSynth (fun ξ => B n ξ * φ ξ) x‖ ^ p ≤
        4 ^ p * (‖fourierSynth (fun ξ => rieszMult (ε n) 0 ξ * (rieszMult (ε n) 0 ξ * φ ξ)) x‖ ^ p +
          2 ^ p * ‖fourierSynth (fun ξ => rieszMult (ε n) 0 ξ * (rieszMult (ε n) 1 ξ * φ ξ)) x‖ ^ p +
          ‖fourierSynth (fun ξ => rieszMult (ε n) 1 ξ * (rieszMult (ε n) 1 ξ * φ ξ)) x‖ ^ p) := fun x => by
      have hf_eq : fourierSynth (fun ξ => B n ξ * φ ξ) x =
          (-1 : ℂ) * fourierSynth (fun ξ => rieszMult (ε n) 0 ξ * (rieszMult (ε n) 0 ξ * φ ξ)) x +
          (2 * Complex.I) * fourierSynth (fun ξ => rieszMult (ε n) 0 ξ * (rieszMult (ε n) 1 ξ * φ ξ)) x +
          fourierSynth (fun ξ => rieszMult (ε n) 1 ξ * (rieszMult (ε n) 1 ξ * φ ξ)) x := by
        have h00c : Integrable (fun ξ => (-1 : ℂ) * (rieszMult (ε n) 0 ξ * (rieszMult (ε n) 0 ξ * φ ξ))) volume :=
          (hMM_int 0 0).const_mul (-1)
        have h01c : Integrable (fun ξ => (2 * Complex.I) * (rieszMult (ε n) 0 ξ * (rieszMult (ε n) 1 ξ * φ ξ))) volume :=
          (hMM_int 0 1).const_mul (2 * Complex.I)
        have h12c : Integrable (fun ξ => (-1 : ℂ) * (rieszMult (ε n) 0 ξ * (rieszMult (ε n) 0 ξ * φ ξ)) +
            (2 * Complex.I) * (rieszMult (ε n) 0 ξ * (rieszMult (ε n) 1 ξ * φ ξ))) volume :=
          h00c.add h01c
        rw [hB_exp, fourierSynth_add h12c (hMM_int 1 1), fourierSynth_add h00c h01c,
          fourierSynth_const_mul, fourierSynth_const_mul]
      set a := ‖fourierSynth (fun ξ => rieszMult (ε n) 0 ξ * (rieszMult (ε n) 0 ξ * φ ξ)) x‖
      set b := ‖fourierSynth (fun ξ => rieszMult (ε n) 0 ξ * (rieszMult (ε n) 1 ξ * φ ξ)) x‖
      set c := ‖fourierSynth (fun ξ => rieszMult (ε n) 1 ξ * (rieszMult (ε n) 1 ξ * φ ξ)) x‖
      have htri : ‖fourierSynth (fun ξ => B n ξ * φ ξ) x‖ ≤ a + 2 * b + c := by
        rw [hf_eq]
        calc ‖(-1 : ℂ) * _ + (2 * Complex.I) * _ + _‖
            ≤ ‖(-1 : ℂ) * _ + (2 * Complex.I) * _‖ + c := norm_add_le _ _
          _ ≤ ‖(-1 : ℂ) * _‖ + ‖(2 * Complex.I) * _‖ + c := by gcongr; exact norm_add_le _ _
          _ = a + 2 * b + c := by simp [a, b, c, norm_mul]
      have hmax : a + 2 * b + c ≤ 4 * max (max a (2 * b)) c := by
        linarith [le_max_of_le_left (c := c) (le_max_left a (2 * b)),
          le_max_of_le_left (c := c) (le_max_right a (2 * b)),
          le_max_right (max a (2 * b)) c, norm_nonneg (fourierSynth (fun ξ => rieszMult (ε n) 1 ξ * (rieszMult (ε n) 1 ξ * φ ξ)) x)]
      have ha_nn : 0 ≤ a ^ p := rpow_nonneg (norm_nonneg _) p
      have hb_nn : 0 ≤ 2 ^ p * b ^ p := mul_nonneg (by positivity) (rpow_nonneg (norm_nonneg _) p)
      have hc_nn : 0 ≤ c ^ p := rpow_nonneg (norm_nonneg _) p
      calc ‖fourierSynth (fun ξ => B n ξ * φ ξ) x‖ ^ p
          ≤ (4 * max (max a (2 * b)) c) ^ p := rpow_le_rpow (norm_nonneg _) (htri.trans hmax) (by linarith)
        _ = 4 ^ p * (max (max a (2 * b)) c) ^ p :=
            Real.mul_rpow (by norm_num) (le_max_of_le_right (norm_nonneg _))
        _ ≤ 4 ^ p * (a ^ p + 2 ^ p * b ^ p + c ^ p) := by
            gcongr
            rcases max_cases (max a (2 * b)) c with ⟨hm1, _⟩ | ⟨hm1, _⟩
            · rw [hm1]
              rcases max_cases a (2 * b) with ⟨hm2, _⟩ | ⟨hm2, _⟩
              · rw [hm2]; linarith
              · rw [hm2, Real.mul_rpow zero_le_two (norm_nonneg _)]; linarith
            · rw [hm1]; linarith
    have h01_scaled : Integrable (fun x => 2 ^ p *
        ‖fourierSynth (fun ξ => rieszMult (ε n) 0 ξ * (rieszMult (ε n) 1 ξ * φ ξ)) x‖ ^ p) volume :=
      h01_int.const_mul (2 ^ p)
    have h001_int : Integrable (fun x =>
        ‖fourierSynth (fun ξ => rieszMult (ε n) 0 ξ * (rieszMult (ε n) 0 ξ * φ ξ)) x‖ ^ p +
        2 ^ p * ‖fourierSynth (fun ξ => rieszMult (ε n) 0 ξ * (rieszMult (ε n) 1 ξ * φ ξ)) x‖ ^ p) volume :=
      h00_int.add h01_scaled
    have hdom_B : Integrable (fun x => 4 ^ p *
        (‖fourierSynth (fun ξ => rieszMult (ε n) 0 ξ * (rieszMult (ε n) 0 ξ * φ ξ)) x‖ ^ p +
         2 ^ p * ‖fourierSynth (fun ξ => rieszMult (ε n) 0 ξ * (rieszMult (ε n) 1 ξ * φ ξ)) x‖ ^ p +
         ‖fourierSynth (fun ξ => rieszMult (ε n) 1 ξ * (rieszMult (ε n) 1 ξ * φ ξ)) x‖ ^ p)) volume :=
      (h001_int.add h11_int).const_mul (4 ^ p)
    have hBp_int : Integrable (fun x => ‖fourierSynth (fun ξ => B n ξ * φ ξ) x‖ ^ p) volume :=
      hdom_B.mono' ((continuous_fourierSynth hB_int).norm.rpow_const (fun _ => Or.inr (by linarith))).aestronglyMeasurable
        (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (norm_nonneg _) _)]; exact hB_pt x)
    refine ⟨hB_int, hBp_int, ?_⟩
    calc ∫ x, ‖fourierSynth (fun ξ => B n ξ * φ ξ) x‖ ^ p
        ≤ ∫ x, 4 ^ p * (‖fourierSynth (fun ξ => rieszMult (ε n) 0 ξ * (rieszMult (ε n) 0 ξ * φ ξ)) x‖ ^ p +
            2 ^ p * ‖fourierSynth (fun ξ => rieszMult (ε n) 0 ξ * (rieszMult (ε n) 1 ξ * φ ξ)) x‖ ^ p +
            ‖fourierSynth (fun ξ => rieszMult (ε n) 1 ξ * (rieszMult (ε n) 1 ξ * φ ξ)) x‖ ^ p) :=
              integral_mono hBp_int hdom_B hB_pt
      _ = 4 ^ p * ((∫ x, ‖fourierSynth (fun ξ => rieszMult (ε n) 0 ξ * (rieszMult (ε n) 0 ξ * φ ξ)) x‖ ^ p) +
            2 ^ p * (∫ x, ‖fourierSynth (fun ξ => rieszMult (ε n) 0 ξ * (rieszMult (ε n) 1 ξ * φ ξ)) x‖ ^ p) +
            (∫ x, ‖fourierSynth (fun ξ => rieszMult (ε n) 1 ξ * (rieszMult (ε n) 1 ξ * φ ξ)) x‖ ^ p)) := by
              rw [integral_mul_left, integral_add h001_int h11_int,
                integral_add h00_int h01_scaled, integral_mul_left]
      _ ≤ 4 ^ p * (C₁ * (C₁ * (∫ x, ‖fourierSynth φ x‖ ^ p)) +
            2 ^ p * (C₁ * (C₁ * (∫ x, ‖fourierSynth φ x‖ ^ p))) +
            C₁ * (C₁ * (∫ x, ‖fourierSynth φ x‖ ^ p))) := by
              have ha := h00_le.trans (mul_le_mul_of_nonneg_left h0_le hC₁.le)
              have hb := h01_le.trans (mul_le_mul_of_nonneg_left h1_le hC₁.le)
              have hc := h11_le.trans (mul_le_mul_of_nonneg_left h1_le hC₁.le)
              gcongr
      _ = (4 ^ p * (1 + 2 ^ p + 1) * C₁ ^ 2) * ∫ x, ‖fourierSynth φ x‖ ^ p := by ring
  have hS_int : Integrable (fun ξ => beurlingSymb ξ * φ ξ) volume := by
    have hS_meas : Measurable beurlingSymb :=
      ((Complex.continuous_ofReal.comp continuous_fst).sub (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))).measurable.div
      ((Complex.continuous_ofReal.comp continuous_fst).add (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))).measurable
    refine hφ.norm.mono' (hS_meas.aestronglyMeasurable.mul hφ.aestronglyMeasurable) (ae_of_all _ fun ξ => ?_)
    rw [norm_mul]
    have hnorm_S : ‖beurlingSymb ξ‖ ≤ 1 := by
      unfold beurlingSymb
      by_cases h0 : (ξ.1 : ℂ) + Complex.I * (ξ.2 : ℂ) = 0
      · simp [h0]
      · rw [norm_div]
        have heq : ‖(ξ.1 : ℂ) - Complex.I * (ξ.2 : ℂ)‖ = ‖(ξ.1 : ℂ) + Complex.I * (ξ.2 : ℂ)‖ := by
          have : (ξ.1 : ℂ) - Complex.I * (ξ.2 : ℂ) = star ((ξ.1 : ℂ) + Complex.I * (ξ.2 : ℂ)) := by
            apply Complex.ext <;> simp
          rw [this, norm_star]
        rw [heq, div_self (norm_ne_zero_iff.mpr h0)]
    exact mul_le_of_le_one_left (norm_nonneg _) hnorm_S
  have hpt_lim : ∀ x : ℝ × ℝ, Tendsto (fun n => fourierSynth (fun ξ => B n ξ * φ ξ) x) atTop
      (𝓝 (fourierSynth (fun ξ => beurlingSymb ξ * φ ξ) x)) := fun x => by
    unfold fourierSynth
    refine tendsto_integral_of_dominated_convergence (fun ξ => Real.pi ^ 2 * ‖φ ξ‖) ?_ (hφ.norm.const_mul (Real.pi ^ 2)) ?_ ?_
    · intro n
      exact ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))))).aestronglyMeasurable).mul
        (hB_bound n).1.aestronglyMeasurable
    · intro n; refine ae_of_all _ fun ξ => ?_
      rw [norm_mul, norm_exp_two_pi_I, one_mul, norm_mul]
      have hBn : ‖B n ξ‖ ≤ Real.pi ^ 2 := by
        dsimp only [B]; rw [norm_neg, norm_pow]
        have h1 : ‖rieszMult (ε n) 0 ξ - Complex.I * rieszMult (ε n) 1 ξ‖ ≤ Real.pi := by
          calc ‖rieszMult (ε n) 0 ξ - Complex.I * rieszMult (ε n) 1 ξ‖
              ≤ ‖rieszMult (ε n) 0 ξ‖ + ‖Complex.I * rieszMult (ε n) 1 ξ‖ := norm_sub_le _ _
            _ = ‖rieszMult (ε n) 0 ξ‖ + ‖rieszMult (ε n) 1 ξ‖ := by rw [norm_mul, Complex.norm_I, one_mul]
            _ ≤ Real.pi / 2 + Real.pi / 2 := add_le_add (rieszMult_norm_le (hε_pos n) 0 ξ) (rieszMult_norm_le (hε_pos n) 1 ξ)
            _ = Real.pi := by ring
        nlinarith [norm_nonneg (rieszMult (ε n) 0 ξ - Complex.I * rieszMult (ε n) 1 ξ), Real.pi_pos]
      exact mul_le_mul_of_nonneg_right hBn (norm_nonneg _)
    · have hne0 : ∀ᵐ ξ : ℝ × ℝ ∂volume, ξ ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [hne0] with ξ hξ
      have hε_lim0 : Tendsto ε atTop (𝓝 0) :=
        Metric.tendsto_atTop.mpr fun δ hδ => ⟨Nat.ceil δ⁻¹, fun n hn => by
          rw [Real.dist_eq, sub_zero, abs_of_pos (hε_pos n)]
          have h1 : δ⁻¹ ≤ (n : ℝ) := Nat.ceil_le.mp hn
          dsimp [ε]
          rw [inv_lt_comm₀ (by positivity) hδ]; linarith⟩
      have hε_lim : Tendsto ε atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hε_lim0 (Filter.Eventually.of_forall hε_pos)
      have h0 := (rieszMult_tendsto hξ 0).comp hε_lim
      have h1 := (rieszMult_tendsto hξ 1).comp hε_lim
      have hB_lim : Tendsto (fun n => B n ξ) atTop (𝓝 (beurlingSymb ξ)) := by
        have hcomb := ((h0.sub ((tendsto_const_nhds (x := Complex.I)).mul h1)).pow 2).neg
        have heq_lim : -((-Complex.I * ((ξ.1 / Real.sqrt (ξ.1 ^ 2 + ξ.2 ^ 2) : ℝ) : ℂ) -
            Complex.I * (-Complex.I * ((ξ.2 / Real.sqrt (ξ.1 ^ 2 + ξ.2 ^ 2) : ℝ) : ℂ))) ^ 2) =
            beurlingSymb ξ := by
          unfold beurlingSymb
          have hr2 : Real.sqrt (ξ.1 ^ 2 + ξ.2 ^ 2) ^ 2 = ξ.1 ^ 2 + ξ.2 ^ 2 :=
            Real.sq_sqrt (by positivity)
          have hpos : 0 < ξ.1 ^ 2 + ξ.2 ^ 2 := by
            by_contra hle; push_neg at hle
            exact hξ (show ξ = (0, 0) from Prod.ext (by dsimp; nlinarith [sq_nonneg ξ.1, sq_nonneg ξ.2])
              (by dsimp; nlinarith [sq_nonneg ξ.1, sq_nonneg ξ.2]))
          have hr_ne : (Real.sqrt (ξ.1 ^ 2 + ξ.2 ^ 2) : ℂ) ≠ 0 := by
            exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
          have hden_ne : (ξ.1 : ℂ) + Complex.I * (ξ.2 : ℂ) ≠ 0 := fun h => by
            have hre := congr_arg Complex.re h; have him := congr_arg Complex.im h
            simp at hre him; exact hξ (show ξ = (0, 0) from Prod.ext hre him)
          have hr2c : ((Real.sqrt (ξ.1 ^ 2 + ξ.2 ^ 2) : ℂ) ^ 2) = (ξ.1 : ℂ) ^ 2 + (ξ.2 : ℂ) ^ 2 := by
            exact_mod_cast hr2
          have hr4 : (Real.sqrt (ξ.1 ^ 2 + ξ.2 ^ 2) : ℂ) ^ 2 =
              ((ξ.1 : ℂ) - Complex.I * (ξ.2 : ℂ)) * ((ξ.1 : ℂ) + Complex.I * (ξ.2 : ℂ)) := by
            rw [hr2c]; ring_nf; rw [Complex.I_sq]; ring
          have hnum : -Complex.I * ((ξ.1 / Real.sqrt (ξ.1 ^ 2 + ξ.2 ^ 2) : ℝ) : ℂ) -
              Complex.I * (-Complex.I * ((ξ.2 / Real.sqrt (ξ.1 ^ 2 + ξ.2 ^ 2) : ℝ) : ℂ)) =
              (-Complex.I * ((ξ.1 : ℂ) - Complex.I * (ξ.2 : ℂ))) / (Real.sqrt (ξ.1 ^ 2 + ξ.2 ^ 2) : ℂ) := by
            push_cast; field_simp [hr_ne]; ring
          rw [hnum, div_pow, mul_pow, hr4]
          have hI2 : (-Complex.I) ^ 2 = -1 := by rw [neg_sq, Complex.I_sq]
          rw [hI2]
          have hnum_ne : (ξ.1 : ℂ) - Complex.I * (ξ.2 : ℂ) ≠ 0 := fun h => by
            have hre := congr_arg Complex.re h; have him := congr_arg Complex.im h
            simp at hre him; exact hξ (show ξ = (0, 0) from Prod.ext hre him)
          field_simp [hden_ne, hnum_ne]
          ring
        simp only [if_true, show (1 : Fin 2) ≠ 0 by decide, if_false] at hcomb
        rw [heq_lim] at hcomb
        exact hcomb
      exact tendsto_const_nhds.mul (hB_lim.mul tendsto_const_nhds)
  have hlint : ∫⁻ x : ℝ × ℝ, ENNReal.ofReal (‖fourierSynth (fun ξ => beurlingSymb ξ * φ ξ) x‖ ^ p) ≤
      ENNReal.ofReal ((4 ^ p * (1 + 2 ^ p + 1) * C₁ ^ 2) * ∫ x : ℝ × ℝ, ‖fourierSynth φ x‖ ^ p) := by
    have hfatou := lintegral_liminf_le' (μ := (volume : Measure (ℝ × ℝ)))
      (f := fun n x => ENNReal.ofReal (‖fourierSynth (fun ξ => B n ξ * φ ξ) x‖ ^ p))
      (fun n => (ENNReal.continuous_ofReal.comp ((continuous_fourierSynth (hB_bound n).1).norm.rpow_const
        (fun _ => Or.inr (by linarith)))).measurable.aemeasurable)
    have hliminf_eq : ∀ x, liminf (fun n => ENNReal.ofReal (‖fourierSynth (fun ξ => B n ξ * φ ξ) x‖ ^ p)) atTop =
        ENNReal.ofReal (‖fourierSynth (fun ξ => beurlingSymb ξ * φ ξ) x‖ ^ p) := fun x =>
      ((ENNReal.continuous_ofReal.tendsto _).comp
        (((continuous_id.rpow_const (fun _ => Or.inr (by linarith))).tendsto _).comp
          (hpt_lim x).norm)).liminf_eq
    simp_rw [hliminf_eq] at hfatou
    refine hfatou.trans (liminf_le_of_le (by isBoundedDefault) fun b hb => ?_)
    obtain ⟨n, hn⟩ := hb.exists
    refine hn.trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hB_bound n).2.1 (ae_of_all _ fun _ => rpow_nonneg (norm_nonneg _) _)]
    exact ENNReal.ofReal_le_ofReal (hB_bound n).2.2
  have hSp_int : Integrable (fun x : ℝ × ℝ => ‖fourierSynth (fun ξ => beurlingSymb ξ * φ ξ) x‖ ^ p) volume :=
    ⟨((continuous_fourierSynth hS_int).norm.rpow_const (fun _ => Or.inr (by linarith))).aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => rpow_nonneg (norm_nonneg _) _)]
      exact lt_of_le_of_lt hlint ENNReal.ofReal_lt_top⟩
  refine ⟨hSp_int, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (integral_nonneg fun _ => rpow_nonneg (norm_nonneg _) _)),
    ofReal_integral_eq_lintegral_ofReal hSp_int (ae_of_all _ fun _ => rpow_nonneg (norm_nonneg _) _)]
  exact hlint

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange

end
