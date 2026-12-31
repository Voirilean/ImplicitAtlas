import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange.HilbertCauchy

/-!
Uniform `L^p(ℝ)` boundedness of the Poisson-regularized Hilbert transform `hilbertReg ε`
for all `1 < p < ∞` and all `ε > 0`:
- `1 < p ≤ 2`: directly from `cauchy_integral_cpow_eq_zero`, `cpow_re_bound`, and `poissonReg_lp_le`.
- `2 < p`: by skew-symmetry `∫ (hilbertReg ε f) g = -∫ f (hilbertReg ε g)` and Hölder duality.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange

open MeasureTheory Set Filter Topology Real

/-- Uniform `L^p` bound for `hilbertReg ε` when `1 < p ≤ 2`. -/
theorem hilbertReg_lp_le_of_le_two {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ε : ℝ}, 0 < ε → ∀ {f : ℝ → ℝ}, Continuous f → HasCompactSupport f →
      Integrable (fun x : ℝ => |hilbertReg ε f x| ^ p) ∧
      ∫ x : ℝ, |hilbertReg ε f x| ^ p ≤ C * ∫ t : ℝ, |f t| ^ p := by
  obtain ⟨α, C₀, hα, hC₀, hcpow⟩ := cpow_re_bound hp1 hp2
  have hnonneg : ∀ {ε : ℝ}, 0 < ε → ∀ {f : ℝ → ℝ}, Continuous f → HasCompactSupport f →
      (∀ t, 0 ≤ f t) →
      Integrable (fun x : ℝ => |hilbertReg ε f x| ^ p) ∧
      ∫ x : ℝ, |hilbertReg ε f x| ^ p ≤ (C₀ / α) * ∫ t : ℝ, (f t) ^ p := by
    intro ε hε f hf_cont hf_supp hf_nn
    by_cases hpos : ∃ t₀, 0 < f t₀
    · obtain ⟨hpois_int, hpois_le⟩ := poissonReg_lp_le hε hp1.le hf_cont hf_supp hf_nn
      obtain ⟨hcp_int, hcp_zero⟩ := cauchy_integral_cpow_eq_zero hp1 hε hf_cont hf_supp hf_nn hpos
      have hdom : ∀ x : ℝ, α * |hilbertReg ε f x| ^ p ≤
          -(cauchyTransform f (x + ε * Complex.I) ^ (p : ℂ)).re + C₀ * (poissonReg ε f x) ^ p := by
        intro x
        have hz : 0 < ((x : ℂ) + ε * Complex.I).im := by simp [hε]
        have hrim := cauchyTransform_re_im hf_cont hf_supp hz
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.mul_im, Complex.I_re,
          mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
          zero_add] at hrim
        have hre_pos := cauchyTransform_re_pos hf_cont hf_supp hf_nn hpos hz
        have h1 := hcpow _ hre_pos
        rwa [hrim.1, hrim.2] at h1
      have hhilb_cont : Continuous (hilbertReg ε f) := hilbertReg_continuous hε hf_cont hf_supp
      have hpow_cont : Continuous (fun x : ℝ => |hilbertReg ε f x| ^ p) :=
        hhilb_cont.abs.rpow_const (fun _ => Or.inr (by linarith))
      have hneg_int : Integrable (fun x : ℝ => -(cauchyTransform f (x + ε * Complex.I) ^ (p : ℂ)).re) :=
        hcp_int.neg
      have hrhs_int : Integrable (fun x : ℝ =>
          -(cauchyTransform f (x + ε * Complex.I) ^ (p : ℂ)).re + C₀ * (poissonReg ε f x) ^ p) :=
        hneg_int.add (hpois_int.const_mul C₀)
      have hlhs_int : Integrable (fun x : ℝ => |hilbertReg ε f x| ^ p) := by
        have h1 : Integrable (fun x : ℝ => α * |hilbertReg ε f x| ^ p) := by
          refine hrhs_int.mono' (continuous_const.mul hpow_cont).aestronglyMeasurable
            (ae_of_all _ fun x => ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hα.le (rpow_nonneg (abs_nonneg _) p))]
          exact hdom x
        simpa [inv_mul_cancel_left₀ hα.ne'] using h1.const_mul α⁻¹
      refine ⟨hlhs_int, ?_⟩
      have hint_le := integral_mono (hlhs_int.const_mul α) hrhs_int hdom
      rw [integral_mul_left, integral_add hneg_int (hpois_int.const_mul C₀),
        integral_neg, hcp_zero, neg_zero, zero_add, integral_mul_left] at hint_le
      rw [div_mul_eq_mul_div, le_div_iff₀ hα, mul_comm _ α]
      exact hint_le.trans (mul_le_mul_of_nonneg_left hpois_le hC₀.le)
    · push_neg at hpos
      have hf0 : f = 0 := funext fun t => le_antisymm (hpos t) (hf_nn t)
      have hh0 : hilbertReg ε f = 0 := by funext x; simp [hilbertReg, hf0]
      rw [hh0, hf0]
      simp [Real.zero_rpow (by linarith : p ≠ 0)]
  refine ⟨2 ^ p * (C₀ / α), by positivity, fun {ε} hε {f} hf_cont hf_supp => ?_⟩
  let fp : ℝ → ℝ := fun t => max (f t) 0
  let fm : ℝ → ℝ := fun t => max (-f t) 0
  have hfp_cont : Continuous fp := hf_cont.max continuous_const
  have hfm_cont : Continuous fm := hf_cont.neg.max continuous_const
  have hfp_supp : HasCompactSupport fp := hf_supp.mono' fun t ht => subset_tsupport f (fun hft => ht (by simp [fp, hft]))
  have hfm_supp : HasCompactSupport fm := hf_supp.mono' fun t ht => subset_tsupport f (fun hft => ht (by simp [fm, hft]))
  obtain ⟨hp_int, hp_le⟩ := hnonneg hε hfp_cont hfp_supp (fun t => le_max_right _ _)
  obtain ⟨hm_int, hm_le⟩ := hnonneg hε hfm_cont hfm_supp (fun t => le_max_right _ _)
  have hsplit : ∀ x, hilbertReg ε f x = hilbertReg ε fp x - hilbertReg ε fm x := fun x => by
    unfold hilbertReg; rw [← mul_sub, ← integral_sub]
    · congr 1; refine integral_congr_ae (ae_of_all _ fun t => ?_); dsimp only
      have hft : f t = fp t - fm t := by
        dsimp only [fp, fm]; rcases le_total (f t) 0 with h | h
        · rw [max_eq_right h, max_eq_left (by linarith)]; ring
        · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      rw [hft]; ring
    · exact (((continuous_const.sub continuous_id).div (((continuous_const.sub continuous_id).pow 2).add continuous_const)
        (fun _ => by positivity)).mul hfp_cont).integrable_of_hasCompactSupport hfp_supp.mul_left
    · exact (((continuous_const.sub continuous_id).div (((continuous_const.sub continuous_id).pow 2).add continuous_const)
        (fun _ => by positivity)).mul hfm_cont).integrable_of_hasCompactSupport hfm_supp.mul_left
  have hpt : ∀ x, |hilbertReg ε f x| ^ p ≤ 2 ^ p * (|hilbertReg ε fp x| ^ p + |hilbertReg ε fm x| ^ p) := fun x => by
    rw [hsplit x]; set a := |hilbertReg ε fp x|; set b := |hilbertReg ε fm x|
    have h1 : |hilbertReg ε fp x - hilbertReg ε fm x| ≤ 2 * max a b :=
      (abs_sub _ _).trans ((add_le_add (le_max_left _ _) (le_max_right _ _)).trans_eq (two_mul _).symm)
    calc |hilbertReg ε fp x - hilbertReg ε fm x| ^ p
        ≤ (2 * max a b) ^ p := rpow_le_rpow (abs_nonneg _) h1 (by linarith)
      _ = 2 ^ p * (max a b) ^ p := Real.mul_rpow zero_le_two (le_max_of_le_left (abs_nonneg _))
      _ ≤ 2 ^ p * (a ^ p + b ^ p) := mul_le_mul_of_nonneg_left (by
          rcases le_total a b with h | h
          · rw [max_eq_right h]; linarith [rpow_nonneg (abs_nonneg (hilbertReg ε fp x)) p]
          · rw [max_eq_left h]; linarith [rpow_nonneg (abs_nonneg (hilbertReg ε fm x)) p]) (by positivity)
  have hf_sum : ∀ t, (fp t) ^ p + (fm t) ^ p = |f t| ^ p := fun t => by
    dsimp only [fp, fm]; rcases le_total (f t) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h, Real.zero_rpow (by linarith), zero_add]
    · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h, Real.zero_rpow (by linarith), add_zero]
  have hhilb_cont : Continuous (hilbertReg ε f) := hilbertReg_continuous hε hf_cont hf_supp
  have hlhs_int : Integrable (fun x : ℝ => |hilbertReg ε f x| ^ p) :=
    ((hp_int.add hm_int).const_mul (2 ^ p)).mono'
      (hhilb_cont.abs.rpow_const (fun _ => Or.inr (by linarith))).aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (abs_nonneg _) p)]; exact hpt x)
  have hfp_int : Integrable (fun t => (fp t) ^ p) :=
    (hfp_cont.rpow_const (fun _ => Or.inr (by linarith))).integrable_of_hasCompactSupport
      (hfp_supp.comp_left (g := fun y : ℝ => y ^ p) (Real.zero_rpow (by linarith)))
  have hfm_int : Integrable (fun t => (fm t) ^ p) :=
    (hfm_cont.rpow_const (fun _ => Or.inr (by linarith))).integrable_of_hasCompactSupport
      (hfm_supp.comp_left (g := fun y : ℝ => y ^ p) (Real.zero_rpow (by linarith)))
  refine ⟨hlhs_int, ?_⟩
  calc ∫ x : ℝ, |hilbertReg ε f x| ^ p
      ≤ ∫ x : ℝ, 2 ^ p * (|hilbertReg ε fp x| ^ p + |hilbertReg ε fm x| ^ p) :=
        integral_mono hlhs_int ((hp_int.add hm_int).const_mul (2 ^ p)) hpt
    _ = 2 ^ p * ((∫ x : ℝ, |hilbertReg ε fp x| ^ p) + (∫ x : ℝ, |hilbertReg ε fm x| ^ p)) := by
        rw [integral_mul_left, integral_add hp_int hm_int]
    _ ≤ 2 ^ p * ((C₀ / α) * (∫ t : ℝ, (fp t) ^ p) + (C₀ / α) * (∫ t : ℝ, (fm t) ^ p)) := by gcongr
    _ = 2 ^ p * (C₀ / α) * ∫ t : ℝ, ((fp t) ^ p + (fm t) ^ p) := by rw [← mul_add, ← integral_add hfp_int hfm_int]; ring
    _ = 2 ^ p * (C₀ / α) * ∫ t : ℝ, |f t| ^ p := by congr 1; exact integral_congr_ae (ae_of_all _ hf_sum)

lemma hilbertReg_skew {ε : ℝ} (hε : 0 < ε) {f g : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_supp : HasCompactSupport f)
    (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) :
    ∫ x : ℝ, hilbertReg ε f x * g x = -∫ t : ℝ, f t * hilbertReg ε g t := by
  let K : ℝ → ℝ := fun s => Real.pi⁻¹ * (s / (s ^ 2 + ε ^ 2))
  have hK_cont : Continuous K :=
    continuous_const.mul (continuous_id.div ((continuous_id.pow 2).add continuous_const) (fun _ => by positivity))
  have hK_bd : ∀ s, |K s| ≤ Real.pi⁻¹ * (2 * ε)⁻¹ := fun s => by
    unfold K; rw [abs_mul, abs_of_pos (inv_pos.mpr Real.pi_pos)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr Real.pi_pos.le)
    rw [abs_div, abs_of_pos (by positivity : 0 < s ^ 2 + ε ^ 2), div_le_iff₀ (by positivity)]
    have h1 : 2 * ε * |s| ≤ s ^ 2 + ε ^ 2 := by nlinarith [sq_nonneg (|s| - ε), sq_abs s]
    rw [show |s| = (2 * ε)⁻¹ * (2 * ε * |s|) by field_simp [hε.ne']]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hprod_cont : Continuous (fun q : ℝ × ℝ => K (q.1 - q.2) * f q.2 * g q.1) :=
    ((hK_cont.comp (continuous_fst.sub continuous_snd)).mul (hf_cont.comp continuous_snd)).mul (hg_cont.comp continuous_fst)
  have hprod_int : Integrable (fun q : ℝ × ℝ => K (q.1 - q.2) * f q.2 * g q.1) (volume.prod volume) := by
    have hdom : Integrable (fun q : ℝ × ℝ => (Real.pi⁻¹ * (2 * ε)⁻¹) * (|g q.1| * |f q.2|)) (volume.prod volume) :=
      ((hg_cont.abs.integrable_of_hasCompactSupport hg_supp.abs).prod_mul
        (hf_cont.abs.integrable_of_hasCompactSupport hf_supp.abs)).const_mul _
    refine hdom.mono' hprod_cont.aestronglyMeasurable (ae_of_all _ fun q => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc |K (q.1 - q.2)| * |f q.2| * |g q.1| ≤ (Real.pi⁻¹ * (2 * ε)⁻¹) * |f q.2| * |g q.1| := by gcongr; exact hK_bd _
      _ = Real.pi⁻¹ * (2 * ε)⁻¹ * (|g q.1| * |f q.2|) := by ring
  have hlhs : ∫ x : ℝ, hilbertReg ε f x * g x = ∫ x : ℝ, ∫ t : ℝ, K (x - t) * f t * g x := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only; unfold hilbertReg K
    rw [mul_assoc, ← integral_mul_right, ← integral_mul_left]
    refine integral_congr_ae (ae_of_all _ fun t => ?_); dsimp only; ring
  have hrhs : -∫ t : ℝ, f t * hilbertReg ε g t = ∫ t : ℝ, ∫ x : ℝ, K (x - t) * f t * g x := by
    rw [← integral_neg]; refine integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only; unfold hilbertReg K
    rw [← integral_mul_left, ← integral_mul_left, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun x => ?_); dsimp only
    rw [show (t - x) ^ 2 = (x - t) ^ 2 by ring]; ring
  rw [hlhs, hrhs, integral_integral_swap hprod_int]

/-- Uniform `L^p(ℝ)` bound for `hilbertReg ε` for ALL `1 < p < ∞` and all `ε > 0`. -/
theorem hilbertReg_lp_le {p : ℝ} (hp1 : 1 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ε : ℝ}, 0 < ε → ∀ {f : ℝ → ℝ}, Continuous f → HasCompactSupport f →
      Integrable (fun x : ℝ => |hilbertReg ε f x| ^ p) ∧
      ∫ x : ℝ, |hilbertReg ε f x| ^ p ≤ C * ∫ t : ℝ, |f t| ^ p := by
  by_cases hp2 : p ≤ 2
  · exact hilbertReg_lp_le_of_le_two hp1 hp2
  · push_neg at hp2
    let q : ℝ := p / (p - 1)
    have hpq : p.IsConjExponent q := by
      refine ⟨hp1, ?_⟩
      dsimp only [q]
      field_simp [show p - 1 ≠ 0 by linarith, show p ≠ 0 by linarith]
    have hq1 : 1 < q := hpq.symm.one_lt
    have hq2 : q ≤ 2 := by
      dsimp only [q]
      rw [div_le_iff₀ (by linarith)]
      linarith
    obtain ⟨Cq, hCq, hbound_q⟩ := hilbertReg_lp_le_of_le_two hq1 hq2
    refine ⟨Cq ^ (p / q), by positivity, fun {ε} hε {f} hf_cont hf_supp => ?_⟩
    have hhilb_cont : Continuous (hilbertReg ε f) := hilbertReg_continuous hε hf_cont hf_supp
    have hfp_int : Integrable (fun t : ℝ => |f t| ^ p) :=
      (hf_cont.abs.rpow_const (fun _ => Or.inr (by linarith))).integrable_of_hasCompactSupport
        (hf_supp.abs.comp_left (g := fun y : ℝ => y ^ p) (Real.zero_rpow (by linarith)))
    have hball_le : ∀ R : ℝ, 0 < R →
        ∫ x in Icc (-R) R, |hilbertReg ε f x| ^ p ≤ Cq ^ (p / q) * ∫ t : ℝ, |f t| ^ p := by
      intro R hR
      let χ : ℝ → ℝ := fun x => max 0 (min 1 (R + 1 - |x|))
      have hχ_cont : Continuous χ :=
        continuous_const.max (continuous_const.min (continuous_const.sub continuous_abs))
      have hχ_nn : ∀ x, 0 ≤ χ x := fun _ => le_max_left _ _
      have hχ_le1 : ∀ x, χ x ≤ 1 := fun x => max_le zero_le_one (min_le_left _ _)
      have hχ_one : ∀ x ∈ Icc (-R) R, χ x = 1 := fun x hx => by
        have habs : |x| ≤ R := abs_le.mpr hx
        simp [χ, min_eq_left (by linarith : 1 ≤ R + 1 - |x|)]
      have hχ_supp : HasCompactSupport χ := by
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(R + 1)) (b := R + 1)) ?_
        intro x hx
        by_contra hnot
        have habs : R + 1 < |x| := by
          rw [mem_Icc, not_and_or, not_le, not_le] at hnot
          rcases hnot with h | h
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        exact hx (by simp [χ, min_eq_right (by linarith : R + 1 - |x| ≤ 1),
          max_eq_left (by linarith : R + 1 - |x| ≤ 0)])
      let g : ℝ → ℝ := fun x => χ x * (|hilbertReg ε f x| ^ (p - 2) * hilbertReg ε f x)
      have hg_cont : Continuous g :=
        hχ_cont.mul ((hhilb_cont.abs.rpow_const (fun _ => Or.inr (by linarith))).mul hhilb_cont)
      have hg_supp : HasCompactSupport g := hχ_supp.mul_right
      have hfg_eq : ∀ x, hilbertReg ε f x * g x = χ x * |hilbertReg ε f x| ^ p := by
        intro x; dsimp only [g]
        have hsq : hilbertReg ε f x * hilbertReg ε f x = |hilbertReg ε f x| ^ (2 : ℝ) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs, sq]
        calc hilbertReg ε f x * (χ x * (|hilbertReg ε f x| ^ (p - 2) * hilbertReg ε f x))
            = χ x * (|hilbertReg ε f x| ^ (p - 2) * |hilbertReg ε f x| ^ (2 : ℝ)) := by rw [← hsq]; ring
          _ = χ x * |hilbertReg ε f x| ^ p := by
              by_cases h0 : hilbertReg ε f x = 0
              · simp [h0, Real.zero_rpow (by linarith : p ≠ 0), Real.zero_rpow (by linarith : p - 2 ≠ 0)]
              · rw [← Real.rpow_add (abs_pos.mpr h0), sub_add_cancel]
      have hg_q_le : ∀ x, |g x| ^ q ≤ χ x * |hilbertReg ε f x| ^ p := by
        intro x
        have hg_abs : |g x| = χ x * |hilbertReg ε f x| ^ (p - 1) := by
          dsimp only [g]; rw [abs_mul, abs_of_nonneg (hχ_nn x), abs_mul, abs_of_nonneg (rpow_nonneg (abs_nonneg _) _)]
          by_cases h0 : hilbertReg ε f x = 0
          · simp [h0, Real.zero_rpow (by linarith : p - 1 ≠ 0), Real.zero_rpow (by linarith : p - 2 ≠ 0)]
          · rw [← Real.rpow_add_one (abs_pos.mpr h0).ne']; congr 2; ring
        rw [hg_abs, Real.mul_rpow (hχ_nn x) (rpow_nonneg (abs_nonneg _) _), ← Real.rpow_mul (abs_nonneg _),
          show (p - 1) * q = p by dsimp only [q]; field_simp [show p - 1 ≠ 0 by linarith]]
        have hχq : χ x ^ q ≤ χ x := by
          by_cases h0 : χ x = 0
          · simp [h0, Real.zero_rpow (by linarith : q ≠ 0)]
          · simpa using Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne (hχ_nn x) (Ne.symm h0)) (hχ_le1 x) hq1.le
        exact mul_le_mul_of_nonneg_right hχq (rpow_nonneg (abs_nonneg _) _)
      obtain ⟨hHg_int, hHg_le⟩ := hbound_q hε hg_cont hg_supp
      set I : ℝ := ∫ x : ℝ, χ x * |hilbertReg ε f x| ^ p
      have hI_int : Integrable (fun x : ℝ => χ x * |hilbertReg ε f x| ^ p) :=
        (hχ_cont.mul (hhilb_cont.abs.rpow_const (fun _ => Or.inr (by linarith)))).integrable_of_hasCompactSupport hχ_supp.mul_right
      have hI_nn : 0 ≤ I := integral_nonneg fun x => mul_nonneg (hχ_nn x) (rpow_nonneg (abs_nonneg _) _)
      have hIcc_le : ∫ x in Icc (-R) R, |hilbertReg ε f x| ^ p ≤ I :=
        (setIntegral_congr_fun measurableSet_Icc fun x hx => by rw [hχ_one x hx, one_mul]).symm.trans_le
          (setIntegral_le_integral hI_int (ae_of_all _ fun x => mul_nonneg (hχ_nn x) (rpow_nonneg (abs_nonneg _) _)))
      have hg_q_int : Integrable (fun x : ℝ => |g x| ^ q) :=
        (hg_cont.abs.rpow_const (fun _ => Or.inr (by linarith))).integrable_of_hasCompactSupport
          (hg_supp.abs.comp_left (g := fun y : ℝ => y ^ q) (Real.zero_rpow (by linarith)))
      have hI_eq : I = -∫ t : ℝ, f t * hilbertReg ε g t := by
        rw [← hilbertReg_skew hε hf_cont hf_supp hg_cont hg_supp]
        exact integral_congr_ae (ae_of_all _ fun x => (hfg_eq x).symm)
      have hholder : I ≤ (∫ t : ℝ, |f t| ^ p) ^ (1 / p) * (∫ t : ℝ, |hilbertReg ε g t| ^ q) ^ (1 / q) := by
        set A := (∫ t : ℝ, |f t| ^ p) ^ (1 / p)
        set B := (∫ t : ℝ, |hilbertReg ε g t| ^ q) ^ (1 / q)
        have hI_abs : I ≤ ∫ t : ℝ, |f t| * |hilbertReg ε g t| := by
          calc I = |∫ t : ℝ, f t * hilbertReg ε g t| := by rw [← abs_of_nonneg hI_nn, hI_eq, abs_neg]
            _ ≤ ∫ t : ℝ, |f t| * |hilbertReg ε g t| := by
                simpa only [Real.norm_eq_abs, abs_mul] using norm_integral_le_integral_norm (fun t : ℝ => f t * hilbertReg ε g t)
        have hprod_int_fg : Integrable (fun t : ℝ => |f t| * |hilbertReg ε g t|) :=
          (hf_cont.abs.mul (hilbertReg_continuous hε hg_cont hg_supp).abs).integrable_of_hasCompactSupport hf_supp.abs.mul_right
        by_cases hA0 : ∫ t : ℝ, |f t| ^ p = 0
        · have hf0 : ∀ t, f t = 0 := fun t => by
            have := (integral_eq_zero_iff_of_nonneg (fun _ => rpow_nonneg (abs_nonneg _) _) hfp_int).mp hA0
            have hct : Continuous (fun t : ℝ => |f t| ^ p) := hf_cont.abs.rpow_const (fun _ => Or.inr (by linarith))
            have h0 := congrFun (hct.ae_eq_iff_eq volume continuous_const |>.mp this) t
            exact abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg _) (by linarith)).mp h0)
          exact hI_abs.trans (by simp [hf0]; exact mul_nonneg (rpow_nonneg (integral_nonneg fun _ => rpow_nonneg (abs_nonneg _) _) _) (rpow_nonneg (integral_nonneg fun _ => rpow_nonneg (abs_nonneg _) _) _))
        · by_cases hB0 : ∫ t : ℝ, |hilbertReg ε g t| ^ q = 0
          · have hHg0 : ∀ t, hilbertReg ε g t = 0 := fun t => by
              have := (integral_eq_zero_iff_of_nonneg (fun _ => rpow_nonneg (abs_nonneg _) _) hHg_int).mp hB0
              have hct : Continuous (fun t : ℝ => |hilbertReg ε g t| ^ q) :=
                (hilbertReg_continuous hε hg_cont hg_supp).abs.rpow_const (fun _ => Or.inr (by linarith))
              have h0 := congrFun (hct.ae_eq_iff_eq volume continuous_const |>.mp this) t
              exact abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg _) (by linarith)).mp h0)
            exact hI_abs.trans (by simp [hHg0]; exact mul_nonneg (rpow_nonneg (integral_nonneg fun _ => rpow_nonneg (abs_nonneg _) _) _) (rpow_nonneg (integral_nonneg fun _ => rpow_nonneg (abs_nonneg _) _) _))
          · have hA_pos : 0 < A := rpow_pos_of_pos (lt_of_le_of_ne (integral_nonneg fun _ => rpow_nonneg (abs_nonneg _) _) (Ne.symm hA0)) _
            have hB_pos : 0 < B := rpow_pos_of_pos (lt_of_le_of_ne (integral_nonneg fun _ => rpow_nonneg (abs_nonneg _) _) (Ne.symm hB0)) _
            have hAp : A ^ p = ∫ t : ℝ, |f t| ^ p := by
              rw [← Real.rpow_mul (integral_nonneg fun _ => rpow_nonneg (abs_nonneg _) _), one_div_mul_cancel (by linarith), Real.rpow_one]
            have hBq : B ^ q = ∫ t : ℝ, |hilbertReg ε g t| ^ q := by
              rw [← Real.rpow_mul (integral_nonneg fun _ => rpow_nonneg (abs_nonneg _) _), one_div_mul_cancel (by linarith), Real.rpow_one]
            have hyoung : ∀ t : ℝ, |f t| * |hilbertReg ε g t| / (A * B) ≤
                p⁻¹ * (|f t| ^ p / A ^ p) + q⁻¹ * (|hilbertReg ε g t| ^ q / B ^ q) := fun t => by
              have h1 := Real.geom_mean_le_arith_mean2_weighted (p₁ := |f t| ^ p / A ^ p) (p₂ := |hilbertReg ε g t| ^ q / B ^ q)
                (inv_nonneg.mpr (by linarith : 0 ≤ p)) (inv_nonneg.mpr (by linarith : 0 ≤ q))
                (div_nonneg (rpow_nonneg (abs_nonneg _) _) (rpow_nonneg hA_pos.le _)) (div_nonneg (rpow_nonneg (abs_nonneg _) _) (rpow_nonneg hB_pos.le _)) hpq.inv_add_inv_conj
              rw [Real.div_rpow (rpow_nonneg (abs_nonneg _) _) (rpow_nonneg hA_pos.le _),
                Real.div_rpow (rpow_nonneg (abs_nonneg _) _) (rpow_nonneg hB_pos.le _),
                ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul hA_pos.le, ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul hB_pos.le,
                mul_inv_cancel₀ (by linarith : p ≠ 0), mul_inv_cancel₀ (by linarith : q ≠ 0),
                Real.rpow_one, Real.rpow_one, Real.rpow_one, Real.rpow_one, div_mul_div_comm] at h1
              exact h1
            have hint_y := integral_mono (hprod_int_fg.div_const (A * B))
              (((hfp_int.div_const (A ^ p)).const_mul p⁻¹).add ((hHg_int.div_const (B ^ q)).const_mul q⁻¹)) hyoung
            simp only [Pi.add_apply] at hint_y
            rw [integral_div, integral_add ((hfp_int.div_const _).const_mul _) ((hHg_int.div_const _).const_mul _),
              integral_mul_left, integral_mul_left, integral_div, integral_div, hAp, hBq,
              div_self hA0, div_self hB0, mul_one, mul_one, hpq.inv_add_inv_conj, div_le_one (mul_pos hA_pos hB_pos)] at hint_y
            exact hI_abs.trans hint_y
      have hI_bound : I ≤ (∫ t : ℝ, |f t| ^ p) ^ (1 / p) * (Cq * I) ^ (1 / q) :=
        hholder.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow (integral_nonneg fun _ => rpow_nonneg (abs_nonneg _) _)
          (hHg_le.trans (mul_le_mul_of_nonneg_left (integral_mono hg_q_int hI_int hg_q_le) hCq.le)) (by positivity))
          (rpow_nonneg (integral_nonneg fun _ => rpow_nonneg (abs_nonneg _) _) _))
      have hI_final : I ≤ Cq ^ (p / q) * ∫ t : ℝ, |f t| ^ p := by
        by_cases hI0 : I = 0
        · rw [hI0]; exact mul_nonneg (by positivity) (integral_nonneg fun _ => rpow_nonneg (abs_nonneg _) _)
        · have hI_pos : 0 < I := lt_of_le_of_ne hI_nn (Ne.symm hI0)
          rw [Real.mul_rpow hCq.le hI_nn] at hI_bound
          have h1 : I ^ (1 / p) ≤ (∫ t : ℝ, |f t| ^ p) ^ (1 / p) * Cq ^ (1 / q) := by
            have hdiv : I / I ^ (1 / q) = I ^ (1 / p) := by
              rw [show (1 : ℝ) / p = 1 - 1 / q by have := hpq.inv_add_inv_conj; simp only [one_div]; linarith,
                Real.rpow_sub hI_pos, Real.rpow_one]
            rw [← hdiv, div_le_iff₀ (rpow_pos_of_pos hI_pos _)]; linarith
          have h2 := rpow_le_rpow (rpow_nonneg hI_nn _) h1 (by linarith : 0 ≤ p)
          rw [← Real.rpow_mul hI_nn, one_div_mul_cancel (by linarith : p ≠ 0), Real.rpow_one,
            Real.mul_rpow (rpow_nonneg (integral_nonneg fun _ => rpow_nonneg (abs_nonneg _) _) _) (by positivity),
            ← Real.rpow_mul (integral_nonneg fun _ => rpow_nonneg (abs_nonneg _) _),
            one_div_mul_cancel (by linarith : p ≠ 0), Real.rpow_one, ← Real.rpow_mul hCq.le, one_div_mul_eq_div, mul_comm] at h2
          exact h2
      exact hIcc_le.trans hI_final
    have hlint : ∫⁻ x : ℝ, ENNReal.ofReal (|hilbertReg ε f x| ^ p) ≤ ENNReal.ofReal (Cq ^ (p / q) * ∫ t : ℝ, |f t| ^ p) := by
      let S : ℕ → Set ℝ := fun n => Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)
      have hmono : Monotone S := fun m n hmn x hx => by
        dsimp only [S] at hx ⊢
        exact ⟨by linarith [hx.1, Nat.cast_le (α := ℝ).mpr hmn], by linarith [hx.2, Nat.cast_le (α := ℝ).mpr hmn]⟩
      have hsup : ∀ x : ℝ, ENNReal.ofReal (|hilbertReg ε f x| ^ p) =
          ⨆ n : ℕ, (S n).indicator (fun y => ENNReal.ofReal (|hilbertReg ε f y| ^ p)) x := by
        intro x; apply le_antisymm
        · obtain ⟨n, hn⟩ := exists_nat_gt |x|
          have hmem : x ∈ S n := ⟨by linarith [(abs_lt.mp hn).1], by linarith [(abs_lt.mp hn).2]⟩
          exact le_iSup_of_le n (by rw [Set.indicator_of_mem hmem])
        · exact iSup_le fun n => Set.indicator_le_self _ _ _
      rw [lintegral_congr hsup,
        lintegral_iSup (fun n => ((hhilb_cont.abs.rpow_const (fun _ => Or.inr (by linarith))).measurable.ennreal_ofReal).indicator measurableSet_Icc)
          (fun m n hmn x => Set.indicator_le_indicator_of_subset (hmono hmn) (fun _ => zero_le _) x)]
      refine iSup_le fun n => ?_
      rw [lintegral_indicator measurableSet_Icc]
      have hint_n : IntegrableOn (fun x => |hilbertReg ε f x| ^ p) (S n) :=
        (hhilb_cont.abs.rpow_const (fun _ => Or.inr (by linarith))).continuousOn.integrableOn_Icc
      rw [← ofReal_integral_eq_lintegral_ofReal hint_n (ae_of_all _ fun _ => rpow_nonneg (abs_nonneg _) _)]
      exact ENNReal.ofReal_le_ofReal (hball_le _ (by positivity))
    have hint_all : Integrable (fun x : ℝ => |hilbertReg ε f x| ^ p) :=
      ⟨(hhilb_cont.abs.rpow_const (fun _ => Or.inr (by linarith))).aestronglyMeasurable, by
        rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => rpow_nonneg (abs_nonneg _) _)]
        exact lt_of_le_of_lt hlint ENNReal.ofReal_lt_top⟩
    refine ⟨hint_all, ?_⟩
    rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (integral_nonneg fun _ => rpow_nonneg (abs_nonneg _) _)),
      ofReal_integral_eq_lintegral_ofReal hint_all (ae_of_all _ fun _ => rpow_nonneg (abs_nonneg _) _)]
    exact hlint

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange

end
