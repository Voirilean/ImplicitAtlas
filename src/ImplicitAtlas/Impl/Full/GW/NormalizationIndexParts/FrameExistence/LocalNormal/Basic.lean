import ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.FrameExistence.LocalNormal.Helpers

/-!
# Local Normal Form for Nondegenerate Isolated Zeros (`XT3_GW_REG_NORM_FRAMES_LOCAL_NORMAL`)

Proves `ImplicitAtlas.Full.GW.NodalIndex.FrameParts.LocalDiscNormalForm`.
-/

noncomputable section
open scoped ContDiff Topology
open ImplicitAtlas.Full.GW.NodalIndex.FrameParts
open ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.FrameExistence.LocalNormal

namespace ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.FrameExistence.LocalNormal.Basic

/-- Positive-index (`‖a‖ > ‖b‖`) case of `LocalDiscNormalForm`. -/
private lemma local_normal_pos {R r₂ c : ℝ} {f : ℂ → ℂ} {L : ℂ →L[ℝ] ℂ} {a b : ℂ}
    (hr₂_pos : 0 < r₂) (hr₂_lt : r₂ < R) (hc : 0 < c)
    (hf : ContDiffOn ℝ ∞ f (Metric.ball 0 R))
    (hf_ne : ∀ t ∈ Metric.ball 0 R, t ≠ 0 → f t ≠ 0)
    (hL_low : ∀ t, c * ‖t‖ ≤ ‖L t‖)
    (happrox : ∀ t, ‖t‖ < r₂ → ‖f t - L t‖ ≤ (c / 2) * ‖t‖)
    (hdecomp : ∀ t, L t = a * t + b * starRingEnd ℂ t)
    (hab : ‖b‖ < ‖a‖) :
    ∃ (k : ℤ) (r₁ r₂' : ℝ) (g : ℂ → ℂ),
      (k = 1 ∨ k = -1) ∧
      0 < r₁ ∧ r₁ < r₂' ∧ r₂' < R ∧
      ContDiffOn ℝ ∞ g (Metric.ball 0 R \ {0}) ∧
      (∀ t ∈ Metric.ball 0 R, r₂' ≤ ‖t‖ → g t = f t) ∧
      (∀ t ∈ Metric.ball 0 R, t ≠ 0 → g t ≠ 0) ∧
      (∀ t ∈ Metric.ball 0 r₁, t ≠ 0 → g t = t ^ k) := by
  let s₁ := radialCut (r₂ / 2) r₂
  let s₂ := radialCut (r₂ / 4) (r₂ / 2)
  let s₃ := radialCut (r₂ / 8) (r₂ / 4)
  let Ldef : ℂ → ℂ := fun t => unitPath a (s₃ t) * t + (s₂ t : ℂ) * b * starRingEnd ℂ t
  let g : ℂ → ℂ := fun t => ((1 - s₁ t : ℝ) : ℂ) * Ldef t + (s₁ t : ℂ) * f t
  have ha_ne : a ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg b) hab)
  refine ⟨1, r₂ / 8, r₂, g, Or.inl rfl, by linarith, by linarith, hr₂_lt, ?_, ?_, ?_, ?_⟩
  · have hs₁ : ContDiff ℝ ∞ s₁ := contDiff_radialCut _ _
    have hs₂ : ContDiff ℝ ∞ s₂ := contDiff_radialCut _ _
    have hs₃ : ContDiff ℝ ∞ s₃ := contDiff_radialCut _ _
    have hLdef : ContDiff ℝ ∞ Ldef :=
      ((contDiff_unitPath a).comp hs₃ |>.mul contDiff_id).add
        (((Complex.ofRealCLM.contDiff.comp hs₂).mul contDiff_const).mul Complex.conjCLE.contDiff)
    have hg_ball : ContDiffOn ℝ ∞ g (Metric.ball 0 R) :=
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub hs₁)).mul hLdef).contDiffOn.add
        ((Complex.ofRealCLM.contDiff.comp hs₁).contDiffOn.mul hf)
    exact hg_ball.mono Set.diff_subset
  · intro t _ ht
    have h1 : s₁ t = 1 := radialCut_eq_one (by linarith) (by linarith) ht
    simp [g, h1]
  · intro t htR ht0
    have hnt_pos : 0 < ‖t‖ := norm_pos_iff.mpr ht0
    by_cases h1 : r₂ ≤ ‖t‖
    · have hs : s₁ t = 1 := radialCut_eq_one (by linarith) (by linarith) h1
      simpa [g, hs] using hf_ne t htR ht0
    · push_neg at h1
      by_cases h2 : r₂ / 2 ≤ ‖t‖
      · have hs₂ : s₂ t = 1 := radialCut_eq_one (by linarith) (by linarith) h2
        have hs₃ : s₃ t = 1 := radialCut_eq_one (by linarith) (by linarith) (by linarith)
        have hLd : Ldef t = L t := by simp [Ldef, hs₂, hs₃, unitPath_one, hdecomp]
        have hgt : g t = L t + (s₁ t : ℂ) * (f t - L t) := by
          simp only [g, hLd, Complex.ofReal_sub, Complex.ofReal_one]; ring
        have hlow : (c / 2) * ‖t‖ ≤ ‖g t‖ := by
          rw [hgt]
          have htri := norm_sub_norm_le (L t) (-((s₁ t : ℂ) * (f t - L t)))
          rw [sub_neg_eq_add, norm_neg, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (radialCut_nonneg _ _ t)] at htri
          have hprod : s₁ t * ‖f t - L t‖ ≤ (c / 2) * ‖t‖ := by
            calc s₁ t * ‖f t - L t‖ ≤ 1 * ((c / 2) * ‖t‖) :=
                  mul_le_mul (radialCut_le_one _ _ t) (happrox t h1) (norm_nonneg _) zero_le_one
              _ = (c / 2) * ‖t‖ := one_mul _
          linarith [hL_low t]
        exact norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hlow)
      · push_neg at h2
        have hs₁ : s₁ t = 0 := radialCut_eq_zero (by linarith) (by linarith) h2.le
        by_cases h3 : r₂ / 4 ≤ ‖t‖
        · have hs₃ : s₃ t = 1 := radialCut_eq_one (by linarith) (by linarith) h3
          have hgt : g t = a * t + (s₂ t : ℂ) * b * starRingEnd ℂ t := by
            simp [g, Ldef, hs₁, hs₃, unitPath_one]
          have hlow : (‖a‖ - ‖b‖) * ‖t‖ ≤ ‖g t‖ := by
            rw [hgt]
            have htri := norm_sub_norm_le (a * t) (-((s₂ t : ℂ) * b * starRingEnd ℂ t))
            rw [sub_neg_eq_add, norm_neg, norm_mul, norm_mul, norm_mul,
                Complex.norm_real, Real.norm_of_nonneg (radialCut_nonneg _ _ t),
                RCLike.norm_conj] at htri
            have hle : radialCut (r₂ / 4) (r₂ / 2) t * ‖b‖ * ‖t‖ ≤ ‖b‖ * ‖t‖ := by
              have h1' : radialCut (r₂ / 4) (r₂ / 2) t ≤ 1 := radialCut_le_one _ _ t
              have h2' : 0 ≤ ‖b‖ * ‖t‖ := mul_nonneg (norm_nonneg b) hnt_pos.le
              nlinarith
            linarith
          exact norm_pos_iff.mp (lt_of_lt_of_le (mul_pos (sub_pos.mpr hab) hnt_pos) hlow)
        · push_neg at h3
          have hs₂ : s₂ t = 0 := radialCut_eq_zero (by linarith) (by linarith) h3.le
          have hgt : g t = unitPath a (s₃ t) * t := by simp [g, Ldef, hs₁, hs₂]
          rw [hgt]
          exact mul_ne_zero
            (unitPath_ne_zero ha_ne (radialCut_nonneg _ _ t) (radialCut_le_one _ _ t)) ht0
  · intro t ht _
    rw [Metric.mem_ball, dist_zero_right] at ht
    have hs₁ : s₁ t = 0 := radialCut_eq_zero (by linarith) (by linarith) (by linarith)
    have hs₂ : s₂ t = 0 := radialCut_eq_zero (by linarith) (by linarith) (by linarith)
    have hs₃ : s₃ t = 0 := radialCut_eq_zero (by linarith) (by linarith) ht.le
    simp [g, Ldef, hs₁, hs₂, hs₃, unitPath_zero]

/-- Negative-index (`‖a‖ < ‖b‖`) case of `LocalDiscNormalForm`. -/
private lemma local_normal_neg {R r₂ c : ℝ} {f : ℂ → ℂ} {L : ℂ →L[ℝ] ℂ} {a b : ℂ}
    (hr₂_pos : 0 < r₂) (hr₂_lt : r₂ < R) (hc : 0 < c)
    (hf : ContDiffOn ℝ ∞ f (Metric.ball 0 R))
    (hf_ne : ∀ t ∈ Metric.ball 0 R, t ≠ 0 → f t ≠ 0)
    (hL_low : ∀ t, c * ‖t‖ ≤ ‖L t‖)
    (happrox : ∀ t, ‖t‖ < r₂ → ‖f t - L t‖ ≤ (c / 2) * ‖t‖)
    (hdecomp : ∀ t, L t = a * t + b * starRingEnd ℂ t)
    (hab : ‖a‖ < ‖b‖) :
    ∃ (k : ℤ) (r₁ r₂' : ℝ) (g : ℂ → ℂ),
      (k = 1 ∨ k = -1) ∧
      0 < r₁ ∧ r₁ < r₂' ∧ r₂' < R ∧
      ContDiffOn ℝ ∞ g (Metric.ball 0 R \ {0}) ∧
      (∀ t ∈ Metric.ball 0 R, r₂' ≤ ‖t‖ → g t = f t) ∧
      (∀ t ∈ Metric.ball 0 R, t ≠ 0 → g t ≠ 0) ∧
      (∀ t ∈ Metric.ball 0 r₁, t ≠ 0 → g t = t ^ k) := by
  let s₁ := radialCut (r₂ / 2) r₂
  let s₂ := radialCut (r₂ / 4) (r₂ / 2)
  let s₃ := radialCut (r₂ / 8) (r₂ / 4)
  let s₄ := radialCut (r₂ / 16) (r₂ / 8)
  let ρ : ℂ → ℝ := fun t => (1 - s₄ t) * (Complex.normSq t)⁻¹ + s₄ t
  let Ldef : ℂ → ℂ := fun t =>
    (s₂ t : ℂ) * a * t + unitPath b (s₃ t) * ((ρ t : ℂ) * starRingEnd ℂ t)
  let g : ℂ → ℂ := fun t => ((1 - s₁ t : ℝ) : ℂ) * Ldef t + (s₁ t : ℂ) * f t
  have hb_ne : b ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg a) hab)
  refine ⟨-1, r₂ / 16, r₂, g, Or.inr rfl, by linarith, by linarith, hr₂_lt, ?_, ?_, ?_, ?_⟩
  · have hs₁ : ContDiff ℝ ∞ s₁ := contDiff_radialCut _ _
    have hs₂ : ContDiff ℝ ∞ s₂ := contDiff_radialCut _ _
    have hs₃ : ContDiff ℝ ∞ s₃ := contDiff_radialCut _ _
    have hs₄ : ContDiff ℝ ∞ s₄ := contDiff_radialCut _ _
    have hinv : ContDiffOn ℝ ∞ (fun t : ℂ => (Complex.normSq t)⁻¹) (Metric.ball 0 R \ {0}) :=
      contDiff_normSq.contDiffOn.inv fun t ht =>
        (Complex.normSq_pos.mpr (Set.mem_diff_singleton.mp ht).2).ne'
    have hρ : ContDiffOn ℝ ∞ ρ (Metric.ball 0 R \ {0}) :=
      ((contDiff_const.sub hs₄).contDiffOn.mul hinv).add hs₄.contDiffOn
    have hLdef : ContDiffOn ℝ ∞ Ldef (Metric.ball 0 R \ {0}) :=
      (((Complex.ofRealCLM.contDiff.comp hs₂).mul contDiff_const).mul contDiff_id).contDiffOn.add
        (((contDiff_unitPath b).comp hs₃).contDiffOn.mul
          ((Complex.ofRealCLM.contDiff.comp_contDiffOn hρ).mul Complex.conjCLE.contDiff.contDiffOn))
    exact (((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub hs₁)).contDiffOn.mul hLdef).add
      ((Complex.ofRealCLM.contDiff.comp hs₁).contDiffOn.mul (hf.mono Set.diff_subset)))
  · intro t _ ht
    have h1 : s₁ t = 1 := radialCut_eq_one (by linarith) (by linarith) ht
    simp [g, h1]
  · intro t htR ht0
    have hnt_pos : 0 < ‖t‖ := norm_pos_iff.mpr ht0
    by_cases h1 : r₂ ≤ ‖t‖
    · have hs : s₁ t = 1 := radialCut_eq_one (by linarith) (by linarith) h1
      simpa [g, hs] using hf_ne t htR ht0
    · push_neg at h1
      by_cases h2 : r₂ / 2 ≤ ‖t‖
      · have hs₂ : s₂ t = 1 := radialCut_eq_one (by linarith) (by linarith) h2
        have hs₃ : s₃ t = 1 := radialCut_eq_one (by linarith) (by linarith) (by linarith)
        have hs₄ : s₄ t = 1 := radialCut_eq_one (by linarith) (by linarith) (by linarith)
        have hLd : Ldef t = L t := by simp [Ldef, ρ, hs₂, hs₃, hs₄, unitPath_one, hdecomp]
        have hgt : g t = L t + (s₁ t : ℂ) * (f t - L t) := by
          simp only [g, hLd, Complex.ofReal_sub, Complex.ofReal_one]; ring
        have hlow : (c / 2) * ‖t‖ ≤ ‖g t‖ := by
          rw [hgt]
          have htri := norm_sub_norm_le (L t) (-((s₁ t : ℂ) * (f t - L t)))
          rw [sub_neg_eq_add, norm_neg, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (radialCut_nonneg _ _ t)] at htri
          have hprod : s₁ t * ‖f t - L t‖ ≤ (c / 2) * ‖t‖ := by
            calc s₁ t * ‖f t - L t‖ ≤ 1 * ((c / 2) * ‖t‖) :=
                  mul_le_mul (radialCut_le_one _ _ t) (happrox t h1) (norm_nonneg _) zero_le_one
              _ = (c / 2) * ‖t‖ := one_mul _
          linarith [hL_low t]
        exact norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hlow)
      · push_neg at h2
        have hs₁ : s₁ t = 0 := radialCut_eq_zero (by linarith) (by linarith) h2.le
        by_cases h3 : r₂ / 4 ≤ ‖t‖
        · have hs₃ : s₃ t = 1 := radialCut_eq_one (by linarith) (by linarith) h3
          have hs₄ : s₄ t = 1 := radialCut_eq_one (by linarith) (by linarith) (by linarith)
          have hgt : g t = b * starRingEnd ℂ t + (s₂ t : ℂ) * a * t := by
            simp only [g, Ldef, ρ, hs₁, hs₃, hs₄, unitPath_one, sub_self, zero_mul, zero_add,
              Complex.ofReal_one, one_mul, Complex.ofReal_zero, add_zero, sub_zero]
            ring
          have hlow : (‖b‖ - ‖a‖) * ‖t‖ ≤ ‖g t‖ := by
            rw [hgt]
            have htri := norm_sub_norm_le (b * starRingEnd ℂ t) (-((s₂ t : ℂ) * a * t))
            rw [sub_neg_eq_add, norm_neg, norm_mul, norm_mul, norm_mul,
                Complex.norm_real, Real.norm_of_nonneg (radialCut_nonneg _ _ t),
                RCLike.norm_conj] at htri
            have hle : radialCut (r₂ / 4) (r₂ / 2) t * ‖a‖ * ‖t‖ ≤ ‖a‖ * ‖t‖ := by
              have h1' : radialCut (r₂ / 4) (r₂ / 2) t ≤ 1 := radialCut_le_one _ _ t
              have h2' : 0 ≤ ‖a‖ * ‖t‖ := mul_nonneg (norm_nonneg a) hnt_pos.le
              nlinarith
            linarith
          exact norm_pos_iff.mp (lt_of_lt_of_le (mul_pos (sub_pos.mpr hab) hnt_pos) hlow)
        · push_neg at h3
          have hs₂ : s₂ t = 0 := radialCut_eq_zero (by linarith) (by linarith) h3.le
          have hgt : g t = unitPath b (s₃ t) * ((ρ t : ℂ) * starRingEnd ℂ t) := by
            simp [g, Ldef, hs₁, hs₂]
          rw [hgt]
          have hρ_pos : 0 < ρ t := by
            dsimp only [ρ]
            have hnsq : 0 < (Complex.normSq t)⁻¹ := inv_pos.mpr (Complex.normSq_pos.mpr ht0)
            have hs40 : 0 ≤ s₄ t := radialCut_nonneg _ _ t
            have hs41 : s₄ t ≤ 1 := radialCut_le_one _ _ t
            by_cases hs4z : s₄ t = 0
            · simp [hs4z, hnsq]
            · have hs4p : 0 < s₄ t := lt_of_le_of_ne hs40 (Ne.symm hs4z)
              nlinarith
          refine mul_ne_zero
            (unitPath_ne_zero hb_ne (radialCut_nonneg _ _ t) (radialCut_le_one _ _ t))
            (mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ_pos.ne') (by simpa using ht0))
  · intro t ht _
    rw [Metric.mem_ball, dist_zero_right] at ht
    have hs₁ : s₁ t = 0 := radialCut_eq_zero (by linarith) (by linarith) (by linarith)
    have hs₂ : s₂ t = 0 := radialCut_eq_zero (by linarith) (by linarith) (by linarith)
    have hs₃ : s₃ t = 0 := radialCut_eq_zero (by linarith) (by linarith) (by linarith)
    have hs₄ : s₄ t = 0 := radialCut_eq_zero (by linarith) (by linarith) ht.le
    simp only [g, Ldef, ρ, hs₁, hs₂, hs₃, hs₄, unitPath_zero, sub_zero, one_mul, add_zero,
      Complex.ofReal_zero, zero_mul, zero_add, Complex.ofReal_one, zpow_neg_one]
    rw [Complex.inv_def, mul_comm]

/-- Main theorem proving `LocalDiscNormalForm`. -/
theorem proved : LocalDiscNormalForm := by
  intro R hR f hf hf0 hf_ne hL
  set L : ℂ →L[ℝ] ℂ := fderiv ℝ f 0
  obtain ⟨c, hc, hL_low⟩ := exists_lower_bound hL
  have h0 : (0 : ℂ) ∈ Metric.ball 0 R := Metric.mem_ball_self hR
  have hdiff : DifferentiableAt ℝ f 0 :=
    (hf.differentiableOn (by simp)).differentiableAt (Metric.isOpen_ball.mem_nhds h0)
  have hbound := hdiff.hasFDerivAt.isLittleO.bound (show (0 : ℝ) < c / 2 by positivity)
  rw [Metric.eventually_nhds_iff] at hbound
  obtain ⟨δ, hδ, hδ_bound⟩ := hbound
  let r₂ : ℝ := min (δ / 2) (R / 2)
  have hr₂_pos : 0 < r₂ := lt_min (by positivity) (by positivity)
  have hr₂_lt_R : r₂ < R := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hr₂_lt_δ : r₂ < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have happrox : ∀ t : ℂ, ‖t‖ < r₂ → ‖f t - L t‖ ≤ (c / 2) * ‖t‖ := by
    intro t ht
    have := hδ_bound (y := t) (by rw [dist_zero_right]; linarith)
    simpa [hf0, L] using this
  obtain ⟨a, b, hdecomp⟩ := realLinear_decomp L
  have hne : ‖a‖ ≠ ‖b‖ := norm_ne_of_injective hL.1 hdecomp
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact local_normal_neg hr₂_pos hr₂_lt_R hc hf hf_ne hL_low happrox hdecomp hlt
  · exact local_normal_pos hr₂_pos hr₂_lt_R hc hf hf_ne hL_low happrox hdecomp hgt

end ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.FrameExistence.LocalNormal.Basic
end
