import Mathlib

/-!
# 2D Product Friedrichs Mollifier Kernel and Basic Properties

Constructs a 1D smooth compactly supported bump kernel `ker1D`, its 2D rescaled product
`ker2D δ (x, y) = ker1DScale δ x * ker1DScale δ y`, and the mollification operator
`mollify δ f`. Provides support bounds, differentiation under the integral sign in the
kernel representation, and uniform convergence `mollify δ h → h` as `δ → 0+`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.UniqueContinuation

open MeasureTheory Set Metric Filter Topology

/-! ### Compact-support helpers -/

theorem exists_bound_of_compactSupport {α β : Type*} [TopologicalSpace α] [NormedAddCommGroup β]
    {f : α → β} (hf_cont : Continuous f) (hf_supp : HasCompactSupport f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖f x‖ ≤ B := by
  obtain ⟨B, hB⟩ := hf_supp.isCompact.exists_bound_of_continuousOn hf_cont.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ tsupport f
  · exact (hB x hx).trans (le_max_left _ _)
  · rw [image_eq_zero_of_nmem_tsupport hx, norm_zero]; exact le_max_right _ _

theorem uniformContinuous_of_compactSupport {f : ℝ × ℝ → ℂ}
    (hf_cont : Continuous f) (hf_supp : HasCompactSupport f) : UniformContinuous f := by
  obtain ⟨M, hM⟩ := hf_supp.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ)
  let R : ℝ := max M 0 + 1
  have hf_zero : ∀ p, R - 1 < ‖p‖ → f p = 0 := fun p hp => by
    by_contra hne
    have hmem := hM (subset_tsupport f hne)
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    dsimp only [R] at hp; linarith [le_max_left M 0]
  have huc_ball : UniformContinuousOn f (closedBall (0 : ℝ × ℝ) R) :=
    (isCompact_closedBall (0 : ℝ × ℝ) R).uniformContinuousOn_of_continuous hf_cont.continuousOn
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuousOn_iff.1 huc_ball ε hε
  refine ⟨min δ₀ 1, lt_min hδ₀_pos one_pos, fun p q hpq => ?_⟩
  have hlt1 : dist p q < 1 := hpq.trans_le (min_le_right _ _)
  have hltδ : dist p q < δ₀ := hpq.trans_le (min_le_left _ _)
  by_cases hp : ‖p‖ ≤ R
  · by_cases hq : ‖q‖ ≤ R
    · exact hδ₀ p (by simpa [Metric.mem_closedBall, dist_zero_right] using hp)
        q (by simpa [Metric.mem_closedBall, dist_zero_right] using hq) hltδ
    · push_neg at hq
      have hp' : R - 1 < ‖p‖ := by
        have := abs_norm_sub_norm_le p q
        rw [dist_eq_norm] at hlt1; linarith [(abs_le.1 this).1, (abs_le.1 this).2]
      rw [hf_zero p hp', hf_zero q (by linarith), dist_self]; exact hε
  · push_neg at hp
    have hq' : R - 1 < ‖q‖ := by
      have := abs_norm_sub_norm_le p q
      rw [dist_eq_norm] at hlt1; linarith [(abs_le.1 this).1, (abs_le.1 this).2]
    rw [hf_zero p (by linarith), hf_zero q hq', dist_self]; exact hε

/-! ### 1D bump kernel and 2D product mollifier -/

def bump1D : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
def ker1D (t : ℝ) : ℝ := bump1D.normed volume t
def ker1D' (t : ℝ) : ℝ := deriv ker1D t

theorem ker1D_contDiff (n : ℕ) : ContDiff ℝ n ker1D := bump1D.contDiff_normed
theorem ker1D_nonneg (t : ℝ) : 0 ≤ ker1D t := bump1D.nonneg_normed t
theorem ker1D_integral : ∫ t : ℝ, ker1D t = 1 := bump1D.integral_normed
theorem ker1D_compactSupport : HasCompactSupport ker1D := bump1D.hasCompactSupport_normed

theorem ker1D_eq_zero_of_abs_ge_one {t : ℝ} (ht : 1 ≤ |t|) : ker1D t = 0 := by
  dsimp only [ker1D, ContDiffBump.normed]
  have h0 : bump1D t = 0 := bump1D.zero_of_le_dist (by simpa [bump1D, Real.dist_eq] using ht)
  simp [h0]

theorem ker1D_hasDerivAt (t : ℝ) : HasDerivAt ker1D (ker1D' t) t :=
  ((ker1D_contDiff 1).differentiable le_rfl t).hasDerivAt

theorem ker1D'_continuous : Continuous ker1D' :=
  (ker1D_contDiff 2).continuous_deriv (by norm_num)

theorem ker1D'_compactSupport : HasCompactSupport ker1D' :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun t ht => by
    by_contra hnot
    have hgt : 1 < |t| := by
      rw [mem_Icc] at hnot; push_neg at hnot
      by_cases h1 : -1 ≤ t
      · rw [abs_of_nonneg (by linarith [hnot h1])]; exact hnot h1
      · push_neg at h1; rw [abs_of_neg (by linarith)]; linarith
    have hopen : IsOpen {s : ℝ | 1 < |s|} := isOpen_lt continuous_const continuous_abs
    have hev : ker1D =ᶠ[𝓝 t] 0 :=
      Filter.eventually_of_mem (hopen.mem_nhds hgt) fun s hs => ker1D_eq_zero_of_abs_ge_one hs.le
    exact ht ((ker1D_hasDerivAt t).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev))

theorem ker1D_bounded : ∃ B : ℝ, 0 ≤ B ∧ (∀ t, |ker1D t| ≤ B) ∧ (∀ t, |ker1D' t| ≤ B) := by
  obtain ⟨B₁, hB₁_nn, hB₁⟩ := exists_bound_of_compactSupport (ker1D_contDiff 0).continuous ker1D_compactSupport
  obtain ⟨B₂, _, hB₂⟩ := exists_bound_of_compactSupport ker1D'_continuous ker1D'_compactSupport
  refine ⟨max B₁ B₂, le_trans hB₁_nn (le_max_left _ _), fun t => ?_, fun t => ?_⟩
  · have h1 := hB₁ t; rw [Real.norm_eq_abs] at h1; exact h1.trans (le_max_left _ _)
  · have h2 := hB₂ t; rw [Real.norm_eq_abs] at h2; exact h2.trans (le_max_right _ _)

def ker1DScale (δ t : ℝ) : ℝ := δ⁻¹ * ker1D (δ⁻¹ * t)
def ker1DScale' (δ t : ℝ) : ℝ := δ⁻¹ ^ 2 * ker1D' (δ⁻¹ * t)
def ker2D (δ : ℝ) (p : ℝ × ℝ) : ℝ := ker1DScale δ p.1 * ker1DScale δ p.2
def mollify (δ : ℝ) (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  ∫ q : ℝ × ℝ, (ker1DScale δ (p.1 - q.1) * ker1DScale δ (p.2 - q.2)) • f q

theorem ker1DScale_continuous (δ : ℝ) : Continuous (ker1DScale δ) :=
  continuous_const.mul ((ker1D_contDiff 0).continuous.comp (continuous_const.mul continuous_id))

theorem ker1DScale'_continuous (δ : ℝ) : Continuous (ker1DScale' δ) :=
  continuous_const.mul (ker1D'_continuous.comp (continuous_const.mul continuous_id))

theorem ker1DScale_nonneg {δ : ℝ} (hδ : 0 < δ) (t : ℝ) : 0 ≤ ker1DScale δ t :=
  mul_nonneg (inv_nonneg.2 hδ.le) (ker1D_nonneg _)

theorem ker1DScale_hasDerivAt (δ t : ℝ) :
    HasDerivAt (ker1DScale δ) (ker1DScale' δ t) t := by
  have h1 := (ker1D_hasDerivAt (δ⁻¹ * t)).comp t ((hasDerivAt_id t).const_mul δ⁻¹)
  convert h1.const_mul δ⁻¹ using 1; dsimp only [ker1DScale']; ring

theorem ker1DScale_eq_zero {δ t : ℝ} (hδ : 0 < δ) (ht : δ ≤ |t|) : ker1DScale δ t = 0 := by
  dsimp only [ker1DScale]
  have h1 : 1 ≤ |δ⁻¹ * t| := by
    rw [abs_mul, abs_of_pos (inv_pos.2 hδ), inv_mul_eq_div, one_le_div hδ]; exact ht
  rw [ker1D_eq_zero_of_abs_ge_one h1, mul_zero]

theorem ker1DScale_integral {δ : ℝ} (hδ : 0 < δ) : ∫ t : ℝ, ker1DScale δ t = 1 := by
  dsimp only [ker1DScale]
  rw [integral_mul_left, Measure.integral_comp_mul_left (g := ker1D) (a := δ⁻¹),
    ker1D_integral, inv_inv, abs_of_pos hδ, smul_eq_mul, mul_one, inv_mul_cancel₀ hδ.ne']

theorem ker2D_continuous (δ : ℝ) : Continuous (ker2D δ) :=
  ((ker1DScale_continuous δ).comp continuous_fst).mul ((ker1DScale_continuous δ).comp continuous_snd)

theorem ker2D_nonneg {δ : ℝ} (hδ : 0 < δ) (p : ℝ × ℝ) : 0 ≤ ker2D δ p :=
  mul_nonneg (ker1DScale_nonneg hδ p.1) (ker1DScale_nonneg hδ p.2)

theorem ker2D_integral {δ : ℝ} (hδ : 0 < δ) : ∫ p : ℝ × ℝ, ker2D δ p = 1 := by
  dsimp only [ker2D]
  rw [Measure.volume_eq_prod, MeasureTheory.integral_prod_mul, ker1DScale_integral hδ, mul_one]

theorem ker2D_eq_zero_of_norm_ge {δ : ℝ} (hδ : 0 < δ) {p : ℝ × ℝ} (hp : δ ≤ ‖p‖) :
    ker2D δ p = 0 := by
  dsimp only [ker2D]
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hp
  rcases le_max_iff.1 hp with h1 | h2
  · rw [ker1DScale_eq_zero hδ h1, zero_mul]
  · rw [ker1DScale_eq_zero hδ h2, mul_zero]

theorem ker2D_compactSupport {δ : ℝ} (hδ : 0 < δ) : HasCompactSupport (ker2D δ) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ × ℝ) δ) fun q hq => by
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt; push_neg at hgt; exact hq (ker2D_eq_zero_of_norm_ge hδ hgt.le)

theorem ker2D_integrable {δ : ℝ} (hδ : 0 < δ) : Integrable (ker2D δ) volume :=
  (ker2D_continuous δ).integrable_of_hasCompactSupport (ker2D_compactSupport hδ)

theorem mollify_eq_translated {δ : ℝ} (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    mollify δ f p = ∫ q : ℝ × ℝ, ker2D δ q • f (p - q) := by
  dsimp only [mollify, ker2D]
  have h := MeasureTheory.integral_sub_left_eq_self
    (fun q : ℝ × ℝ => (ker1DScale δ q.1 * ker1DScale δ q.2) • f (p - q)) volume p
  simpa [sub_sub_cancel] using h

theorem mollify_support_subset {δ M : ℝ} (hδ : 0 < δ) {f : ℝ × ℝ → ℂ}
    (hf : ∀ q, M < ‖q‖ → f q = 0) {p : ℝ × ℝ} (hp : M + δ < ‖p‖) :
    mollify δ f p = 0 := by
  rw [mollify_eq_translated]
  refine MeasureTheory.integral_eq_zero_of_ae (Filter.Eventually.of_forall fun q => ?_)
  dsimp only [Pi.zero_apply]
  by_cases hq : δ ≤ ‖q‖
  · rw [ker2D_eq_zero_of_norm_ge hδ hq, zero_smul]
  · push_neg at hq
    rw [hf (p - q) (by have := norm_sub_norm_le p q; linarith), smul_zero]

theorem mollify_hasCompactSupport {δ : ℝ} (hδ : 0 < δ) {f : ℝ × ℝ → ℂ}
    (hf_supp : HasCompactSupport f) : HasCompactSupport (mollify δ f) := by
  obtain ⟨M, hM⟩ := hf_supp.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ)
  have hf_zero : ∀ q, M < ‖q‖ → f q = 0 := fun q hq => by
    by_contra hne
    have hmem := hM (subset_tsupport f hne)
    rw [Metric.mem_closedBall, dist_zero_right] at hmem; linarith
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : ℝ × ℝ) (M + δ)) fun p hp => ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt; push_neg at hgt
  exact hp (mollify_support_subset hδ hf_zero hgt)

theorem mollify_uniform_bound {h : ℝ × ℝ → ℂ} (hh_cont : Continuous h)
    (hh_supp : HasCompactSupport h) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ → ∀ p : ℝ × ℝ, ‖mollify δ h p - h p‖ ≤ ε := by
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuous_iff.1
    (uniformContinuous_of_compactSupport hh_cont hh_supp) ε hε
  refine ⟨δ₀, hδ₀_pos, fun δ hδ_pos hδ_lt p => ?_⟩
  rw [mollify_eq_translated]
  have hi1 : Integrable (fun q : ℝ × ℝ => ker2D δ q • h (p - q)) volume :=
    ((ker2D_continuous δ).smul (hh_cont.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (ker2D_compactSupport hδ_pos).smul_right
  have hi2 : Integrable (fun q : ℝ × ℝ => ker2D δ q • h p) volume :=
    (ker2D_integrable hδ_pos).smul_const (h p)
  have hsub : (∫ q : ℝ × ℝ, ker2D δ q • h (p - q)) - h p =
      ∫ q : ℝ × ℝ, ker2D δ q • (h (p - q) - h p) := by
    have hconst : ∫ q : ℝ × ℝ, ker2D δ q • h p = h p := by
      rw [integral_smul_const, ker2D_integral hδ_pos, one_smul]
    calc (∫ q : ℝ × ℝ, ker2D δ q • h (p - q)) - h p
        = (∫ q : ℝ × ℝ, ker2D δ q • h (p - q)) - (∫ q : ℝ × ℝ, ker2D δ q • h p) := by rw [hconst]
      _ = ∫ q : ℝ × ℝ, (ker2D δ q • h (p - q) - ker2D δ q • h p) := (MeasureTheory.integral_sub hi1 hi2).symm
      _ = ∫ q : ℝ × ℝ, ker2D δ q • (h (p - q) - h p) :=
          MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun q => (smul_sub _ _ _).symm)
  rw [hsub]
  calc ‖∫ q : ℝ × ℝ, ker2D δ q • (h (p - q) - h p)‖
      ≤ ∫ q : ℝ × ℝ, ‖ker2D δ q • (h (p - q) - h p)‖ := MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ q : ℝ × ℝ, ker2D δ q * ε := by
        refine MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          ((ker2D_integrable hδ_pos).mul_const ε) (Filter.Eventually.of_forall fun q => ?_)
        dsimp only
        rw [norm_smul, Real.norm_of_nonneg (ker2D_nonneg hδ_pos q)]
        by_cases hq : δ ≤ ‖q‖
        · rw [ker2D_eq_zero_of_norm_ge hδ_pos hq, zero_mul, zero_mul]
        · push_neg at hq
          have hdist : dist (p - q) p < δ₀ := by
            rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hq.trans hδ_lt
          exact mul_le_mul_of_nonneg_left (hδ₀ hdist).le (ker2D_nonneg hδ_pos q)
    _ = ε := by rw [MeasureTheory.integral_mul_right, ker2D_integral hδ_pos, one_mul]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.UniqueContinuation
