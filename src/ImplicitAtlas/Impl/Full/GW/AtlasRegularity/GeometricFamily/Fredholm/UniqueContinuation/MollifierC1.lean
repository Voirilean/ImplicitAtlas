import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.UniqueContinuation.SmoothCarleman
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.UniqueContinuation.MollifierKernel

/-!
# `C¹` Carleman Estimate via 2D Product Friedrichs Mollification

Proves that `mollify δ f` satisfies `HasMixedPartials` with `∂_x f_δ = mollify δ f_x`
and `∂_y f_δ = mollify δ f_y`, then passes to the limit `δ → 0+` in `carleman_smooth`
to obtain `carleman_c1` for any compactly supported `C¹` function `f : ℝ × ℝ → ℂ`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.UniqueContinuation

open MeasureTheory Set Metric Filter Topology

private theorem hasDerivAt_prodKer_x {k₁ k₁' k₂ : ℝ → ℝ} {f : ℝ × ℝ → ℂ}
    (hk₁ : ∀ t, HasDerivAt k₁ (k₁' t) t) (hk₁_cont : Continuous k₁) (hk₁'_cont : Continuous k₁')
    (hk₂_cont : Continuous k₂) (hbound : ∃ C : ℝ, ∀ t, |k₁' t| ≤ C)
    (hf_cont : Continuous f) (hf_supp : HasCompactSupport f) (x y : ℝ) :
    HasDerivAt (fun s => ∫ q : ℝ × ℝ, (k₁ (s - q.1) * k₂ (y - q.2)) • f q)
      (∫ q : ℝ × ℝ, (k₁' (x - q.1) * k₂ (y - q.2)) • f q) x := by
  obtain ⟨C₁, hC₁⟩ := hbound
  obtain ⟨B, hB⟩ := hf_supp.isCompact.exists_bound_of_continuousOn
    (hk₂_cont.comp ((continuous_const (y := y)).sub continuous_snd)).continuousOn
  let B₀ : ℝ := max C₁ 0 * max B 0
  have hmk : ∀ (k : ℝ → ℝ), Continuous k → ∀ s : ℝ,
      Continuous (fun q : ℝ × ℝ => (k (s - q.1) * k₂ (y - q.2)) • f q) := fun k hk s =>
    (((hk.comp (continuous_const.sub continuous_fst)).mul
      (hk₂_cont.comp (continuous_const.sub continuous_snd))).smul hf_cont)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s q => (k₁ (s - q.1) * k₂ (y - q.2)) • f q)
    (F' := fun s q => (k₁' (s - q.1) * k₂ (y - q.2)) • f q)
    (bound := fun q => B₀ * ‖f q‖) (μ := volume) (x₀ := x) (ε := 1) zero_lt_one
    (Filter.Eventually.of_forall fun s => (hmk k₁ hk₁_cont s).aestronglyMeasurable)
    ((hmk k₁ hk₁_cont x).integrable_of_hasCompactSupport hf_supp.smul_left)
    (hmk k₁' hk₁'_cont x).aestronglyMeasurable ?_
    ((hf_cont.norm.integrable_of_hasCompactSupport hf_supp.norm).const_mul B₀) ?_).2
  · refine Filter.Eventually.of_forall fun q s _ => ?_
    dsimp only
    rw [norm_smul, Real.norm_eq_abs, abs_mul, mul_assoc]
    by_cases hq : q ∈ tsupport f
    · have h1 : |k₁' (s - q.1)| ≤ max C₁ 0 := (hC₁ _).trans (le_max_left _ _)
      have h2' : |k₂ (y - q.2)| ≤ B := by simpa [Real.norm_eq_abs] using hB q hq
      have h2 : |k₂ (y - q.2)| ≤ max B 0 := h2'.trans (le_max_left _ _)
      calc |k₁' (s - q.1)| * (|k₂ (y - q.2)| * ‖f q‖)
          ≤ max C₁ 0 * (max B 0 * ‖f q‖) :=
            mul_le_mul h1 (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)) (by positivity) (le_max_right _ _)
        _ = B₀ * ‖f q‖ := by dsimp only [B₀]; ring
    · rw [image_eq_zero_of_nmem_tsupport hq, norm_zero]; simp
  · refine Filter.Eventually.of_forall fun q s _ => ?_
    have h1 : HasDerivAt (fun r => k₁ (r - q.1)) (k₁' (s - q.1)) s := by
      convert (hk₁ (s - q.1)).comp s ((hasDerivAt_id s).sub_const q.1) using 1; ring
    exact (h1.mul_const (k₂ (y - q.2))).smul_const (f q)

private theorem hasDerivAt_prodKer_y {k₁ k₂ k₂' : ℝ → ℝ} {f : ℝ × ℝ → ℂ}
    (hk₂ : ∀ t, HasDerivAt k₂ (k₂' t) t) (hk₁_cont : Continuous k₁) (hk₂_cont : Continuous k₂)
    (hk₂'_cont : Continuous k₂') (hbound : ∃ C : ℝ, ∀ t, |k₂' t| ≤ C)
    (hf_cont : Continuous f) (hf_supp : HasCompactSupport f) (x y : ℝ) :
    HasDerivAt (fun t => ∫ q : ℝ × ℝ, (k₁ (x - q.1) * k₂ (t - q.2)) • f q)
      (∫ q : ℝ × ℝ, (k₁ (x - q.1) * k₂' (y - q.2)) • f q) y := by
  obtain ⟨C₂, hC₂⟩ := hbound
  obtain ⟨B, hB⟩ := hf_supp.isCompact.exists_bound_of_continuousOn
    (hk₁_cont.comp ((continuous_const (y := x)).sub continuous_fst)).continuousOn
  let B₀ : ℝ := max B 0 * max C₂ 0
  have hmk : ∀ (k : ℝ → ℝ), Continuous k → ∀ t : ℝ,
      Continuous (fun q : ℝ × ℝ => (k₁ (x - q.1) * k (t - q.2)) • f q) := fun k hk t =>
    (((hk₁_cont.comp (continuous_const.sub continuous_fst)).mul
      (hk.comp (continuous_const.sub continuous_snd))).smul hf_cont)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t q => (k₁ (x - q.1) * k₂ (t - q.2)) • f q)
    (F' := fun t q => (k₁ (x - q.1) * k₂' (t - q.2)) • f q)
    (bound := fun q => B₀ * ‖f q‖) (μ := volume) (x₀ := y) (ε := 1) zero_lt_one
    (Filter.Eventually.of_forall fun t => (hmk k₂ hk₂_cont t).aestronglyMeasurable)
    ((hmk k₂ hk₂_cont y).integrable_of_hasCompactSupport hf_supp.smul_left)
    (hmk k₂' hk₂'_cont y).aestronglyMeasurable ?_
    ((hf_cont.norm.integrable_of_hasCompactSupport hf_supp.norm).const_mul B₀) ?_).2
  · refine Filter.Eventually.of_forall fun q t _ => ?_
    dsimp only
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    by_cases hq : q ∈ tsupport f
    · have h1' : |k₁ (x - q.1)| ≤ B := by simpa [Real.norm_eq_abs] using hB q hq
      have h1 : |k₁ (x - q.1)| ≤ max B 0 := h1'.trans (le_max_left _ _)
      have h2 : |k₂' (t - q.2)| ≤ max C₂ 0 := (hC₂ _).trans (le_max_left _ _)
      calc |k₁ (x - q.1)| * |k₂' (t - q.2)| * ‖f q‖
          ≤ (max B 0 * max C₂ 0) * ‖f q‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (abs_nonneg _) (le_max_right _ _)) (norm_nonneg _)
        _ = B₀ * ‖f q‖ := rfl
    · rw [image_eq_zero_of_nmem_tsupport hq, norm_zero]; simp
  · refine Filter.Eventually.of_forall fun q t _ => ?_
    have h2 : HasDerivAt (fun r => k₂ (r - q.2)) (k₂' (t - q.2)) t := by
      convert (hk₂ (t - q.2)).comp t ((hasDerivAt_id t).sub_const q.2) using 1; ring
    exact (h2.const_mul (k₁ (x - q.1))).smul_const (f q)

private theorem mollify_hasMixedPartials {δ : ℝ} (hδ : 0 < δ) {f f_x f_y : ℝ × ℝ → ℂ}
    (hf_cont : Continuous f) (hfx_cont : Continuous f_x) (hfy_cont : Continuous f_y)
    (hf_supp : HasCompactSupport f) (hfx_supp : HasCompactSupport f_x) (hfy_supp : HasCompactSupport f_y)
    (hdx : ∀ x y, HasDerivAt (fun s => f (s, y)) (f_x (x, y)) x)
    (hdy : ∀ x y, HasDerivAt (fun t => f (x, t)) (f_y (x, y)) y) :
    ∃ f_xy : ℝ × ℝ → ℂ, HasMixedPartials (mollify δ f) (mollify δ f_x) (mollify δ f_y) f_xy := by
  obtain ⟨B, _, hB, hB'⟩ := ker1D_bounded
  have hk_bound : ∃ C : ℝ, ∀ t, |ker1DScale δ t| ≤ C := ⟨δ⁻¹ * B, fun t => by
    dsimp only [ker1DScale]; rw [abs_mul, abs_of_pos (inv_pos.2 hδ)]
    exact mul_le_mul_of_nonneg_left (hB _) (inv_pos.2 hδ).le⟩
  have hk'_bound : ∃ C : ℝ, ∀ t, |ker1DScale' δ t| ≤ C := ⟨δ⁻¹ ^ 2 * B, fun t => by
    dsimp only [ker1DScale']; rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hB' _) (sq_nonneg _)⟩
  let g_x (p : ℝ × ℝ) : ℂ := ∫ q : ℝ × ℝ, (ker1DScale' δ (p.1 - q.1) * ker1DScale δ (p.2 - q.2)) • f q
  let g_y (p : ℝ × ℝ) : ℂ := ∫ q : ℝ × ℝ, (ker1DScale δ (p.1 - q.1) * ker1DScale' δ (p.2 - q.2)) • f q
  let g_xy (p : ℝ × ℝ) : ℂ := ∫ q : ℝ × ℝ, (ker1DScale' δ (p.1 - q.1) * ker1DScale' δ (p.2 - q.2)) • f q
  have hd_x_ker := hasDerivAt_prodKer_x (ker1DScale_hasDerivAt δ) (ker1DScale_continuous δ)
    (ker1DScale'_continuous δ) (ker1DScale_continuous δ) hk'_bound hf_cont hf_supp
  have hd_y_ker := hasDerivAt_prodKer_y (ker1DScale_hasDerivAt δ) (ker1DScale_continuous δ)
    (ker1DScale_continuous δ) (ker1DScale'_continuous δ) hk'_bound hf_cont hf_supp
  have hd_xy_ker := hasDerivAt_prodKer_x (ker1DScale_hasDerivAt δ) (ker1DScale_continuous δ)
    (ker1DScale'_continuous δ) (ker1DScale'_continuous δ) hk'_bound hf_cont hf_supp
  have hd_yx_ker := hasDerivAt_prodKer_y (ker1DScale_hasDerivAt δ) (ker1DScale'_continuous δ)
    (ker1DScale_continuous δ) (ker1DScale'_continuous δ) hk'_bound hf_cont hf_supp
  obtain ⟨Mx, _, hMx⟩ := exists_bound_of_compactSupport hfx_cont hfx_supp
  obtain ⟨My, _, hMy⟩ := exists_bound_of_compactSupport hfy_cont hfy_supp
  have hg_x_eq : g_x = mollify δ f_x := funext fun ⟨x, y⟩ => by
    have hd_tr : HasDerivAt (fun s => mollify δ f (s, y)) (mollify δ f_x (x, y)) x := by
      simp_rw [mollify_eq_translated]
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := fun s q => ker2D δ q • f (s - q.1, y - q.2))
        (F' := fun s q => ker2D δ q • f_x (s - q.1, y - q.2))
        (bound := fun q => ker2D δ q * Mx) (μ := volume) (x₀ := x) (ε := 1) zero_lt_one
        (Filter.Eventually.of_forall fun s => ((ker2D_continuous δ).smul
          (hf_cont.comp ((continuous_const.sub continuous_fst).prod_mk
            (continuous_const.sub continuous_snd)))).aestronglyMeasurable)
        (((ker2D_continuous δ).smul (hf_cont.comp ((continuous_const.sub continuous_fst).prod_mk
          (continuous_const.sub continuous_snd)))).integrable_of_hasCompactSupport
          (ker2D_compactSupport hδ).smul_right)
        ((ker2D_continuous δ).smul (hfx_cont.comp ((continuous_const.sub continuous_fst).prod_mk
          (continuous_const.sub continuous_snd)))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun q s _ => by
          rw [norm_smul, Real.norm_of_nonneg (ker2D_nonneg hδ q)]
          exact mul_le_mul_of_nonneg_left (hMx _) (ker2D_nonneg hδ q))
        ((ker2D_integrable hδ).mul_const Mx)
        (Filter.Eventually.of_forall fun q s _ => by
          have h1 : HasDerivAt (fun r => f (r - q.1, y - q.2)) (f_x (s - q.1, y - q.2)) s := by
            convert (hdx (s - q.1) (y - q.2)).scomp s ((hasDerivAt_id' s).sub_const q.1) using 1; simp
          exact h1.const_smul (ker2D δ q))).2
    exact (hd_x_ker x y).unique hd_tr
  have hg_y_eq : g_y = mollify δ f_y := funext fun ⟨x, y⟩ => by
    have hd_tr : HasDerivAt (fun t => mollify δ f (x, t)) (mollify δ f_y (x, y)) y := by
      simp_rw [mollify_eq_translated]
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := fun t q => ker2D δ q • f (x - q.1, t - q.2))
        (F' := fun t q => ker2D δ q • f_y (x - q.1, t - q.2))
        (bound := fun q => ker2D δ q * My) (μ := volume) (x₀ := y) (ε := 1) zero_lt_one
        (Filter.Eventually.of_forall fun t => ((ker2D_continuous δ).smul
          (hf_cont.comp ((continuous_const.sub continuous_fst).prod_mk
            (continuous_const.sub continuous_snd)))).aestronglyMeasurable)
        (((ker2D_continuous δ).smul (hf_cont.comp ((continuous_const.sub continuous_fst).prod_mk
          (continuous_const.sub continuous_snd)))).integrable_of_hasCompactSupport
          (ker2D_compactSupport hδ).smul_right)
        ((ker2D_continuous δ).smul (hfy_cont.comp ((continuous_const.sub continuous_fst).prod_mk
          (continuous_const.sub continuous_snd)))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun q t _ => by
          rw [norm_smul, Real.norm_of_nonneg (ker2D_nonneg hδ q)]
          exact mul_le_mul_of_nonneg_left (hMy _) (ker2D_nonneg hδ q))
        ((ker2D_integrable hδ).mul_const My)
        (Filter.Eventually.of_forall fun q t _ => by
          have h1 : HasDerivAt (fun r => f (x - q.1, r - q.2)) (f_y (x - q.1, t - q.2)) t := by
            convert (hdy (x - q.1) (t - q.2)).scomp t ((hasDerivAt_id' t).sub_const q.2) using 1; simp
          exact h1.const_smul (ker2D δ q))).2
    exact (hd_y_ker x y).unique hd_tr
  have hcont_conv : ∀ {k₁ k₂ : ℝ → ℝ}, Continuous k₁ → Continuous k₂ →
      (∃ C, ∀ t, |k₁ t| ≤ C) → (∃ C, ∀ t, |k₂ t| ≤ C) →
      Continuous (fun p : ℝ × ℝ => ∫ q : ℝ × ℝ, (k₁ (p.1 - q.1) * k₂ (p.2 - q.2)) • f q) := by
    intro k₁ k₂ hk₁ hk₂ ⟨C₁, hC₁⟩ ⟨C₂, hC₂⟩
    refine MeasureTheory.continuous_of_dominated
      (bound := fun q => (max C₁ 0 * max C₂ 0) * ‖f q‖)
      (fun p => (((hk₁.comp (continuous_const.sub continuous_fst)).mul
        (hk₂.comp (continuous_const.sub continuous_snd))).smul hf_cont).aestronglyMeasurable)
      (fun p => Filter.Eventually.of_forall fun q => by
        rw [norm_smul, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (mul_le_mul ((hC₁ _).trans (le_max_left _ _))
          ((hC₂ _).trans (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _)) (norm_nonneg _))
      ((hf_cont.norm.integrable_of_hasCompactSupport hf_supp.norm).const_mul _)
      (Filter.Eventually.of_forall fun q =>
        (((hk₁.comp (continuous_fst.sub continuous_const)).mul
          (hk₂.comp (continuous_snd.sub continuous_const))).smul continuous_const))
  refine ⟨g_xy,
    { cont_f := hcont_conv (ker1DScale_continuous δ) (ker1DScale_continuous δ) hk_bound hk_bound
      cont_x := hg_x_eq ▸ hcont_conv (ker1DScale'_continuous δ) (ker1DScale_continuous δ) hk'_bound hk_bound
      cont_y := hg_y_eq ▸ hcont_conv (ker1DScale_continuous δ) (ker1DScale'_continuous δ) hk_bound hk'_bound
      cont_xy := hcont_conv (ker1DScale'_continuous δ) (ker1DScale'_continuous δ) hk'_bound hk'_bound
      deriv_x := fun x y => hg_x_eq ▸ hd_x_ker x y
      deriv_y := fun x y => hg_y_eq ▸ hd_y_ker x y
      deriv_xy := fun x y => hg_y_eq ▸ hd_xy_ker x y
      deriv_yx := fun x y => hg_x_eq ▸ hd_yx_ker x y }⟩

/-- `C¹` 2D Carleman inequality via Friedrichs mollification limit `δ → 0+`. -/
theorem carleman_c1 {f f_x f_y : ℝ × ℝ → ℂ} {ψ ψ_x ψ_y ψ_xx ψ_xy ψ_yy : ℝ × ℝ → ℝ}
    (hf_cont : Continuous f) (hfx_cont : Continuous f_x) (hfy_cont : Continuous f_y)
    (hf_supp : HasCompactSupport f)
    (hdx : ∀ x y, HasDerivAt (fun s => f (s, y)) (f_x (x, y)) x)
    (hdy : ∀ x y, HasDerivAt (fun t => f (x, t)) (f_y (x, y)) y)
    (hψ : HasSecondPartials ψ ψ_x ψ_y ψ_xx ψ_xy ψ_yy) :
    ∫ p : ℝ × ℝ, (ψ_xx p + ψ_yy p) * ‖f p‖ ^ 2 * Real.exp (2 * ψ p) ≤
      ∫ p : ℝ × ℝ, ‖f_x p + Complex.I * f_y p‖ ^ 2 * Real.exp (2 * ψ p) := by
  let δ (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  have hδ_pos : ∀ n, 0 < δ n := fun n => by dsimp only [δ]; positivity
  have hδ_le_one : ∀ n, δ n ≤ 1 := fun n => by
    dsimp only [δ]; exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  obtain ⟨M, hM⟩ := hf_supp.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ)
  let K : Set (ℝ × ℝ) := closedBall (0 : ℝ × ℝ) (max M 0 + 2)
  have hK_comp : IsCompact K := isCompact_closedBall _ _
  have hK_meas : MeasurableSet K := isClosed_ball.measurableSet
  have hfx_tsupp_sub : tsupport f_x ⊆ tsupport f :=
    closure_minimal (fun p hp => by
      by_contra hnot
      have hopen : IsOpen (tsupport f)ᶜ := (isClosed_tsupport f).isOpen_compl
      have hev : (fun s => f (s, p.2)) =ᶠ[𝓝 p.1] 0 :=
        Filter.eventually_of_mem
          ((continuous_id.prod_mk continuous_const).continuousAt.preimage_mem_nhds (hopen.mem_nhds hnot))
          fun s hs => image_eq_zero_of_nmem_tsupport hs
      exact hp ((hdx p.1 p.2).unique ((hasDerivAt_const p.1 0).congr_of_eventuallyEq hev))) (isClosed_tsupport f)
  have hfy_tsupp_sub : tsupport f_y ⊆ tsupport f :=
    closure_minimal (fun p hp => by
      by_contra hnot
      have hopen : IsOpen (tsupport f)ᶜ := (isClosed_tsupport f).isOpen_compl
      have hev : (fun t => f (p.1, t)) =ᶠ[𝓝 p.2] 0 :=
        Filter.eventually_of_mem
          ((continuous_const.prod_mk continuous_id).continuousAt.preimage_mem_nhds (hopen.mem_nhds hnot))
          fun t ht => image_eq_zero_of_nmem_tsupport ht
      exact hp ((hdy p.1 p.2).unique ((hasDerivAt_const p.2 0).congr_of_eventuallyEq hev))) (isClosed_tsupport f)
  have hfx_supp : HasCompactSupport f_x :=
    HasCompactSupport.of_support_subset_isCompact hf_supp.isCompact ((subset_tsupport f_x).trans hfx_tsupp_sub)
  have hfy_supp : HasCompactSupport f_y :=
    HasCompactSupport.of_support_subset_isCompact hf_supp.isCompact ((subset_tsupport f_y).trans hfy_tsupp_sub)
  have hzero_out : ∀ {h : ℝ × ℝ → ℂ}, tsupport h ⊆ tsupport f → ∀ q, max M 0 < ‖q‖ → h q = 0 :=
    fun hsub q hq => by
      by_contra hne
      have hmem := hM (hsub (subset_tsupport _ hne))
      rw [Metric.mem_closedBall, dist_zero_right] at hmem; linarith [le_max_left M 0]
  have htend_moll : ∀ {h : ℝ × ℝ → ℂ}, Continuous h → HasCompactSupport h →
      ∀ p, Tendsto (fun n => mollify (δ n) h p) atTop (𝓝 (h p)) := fun hh_cont hh_supp p => by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := mollify_uniform_bound hh_cont hh_supp (half_pos hε)
    obtain ⟨N, hN⟩ := exists_nat_gt δ₀⁻¹
    refine ⟨N, fun n hn => ?_⟩
    have hlt : δ n < δ₀ := by
      dsimp only [δ]; rw [inv_lt_comm₀ (by positivity) hδ₀_pos]
      have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hn; linarith
    rw [dist_eq_norm]; exact (hδ₀ (δ n) (hδ_pos n) hlt p).trans_lt (half_lt_self hε)
  have hmoll_le : ∀ {h : ℝ × ℝ → ℂ} {B : ℝ}, Continuous h → HasCompactSupport h →
      (∀ q, ‖h q‖ ≤ B) → ∀ n p, ‖mollify (δ n) h p‖ ≤ B := fun {h B} _ _ hB n p => by
    rw [mollify_eq_translated]
    calc ‖∫ q : ℝ × ℝ, ker2D (δ n) q • h (p - q)‖
        ≤ ∫ q : ℝ × ℝ, ‖ker2D (δ n) q • h (p - q)‖ := MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ q : ℝ × ℝ, ker2D (δ n) q * B :=
          MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
            ((ker2D_integrable (hδ_pos n)).mul_const B) (Filter.Eventually.of_forall fun q => by
              dsimp only
              rw [norm_smul, Real.norm_of_nonneg (ker2D_nonneg (hδ_pos n) q)]
              exact mul_le_mul_of_nonneg_left (hB _) (ker2D_nonneg (hδ_pos n) q))
      _ = B := by rw [MeasureTheory.integral_mul_right, ker2D_integral (hδ_pos n), one_mul]
  obtain ⟨Bf, _, hBf⟩ := exists_bound_of_compactSupport hf_cont hf_supp
  obtain ⟨Bfx, _, hBfx⟩ := exists_bound_of_compactSupport hfx_cont hfx_supp
  obtain ⟨Bfy, _, hBfy⟩ := exists_bound_of_compactSupport hfy_cont hfy_supp
  have hexp2_cont : Continuous (fun p : ℝ × ℝ => Real.exp (2 * ψ p)) :=
    Real.continuous_exp.comp (continuous_const.mul hψ.cont_ψ)
  obtain ⟨Bψ, hBψ⟩ := hK_comp.exists_bound_of_continuousOn
    (((hψ.cont_xx.add hψ.cont_yy).norm).mul hexp2_cont).continuousOn
  obtain ⟨Be, hBe⟩ := hK_comp.exists_bound_of_continuousOn hexp2_cont.continuousOn
  let Bψ' := max Bψ 0; let Be' := max Be 0
  let lhsF (n : ℕ) (p : ℝ × ℝ) : ℝ :=
    (ψ_xx p + ψ_yy p) * ‖mollify (δ n) f p‖ ^ 2 * Real.exp (2 * ψ p)
  let rhsF (n : ℕ) (p : ℝ × ℝ) : ℝ :=
    ‖mollify (δ n) f_x p + Complex.I * mollify (δ n) f_y p‖ ^ 2 * Real.exp (2 * ψ p)
  have hle_n : ∀ n, ∫ p, lhsF n p ≤ ∫ p, rhsF n p := fun n => by
    obtain ⟨_, hmp⟩ := mollify_hasMixedPartials (hδ_pos n) hf_cont hfx_cont hfy_cont hf_supp hfx_supp hfy_supp hdx hdy
    exact carleman_smooth hmp (mollify_hasCompactSupport (hδ_pos n) hf_supp) hψ
  have hbound_int : ∀ C : ℝ, Integrable (K.indicator (fun _ : ℝ × ℝ => C)) volume := fun C =>
    (integrableOn_const.mpr (Or.inr hK_comp.measure_lt_top)).integrable_indicator hK_meas
  have htend_lhs : Tendsto (fun n => ∫ p, lhsF n p) atTop
      (𝓝 (∫ p, (ψ_xx p + ψ_yy p) * ‖f p‖ ^ 2 * Real.exp (2 * ψ p))) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (K.indicator (fun _ => Bψ' * Bf ^ 2)) (fun n => by
        obtain ⟨_, hmp⟩ := mollify_hasMixedPartials (hδ_pos n) hf_cont hfx_cont hfy_cont hf_supp hfx_supp hfy_supp hdx hdy
        exact (((hψ.cont_xx.add hψ.cont_yy).mul (hmp.cont_f.norm.pow 2)).mul hexp2_cont).aestronglyMeasurable)
      (hbound_int _) (fun n => Filter.Eventually.of_forall fun p => by
        by_cases hp : p ∈ K
        · rw [Set.indicator_of_mem hp]; dsimp only [lhsF]
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖mollify (δ n) f p‖),
            abs_of_nonneg (Real.exp_pos _).le]
          have h1 : |ψ_xx p + ψ_yy p| * Real.exp (2 * ψ p) ≤ Bψ' := by
            have := hBψ p hp
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le),
              Real.norm_eq_abs] at this
            exact this.trans (le_max_left _ _)
          have h2 : ‖mollify (δ n) f p‖ ^ 2 ≤ Bf ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hmoll_le hf_cont hf_supp hBf n p) 2
          calc |ψ_xx p + ψ_yy p| * ‖mollify (δ n) f p‖ ^ 2 * Real.exp (2 * ψ p)
              = (|ψ_xx p + ψ_yy p| * Real.exp (2 * ψ p)) * ‖mollify (δ n) f p‖ ^ 2 := by ring
            _ ≤ Bψ' * Bf ^ 2 := mul_le_mul h1 h2 (sq_nonneg _) (le_max_right _ _)
        · rw [Set.indicator_of_not_mem hp]
          have hgt : max M 0 + δ n < ‖p‖ := by
            rw [Metric.mem_closedBall, dist_zero_right] at hp; push_neg at hp; linarith [hδ_le_one n]
          simp [lhsF, mollify_support_subset (hδ_pos n) (hzero_out Subset.rfl) hgt])
      (Filter.Eventually.of_forall fun p =>
        (((htend_moll hf_cont hf_supp p).norm.pow 2).const_mul (ψ_xx p + ψ_yy p)).mul_const _)
  have htend_rhs : Tendsto (fun n => ∫ p, rhsF n p) atTop
      (𝓝 (∫ p, ‖f_x p + Complex.I * f_y p‖ ^ 2 * Real.exp (2 * ψ p))) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (K.indicator (fun _ => (Bfx + Bfy) ^ 2 * Be')) (fun n => by
        obtain ⟨_, hmp⟩ := mollify_hasMixedPartials (hδ_pos n) hf_cont hfx_cont hfy_cont hf_supp hfx_supp hfy_supp hdx hdy
        exact (((hmp.cont_x.add (continuous_const.mul hmp.cont_y)).norm.pow 2).mul hexp2_cont).aestronglyMeasurable)
      (hbound_int _) (fun n => Filter.Eventually.of_forall fun p => by
        by_cases hp : p ∈ K
        · rw [Set.indicator_of_mem hp]; dsimp only [rhsF]
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
          have h1 : ‖mollify (δ n) f_x p + Complex.I * mollify (δ n) f_y p‖ ≤ Bfx + Bfy := by
            calc ‖mollify (δ n) f_x p + Complex.I * mollify (δ n) f_y p‖
                ≤ ‖mollify (δ n) f_x p‖ + ‖Complex.I * mollify (δ n) f_y p‖ := norm_add_le _ _
              _ = ‖mollify (δ n) f_x p‖ + ‖mollify (δ n) f_y p‖ := by rw [norm_mul, Complex.norm_I, one_mul]
              _ ≤ Bfx + Bfy := add_le_add (hmoll_le hfx_cont hfx_supp hBfx n p) (hmoll_le hfy_cont hfy_supp hBfy n p)
          have h2 : Real.exp (2 * ψ p) ≤ Be' := by
            have := hBe p hp
            rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le] at this
            exact this.trans (le_max_left _ _)
          exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h1 2) h2 (Real.exp_pos _).le (sq_nonneg _)
        · rw [Set.indicator_of_not_mem hp]
          have hgt : max M 0 + δ n < ‖p‖ := by
            rw [Metric.mem_closedBall, dist_zero_right] at hp; push_neg at hp; linarith [hδ_le_one n]
          simp [rhsF, mollify_support_subset (hδ_pos n) (hzero_out hfx_tsupp_sub) hgt,
            mollify_support_subset (hδ_pos n) (hzero_out hfy_tsupp_sub) hgt])
      (Filter.Eventually.of_forall fun p =>
        ((((htend_moll hfx_cont hfx_supp p).add
          ((htend_moll hfy_cont hfy_supp p).const_mul Complex.I)).norm).pow 2).mul_const _)
  exact le_of_tendsto_of_tendsto htend_lhs htend_rhs (Filter.Eventually.of_forall hle_n)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.UniqueContinuation
