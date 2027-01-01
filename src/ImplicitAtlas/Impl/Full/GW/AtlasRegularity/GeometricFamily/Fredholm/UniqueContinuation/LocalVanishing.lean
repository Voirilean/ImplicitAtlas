import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.UniqueContinuation.LocalVanishingAux

/-!
# Local Vanishing on a Ball via the `C¹` Carleman Decay Limit

Takes `τ → +∞` in `carleman_cutoff_decay` to prove `local_vanishing_ball`:
a `C¹` solution `w : ℂ → (Fin m → ℂ)` of the Euclidean `∂̄` inequality on `closedBall z₂ R`
that vanishes near `z₂` vanishes identically on `ball z₂ R`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.UniqueContinuation

open MeasureTheory Set Metric Filter Topology

private theorem local_vanishing_origin_radius {m : ℕ} {R₀ R C' ε r₁ : ℝ}
    {w : ℂ → (Fin m → ℂ)}
    (hε : 0 < ε) (hε_r₁ : ε < r₁) (hr₁_R : r₁ < R) (hR_R₀ : R < R₀) (hC' : 0 ≤ C')
    (hw_cd : ContDiffOn ℝ 1 w (ball (0 : ℂ) R₀))
    (hw_cr : ∀ z ∈ closedBall (0 : ℂ) R,
      ∑ k : Fin m,
        ‖fderiv ℝ (fun ζ => w ζ k) z 1 +
          Complex.I * fderiv ℝ (fun ζ => w ζ k) z Complex.I‖ ^ 2 ≤
        C' * ∑ k : Fin m, ‖w z k‖ ^ 2)
    (hw_zero : ∀ z ∈ ball (0 : ℂ) ε, w z = 0) :
    ∀ z ∈ ball (0 : ℂ) r₁, w z = 0 := by
  let r₂ : ℝ := (r₁ + R) / 2
  have hr₁_r₂ : r₁ < r₂ := by dsimp only [r₂]; linarith
  have hr₂_R : r₂ < R := by dsimp only [r₂]; linarith
  have hr₂_pos : 0 < r₂ := by linarith
  let bump : ContDiffBump (0 : ℂ) := ⟨r₂, R, hr₂_pos, hr₂_R⟩
  let F (k : Fin m) (z : ℂ) : ℂ := bump z • w z k
  have hF_cd : ∀ k : Fin m, ContDiff ℝ 1 (F k) := fun k => by
    rw [contDiff_iff_contDiffAt]; intro z
    by_cases hz : ‖z‖ < R₀
    · have hwk : ContDiffAt ℝ 1 (fun ζ => w ζ k) z :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℂ) k).contDiff.of_le le_top).contDiffAt.comp
          z (hw_cd.contDiffAt (isOpen_ball.mem_nhds (by rwa [Metric.mem_ball, dist_zero_right])))
      exact bump.contDiff.contDiffAt.smul hwk
    · push_neg at hz
      have hev : F k =ᶠ[𝓝 z] 0 :=
        Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds (hR_R₀.trans_le hz))
          fun ζ hζ => by
            have hb0 : bump ζ = 0 := bump.zero_of_le_dist (by simpa [bump, dist_zero_right] using hζ.le)
            simp [F, hb0]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  let lam : ℝ := 2 / ε ^ 2
  have hlam_pos : 0 < lam := by dsimp only [lam]; positivity
  let f (k : Fin m) (p : ℝ × ℝ) : ℂ := bump (ofPair p) • w (ofPair p) k
  let S₁ : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 < r₁ ^ 2}
  obtain ⟨K_en, c₀, hc₀_pos, hmain_est⟩ :=
    carleman_cutoff_decay (r₁ := r₁) hε hr₂_R hC' hr₂_pos bump rfl rfl hF_cd hw_cr hw_zero
  have hS₁_open : IsOpen S₁ :=
    isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
  have hr₁_pos : 0 < r₁ := hε.trans hε_r₁
  have hδ_pos : 0 < Real.exp (-lam * r₁ ^ 2) - Real.exp (-lam * r₂ ^ 2) := by
    have hsq : r₁ ^ 2 < r₂ ^ 2 := by nlinarith only [hr₁_pos, hr₁_r₂]
    linarith [Real.exp_lt_exp.2 (show -lam * r₂ ^ 2 < -lam * r₁ ^ 2 by nlinarith only [hsq, hlam_pos])]
  have hint_zero : ∫ p in S₁, (∑ k : Fin m, ‖f k p‖ ^ 2) = 0 := by
    have hnn : 0 ≤ ∫ p in S₁, (∑ k : Fin m, ‖f k p‖ ^ 2) :=
      MeasureTheory.setIntegral_nonneg hS₁_open.measurableSet fun p _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _
    have htend : Tendsto
        (fun τ : ℝ => K_en * Real.exp (-2 * τ * (Real.exp (-lam * r₁ ^ 2) - Real.exp (-lam * r₂ ^ 2))))
        atTop (𝓝 0) := by
      have harg : Tendsto (fun τ : ℝ => -2 * τ * (Real.exp (-lam * r₁ ^ 2) - Real.exp (-lam * r₂ ^ 2)))
          atTop atBot := by
        have hneg : -2 * (Real.exp (-lam * r₁ ^ 2) - Real.exp (-lam * r₂ ^ 2)) < 0 := by linarith
        simpa [mul_comm, mul_assoc] using
          Tendsto.const_mul_atTop_of_neg hneg (tendsto_id (α := ℝ))
      simpa using (Real.tendsto_exp_atBot.comp harg).const_mul K_en
    have hle0 : ∫ p in S₁, (∑ k : Fin m, ‖f k p‖ ^ 2) ≤ 0 :=
      ge_of_tendsto htend (Filter.eventually_atTop.2 ⟨(C' + 1) / c₀, hmain_est⟩)
    linarith
  have hf_cont : ∀ k, Continuous (f k) := fun k => (hF_cd k).continuous.comp ofPair_continuous
  have hf_supp : ∀ k, HasCompactSupport (f k) := fun k =>
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ × ℝ) R) fun p hp => by
      rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt; push_neg at hgt
      have hnorm : R < ‖ofPair p‖ := by
        have h1 : R ^ 2 < ‖ofPair p‖ ^ 2 := by
          rw [ofPair_norm_sq]; rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hgt
          rcases lt_max_iff.1 hgt with h | h
          · nlinarith [sq_abs p.1, sq_nonneg p.2]
          · nlinarith [sq_abs p.2, sq_nonneg p.1]
        nlinarith [norm_nonneg (ofPair p)]
      exact hp (by simp [f, bump.zero_of_le_dist (by simpa [bump, dist_zero_right] using hnorm.le)])
  intro z hz
  let p₀ : ℝ × ℝ := (z.re, z.im)
  have hp₀_eq : ofPair p₀ = z := Complex.re_add_im z
  have hp₀_S₁ : p₀ ∈ S₁ := by
    have : ‖ofPair p₀‖ < r₁ := by rw [hp₀_eq]; rwa [Metric.mem_ball, dist_zero_right] at hz
    have hsq : ‖ofPair p₀‖ ^ 2 < r₁ ^ 2 := by nlinarith [norm_nonneg (ofPair p₀)]
    rwa [ofPair_norm_sq] at hsq
  have hsum0 : ∑ k : Fin m, ‖f k p₀‖ ^ 2 = 0 := by
    by_contra hne
    have hpos : 0 < ∑ k : Fin m, ‖f k p₀‖ ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hne)
    have hcont_sum : Continuous (fun p : ℝ × ℝ => ∑ k : Fin m, ‖f k p‖ ^ 2) :=
      continuous_finset_sum _ fun k _ => (hf_cont k).norm.pow 2
    let U := S₁ ∩ {p | (∑ k : Fin m, ‖f k p₀‖ ^ 2) / 2 < ∑ k : Fin m, ‖f k p‖ ^ 2}
    have hU_open : IsOpen U := hS₁_open.inter (isOpen_lt continuous_const hcont_sum)
    have hU_sub_ball : U ⊆ closedBall (0 : ℝ × ℝ) r₁ := fun p hp => by
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      have h1 : p.1 ^ 2 + p.2 ^ 2 < r₁ ^ 2 := hp.1
      exact max_le (by nlinarith [sq_abs p.1, sq_nonneg p.2]) (by nlinarith [sq_abs p.2, sq_nonneg p.1])
    have hU_fin : volume U < ⊤ :=
      lt_of_le_of_lt (measure_mono hU_sub_ball) (isCompact_closedBall _ _).measure_lt_top
    have hU_meas_pos : 0 < (volume U).toReal :=
      ENNReal.toReal_pos (hU_open.measure_pos volume ⟨p₀, hp₀_S₁, half_lt_self hpos⟩).ne' hU_fin.ne
    have hI_S₁ : IntegrableOn (fun p => ∑ k : Fin m, ‖f k p‖ ^ 2) S₁ volume :=
      (integrable_finset_sum Finset.univ fun k _ =>
        ((hf_cont k).norm.pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact (hf_supp k).isCompact fun p hp => by
            by_contra hnot; exact hp (by simp [image_eq_zero_of_nmem_tsupport hnot]))).integrableOn
    have hge_U : ∫ p in U, (∑ k : Fin m, ‖f k p₀‖ ^ 2) / 2 ≤ ∫ p in S₁, (∑ k : Fin m, ‖f k p‖ ^ 2) :=
      (MeasureTheory.setIntegral_mono_on (integrableOn_const.mpr (Or.inr hU_fin))
        (hI_S₁.mono_set Set.inter_subset_left) hU_open.measurableSet fun p hp => hp.2.le).trans
        (MeasureTheory.setIntegral_mono_set hI_S₁
          (Filter.Eventually.of_forall fun p => Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (Filter.Eventually.of_forall fun p hp => hp.1))
    rw [MeasureTheory.setIntegral_const, smul_eq_mul] at hge_U
    linarith [mul_pos hU_meas_pos (half_pos hpos)]
  have hb1 : bump z = 1 := bump.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, dist_zero_right]; rw [Metric.mem_ball, dist_zero_right] at hz; linarith)
  ext k
  have hk0 : ‖f k p₀‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 hsum0 k (Finset.mem_univ k)
  simpa [f, hp₀_eq, hb1] using norm_eq_zero.1 (sq_eq_zero_iff.1 hk0)

/-- If `w : ℂ → (Fin m → ℂ)` is `C¹` on `ball z₂ R₀`, satisfies the Euclidean `∂̄` bound
on `closedBall z₂ R` (`0 < R < R₀`), and vanishes near `z₂`, then `w = 0` on `ball z₂ R`. -/
theorem local_vanishing_ball {m : ℕ} {z₂ : ℂ} {R₀ R C' : ℝ} {w : ℂ → (Fin m → ℂ)}
    (hR_R₀ : R < R₀) (hC' : 0 ≤ C')
    (hw_cd : ContDiffOn ℝ 1 w (ball z₂ R₀))
    (hw_cr : ∀ z ∈ closedBall z₂ R,
      ∑ k : Fin m,
        ‖fderiv ℝ (fun ζ => w ζ k) z 1 +
          Complex.I * fderiv ℝ (fun ζ => w ζ k) z Complex.I‖ ^ 2 ≤
        C' * ∑ k : Fin m, ‖w z k‖ ^ 2)
    (hw_zero : ∀ᶠ z in 𝓝 z₂, w z = 0) :
    ∀ z ∈ ball z₂ R, w z = 0 := by
  obtain ⟨ε₀, hε₀_pos, hε₀⟩ := Metric.eventually_nhds_iff.1 hw_zero
  let wShift (ζ : ℂ) : Fin m → ℂ := w (z₂ + ζ)
  have hwShift_cd : ContDiffOn ℝ 1 wShift (ball (0 : ℂ) R₀) :=
    hw_cd.comp (contDiffOn_const.add contDiffOn_id) fun ζ hζ => by
      simpa [Metric.mem_ball, dist_eq_norm] using hζ
  have hwShift_cr : ∀ ζ ∈ closedBall (0 : ℂ) R,
      ∑ k : Fin m,
        ‖fderiv ℝ (fun ξ => wShift ξ k) ζ 1 +
          Complex.I * fderiv ℝ (fun ξ => wShift ξ k) ζ Complex.I‖ ^ 2 ≤
        C' * ∑ k : Fin m, ‖wShift ζ k‖ ^ 2 := fun ζ hζ => by
    have hmem : z₂ + ζ ∈ closedBall z₂ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hζ
    have hfd : ∀ k : Fin m, fderiv ℝ (fun ξ => wShift ξ k) ζ = fderiv ℝ (fun ξ => w ξ k) (z₂ + ζ) := fun k => by
      have hdiff : DifferentiableAt ℝ (fun ξ => w ξ k) (z₂ + ζ) :=
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℂ) k).contDiff.of_le le_top).contDiffAt.comp
          (z₂ + ζ) (hw_cd.contDiffAt (isOpen_ball.mem_nhds (closedBall_subset_ball hR_R₀ hmem)))).differentiableAt le_rfl
      simpa using (hdiff.hasFDerivAt.comp ζ ((hasFDerivAt_id ζ).const_add z₂)).fderiv
    simpa only [wShift, hfd] using hw_cr (z₂ + ζ) hmem
  intro z hz
  rw [Metric.mem_ball] at hz
  let r₁ : ℝ := (dist z z₂ + R) / 2
  have hdist_r₁ : dist z z₂ < r₁ := by dsimp only [r₁]; linarith
  have hr₁_R : r₁ < R := by dsimp only [r₁]; linarith
  have hr₁_pos : 0 < r₁ := lt_of_le_of_lt dist_nonneg hdist_r₁
  let ε : ℝ := min (ε₀ / 2) (r₁ / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hε₀_pos) (half_pos hr₁_pos)
  have hε_r₁ : ε < r₁ := (min_le_right _ _).trans_lt (half_lt_self hr₁_pos)
  have hwShift_zero : ∀ ζ ∈ ball (0 : ℂ) ε, wShift ζ = 0 := fun ζ hζ => hε₀ (by
    rw [Metric.mem_ball, dist_zero_right] at hζ
    have hlt : ‖ζ‖ < ε₀ := hζ.trans_le ((min_le_left _ _).trans (half_le_self hε₀_pos.le))
    simpa [dist_eq_norm] using hlt)
  simpa [wShift] using local_vanishing_origin_radius hε_pos hε_r₁ hr₁_R hR_R₀ hC' hwShift_cd hwShift_cr hwShift_zero
    (z - z₂) (by simpa [Metric.mem_ball, dist_eq_norm] using hdist_r₁)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.UniqueContinuation
