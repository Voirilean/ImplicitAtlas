import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.UniqueContinuation.MollifierC1

/-!
# Auxiliary `ℂ ↔ ℝ × ℝ` Bridge and Cutoff Carleman Decay Bound

Bridges `fderiv ℝ g z 1` / `fderiv ℝ g z Complex.I` with 1D partial derivatives on `ℝ × ℝ`
and proves the exponential-in-`τ` Carleman decay bound for a cut-off solution `f_k = χ • w_k`
vanishing on `ball 0 ε`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.UniqueContinuation

open MeasureTheory Set Metric Filter Topology

def ofPair (p : ℝ × ℝ) : ℂ := (p.1 : ℂ) + (p.2 : ℂ) * Complex.I

theorem ofPair_norm_sq (p : ℝ × ℝ) : ‖ofPair p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  dsimp only [ofPair]
  rw [Complex.norm_eq_abs, Complex.sq_abs, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  ring

theorem ofPair_continuous : Continuous ofPair :=
  (Complex.continuous_ofReal.comp continuous_fst).add
    ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)

theorem ofPair_comp_derivs {g : ℂ → ℂ} (hg : ContDiff ℝ 1 g) :
    (∀ x y, HasDerivAt (fun s => g (ofPair (s, y))) (fderiv ℝ g (ofPair (x, y)) 1) x) ∧
    (∀ x y, HasDerivAt (fun t => g (ofPair (x, t))) (fderiv ℝ g (ofPair (x, y)) Complex.I) y) := by
  refine ⟨fun x y => ?_, fun x y => ?_⟩
  · have hx : HasDerivAt (fun s : ℝ => ofPair (s, y)) (1 : ℂ) x := by
      dsimp only [ofPair]
      convert (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * Complex.I) using 1
    exact ((hg.differentiable le_rfl (ofPair (x, y))).hasFDerivAt).comp_hasDerivAt x hx
  · have hy : HasDerivAt (fun t : ℝ => ofPair (x, t)) Complex.I y := by
      dsimp only [ofPair]
      convert ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I).const_add (x : ℂ) using 1; simp
    exact ((hg.differentiable le_rfl (ofPair (x, y))).hasFDerivAt).comp_hasDerivAt y hy

set_option maxHeartbeats 800000

/-- For cut-off `C¹` functions `F k = bump • w · k` vanishing on `ball 0 ε`, the Gaussian
Carleman estimate yields exponential decay in `τ` on `S₁ = {p | p.1² + p.2² < r₁²}`. -/
theorem carleman_cutoff_decay {m : ℕ} {R C' ε r₁ r₂ : ℝ} {w : ℂ → (Fin m → ℂ)}
    (hε : 0 < ε) (hr₂_R : r₂ < R) (hC' : 0 ≤ C')
    (hr₂_pos : 0 < r₂)
    (bump : ContDiffBump (0 : ℂ)) (hb_in : bump.rIn = r₂) (hb_out : bump.rOut = R)
    (hF_cd : ∀ k : Fin m, ContDiff ℝ 1 (fun z => bump z • w z k))
    (hw_cr : ∀ z ∈ closedBall (0 : ℂ) R,
      ∑ k : Fin m,
        ‖fderiv ℝ (fun ζ => w ζ k) z 1 +
          Complex.I * fderiv ℝ (fun ζ => w ζ k) z Complex.I‖ ^ 2 ≤
        C' * ∑ k : Fin m, ‖w z k‖ ^ 2)
    (hw_zero : ∀ z ∈ ball (0 : ℂ) ε, w z = 0) :
    let lam : ℝ := 2 / ε ^ 2
    let f (k : Fin m) (p : ℝ × ℝ) : ℂ := bump (ofPair p) • w (ofPair p) k
    let S₁ : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 < r₁ ^ 2}
    ∃ K_en c₀ : ℝ, 0 < c₀ ∧ ∀ τ : ℝ, (C' + 1) / c₀ ≤ τ →
      ∫ p in S₁, (∑ k : Fin m, ‖f k p‖ ^ 2) ≤
        K_en * Real.exp (-2 * τ * (Real.exp (-lam * r₁ ^ 2) - Real.exp (-lam * r₂ ^ 2))) := by
  intro lam f S₁
  let F (k : Fin m) (z : ℂ) : ℂ := bump z • w z k
  let fx (k : Fin m) (p : ℝ × ℝ) : ℂ := fderiv ℝ (F k) (ofPair p) 1
  let fy (k : Fin m) (p : ℝ × ℝ) : ℂ := fderiv ℝ (F k) (ofPair p) Complex.I
  have hf_cont : ∀ k, Continuous (f k) := fun k => (hF_cd k).continuous.comp ofPair_continuous
  have hfx_cont : ∀ k, Continuous (fx k) := fun k =>
    (((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous).comp
      ((hF_cd k).continuous_fderiv le_rfl)).comp ofPair_continuous
  have hfy_cont : ∀ k, Continuous (fy k) := fun k =>
    (((ContinuousLinearMap.apply ℝ ℂ Complex.I).continuous).comp
      ((hF_cd k).continuous_fderiv le_rfl)).comp ofPair_continuous
  have hb_zero : ∀ z : ℂ, R ≤ ‖z‖ → bump z = 0 := fun z hz =>
    bump.zero_of_le_dist (by rw [hb_out, dist_zero_right]; exact hz)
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
      exact hp (by simp [f, hb_zero (ofPair p) hnorm.le])
  have hDbar_int : ∀ k, Integrable (fun p => ‖fx k p + Complex.I * fy k p‖ ^ 2) volume := fun k => by
    have hsupp : HasCompactSupport (fun p => ‖fx k p + Complex.I * fy k p‖ ^ 2) :=
      HasCompactSupport.of_support_subset_isCompact (hf_supp k).isCompact fun p hp => by
        by_contra hnot
        have hopen : IsOpen (tsupport (f k))ᶜ := (isClosed_tsupport (f k)).isOpen_compl
        have hdx0 : fx k p = 0 := ((ofPair_comp_derivs (hF_cd k)).1 p.1 p.2).unique
          ((hasDerivAt_const p.1 0).congr_of_eventuallyEq (Filter.eventually_of_mem
            ((continuous_id.prod_mk continuous_const).continuousAt.preimage_mem_nhds (hopen.mem_nhds hnot))
            fun s hs => image_eq_zero_of_nmem_tsupport (f := f k) hs))
        have hdy0 : fy k p = 0 := ((ofPair_comp_derivs (hF_cd k)).2 p.1 p.2).unique
          ((hasDerivAt_const p.2 0).congr_of_eventuallyEq (Filter.eventually_of_mem
            ((continuous_const.prod_mk continuous_id).continuousAt.preimage_mem_nhds (hopen.mem_nhds hnot))
            fun t ht => image_eq_zero_of_nmem_tsupport (f := f k) ht))
        exact hp (by simp [hdx0, hdy0])
    exact (((hfx_cont k).add (continuous_const.mul (hfy_cont k))).norm.pow 2).integrable_of_hasCompactSupport hsupp
  have hlam_pos : 0 < lam := by dsimp only [lam]; positivity
  let c₀ : ℝ := 4 * lam * Real.exp (-lam * R ^ 2)
  have hc₀_pos : 0 < c₀ := by dsimp only [c₀]; positivity
  let K_en : ℝ := ∫ p : ℝ × ℝ, ∑ k : Fin m, ‖fx k p + Complex.I * fy k p‖ ^ 2
  refine ⟨K_en, c₀, hc₀_pos, fun τ hτ => ?_⟩
  have hτ_pos : 0 < τ := lt_of_lt_of_le (div_pos (by linarith) hc₀_pos) hτ
  let ψ := gaussWeight τ lam
  let Δψ (p : ℝ × ℝ) : ℝ :=
    4 * τ * lam * (lam * (p.1 ^ 2 + p.2 ^ 2) - 1) * Real.exp (-lam * (p.1 ^ 2 + p.2 ^ 2))
  have hψ_c : Continuous ψ := gaussWeight_continuous τ lam
  have hΔψ_c : Continuous Δψ :=
    (continuous_const.mul ((continuous_const.mul ((continuous_fst.pow 2).add (continuous_snd.pow 2))).sub
      continuous_const)).mul (Real.continuous_exp.comp
        (continuous_const.mul ((continuous_fst.pow 2).add (continuous_snd.pow 2))))
  have hcar_k : ∀ k : Fin m,
      ∫ p, Δψ p * ‖f k p‖ ^ 2 * Real.exp (2 * ψ p) ≤
        ∫ p, ‖fx k p + Complex.I * fy k p‖ ^ 2 * Real.exp (2 * ψ p) := fun k => by
    have h := carleman_c1 (hf_cont k) (hfx_cont k) (hfy_cont k) (hf_supp k)
      (ofPair_comp_derivs (hF_cd k)).1 (ofPair_comp_derivs (hF_cd k)).2
      (gaussWeight_hasSecondPartials τ lam)
    simpa only [gaussWeight_laplacian_eq] using h
  have hcs_norm_sq : ∀ k, HasCompactSupport (fun p => ‖f k p‖ ^ 2) := fun k =>
    HasCompactSupport.of_support_subset_isCompact (hf_supp k).isCompact fun p hp => by
      by_contra hnot; exact hp (by simp [image_eq_zero_of_nmem_tsupport hnot])
  have hI_lhs : ∀ k, Integrable (fun p => Δψ p * ‖f k p‖ ^ 2 * Real.exp (2 * ψ p)) volume := fun k =>
    ((hΔψ_c.mul ((hf_cont k).norm.pow 2)).mul (Real.continuous_exp.comp (continuous_const.mul hψ_c))).integrable_of_hasCompactSupport
      (((hcs_norm_sq k).mul_left).mul_right)
  have hI_w : ∀ k, Integrable (fun p => ‖f k p‖ ^ 2 * Real.exp (2 * ψ p)) volume := fun k =>
    (((hf_cont k).norm.pow 2).mul (Real.continuous_exp.comp (continuous_const.mul hψ_c))).integrable_of_hasCompactSupport
      ((hcs_norm_sq k).mul_right)
  have hI_rhs : ∀ k, Integrable (fun p => ‖fx k p + Complex.I * fy k p‖ ^ 2 * Real.exp (2 * ψ p)) volume := fun k =>
    ((hDbar_int k).mul_const (Real.exp (2 * τ))).mono'
      ((((hfx_cont k).add (continuous_const.mul (hfy_cont k))).norm.pow 2).mul
        (Real.continuous_exp.comp (continuous_const.mul hψ_c))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (sq_nonneg _)
        have h1 : Real.exp (-lam * (p.1 ^ 2 + p.2 ^ 2)) ≤ 1 :=
          Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg p.1, sq_nonneg p.2])
        dsimp only [ψ, gaussWeight]; nlinarith)
  have hsum_car :
      ∫ p, (∑ k : Fin m, ‖f k p‖ ^ 2) * (Δψ p * Real.exp (2 * ψ p)) ≤
        ∫ p, (∑ k : Fin m, ‖fx k p + Complex.I * fy k p‖ ^ 2) * Real.exp (2 * ψ p) := by
    have h1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hcar_k k
    rw [← MeasureTheory.integral_finset_sum _ (fun k _ => hI_lhs k),
      ← MeasureTheory.integral_finset_sum _ (fun k _ => hI_rhs k)] at h1
    convert h1 using 2
    · funext p; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
    · funext p; rw [Finset.sum_mul]
  have hI_sum_w : Integrable (fun p => (∑ k : Fin m, ‖f k p‖ ^ 2) * Real.exp (2 * ψ p)) volume := by
    simpa only [Finset.sum_mul] using integrable_finset_sum Finset.univ (fun k _ => hI_w k)
  have hI_sum_lhs : Integrable (fun p => (∑ k : Fin m, ‖f k p‖ ^ 2) * (Δψ p * Real.exp (2 * ψ p))) volume := by
    convert integrable_finset_sum Finset.univ (fun k _ => hI_lhs k) using 1
    funext p; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
  have hI_sum_rhs : Integrable (fun p => (∑ k : Fin m, ‖fx k p + Complex.I * fy k p‖ ^ 2) * Real.exp (2 * ψ p)) volume := by
    simpa only [Finset.sum_mul] using integrable_finset_sum Finset.univ (fun k _ => hI_rhs k)
  have hI_sum_Dbar : Integrable (fun p => ∑ k : Fin m, ‖fx k p + Complex.I * fy k p‖ ^ 2) volume :=
    integrable_finset_sum Finset.univ (fun k _ => hDbar_int k)
  have hlhs_pw : ∀ p, (c₀ * τ) * ((∑ k : Fin m, ‖f k p‖ ^ 2) * Real.exp (2 * ψ p)) ≤
      (∑ k : Fin m, ‖f k p‖ ^ 2) * (Δψ p * Real.exp (2 * ψ p)) := fun p => by
    by_cases hf0 : ∑ k : Fin m, ‖f k p‖ ^ 2 = 0
    · rw [hf0]; simp
    · have hnorm_ge : ε ≤ ‖ofPair p‖ := by
        by_contra hlt; push_neg at hlt
        exact hf0 (Finset.sum_eq_zero fun k _ => by
          simp [f, hw_zero (ofPair p) (by rwa [Metric.mem_ball, dist_zero_right])])
      have hnorm_le : ‖ofPair p‖ ≤ R := by
        by_contra hgt; push_neg at hgt
        exact hf0 (Finset.sum_eq_zero fun k _ => by simp [f, hb_zero (ofPair p) hgt.le])
      have hsq_ge : ε ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 := by
        rw [← ofPair_norm_sq]; exact pow_le_pow_left₀ hε.le hnorm_ge 2
      have hsq_le : p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2 := by
        rw [← ofPair_norm_sq]; exact pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      have hΔ_ge : c₀ * τ ≤ Δψ p := by
        dsimp only [c₀, Δψ]
        have h1 : 1 ≤ lam * (p.1 ^ 2 + p.2 ^ 2) - 1 := by
          dsimp only [lam]; have : 2 ≤ (2 / ε ^ 2) * (p.1 ^ 2 + p.2 ^ 2) := by
            rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hε)]; linarith
          linarith
        have h2 := Real.exp_le_exp.2 (show -lam * R ^ 2 ≤ -lam * (p.1 ^ 2 + p.2 ^ 2) by nlinarith)
        calc 4 * lam * Real.exp (-lam * R ^ 2) * τ = (4 * τ * lam) * 1 * Real.exp (-lam * R ^ 2) := by ring
          _ ≤ (4 * τ * lam) * (lam * (p.1 ^ 2 + p.2 ^ 2) - 1) * Real.exp (-lam * (p.1 ^ 2 + p.2 ^ 2)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 (Real.exp_pos _).le (by positivity)
      have hnn : 0 ≤ (∑ k : Fin m, ‖f k p‖ ^ 2) * Real.exp (2 * ψ p) :=
        mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Real.exp_pos _).le
      have hmul := mul_le_mul_of_nonneg_right hΔ_ge hnn
      linarith only [hmul, show Δψ p * ((∑ k : Fin m, ‖f k p‖ ^ 2) * Real.exp (2 * ψ p)) =
          (∑ k : Fin m, ‖f k p‖ ^ 2) * (Δψ p * Real.exp (2 * ψ p)) by ring]
  let S₂ : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 < r₂ ^ 2}
  have hrhs_pw : ∀ p, (∑ k : Fin m, ‖fx k p + Complex.I * fy k p‖ ^ 2) * Real.exp (2 * ψ p) ≤
      C' * ((∑ k : Fin m, ‖f k p‖ ^ 2) * Real.exp (2 * ψ p)) +
      (∑ k : Fin m, ‖fx k p + Complex.I * fy k p‖ ^ 2) * Real.exp (2 * τ * Real.exp (-lam * r₂ ^ 2)) := fun p => by
    by_cases hp : p ∈ S₂
    · have hnorm_lt : ‖ofPair p‖ < r₂ := by
        have : ‖ofPair p‖ ^ 2 < r₂ ^ 2 := by rw [ofPair_norm_sq]; exact hp
        nlinarith [norm_nonneg (ofPair p)]
      have heq_k : ∀ k : Fin m, F k =ᶠ[𝓝 (ofPair p)] fun ζ => w ζ k := fun k =>
        Filter.eventually_of_mem (isOpen_ball.mem_nhds (by rwa [Metric.mem_ball, dist_zero_right]))
          fun ζ hζ => by
            have hb1 : bump ζ = 1 := bump.one_of_mem_closedBall (by
              rw [hb_in]; exact Metric.ball_subset_closedBall hζ)
            simp [F, hb1]
      have hcr_p : ∑ k : Fin m, ‖fx k p + Complex.I * fy k p‖ ^ 2 ≤ C' * ∑ k : Fin m, ‖f k p‖ ^ 2 := by
        have h1 := hw_cr (ofPair p) (by rw [Metric.mem_closedBall, dist_zero_right]; linarith)
        have hfd_eq : ∀ k, fderiv ℝ (F k) (ofPair p) = fderiv ℝ (fun ζ => w ζ k) (ofPair p) :=
          fun k => (heq_k k).fderiv_eq
        have hval_eq : ∀ k, f k p = w (ofPair p) k := fun k => (heq_k k).self_of_nhds
        simpa only [fx, fy, hfd_eq, hval_eq] using h1
      have hterm2_nn : 0 ≤ (∑ k : Fin m, ‖fx k p + Complex.I * fy k p‖ ^ 2) *
          Real.exp (2 * τ * Real.exp (-lam * r₂ ^ 2)) :=
        mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Real.exp_pos _).le
      linarith [mul_le_mul_of_nonneg_right hcr_p (Real.exp_pos (2 * ψ p)).le]
    · have hge : r₂ ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 := not_lt.1 hp
      have hψ_le : 2 * ψ p ≤ 2 * τ * Real.exp (-lam * r₂ ^ 2) := by
        dsimp only [ψ, gaussWeight]
        have := Real.exp_le_exp.2 (show -lam * (p.1 ^ 2 + p.2 ^ 2) ≤ -lam * r₂ ^ 2 by nlinarith)
        nlinarith
      have hterm1_nn : 0 ≤ C' * ((∑ k : Fin m, ‖f k p‖ ^ 2) * Real.exp (2 * ψ p)) :=
        mul_nonneg hC' (mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Real.exp_pos _).le)
      have hsum_nn : 0 ≤ ∑ k : Fin m, ‖fx k p + Complex.I * fy k p‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith only [hterm1_nn, mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hψ_le) hsum_nn]
  have hI_rhs_bound : Integrable (fun p =>
      C' * ((∑ k : Fin m, ‖f k p‖ ^ 2) * Real.exp (2 * ψ p)) +
      (∑ k : Fin m, ‖fx k p + Complex.I * fy k p‖ ^ 2) * Real.exp (2 * τ * Real.exp (-lam * r₂ ^ 2))) volume :=
    (hI_sum_w.const_mul C').add (hI_sum_Dbar.mul_const _)
  have h1 := MeasureTheory.integral_mono (hI_sum_w.const_mul (c₀ * τ)) hI_sum_lhs hlhs_pw
  have h2 := MeasureTheory.integral_mono hI_sum_rhs hI_rhs_bound hrhs_pw
  rw [MeasureTheory.integral_mul_left] at h1
  rw [MeasureTheory.integral_add (hI_sum_w.const_mul C') (hI_sum_Dbar.mul_const _),
    MeasureTheory.integral_mul_left, MeasureTheory.integral_mul_right] at h2
  have hcoeff : 1 ≤ c₀ * τ - C' := by
    have : C' + 1 ≤ c₀ * τ := ((div_le_iff₀ hc₀_pos).1 hτ).trans_eq (mul_comm _ _)
    linarith
  have hInt_nn : 0 ≤ ∫ p, (∑ k : Fin m, ‖f k p‖ ^ 2) * Real.exp (2 * ψ p) :=
    MeasureTheory.integral_nonneg fun p => mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Real.exp_pos _).le
  have hbound_all : ∫ p, (∑ k : Fin m, ‖f k p‖ ^ 2) * Real.exp (2 * ψ p) ≤
      K_en * Real.exp (2 * τ * Real.exp (-lam * r₂ ^ 2)) := by
    dsimp only [K_en]; nlinarith only [h1, h2, hsum_car, hcoeff, hInt_nn]
  have hS₁_meas : MeasurableSet S₁ :=
    (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).measurableSet
  have hres : ∫ p in S₁, (∑ k : Fin m, ‖f k p‖ ^ 2) * Real.exp (2 * ψ p) ≤
      ∫ p, (∑ k : Fin m, ‖f k p‖ ^ 2) * Real.exp (2 * ψ p) :=
    MeasureTheory.setIntegral_le_integral hI_sum_w (Filter.Eventually.of_forall fun p =>
      mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Real.exp_pos _).le)
  have hlow_S₁ : Real.exp (2 * τ * Real.exp (-lam * r₁ ^ 2)) * ∫ p in S₁, (∑ k : Fin m, ‖f k p‖ ^ 2) ≤
      ∫ p in S₁, (∑ k : Fin m, ‖f k p‖ ^ 2) * Real.exp (2 * ψ p) := by
    rw [← MeasureTheory.integral_mul_left]
    have hI_S₁ : IntegrableOn (fun p => ∑ k : Fin m, ‖f k p‖ ^ 2) S₁ volume :=
      (integrable_finset_sum Finset.univ fun k _ =>
        ((hf_cont k).norm.pow 2).integrable_of_hasCompactSupport (hcs_norm_sq k)).integrableOn
    refine MeasureTheory.setIntegral_mono_on (hI_S₁.const_mul _) hI_sum_w.integrableOn hS₁_meas fun p hp => ?_
    have hψ_ge : 2 * τ * Real.exp (-lam * r₁ ^ 2) ≤ 2 * ψ p := by
      dsimp only [ψ, gaussWeight]
      have hexp := Real.exp_le_exp.2 (show -lam * r₁ ^ 2 ≤ -lam * (p.1 ^ 2 + p.2 ^ 2) by
        nlinarith only [hlam_pos, show p.1 ^ 2 + p.2 ^ 2 < r₁ ^ 2 from hp])
      nlinarith only [hτ_pos, hexp]
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hψ_ge) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hdiv := (le_div_iff₀' (Real.exp_pos _)).2 (hlow_S₁.trans (hres.trans hbound_all))
  calc ∫ p in S₁, (∑ k : Fin m, ‖f k p‖ ^ 2)
      ≤ K_en * Real.exp (2 * τ * Real.exp (-lam * r₂ ^ 2)) / Real.exp (2 * τ * Real.exp (-lam * r₁ ^ 2)) := hdiv
    _ = K_en * Real.exp (-2 * τ * (Real.exp (-lam * r₁ ^ 2) - Real.exp (-lam * r₂ ^ 2))) := by
        rw [mul_div_assoc, ← Real.exp_sub]; congr 2; ring

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.UniqueContinuation
