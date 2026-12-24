import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Local holomorphic flow of a bounded holomorphic vector field on a disc

Picard iteration in complex time, with holomorphic dependence on the time and on
the initial value.
-/

noncomputable section
open Set Metric Complex Filter MeasureTheory
open scoped Topology Interval

namespace ImplicitAtlas.Full.DM.Impl.AutomorphismFlow

/-- The radial retraction onto the closed disc of radius `R`. -/
def ret (R : ℝ) (z : ℂ) : ℂ := ((R / max R ‖z‖ : ℝ) : ℂ) * z

lemma ret_continuous (R : ℝ) (hR : 0 < R) : Continuous (ret R) := by
  have h : Continuous (fun z : ℂ => R / max R ‖z‖) :=
    continuous_const.div (continuous_const.max continuous_norm)
      (fun z => (lt_of_lt_of_le hR (le_max_left _ _)).ne')
  exact (continuous_ofReal.comp h).mul continuous_id

lemma norm_ret_le (R : ℝ) (hR : 0 < R) (z : ℂ) : ‖ret R z‖ ≤ R := by
  have hm : 0 < max R ‖z‖ := lt_of_lt_of_le hR (le_max_left _ _)
  rw [ret, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hR.le hm.le),
    div_mul_eq_mul_div, div_le_iff₀ hm]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) hR.le

lemma ret_of_le (R : ℝ) (hR : 0 < R) (z : ℂ) (h : ‖z‖ ≤ R) : ret R z = z := by
  rw [ret, max_eq_left h, div_self hR.ne', Complex.ofReal_one, one_mul]

lemma norm_ret_sub_le (R : ℝ) (hR : 0 < R) (a b : ℂ) : ‖ret R a - ret R b‖ ≤ 2 * ‖a - b‖ := by
  obtain ⟨ma, hma⟩ : ∃ m, m = max R ‖a‖ := ⟨_, rfl⟩
  obtain ⟨mb, hmb⟩ : ∃ m, m = max R ‖b‖ := ⟨_, rfl⟩
  have ha0 : 0 < ma := hma ▸ lt_of_lt_of_le hR (le_max_left _ _)
  have hb0 : 0 < mb := hmb ▸ lt_of_lt_of_le hR (le_max_left _ _)
  have e : ret R a - ret R b =
      ((R / ma : ℝ) : ℂ) * (a - b) + ((R / ma - R / mb : ℝ) : ℂ) * b := by
    rw [ret, ret, ← hma, ← hmb]
    push_cast
    ring
  have h1 : ‖((R / ma : ℝ) : ℂ) * (a - b)‖ ≤ ‖a - b‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hR.le ha0.le)]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    rw [div_le_one ha0, hma]
    exact le_max_left _ _
  have h2 : ‖((R / ma - R / mb : ℝ) : ℂ) * b‖ ≤ ‖a - b‖ := by
    have e2 : R / ma - R / mb = (R / ma) * ((mb - ma) / mb) := by
      field_simp
      ring
    have h3 : |mb - ma| ≤ ‖a - b‖ := by
      rw [hma, hmb, max_comm R, max_comm R]
      refine (abs_max_sub_max_le_abs _ _ _).trans ?_
      rw [norm_sub_rev]
      exact abs_norm_sub_norm_le _ _
    have h4 : R / ma ≤ 1 := by
      rw [div_le_one ha0, hma]
      exact le_max_left _ _
    have h5 : ‖b‖ / mb ≤ 1 := by
      rw [div_le_one hb0, hmb]
      exact le_max_right _ _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, e2, abs_mul,
      _root_.abs_of_nonneg (div_nonneg hR.le ha0.le), abs_div, _root_.abs_of_pos hb0]
    have e3 : R / ma * (|mb - ma| / mb) * ‖b‖ = (R / ma) * (‖b‖ / mb) * |mb - ma| := by ring
    rw [e3]
    calc (R / ma) * (‖b‖ / mb) * |mb - ma| ≤ 1 * 1 * ‖a - b‖ := by
          refine mul_le_mul (mul_le_mul h4 h5 ?_ zero_le_one) h3 (abs_nonneg _) (by norm_num)
          exact div_nonneg (norm_nonneg _) hb0.le
      _ = ‖a - b‖ := by ring
  rw [e]
  exact (norm_add_le _ _).trans (by linarith)

/-- Differentiation under the integral sign for a continuous family of
holomorphic functions. -/
lemma hasDerivAt_param (U : Set ℂ) (hU : IsOpen U) (F : ℂ → ℝ → ℂ)
    (hF : Continuous (fun p : ℂ × ℝ => F p.1 p.2))
    (hd : ∀ s ∈ Icc (0:ℝ) 1, DifferentiableOn ℂ (fun z => F z s) U) (z0 : ℂ) (hz0 : z0 ∈ U) :
    IntervalIntegrable (fun s => deriv (fun z => F z s) z0) volume 0 1 ∧
      HasDerivAt (fun z => ∫ s in (0:ℝ)..1, F z s)
        (∫ s in (0:ℝ)..1, deriv (fun z => F z s) z0) z0 := by
  obtain ⟨ρ0, hρ0, hsub0⟩ := Metric.isOpen_iff.mp hU z0 hz0
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = ρ0 / 4 := ⟨_, rfl⟩
  have hρ : 0 < ρ := by rw [hρdef]; positivity
  have hsub : closedBall z0 (2 * ρ) ⊆ U := (closedBall_subset_ball (by rw [hρdef]; linarith)).trans hsub0
  obtain ⟨M, hM⟩ := ((isCompact_closedBall z0 (2 * ρ)).prod (isCompact_Icc (a := (0:ℝ)) (b := 1))
    ).exists_bound_of_continuousOn hF.continuousOn
  have hI : Ι (0:ℝ) 1 ⊆ Icc (0:ℝ) 1 := by
    rw [uIoc_of_le zero_le_one]
    exact Ioc_subset_Icc_self
  have hderiv : ∀ s ∈ Icc (0:ℝ) 1, ∀ z ∈ ball z0 ρ, ‖deriv (fun z => F z s) z‖ ≤ M / ρ := by
    intro s hs z hz
    have hsub' : closedBall z ρ ⊆ closedBall z0 (2 * ρ) := by
      intro u hu
      rw [mem_closedBall] at hu ⊢
      rw [mem_ball] at hz
      have := dist_triangle u z z0
      linarith
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ
      ⟨(hd s hs).mono ((ball_subset_closedBall.trans hsub').trans hsub), ?_⟩
      (fun u hu => hM (u, s) ⟨hsub' (sphere_subset_closedBall hu), hs⟩)
    rw [closure_ball z hρ.ne']
    exact (hd s hs).continuousOn.mono (hsub'.trans hsub)
  refine intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_lip (bound := fun _ => M / ρ) hρ
    (Eventually.of_forall fun z => ?_) ?_ ?_ (Eventually.of_forall fun s hs => ?_)
    intervalIntegrable_const (Eventually.of_forall fun s hs => ?_)
  · exact (hF.comp (continuous_const.prod_mk continuous_id)).aestronglyMeasurable
  · exact (hF.comp (continuous_const.prod_mk continuous_id)).intervalIntegrable _ _
  · have hc : Continuous (Function.uncurry (fun (s : ℝ) (z : ℂ) => F z s)) :=
      hF.comp (continuous_snd.prod_mk continuous_fst)
    exact ((measurable_deriv_with_param hc).comp
      (measurable_id.prod_mk measurable_const)).aestronglyMeasurable
  · have hs' := hI hs
    refine (convex_ball z0 ρ).lipschitzOnWith_of_nnnorm_deriv_le (fun z hz => ?_) (fun z hz => ?_)
    · refine (hd s hs').differentiableAt (hU.mem_nhds (hsub (ball_subset_closedBall
        (ball_subset_ball (by linarith) hz))))
    · rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_nnabs]
      exact (hderiv s hs' z hz).trans (le_abs_self _)
  · have hs' := hI hs
    exact ((hd s hs').differentiableAt (hU.mem_nhds hz0)).hasDerivAt

theorem exists_localFlow (V : ℂ → ℂ) (C L ε : ℝ) (hC : 0 ≤ C) (hL : 0 ≤ L) (hε : 0 < ε)
    (hεC : ε * C ≤ 1/8) (hεL : ε * (2 * L) ≤ 1/2)
    (hV : DifferentiableOn ℂ V (ball 0 (7/4)))
    (hb : ∀ z ∈ closedBall (0:ℂ) (3/2), ‖V z‖ ≤ C)
    (hlip : ∀ x ∈ closedBall (0:ℂ) (3/2), ∀ y ∈ closedBall (0:ℂ) (3/2),
      ‖V y - V x‖ ≤ L * ‖y - x‖) :
    ∃ Z : ℂ → ℂ → ℂ, Continuous (fun p : ℂ × ℂ => Z p.1 p.2) ∧ (∀ w, Z 0 w = w) ∧
      (∀ t w, ‖Z t w - w‖ ≤ 1/8) ∧
      (∀ w ∈ ball (0:ℂ) (11/8), ∀ t ∈ ball (0:ℂ) ε, HasDerivAt (fun t => Z t w) (V (Z t w)) t) ∧
      (∀ t ∈ ball (0:ℂ) ε, DifferentiableOn ℂ (Z t) (ball (0:ℂ) (11/8))) := by
  have h32 : (0:ℝ) < 3/2 := by norm_num
  have h3274 : closedBall (0:ℂ) (3/2) ⊆ ball (0:ℂ) (7/4) := closedBall_subset_ball (by norm_num)
  obtain ⟨W, hWdef⟩ : ∃ W : ℂ → ℂ, W = fun z => V (ret (3/2) z) := ⟨_, rfl⟩
  have hret : ∀ z, ret (3/2) z ∈ closedBall (0:ℂ) (3/2) := fun z =>
    mem_closedBall_zero_iff.mpr (norm_ret_le _ h32 z)
  have hWc : Continuous W := by
    rw [hWdef]
    exact hV.continuousOn.comp_continuous (ret_continuous _ h32) (fun z => h3274 (hret z))
  have hWb : ∀ z, ‖W z‖ ≤ C := fun z => by rw [hWdef]; exact hb _ (hret z)
  have hWL : ∀ a b, ‖W a - W b‖ ≤ 2 * L * ‖a - b‖ := by
    intro a b
    rw [hWdef]
    refine (hlip _ (hret b) _ (hret a)).trans ?_
    calc L * ‖ret (3/2) a - ret (3/2) b‖ ≤ L * (2 * ‖a - b‖) :=
          mul_le_mul_of_nonneg_left (norm_ret_sub_le _ h32 _ _) hL
      _ = 2 * L * ‖a - b‖ := by ring
  have hWV : ∀ z, ‖z‖ ≤ 3/2 → W z = V z := fun z hz => by rw [hWdef]; dsimp only; rw [ret_of_le _ h32 z hz]
  obtain ⟨c, hcdef⟩ : ∃ c : ℂ → ℂ, c = ret ε := ⟨_, rfl⟩
  have hcc : Continuous c := hcdef ▸ ret_continuous _ hε
  have hcn : ∀ t, ‖c t‖ ≤ ε := fun t => by rw [hcdef]; exact norm_ret_le _ hε t
  have hct : ∀ t ∈ ball (0:ℂ) ε, c t = t := fun t ht => by
    rw [hcdef]
    exact ret_of_le _ hε t (mem_ball_zero_iff.mp ht).le
  have hc0 : c 0 = 0 := hct 0 (mem_ball_self hε)
  obtain ⟨z, hz0, hzs⟩ : ∃ z : ℕ → ℂ → ℂ → ℂ, (∀ t w, z 0 t w = w) ∧
      ∀ n t w, z (n+1) t w = w + c t * ∫ s in (0:ℝ)..1, W (z n ((s:ℂ) * c t) w) :=
    ⟨fun n => Nat.rec (motive := fun _ => ℂ → ℂ → ℂ) (fun _ w => w)
      (fun _ f t w => w + c t * ∫ s in (0:ℝ)..1, W (f ((s:ℂ) * c t) w)) n,
      fun _ _ => rfl, fun _ _ _ => rfl⟩
  have hcont : ∀ n, Continuous (fun p : ℂ × ℂ => z n p.1 p.2) := by
    intro n
    induction n with
    | zero =>
      simp only [hz0]
      exact continuous_snd
    | succ n ih =>
      simp only [hzs]
      have h1 : Continuous (fun q : (ℂ × ℂ) × ℝ => W (z n ((q.2:ℂ) * c q.1.1) q.1.2)) :=
        hWc.comp (ih.comp (((continuous_ofReal.comp continuous_snd).mul
          (hcc.comp (continuous_fst.comp continuous_fst))).prod_mk
          (continuous_snd.comp continuous_fst)))
      exact continuous_snd.add ((hcc.comp continuous_fst).mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun (p : ℂ × ℂ) (s : ℝ) => W (z n ((s:ℂ) * c p.1) p.2)) h1 0 1))
  have hint : ∀ n t w, IntervalIntegrable (fun s : ℝ => W (z n ((s:ℂ) * c t) w)) volume 0 1 :=
    fun n t w => (hWc.comp ((hcont n).comp
      ((continuous_ofReal.mul continuous_const).prod_mk continuous_const))).intervalIntegrable _ _
  have hbd : ∀ (g : ℝ → ℂ) (M : ℝ), (∀ s, ‖g s‖ ≤ M) → ∀ t, ‖c t * ∫ s in (0:ℝ)..1, g s‖ ≤ ε * M := by
    intro g M hg t
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1) (C := M)
      (f := g) (fun s _ => hg s)
    rw [sub_zero, abs_one, mul_one] at h1
    rw [norm_mul]
    exact mul_le_mul (hcn t) h1 (norm_nonneg _) hε.le
  have hnear : ∀ n t w, ‖z n t w - w‖ ≤ 1/8 := by
    intro n t w
    cases n with
    | zero => rw [hz0, sub_self, norm_zero]; norm_num
    | succ n =>
      rw [hzs, add_sub_cancel_left]
      exact (hbd _ C (fun s => hWb _) t).trans hεC
  have hstep : ∀ n t w, ‖z (n+1) t w - z n t w‖ ≤ 1/8 * (1/2)^n := by
    intro n
    induction n with
    | zero =>
      intro t w
      rw [pow_zero, mul_one, hz0]
      exact hnear 1 t w
    | succ n ih =>
      intro t w
      rw [hzs (n+1), hzs n, add_sub_add_left_eq_sub, ← mul_sub,
        ← intervalIntegral.integral_sub (hint _ _ _) (hint _ _ _)]
      refine (hbd _ (2 * L * (1/8 * (1/2)^n)) (fun s => ?_) t).trans ?_
      · exact (hWL _ _).trans (mul_le_mul_of_nonneg_left (ih _ _) (by positivity))
      · calc ε * (2 * L * (1/8 * (1/2)^n)) = (ε * (2 * L)) * (1/8 * (1/2)^n) := by ring
          _ ≤ (1/2) * (1/8 * (1/2)^n) := mul_le_mul_of_nonneg_right hεL (by positivity)
          _ = 1/8 * (1/2)^(n+1) := by rw [pow_succ]; ring
  have hdist : ∀ t w n, dist (z n t w) (z (n+1) t w) ≤ 1/8 * (1/2)^n := fun t w n => by
    rw [dist_comm, dist_eq_norm]
    exact hstep n t w
  have hex : ∀ t w, ∃ x, Tendsto (fun n => z n t w) atTop (𝓝 x) := fun t w =>
    cauchySeq_tendsto_of_complete
      (cauchySeq_of_le_geometric (1/2) (1/8) (by norm_num) (hdist t w))
  choose Z hZ using hex
  have hrate : ∀ n t w, dist (z n t w) (Z t w) ≤ 1/4 * (1/2)^n := by
    intro n t w
    have h := dist_le_of_le_geometric_of_tendsto (1/2) (1/8) (by norm_num) (hdist t w) (hZ t w) n
    refine h.trans (le_of_eq ?_)
    ring
  have hsmall : ∀ δ > (0:ℝ), ∀ᶠ n : ℕ in atTop, 1/4 * (1/2 : ℝ)^n < δ := by
    intro δ hδ
    have h : Tendsto (fun n : ℕ => 1/4 * (1/2 : ℝ)^n) atTop (𝓝 0) := by
      have h' := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num)
        (by norm_num)).const_mul (1/4)
      rwa [mul_zero] at h'
    exact h.eventually_lt_const hδ
  have hunif : TendstoUniformly (fun n (p : ℂ × ℂ) => z n p.1 p.2) (fun p => Z p.1 p.2) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro δ hδ
    filter_upwards [hsmall δ hδ] with n hn p
    rw [dist_comm]
    exact lt_of_le_of_lt (hrate n _ _) hn
  have hZc : Continuous (fun p : ℂ × ℂ => Z p.1 p.2) :=
    hunif.continuous (Eventually.of_forall hcont)
  have hZnear : ∀ t w, ‖Z t w - w‖ ≤ 1/8 := fun t w =>
    le_of_tendsto ((hZ t w).sub_const w).norm (Eventually.of_forall fun n => hnear n t w)
  have hZint : ∀ t w, IntervalIntegrable (fun s : ℝ => W (Z ((s:ℂ) * c t) w)) volume 0 1 :=
    fun t w => (hWc.comp (hZc.comp
      ((continuous_ofReal.mul continuous_const).prod_mk continuous_const))).intervalIntegrable _ _
  have heq : ∀ t w, Z t w = w + c t * ∫ s in (0:ℝ)..1, W (Z ((s:ℂ) * c t) w) := by
    intro t w
    refine tendsto_nhds_unique ((hZ t w).comp (tendsto_add_atTop_nat 1)) ?_
    have e : (fun n => z n t w) ∘ (fun n => n + 1) =
        fun n => w + c t * ∫ s in (0:ℝ)..1, W (z n ((s:ℂ) * c t) w) := funext fun n => hzs n t w
    rw [e]
    refine (Tendsto.const_mul (c t) ?_).const_add w
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have hδ' : 0 < δ / (2 * L + 1) := div_pos hδ (by positivity)
    filter_upwards [hsmall _ hδ'] with n hn
    rw [dist_eq_norm, ← intervalIntegral.integral_sub (hint _ _ _) (hZint _ _)]
    have h1 : ∀ s : ℝ, ‖W (z n ((s:ℂ) * c t) w) - W (Z ((s:ℂ) * c t) w)‖ ≤
        2 * L * (δ / (2 * L + 1)) := fun s => by
      refine (hWL _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [← dist_eq_norm]
      exact (hrate n _ _).trans hn.le
    have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
      (f := fun s : ℝ => W (z n ((s:ℂ) * c t) w) - W (Z ((s:ℂ) * c t) w)) (fun s _ => h1 s)
    rw [sub_zero, abs_one, mul_one] at h2
    refine lt_of_le_of_lt h2 ?_
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    linarith
  have hZ0 : ∀ w, Z 0 w = w := fun w => by
    rw [heq, hc0, zero_mul, add_zero]
  -- holomorphy of the iterates
  have hin : ∀ (t w u : ℂ), w ∈ ball (0:ℂ) (11/8) → ‖u - w‖ ≤ 1/8 → ‖u‖ ≤ 3/2 := by
    intro t w u hw hu
    have := norm_le_norm_add_norm_sub' u w
    rw [mem_ball_zero_iff] at hw
    linarith
  have hmul : ∀ (s : ℝ), s ∈ Icc (0:ℝ) 1 → ∀ t ∈ ball (0:ℂ) ε, (s:ℂ) * t ∈ ball (0:ℂ) ε := by
    intro s hs t ht
    rw [mem_ball_zero_iff] at ht ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hs.2) ht
  have hVat : ∀ u : ℂ, ‖u‖ ≤ 3/2 → DifferentiableAt ℂ V u := fun u hu =>
    hV.differentiableAt (isOpen_ball.mem_nhds (h3274 (mem_closedBall_zero_iff.mpr hu)))
  have hhol : ∀ n, (∀ t ∈ ball (0:ℂ) ε, DifferentiableOn ℂ (z n t) (ball (0:ℂ) (11/8))) ∧
      (∀ w ∈ ball (0:ℂ) (11/8), DifferentiableOn ℂ (fun t => z n t w) (ball (0:ℂ) ε)) := by
    intro n
    induction n with
    | zero =>
      constructor
      · intro t _
        have e : z 0 t = fun w => w := funext (hz0 t)
        rw [e]
        exact differentiableOn_id
      · intro w _
        have e : (fun t => z 0 t w) = fun _ => w := funext fun t => hz0 t w
        rw [e]
        exact differentiableOn_const _
    | succ n ih =>
      constructor
      · intro t ht w0 hw0
        have hF : Continuous (fun p : ℂ × ℝ => W (z n ((p.2:ℂ) * t) p.1)) :=
          hWc.comp ((hcont n).comp (((continuous_ofReal.comp continuous_snd).mul
            continuous_const).prod_mk continuous_fst))
        have hd : ∀ s ∈ Icc (0:ℝ) 1, DifferentiableOn ℂ (fun w => W (z n ((s:ℂ) * t) w))
            (ball (0:ℂ) (11/8)) := by
          intro s hs
          have h1 : DifferentiableOn ℂ (fun w => V (z n ((s:ℂ) * t) w)) (ball (0:ℂ) (11/8)) := by
            intro w hw
            have hu := hin t w _ hw (hnear n ((s:ℂ) * t) w)
            exact ((hVat _ hu).comp w ((ih.1 _ (hmul s hs t ht)).differentiableAt
              (isOpen_ball.mem_nhds hw))).differentiableWithinAt
          exact h1.congr fun w hw => hWV _ (hin t w _ hw (hnear n _ w))
        have h := (hasDerivAt_param _ isOpen_ball _ hF hd w0 hw0).2
        have e : z (n+1) t = fun w => w + t * ∫ s in (0:ℝ)..1, W (z n ((s:ℂ) * t) w) :=
          funext fun w => by rw [hzs, hct t ht]
        rw [e]
        exact ((hasDerivAt_id w0).add (h.const_mul t)).differentiableAt.differentiableWithinAt
      · intro w hw t0 ht0
        have hF : Continuous (fun p : ℂ × ℝ => W (z n ((p.2:ℂ) * c p.1) w)) :=
          hWc.comp ((hcont n).comp (((continuous_ofReal.comp continuous_snd).mul
            (hcc.comp continuous_fst)).prod_mk continuous_const))
        have hd : ∀ s ∈ Icc (0:ℝ) 1, DifferentiableOn ℂ (fun t => W (z n ((s:ℂ) * c t) w))
            (ball (0:ℂ) ε) := by
          intro s hs
          have h1 : DifferentiableOn ℂ (fun t => V (z n ((s:ℂ) * t) w)) (ball (0:ℂ) ε) := by
            intro t ht
            have hu := hin t w _ hw (hnear n ((s:ℂ) * t) w)
            have h2 : DifferentiableAt ℂ (fun t => z n t w) ((s:ℂ) * t) :=
              (ih.2 w hw).differentiableAt (isOpen_ball.mem_nhds (hmul s hs t ht))
            exact ((hVat _ hu).comp t (h2.comp t
              (differentiableAt_id.const_mul (s:ℂ)))).differentiableWithinAt
          exact h1.congr fun t ht => by
            rw [hct t ht]
            exact hWV _ (hin t w _ hw (hnear n _ w))
        have h := (hasDerivAt_param _ isOpen_ball _ hF hd t0 ht0).2
        have e : (fun t => z (n+1) t w) =ᶠ[𝓝 t0]
            fun t => w + t * ∫ s in (0:ℝ)..1, W (z n ((s:ℂ) * c t) w) := by
          filter_upwards [isOpen_ball.mem_nhds ht0] with t ht
          rw [hzs, hct t ht]
        exact ((((hasDerivAt_id t0).mul h).const_add w).congr_of_eventuallyEq
          e).differentiableAt.differentiableWithinAt
  have hZw : ∀ t ∈ ball (0:ℂ) ε, DifferentiableOn ℂ (Z t) (ball (0:ℂ) (11/8)) := by
    intro t ht
    have h : TendstoUniformlyOn (fun n => z n t) (Z t) atTop (ball (0:ℂ) (11/8)) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro δ hδ
      filter_upwards [hsmall δ hδ] with n hn w _
      rw [dist_comm]
      exact lt_of_le_of_lt (hrate n _ _) hn
    exact h.tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun n => (hhol n).1 t ht) isOpen_ball
  have hZt : ∀ w ∈ ball (0:ℂ) (11/8), DifferentiableOn ℂ (fun t => Z t w) (ball (0:ℂ) ε) := by
    intro w hw
    have h : TendstoUniformlyOn (fun n t => z n t w) (fun t => Z t w) atTop (ball (0:ℂ) ε) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro δ hδ
      filter_upwards [hsmall δ hδ] with n hn t _
      rw [dist_comm]
      exact lt_of_le_of_lt (hrate n _ _) hn
    exact h.tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun n => (hhol n).2 w hw) isOpen_ball
  refine ⟨Z, hZc, hZ0, hZnear, fun w hw t ht => ?_, hZw⟩
  -- the differential equation
  obtain ⟨f, hfdef⟩ : ∃ f : ℂ → ℂ, f = fun t => V (Z t w) := ⟨_, rfl⟩
  have hZin : ∀ t, ‖Z t w‖ ≤ 3/2 := fun t => hin t w _ hw (hZnear t w)
  have hfd : DifferentiableOn ℂ f (ball (0:ℂ) ε) := by
    rw [hfdef]
    intro u hu
    exact ((hVat _ (hZin u)).comp u ((hZt w hw).differentiableAt
      (isOpen_ball.mem_nhds hu))).differentiableWithinAt
  have hf' : ContinuousOn (deriv f) (ball (0:ℂ) ε) :=
    ((hfd.analyticOnNhd isOpen_ball).deriv).continuousOn
  have hF : Continuous (fun p : ℂ × ℝ => W (Z ((p.2:ℂ) * c p.1) w)) :=
    hWc.comp (hZc.comp (((continuous_ofReal.comp continuous_snd).mul
      (hcc.comp continuous_fst)).prod_mk continuous_const))
  have hFf : ∀ s ∈ Icc (0:ℝ) 1, ∀ u ∈ ball (0:ℂ) ε, W (Z ((s:ℂ) * c u) w) = f ((s:ℂ) * u) := by
    intro s _ u hu
    rw [hct u hu, hfdef]
    exact hWV _ (hZin _)
  have hfat : ∀ u ∈ ball (0:ℂ) ε, HasDerivAt f (deriv f u) u := fun u hu =>
    (hfd.differentiableAt (isOpen_ball.mem_nhds hu)).hasDerivAt
  have hcomp : ∀ s ∈ Icc (0:ℝ) 1, ∀ u ∈ ball (0:ℂ) ε,
      HasDerivAt (fun u => f ((s:ℂ) * u)) (deriv f ((s:ℂ) * u) * (s:ℂ)) u := by
    intro s hs u hu
    have h1 : HasDerivAt (fun u : ℂ => (s:ℂ) * u) (s:ℂ) u := by
      simpa using (hasDerivAt_id u).const_mul (s:ℂ)
    exact (hfat _ (hmul s hs u hu)).comp u h1
  have hd : ∀ s ∈ Icc (0:ℝ) 1, DifferentiableOn ℂ (fun u => W (Z ((s:ℂ) * c u) w))
      (ball (0:ℂ) ε) := by
    intro s hs
    have h1 : DifferentiableOn ℂ (fun u => f ((s:ℂ) * u)) (ball (0:ℂ) ε) := fun u hu =>
      (hcomp s hs u hu).differentiableAt.differentiableWithinAt
    exact h1.congr fun u hu => hFf s hs u hu
  obtain ⟨hHi, hH⟩ := hasDerivAt_param _ isOpen_ball _ hF hd t ht
  have hI : [[(0:ℝ), 1]] = Icc (0:ℝ) 1 := uIcc_of_le zero_le_one
  have hHv : (∫ s in (0:ℝ)..1, W (Z ((s:ℂ) * c t) w)) = ∫ s in (0:ℝ)..1, f ((s:ℂ) * t) :=
    intervalIntegral.integral_congr fun s hs => hFf s (hI ▸ hs) t ht
  have hHd : (∫ s in (0:ℝ)..1, deriv (fun u => W (Z ((s:ℂ) * c u) w)) t) =
      ∫ s in (0:ℝ)..1, deriv f ((s:ℂ) * t) * (s:ℂ) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    have hs' : s ∈ Icc (0:ℝ) 1 := hI ▸ hs
    refine ((hcomp s hs' t ht).congr_of_eventuallyEq ?_).deriv
    filter_upwards [isOpen_ball.mem_nhds ht] with u hu using hFf s hs' u hu
  have hmaps : MapsTo (fun s : ℝ => (s:ℂ) * t) (Icc (0:ℝ) 1) (ball (0:ℂ) ε) :=
    fun s hs => hmul s hs t ht
  have hc1 : ContinuousOn (fun s : ℝ => f ((s:ℂ) * t)) (Icc (0:ℝ) 1) :=
    hfd.continuousOn.comp (continuous_ofReal.mul continuous_const).continuousOn hmaps
  have hc2 : ContinuousOn (fun s : ℝ => deriv f ((s:ℂ) * t) * (s:ℂ)) (Icc (0:ℝ) 1) :=
    (hf'.comp (continuous_ofReal.mul continuous_const).continuousOn hmaps).mul
      continuous_ofReal.continuousOn
  have hi1 : IntervalIntegrable (fun s : ℝ => f ((s:ℂ) * t)) volume 0 1 :=
    (hI.symm ▸ hc1).intervalIntegrable
  have hi2 : IntervalIntegrable (fun s : ℝ => deriv f ((s:ℂ) * t) * (s:ℂ)) volume 0 1 :=
    (hI.symm ▸ hc2).intervalIntegrable
  have hFTC : (∫ s in (0:ℝ)..1, (f ((s:ℂ) * t) + t * (deriv f ((s:ℂ) * t) * (s:ℂ)))) = f t := by
    have hder : ∀ s ∈ [[(0:ℝ), 1]], HasDerivAt (fun s : ℝ => (s:ℂ) * f ((s:ℂ) * t))
        (f ((s:ℂ) * t) + t * (deriv f ((s:ℂ) * t) * (s:ℂ))) s := by
      intro s hs
      have hs' : s ∈ Icc (0:ℝ) 1 := hI ▸ hs
      have h1 : HasDerivAt (fun u : ℂ => u * t) t (s:ℂ) := by
        simpa using (hasDerivAt_id (s:ℂ)).mul_const t
      have h2 := (hasDerivAt_id (s:ℂ)).mul ((hfat _ (hmul s hs' t ht)).comp (s:ℂ) h1)
      have h3 := h2.comp_ofReal
      refine h3.congr_deriv ?_
      simp only [Function.comp_apply, id_eq]
      ring
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hi1.add (hi2.const_mul t))
    rw [h]
    simp
  have hG := ((hasDerivAt_id t).mul hH).const_add w
  have e : (fun u => Z u w) =ᶠ[𝓝 t]
      fun u => w + u * ∫ s in (0:ℝ)..1, W (Z ((s:ℂ) * c u) w) := by
    filter_upwards [isOpen_ball.mem_nhds ht] with u hu
    conv_lhs => rw [heq u w]
    rw [hct u hu]
  refine (hG.congr_of_eventuallyEq e).congr_deriv ?_
  rw [hHv, hHd, one_mul, id_eq, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add hi1 (hi2.const_mul t), hFTC, hfdef]

end ImplicitAtlas.Full.DM.Impl.AutomorphismFlow
