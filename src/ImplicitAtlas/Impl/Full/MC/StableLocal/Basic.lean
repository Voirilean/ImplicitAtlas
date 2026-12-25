import Mathlib

/-!
# Local stable manifold theorem in diagonal coordinates

Lyapunov–Perron method (Teschl, *Ordinary Differential Equations and Dynamical Systems*, §9).
The integral equation is solved on bounded continuous curves `ℝ →ᵇ E` which are constant on
negative times.  The sup-norm estimate shows that the solution is bounded by its initial stable
component, and smooth dependence follows from the inverse function theorem, since the composition
operator of a smooth map on `ℝ →ᵇ E` is smooth when `E` is finite dimensional.
-/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff BoundedContinuousFunction NNReal

namespace ImplicitAtlas.Impl.Full.MC.StableLocal

/-! ## The composition operator -/

section Composition

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- Pointwise application of a bounded family of linear maps. -/
def mulOp (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (F : Type) [NormedAddCommGroup F]
    [NormedSpace ℝ F] :
    (ℝ →ᵇ (E →L[ℝ] F)) →L[ℝ] (ℝ →ᵇ E) →L[ℝ] (ℝ →ᵇ F) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun (A : ℝ →ᵇ (E →L[ℝ] F)) (h : ℝ →ᵇ E) =>
        BoundedContinuousFunction.ofNormedAddCommGroup (fun t => A t (h t))
          (A.continuous.clm_apply h.continuous) (‖A‖ * ‖h‖) (fun t =>
            ((A t).le_opNorm (h t)).trans (mul_le_mul (A.norm_coe_le_norm t)
              (h.norm_coe_le_norm t) (norm_nonneg (h t)) (norm_nonneg A))))
      (fun _ _ _ => by ext; simp) (fun _ _ _ => by ext; simp)
      (fun _ _ _ => by ext; simp) (fun _ _ _ => by ext; simp))
    1 (fun A h => by
      rw [one_mul]
      refine (BoundedContinuousFunction.norm_le
        (mul_nonneg (norm_nonneg A) (norm_nonneg h))).mpr fun t => ?_
      exact ((A t).le_opNorm (h t)).trans
        (mul_le_mul (A.norm_coe_le_norm t) (h.norm_coe_le_norm t) (norm_nonneg _)
          (norm_nonneg _)))

/-- Composition with a continuous map. -/
def compOp {F : Type} [NormedAddCommGroup F] (f : E → F) (hf : Continuous f) (γ : ℝ →ᵇ E) :
    ℝ →ᵇ F :=
  ⟨⟨fun t => f (γ t), hf.comp γ.continuous⟩, by
    obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp
      ((isCompact_closedBall (0 : E) ‖γ‖).image hf).isBounded
    exact ⟨C, fun s t => hC
      (mem_image_of_mem f (mem_closedBall_zero_iff.mpr (γ.norm_coe_le_norm s)))
      (mem_image_of_mem f (mem_closedBall_zero_iff.mpr (γ.norm_coe_le_norm t)))⟩⟩

theorem hasFDerivAt_compOp {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F)
    (hf : Continuous f) (hf1 : ContDiff ℝ 1 f) (γ : ℝ →ᵇ E) :
    HasFDerivAt (compOp f hf)
      (mulOp E F (compOp (fderiv ℝ f) (hf1.continuous_fderiv le_rfl) γ)) γ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have huc := (isCompact_closedBall (0 : E) (‖γ‖ + 1)).uniformContinuousOn_of_continuous
    (hf1.continuous_fderiv le_rfl).continuousOn
  obtain ⟨δ, hδ, hsub⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ →ᵇ E) (lt_min hδ one_pos)] with h hh
  rw [mem_ball_zero_iff] at hh
  refine (BoundedContinuousFunction.norm_le (mul_nonneg hε.le (norm_nonneg h))).mpr fun s => ?_
  have hmem : γ s + h s ∈ Metric.ball (γ s) (min δ 1) := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact (h.norm_coe_le_norm s).trans_lt hh
  have hsubset : ∀ x ∈ Metric.ball (γ s) (min δ 1), x ∈ Metric.closedBall (0 : E) (‖γ‖ + 1) := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    rw [mem_closedBall_zero_iff]
    have h1 := norm_le_norm_add_norm_sub' x (γ s)
    have h2 := γ.norm_coe_le_norm s
    have h3 := min_le_right δ 1
    linarith
  have hbound : ∀ x ∈ Metric.ball (γ s) (min δ 1), ‖fderiv ℝ f x - fderiv ℝ f (γ s)‖ ≤ ε := by
    intro x hx
    have h1 := hsub x (hsubset x hx) (γ s)
      (hsubset _ (Metric.mem_ball_self (lt_min hδ one_pos)))
      (lt_of_lt_of_le (Metric.mem_ball.mp hx) (min_le_left _ _))
    rw [dist_eq_norm] at h1
    exact h1.le
  have key := (convex_ball (γ s) (min δ 1)).norm_image_sub_le_of_norm_fderiv_le'
    (φ := fderiv ℝ f (γ s)) (fun x _ => (hf1.differentiable le_rfl) x) hbound
    (Metric.mem_ball_self (lt_min hδ one_pos)) hmem
  rw [add_sub_cancel_left] at key
  show ‖f (γ s + h s) - f (γ s) - (fderiv ℝ f (γ s)) (h s)‖ ≤ ε * ‖h‖
  exact key.trans (mul_le_mul_of_nonneg_left (h.norm_coe_le_norm s) hε.le)

theorem contDiff_compOp (n : ℕ) : ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (hf : ContDiff ℝ ∞ f), ContDiff ℝ n (compOp f hf.continuous) := by
  induction n with
  | zero =>
    intro F _ _ f hf
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun γ =>
      (hasFDerivAt_compOp f hf.continuous (hf.of_le (by exact_mod_cast le_top)) γ).continuousAt
  | succ n ih =>
    intro F _ _ f hf
    have hf1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast le_top)
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun γ => (hasFDerivAt_compOp f hf.continuous hf1 γ).differentiableAt,
      fun h => absurd h (WithTop.natCast_ne_top n), ?_⟩
    have hD : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by exact_mod_cast le_rfl)
    have hfd : fderiv ℝ (compOp f hf.continuous) =
        fun γ => mulOp E F (compOp (fderiv ℝ f) hD.continuous γ) :=
      funext fun γ => (hasFDerivAt_compOp f hf.continuous hf1 γ).fderiv
    rw [hfd]
    exact (mulOp E F).contDiff.comp (ih (E →L[ℝ] F) (fderiv ℝ f) hD)

theorem contDiff_compOp_top {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F)
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (compOp f hf.continuous) :=
  contDiff_infty.mpr fun n => contDiff_compOp n F f hf

end Composition

/-! ## The two scalar integral operators -/

def stableInt (a : ℝ) (g : ℝ → ℝ) (τ : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..τ, Real.exp (-(a * (τ - s))) * g s

def unstableInt (b : ℝ) (g : ℝ → ℝ) (τ : ℝ) : ℝ :=
  ∫ u in Ioi (0 : ℝ), Real.exp (-(b * u)) * g (τ + u)

theorem stableInt_eq (a : ℝ) (g : ℝ → ℝ) (τ : ℝ) :
    stableInt a g τ = Real.exp (-(a * τ)) * ∫ s in (0 : ℝ)..τ, Real.exp (a * s) * g s := by
  rw [stableInt, ← intervalIntegral.integral_const_mul]
  congr 1
  funext s
  rw [← mul_assoc, ← Real.exp_add]
  ring_nf

theorem continuous_stableInt (a : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous (stableInt a g) := by
  have h : Continuous
      (fun τ => Real.exp (-(a * τ)) * ∫ s in (0 : ℝ)..τ, Real.exp (a * s) * g s) := by
    refine Continuous.mul (by fun_prop) ?_
    have hc : Continuous (fun s => Real.exp (a * s) * g s) := by fun_prop
    exact intervalIntegral.continuous_primitive (fun u v => hc.intervalIntegrable u v) 0
  exact h.congr fun τ => (stableInt_eq a g τ).symm

theorem integral_exp_sub {a : ℝ} (ha : a ≠ 0) (c τ : ℝ) :
    ∫ s in c..τ, Real.exp (-(a * (τ - s))) = (1 - Real.exp (-(a * (τ - c)))) / a := by
  have h : ∀ s ∈ uIcc c τ, HasDerivAt (fun s => Real.exp (-(a * (τ - s))) / a)
      (Real.exp (-(a * (τ - s)))) s := by
    intro s _
    have h1 : HasDerivAt (fun s => -(a * (τ - s))) a s := by
      have := (((hasDerivAt_id s).const_sub τ).const_mul a).neg
      simpa using this
    have := (h1.exp).div_const a
    rwa [mul_div_cancel_right₀ _ ha] at this
  have hc : Continuous (fun s => Real.exp (-(a * (τ - s)))) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h (hc.intervalIntegrable _ _)]
  simp [sub_div]

theorem abs_integral_exp_mul_le {a M c τ : ℝ} (ha : 0 < a) {g : ℝ → ℝ} (hg : Continuous g)
    (hτ : c ≤ τ) (hM : ∀ s ∈ Icc c τ, |g s| ≤ M) :
    |∫ s in c..τ, Real.exp (-(a * (τ - s))) * g s| ≤
      M * ((1 - Real.exp (-(a * (τ - c)))) / a) := by
  have hc1 : Continuous (fun s => ‖Real.exp (-(a * (τ - s))) * g s‖) := by fun_prop
  have hc2 : Continuous (fun s => M * Real.exp (-(a * (τ - s)))) := by fun_prop
  calc |∫ s in c..τ, Real.exp (-(a * (τ - s))) * g s|
      = ‖∫ s in c..τ, Real.exp (-(a * (τ - s))) * g s‖ := rfl
    _ ≤ ∫ s in c..τ, ‖Real.exp (-(a * (τ - s))) * g s‖ :=
      intervalIntegral.norm_integral_le_integral_norm hτ
    _ ≤ ∫ s in c..τ, M * Real.exp (-(a * (τ - s))) := by
      refine intervalIntegral.integral_mono_on hτ (hc1.intervalIntegrable _ _)
        (hc2.intervalIntegrable _ _) fun s hs => ?_
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp, mul_comm]
      exact mul_le_mul_of_nonneg_right (hM s hs) (Real.exp_pos _).le
    _ = M * ((1 - Real.exp (-(a * (τ - c)))) / a) := by
      rw [intervalIntegral.integral_const_mul, integral_exp_sub ha.ne']

theorem abs_stableInt_le {a M τ : ℝ} (ha : 0 < a) {g : ℝ → ℝ} (hg : Continuous g)
    (hτ : 0 ≤ τ) (hM : ∀ s, |g s| ≤ M) :
    |stableInt a g τ| ≤ M * ((1 - Real.exp (-(a * τ))) / a) := by
  have h := abs_integral_exp_mul_le ha hg hτ (fun s _ => hM s)
  rwa [sub_zero] at h

theorem integrableOn_unstable {b M : ℝ} (hb : 0 < b) {g : ℝ → ℝ} (hg : Continuous g)
    (hM : ∀ s, |g s| ≤ M) (τ c : ℝ) :
    IntegrableOn (fun u => Real.exp (-(b * u)) * g (τ + u)) (Ioi c) := by
  have h : IntegrableOn (fun u => M * Real.exp (-b * u)) (Ioi c) :=
    (exp_neg_integrableOn_Ioi c hb).const_mul M
  have hc : Continuous (fun u => Real.exp (-(b * u)) * g (τ + u)) := by fun_prop
  refine Integrable.mono' h hc.aestronglyMeasurable (ae_of_all _ fun u => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp, mul_comm, neg_mul]
  exact mul_le_mul_of_nonneg_right (hM _) (Real.exp_pos _).le

theorem integral_exp_Ioi {b : ℝ} (hb : 0 < b) :
    ∫ u in Ioi (0 : ℝ), Real.exp (-(b * u)) = 1 / b := by
  have h := integral_comp_mul_left_Ioi (fun x => Real.exp (-x)) 0 hb
  simp only [mul_zero, smul_eq_mul] at h
  rw [h, integral_exp_neg_Ioi_zero, mul_one, one_div]

theorem integrableOn_exp_const {b M : ℝ} (hb : 0 < b) :
    IntegrableOn (fun u => M * Real.exp (-(b * u))) (Ioi 0) := by
  have h : IntegrableOn (fun u => M * Real.exp (-b * u)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 hb).const_mul M
  simpa only [neg_mul] using h

theorem abs_unstableInt_le {b M τ : ℝ} (hb : 0 < b) {g : ℝ → ℝ}
    (hM : ∀ u, 0 < u → |g (τ + u)| ≤ M) : |unstableInt b g τ| ≤ M / b := by
  calc |unstableInt b g τ| = ‖∫ u in Ioi (0 : ℝ), Real.exp (-(b * u)) * g (τ + u)‖ := rfl
    _ ≤ ∫ u in Ioi (0 : ℝ), M * Real.exp (-(b * u)) := by
      refine norm_integral_le_of_norm_le (integrableOn_exp_const hb) ?_
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun u hu => ?_)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp, mul_comm]
      exact mul_le_mul_of_nonneg_right (hM u hu) (Real.exp_pos _).le
    _ = M / b := by
      rw [integral_mul_left, integral_exp_Ioi hb]
      ring

theorem continuous_unstableInt {b M : ℝ} (hb : 0 < b) {g : ℝ → ℝ} (hg : Continuous g)
    (hM : ∀ s, |g s| ≤ M) : Continuous (unstableInt b g) := by
  refine continuous_of_dominated (bound := fun u => M * Real.exp (-(b * u)))
    (fun τ => ?_) (fun τ => ae_of_all _ fun u => ?_) (integrableOn_exp_const hb)
    (ae_of_all _ fun u => by fun_prop)
  · have hc : Continuous (fun u => Real.exp (-(b * u)) * g (τ + u)) := by fun_prop
    exact hc.aestronglyMeasurable
  · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM _) (Real.exp_pos _).le

theorem tendsto_stableInt {a M : ℝ} (ha : 0 < a) {g : ℝ → ℝ} (hg : Continuous g)
    (h0 : Tendsto g atTop (𝓝 0)) : Tendsto (stableInt a g) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T0, hT0⟩ := Metric.tendsto_atTop.mp h0 (a * ε / 2) (by positivity)
  set T := max T0 0 with hT
  have h1 : Tendsto (fun τ => Real.exp (-(a * (τ - T))) * |stableInt a g T|) atTop (𝓝 0) := by
    have h2 : Tendsto (fun τ => Real.exp (-(a * (τ - T)))) atTop (𝓝 0) := by
      refine Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_
      refine Tendsto.const_mul_atTop ha ?_
      simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-T) tendsto_id
    simpa using h2.mul_const |stableInt a g T|
  obtain ⟨T1, hT1⟩ := Metric.tendsto_atTop.mp h1 (ε / 2) (by positivity)
  refine ⟨max T T1, fun τ hτ => ?_⟩
  have hTτ : T ≤ τ := le_trans (le_max_left _ _) hτ
  have hint : ∀ u v : ℝ, IntervalIntegrable (fun s => Real.exp (-(a * (τ - s))) * g s)
      volume u v := fun u v => by
    have hc : Continuous (fun s => Real.exp (-(a * (τ - s))) * g s) := by fun_prop
    exact hc.intervalIntegrable u v
  have hsplit : stableInt a g τ = Real.exp (-(a * (τ - T))) * stableInt a g T +
      ∫ s in T..τ, Real.exp (-(a * (τ - s))) * g s := by
    rw [stableInt, ← intervalIntegral.integral_add_adjacent_intervals (hint 0 T) (hint T τ),
      stableInt, ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [← mul_assoc, ← Real.exp_add]
    ring_nf
  have h2 : |∫ s in T..τ, Real.exp (-(a * (τ - s))) * g s| ≤ ε / 2 := by
    have h3 := abs_integral_exp_mul_le ha hg hTτ (M := a * ε / 2) (fun s hs => by
      have h4 := hT0 s (le_trans (le_max_left _ _) hs.1)
      rw [Real.dist_eq, sub_zero] at h4
      exact h4.le)
    refine h3.trans ?_
    have e : a * ε / 2 * ((1 - Real.exp (-(a * (τ - T)))) / a) =
        ε / 2 * (1 - Real.exp (-(a * (τ - T)))) := by
      field_simp
      ring
    rw [e]
    have h5 := Real.exp_pos (-(a * (τ - T)))
    nlinarith
  have h3 := hT1 τ (le_trans (le_max_right _ _) hτ)
  rw [Real.dist_eq, sub_zero] at h3 ⊢
  rw [abs_of_nonneg (by positivity)] at h3
  rw [hsplit]
  refine (abs_add _ _).trans_lt ?_
  rw [abs_mul, Real.abs_exp]
  linarith

theorem tendsto_unstableInt {b : ℝ} (hb : 0 < b) {g : ℝ → ℝ}
    (h0 : Tendsto g atTop (𝓝 0)) : Tendsto (unstableInt b g) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp h0 (b * ε / 2) (by positivity)
  refine ⟨T, fun τ hτ => ?_⟩
  rw [Real.dist_eq, sub_zero]
  have h1 := abs_unstableInt_le (b := b) (M := b * ε / 2) (τ := τ) (g := g) hb (fun u hu => by
    have h2 := hT (τ + u) (by linarith)
    rw [Real.dist_eq, sub_zero] at h2
    exact h2.le)
  refine h1.trans_lt ?_
  rw [div_lt_iff₀ hb]
  nlinarith

theorem integral_Ioi_sub_interval {f : ℝ → ℝ} (hf : ∀ c, IntegrableOn f (Ioi c)) (t : ℝ) :
    (∫ s in Ioi (0 : ℝ), f s) - ∫ s in (0 : ℝ)..t, f s = ∫ s in Ioi t, f s := by
  have key : ∀ u v : ℝ, u ≤ v →
      ∫ s in Ioi u, f s = (∫ s in u..v, f s) + ∫ s in Ioi v, f s := by
    intro u v huv
    rw [intervalIntegral.integral_of_le huv,
      ← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        ((hf u).mono_set Ioc_subset_Ioi_self) (hf v), Ioc_union_Ioi_eq_Ioi huv]
  rcases le_total 0 t with h | h
  · rw [key 0 t h]
    ring
  · rw [key t 0 h, intervalIntegral.integral_symm t 0]
    ring

theorem unstableInt_eq {b M : ℝ} (hb : 0 < b) {g : ℝ → ℝ} (hg : Continuous g)
    (hM : ∀ s, |g s| ≤ M) (t : ℝ) :
    unstableInt b g t = Real.exp (b * t) *
      ((∫ s in Ioi (0 : ℝ), Real.exp (-(b * s)) * g s) -
        ∫ s in (0 : ℝ)..t, Real.exp (-(b * s)) * g s) := by
  have hI : ∀ c, IntegrableOn (fun s => Real.exp (-(b * s)) * g s) (Ioi c) := fun c => by
    simpa only [zero_add] using integrableOn_unstable hb hg hM 0 c
  have h1 : unstableInt b g t =
      Real.exp (b * t) * ∫ s in Ioi t, Real.exp (-(b * s)) * g s := by
    have h2 := (measurePreserving_add_right (volume : Measure ℝ) t).setIntegral_preimage_emb
      (measurableEmbedding_addRight t) (fun s => Real.exp (-(b * s)) * g s) (Ioi t)
    rw [preimage_add_const_Ioi, sub_self] at h2
    rw [← h2, ← integral_mul_left]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    show Real.exp (-(b * u)) * g (t + u) =
      Real.exp (b * t) * (Real.exp (-(b * (u + t))) * g (u + t))
    rw [← mul_assoc, ← Real.exp_add, add_comm t u]
    ring_nf
  rw [h1, integral_Ioi_sub_interval hI t]

theorem hasDerivAt_stablePart (a : ℝ) {g : ℝ → ℝ} (hg : Continuous g) (x0 t : ℝ) :
    HasDerivAt (fun t => Real.exp (-(a * t)) * x0 + stableInt a g t)
      (-a * (Real.exp (-(a * t)) * x0 + stableInt a g t) + g t) t := by
  have h0 : HasDerivAt (fun t => Real.exp (-(a * t))) (Real.exp (-(a * t)) * -a) t := by
    have h : HasDerivAt (fun t => -(a * t)) (-a) t := by
      simpa using ((hasDerivAt_id t).const_mul a).neg
    exact h.exp
  have h1 : HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, Real.exp (a * s) * g s)
      (Real.exp (a * t) * g t) t := by
    have hc : Continuous (fun s => Real.exp (a * s) * g s) := by fun_prop
    exact (hc.integral_hasStrictDerivAt 0 t).hasDerivAt
  have h2 := (h0.mul_const x0).add (h0.mul h1)
  refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_deriv ?_
  · show Real.exp (-(a * s)) * x0 + stableInt a g s =
      Real.exp (-(a * s)) * x0 +
        Real.exp (-(a * s)) * ∫ u in (0 : ℝ)..s, Real.exp (a * u) * g u
    rw [stableInt_eq]
  · rw [stableInt_eq]
    have h3 : Real.exp (-(a * t)) * Real.exp (a * t) = 1 := by
      rw [← Real.exp_add]; simp
    linear_combination (g t) * h3

theorem hasDerivAt_unstablePart {b M : ℝ} (hb : 0 < b) {g : ℝ → ℝ} (hg : Continuous g)
    (hM : ∀ s, |g s| ≤ M) (t : ℝ) :
    HasDerivAt (fun t => -unstableInt b g t) (b * (-unstableInt b g t) + g t) t := by
  set J := ∫ s in Ioi (0 : ℝ), Real.exp (-(b * s)) * g s with hJ
  have h0 : HasDerivAt (fun t => Real.exp (b * t)) (Real.exp (b * t) * b) t := by
    have h : HasDerivAt (fun t => b * t) b t := by
      simpa using (hasDerivAt_id t).const_mul b
    exact h.exp
  have h1 : HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, Real.exp (-(b * s)) * g s)
      (Real.exp (-(b * t)) * g t) t := by
    have hc : Continuous (fun s => Real.exp (-(b * s)) * g s) := by fun_prop
    exact (hc.integral_hasStrictDerivAt 0 t).hasDerivAt
  have h2 := (h0.mul (h1.const_sub J)).neg
  have heq : ∀ s, -unstableInt b g s =
      -(Real.exp (b * s) * (J - ∫ u in (0 : ℝ)..s, Real.exp (-(b * u)) * g u)) := fun s => by
    rw [unstableInt_eq hb hg hM]
  refine (h2.congr_of_eventuallyEq (Eventually.of_forall heq)).congr_deriv ?_
  rw [heq]
  have h3 : Real.exp (b * t) * Real.exp (-(b * t)) = 1 := by
    rw [← Real.exp_add]; simp
  linear_combination (g t) * h3

/-! ## The linear operators on curves -/

variable {k m : ℕ}

/-- The phase space. -/
abbrev Ph (k m : ℕ) : Type := (Fin k → ℝ) × (Fin m → ℝ)

theorem abs_fst_le (g : ℝ →ᵇ Ph k m) (i : Fin k) (s : ℝ) : |(g s).1 i| ≤ ‖g‖ :=
  ((norm_le_pi_norm (g s).1 i).trans (norm_fst_le (g s))).trans (g.norm_coe_le_norm s)

theorem abs_snd_le (g : ℝ →ᵇ Ph k m) (j : Fin m) (s : ℝ) : |(g s).2 j| ≤ ‖g‖ :=
  ((norm_le_pi_norm (g s).2 j).trans (norm_snd_le (g s))).trans (g.norm_coe_le_norm s)

theorem continuous_comp_fst (g : ℝ →ᵇ Ph k m) (i : Fin k) : Continuous fun s => (g s).1 i :=
  (continuous_apply i).comp (continuous_fst.comp g.continuous)

theorem continuous_comp_snd (g : ℝ →ᵇ Ph k m) (j : Fin m) : Continuous fun s => (g s).2 j :=
  (continuous_apply j).comp (continuous_snd.comp g.continuous)

def greenFun (a : Fin k → ℝ) (b : Fin m → ℝ) (g : ℝ →ᵇ Ph k m) (t : ℝ) : Ph k m :=
  (fun i => stableInt (a i) (fun s => (g s).1 i) (max t 0),
    fun j => -unstableInt (b j) (fun s => (g s).2 j) (max t 0))

theorem continuous_greenFun (a : Fin k → ℝ) (b : Fin m → ℝ) (hb : ∀ j, 0 < b j)
    (g : ℝ →ᵇ Ph k m) : Continuous (greenFun a b g) := by
  have hmax : Continuous (fun t : ℝ => max t 0) := continuous_id.max continuous_const
  refine Continuous.prod_mk (continuous_pi fun i => ?_) (continuous_pi fun j => ?_)
  · exact (continuous_stableInt (a i) (continuous_comp_fst g i)).comp hmax
  · exact ((continuous_unstableInt (hb j) (continuous_comp_snd g j)
      (abs_snd_le g j)).comp hmax).neg

theorem norm_greenFun_le (a : Fin k → ℝ) (b : Fin m → ℝ) {c : ℝ} (hc : 0 < c)
    (hca : ∀ i, c ≤ a i) (hcb : ∀ j, c ≤ b j) (g : ℝ →ᵇ Ph k m) (t : ℝ) :
    ‖greenFun a b g t‖ ≤ ‖g‖ / c := by
  have h0 : 0 ≤ ‖g‖ / c := div_nonneg (norm_nonneg g) hc.le
  refine norm_prod_le_iff.mpr ⟨(pi_norm_le_iff_of_nonneg h0).mpr fun i => ?_,
    (pi_norm_le_iff_of_nonneg h0).mpr fun j => ?_⟩
  · have ha : 0 < a i := lt_of_lt_of_le hc (hca i)
    refine (abs_stableInt_le ha (continuous_comp_fst g i) (le_max_right t 0)
      (abs_fst_le g i)).trans ?_
    have h1 : (1 - Real.exp (-(a i * max t 0))) / a i ≤ 1 / c :=
      div_le_div₀ zero_le_one (by linarith [Real.exp_pos (-(a i * max t 0))]) hc (hca i)
    exact (mul_le_mul_of_nonneg_left h1 (norm_nonneg g)).trans_eq (by ring)
  · have hbj : 0 < b j := lt_of_lt_of_le hc (hcb j)
    show ‖-unstableInt (b j) (fun s => (g s).2 j) (max t 0)‖ ≤ ‖g‖ / c
    rw [norm_neg]
    refine (abs_unstableInt_le hbj (fun u _ => abs_snd_le g j _)).trans ?_
    exact div_le_div_of_nonneg_left (norm_nonneg g) hc (hcb j)

theorem greenFun_add (a : Fin k → ℝ) (b : Fin m → ℝ) (hb : ∀ j, 0 < b j)
    (g h : ℝ →ᵇ Ph k m) (t : ℝ) :
    greenFun a b (g + h) t = greenFun a b g t + greenFun a b h t := by
  refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
  · have hint : ∀ f : ℝ →ᵇ Ph k m, IntervalIntegrable
        (fun s => Real.exp (-(a i * (max t 0 - s))) * (f s).1 i) volume 0 (max t 0) := by
      intro f
      have hf := continuous_comp_fst f i
      have hc : Continuous (fun s => Real.exp (-(a i * (max t 0 - s))) * (f s).1 i) := by
        fun_prop
      exact hc.intervalIntegrable _ _
    show stableInt (a i) (fun s => ((g + h) s).1 i) (max t 0) =
      stableInt (a i) (fun s => (g s).1 i) (max t 0) +
        stableInt (a i) (fun s => (h s).1 i) (max t 0)
    unfold stableInt
    rw [← intervalIntegral.integral_add (hint g) (hint h)]
    congr 1
    funext s
    exact mul_add _ _ _
  · have hint : ∀ f : ℝ →ᵇ Ph k m, IntegrableOn
        (fun u => Real.exp (-(b j * u)) * (f (max t 0 + u)).2 j) (Ioi 0) := fun f =>
      integrableOn_unstable (hb j) (continuous_comp_snd f j) (abs_snd_le f j) _ _
    show -unstableInt (b j) (fun s => ((g + h) s).2 j) (max t 0) =
      -unstableInt (b j) (fun s => (g s).2 j) (max t 0) +
        -unstableInt (b j) (fun s => (h s).2 j) (max t 0)
    rw [← neg_add]
    congr 1
    unfold unstableInt
    rw [← integral_add (hint g) (hint h)]
    congr 1
    funext u
    exact mul_add _ _ _

theorem greenFun_smul (a : Fin k → ℝ) (b : Fin m → ℝ) (r : ℝ) (g : ℝ →ᵇ Ph k m) (t : ℝ) :
    greenFun a b (r • g) t = r • greenFun a b g t := by
  refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
  · show stableInt (a i) (fun s => r * (g s).1 i) (max t 0) =
      r * stableInt (a i) (fun s => (g s).1 i) (max t 0)
    unfold stableInt
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext s
    ring
  · show -unstableInt (b j) (fun s => r * (g s).2 j) (max t 0) =
      r * -unstableInt (b j) (fun s => (g s).2 j) (max t 0)
    rw [mul_neg]
    congr 1
    unfold unstableInt
    rw [← integral_mul_left]
    congr 1
    funext u
    ring

/-- The Lyapunov–Perron integral operator. -/
def greenOp (a : Fin k → ℝ) (b : Fin m → ℝ) (hb : ∀ j, 0 < b j) {c : ℝ} (hc : 0 < c)
    (hca : ∀ i, c ≤ a i) (hcb : ∀ j, c ≤ b j) : (ℝ →ᵇ Ph k m) →L[ℝ] (ℝ →ᵇ Ph k m) :=
  LinearMap.mkContinuous
    { toFun := fun g => BoundedContinuousFunction.ofNormedAddCommGroup (greenFun a b g)
        (continuous_greenFun a b hb g) (‖g‖ / c) (norm_greenFun_le a b hc hca hcb g)
      map_add' := fun g h => by
        ext1 t
        exact greenFun_add a b hb g h t
      map_smul' := fun r g => by
        ext1 t
        exact greenFun_smul a b r g t }
    (1 / c) (fun g => by
      refine (BoundedContinuousFunction.norm_le (mul_nonneg (by positivity)
        (norm_nonneg g))).mpr fun t => ?_
      exact (norm_greenFun_le a b hc hca hcb g t).trans_eq (by ring))

theorem norm_greenOp_le (a : Fin k → ℝ) (b : Fin m → ℝ) (hb : ∀ j, 0 < b j) {c : ℝ} (hc : 0 < c)
    (hca : ∀ i, c ≤ a i) (hcb : ∀ j, c ≤ b j) (g : ℝ →ᵇ Ph k m) :
    ‖greenOp a b hb hc hca hcb g‖ ≤ ‖g‖ / c :=
  (BoundedContinuousFunction.norm_le (div_nonneg (norm_nonneg g) hc.le)).mpr
    (norm_greenFun_le a b hc hca hcb g)

def expFun (a : Fin k → ℝ) (x : Fin k → ℝ) (t : ℝ) : Ph k m :=
  (fun i => Real.exp (-(a i * max t 0)) * x i, 0)

theorem norm_expFun_le (a : Fin k → ℝ) (ha : ∀ i, 0 ≤ a i) (x : Fin k → ℝ) (t : ℝ) :
    ‖(expFun a x t : Ph k m)‖ ≤ ‖x‖ := by
  refine norm_prod_le_iff.mpr ⟨(pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i => ?_, ?_⟩
  · show ‖Real.exp (-(a i * max t 0)) * x i‖ ≤ ‖x‖
    have h1 : Real.exp (-(a i * max t 0)) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_nonpos]
      exact mul_nonneg (ha i) (le_max_right t 0)
    rw [norm_mul, Real.norm_eq_abs, Real.abs_exp]
    exact (mul_le_mul h1 (norm_le_pi_norm x i) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  · show ‖(0 : Fin m → ℝ)‖ ≤ ‖x‖
    rw [norm_zero]
    exact norm_nonneg x

/-- The linear part of the Lyapunov–Perron equation. -/
def expOp (a : Fin k → ℝ) (ha : ∀ i, 0 ≤ a i) : (Fin k → ℝ) →L[ℝ] (ℝ →ᵇ Ph k m) :=
  LinearMap.mkContinuous
    { toFun := fun x => BoundedContinuousFunction.ofNormedAddCommGroup
        (expFun a x : ℝ → Ph k m) (by
          have hmax : Continuous (fun t : ℝ => max t 0) := continuous_id.max continuous_const
          exact Continuous.prod_mk (continuous_pi fun i =>
            (Real.continuous_exp.comp (continuous_const.mul hmax).neg).mul continuous_const)
            continuous_const) ‖x‖ (norm_expFun_le a ha x)
      map_add' := fun x y => by
        ext1 t
        refine Prod.ext (funext fun i => ?_) ?_
        · exact mul_add _ _ _
        · exact (add_zero (0 : Fin m → ℝ)).symm
      map_smul' := fun r x => by
        ext1 t
        refine Prod.ext (funext fun i => ?_) ?_
        · exact mul_left_comm _ _ _
        · exact (smul_zero r).symm }
    1 (fun x => by
      rw [one_mul]
      exact (BoundedContinuousFunction.norm_le (norm_nonneg x)).mpr (norm_expFun_le a ha x))

theorem exists_lower (a : Fin k → ℝ) (b : Fin m → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) :
    ∃ c > (0 : ℝ), (∀ i, c ≤ a i) ∧ ∀ j, c ≤ b j := by
  have hne : (insert (1 : ℝ) (Finset.univ.image a ∪ Finset.univ.image b)).Nonempty :=
    Finset.insert_nonempty _ _
  refine ⟨Finset.min' _ hne, ?_, fun i => Finset.min'_le _ _ ?_, fun j => Finset.min'_le _ _ ?_⟩
  · have h := Finset.min'_mem _ hne
    rcases Finset.mem_insert.mp h with h | h
    · rw [h]; exact one_pos
    · rcases Finset.mem_union.mp h with h | h
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
        rw [← hi]; exact ha i
      · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
        rw [← hj]; exact hb j
  · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image_of_mem a (Finset.mem_univ i)))
  · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image_of_mem b (Finset.mem_univ j)))

/-! ## The stable manifold -/

set_option maxHeartbeats 1600000 in
theorem proved :
    ∀ (k m : ℕ) (a : Fin k → ℝ) (b : Fin m → ℝ), (∀ i, 0 < a i) → (∀ j, 0 < b j) →
    ∀ R : (Fin k → ℝ) × (Fin m → ℝ) → (Fin k → ℝ) × (Fin m → ℝ),
      ContDiff ℝ ∞ R → R 0 = 0 → fderiv ℝ R 0 = 0 →
      ∀ V : (Fin k → ℝ) × (Fin m → ℝ) → (Fin k → ℝ) × (Fin m → ℝ),
        (∀ z, V z = ((fun i => -(a i) * z.1 i), (fun j => b j * z.2 j)) + R z) →
        ∃ r > (0 : ℝ), ∃ h : (Fin k → ℝ) → (Fin m → ℝ),
          ContDiff ℝ ∞ h ∧ h 0 = 0 ∧ fderiv ℝ h 0 = 0 ∧
          (∀ x : Fin k → ℝ, ‖x‖ < r → ∃ γ : ℝ → (Fin k → ℝ) × (Fin m → ℝ),
            γ 0 = (x, h x) ∧
            (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt γ (V (γ t)) (Ici 0) t) ∧
            (∀ t ∈ Ici (0 : ℝ), (γ t).2 = h (γ t).1 ∧ ‖(γ t).1‖ < r) ∧
            Tendsto γ atTop (𝓝 0)) ∧
          (∃ ε > (0 : ℝ), ∀ γ : ℝ → (Fin k → ℝ) × (Fin m → ℝ),
            (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt γ (V (γ t)) (Ici 0) t) →
            (∀ t ∈ Ici (0 : ℝ), ‖γ t‖ < ε) →
            ‖(γ 0).1‖ < r ∧ (γ 0).2 = h (γ 0).1) := by
  intro k m a b ha hb R hR hR0 hDR V hV
  obtain ⟨c, hc, hca, hcb⟩ := exists_lower a b ha hb
  have hR1 : ContDiff ℝ 1 R := hR.of_le (by exact_mod_cast le_top)
  have hDRc : Continuous (fderiv ℝ R) := hR1.continuous_fderiv le_rfl
  obtain ⟨ρ, hρ, hsmall⟩ : ∃ ρ > (0 : ℝ), ∀ z : Ph k m, ‖z‖ ≤ ρ → ‖fderiv ℝ R z‖ ≤ c / 2 := by
    have h0 : Tendsto (fun z => ‖fderiv ℝ R z‖) (𝓝 0) (𝓝 0) := by
      have := (hDRc.tendsto 0).norm
      rwa [hDR, norm_zero] at this
    have h1 := h0.eventually (gt_mem_nhds (show (0 : ℝ) < c / 2 by positivity))
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp h1
    exact ⟨δ / 2, by positivity, fun z hz => (h (by rw [dist_zero_right]; linarith)).le⟩
  have hLip : ∀ z w : Ph k m, ‖z‖ ≤ ρ → ‖w‖ ≤ ρ → ‖R z - R w‖ ≤ c / 2 * ‖z - w‖ := by
    intro z w hz hw
    exact (convex_closedBall (0 : Ph k m) ρ).norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => (hR1.differentiable le_rfl) x)
      (fun x hx => hsmall x (mem_closedBall_zero_iff.mp hx))
      (mem_closedBall_zero_iff.mpr hw) (mem_closedBall_zero_iff.mpr hz)
  set N : (ℝ →ᵇ Ph k m) → (ℝ →ᵇ Ph k m) := compOp R hR.continuous with hNdef
  set G : (ℝ →ᵇ Ph k m) →L[ℝ] (ℝ →ᵇ Ph k m) := greenOp a b hb hc hca hcb with hGdef
  set E : (Fin k → ℝ) →L[ℝ] (ℝ →ᵇ Ph k m) := expOp a (fun i => (ha i).le) with hEdef
  have hG : ∀ g, ‖G g‖ ≤ ‖g‖ / c := norm_greenOp_le a b hb hc hca hcb
  have hNsub : ∀ γ β : ℝ →ᵇ Ph k m, ‖γ‖ ≤ ρ → ‖β‖ ≤ ρ → ‖N γ - N β‖ ≤ c / 2 * ‖γ - β‖ := by
    intro γ β hγ hβ
    refine (BoundedContinuousFunction.norm_le (mul_nonneg (by positivity)
      (norm_nonneg _))).mpr fun t => ?_
    refine (hLip (γ t) (β t) ((γ.norm_coe_le_norm t).trans hγ)
      ((β.norm_coe_le_norm t).trans hβ)).trans ?_
    exact mul_le_mul_of_nonneg_left ((γ - β).norm_coe_le_norm t) (by positivity)
  have hNnorm : ∀ γ : ℝ →ᵇ Ph k m, ‖γ‖ ≤ ρ → ‖N γ‖ ≤ c / 2 * ‖γ‖ := by
    intro γ hγ
    refine (BoundedContinuousFunction.norm_le (mul_nonneg (by positivity)
      (norm_nonneg _))).mpr fun t => ?_
    have h1 := hLip (γ t) 0 ((γ.norm_coe_le_norm t).trans hγ) (by rw [norm_zero]; exact hρ.le)
    rw [hR0, sub_zero, sub_zero] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (γ.norm_coe_le_norm t) (by positivity))
  have hcontr0 : ∀ (x : Fin k → ℝ) (γ β : ℝ →ᵇ Ph k m), ‖γ‖ ≤ ρ → ‖β‖ ≤ ρ →
      ‖(E x + G (N γ)) - (E x + G (N β))‖ ≤ 1 / 2 * ‖γ - β‖ := by
    intro x γ β hγ hβ
    rw [add_sub_add_left_eq_sub, ← map_sub]
    refine (hG _).trans ?_
    rw [div_le_iff₀ hc]
    exact (hNsub γ β hγ hβ).trans_eq (by ring)
  -- existence
  have hex : ∀ x : Fin k → ℝ, ‖x‖ ≤ ρ → ∃ γ : ℝ →ᵇ Ph k m,
      (‖γ‖ ≤ ‖x‖ ∧ Tendsto (⇑γ) atTop (𝓝 0)) ∧ E x + G (N γ) = γ := by
    intro x hx
    set S : Set (ℝ →ᵇ Ph k m) := {γ | ‖γ‖ ≤ ‖x‖} ∩ {γ | Tendsto (⇑γ) atTop (𝓝 0)} with hS
    have hclosed : IsClosed S := by
      refine IsClosed.inter (isClosed_le continuous_norm continuous_const) ?_
      refine isClosed_of_closure_subset fun γ hγ => ?_
      rw [mem_setOf_eq, Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨β, hβ, hd⟩ := Metric.mem_closure_iff.mp hγ (ε / 2) (by positivity)
      obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hβ (ε / 2) (by positivity)
      refine ⟨T, fun t ht => ?_⟩
      calc dist (γ t) 0 ≤ dist (γ t) (β t) + dist (β t) 0 := dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt
          ((BoundedContinuousFunction.dist_coe_le_dist t).trans hd.le) (hT t ht)
        _ = ε := by ring
    have hmaps : MapsTo (fun γ => E x + G (N γ)) S S := by
      intro γ hγ
      have hγn : ‖γ‖ ≤ ‖x‖ := hγ.1
      have hγ0 : Tendsto (⇑γ) atTop (𝓝 0) := hγ.2
      have hN1 : ‖N γ‖ ≤ c / 2 * ‖x‖ :=
        (hNnorm γ (hγn.trans hx)).trans (mul_le_mul_of_nonneg_left hγn (by positivity))
      have hNa : ∀ d : ℝ, c ≤ d → ‖N γ‖ / d ≤ ‖x‖ := by
        intro d hd
        rw [div_le_iff₀ (lt_of_lt_of_le hc hd), mul_comm ‖x‖ d]
        exact hN1.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg x))
      constructor
      · refine (BoundedContinuousFunction.norm_le (norm_nonneg x)).mpr fun t => ?_
        refine norm_prod_le_iff.mpr ⟨(pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i => ?_,
          (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun j => ?_⟩
        · show ‖Real.exp (-(a i * max t 0)) * x i +
              stableInt (a i) (fun u => (N γ u).1 i) (max t 0)‖ ≤ ‖x‖
          have h1 := abs_stableInt_le (ha i) (continuous_comp_fst (N γ) i) (le_max_right t 0)
            (abs_fst_le (N γ) i)
          have h2 : Real.exp (-(a i * max t 0)) ≤ 1 := by
            rw [Real.exp_le_one_iff, neg_nonpos]
            exact mul_nonneg (ha i).le (le_max_right t 0)
          have h3 : ‖Real.exp (-(a i * max t 0)) * x i‖ ≤
              Real.exp (-(a i * max t 0)) * ‖x‖ := by
            rw [norm_mul, Real.norm_eq_abs (Real.exp _), Real.abs_exp]
            exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x i) (Real.exp_pos _).le
          have h4 : ‖N γ‖ * ((1 - Real.exp (-(a i * max t 0))) / a i) ≤
              ‖x‖ * (1 - Real.exp (-(a i * max t 0))) := by
            have e : ‖N γ‖ * ((1 - Real.exp (-(a i * max t 0))) / a i) =
                ‖N γ‖ / a i * (1 - Real.exp (-(a i * max t 0))) := by ring
            rw [e]
            exact mul_le_mul_of_nonneg_right (hNa _ (hca i)) (by linarith)
          refine (norm_add_le _ _).trans ?_
          rw [Real.norm_eq_abs (stableInt _ _ _)]
          linarith
        · show ‖(0 : ℝ) + -unstableInt (b j) (fun u => (N γ u).2 j) (max t 0)‖ ≤ ‖x‖
          rw [zero_add, norm_neg]
          exact (abs_unstableInt_le (hb j) (fun u _ => abs_snd_le (N γ) j _)).trans
            (hNa _ (hcb j))
      · have hN0 : Tendsto (⇑(N γ)) atTop (𝓝 0) := by
          have h1 := (hR.continuous.tendsto 0).comp hγ0
          rwa [hR0] at h1
        have hmax : Tendsto (fun t : ℝ => max t 0) atTop atTop :=
          tendsto_atTop_mono (fun t => le_max_left t 0) tendsto_id
        have h1 : Tendsto (fun t : ℝ => (expFun a x t : Ph k m)) atTop (𝓝 0) := by
          refine Tendsto.prod_mk_nhds (tendsto_pi_nhds.mpr fun i => ?_) tendsto_const_nhds
          have h2 : Tendsto (fun t : ℝ => Real.exp (-(a i * max t 0))) atTop (𝓝 0) :=
            Real.tendsto_exp_neg_atTop_nhds_zero.comp (hmax.const_mul_atTop (ha i))
          simpa using h2.mul_const (x i)
        have h2 : Tendsto (fun t : ℝ => greenFun a b (N γ) t) atTop (𝓝 0) := by
          refine Tendsto.prod_mk_nhds (tendsto_pi_nhds.mpr fun i => ?_)
            (tendsto_pi_nhds.mpr fun j => ?_)
          · have h3 : Tendsto (fun s => (N γ s).1 i) atTop (𝓝 0) :=
              tendsto_pi_nhds.mp ((continuous_fst.tendsto (0 : Ph k m)).comp hN0) i
            exact (tendsto_stableInt (M := 0) (ha i) (continuous_comp_fst (N γ) i) h3).comp hmax
          · have h3 : Tendsto (fun s => (N γ s).2 j) atTop (𝓝 0) :=
              tendsto_pi_nhds.mp ((continuous_snd.tendsto (0 : Ph k m)).comp hN0) j
            have h4 := ((tendsto_unstableInt (hb j) h3).comp hmax).neg
            rwa [neg_zero] at h4
        have h3 := h1.add h2
        rw [add_zero] at h3
        exact h3
    have hcontr : ContractingWith (1 / 2 : ℝ≥0) (hmaps.restrict _ S S) := by
      refine ⟨by rw [div_lt_one two_pos]; exact one_lt_two,
        LipschitzWith.of_dist_le_mul fun u v => ?_⟩
      rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
      have h1 := hcontr0 x u.1 v.1 (u.2.1.trans hx) (v.2.1.trans hx)
      simpa using h1
    have h0 : (0 : ℝ →ᵇ Ph k m) ∈ S := by
      refine ⟨?_, ?_⟩
      · show ‖(0 : ℝ →ᵇ Ph k m)‖ ≤ ‖x‖
        rw [norm_zero]; exact norm_nonneg x
      · exact tendsto_const_nhds
    obtain ⟨y, hy, hfix, -, -⟩ :=
      hcontr.exists_fixedPoint' hclosed.isComplete hmaps h0 (edist_ne_top _ _)
    exact ⟨y, ⟨hy.1, hy.2⟩, hfix⟩
  choose φ0 hφ0 hfix0 using hex
  set φ : (Fin k → ℝ) → (ℝ →ᵇ Ph k m) := fun x => if h : ‖x‖ ≤ ρ then φ0 x h else 0 with hφdef
  have hφ : ∀ x, ‖x‖ ≤ ρ → (‖φ x‖ ≤ ‖x‖ ∧ Tendsto (⇑(φ x)) atTop (𝓝 0)) ∧
      E x + G (N (φ x)) = φ x := by
    intro x hx
    have e : φ x = φ0 x hx := dif_pos hx
    rw [e]
    exact ⟨hφ0 x hx, hfix0 x hx⟩
  clear_value φ
  have huniq : ∀ (x : Fin k → ℝ) (γ : ℝ →ᵇ Ph k m), ‖x‖ ≤ ρ → ‖γ‖ ≤ ρ →
      E x + G (N γ) = γ → γ = φ x := by
    intro x γ hx hγ hfix
    have h1 := hcontr0 x γ (φ x) hγ ((hφ x hx).1.1.trans hx)
    rw [hfix, (hφ x hx).2] at h1
    have h2 : ‖γ - φ x‖ ≤ 0 := by linarith
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h2)
  have hφlip : ∀ x y : Fin k → ℝ, ‖x‖ ≤ ρ → ‖y‖ ≤ ρ → ‖φ x - φ y‖ ≤ 2 * ‖x - y‖ := by
    intro x y hx hy
    have e : φ x - φ y = E (x - y) + ((E 0 + G (N (φ x))) - (E 0 + G (N (φ y)))) := by
      conv_lhs => rw [← (hφ x hx).2, ← (hφ y hy).2]
      rw [map_sub, map_zero, zero_add, zero_add]
      abel
    have h1 := hcontr0 0 (φ x) (φ y) ((hφ x hx).1.1.trans hx) ((hφ y hy).1.1.trans hy)
    have h2 : ‖E (x - y)‖ ≤ ‖x - y‖ :=
      (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
        (norm_expFun_le a (fun i => (ha i).le) (x - y))
    have h3 := congrArg norm e
    have h4 := norm_add_le (E (x - y)) ((E 0 + G (N (φ x))) - (E 0 + G (N (φ y))))
    linarith
  -- smooth dependence
  have hNsm : ContDiff ℝ ∞ N := contDiff_compOp_top R hR
  have hφsm : ∀ x0 : Fin k → ℝ, ‖x0‖ < ρ → ContDiffAt ℝ ∞ φ x0 := by
    intro x0 hx0
    have hγ0 : ‖φ x0‖ ≤ ρ := (hφ x0 hx0.le).1.1.trans hx0.le
    set Ψ : (Fin k → ℝ) × (ℝ →ᵇ Ph k m) → (Fin k → ℝ) × (ℝ →ᵇ Ph k m) :=
      fun p => (p.1, p.2 - E p.1 - G (N p.2)) with hΨdef
    have hΨ : ContDiff ℝ ∞ Ψ :=
      contDiff_fst.prod ((contDiff_snd.sub (E.contDiff.comp contDiff_fst)).sub
        (G.contDiff.comp (hNsm.comp contDiff_snd)))
    set M : (ℝ →ᵇ Ph k m) →L[ℝ] (ℝ →ᵇ Ph k m) :=
      mulOp (Ph k m) (Ph k m) (compOp (fderiv ℝ R) hDRc (φ x0)) with hMdef
    set K : (ℝ →ᵇ Ph k m) →L[ℝ] (ℝ →ᵇ Ph k m) := G.comp M with hKdef
    have hK1 : ‖K‖ < 1 := by
      have h1 : ‖K‖ ≤ 1 / 2 := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w => ?_
        have h2 : ‖M w‖ ≤ c / 2 * ‖w‖ := by
          refine (BoundedContinuousFunction.norm_le (mul_nonneg (by positivity)
            (norm_nonneg _))).mpr fun t => ?_
          refine ((fderiv ℝ R (φ x0 t)).le_opNorm (w t)).trans ?_
          exact mul_le_mul (hsmall _ (((φ x0).norm_coe_le_norm t).trans hγ0))
            (w.norm_coe_le_norm t) (norm_nonneg _) (by positivity)
        refine (hG (M w)).trans ?_
        rw [div_le_iff₀ hc]
        exact h2.trans_eq (by ring)
      linarith
    set eu : (ℝ →ᵇ Ph k m) ≃L[ℝ] (ℝ →ᵇ Ph k m) :=
      ContinuousLinearEquiv.ofUnit (Units.oneSub K hK1) with heudef
    have heu : ∀ w, eu w = w - K w := fun w => rfl
    set e : ((Fin k → ℝ) × (ℝ →ᵇ Ph k m)) ≃L[ℝ] ((Fin k → ℝ) × (ℝ →ᵇ Ph k m)) :=
      ContinuousLinearEquiv.equivOfInverse
        ((ContinuousLinearMap.fst ℝ (Fin k → ℝ) (ℝ →ᵇ Ph k m)).prod
          ((eu : (ℝ →ᵇ Ph k m) →L[ℝ] (ℝ →ᵇ Ph k m)).comp
            (ContinuousLinearMap.snd ℝ (Fin k → ℝ) (ℝ →ᵇ Ph k m)) -
            E.comp (ContinuousLinearMap.fst ℝ (Fin k → ℝ) (ℝ →ᵇ Ph k m))))
        ((ContinuousLinearMap.fst ℝ (Fin k → ℝ) (ℝ →ᵇ Ph k m)).prod
          ((eu.symm : (ℝ →ᵇ Ph k m) →L[ℝ] (ℝ →ᵇ Ph k m)).comp
            (ContinuousLinearMap.snd ℝ (Fin k → ℝ) (ℝ →ᵇ Ph k m) +
              E.comp (ContinuousLinearMap.fst ℝ (Fin k → ℝ) (ℝ →ᵇ Ph k m)))))
        (fun p => Prod.ext rfl (by
          show eu.symm ((eu p.2 - E p.1) + E p.1) = p.2
          rw [sub_add_cancel, eu.symm_apply_apply]))
        (fun q => Prod.ext rfl (by
          show eu (eu.symm (q.2 + E q.1)) - E q.1 = q.2
          rw [eu.apply_symm_apply, add_sub_cancel_right])) with hedef
    have hder : HasFDerivAt Ψ
        (e : ((Fin k → ℝ) × (ℝ →ᵇ Ph k m)) →L[ℝ] ((Fin k → ℝ) × (ℝ →ᵇ Ph k m)))
        (x0, φ x0) := by
      have hN' : HasFDerivAt N M (φ x0) := hasFDerivAt_compOp R hR.continuous hR1 (φ x0)
      have h2 := hN'.comp (x0, φ x0)
        (hasFDerivAt_snd (𝕜 := ℝ) (E := Fin k → ℝ) (p := (x0, φ x0)))
      have h3 := (hasFDerivAt_fst (𝕜 := ℝ) (E := Fin k → ℝ) (p := (x0, φ x0))).prod
        (((hasFDerivAt_snd (𝕜 := ℝ) (E := Fin k → ℝ) (p := (x0, φ x0))).sub
          (E.hasFDerivAt.comp (x0, φ x0) hasFDerivAt_fst)).sub
          (G.hasFDerivAt.comp (x0, φ x0) h2))
      refine h3.congr_fderiv (ContinuousLinearMap.ext fun p => Prod.ext rfl ?_)
      show p.2 - E p.1 - G (M p.2) = (p.2 - G (M p.2)) - E p.1
      abel
    have hcd : ContDiffAt ℝ ∞ Ψ (x0, φ x0) := hΨ.contDiffAt
    have h1 : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
    have hinv := hcd.to_localInverse hder h1
    have hsrc : (x0, φ x0) ∈ (hcd.toPartialHomeomorph Ψ hder h1).source :=
      hcd.mem_toPartialHomeomorph_source hder h1
    have hΨfix : ∀ x, ‖x‖ ≤ ρ → Ψ (x, φ x) = (x, 0) := by
      intro x hx
      refine Prod.ext rfl ?_
      show φ x - E x - G (N (φ x)) = 0
      rw [sub_sub, (hφ x hx).2, sub_self]
    have hcont : ContinuousAt φ x0 := by
      rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨min (ε / 3) (ρ - ‖x0‖), lt_min (by positivity) (by linarith), fun x hx => ?_⟩
      have h2 := lt_of_lt_of_le hx (min_le_right _ _)
      have h4 := lt_of_lt_of_le hx (min_le_left _ _)
      rw [dist_eq_norm] at h2 h4
      have hx1 : ‖x‖ ≤ ρ := by
        have := norm_le_norm_add_norm_sub' x x0
        linarith
      rw [dist_eq_norm]
      have := hφlip x x0 hx1 hx0.le
      have := norm_nonneg (x - x0)
      linarith
    have hev : ∀ᶠ x in 𝓝 x0, φ x = (hcd.localInverse hder h1 (x, 0)).2 := by
      have hpair : ContinuousAt (fun x => (x, φ x)) x0 := continuousAt_id.prod hcont
      have h5 : ∀ᶠ x in 𝓝 x0, (x, φ x) ∈ (hcd.toPartialHomeomorph Ψ hder h1).source :=
        hpair.preimage_mem_nhds
          ((hcd.toPartialHomeomorph Ψ hder h1).open_source.mem_nhds hsrc)
      have h6 : ∀ᶠ x in 𝓝 x0, ‖x‖ < ρ :=
        (isOpen_lt continuous_norm continuous_const).mem_nhds hx0
      filter_upwards [h5, h6] with x h5 h6
      have h7 : (hcd.toPartialHomeomorph Ψ hder h1) (x, φ x) = (x, 0) := hΨfix x h6.le
      have h8 := (hcd.toPartialHomeomorph Ψ hder h1).left_inv h5
      rw [h7] at h8
      show φ x = ((hcd.toPartialHomeomorph Ψ hder h1).symm (x, 0)).2
      rw [h8]
    have h9 : ContDiffAt ℝ ∞ (fun x => (hcd.localInverse hder h1 (x, 0)).2) x0 := by
      rw [hΨfix x0 hx0.le] at hinv
      have hpair : ContDiffAt ℝ ∞
          (fun x : Fin k → ℝ => ((x, 0) : (Fin k → ℝ) × (ℝ →ᵇ Ph k m))) x0 :=
        contDiffAt_id.prod contDiffAt_const
      exact (hinv.comp x0 hpair).snd
    exact h9.congr_of_eventuallyEq hev
  -- the fixed points solve the differential equation
  have hODE : ∀ (x : Fin k → ℝ) (γ : ℝ →ᵇ Ph k m), E x + G (N γ) = γ →
      ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (⇑γ) (V (γ t)) (Ici 0) t := by
    intro x γ hfix t ht
    have heq : ∀ s ∈ Ici (0 : ℝ), γ s =
        ((fun i => Real.exp (-(a i * s)) * x i + stableInt (a i) (fun u => (N γ u).1 i) s),
          (fun j => -unstableInt (b j) (fun u => (N γ u).2 j) s)) := by
      intro s hs
      have hs' : max s 0 = s := max_eq_left hs
      conv_lhs => rw [← hfix]
      refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
      · show Real.exp (-(a i * max s 0)) * x i +
            stableInt (a i) (fun u => (N γ u).1 i) (max s 0) = _
        rw [hs']
      · show (0 : ℝ) + -unstableInt (b j) (fun u => (N γ u).2 j) (max s 0) = _
        rw [hs', zero_add]
    have p1 : HasDerivAt (fun s i => Real.exp (-(a i * s)) * x i +
        stableInt (a i) (fun u => (N γ u).1 i) s) (V (γ t)).1 t := by
      refine hasDerivAt_pi.mpr fun i => ?_
      refine (hasDerivAt_stablePart (a i) (continuous_comp_fst (N γ) i) (x i) t).congr_deriv ?_
      have h1 : (γ t).1 i = Real.exp (-(a i * t)) * x i +
          stableInt (a i) (fun u => (N γ u).1 i) t := by rw [heq t ht]
      rw [hV]
      show _ = -(a i) * (γ t).1 i + (N γ t).1 i
      rw [h1]
    have p2 : HasDerivAt (fun s j => -unstableInt (b j) (fun u => (N γ u).2 j) s)
        (V (γ t)).2 t := by
      refine hasDerivAt_pi.mpr fun j => ?_
      refine (hasDerivAt_unstablePart (hb j) (continuous_comp_snd (N γ) j)
        (abs_snd_le (N γ) j) t).congr_deriv ?_
      have h1 : (γ t).2 j = -unstableInt (b j) (fun u => (N γ u).2 j) t := by rw [heq t ht]
      rw [hV]
      show _ = b j * (γ t).2 j + (N γ t).2 j
      rw [h1]
    exact ((p1.prod p2).hasDerivWithinAt).congr (fun s hs => heq s hs) (heq t ht)
  -- bounded small solutions are fixed points
  have hconv : ∀ γ : ℝ → Ph k m, (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt γ (V (γ t)) (Ici 0) t) →
      (∀ t ∈ Ici (0 : ℝ), ‖γ t‖ ≤ ρ) → ‖(γ 0).1‖ ≤ ρ →
      ∀ t ∈ Ici (0 : ℝ), γ t = φ (γ 0).1 t := by
    intro γ hγ hbd hx
    have hcont : ContinuousOn γ (Ici 0) := fun t ht => (hγ t ht).continuousWithinAt
    set β : ℝ →ᵇ Ph k m := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun t => γ (max t 0))
      (hcont.comp_continuous (continuous_id.max continuous_const) fun t => le_max_right t 0)
      ρ (fun t => hbd _ (le_max_right t (0 : ℝ))) with hβdef
    have hβ : ∀ t, β t = γ (max t 0) := fun t => rfl
    have hfix : E (γ 0).1 + G (N β) = β := by
      ext1 t
      have hτ : (0 : ℝ) ≤ max t 0 := le_max_right _ _
      rw [hβ t]
      refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
      · show Real.exp (-(a i * max t 0)) * (γ 0).1 i +
            stableInt (a i) (fun u => (N β u).1 i) (max t 0) = (γ (max t 0)).1 i
        set τ := max t 0 with hτdef
        have hgc : Continuous (fun u => (N β u).1 i) := continuous_comp_fst (N β) i
        have hy : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s => (γ s).1 i)
            (-(a i) * (γ s).1 i + (N β s).1 i) (Ici 0) s := by
          intro s hs
          have h1 := (ContinuousLinearMap.fst ℝ (Fin k → ℝ) (Fin m → ℝ)).hasFDerivAt
            |>.comp_hasDerivWithinAt s (hγ s hs)
          have h2 := hasDerivWithinAt_pi.mp h1 i
          refine h2.congr_deriv ?_
          have hgs : (N β s).1 i = (R (γ s)).1 i := by
            show (R (γ (max s 0))).1 i = _
            rw [max_eq_left (show (0 : ℝ) ≤ s from hs)]
          rw [hgs, hV]
          rfl
        have hw : ∫ s in (0 : ℝ)..τ, Real.exp (a i * s) * (N β s).1 i =
            Real.exp (a i * τ) * (γ τ).1 i - Real.exp (a i * 0) * (γ 0).1 i := by
          have hc : Continuous (fun s => Real.exp (a i * s) * (N β s).1 i) := by fun_prop
          refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ
            (f := fun s => Real.exp (a i * s) * (γ s).1 i) ?_ ?_ (hc.intervalIntegrable _ _)
          · have hce : Continuous (fun s => Real.exp (a i * s)) := by fun_prop
            exact hce.continuousOn.mul (fun s hs =>
              ((hy s hs.1).continuousWithinAt).mono Icc_subset_Ici_self)
          · intro s hs
            have h0 : HasDerivAt (fun s => Real.exp (a i * s))
                (Real.exp (a i * s) * a i) s := by
              have h : HasDerivAt (fun s => a i * s) (a i) s := by
                simpa using (hasDerivAt_id s).const_mul (a i)
              exact h.exp
            refine (h0.mul ((hy s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1))).congr_deriv ?_
            ring
        rw [stableInt_eq, hw, mul_zero, Real.exp_zero, one_mul]
        have h1 : Real.exp (-(a i * τ)) * Real.exp (a i * τ) = 1 := by
          rw [← Real.exp_add]; simp
        linear_combination (γ τ).1 i * h1
      · show (0 : ℝ) + -unstableInt (b j) (fun u => (N β u).2 j) (max t 0) = (γ (max t 0)).2 j
        set τ := max t 0 with hτdef
        have hgc : Continuous (fun u => (N β u).2 j) := continuous_comp_snd (N β) j
        have hz : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s => (γ s).2 j)
            (b j * (γ s).2 j + (N β s).2 j) (Ici 0) s := by
          intro s hs
          have h1 := (ContinuousLinearMap.snd ℝ (Fin k → ℝ) (Fin m → ℝ)).hasFDerivAt
            |>.comp_hasDerivWithinAt s (hγ s hs)
          have h2 := hasDerivWithinAt_pi.mp h1 j
          refine h2.congr_deriv ?_
          have hgs : (N β s).2 j = (R (γ s)).2 j := by
            show (R (γ (max s 0))).2 j = _
            rw [max_eq_left (show (0 : ℝ) ≤ s from hs)]
          rw [hgs, hV]
          rfl
        have hint : IntegrableOn (fun u => Real.exp (-(b j * u)) * (N β (τ + u)).2 j) (Ioi 0) :=
          integrableOn_unstable (hb j) hgc (abs_snd_le (N β) j) τ 0
        have hlim : Tendsto (fun u => Real.exp (-(b j * u)) * (γ (τ + u)).2 j) atTop (𝓝 0) := by
          refine squeeze_zero_norm' (a := fun u => ρ * Real.exp (-(b j * u))) ?_ ?_
          · filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
            rw [norm_mul, Real.norm_eq_abs (Real.exp _), Real.abs_exp, mul_comm]
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            exact ((norm_le_pi_norm _ j).trans (norm_snd_le _)).trans (hbd _ (add_nonneg hτ hu))
          · have h1 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
              (tendsto_id.const_mul_atTop (hb j))).const_mul ρ
            rw [mul_zero] at h1
            exact h1
        have hI : ∫ u in Ioi (0 : ℝ), Real.exp (-(b j * u)) * (N β (τ + u)).2 j =
            0 - Real.exp (-(b j * 0)) * (γ (τ + 0)).2 j := by
          refine integral_Ioi_of_hasDerivAt_of_tendsto
            (f := fun u => Real.exp (-(b j * u)) * (γ (τ + u)).2 j) ?_ ?_ hint hlim
          · have hce : Continuous (fun u => Real.exp (-(b j * u))) := by fun_prop
            refine hce.continuousWithinAt.mul ?_
            have hadd : Continuous (fun u : ℝ => τ + u) := by fun_prop
            exact ((hz (τ + 0) (add_nonneg hτ le_rfl)).continuousWithinAt).comp
              (f := fun u : ℝ => τ + u) hadd.continuousWithinAt
              (fun u (hu : u ∈ Ici (0 : ℝ)) => add_nonneg hτ hu)
          · intro u hu
            have h0 : HasDerivAt (fun u => Real.exp (-(b j * u)))
                (Real.exp (-(b j * u)) * -(b j)) u := by
              have h : HasDerivAt (fun u => -(b j * u)) (-(b j)) u := by
                simpa using ((hasDerivAt_id u).const_mul (b j)).neg
              exact h.exp
            have hs : 0 < τ + u := add_pos_of_nonneg_of_pos hτ hu
            have h1 : HasDerivAt (fun u => (γ (τ + u)).2 j)
                (b j * (γ (τ + u)).2 j + (N β (τ + u)).2 j) u :=
              ((hz (τ + u) hs.le).hasDerivAt (Ici_mem_nhds hs)).comp_const_add τ u
            refine (h0.mul h1).congr_deriv ?_
            ring
        unfold unstableInt
        rw [hI]
        simp
    have hβn : ‖β‖ ≤ ρ :=
      (BoundedContinuousFunction.norm_le hρ.le).mpr fun t => hbd _ (le_max_right t (0 : ℝ))
    have h1 := huniq (γ 0).1 β hx hβn hfix
    intro t ht
    rw [← h1, hβ t, max_eq_left (show (0 : ℝ) ≤ t from ht)]
  -- assembly
  have hρ4 : 0 < ρ / 4 := by positivity
  let χ : ContDiffBump (0 : Fin k → ℝ) := ⟨ρ / 4, ρ / 2, hρ4, by linarith⟩
  set ev : (ℝ →ᵇ Ph k m) →L[ℝ] (Fin m → ℝ) :=
    (ContinuousLinearMap.snd ℝ (Fin k → ℝ) (Fin m → ℝ)).comp
      (BoundedContinuousFunction.evalCLM ℝ (0 : ℝ)) with hevdef
  set h : (Fin k → ℝ) → (Fin m → ℝ) := fun x => χ x • ev (φ x) with hhdef
  have hh : ∀ x : Fin k → ℝ, ‖x‖ ≤ ρ / 4 → h x = (φ x 0).2 := by
    intro x hx
    show χ x • (φ x 0).2 = (φ x 0).2
    rw [χ.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hx), one_smul]
  have hhsm : ContDiff ℝ ∞ h := by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    by_cases hx : x ∈ tsupport h
    swap
    · exact (contDiffAt_const (c := (0 : Fin m → ℝ))).congr_of_eventuallyEq
        (not_mem_tsupport_iff_eventuallyEq.mp hx)
    have hx' : x ∈ tsupport (χ : (Fin k → ℝ) → ℝ) :=
      (tsupport_smul_subset_left (χ : (Fin k → ℝ) → ℝ) (fun x => ev (φ x))) hx
    rw [χ.tsupport_eq, mem_closedBall_zero_iff] at hx'
    have hlt : ‖x‖ < ρ := by
      change ‖x‖ ≤ ρ / 2 at hx'
      linarith
    exact (χ.contDiff.contDiffAt).smul (ev.contDiff.contDiffAt.comp x (hφsm x hlt))
  have hφ00 : φ 0 = 0 := by
    have h1 := (hφ 0 (by rw [norm_zero]; exact hρ.le)).1.1
    rw [norm_zero] at h1
    exact norm_le_zero_iff.mp h1
  have h00 : h 0 = 0 := by
    rw [hh 0 (by rw [norm_zero]; exact hρ4.le), hφ00]
    rfl
  have hhder : HasFDerivAt h (0 : (Fin k → ℝ) →L[ℝ] (Fin m → ℝ)) 0 := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro η hη
    have hR' : HasFDerivAt R (0 : Ph k m →L[ℝ] Ph k m) 0 :=
      hDR ▸ (hR1.differentiable le_rfl 0).hasFDerivAt
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff] at hR'
    have h1 := hR' (show 0 < η * c by positivity)
    obtain ⟨δ, hδ, hb'⟩ := Metric.eventually_nhds_iff.mp h1
    filter_upwards [Metric.ball_mem_nhds (0 : Fin k → ℝ) (lt_min hδ hρ4)] with x hx
    rw [mem_ball_zero_iff] at hx
    have hx1 : ‖x‖ ≤ ρ / 4 := (hx.trans_le (min_le_right _ _)).le
    have hx2 : ‖x‖ ≤ ρ := by linarith
    simp only [zero_add, h00, sub_zero, ContinuousLinearMap.zero_apply]
    have hN : ‖N (φ x)‖ ≤ η * c * ‖x‖ := by
      refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun t => ?_
      have hz : ‖φ x t‖ ≤ ‖x‖ := ((φ x).norm_coe_le_norm t).trans (hφ x hx2).1.1
      have h2 := hb' (show dist (φ x t) 0 < δ by
        rw [dist_zero_right]; exact hz.trans_lt (hx.trans_le (min_le_left _ _)))
      simp only [zero_add, hR0, sub_zero, ContinuousLinearMap.zero_apply] at h2
      exact h2.trans (mul_le_mul_of_nonneg_left hz (by positivity))
    rw [hh x hx1]
    have e : (φ x 0).2 = (G (N (φ x)) 0).2 := by
      conv_lhs => rw [← (hφ x hx2).2]
      show (0 : Fin m → ℝ) + (G (N (φ x)) 0).2 = _
      rw [zero_add]
    rw [e]
    calc ‖(G (N (φ x)) 0).2‖ ≤ ‖G (N (φ x))‖ :=
          (norm_snd_le _).trans ((G (N (φ x))).norm_coe_le_norm 0)
      _ ≤ ‖N (φ x)‖ / c := hG _
      _ ≤ η * ‖x‖ := by
          rw [div_le_iff₀ hc]
          exact hN.trans_eq (by ring)
  refine ⟨ρ / 4, hρ4, h, hhsm, h00, hhder.fderiv, ?_, ρ / 4, hρ4, ?_⟩
  · intro x hx
    have hx4 : ‖x‖ ≤ ρ / 4 := hx.le
    have hx1 : ‖x‖ ≤ ρ := by linarith
    obtain ⟨⟨hnorm, hlim⟩, hfix⟩ := hφ x hx1
    have hγd := hODE x (φ x) hfix
    have hbd : ∀ t, ‖φ x t‖ ≤ ‖x‖ := fun t => ((φ x).norm_coe_le_norm t).trans hnorm
    refine ⟨⇑(φ x), ?_, hγd, ?_, hlim⟩
    · refine Prod.ext (funext fun i => ?_) (hh x hx4).symm
      show (φ x 0).1 i = x i
      conv_lhs => rw [← hfix]
      show Real.exp (-(a i * max 0 0)) * x i +
        stableInt (a i) (fun u => (N (φ x) u).1 i) (max 0 0) = x i
      simp [stableInt]
    · intro t ht
      have ht0 : (0 : ℝ) ≤ t := ht
      have h1 : ‖(φ x t).1‖ ≤ ‖x‖ := (norm_fst_le _).trans (hbd t)
      refine ⟨?_, h1.trans_lt hx⟩
      have hshift : ∀ s ∈ Ici (0 : ℝ),
          HasDerivWithinAt (fun s => φ x (t + s)) (V (φ x (t + s))) (Ici 0) s := by
        intro s hs
        have h2 := (hγd (t + s) (add_nonneg ht0 hs)).scomp s
          ((hasDerivWithinAt_id s (Ici 0)).const_add t)
          (fun u (hu : u ∈ Ici (0 : ℝ)) => add_nonneg ht0 hu)
        simpa [Function.comp_def] using h2
      have h2 := hconv (fun s => φ x (t + s)) hshift (fun s _ => (hbd _).trans hx1)
        (by
          show ‖(φ x (t + 0)).1‖ ≤ ρ
          rw [add_zero]; exact h1.trans hx1) 0 (le_refl (0 : ℝ))
      simp only [add_zero] at h2
      rw [hh _ (h1.trans hx4)]
      exact congrArg Prod.snd h2
  · intro γ hγ hsm
    have h0 := hsm 0 (le_refl (0 : ℝ))
    have h1 : ‖(γ 0).1‖ < ρ / 4 := (norm_fst_le _).trans_lt h0
    refine ⟨h1, ?_⟩
    have h2 := hconv γ hγ (fun t ht => (hsm t ht).le.trans (by linarith))
      (h1.le.trans (by linarith)) 0 (le_refl (0 : ℝ))
    rw [hh _ h1.le]
    exact congrArg Prod.snd h2

end ImplicitAtlas.Impl.Full.MC.StableLocal
