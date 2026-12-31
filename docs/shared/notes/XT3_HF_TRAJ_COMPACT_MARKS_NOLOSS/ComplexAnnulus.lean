import ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.MinRadius
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.CousinLinear.Branch
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Calculus.DSlope

/-!
# Complex Analysis on Annuli for Floer Activity Quantization

Self-contained complex-analytic tools on `annulus c r = {z : ℂ | c / r < ‖z‖ ∧ ‖z‖ < r}` using
only Cauchy integrals, elementary calculus, and `CourantLebesgue.chordal_diam_annulus_le`:
1. `circleInt` and `winding`: annulus Cauchy theorem (`circleInt_eq_of_differentiableOn`),
   linear-homotopy invariance (`logDeriv_linear_homotopy`), Argument Principle on an annulus
   (`mem_image_of_winding_ne_zero`), and the simple-zero jump formula (`winding_sub_jump`).
2. `exists_holomorphic_log_of_winding_zero` and `diam_log_le_of_winding_zero`: any injective
   holomorphic `ψ : annulus c r → ℂ \ {0}` with `winding ψ = 0` admits a single-valued logarithm
   `F` whose Euclidean diameter on `annulus c ρ` tends to `0` uniformly as `ρ / r → 0`.
3. `exists_round_annulus_of_winding_ne_zero`: any injective holomorphic `ψ : annulus c r → ℂ \ {0}`
   with `winding ψ ≠ 0` (up to `ψ ↦ ψ⁻¹`) sandwiches `ψ '' annulus c ρ` inside a round annulus
   `{R_in < ‖w‖ < R_out} ⊆ ψ '' annulus c r` with arbitrarily large multiplicative buffers
   `R'_in ≥ e^T R_in` and `R_out ≥ e^T R'_out` as `ρ / r → 0`.
4. `exists_hole_center_of_injOn`: any injective holomorphic `F : annulus c r → ℂ` (`c > 0`)
   (up to `z ↦ c / z`) admits a hole center `w₀ ∉ F '' annulus c r` with `winding (F - w₀) ≠ 0`.
-/

noncomputable section

open scoped Topology Real
open Set Filter Metric MeasureTheory intervalIntegral Complex

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactMarksNoLoss.ComplexAnnulus

open ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Quantum.Basic
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.CourantLebesgue
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.MinRadius
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.CousinLinear.NodalLinear

/-! ### Section 1: Circle integrals, winding numbers, and annulus Cauchy theorem -/

/-- Circle parametrization `θ ↦ R * exp (θ * I)`. -/
def circPt (R θ : ℝ) : ℂ := (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)

lemma norm_circPt {R : ℝ} (hR : 0 ≤ R) (θ : ℝ) : ‖circPt R θ‖ = R := by
  unfold circPt
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR, Complex.norm_exp_ofReal_mul_I, mul_one]

lemma circPt_periodic (R : ℝ) : circPt R (2 * Real.pi) = circPt R 0 := by
  unfold circPt
  simp [Complex.exp_two_pi_mul_I]

lemma hasDerivAt_circPt_theta (R θ : ℝ) :
    HasDerivAt (fun t : ℝ => circPt R t) (Complex.I * circPt R θ) θ := by
  unfold circPt
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I θ := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I
  have h2 := (h1.cexp).const_mul (R : ℂ)
  refine h2.congr_deriv ?_
  ring

lemma hasDerivAt_circPt_radius (R θ : ℝ) :
    HasDerivAt (fun r : ℝ => circPt r θ) (Complex.exp ((θ : ℂ) * Complex.I)) R := by
  unfold circPt
  simpa using (Complex.ofRealCLM.hasDerivAt (x := R)).mul_const (Complex.exp ((θ : ℂ) * Complex.I))

lemma continuous_circPt : Continuous (fun p : ℝ × ℝ => circPt p.1 p.2) :=
  (Complex.continuous_ofReal.comp continuous_fst).mul
    (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))

/-- Contour integral `∮_{|z| = R} f(z) dz`. -/
def circleInt (f : ℂ → ℂ) (R : ℝ) : ℂ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi), f (circPt R θ) * (Complex.I * circPt R θ)

/-- Winding number `(1 / (2π i)) ∮_{|z| = R} (ψ'(z) / ψ(z)) dz`. -/
def winding (ψ : ℂ → ℂ) (R : ℝ) : ℂ :=
  (2 * Real.pi * Complex.I)⁻¹ * circleInt (fun z => deriv ψ z / ψ z) R

private lemma norm_mul_exp_arg_mul_I (z : ℂ) :
    (‖z‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I) = z := by
  rw [Complex.norm_eq_abs]; exact Complex.abs_mul_exp_arg_mul_I z

lemma diffOn_deriv_of_diffOn {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    DifferentiableOn ℂ (deriv f) U :=
  (((hf.contDiffOn hU : ContDiffOn ℂ 2 f U)).deriv_of_isOpen hU (m := 1) (by norm_num)).differentiableOn
    (by norm_num)

lemma contOn_deriv_of_diffOn {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    ContinuousOn (deriv f) U :=
  (diffOn_deriv_of_diffOn hU hf).continuousOn

private lemma intervalIntegrable_curry_fst {a₁ a₂ b₁ b₂ : ℝ} {K : ℝ → ℝ → ℂ}
    (hK : ContinuousOn (fun p : ℝ × ℝ => K p.1 p.2) (Set.uIcc a₁ a₂ ×ˢ Set.uIcc b₁ b₂))
    {θ : ℝ} (hθ : θ ∈ Set.uIcc b₁ b₂) :
    IntervalIntegrable (fun r => K r θ) volume a₁ a₂ :=
  ContinuousOn.intervalIntegrable
    (hK.comp (f := fun r => (r, θ)) (continuous_id.prod_mk continuous_const).continuousOn
      fun _ hr => ⟨hr, hθ⟩)

private lemma intervalIntegrable_curry_snd {a₁ a₂ b₁ b₂ : ℝ} {K : ℝ → ℝ → ℂ}
    (hK : ContinuousOn (fun p : ℝ × ℝ => K p.1 p.2) (Set.uIcc a₁ a₂ ×ˢ Set.uIcc b₁ b₂))
    {r : ℝ} (hr : r ∈ Set.uIcc a₁ a₂) :
    IntervalIntegrable (fun θ => K r θ) volume b₁ b₂ :=
  ContinuousOn.intervalIntegrable
    (hK.comp (f := fun θ => (r, θ)) (continuous_const.prod_mk continuous_id).continuousOn
      fun _ hθ => ⟨hr, hθ⟩)

private lemma fubini_intervalIntegral_le {a₁ a₂ b₁ b₂ : ℝ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂)
    {K : ℝ → ℝ → ℂ} (hK : ContinuousOn (fun p : ℝ × ℝ => K p.1 p.2) (Set.Icc a₁ a₂ ×ˢ Set.Icc b₁ b₂)) :
    ∫ r in a₁..a₂, ∫ θ in b₁..b₂, K r θ = ∫ θ in b₁..b₂, ∫ r in a₁..a₂, K r θ := by
  have hmeas : MeasurableSet (Set.Ioc a₁ a₂ ×ˢ Set.Ioc b₁ b₂) := measurableSet_Ioc.prod measurableSet_Ioc
  have hint_ind : Integrable ((Set.Ioc a₁ a₂ ×ˢ Set.Ioc b₁ b₂).indicator (fun p : ℝ × ℝ => K p.1 p.2))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    (MeasureTheory.integrable_indicator_iff hmeas).2
      ((hK.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self))
  have hlhs : ∫ r in a₁..a₂, ∫ θ in b₁..b₂, K r θ =
      ∫ p : ℝ × ℝ, (Set.Ioc a₁ a₂ ×ˢ Set.Ioc b₁ b₂).indicator (fun p => K p.1 p.2) p
        ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    rw [MeasureTheory.integral_prod _ hint_ind, intervalIntegral.integral_of_le ha,
      ← MeasureTheory.integral_indicator measurableSet_Ioc]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
    by_cases hr : r ∈ Set.Ioc a₁ a₂
    · simp only [Set.indicator_of_mem hr, intervalIntegral.integral_of_le hb,
        ← MeasureTheory.integral_indicator measurableSet_Ioc]
      congr 1; funext θ; by_cases hθ : θ ∈ Set.Ioc b₁ b₂ <;> simp [hr, hθ]
    · simp only [Set.indicator_of_not_mem hr]
      have h0 : (fun θ => (Set.Ioc a₁ a₂ ×ˢ Set.Ioc b₁ b₂).indicator (fun p => K p.1 p.2) (r, θ)) = fun _ => 0 := by
        funext θ; simp [hr]
      rw [h0, MeasureTheory.integral_zero]
  have hrhs : ∫ θ in b₁..b₂, ∫ r in a₁..a₂, K r θ =
      ∫ p : ℝ × ℝ, (Set.Ioc a₁ a₂ ×ˢ Set.Ioc b₁ b₂).indicator (fun p => K p.1 p.2) p
        ∂((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    rw [MeasureTheory.integral_prod_symm _ hint_ind, intervalIntegral.integral_of_le hb,
      ← MeasureTheory.integral_indicator measurableSet_Ioc]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
    by_cases hθ : θ ∈ Set.Ioc b₁ b₂
    · simp only [Set.indicator_of_mem hθ, intervalIntegral.integral_of_le ha,
        ← MeasureTheory.integral_indicator measurableSet_Ioc]
      congr 1; funext r; by_cases hr : r ∈ Set.Ioc a₁ a₂ <;> simp [hr, hθ]
    · simp only [Set.indicator_of_not_mem hθ]
      have h0 : (fun r => (Set.Ioc a₁ a₂ ×ˢ Set.Ioc b₁ b₂).indicator (fun p => K p.1 p.2) (r, θ)) = fun _ => 0 := by
        funext r; simp [hθ]
      rw [h0, MeasureTheory.integral_zero]
  exact hlhs.trans hrhs.symm

private lemma fubini_intervalIntegral {a₁ a₂ b₁ b₂ : ℝ} {K : ℝ → ℝ → ℂ}
    (hK : ContinuousOn (fun p : ℝ × ℝ => K p.1 p.2) (Set.uIcc a₁ a₂ ×ˢ Set.uIcc b₁ b₂)) :
    ∫ r in a₁..a₂, ∫ θ in b₁..b₂, K r θ = ∫ θ in b₁..b₂, ∫ r in a₁..a₂, K r θ := by
  rcases le_total a₁ a₂ with ha | ha <;> rcases le_total b₁ b₂ with hb | hb
  · rw [Set.uIcc_of_le ha, Set.uIcc_of_le hb] at hK
    exact fubini_intervalIntegral_le ha hb hK
  · rw [Set.uIcc_of_le ha, Set.uIcc_of_ge hb] at hK
    rw [intervalIntegral.integral_symm b₂ b₁]
    simp_rw [intervalIntegral.integral_symm b₂ b₁, intervalIntegral.integral_neg]
    exact congrArg Neg.neg (fubini_intervalIntegral_le ha hb hK)
  · rw [Set.uIcc_of_ge ha, Set.uIcc_of_le hb] at hK
    rw [intervalIntegral.integral_symm a₂ a₁]
    simp_rw [intervalIntegral.integral_symm a₂ a₁, intervalIntegral.integral_neg]
    exact congrArg Neg.neg (fubini_intervalIntegral_le ha hb hK)
  · rw [Set.uIcc_of_ge ha, Set.uIcc_of_ge hb] at hK
    rw [intervalIntegral.integral_symm a₂ a₁, intervalIntegral.integral_symm b₂ b₁]
    simp_rw [intervalIntegral.integral_symm b₂ b₁, intervalIntegral.integral_symm a₂ a₁,
      intervalIntegral.integral_neg, neg_neg]
    exact fubini_intervalIntegral_le ha hb hK

/-- Annulus Cauchy theorem: if `f` is holomorphic on `{a < ‖z‖ < b}`, then `circleInt f R`
is independent of `R ∈ (a, b)`. -/
theorem circleInt_eq_of_differentiableOn {a b : ℝ} (ha : 0 ≤ a)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b})
    {R₁ R₂ : ℝ} (hR₁ : a < R₁) (hR₁₂ : R₁ ≤ R₂) (hR₂ : R₂ < b) :
    circleInt f R₂ = circleInt f R₁ := by
  have hopen : IsOpen {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  let K : Set (ℝ × ℝ) := Set.Icc R₁ R₂ ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)
  have hK_mem : ∀ p ∈ K, circPt p.1 p.2 ∈ {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} := by
    intro p ⟨⟨hp1, hp2⟩, _⟩
    have hp_pos : 0 < p.1 := lt_of_le_of_lt ha (lt_of_lt_of_le hR₁ hp1)
    rw [Set.mem_setOf_eq, norm_circPt hp_pos.le]
    exact ⟨lt_of_lt_of_le hR₁ hp1, lt_of_le_of_lt hp2 hR₂⟩
  let F : ℝ → ℝ → ℂ := fun r θ => f (circPt r θ) * (Complex.I * circPt r θ)
  let F' : ℝ → ℝ → ℂ := fun r θ =>
    (deriv f (circPt r θ) * Complex.exp ((θ : ℂ) * Complex.I)) * (Complex.I * circPt r θ) +
    f (circPt r θ) * (Complex.I * Complex.exp ((θ : ℂ) * Complex.I))
  have hF'_cont : ContinuousOn (fun p : ℝ × ℝ => F' p.1 p.2) K := by
    have hf_c : ContinuousOn (fun p : ℝ × ℝ => f (circPt p.1 p.2)) K :=
      hf.continuousOn.comp continuous_circPt.continuousOn hK_mem
    have hdf_c : ContinuousOn (fun p : ℝ × ℝ => deriv f (circPt p.1 p.2)) K :=
      (contOn_deriv_of_diffOn hopen hf).comp continuous_circPt.continuousOn hK_mem
    have hexp_c : ContinuousOn (fun p : ℝ × ℝ => Complex.exp ((p.2 : ℂ) * Complex.I)) K :=
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)).continuousOn
    exact ((hdf_c.mul hexp_c).mul (continuousOn_const.mul continuous_circPt.continuousOn)).add
      (hf_c.mul (continuousOn_const.mul hexp_c))
  have hF_int : ∀ R ∈ Set.Icc R₁ R₂, IntervalIntegrable (F R) volume 0 (2 * Real.pi) := by
    intro R hR
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by positivity)]
    have hf_c : ContinuousOn (fun θ : ℝ => f (circPt R θ)) (Set.Icc 0 (2 * Real.pi)) :=
      hf.continuousOn.comp (continuous_circPt.comp (continuous_const.prod_mk continuous_id)).continuousOn
        fun θ hθ => hK_mem (R, θ) ⟨hR, hθ⟩
    exact hf_c.mul (continuousOn_const.mul
      (continuous_circPt.comp (continuous_const.prod_mk continuous_id)).continuousOn)
  have hF'_uIcc : ContinuousOn (fun p : ℝ × ℝ => F' p.1 p.2) (Set.uIcc R₁ R₂ ×ˢ Set.uIcc (0 : ℝ) (2 * Real.pi)) := by
    rw [Set.uIcc_of_le hR₁₂, Set.uIcc_of_le (by positivity)]; exact hF'_cont
  have hftc_r : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ∫ r in R₁..R₂, F' r θ = F R₂ θ - F R₁ θ := by
    intro θ hθ
    have hθu : θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi) := by rwa [Set.uIcc_of_le (by positivity)]
    have hderiv : ∀ r ∈ Set.uIcc R₁ R₂, HasDerivAt (fun r' => F r' θ) (F' r θ) r := by
      intro r hr
      rw [Set.uIcc_of_le hR₁₂] at hr
      have hfd : HasDerivAt f (deriv f (circPt r θ)) (circPt r θ) :=
        (hf.differentiableAt (hopen.mem_nhds (hK_mem (r, θ) ⟨hr, hθ⟩))).hasDerivAt
      exact (hfd.comp r (hasDerivAt_circPt_radius r θ)).mul ((hasDerivAt_circPt_radius r θ).const_mul Complex.I)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (intervalIntegrable_curry_fst hF'_uIcc hθu)
  have hftc_θ : ∀ r ∈ Set.Icc R₁ R₂, ∫ θ in (0 : ℝ)..(2 * Real.pi), F' r θ = 0 := by
    intro r hr
    have hru : r ∈ Set.uIcc R₁ R₂ := by rwa [Set.uIcc_of_le hR₁₂]
    have hrpos : 0 < r := lt_of_le_of_lt ha (lt_of_lt_of_le hR₁ hr.1)
    let G : ℝ → ℂ := fun θ => (r : ℂ)⁻¹ * (f (circPt r θ) * circPt r θ)
    have hG_deriv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt G (F' r θ) θ := by
      intro θ hθ
      rw [Set.uIcc_of_le (by positivity)] at hθ
      have hfd : HasDerivAt f (deriv f (circPt r θ)) (circPt r θ) :=
        (hf.differentiableAt (hopen.mem_nhds (hK_mem (r, θ) ⟨hr, hθ⟩))).hasDerivAt
      have h1 := ((hfd.comp θ (hasDerivAt_circPt_theta r θ)).mul (hasDerivAt_circPt_theta r θ)).const_mul (r : ℂ)⁻¹
      refine h1.congr_deriv ?_
      have hrne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hrpos.ne'
      unfold F' circPt; field_simp [hrne]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv (intervalIntegrable_curry_snd hF'_uIcc hru)]
    simp only [G, circPt_periodic, sub_self]
  have hdiff0 : circleInt f R₂ - circleInt f R₁ = 0 := by
    unfold circleInt
    rw [← intervalIntegral.integral_sub (hF_int R₂ ⟨hR₁₂, le_rfl⟩) (hF_int R₁ ⟨le_rfl, hR₁₂⟩)]
    have h1 : ∫ θ in (0 : ℝ)..(2 * Real.pi), (F R₂ θ - F R₁ θ) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ∫ r in R₁..R₂, F' r θ :=
      intervalIntegral.integral_congr fun θ hθ =>
        (hftc_r θ (by rwa [Set.uIcc_of_le (by positivity)] at hθ)).symm
    change ∫ θ in (0 : ℝ)..(2 * Real.pi), (F R₂ θ - F R₁ θ) = 0
    rw [h1, ← fubini_intervalIntegral_le hR₁₂ (by positivity) hF'_cont]
    rw [intervalIntegral.integral_congr fun r hr => hftc_θ r (by rwa [Set.uIcc_of_le hR₁₂] at hr),
      intervalIntegral.integral_zero]
  exact sub_eq_zero.1 hdiff0

lemma winding_eq_of_annulus {a b : ℝ} (ha : 0 ≤ a)
    {ψ : ℂ → ℂ} (hψ : DifferentiableOn ℂ ψ {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b})
    (hnz : ∀ z, a < ‖z‖ → ‖z‖ < b → ψ z ≠ 0)
    {R₁ R₂ : ℝ} (hR₁ : a < R₁) (hR₁₂ : R₁ ≤ R₂) (hR₂ : R₂ < b) :
    winding ψ R₂ = winding ψ R₁ := by
  have hopen : IsOpen {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hquot : DifferentiableOn ℂ (fun z => deriv ψ z / ψ z) {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} :=
    (diffOn_deriv_of_diffOn hopen hψ).div hψ fun z hz => hnz z hz.1 hz.2
  unfold winding
  rw [circleInt_eq_of_differentiableOn ha hquot hR₁ hR₁₂ hR₂]

lemma winding_eq_of_annulus_symm {a b : ℝ} (ha : 0 ≤ a)
    {ψ : ℂ → ℂ} (hψ : DifferentiableOn ℂ ψ {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b})
    (hnz : ∀ z, a < ‖z‖ → ‖z‖ < b → ψ z ≠ 0)
    {R₁ R₂ : ℝ} (hR₁ : a < R₁) (hR₁' : R₁ < b) (hR₂ : a < R₂) (hR₂' : R₂ < b) :
    winding ψ R₁ = winding ψ R₂ := by
  rcases le_total R₁ R₂ with h | h
  · exact (winding_eq_of_annulus ha hψ hnz hR₁ h hR₂').symm
  · exact winding_eq_of_annulus ha hψ hnz hR₂ h hR₁'

/-- Linear-homotopy invariance of logarithmic derivative integrals of `C¹` `2π`-periodic loops. -/
theorem logDeriv_linear_homotopy {g₀ g₁ : ℝ → ℂ}
    (hg₀ : ContDiff ℝ 1 g₀) (hg₁ : ContDiff ℝ 1 g₁)
    (hp₀ : g₀ (2 * Real.pi) = g₀ 0) (hp₁ : g₁ (2 * Real.pi) = g₁ 0)
    (hnz : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      ((1 - t : ℝ) : ℂ) * g₀ θ + (t : ℂ) * g₁ θ ≠ 0) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv g₁ θ / g₁ θ =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv g₀ θ / g₀ θ := by
  let H : ℝ → ℝ → ℂ := fun t θ => ((1 - t : ℝ) : ℂ) * g₀ θ + (t : ℂ) * g₁ θ
  let Hθ : ℝ → ℝ → ℂ := fun t θ => ((1 - t : ℝ) : ℂ) * deriv g₀ θ + (t : ℂ) * deriv g₁ θ
  let Ht : ℝ → ℂ := fun θ => g₁ θ - g₀ θ
  let Htθ : ℝ → ℂ := fun θ => deriv g₁ θ - deriv g₀ θ
  let F' : ℝ → ℝ → ℂ := fun s θ => (Htθ θ * H s θ - Hθ s θ * Ht θ) / (H s θ) ^ 2
  let K : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)
  have hH_cont : Continuous (fun p : ℝ × ℝ => H p.1 p.2) :=
    ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_fst)).mul
      (hg₀.continuous.comp continuous_snd)).add
    ((Complex.continuous_ofReal.comp continuous_fst).mul (hg₁.continuous.comp continuous_snd))
  have hHθ_cont : Continuous (fun p : ℝ × ℝ => Hθ p.1 p.2) :=
    ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_fst)).mul
      ((hg₀.continuous_deriv le_rfl).comp continuous_snd)).add
    ((Complex.continuous_ofReal.comp continuous_fst).mul ((hg₁.continuous_deriv le_rfl).comp continuous_snd))
  have hF'_cont : ContinuousOn (fun p : ℝ × ℝ => F' p.1 p.2) K := by
    have hHt_c : Continuous (fun p : ℝ × ℝ => Ht p.2) :=
      (hg₁.continuous.sub hg₀.continuous).comp continuous_snd
    have hHtθ_c : Continuous (fun p : ℝ × ℝ => Htθ p.2) :=
      ((hg₁.continuous_deriv le_rfl).sub (hg₀.continuous_deriv le_rfl)).comp continuous_snd
    exact ((hHtθ_c.continuousOn.mul hH_cont.continuousOn).sub
      (hHθ_cont.continuousOn.mul hHt_c.continuousOn)).div
      (hH_cont.continuousOn.pow 2) fun p hp => pow_ne_zero 2 (hnz p.1 hp.1 p.2 hp.2)
  have hF'_uIcc : ContinuousOn (fun p : ℝ × ℝ => F' p.1 p.2) (Set.uIcc (0 : ℝ) 1 ×ˢ Set.uIcc (0 : ℝ) (2 * Real.pi)) := by
    rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le (by positivity)]; exact hF'_cont
  have hftc_s : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      ∫ s in (0 : ℝ)..1, F' s θ = deriv g₁ θ / g₁ θ - deriv g₀ θ / g₀ θ := by
    intro θ hθ
    have hθu : θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi) := by rwa [Set.uIcc_of_le (by positivity)]
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s' => Hθ s' θ / H s' θ) (F' s θ) s := by
      intro s hs
      rw [Set.uIcc_of_le zero_le_one] at hs
      have h1m : HasDerivAt (fun s' : ℝ => ((1 - s' : ℝ) : ℂ)) (-1 : ℂ) s := by
        have heq : (fun s' : ℝ => ((1 - s' : ℝ) : ℂ)) = fun s' : ℝ => (1 : ℂ) - (s' : ℂ) := by
          funext s'; push_cast; rfl
        rw [heq]
        simpa using (hasDerivAt_const s (1 : ℂ)).sub (Complex.ofRealCLM.hasDerivAt (x := s))
      have hid : HasDerivAt (fun s' : ℝ => (s' : ℂ)) (1 : ℂ) s := Complex.ofRealCLM.hasDerivAt
      have hH_d : HasDerivAt (fun s' => H s' θ) (Ht θ) s :=
        ((h1m.mul_const (g₀ θ)).add (hid.mul_const (g₁ θ))).congr_deriv (by unfold Ht; ring)
      have hHθ_d : HasDerivAt (fun s' => Hθ s' θ) (Htθ θ) s :=
        ((h1m.mul_const (deriv g₀ θ)).add (hid.mul_const (deriv g₁ θ))).congr_deriv (by unfold Htθ; ring)
      exact hHθ_d.div hH_d (hnz s hs θ hθ)
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (intervalIntegrable_curry_fst hF'_uIcc hθu)
    simpa only [H, Hθ, sub_self, sub_zero, Complex.ofReal_zero, Complex.ofReal_one,
      zero_mul, one_mul, zero_add, add_zero] using h1
  have hftc_θ : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∫ θ in (0 : ℝ)..(2 * Real.pi), F' s θ = 0 := by
    intro s hs
    have hsu : s ∈ Set.uIcc (0 : ℝ) 1 := by rwa [Set.uIcc_of_le zero_le_one]
    let G : ℝ → ℂ := fun θ => Ht θ / H s θ
    have hG_deriv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt G (F' s θ) θ := by
      intro θ hθ
      rw [Set.uIcc_of_le (by positivity)] at hθ
      have hHt_d : HasDerivAt Ht (Htθ θ) θ :=
        ((hg₁.differentiable le_rfl θ).hasDerivAt).sub ((hg₀.differentiable le_rfl θ).hasDerivAt)
      have hH_d : HasDerivAt (H s) (Hθ s θ) θ :=
        (((hg₀.differentiable le_rfl θ).hasDerivAt).const_mul _).add
          (((hg₁.differentiable le_rfl θ).hasDerivAt).const_mul _)
      exact (hHt_d.div hH_d (hnz s hs θ hθ)).congr_deriv (by unfold F'; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv (intervalIntegrable_curry_snd hF'_uIcc hsu)]
    simp only [G, Ht, H, hp₀, hp₁, sub_self]
  have hI_int : ∀ s ∈ Set.Icc (0 : ℝ) 1, IntervalIntegrable (fun θ => Hθ s θ / H s θ) volume 0 (2 * Real.pi) := by
    intro s hs
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by positivity)]
    exact (hHθ_cont.comp (continuous_const.prod_mk continuous_id)).continuousOn.div
      (hH_cont.comp (continuous_const.prod_mk continuous_id)).continuousOn fun θ hθ => hnz s hs θ hθ
  have hI1 : IntervalIntegrable (fun θ => deriv g₁ θ / g₁ θ) volume 0 (2 * Real.pi) := by
    simpa only [H, Hθ, sub_self, Complex.ofReal_zero, Complex.ofReal_one, zero_mul, one_mul, zero_add] using
      hI_int 1 ⟨zero_le_one, le_rfl⟩
  have hI0 : IntervalIntegrable (fun θ => deriv g₀ θ / g₀ θ) volume 0 (2 * Real.pi) := by
    simpa only [H, Hθ, sub_zero, Complex.ofReal_zero, Complex.ofReal_one, zero_mul, one_mul, add_zero] using
      hI_int 0 ⟨le_rfl, zero_le_one⟩
  have hdiff0 : (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv g₁ θ / g₁ θ) -
      (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv g₀ θ / g₀ θ) = 0 := by
    rw [← intervalIntegral.integral_sub hI1 hI0]
    rw [intervalIntegral.integral_congr fun θ hθ =>
      (hftc_s θ (by rwa [Set.uIcc_of_le (by positivity)] at hθ)).symm]
    rw [← fubini_intervalIntegral_le zero_le_one (by positivity) hF'_cont]
    rw [intervalIntegral.integral_congr fun s hs => hftc_θ s (by rwa [Set.uIcc_of_le zero_le_one] at hs),
      intervalIntegral.integral_zero]
  exact sub_eq_zero.1 hdiff0

private lemma contDiff_comp_circPt {a b R : ℝ} (ha : 0 ≤ a) (hRa : a < R) (hRb : R < b)
    {ψ : ℂ → ℂ} (hψ : DifferentiableOn ℂ ψ {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b}) :
    ContDiff ℝ 1 (fun θ : ℝ => ψ (circPt R θ)) := by
  have hopen : IsOpen {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hRpos : 0 < R := lt_of_le_of_lt ha hRa
  have hψ_an : ContDiffOn ℝ 1 ψ {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} :=
    ((hψ.contDiffOn hopen).restrict_scalars ℝ).of_le le_top
  have hcirc_sm : ContDiff ℝ 1 (fun θ : ℝ => circPt R θ) :=
    contDiff_const.mul (Complex.contDiff_exp.comp
      ((Complex.ofRealCLM.contDiff.of_le le_top).mul contDiff_const))
  refine hψ_an.comp_contDiff hcirc_sm fun θ => ?_
  rw [Set.mem_setOf_eq, norm_circPt hRpos.le]
  exact ⟨hRa, hRb⟩

private lemma deriv_comp_circPt {a b R : ℝ} (ha : 0 ≤ a) (hRa : a < R) (hRb : R < b)
    {ψ : ℂ → ℂ} (hψ : DifferentiableOn ℂ ψ {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b}) (θ : ℝ) :
    deriv (fun t : ℝ => ψ (circPt R t)) θ = deriv ψ (circPt R θ) * (Complex.I * circPt R θ) := by
  have hopen : IsOpen {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hRpos : 0 < R := lt_of_le_of_lt ha hRa
  have hmem : circPt R θ ∈ {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} := by
    rw [Set.mem_setOf_eq, norm_circPt hRpos.le]; exact ⟨hRa, hRb⟩
  have h1 : HasDerivAt ψ (deriv ψ (circPt R θ)) (circPt R θ) :=
    (hψ.differentiableAt (hopen.mem_nhds hmem)).hasDerivAt
  exact (h1.comp θ (hasDerivAt_circPt_theta R θ)).deriv

lemma winding_eq_logDeriv_int {a b R : ℝ} (ha : 0 ≤ a) (hRa : a < R) (hRb : R < b)
    {ψ : ℂ → ℂ} (hψ : DifferentiableOn ℂ ψ {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b}) :
    winding ψ R = (2 * Real.pi * Complex.I)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (fun t => ψ (circPt R t)) θ / ψ (circPt R θ) := by
  unfold winding circleInt
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  rw [deriv_comp_circPt ha hRa hRb hψ θ, div_mul_eq_mul_div]

lemma winding_const_eq_zero (c : ℂ) (R : ℝ) : winding (fun _ => c) R = 0 := by
  simp [winding, circleInt]

lemma winding_id_eq_one {R : ℝ} (hR : 0 < R) : winding (fun z : ℂ => z) R = 1 := by
  unfold winding circleInt
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)) Complex.I_ne_zero
  have hint : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      deriv (fun z : ℂ => z) (circPt R θ) / circPt R θ * (Complex.I * circPt R θ) =
      2 * Real.pi * Complex.I := by
    have heq : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        deriv (fun z : ℂ => z) (circPt R θ) / circPt R θ * (Complex.I * circPt R θ) = Complex.I := by
      intro θ _
      have hne : circPt R θ ≠ 0 := by
        intro h; have := norm_circPt hR.le θ; rw [h, norm_zero] at this; linarith only [hR, this]
      rw [deriv_id'']
      field_simp [hne]
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const, sub_zero, Complex.real_smul]
    push_cast; ring
  rw [hint, inv_mul_cancel₀ hpi]

lemma winding_sub_eq_of_lt {a b R : ℝ} (ha : 0 ≤ a) (hRa : a < R) (hRb : R < b)
    {ψ : ℂ → ℂ} (hψ : DifferentiableOn ℂ ψ {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b}) {w : ℂ}
    (hlt : ∀ z : ℂ, ‖z‖ = R → ‖w‖ < ‖ψ z‖) :
    winding (fun z => ψ z - w) R = winding ψ R := by
  have hRpos : 0 < R := lt_of_le_of_lt ha hRa
  have hψw : DifferentiableOn ℂ (fun z => ψ z - w) {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} :=
    hψ.sub (differentiableOn_const w)
  rw [winding_eq_logDeriv_int ha hRa hRb hψw, winding_eq_logDeriv_int ha hRa hRb hψ]
  congr 1
  refine logDeriv_linear_homotopy
    (contDiff_comp_circPt ha hRa hRb hψ) (contDiff_comp_circPt ha hRa hRb hψw)
    (by simp [circPt_periodic]) (by simp [circPt_periodic]) ?_
  intro t ⟨ht0, ht1⟩ θ _
  have hnorm : ‖circPt R θ‖ = R := norm_circPt hRpos.le θ
  have h1 : ‖w‖ < ‖ψ (circPt R θ)‖ := hlt _ hnorm
  have heq : ((1 - t : ℝ) : ℂ) * ψ (circPt R θ) + (t : ℂ) * (ψ (circPt R θ) - w) =
      ψ (circPt R θ) - (t : ℂ) * w := by push_cast; ring
  rw [heq]
  intro hzero
  have h2 : ψ (circPt R θ) = (t : ℂ) * w := sub_eq_zero.1 hzero
  have h3 : ‖ψ (circPt R θ)‖ = t * ‖w‖ := by
    rw [h2, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0]
  have h4 : t * ‖w‖ ≤ ‖w‖ := by nlinarith only [ht1, norm_nonneg w]
  linarith only [h1, h3, h4]

lemma winding_sub_eq_zero_of_gt {a b R : ℝ} (ha : 0 ≤ a) (hRa : a < R) (hRb : R < b)
    {ψ : ℂ → ℂ} (hψ : DifferentiableOn ℂ ψ {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b}) {w : ℂ}
    (hgt : ∀ z : ℂ, ‖z‖ = R → ‖ψ z‖ < ‖w‖) :
    winding (fun z => ψ z - w) R = 0 := by
  have hRpos : 0 < R := lt_of_le_of_lt ha hRa
  have hψw : DifferentiableOn ℂ (fun z => ψ z - w) {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} :=
    hψ.sub (differentiableOn_const w)
  rw [← winding_const_eq_zero (-w) R,
    winding_eq_logDeriv_int ha hRa hRb hψw,
    winding_eq_logDeriv_int ha hRa hRb (differentiableOn_const (-w))]
  congr 1
  refine logDeriv_linear_homotopy
    contDiff_const (contDiff_comp_circPt ha hRa hRb hψw) rfl (by simp [circPt_periodic]) ?_
  intro t ⟨ht0, ht1⟩ θ _
  have hnorm : ‖circPt R θ‖ = R := norm_circPt hRpos.le θ
  have h1 : ‖ψ (circPt R θ)‖ < ‖w‖ := hgt _ hnorm
  have heq : ((1 - t : ℝ) : ℂ) * (-w) + (t : ℂ) * (ψ (circPt R θ) - w) =
      (t : ℂ) * ψ (circPt R θ) - w := by push_cast; ring
  rw [heq]
  intro hzero
  have h2 : w = (t : ℂ) * ψ (circPt R θ) := (sub_eq_zero.1 hzero).symm
  have h3 : ‖w‖ = t * ‖ψ (circPt R θ)‖ := by
    rw [h2, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0]
  have h4 : t * ‖ψ (circPt R θ)‖ ≤ ‖ψ (circPt R θ)‖ := by nlinarith only [ht1, norm_nonneg (ψ (circPt R θ))]
  linarith only [h1, h3, h4]

lemma winding_eq_zero_of_close {a b R : ℝ} (ha : 0 ≤ a) (hRa : a < R) (hRb : R < b)
    {ψ : ℂ → ℂ} (hψ : DifferentiableOn ℂ ψ {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b}) {w₀ : ℂ}
    (hclose : ∀ z : ℂ, ‖z‖ = R → ‖ψ z - w₀‖ < ‖w₀‖) :
    winding ψ R = 0 := by
  have h := winding_sub_eq_zero_of_gt ha hRa hRb (hψ.sub (differentiableOn_const w₀)) (w := -w₀)
    (fun z hz => by simpa [norm_neg] using hclose z hz)
  have heq : (fun z => (ψ z - w₀) - (-w₀)) = ψ := funext fun z => by ring
  rwa [heq] at h

/-- Argument Principle on an annulus: if `winding ψ R₁ ≠ 0`, `‖ψ‖ < ‖w‖` on `‖z‖ = R₁`, and
`‖w‖ < ‖ψ‖` on `‖z‖ = R₂`, then `w` is attained by `ψ` on `{R₁ < ‖z‖ < R₂}`. -/
theorem mem_image_of_winding_ne_zero {a b : ℝ} (ha : 0 ≤ a)
    {ψ : ℂ → ℂ} (hψ : DifferentiableOn ℂ ψ {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b})
    {R₁ R₂ : ℝ} (hR₁ : a < R₁) (hR₁₂ : R₁ < R₂) (hR₂ : R₂ < b)
    (hnz : ∀ z, a < ‖z‖ → ‖z‖ < b → ψ z ≠ 0)
    (hw_ne : winding ψ R₁ ≠ 0) {w : ℂ}
    (hinner : ∀ z : ℂ, ‖z‖ = R₁ → ‖ψ z‖ < ‖w‖)
    (houter : ∀ z : ℂ, ‖z‖ = R₂ → ‖w‖ < ‖ψ z‖) :
    ∃ z : ℂ, R₁ < ‖z‖ ∧ ‖z‖ < R₂ ∧ ψ z = w := by
  by_contra hno
  push_neg at hno
  -- `ψ - w` has no zeros on `{R₁ ≤ ‖z‖ ≤ R₂}`, hence on an open collar `{R₁ - ε < ‖z‖ < R₂ + ε}`.
  have hclosed_nz : ∀ z : ℂ, R₁ ≤ ‖z‖ → ‖z‖ ≤ R₂ → ψ z ≠ w := by
    intro z h1 h2 heq
    rcases h1.eq_or_lt with rfl | h1lt
    · have := hinner z rfl; rw [heq] at this; exact lt_irrefl _ this
    · rcases h2.eq_or_lt with rfl | h2lt
      · have := houter z rfl; rw [heq] at this; exact lt_irrefl _ this
      · exact hno z h1lt h2lt heq
  have hopen_ann : IsOpen {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hopen_nz : IsOpen {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b ∧ ψ z ≠ w} := by
    have h1 : IsOpen ({z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} ∩ ψ ⁻¹' {w}ᶜ) :=
      hψ.continuousOn.isOpen_inter_preimage hopen_ann isOpen_ne
    convert h1 using 1
    ext z; simp [and_assoc]
  -- Find `ε > 0` so `{R₁ - ε < ‖z‖ < R₂ + ε} ⊆ {a < ‖z‖ < b ∧ ψ z ≠ w}`.
  have hex_ε : ∃ ε : ℝ, 0 < ε ∧ a ≤ R₁ - ε ∧ R₂ + ε ≤ b ∧
      ∀ z : ℂ, R₁ - ε < ‖z‖ → ‖z‖ < R₂ + ε → ψ z ≠ w := by
    have hK_comp : IsCompact {z : ℂ | R₁ ≤ ‖z‖ ∧ ‖z‖ ≤ R₂} :=
      (isCompact_closedBall (0 : ℂ) R₂).of_isClosed_subset
        ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
        fun z hz => by simpa [Metric.mem_closedBall, dist_zero_right] using hz.2
    have hK_sub : {z : ℂ | R₁ ≤ ‖z‖ ∧ ‖z‖ ≤ R₂} ⊆ {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b ∧ ψ z ≠ w} :=
      fun z ⟨h1, h2⟩ => ⟨lt_of_lt_of_le hR₁ h1, lt_of_le_of_lt h2 hR₂, hclosed_nz z h1 h2⟩
    have hex_d : ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ {z : ℂ | R₁ ≤ ‖z‖ ∧ ‖z‖ ≤ R₂},
        Metric.ball z δ ⊆ {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b ∧ ψ z ≠ w} := by
      -- Standard Lebesgue number for compact `K` inside open `U`.
      have hcov : ∀ z ∈ {z : ℂ | R₁ ≤ ‖z‖ ∧ ‖z‖ ≤ R₂}, ∃ r : ℝ, 0 < r ∧
          Metric.ball z (2 * r) ⊆ {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b ∧ ψ z ≠ w} := by
        intro z hz
        obtain ⟨r, hr, hbr⟩ := Metric.isOpen_iff.1 hopen_nz z (hK_sub hz)
        exact ⟨r / 2, half_pos hr, by simpa [mul_div_cancel₀] using hbr⟩
      choose r hr hbr using hcov
      obtain ⟨t, ht⟩ := hK_comp.elim_finite_subcover (fun z : {z : ℂ // R₁ ≤ ‖z‖ ∧ ‖z‖ ≤ R₂} => Metric.ball z.1 (r z.1 z.2))
        (fun _ => Metric.isOpen_ball) (fun z hz => Set.mem_iUnion.2 ⟨⟨z, hz⟩, Metric.mem_ball_self (hr z hz)⟩)
      have htne : t.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty.1 hemp] at ht
        have hpt : (R₁ : ℂ) ∈ {z : ℂ | R₁ ≤ ‖z‖ ∧ ‖z‖ ≤ R₂} := by
          rw [Set.mem_setOf_eq, Complex.norm_real, Real.norm_of_nonneg (lt_of_le_of_lt ha hR₁).le]
          exact ⟨le_rfl, hR₁₂.le⟩
        have := ht hpt; simp at this
      let δ := t.inf' htne fun z => r z.1 z.2
      have hδpos : 0 < δ := (Finset.lt_inf'_iff htne).2 fun z _ => hr z.1 z.2
      refine ⟨δ, hδpos, fun z hz y hy => ?_⟩
      obtain ⟨z₀, hz₀t, hzz₀⟩ := Set.mem_iUnion₂.1 (ht hz)
      have hδle : δ ≤ r z₀.1 z₀.2 := Finset.inf'_le (fun z => r z.1 z.2) hz₀t
      refine hbr z₀.1 z₀.2 ?_
      rw [Metric.mem_ball] at hy hzz₀ ⊢
      have htri := dist_triangle y z z₀.1
      linarith only [htri, hy, hzz₀, hδle]
    obtain ⟨δ, hδ, hball⟩ := hex_d
    let ε := min (min (R₁ - a) (b - R₂)) (δ / 2)
    have hε : 0 < ε := lt_min (lt_min (sub_pos.2 hR₁) (sub_pos.2 hR₂)) (half_pos hδ)
    refine ⟨ε, hε, by linarith only [min_le_left (min (R₁ - a) (b - R₂)) (δ / 2), min_le_left (R₁ - a) (b - R₂)],
      by linarith only [min_le_left (min (R₁ - a) (b - R₂)) (δ / 2), min_le_right (R₁ - a) (b - R₂)], fun z h1 h2 => ?_⟩
    by_cases hmid : R₁ ≤ ‖z‖ ∧ ‖z‖ ≤ R₂
    · exact hclosed_nz z hmid.1 hmid.2
    · have hR1pos : 0 < R₁ := lt_of_le_of_lt ha hR₁
      have hz_pos : 0 < ‖z‖ := by
        have : ε ≤ R₁ - a := (min_le_left _ _).trans (min_le_left _ _)
        linarith only [ha, hR₁, h1, this]
      have hε_δ : ε ≤ δ / 2 := min_le_right _ _
      by_cases hlt1 : ‖z‖ < R₁
      · let z₀ : ℂ := ((R₁ / ‖z‖ : ℝ) : ℂ) * z
        have hz₀_norm : ‖z₀‖ = R₁ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hR1pos.le hz_pos.le),
            div_mul_cancel₀ _ hz_pos.ne']
        have hz₀_mem : z₀ ∈ {z : ℂ | R₁ ≤ ‖z‖ ∧ ‖z‖ ≤ R₂} := ⟨hz₀_norm.ge, hz₀_norm.le.trans hR₁₂.le⟩
        have hdist : dist z z₀ < δ := by
          rw [dist_eq_norm]
          have hsub : z - z₀ = (((1 - R₁ / ‖z‖ : ℝ) : ℂ)) * z := by simp only [z₀]; push_cast; ring
          rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, _root_.abs_of_nonpos (by
            have : 1 ≤ R₁ / ‖z‖ := (one_le_div hz_pos).2 hlt1.le; linarith only [this])]
          have : -(1 - R₁ / ‖z‖) * ‖z‖ = R₁ - ‖z‖ := by
            rw [neg_sub, sub_mul, div_mul_cancel₀ _ hz_pos.ne', one_mul]
          rw [this]; linarith only [h1, hε_δ, hδ]
        exact (hball z₀ hz₀_mem hdist).2.2
      · push_neg at hlt1
        have hgt2 : R₂ < ‖z‖ := lt_of_not_ge fun hle2 => hmid ⟨hlt1, hle2⟩
        let z₀ : ℂ := ((R₂ / ‖z‖ : ℝ) : ℂ) * z
        have hR2pos : 0 < R₂ := hR1pos.trans hR₁₂
        have hz₀_norm : ‖z₀‖ = R₂ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hR2pos.le hz_pos.le),
            div_mul_cancel₀ _ hz_pos.ne']
        have hz₀_mem : z₀ ∈ {z : ℂ | R₁ ≤ ‖z‖ ∧ ‖z‖ ≤ R₂} := ⟨hR₁₂.le.trans hz₀_norm.ge, hz₀_norm.le⟩
        have hdist : dist z z₀ < δ := by
          rw [dist_eq_norm]
          have hsub : z - z₀ = (((1 - R₂ / ‖z‖ : ℝ) : ℂ)) * z := by simp only [z₀]; push_cast; ring
          rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, _root_.abs_of_nonneg (by
            have : R₂ / ‖z‖ ≤ 1 := (div_le_one hz_pos).2 hgt2.le; linarith only [this])]
          have : (1 - R₂ / ‖z‖) * ‖z‖ = ‖z‖ - R₂ := by
            rw [sub_mul, one_mul, div_mul_cancel₀ _ hz_pos.ne']
          rw [this]; linarith only [h2, hε_δ, hδ]
        exact (hball z₀ hz₀_mem hdist).2.2
  obtain ⟨ε, hε, ha_le, hb_le, hcollar⟩ := hex_ε
  have hsub_col : {z : ℂ | R₁ - ε < ‖z‖ ∧ ‖z‖ < R₂ + ε} ⊆ {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} :=
    fun z ⟨h1, h2⟩ => ⟨lt_of_le_of_lt ha_le h1, lt_of_lt_of_le h2 hb_le⟩
  have h_eq := winding_eq_of_annulus (le_trans ha ha_le)
    ((hψ.sub (differentiableOn_const w)).mono hsub_col)
    (fun z h1 h2 => sub_ne_zero.2 (hcollar z h1 h2))
    (by linarith only [hε]) hR₁₂.le (by linarith only [hε])
  rw [winding_sub_eq_of_lt ha (hR₁.trans hR₁₂) hR₂ hψ houter,
    winding_sub_eq_zero_of_gt ha hR₁ (hR₁₂.trans hR₂) hψ hinner,
    winding_eq_of_annulus ha hψ hnz hR₁ hR₁₂.le hR₂] at h_eq
  exact hw_ne h_eq

/-- Simple-zero jump formula for an injective holomorphic map `F` on `{a < ‖z‖ < b}`:
for `a < R₁ < ‖z₁‖ < R₂ < b`, `winding (F - F z₁) R₂ - winding (F - F z₁) R₁ = 1`. -/
theorem winding_sub_jump {a b : ℝ} (ha : 0 ≤ a)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b})
    (hinj : Set.InjOn F {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b})
    {R₁ R₂ : ℝ} {z₁ : ℂ} (hR₁ : a < R₁) (hz₁_1 : R₁ < ‖z₁‖) (hz₁_2 : ‖z₁‖ < R₂) (hR₂ : R₂ < b) :
    winding (fun z => F z - F z₁) R₂ - winding (fun z => F z - F z₁) R₁ = 1 := by
  have hopen : IsOpen {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hz₁_mem : z₁ ∈ {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} := ⟨hR₁.trans hz₁_1, hz₁_2.trans hR₂⟩
  let g : ℂ → ℂ := dslope F z₁
  have hg_diff : DifferentiableOn ℂ g {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} :=
    (Complex.differentiableOn_dslope (hopen.mem_nhds hz₁_mem)).2 hF
  have hg_nz : ∀ z, a < ‖z‖ → ‖z‖ < b → g z ≠ 0 := by
    intro z h1 h2
    by_cases hzz : z = z₁
    · subst hzz
      simp only [g, dslope_same]
      exact deriv_ne_zero_of_injOn hopen hF hinj hz₁_mem
    · simp only [g, dslope_of_ne F hzz, slope_def_field]
      exact div_ne_zero (sub_ne_zero.2 fun h => hzz (hinj ⟨h1, h2⟩ hz₁_mem h)) (sub_ne_zero.2 hzz)
  have hsplit : ∀ R : ℝ, a < R → R < b → R ≠ ‖z₁‖ →
      winding (fun z => F z - F z₁) R = winding (fun z => z - z₁) R + winding g R := by
    intro R hRa hRb hRne
    have hRpos : 0 < R := lt_of_le_of_lt ha hRa
    unfold winding circleInt
    rw [← mul_add, ← intervalIntegral.integral_add]
    · congr 1
      refine intervalIntegral.integral_congr fun θ _ => ?_
      have hz_norm : ‖circPt R θ‖ = R := norm_circPt hRpos.le θ
      have hz_mem : circPt R θ ∈ {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} := ⟨by rw [hz_norm]; exact hRa, by rw [hz_norm]; exact hRb⟩
      have hne : circPt R θ ≠ z₁ := fun h => hRne (by rw [← hz_norm, h])
      have hgnz : g (circPt R θ) ≠ 0 := hg_nz _ hz_mem.1 hz_mem.2
      have hsub_ne : circPt R θ - z₁ ≠ 0 := sub_ne_zero.2 hne
      have hfac : (fun z => F z - F z₁) =ᶠ[𝓝 (circPt R θ)] (fun z => (z - z₁) * g z) := by
        filter_upwards [isOpen_ne.mem_nhds hne] with z hz
        simp only [g, dslope_of_ne F hz, slope_def_field]
        field_simp [sub_ne_zero.2 hz]
      have hd_g : HasDerivAt g (deriv g (circPt R θ)) (circPt R θ) :=
        (hg_diff.differentiableAt (hopen.mem_nhds hz_mem)).hasDerivAt
      have hd_sub : HasDerivAt (fun z => z - z₁) 1 (circPt R θ) := (hasDerivAt_id _).sub_const z₁
      have hd_prod : HasDerivAt (fun z => (z - z₁) * g z)
          (1 * g (circPt R θ) + (circPt R θ - z₁) * deriv g (circPt R θ)) (circPt R θ) :=
        hd_sub.mul hd_g
      have hd_F : deriv (fun z => F z - F z₁) (circPt R θ) =
          g (circPt R θ) + (circPt R θ - z₁) * deriv g (circPt R θ) := by
        rw [hfac.deriv_eq, hd_prod.deriv, one_mul]
      have hval : F (circPt R θ) - F z₁ = (circPt R θ - z₁) * g (circPt R θ) := hfac.self_of_nhds
      dsimp only
      rw [hd_F, hval, hd_sub.deriv]
      field_simp [hsub_ne, hgnz]
      ring
    · refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by positivity)]
      have hd1 : DifferentiableOn ℂ (fun z => deriv (fun w => w - z₁) z / (z - z₁))
          ({z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} \ {z₁}) :=
        (diffOn_deriv_of_diffOn (hopen.sdiff isClosed_singleton)
          (differentiableOn_id.sub (differentiableOn_const z₁))).div
          (differentiableOn_id.sub (differentiableOn_const z₁)) fun z hz => sub_ne_zero.2 hz.2
      exact (hd1.continuousOn.comp (continuous_circPt.comp (continuous_const.prod_mk continuous_id)).continuousOn
        fun θ _ => ⟨⟨by change a < ‖circPt R θ‖; rw [norm_circPt hRpos.le θ]; exact hRa,
          by change ‖circPt R θ‖ < b; rw [norm_circPt hRpos.le θ]; exact hRb⟩,
          fun h => hRne (by change circPt R θ = z₁ at h; rw [← norm_circPt hRpos.le θ, h])⟩).mul
        (continuousOn_const.mul (continuous_circPt.comp (continuous_const.prod_mk continuous_id)).continuousOn)
    · refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by positivity)]
      have hd2 : DifferentiableOn ℂ (fun z => deriv g z / g z) {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} :=
        (diffOn_deriv_of_diffOn hopen hg_diff).div hg_diff fun z hz => hg_nz z hz.1 hz.2
      exact (hd2.continuousOn.comp (continuous_circPt.comp (continuous_const.prod_mk continuous_id)).continuousOn
        fun θ _ => ⟨by change a < ‖circPt R θ‖; rw [norm_circPt hRpos.le θ]; exact hRa,
          by change ‖circPt R θ‖ < b; rw [norm_circPt hRpos.le θ]; exact hRb⟩).mul
        (continuousOn_const.mul (continuous_circPt.comp (continuous_const.prod_mk continuous_id)).continuousOn)
  rw [hsplit R₂ (hR₁.trans (hz₁_1.trans hz₁_2)) hR₂ hz₁_2.ne',
    hsplit R₁ hR₁ ((hz₁_1.trans hz₁_2).trans hR₂) hz₁_1.ne]
  have hg_eq : winding g R₂ = winding g R₁ :=
    winding_eq_of_annulus ha hg_diff hg_nz hR₁ (hz₁_1.trans hz₁_2).le hR₂
  have hw2 : winding (fun z => z - z₁) R₂ = 1 := by
    have h1 := winding_sub_eq_of_lt ha (hR₁.trans (hz₁_1.trans hz₁_2)) hR₂ (ψ := fun z : ℂ => z)
      differentiableOn_id (fun z hz => by rw [hz]; exact hz₁_2)
    rw [h1, winding_id_eq_one (lt_of_le_of_lt ha (hR₁.trans (hz₁_1.trans hz₁_2)))]
  have hw1 : winding (fun z => z - z₁) R₁ = 0 :=
    winding_sub_eq_zero_of_gt ha hR₁ ((hz₁_1.trans hz₁_2).trans hR₂) (ψ := fun z : ℂ => z)
      differentiableOn_id (fun z hz => by rw [hz]; exact hz₁_1)
  rw [hg_eq, hw2, hw1]
  ring

lemma winding_inv {a b R : ℝ} (ha : 0 ≤ a) (hRa : a < R) (hRb : R < b)
    {ψ : ℂ → ℂ} (hψ : DifferentiableOn ℂ ψ {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b})
    (hnz : ∀ z, a < ‖z‖ → ‖z‖ < b → ψ z ≠ 0) :
    winding (fun z => (ψ z)⁻¹) R = -winding ψ R := by
  have hopen : IsOpen {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hRpos : 0 < R := lt_of_le_of_lt ha hRa
  unfold winding circleInt
  rw [← mul_neg, ← intervalIntegral.integral_neg]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have hmem : circPt R θ ∈ {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} :=
    ⟨by rw [norm_circPt hRpos.le θ]; exact hRa, by rw [norm_circPt hRpos.le θ]; exact hRb⟩
  have h1 := (hψ.differentiableAt (hopen.mem_nhds hmem)).hasDerivAt
  have hinv := h1.inv (hnz _ hmem.1 hmem.2)
  change deriv (fun z => (ψ z)⁻¹) (circPt R θ) / (ψ (circPt R θ))⁻¹ * (Complex.I * circPt R θ) = _
  rw [hinv.deriv]
  field_simp [hnz _ hmem.1 hmem.2]
  ring

/-! ### Section 2: Single-valued logarithm and uniform diameter bound when `winding = 0` -/

/-- If `ψ` is holomorphic and nonvanishing on `{a < ‖z‖ < b}` with `winding ψ R₀ = 0`, then `ψ`
admits a single-valued holomorphic logarithm `F` on `{a < ‖z‖ < b}`. -/
theorem exists_holomorphic_log_of_winding_zero {a b : ℝ} (ha : 0 ≤ a)
    {ψ : ℂ → ℂ} (hψ : DifferentiableOn ℂ ψ {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b})
    (hnz : ∀ z, a < ‖z‖ → ‖z‖ < b → ψ z ≠ 0)
    {R₀ : ℝ} (hR₀a : a < R₀) (hR₀b : R₀ < b) (hw0 : winding ψ R₀ = 0) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} ∧
      ∀ z : ℂ, a < ‖z‖ → ‖z‖ < b → Complex.exp (F z) = ψ z := by
  have hopen : IsOpen {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hq_diff : DifferentiableOn ℂ (fun z => deriv ψ z / ψ z) {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} :=
    (diffOn_deriv_of_diffOn hopen hψ).div hψ fun z hz => hnz z hz.1 hz.2
  have hcirc0 : ∀ R : ℝ, a < R → R < b → circleInt (fun z => deriv ψ z / ψ z) R = 0 := by
    intro R hRa hRb
    have h1 := winding_eq_of_annulus_symm ha hψ hnz hRa hRb hR₀a hR₀b
    rw [hw0] at h1
    unfold winding at h1
    have hpi : (2 * Real.pi * Complex.I : ℂ)⁻¹ ≠ 0 := inv_ne_zero
      (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)) Complex.I_ne_zero)
    exact (mul_eq_zero.1 h1).resolve_left hpi
  -- Define `F(z)` along the radial + circular path from `R₀` to `‖z‖` to `z`.
  let q : ℂ → ℂ := fun z => deriv ψ z / ψ z
  let radial : ℝ → ℂ := fun r => ∫ ρ in R₀..r, q (ρ : ℂ)
  let angular : ℝ → ℝ → ℂ := fun r φ =>
    ∫ θ in (0 : ℝ)..φ, q (circPt r θ) * (Complex.I * circPt r θ)
  let F : ℂ → ℂ := fun z => Complex.log (ψ (R₀ : ℂ)) + radial ‖z‖ + angular ‖z‖ (Complex.arg z)
  -- Key identity: `angular r (φ + 2π) = angular r φ` since `circleInt q r = 0`.
  have hang_per : ∀ r : ℝ, a < r → r < b → ∀ φ : ℝ, angular r (φ + 2 * Real.pi) = angular r φ := by
    intro r hra hrb φ
    have hrpos : 0 < r := lt_of_le_of_lt ha hra
    have hcont : Continuous (fun θ : ℝ => q (circPt r θ) * (Complex.I * circPt r θ)) := by
      have h1 : ContinuousOn (fun θ : ℝ => q (circPt r θ)) Set.univ :=
        hq_diff.continuousOn.comp
          ((continuous_circPt.comp (continuous_const.prod_mk continuous_id)).continuousOn (s := Set.univ))
          fun θ _ => ⟨by change a < ‖circPt r θ‖; rw [norm_circPt hrpos.le θ]; exact hra,
            by change ‖circPt r θ‖ < b; rw [norm_circPt hrpos.le θ]; exact hrb⟩
      rw [← continuous_iff_continuousOn_univ] at h1
      exact h1.mul (continuous_const.mul (continuous_circPt.comp (continuous_const.prod_mk continuous_id)))
    have hper : Function.Periodic (fun θ : ℝ => q (circPt r θ) * (Complex.I * circPt r θ)) (2 * Real.pi) := by
      intro θ
      have hcp : circPt r (θ + 2 * Real.pi) = circPt r θ := by
        unfold circPt; push_cast; rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      dsimp only
      rw [hcp]
    unfold angular
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 φ) (hcont.intervalIntegrable φ (φ + 2 * Real.pi))]
    have hshift : ∫ θ in φ..(φ + 2 * Real.pi), q (circPt r θ) * (Complex.I * circPt r θ) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), q (circPt r θ) * (Complex.I * circPt r θ) := by
      simpa using hper.intervalIntegral_add_eq φ 0
    rw [hshift, show ∫ θ in (0 : ℝ)..(2 * Real.pi), q (circPt r θ) * (Complex.I * circPt r θ) = circleInt q r from rfl,
      hcirc0 r hra hrb, add_zero]
  -- For any `z₀ ∈ {a < ‖z‖ < b}`, `F` is locally a primitive of `q` on a small ball `B(z₀, δ)`!
  have hF_deriv : ∀ z₀ ∈ {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b}, HasDerivAt F (q z₀) z₀ := by
    intro z₀ ⟨hz₀a, hz₀b⟩
    have hz₀_pos : 0 < ‖z₀‖ := lt_of_le_of_lt ha hz₀a
    -- Define the local single-valued primitive `P(z) = F(z₀) + ∫_0^1 q(z₀ + t(z - z₀)) * (z - z₀) dt`
    -- on `B(z₀, δ)` and verify `F = P` on `B(z₀, δ)`!
    -- Even simpler: on `B(z₀, δ)`, choose a smooth polar coordinate `(r(z), φ(z))` with
    -- `z = r(z) * exp(φ(z) * I)` (avoiding the branch cut of `arg` by shifting by `2π` if `arg z₀ = π`!),
    -- and verify `d/dr (radial r + angular r φ) = q(r e^{iφ}) e^{iφ}` and `d/dφ (...) = q(r e^{iφ}) i r e^{iφ}`!
    let δ : ℝ := min (min (‖z₀‖ - a) (b - ‖z₀‖)) (‖z₀‖ / 2)
    have hδ : 0 < δ := lt_min (lt_min (sub_pos.2 hz₀a) (sub_pos.2 hz₀b)) (half_pos hz₀_pos)
    -- `G(r, φ) := radial r + angular r φ` satisfies `∂_r G = q(r e^{iφ}) e^{iφ}` and `∂_φ G = q(r e^{iφ}) i r e^{iφ}`.
    have hG_r : ∀ r : ℝ, a < r → r < b → ∀ φ : ℝ,
        HasDerivAt (fun r' => radial r' + angular r' φ)
          (q (circPt r φ) * Complex.exp ((φ : ℂ) * Complex.I)) r := by
      intro r hra hrb φ
      have hrpos : 0 < r := lt_of_le_of_lt ha hra
      have hrad : HasDerivAt radial (q (r : ℂ)) r := by
        have hcont : ContinuousAt (fun ρ : ℝ => q (ρ : ℂ)) r :=
          (hq_diff.continuousOn.continuousAt (hopen.mem_nhds ⟨by simpa [Real.norm_of_nonneg hrpos.le] using hra,
            by simpa [Real.norm_of_nonneg hrpos.le] using hrb⟩)).comp Complex.continuous_ofReal.continuousAt
        have hmem_i : ∀ ρ ∈ Set.uIcc R₀ r, ρ ∈ Set.Ioo a b := by
          intro ρ hρ
          rcases le_total R₀ r with hle | hle
          · rw [Set.uIcc_of_le hle] at hρ; exact ⟨lt_of_lt_of_le hR₀a hρ.1, lt_of_le_of_lt hρ.2 hrb⟩
          · rw [Set.uIcc_of_ge hle] at hρ; exact ⟨lt_of_lt_of_le hra hρ.1, lt_of_le_of_lt hρ.2 hR₀b⟩
        have hint_rad : ∀ᶠ r' in 𝓝 r, IntervalIntegrable (fun ρ : ℝ => q (ρ : ℂ)) volume R₀ r' := by
          filter_upwards [Ioo_mem_nhds hra hrb] with r' ⟨hr'a, hr'b⟩
          refine ContinuousOn.intervalIntegrable ?_
          refine hq_diff.continuousOn.comp Complex.continuous_ofReal.continuousOn fun ρ hρ => ?_
          have hρ' : a < ρ ∧ ρ < b := by
            rcases le_total R₀ r' with hle | hle
            · rw [Set.uIcc_of_le hle] at hρ; exact ⟨lt_of_lt_of_le hR₀a hρ.1, lt_of_le_of_lt hρ.2 hr'b⟩
            · rw [Set.uIcc_of_ge hle] at hρ; exact ⟨lt_of_lt_of_le hr'a hρ.1, lt_of_le_of_lt hρ.2 hR₀b⟩
          have hρpos : 0 < ρ := lt_of_le_of_lt ha hρ'.1
          rw [Set.mem_setOf_eq, Complex.norm_real, Real.norm_of_nonneg hρpos.le]
          exact hρ'
        exact intervalIntegral.integral_hasDerivAt_right (hint_rad.self_of_nhds)
          (by
            have hcont_ioo : ContinuousOn (fun t : ℝ => q (t : ℂ)) (Set.Ioo a b) :=
              hq_diff.continuousOn.comp (Complex.continuous_ofReal.continuousOn (s := Set.Ioo a b))
                fun ρ ⟨hρa, hρb⟩ => by
                  have hρpos : 0 < ρ := lt_of_le_of_lt ha hρa
                  rw [Set.mem_setOf_eq, Complex.norm_real, Real.norm_of_nonneg hρpos.le]
                  exact ⟨hρa, hρb⟩
            exact hcont_ioo.stronglyMeasurableAtFilter isOpen_Ioo r ⟨hra, hrb⟩)
          hcont
      -- Differentiate `angular r' φ` via Fubini + FTC on `uIcc r r' ×ˢ uIcc 0 φ`!
      have hang : HasDerivAt (fun r' => angular r' φ)
          (q (circPt r φ) * Complex.exp ((φ : ℂ) * Complex.I) - q (r : ℂ)) r := by
        let g_r : ℝ → ℂ := fun s => q (circPt s φ) * Complex.exp ((φ : ℂ) * Complex.I) - q (s : ℂ)
        have hg_cont : ContinuousOn g_r (Set.Ioo a b) := by
          have h1 : ContinuousOn (fun s : ℝ => q (circPt s φ)) (Set.Ioo a b) :=
            hq_diff.continuousOn.comp
              ((continuous_circPt.comp (continuous_id.prod_mk continuous_const)).continuousOn (s := Set.Ioo a b))
              fun s ⟨hsa, hsb⟩ => by
                have hspos : 0 < s := lt_of_le_of_lt ha hsa
                change a < ‖circPt s φ‖ ∧ ‖circPt s φ‖ < b
                rw [norm_circPt hspos.le]; exact ⟨hsa, hsb⟩
          have h2 : ContinuousOn (fun s : ℝ => q (s : ℂ)) (Set.Ioo a b) :=
            hq_diff.continuousOn.comp (Complex.continuous_ofReal.continuousOn (s := Set.Ioo a b))
              fun s ⟨hsa, hsb⟩ => by
                have hspos : 0 < s := lt_of_le_of_lt ha hsa
                rw [Set.mem_setOf_eq, Complex.norm_real, Real.norm_of_nonneg hspos.le]; exact ⟨hsa, hsb⟩
          exact (h1.mul continuousOn_const).sub h2
        have hang_eq : ∀ r' ∈ Set.Ioo a b, angular r' φ = angular r φ + ∫ s in r..r', g_r s := by
          intro r' ⟨hr'a, hr'b⟩
          let K : Set (ℝ × ℝ) := Set.uIcc r r' ×ˢ Set.uIcc (0 : ℝ) φ
          have hK_mem : ∀ p ∈ K, circPt p.1 p.2 ∈ {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} := by
            intro p ⟨hp1, _⟩
            have hp_ab : a < p.1 ∧ p.1 < b := by
              rcases le_total r r' with hle | hle
              · rw [Set.uIcc_of_le hle] at hp1; exact ⟨lt_of_lt_of_le hra hp1.1, lt_of_le_of_lt hp1.2 hr'b⟩
              · rw [Set.uIcc_of_ge hle] at hp1; exact ⟨lt_of_lt_of_le hr'a hp1.1, lt_of_le_of_lt hp1.2 hrb⟩
            have hp_pos : 0 < p.1 := lt_of_le_of_lt ha hp_ab.1
            rw [Set.mem_setOf_eq, norm_circPt hp_pos.le]; exact hp_ab
          let F' : ℝ → ℝ → ℂ := fun s θ =>
            (deriv q (circPt s θ) * Complex.exp ((θ : ℂ) * Complex.I)) * (Complex.I * circPt s θ) +
            q (circPt s θ) * (Complex.I * Complex.exp ((θ : ℂ) * Complex.I))
          have hF'_cont : ContinuousOn (fun p : ℝ × ℝ => F' p.1 p.2) K := by
            have hq_c := hq_diff.continuousOn.comp continuous_circPt.continuousOn hK_mem
            have hdq_c := (contOn_deriv_of_diffOn hopen hq_diff).comp continuous_circPt.continuousOn hK_mem
            have hexp_c : ContinuousOn (fun p : ℝ × ℝ => Complex.exp ((p.2 : ℂ) * Complex.I)) K :=
              (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)).continuousOn
            exact ((hdq_c.mul hexp_c).mul (continuousOn_const.mul continuous_circPt.continuousOn)).add
              (hq_c.mul (continuousOn_const.mul hexp_c))
          have hftc_s : ∀ θ ∈ Set.uIcc (0 : ℝ) φ,
              ∫ s in r..r', F' s θ =
                q (circPt r' θ) * (Complex.I * circPt r' θ) - q (circPt r θ) * (Complex.I * circPt r θ) := by
            intro θ hθ
            have hderiv : ∀ s ∈ Set.uIcc r r',
                HasDerivAt (fun s' => q (circPt s' θ) * (Complex.I * circPt s' θ)) (F' s θ) s := by
              intro s hs
              have hqd := (hq_diff.differentiableAt (hopen.mem_nhds (hK_mem (s, θ) ⟨hs, hθ⟩))).hasDerivAt
              exact (hqd.comp s (hasDerivAt_circPt_radius s θ)).mul ((hasDerivAt_circPt_radius s θ).const_mul Complex.I)
            exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (intervalIntegrable_curry_fst hF'_cont hθ)
          have hftc_θ : ∀ s ∈ Set.uIcc r r', ∫ θ in (0 : ℝ)..φ, F' s θ = g_r s := by
            intro s hs
            have hs_ab : a < s ∧ s < b := by
              rcases le_total r r' with hle | hle
              · rw [Set.uIcc_of_le hle] at hs; exact ⟨lt_of_lt_of_le hra hs.1, lt_of_le_of_lt hs.2 hr'b⟩
              · rw [Set.uIcc_of_ge hle] at hs; exact ⟨lt_of_lt_of_le hr'a hs.1, lt_of_le_of_lt hs.2 hrb⟩
            have hspos : 0 < s := lt_of_le_of_lt ha hs_ab.1
            let G : ℝ → ℂ := fun θ => (s : ℂ)⁻¹ * (q (circPt s θ) * circPt s θ)
            have hGd : ∀ θ ∈ Set.uIcc (0 : ℝ) φ, HasDerivAt G (F' s θ) θ := by
              intro θ hθ
              have hqd := (hq_diff.differentiableAt (hopen.mem_nhds (hK_mem (s, θ) ⟨hs, hθ⟩))).hasDerivAt
              have h1 := ((hqd.comp θ (hasDerivAt_circPt_theta s θ)).mul (hasDerivAt_circPt_theta s θ)).const_mul (s : ℂ)⁻¹
              refine h1.congr_deriv ?_
              have hsne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hspos.ne'
              unfold F' circPt; field_simp [hsne]; ring
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hGd (intervalIntegrable_curry_snd hF'_cont hs)]
            have hsne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hspos.ne'
            simp only [G, g_r, circPt, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
            field_simp [hsne]
            ring
          have hA_int : ∀ s ∈ Set.uIcc r r',
              IntervalIntegrable (fun θ => q (circPt s θ) * (Complex.I * circPt s θ)) volume 0 φ := by
            intro s hs
            exact ContinuousOn.intervalIntegrable ((hq_diff.continuousOn.comp
              (continuous_circPt.comp (continuous_const.prod_mk continuous_id)).continuousOn
              fun θ hθ => hK_mem (s, θ) ⟨hs, hθ⟩).mul
              (continuousOn_const.mul (continuous_circPt.comp (continuous_const.prod_mk continuous_id)).continuousOn))
          have hsub : angular r' φ - angular r φ = ∫ s in r..r', g_r s := by
            unfold angular
            rw [← intervalIntegral.integral_sub (hA_int r' Set.right_mem_uIcc) (hA_int r Set.left_mem_uIcc)]
            rw [intervalIntegral.integral_congr fun θ hθ => (hftc_s θ hθ).symm]
            rw [← fubini_intervalIntegral hF'_cont]
            exact intervalIntegral.integral_congr fun s hs => hftc_θ s hs
          linear_combination hsub
        have hev : (fun r' => angular r' φ) =ᶠ[𝓝 r] (fun r' => angular r φ + ∫ s in r..r', g_r s) := by
          filter_upwards [Ioo_mem_nhds hra hrb] with r' hr'
          exact hang_eq r' hr'
        have hd_int : HasDerivAt (fun r' => angular r φ + ∫ s in r..r', g_r s) (g_r r) r := by
          simpa using (hasDerivAt_const r (angular r φ)).add
            (intervalIntegral.integral_hasDerivAt_right
              (ContinuousOn.intervalIntegrable (hg_cont.mono (by rw [Set.uIcc_self]; exact Set.singleton_subset_iff.2 ⟨hra, hrb⟩)))
              (hg_cont.stronglyMeasurableAtFilter isOpen_Ioo r ⟨hra, hrb⟩)
              (hg_cont.continuousAt (Ioo_mem_nhds hra hrb)))
        exact hd_int.congr_of_eventuallyEq hev
      exact (hrad.add hang).congr_deriv (by ring)
    -- Now use `z = z₀ * exp(w)` (i.e. `w = log(z / z₀)` near `0`) so `r = ‖z₀‖ e^{Re w}`, `φ = arg z₀ + Im w`!
    -- Even simpler: let `L(z) := Complex.log (z / z₀)`; near `z₀`, `z / z₀ ∈ slitPlane`, so
    -- `r(z) = ‖z₀‖ * Real.exp (L z).re` and `φ(z) = Complex.arg z₀ + (L z).im` satisfy
    -- `circPt (r z) (φ z) = z`, AND `angular ‖z‖ (arg z) = angular (r z) (φ z)` by `hang_per`!
    let L : ℂ → ℂ := fun z => Complex.log (z / z₀)
    have hL_deriv : HasDerivAt L (z₀⁻¹) z₀ := by
      have hdiv : HasDerivAt (fun z : ℂ => z / z₀) (1 / z₀) z₀ := (hasDerivAt_id z₀).div_const z₀
      have h1 : z₀ / z₀ ∈ Complex.slitPlane := by
        rw [div_self (norm_pos_iff.1 hz₀_pos)]; exact Or.inl zero_lt_one
      have hlog := HasDerivAt.comp (h := fun z : ℂ => z / z₀) z₀ (Complex.hasDerivAt_log h1) hdiv
      refine hlog.congr_deriv ?_
      have hz₀_ne : z₀ ≠ 0 := norm_pos_iff.1 hz₀_pos
      field_simp [hz₀_ne]
    let G0 : ℝ × ℝ → ℂ := fun p => Complex.log (ψ (R₀ : ℂ)) + (radial p.1 + angular p.1 p.2)
    -- Prove `F` agrees eventually near `z₀` with `z ↦ G0 (‖z‖, Complex.arg z₀ + (L z).im)`!
    have hF_eq_G0 : F =ᶠ[𝓝 z₀] fun z => G0 (‖z‖, Complex.arg z₀ + (L z).im) := by
      have hL_cont : ContinuousAt L z₀ := hL_deriv.continuousAt
      have hL0 : L z₀ = 0 := by simp [L, div_self (norm_pos_iff.1 hz₀_pos)]
      have him_small : ∀ᶠ z in 𝓝 z₀, |(L z).im| < Real.pi / 2 := by
        have h1 : ContinuousAt (fun z => |(L z).im|) z₀ :=
          continuous_abs.continuousAt.comp (Complex.continuous_im.continuousAt.comp hL_cont)
        exact h1.eventually (gt_mem_nhds (by dsimp only; rw [hL0]; simp [Real.pi_pos]))
      filter_upwards [hopen.mem_nhds ⟨hz₀a, hz₀b⟩, him_small] with z ⟨hza, hzb⟩ him
      have hz_pos : 0 < ‖z‖ := lt_of_le_of_lt ha hza
      have hz_ne : z ≠ 0 := norm_pos_iff.1 hz_pos
      have hz₀_ne : z₀ ≠ 0 := norm_pos_iff.1 hz₀_pos
      -- `circPt ‖z‖ (arg z₀ + (L z).im) = z = circPt ‖z‖ (arg z)` ⇒ the two angles differ by `2π k` (`k ∈ {-1, 0, 1}`).
      have hexp_eq : Complex.exp (((Complex.arg z₀ + (L z).im : ℝ) : ℂ) * Complex.I) =
          Complex.exp ((Complex.arg z : ℂ) * Complex.I) := by
        have hnorm_L : Real.exp (L z).re = ‖z‖ / ‖z₀‖ := by
          simp only [L, Complex.log_re, ← Complex.norm_eq_abs, norm_div]
          exact Real.exp_log (div_pos hz_pos hz₀_pos)
        have h1 : z / z₀ = Complex.exp (L z) := (Complex.exp_log (div_ne_zero hz_ne hz₀_ne)).symm
        have h2 : z = (‖z₀‖ : ℂ) * Complex.exp ((Complex.arg z₀ : ℂ) * Complex.I) *
            ((Real.exp (L z).re : ℂ) * Complex.exp (((L z).im : ℂ) * Complex.I)) := by
          have ha0 := norm_mul_exp_arg_mul_I z₀
          have heL : Complex.exp (L z) = (Real.exp (L z).re : ℂ) * Complex.exp (((L z).im : ℂ) * Complex.I) := by
            conv_lhs => rw [← Complex.re_add_im (L z)]
            rw [Complex.exp_add, Complex.ofReal_exp]
          calc z = z₀ * (z / z₀) := by field_simp [hz₀_ne]
            _ = ((‖z₀‖ : ℂ) * Complex.exp ((Complex.arg z₀ : ℂ) * Complex.I)) *
                ((Real.exp (L z).re : ℂ) * Complex.exp (((L z).im : ℂ) * Complex.I)) := by
                  rw [ha0, h1, heL]
        have h3 : z = (‖z‖ : ℂ) * Complex.exp (((Complex.arg z₀ + (L z).im : ℝ) : ℂ) * Complex.I) := by
          have hnorm0_ne : (‖z₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hz₀_pos.ne'
          calc z = (‖z₀‖ : ℂ) * Complex.exp ((Complex.arg z₀ : ℂ) * Complex.I) *
                ((Real.exp (L z).re : ℂ) * Complex.exp (((L z).im : ℂ) * Complex.I)) := h2
            _ = (‖z₀‖ : ℂ) * Complex.exp ((Complex.arg z₀ : ℂ) * Complex.I) *
                (((‖z‖ / ‖z₀‖ : ℝ) : ℂ) * Complex.exp (((L z).im : ℂ) * Complex.I)) := by rw [hnorm_L]
            _ = (‖z‖ : ℂ) * Complex.exp (((Complex.arg z₀ + (L z).im : ℝ) : ℂ) * Complex.I) := by
                simp only [Complex.ofReal_div, Complex.ofReal_add, add_mul, Complex.exp_add]
                calc (‖z₀‖ : ℂ) * Complex.exp ((Complex.arg z₀ : ℂ) * Complex.I) *
                      ((‖z‖ : ℂ) / (‖z₀‖ : ℂ) * Complex.exp (((L z).im : ℂ) * Complex.I))
                    = ((‖z₀‖ : ℂ) * ((‖z‖ : ℂ) / (‖z₀‖ : ℂ))) *
                      (Complex.exp ((Complex.arg z₀ : ℂ) * Complex.I) * Complex.exp (((L z).im : ℂ) * Complex.I)) := by ring
                  _ = (‖z‖ : ℂ) * (Complex.exp ((Complex.arg z₀ : ℂ) * Complex.I) * Complex.exp (((L z).im : ℂ) * Complex.I)) := by
                      rw [mul_div_cancel₀ _ hnorm0_ne]
        have h4 : z = (‖z‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I) :=
          (norm_mul_exp_arg_mul_I z).symm
        exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hz_pos.ne') (h3.symm.trans h4)
      have hdiff := Complex.exp_eq_exp_iff_exists_int.1 hexp_eq
      obtain ⟨k, hk⟩ := hdiff
      have hreal_diff : Complex.arg z₀ + (L z).im = Complex.arg z + (k : ℝ) * (2 * Real.pi) := by
        have h1 := congrArg (fun w : ℂ => (w / Complex.I).re) hk
        dsimp only at h1
        have hdivI : ∀ x : ℝ, (((x : ℂ) * Complex.I) / Complex.I).re = x := fun x => by
          rw [mul_div_cancel_right₀ _ Complex.I_ne_zero, Complex.ofReal_re]
        have hrhs : (((Complex.arg z : ℂ) * Complex.I + (k : ℂ) * (2 * Real.pi * Complex.I)) / Complex.I).re =
            Complex.arg z + (k : ℝ) * (2 * Real.pi) := by
          have : ((Complex.arg z : ℂ) * Complex.I + (k : ℂ) * (2 * Real.pi * Complex.I)) / Complex.I =
              ((Complex.arg z + (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
            rw [add_div, mul_div_cancel_right₀ _ Complex.I_ne_zero, ← mul_assoc,
              mul_div_cancel_right₀ _ Complex.I_ne_zero]
            push_cast; ring
          rw [this, Complex.ofReal_re]
        rw [hdivI, hrhs] at h1
        exact h1
      -- Show `angular ‖z‖ (φ + k * 2π) = angular ‖z‖ φ` for all `k : ℤ`.
      have hang_int : ∀ m : ℤ, ∀ φ : ℝ, angular ‖z‖ (φ + (m : ℝ) * (2 * Real.pi)) = angular ‖z‖ φ := by
        intro m
        induction m using Int.induction_on with
        | hz => intro φ; simp
        | hp n ih =>
          intro φ
          have heq : φ + (((n : ℤ) + 1 : ℤ) : ℝ) * (2 * Real.pi) =
              (φ + ((n : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
          rw [heq, hang_per ‖z‖ hza hzb, ih]
        | hn n ih =>
          intro φ
          have heq : φ + ((-(n : ℤ) : ℤ) : ℝ) * (2 * Real.pi) =
              (φ + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
          have h1 := (hang_per ‖z‖ hza hzb (φ + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi))).symm
          rw [← heq] at h1
          exact h1.trans (ih φ)
      simp only [F, G0, hreal_diff, hang_int, add_assoc]
    -- Compute the Fréchet derivative of `z ↦ G0 (‖z‖, arg z₀ + (L z).im)` at `z₀` and match `q z₀`!
    -- Even better: `z ↦ (‖z‖, arg z₀ + (L z).im) = (‖z₀‖ * exp (L z).re, arg z₀ + (L z).im)`!
    have hG0_fderiv : HasFDerivAt G0
        (ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ)
            (q z₀ * Complex.exp ((Complex.arg z₀ : ℂ) * Complex.I)) +
         ContinuousLinearMap.smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)
            (q z₀ * (Complex.I * z₀)))
        (‖z₀‖, Complex.arg z₀) := by
      have hG_phi : ∀ r : ℝ, a < r → r < b → ∀ φ : ℝ,
          HasDerivAt (fun φ' => radial r + angular r φ') (q (circPt r φ) * (Complex.I * circPt r φ)) φ := by
        intro r hra hrb φ
        have hrpos : 0 < r := lt_of_le_of_lt ha hra
        have hcont : Continuous (fun θ : ℝ => q (circPt r θ) * (Complex.I * circPt r θ)) := by
          have h1 : ContinuousOn (fun θ : ℝ => q (circPt r θ)) Set.univ :=
            hq_diff.continuousOn.comp
              ((continuous_circPt.comp (continuous_const.prod_mk continuous_id)).continuousOn (s := Set.univ))
              fun θ _ => ⟨by change a < ‖circPt r θ‖; rw [norm_circPt hrpos.le θ]; exact hra,
                by change ‖circPt r θ‖ < b; rw [norm_circPt hrpos.le θ]; exact hrb⟩
          rw [← continuous_iff_continuousOn_univ] at h1
          exact h1.mul (continuous_const.mul (continuous_circPt.comp (continuous_const.prod_mk continuous_id)))
        exact (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 φ)
          hcont.stronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt).const_add (radial r)
      -- Use `hasFDerivAt_iff_tendsto` with `G0(r, φ) - G0(r₀, φ₀) = (G0(r, φ) - G0(r₀, φ)) + (G0(r₀, φ) - G0(r₀, φ₀))`!
      rw [hasFDerivAt_iff_isLittleO_nhds_zero]
      have hA : (fun h : ℝ × ℝ => G0 (‖z₀‖ + h.1, Complex.arg z₀ + h.2) - G0 (‖z₀‖, Complex.arg z₀) -
          (h.1 • (q z₀ * Complex.exp ((Complex.arg z₀ : ℂ) * Complex.I)) +
           h.2 • (q z₀ * (Complex.I * z₀)))) =o[𝓝 (0 : ℝ × ℝ)] id := by
        rw [Asymptotics.isLittleO_iff]
        intro ε hε
        let D₁ : ℝ × ℝ → ℂ := fun p => q (circPt p.1 p.2) * Complex.exp ((p.2 : ℂ) * Complex.I)
        let D₂ : ℝ × ℝ → ℂ := fun p => q (circPt p.1 p.2) * (Complex.I * circPt p.1 p.2)
        have hcp0 : circPt ‖z₀‖ (Complex.arg z₀) = z₀ := norm_mul_exp_arg_mul_I z₀
        have hD₁0 : D₁ (‖z₀‖, Complex.arg z₀) = q z₀ * Complex.exp ((Complex.arg z₀ : ℂ) * Complex.I) := by
          unfold D₁; rw [hcp0]
        have hD₂0 : D₂ (‖z₀‖, Complex.arg z₀) = q z₀ * (Complex.I * z₀) := by
          unfold D₂; rw [hcp0]
        have hq_comp : ContinuousAt (fun p : ℝ × ℝ => q (circPt p.1 p.2)) (‖z₀‖, Complex.arg z₀) := by
          let cp : ℝ × ℝ → ℂ := fun p => circPt p.1 p.2
          have h1 : ContinuousAt q (cp (‖z₀‖, Complex.arg z₀)) := by
            show ContinuousAt q (circPt ‖z₀‖ (Complex.arg z₀))
            rw [hcp0]; exact hq_diff.continuousOn.continuousAt (hopen.mem_nhds ⟨hz₀a, hz₀b⟩)
          have h2 : ContinuousAt cp (‖z₀‖, Complex.arg z₀) := continuous_circPt.continuousAt
          exact ContinuousAt.comp h1 h2
        have hD₁_cont : ContinuousAt D₁ (‖z₀‖, Complex.arg z₀) :=
          hq_comp.mul
            (Complex.continuous_exp.comp
              ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)).continuousAt
        have hD₂_cont : ContinuousAt D₂ (‖z₀‖, Complex.arg z₀) :=
          hq_comp.mul (continuous_const.mul continuous_circPt).continuousAt
        have h1_ev := Metric.continuousAt_iff.1 hD₁_cont (ε / 2) (half_pos hε)
        have h2_ev := Metric.continuousAt_iff.1 hD₂_cont (ε / 2) (half_pos hε)
        obtain ⟨δ₁, hδ₁, hB₁⟩ := h1_ev
        obtain ⟨δ₂, hδ₂, hB₂⟩ := h2_ev
        let η := min (min δ₁ δ₂) (min (‖z₀‖ - a) (b - ‖z₀‖) / 2)
        have hη : 0 < η := lt_min (lt_min hδ₁ hδ₂) (half_pos (lt_min (sub_pos.2 hz₀a) (sub_pos.2 hz₀b)))
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) hη] with h hh
        rw [Metric.mem_ball, dist_zero_right] at hh
        have hh1 : ‖h.1‖ < η := lt_of_le_of_lt (norm_fst_le h) hh
        have hh2 : ‖h.2‖ < η := lt_of_le_of_lt (norm_snd_le h) hh
        have hη1 : η ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
        have hη2 : η ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
        have hηa : η ≤ (‖z₀‖ - a) / 2 := (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
        have hηb : η ≤ (b - ‖z₀‖) / 2 := (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
        -- Term 1: `‖(G0(r₀ + h₁, φ₀ + h₂) - G0(r₀, φ₀ + h₂)) - h₁ • D₁(r₀, φ₀)‖ ≤ (ε/2) * ‖h₁‖`.
        have ht1 : ‖G0 (‖z₀‖ + h.1, Complex.arg z₀ + h.2) - G0 (‖z₀‖, Complex.arg z₀ + h.2) -
            h.1 • D₁ (‖z₀‖, Complex.arg z₀)‖ ≤ (ε / 2) * ‖h.1‖ := by
          let f1 : ℝ → ℂ := fun r => G0 (r, Complex.arg z₀ + h.2) - (r : ℂ) * D₁ (‖z₀‖, Complex.arg z₀)
          have hf1_eq : G0 (‖z₀‖ + h.1, Complex.arg z₀ + h.2) - G0 (‖z₀‖, Complex.arg z₀ + h.2) -
              h.1 • D₁ (‖z₀‖, Complex.arg z₀) = f1 (‖z₀‖ + h.1) - f1 ‖z₀‖ := by
            simp only [f1, Complex.real_smul]; push_cast; ring
          rw [hf1_eq]
          have hbound : ∀ r ∈ Set.uIcc ‖z₀‖ (‖z₀‖ + h.1),
              HasDerivAt f1 (D₁ (r, Complex.arg z₀ + h.2) - D₁ (‖z₀‖, Complex.arg z₀)) r ∧
              ‖D₁ (r, Complex.arg z₀ + h.2) - D₁ (‖z₀‖, Complex.arg z₀)‖ ≤ ε / 2 := by
            intro r hr
            have hr_dist : |r - ‖z₀‖| ≤ |h.1| := by
              rw [abs_le]
              rcases le_total 0 h.1 with hp | hn
              · rw [Set.uIcc_of_le (by linarith only [hp])] at hr
                rw [_root_.abs_of_nonneg hp]; exact ⟨by linarith only [hr.1, hp], by linarith only [hr.2]⟩
              · rw [Set.uIcc_of_ge (by linarith only [hn])] at hr
                rw [_root_.abs_of_nonpos hn]; exact ⟨by linarith only [hr.1], by linarith only [hr.2, hn]⟩
            have hra : a < r := by
              have := (abs_le.1 hr_dist).1
              have hh1' : |h.1| < η := by simpa [Real.norm_eq_abs] using hh1
              linarith only [this, hh1', hηa, hz₀a]
            have hrb : r < b := by
              have := (abs_le.1 hr_dist).2
              have hh1' : |h.1| < η := by simpa [Real.norm_eq_abs] using hh1
              linarith only [this, hh1', hηb, hz₀b]
            constructor
            · have hG : HasDerivAt (fun r' => G0 (r', Complex.arg z₀ + h.2)) (D₁ (r, Complex.arg z₀ + h.2)) r :=
                (hG_r r hra hrb (Complex.arg z₀ + h.2)).const_add (Complex.log (ψ (R₀ : ℂ)))
              have hlin : HasDerivAt (fun r' : ℝ => (r' : ℂ) * D₁ (‖z₀‖, Complex.arg z₀))
                  (D₁ (‖z₀‖, Complex.arg z₀)) r := by
                simpa using (Complex.ofRealCLM.hasDerivAt (x := r)).mul_const (D₁ (‖z₀‖, Complex.arg z₀))
              exact hG.sub hlin
            · have hdist : dist (r, Complex.arg z₀ + h.2) (‖z₀‖, Complex.arg z₀) < δ₁ := by
                rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
                have hh1' : |h.1| < η := by simpa [Real.norm_eq_abs] using hh1
                have hh2' : |h.2| < η := by simpa [Real.norm_eq_abs] using hh2
                exact ⟨by linarith only [hr_dist, hh1', hη1], by simpa using lt_of_lt_of_le hh2' hη1⟩
              have h := hB₁ hdist; rw [dist_eq_norm] at h; exact h.le
          have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
            (fun r hr => (hbound r hr).1.hasDerivWithinAt) (fun r hr => (hbound r hr).2)
            (convex_uIcc ‖z₀‖ (‖z₀‖ + h.1)) Set.left_mem_uIcc Set.right_mem_uIcc
          simpa [add_sub_cancel_left] using hmvt
        -- Term 2: `‖(G0(r₀, φ₀ + h₂) - G0(r₀, φ₀)) - h₂ • D₂(r₀, φ₀)‖ ≤ (ε/2) * ‖h₂‖`.
        have ht2 : ‖G0 (‖z₀‖, Complex.arg z₀ + h.2) - G0 (‖z₀‖, Complex.arg z₀) -
            h.2 • D₂ (‖z₀‖, Complex.arg z₀)‖ ≤ (ε / 2) * ‖h.2‖ := by
          let f2 : ℝ → ℂ := fun φ => G0 (‖z₀‖, φ) - (φ : ℂ) * D₂ (‖z₀‖, Complex.arg z₀)
          have hf2_eq : G0 (‖z₀‖, Complex.arg z₀ + h.2) - G0 (‖z₀‖, Complex.arg z₀) -
              h.2 • D₂ (‖z₀‖, Complex.arg z₀) = f2 (Complex.arg z₀ + h.2) - f2 (Complex.arg z₀) := by
            simp only [f2, Complex.real_smul]; push_cast; ring
          rw [hf2_eq]
          have hbound : ∀ φ ∈ Set.uIcc (Complex.arg z₀) (Complex.arg z₀ + h.2),
              HasDerivAt f2 (D₂ (‖z₀‖, φ) - D₂ (‖z₀‖, Complex.arg z₀)) φ ∧
              ‖D₂ (‖z₀‖, φ) - D₂ (‖z₀‖, Complex.arg z₀)‖ ≤ ε / 2 := by
            intro φ hφ
            have hφ_dist : |φ - Complex.arg z₀| ≤ |h.2| := by
              rw [abs_le]
              rcases le_total 0 h.2 with hp | hn
              · rw [Set.uIcc_of_le (by linarith only [hp])] at hφ
                rw [_root_.abs_of_nonneg hp]; exact ⟨by linarith only [hφ.1, hp], by linarith only [hφ.2]⟩
              · rw [Set.uIcc_of_ge (by linarith only [hn])] at hφ
                rw [_root_.abs_of_nonpos hn]; exact ⟨by linarith only [hφ.1], by linarith only [hφ.2, hn]⟩
            constructor
            · have hG : HasDerivAt (fun φ' => G0 (‖z₀‖, φ')) (D₂ (‖z₀‖, φ)) φ :=
                (hG_phi ‖z₀‖ hz₀a hz₀b φ).const_add (Complex.log (ψ (R₀ : ℂ)))
              have hlin : HasDerivAt (fun φ' : ℝ => (φ' : ℂ) * D₂ (‖z₀‖, Complex.arg z₀))
                  (D₂ (‖z₀‖, Complex.arg z₀)) φ := by
                simpa using (Complex.ofRealCLM.hasDerivAt (x := φ)).mul_const (D₂ (‖z₀‖, Complex.arg z₀))
              exact hG.sub hlin
            · have hdist : dist (‖z₀‖, φ) (‖z₀‖, Complex.arg z₀) < δ₂ := by
                rw [Prod.dist_eq, max_lt_iff, dist_self, Real.dist_eq]
                have hh2' : |h.2| < η := by simpa [Real.norm_eq_abs] using hh2
                exact ⟨hδ₂, by linarith only [hφ_dist, hh2', hη2]⟩
              have h := hB₂ hdist; rw [dist_eq_norm] at h; exact h.le
          have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
            (fun φ hφ => (hbound φ hφ).1.hasDerivWithinAt) (fun φ hφ => (hbound φ hφ).2)
            (convex_uIcc (Complex.arg z₀) (Complex.arg z₀ + h.2)) Set.left_mem_uIcc Set.right_mem_uIcc
          simpa [add_sub_cancel_left] using hmvt
        have hdecomp : G0 (‖z₀‖ + h.1, Complex.arg z₀ + h.2) - G0 (‖z₀‖, Complex.arg z₀) -
            (h.1 • (q z₀ * Complex.exp ((Complex.arg z₀ : ℂ) * Complex.I)) +
             h.2 • (q z₀ * (Complex.I * z₀))) =
            (G0 (‖z₀‖ + h.1, Complex.arg z₀ + h.2) - G0 (‖z₀‖, Complex.arg z₀ + h.2) -
              h.1 • D₁ (‖z₀‖, Complex.arg z₀)) +
            (G0 (‖z₀‖, Complex.arg z₀ + h.2) - G0 (‖z₀‖, Complex.arg z₀) -
              h.2 • D₂ (‖z₀‖, Complex.arg z₀)) := by
          rw [hD₁0, hD₂0]; abel
        rw [hdecomp]
        have htri := norm_add_le
          (G0 (‖z₀‖ + h.1, Complex.arg z₀ + h.2) - G0 (‖z₀‖, Complex.arg z₀ + h.2) - h.1 • D₁ (‖z₀‖, Complex.arg z₀))
          (G0 (‖z₀‖, Complex.arg z₀ + h.2) - G0 (‖z₀‖, Complex.arg z₀) - h.2 • D₂ (‖z₀‖, Complex.arg z₀))
        have hle1 : ‖h.1‖ ≤ ‖h‖ := norm_fst_le h
        have hle2 : ‖h.2‖ ≤ ‖h‖ := norm_snd_le h
        have hε_nn : 0 ≤ ε / 2 := (half_pos hε).le
        have hm1 : (ε / 2) * ‖h.1‖ ≤ (ε / 2) * ‖h‖ := mul_le_mul_of_nonneg_left hle1 hε_nn
        have hm2 : (ε / 2) * ‖h.2‖ ≤ (ε / 2) * ‖h‖ := mul_le_mul_of_nonneg_left hle2 hε_nn
        simpa only [id_eq] using le_trans htri (by linarith only [ht1, ht2, hm1, hm2])
      refine hA.congr_left fun h => rfl
    -- Compose `G0` with `z ↦ (‖z‖, arg z₀ + (L z).im)` via `HasFDerivAt.comp`!
    have hL_fderiv : HasFDerivAt L (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (z₀⁻¹) |>.restrictScalars ℝ) z₀ :=
      hL_deriv.hasFDerivAt.restrictScalars ℝ
    have hre_deriv : HasFDerivAt (fun z : ℂ => ‖z‖)
        (‖z₀‖ • (Complex.reCLM.comp ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (z₀⁻¹)).restrictScalars ℝ))) z₀ := by
      have hnorm_eq : (fun z : ℂ => ‖z‖) =ᶠ[𝓝 z₀] (fun z : ℂ => ‖z₀‖ * Real.exp (L z).re) := by
        filter_upwards [isOpen_ne.mem_nhds (norm_pos_iff.1 hz₀_pos)] with z hz
        simp only [L, Complex.log_re, ← Complex.norm_eq_abs, norm_div]
        rw [Real.exp_log (div_pos (norm_pos_iff.2 hz) hz₀_pos), mul_div_cancel₀ _ hz₀_pos.ne']
      have hre_L : HasFDerivAt (fun z : ℂ => (L z).re)
          (Complex.reCLM.comp ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (z₀⁻¹)).restrictScalars ℝ)) z₀ :=
        Complex.reCLM.hasFDerivAt.comp z₀ hL_fderiv
      have h1_comp : HasFDerivAt (Real.exp ∘ fun z : ℂ => (L z).re)
          (Real.exp (L z₀).re • (Complex.reCLM.comp ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (z₀⁻¹)).restrictScalars ℝ))) z₀ :=
        (Real.hasDerivAt_exp (L z₀).re).comp_hasFDerivAt z₀ hre_L
      have h1 : HasFDerivAt (fun z : ℂ => Real.exp (L z).re)
          (Real.exp (L z₀).re • (Complex.reCLM.comp ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (z₀⁻¹)).restrictScalars ℝ))) z₀ :=
        h1_comp
      have hL0 : (L z₀).re = 0 := by simp [L, div_self (norm_pos_iff.1 hz₀_pos)]
      rw [hL0, Real.exp_zero, one_smul] at h1
      exact (h1.const_mul ‖z₀‖).congr_of_eventuallyEq hnorm_eq
    have him_deriv : HasFDerivAt (fun z : ℂ => Complex.arg z₀ + (L z).im)
        (Complex.imCLM.comp ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (z₀⁻¹)).restrictScalars ℝ)) z₀ :=
      (Complex.imCLM.hasFDerivAt.comp z₀ hL_fderiv).const_add (Complex.arg z₀)
    have hpair_eq : (‖z₀‖, Complex.arg z₀ + (L z₀).im) = (‖z₀‖, Complex.arg z₀) := by
      simp [L, div_self (norm_pos_iff.1 hz₀_pos)]
    have hcomp := (hpair_eq ▸ hG0_fderiv).comp z₀ (hre_deriv.prod him_deriv)
    have hF_fderiv : HasFDerivAt F ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (q z₀)).restrictScalars ℝ) z₀ := by
      refine (hcomp.congr_of_eventuallyEq hF_eq_G0).congr_fderiv ?_
      ext v
      change (‖z₀‖ * (v • z₀⁻¹).re) • (q z₀ * Complex.exp ((Complex.arg z₀ : ℂ) * Complex.I)) +
          (v • z₀⁻¹).im • (q z₀ * (Complex.I * z₀)) = v • q z₀
      simp only [smul_eq_mul, Complex.real_smul]
      have hcp0 : (‖z₀‖ : ℂ) * Complex.exp ((Complex.arg z₀ : ℂ) * Complex.I) = z₀ :=
        norm_mul_exp_arg_mul_I z₀
      have hmul : (v * z₀⁻¹).re * (q z₀ * z₀) + (v * z₀⁻¹).im * (q z₀ * (Complex.I * z₀)) =
          q z₀ * ((v * z₀⁻¹) * z₀) := by
        conv_rhs => rw [← Complex.re_add_im (v * z₀⁻¹)]
        ring
      have h1 : (‖z₀‖ : ℂ) * ((v * z₀⁻¹).re : ℂ) * (q z₀ * Complex.exp ((Complex.arg z₀ : ℂ) * Complex.I)) +
          ((v * z₀⁻¹).im : ℂ) * (q z₀ * (Complex.I * z₀)) =
          ((v * z₀⁻¹).re : ℂ) * (q z₀ * ((‖z₀‖ : ℂ) * Complex.exp ((Complex.arg z₀ : ℂ) * Complex.I))) +
          ((v * z₀⁻¹).im : ℂ) * (q z₀ * (Complex.I * z₀)) := by ring
      have hz₀_ne : z₀ ≠ 0 := norm_pos_iff.1 hz₀_pos
      calc ((‖z₀‖ * (v * z₀⁻¹).re : ℝ) : ℂ) * (q z₀ * Complex.exp ((Complex.arg z₀ : ℂ) * Complex.I)) +
            ((v * z₀⁻¹).im : ℂ) * (q z₀ * (Complex.I * z₀))
          = (‖z₀‖ : ℂ) * ((v * z₀⁻¹).re : ℂ) * (q z₀ * Complex.exp ((Complex.arg z₀ : ℂ) * Complex.I)) +
            ((v * z₀⁻¹).im : ℂ) * (q z₀ * (Complex.I * z₀)) := by push_cast; ring
        _ = ((v * z₀⁻¹).re : ℂ) * (q z₀ * z₀) + ((v * z₀⁻¹).im : ℂ) * (q z₀ * (Complex.I * z₀)) := by
            rw [h1, hcp0]
        _ = q z₀ * ((v * z₀⁻¹) * z₀) := hmul
        _ = v * q z₀ := by field_simp [hz₀_ne]; ring
    -- Convert `HasFDerivAt` (over `ℝ`) with `ℂ`-linear derivative to `HasDerivAt` (over `ℂ`).
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hF_fderiv
    exact hF_fderiv.congr_left fun h => by
      change F (z₀ + h) - F z₀ - h • q z₀ = F (z₀ + h) - F z₀ - h * q z₀
      rw [smul_eq_mul]
  refine ⟨F, fun z hz => (hF_deriv z hz).differentiableAt.differentiableWithinAt, fun z hza hzb => ?_⟩
  -- `ψ * exp (-F)` has derivative `0` on the connected open annulus `{a < ‖z‖ < b}` and equals `1` at `R₀`.
  let H : ℂ → ℂ := fun w => ψ w * Complex.exp (-F w)
  have hH_deriv : ∀ w ∈ {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b}, HasDerivAt H 0 w := by
    intro w hw
    have h1 := (hψ.differentiableAt (hopen.mem_nhds hw)).hasDerivAt
    have h2 := ((hF_deriv w hw).neg).cexp
    refine (h1.mul h2).congr_deriv ?_
    simp only [q]
    field_simp [hnz w hw.1 hw.2]
    ring
  -- Connect `(R₀ : ℂ)` to `z` via radial segment then circular arc inside `{a < ‖z‖ < b}`.
  have hzpos : 0 < ‖z‖ := lt_of_le_of_lt ha hza
  have hR₀pos : 0 < R₀ := lt_of_le_of_lt ha hR₀a
  have hH_rad : H (‖z‖ : ℂ) = H (R₀ : ℂ) := by
    have h0 : ∫ _ρ in R₀..‖z‖, (0 : ℂ) = H (‖z‖ : ℂ) - H (R₀ : ℂ) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ρ hρ => by
        have hρab : a < ρ ∧ ρ < b := by
          rcases le_total R₀ ‖z‖ with hle | hle
          · rw [Set.uIcc_of_le hle] at hρ; exact ⟨lt_of_lt_of_le hR₀a hρ.1, lt_of_le_of_lt hρ.2 hzb⟩
          · rw [Set.uIcc_of_ge hle] at hρ; exact ⟨lt_of_lt_of_le hza hρ.1, lt_of_le_of_lt hρ.2 hR₀b⟩
        have hρpos : 0 < ρ := lt_of_le_of_lt ha hρab.1
        have hmem : (ρ : ℂ) ∈ {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} := by
          rw [Set.mem_setOf_eq, Complex.norm_real, Real.norm_of_nonneg hρpos.le]; exact hρab
        simpa using (hH_deriv (ρ : ℂ) hmem).comp ρ Complex.ofRealCLM.hasDerivAt)
      intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at h0
    exact sub_eq_zero.1 h0.symm
  have hH_arc : H z = H (‖z‖ : ℂ) := by
    have h0 : ∫ _θ in (0 : ℝ)..(Complex.arg z), (0 : ℂ) =
        H (circPt ‖z‖ (Complex.arg z)) - H (circPt ‖z‖ 0) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => by
        have hmem : circPt ‖z‖ θ ∈ {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} :=
          ⟨by rw [norm_circPt hzpos.le θ]; exact hza, by rw [norm_circPt hzpos.le θ]; exact hzb⟩
        simpa using (hH_deriv (circPt ‖z‖ θ) hmem).comp θ (hasDerivAt_circPt_theta ‖z‖ θ))
      intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at h0
    have hcp1 : circPt ‖z‖ (Complex.arg z) = z := norm_mul_exp_arg_mul_I z
    have hcp0 : circPt ‖z‖ 0 = (‖z‖ : ℂ) := by simp [circPt]
    rw [hcp1, hcp0] at h0
    exact sub_eq_zero.1 h0.symm
  have hH_R₀ : H (R₀ : ℂ) = 1 := by
    have hR₀_norm : ‖(R₀ : ℂ)‖ = R₀ := by rw [Complex.norm_real, Real.norm_of_nonneg hR₀pos.le]
    have hR₀_arg : Complex.arg (R₀ : ℂ) = 0 := Complex.arg_ofReal_of_nonneg hR₀pos.le
    have hF_R₀ : F (R₀ : ℂ) = Complex.log (ψ (R₀ : ℂ)) := by
      simp only [F, radial, angular, hR₀_norm, hR₀_arg, intervalIntegral.integral_same, add_zero]
    have hψ_R₀ : ψ (R₀ : ℂ) ≠ 0 := hnz (R₀ : ℂ) (by rwa [hR₀_norm]) (by rwa [hR₀_norm])
    simp only [H, hF_R₀, Complex.exp_neg, Complex.exp_log hψ_R₀, mul_inv_cancel₀ hψ_R₀]
  have hHz : ψ z * Complex.exp (-F z) = 1 := hH_arc.trans (hH_rad.trans hH_R₀)
  calc Complex.exp (F z) = (ψ z * Complex.exp (-F z)) * Complex.exp (F z) := by rw [hHz, one_mul]
    _ = ψ z * (Complex.exp (-F z) * Complex.exp (F z)) := mul_assoc _ _ _
    _ = ψ z := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

/-! ### Section 3: Uniform Euclidean diameter bound when `winding = 0` -/

private lemma st_dist_one_neg_one : (1 / 2 : ℝ) < ‖st (1 : ℂ) - st (-1 : ℂ)‖ := by
  rw [st_dist]
  have h1 : ‖(1 : ℂ) - (-1 : ℂ)‖ = 2 := by
    rw [show (1 : ℂ) - (-1 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  rw [h1, norm_one, norm_neg, norm_one]
  norm_num

private lemma st_dist_one_three : (1 / 2 : ℝ) < ‖st (1 : ℂ) - st (3 : ℂ)‖ := by
  rw [st_dist]
  have h1 : ‖(1 : ℂ) - (3 : ℂ)‖ = 2 := by
    rw [show (1 : ℂ) - (3 : ℂ) = ((-2 : ℝ) : ℂ) by norm_num, Complex.norm_real]
    norm_num
  have h3 : ‖(3 : ℂ)‖ = 3 := by
    rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num, Complex.norm_real]
    norm_num
  rw [h1, norm_one, h3]
  have hsq : Real.sqrt (1 + 1 ^ 2) * Real.sqrt (1 + 3 ^ 2) = Real.sqrt 20 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  rw [hsq]
  have hlt : Real.sqrt 20 < 8 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  rw [lt_div_iff₀ (Real.sqrt_pos.2 (by norm_num))]
  linarith only [hlt]

private lemma st_dist_neg_one_three : (1 / 2 : ℝ) < ‖st (-1 : ℂ) - st (3 : ℂ)‖ := by
  rw [st_dist]
  have h1 : ‖(-1 : ℂ) - (3 : ℂ)‖ = 4 := by
    rw [show (-1 : ℂ) - (3 : ℂ) = ((-4 : ℝ) : ℂ) by norm_num, Complex.norm_real]
    norm_num
  have h3 : ‖(3 : ℂ)‖ = 3 := by
    rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num, Complex.norm_real]
    norm_num
  rw [h1, norm_neg, norm_one, h3]
  have hsq : Real.sqrt (1 + 1 ^ 2) * Real.sqrt (1 + 3 ^ 2) = Real.sqrt 20 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  rw [hsq]
  have hlt : Real.sqrt 20 < 16 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  rw [lt_div_iff₀ (Real.sqrt_pos.2 (by norm_num))]
  linarith only [hlt]

/-- General chordal-diameter bound with arbitrary small threshold `η` for both `c = 0` and `c > 0`. -/
theorem chordal_diam_annulus_le_any {c δ ε : ℝ} (hc : 0 ≤ c) (hδ : 0 < δ) (hδε : δ < ε)
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (annulus c ε)) (hinj : Set.InjOn h (annulus c ε))
    {α₁ α₂ α₃ : ℂ}
    (hα₁ : α₁ ∉ h '' annulus c ε) (hα₂ : α₂ ∉ h '' annulus c ε) (hα₃ : α₃ ∉ h '' annulus c ε)
    (hη_small : 4 * Real.sqrt (Real.pi ^ 3 / Real.log (ε / δ)) < 1 / 4)
    (hsep₁₂ : 2 * (4 * Real.sqrt (Real.pi ^ 3 / Real.log (ε / δ))) < ‖st α₁ - st α₂‖)
    (hsep₁₃ : 2 * (4 * Real.sqrt (Real.pi ^ 3 / Real.log (ε / δ))) < ‖st α₁ - st α₃‖)
    (hsep₂₃ : 2 * (4 * Real.sqrt (Real.pi ^ 3 / Real.log (ε / δ))) < ‖st α₂ - st α₃‖) :
    ∀ w₁ ∈ annulus c δ, ∀ w₂ ∈ annulus c δ,
      ‖st (h w₁) - st (h w₂)‖ ≤ 4 * (4 * Real.sqrt (Real.pi ^ 3 / Real.log (ε / δ))) := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · intro w₁ hw₁ w₂ hw₂
    have hw₁_pos : 0 < ‖w₁‖ := by simpa [annulus, zero_div] using hw₁.1
    have hw₂_pos : 0 < ‖w₂‖ := by simpa [annulus, zero_div] using hw₂.1
    let m : ℝ := min ‖w₁‖ ‖w₂‖
    have hm_pos : 0 < m := lt_min hw₁_pos hw₂_pos
    let c₀ : ℝ := min (m * δ / 2) (δ ^ 2 / 2)
    have hc₀_pos : 0 < c₀ := lt_min (by positivity) (by positivity)
    have hc₀_lt : c₀ < δ ^ 2 := lt_of_le_of_lt (min_le_right _ _) (by nlinarith)
    have hsub : {w : ℂ | c₀ / ε < ‖w‖ ∧ ‖w‖ < ε} ⊆ annulus 0 ε := fun w hw =>
      ⟨by rw [zero_div]; exact lt_trans (div_pos hc₀_pos (hδ.trans hδε)) hw.1, hw.2⟩
    have hw₁' : w₁ ∈ {w : ℂ | c₀ / δ < ‖w‖ ∧ ‖w‖ < δ} :=
      ⟨(div_lt_iff₀ hδ).2 (by have h1 := min_le_left (m * δ / 2) (δ ^ 2 / 2); have h2 := min_le_left ‖w₁‖ ‖w₂‖; nlinarith), hw₁.2⟩
    have hw₂' : w₂ ∈ {w : ℂ | c₀ / δ < ‖w‖ ∧ ‖w‖ < δ} :=
      ⟨(div_lt_iff₀ hδ).2 (by have h1 := min_le_left (m * δ / 2) (δ ^ 2 / 2); have h2 := min_le_right ‖w₁‖ ‖w₂‖; nlinarith), hw₂.2⟩
    exact chordal_diam_annulus_le hc₀_pos hδ hδε hc₀_lt (hh.mono hsub) (hinj.mono hsub)
      (fun hm => hα₁ (Set.image_mono hsub hm)) (fun hm => hα₂ (Set.image_mono hsub hm))
      (fun hm => hα₃ (Set.image_mono hsub hm)) hη_small hsep₁₂ hsep₁₃ hsep₂₃ w₁ hw₁' w₂ hw₂'
  · intro w₁ hw₁ w₂ hw₂
    have hcδ : c < δ ^ 2 := by
      have h1 := (div_lt_iff₀ hδ).1 (hw₁.1.trans hw₁.2)
      simpa [sq] using h1
    exact chordal_diam_annulus_le hc_pos hδ hδε hcδ hh hinj hα₁ hα₂ hα₃ hη_small hsep₁₂ hsep₁₃ hsep₂₃ w₁ hw₁ w₂ hw₂

/-- If `F` is holomorphic on `annulus c r` and `exp ∘ F` is injective on `annulus c r`, then
`diam (F '' annulus c ρ) < ε` whenever `ρ ≤ κ * r` for a universal constant `κ(ε) ∈ (0, 1)`. -/
theorem diam_log_le_of_winding_zero {ε : ℝ} (hε : 0 < ε) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧
      ∀ {c r ρ : ℝ}, 0 ≤ c → 0 < r → 0 < ρ → ρ ≤ κ * r →
        ∀ {F : ℂ → ℂ}, DifferentiableOn ℂ F (annulus c r) →
          Set.InjOn (fun z => Complex.exp (F z)) (annulus c r) →
          ∀ z₁ ∈ annulus c ρ, ∀ z₂ ∈ annulus c ρ, ‖F z₁ - F z₂‖ < ε := by
  let η₀ : ℝ := min (1 / 8) (ε / (128 * Real.pi))
  have hη₀_pos : 0 < η₀ := lt_min (by norm_num) (by positivity)
  let L : ℝ := (4 / η₀) ^ 2 * Real.pi ^ 3 + 1
  have hL_pos : 0 < L := by positivity
  let κ : ℝ := Real.exp (-L)
  have hκ_pos : 0 < κ := Real.exp_pos _
  have hκ_lt : κ < 1 := Real.exp_lt_one_iff.2 (by linarith only [hL_pos])
  refine ⟨κ, hκ_pos, hκ_lt, fun {c r ρ} hc hr hρ hρκ {F} hF hexp_inj z₁ hz₁ z₂ hz₂ => ?_⟩
  have hρr : ρ < r := lt_of_le_of_lt hρκ (by nlinarith only [hr, hκ_lt])
  have hlog_ge : L ≤ Real.log (r / ρ) := by
    have hdiv : Real.exp L ≤ r / ρ := by
      rw [le_div_iff₀ hρ]
      have h1 : ρ * Real.exp L ≤ (κ * r) * Real.exp L := mul_le_mul_of_nonneg_right hρκ (Real.exp_pos _).le
      have h2 : (κ * r) * Real.exp L = r := by
        simp only [κ, Real.exp_neg]; field_simp [(Real.exp_pos L).ne']
      linarith only [h1, h2]
    rw [← Real.log_exp L]
    exact Real.log_le_log (Real.exp_pos L) hdiv
  have hη_lt : 4 * Real.sqrt (Real.pi ^ 3 / Real.log (r / ρ)) < η₀ := by
    have hlog_pos : 0 < Real.log (r / ρ) := lt_of_lt_of_le hL_pos hlog_ge
    have hlt1 : Real.pi ^ 3 / Real.log (r / ρ) < (η₀ / 4) ^ 2 := by
      have hpi3 : 0 < Real.pi ^ 3 := pow_pos Real.pi_pos 3
      calc Real.pi ^ 3 / Real.log (r / ρ)
          ≤ Real.pi ^ 3 / L := div_le_div_of_nonneg_left hpi3.le hL_pos hlog_ge
        _ < Real.pi ^ 3 / ((4 / η₀) ^ 2 * Real.pi ^ 3) := by
            refine div_lt_div_of_pos_left hpi3 (by positivity) (by linarith only)
        _ = (η₀ / 4) ^ 2 := by field_simp [hpi3.ne', hη₀_pos.ne']; ring
    have hsq : Real.sqrt (Real.pi ^ 3 / Real.log (r / ρ)) < η₀ / 4 := by
      rw [Real.sqrt_lt' (by positivity)]; exact hlt1
    linarith only [hsq]
  -- Define `h(z) = (F z - F z₁) / (2π i)`. It vanishes at `z₁` and omits `1, -1, 3`.
  let twoPiI : ℂ := (2 * Real.pi : ℝ) * Complex.I
  have h2pi_ne : twoPiI ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 (by positivity)) Complex.I_ne_zero
  let h : ℂ → ℂ := fun z => (F z - F z₁) / twoPiI
  have hh_diff : DifferentiableOn ℂ h (annulus c r) :=
    (hF.sub (differentiableOn_const (F z₁))).div_const twoPiI
  have hh_inj : Set.InjOn h (annulus c r) := by
    intro w₁ hw₁ w₂ hw₂ heq
    have hF_eq : F w₁ = F w₂ := by
      have h1 := congrArg (· * twoPiI) heq
      simp only [h, div_mul_cancel₀ _ h2pi_ne] at h1
      exact sub_left_inj.1 h1
    exact hexp_inj hw₁ hw₂ (congrArg Complex.exp hF_eq)
  have homit_int : ∀ k : ℤ, k ≠ 0 → (k : ℂ) ∉ h '' annulus c r := by
    rintro k hk ⟨w, hw, heq⟩
    have hFw : F w = F z₁ + (k : ℂ) * twoPiI := by
      have h1 := congrArg (· * twoPiI) heq
      simp only [h, div_mul_cancel₀ _ h2pi_ne] at h1
      linear_combination h1
    have hexp_eq : Complex.exp (F w) = Complex.exp (F z₁) := by
      rw [hFw, Complex.exp_add]
      have hk_exp : Complex.exp ((k : ℂ) * twoPiI) = 1 := by
        have hmul : (k : ℂ) * twoPiI = (k : ℂ) * (2 * Real.pi * Complex.I) := by
          simp only [twoPiI]; push_cast; ring
        rw [hmul, Complex.exp_int_mul_two_pi_mul_I]
      rw [hk_exp, mul_one]
    have hz₁_r : z₁ ∈ annulus c r := annulus_mono hc hρ hρr.le hz₁
    have hw_eq : w = z₁ := hexp_inj hw hz₁_r hexp_eq
    rw [hw_eq] at hFw
    have hk0 : (k : ℂ) * twoPiI = 0 := by linear_combination hFw.symm
    exact hk (Int.cast_eq_zero.1 ((mul_eq_zero.1 hk0).resolve_right h2pi_ne))
  have hη₀_le : η₀ ≤ 1 / 8 := min_le_left _ _
  have hdiam := chordal_diam_annulus_le_any hc hρ hρr hh_diff hh_inj
    (by simpa using homit_int 1 one_ne_zero)
    (by simpa using homit_int (-1) (by decide))
    (by simpa using homit_int 3 (by decide))
    (by linarith only [hη_lt, hη₀_le])
    (by linarith only [hη_lt, hη₀_le, st_dist_one_neg_one])
    (by linarith only [hη_lt, hη₀_le, st_dist_one_three])
    (by linarith only [hη_lt, hη₀_le, st_dist_neg_one_three])
    z₁ hz₁ z₂ hz₂
  have hh1 : h z₁ = 0 := by simp [h]
  rw [hh1, st_dist, zero_sub, norm_neg, norm_zero] at hdiam
  -- `2 ‖h z₂‖ / √(1 + ‖h z₂‖²) ≤ 4 η < 4 η₀ ≤ 1/2` ⇒ `‖h z₂‖ < 4 η`!
  have hst_lt : 2 * ‖h z₂‖ / Real.sqrt (1 + ‖h z₂‖ ^ 2) < 4 * η₀ := by
    have h1 : Real.sqrt (1 + (0 : ℝ) ^ 2) = 1 := by simp
    rw [h1, one_mul] at hdiam
    linarith only [hdiam, hη_lt]
  have hnorm_h_lt_1 : ‖h z₂‖ < 1 := by
    by_contra hge; push_neg at hge
    have hden_le : Real.sqrt (1 + ‖h z₂‖ ^ 2) ≤ 2 * ‖h z₂‖ := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith only [hge]
    have hge1 : 1 ≤ 2 * ‖h z₂‖ / Real.sqrt (1 + ‖h z₂‖ ^ 2) :=
      (one_le_div (Real.sqrt_pos.2 (by positivity))).2 hden_le
    linarith only [hge1, hst_lt, hη₀_le]
  have hden_le_2 : Real.sqrt (1 + ‖h z₂‖ ^ 2) ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    nlinarith only [hnorm_h_lt_1, norm_nonneg (h z₂)]
  have hnorm_h_lt : ‖h z₂‖ < 4 * η₀ := by
    have h1 := (div_lt_iff₀ (Real.sqrt_pos.2 (by positivity))).1 hst_lt
    nlinarith only [h1, hden_le_2, hη₀_pos]
  have hF_norm : ‖F z₁ - F z₂‖ = 2 * Real.pi * ‖h z₂‖ := by
    have h1 : F z₁ - F z₂ = -(twoPiI * h z₂) := by
      simp only [h]; rw [mul_div_cancel₀ _ h2pi_ne]; ring
    rw [h1, norm_neg, norm_mul, show ‖twoPiI‖ = 2 * Real.pi by
      simp only [twoPiI, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]]
  have hη₀_ε : η₀ ≤ ε / (128 * Real.pi) := min_le_right _ _
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hmul_ε : 8 * Real.pi * η₀ < ε := by
    have h1 : 8 * Real.pi * η₀ ≤ 8 * Real.pi * (ε / (128 * Real.pi)) :=
      mul_le_mul_of_nonneg_left hη₀_ε (by positivity)
    have h2 : 8 * Real.pi * (ε / (128 * Real.pi)) = ε / 16 := by field_simp [hpi_pos.ne']; ring
    linarith only [h1, h2, hε]
  rw [hF_norm]
  nlinarith only [hnorm_h_lt, hpi_pos, hmul_ε]

/-! ### Section 4: Round-annulus separation & containment when `winding ≠ 0` -/

private lemma st_dist_zero_one : (1 / 2 : ℝ) < ‖st (0 : ℂ) - st (1 : ℂ)‖ := by
  rw [st_dist, zero_sub, norm_neg, norm_zero, norm_one]
  have h1 : Real.sqrt (1 + (0 : ℝ) ^ 2) = 1 := by simp
  rw [h1, one_mul, mul_one]
  norm_num only
  have hlt : Real.sqrt 2 < 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  rw [lt_div_iff₀ (Real.sqrt_pos.2 (by norm_num))]
  linarith only [hlt]

private lemma st_dist_zero_large {M : ℝ} (hM : 3 ≤ M) : (1 / 2 : ℝ) < ‖st (0 : ℂ) - st (M : ℂ)‖ := by
  rw [st_dist, zero_sub, norm_neg, norm_zero, Complex.norm_real, Real.norm_of_nonneg (by linarith only [hM])]
  have h1 : Real.sqrt (1 + (0 : ℝ) ^ 2) = 1 := by simp
  rw [h1, one_mul]
  have hlt : Real.sqrt (1 + M ^ 2) < 4 * M := by
    rw [Real.sqrt_lt' (by linarith only [hM])]; nlinarith only [hM]
  rw [lt_div_iff₀ (Real.sqrt_pos.2 (by positivity))]
  linarith only [hlt]

private lemma st_dist_one_large {M : ℝ} (hM : 3 ≤ M) : (1 / 2 : ℝ) < ‖st (1 : ℂ) - st (M : ℂ)‖ := by
  rw [st_dist]
  have hsub : ‖(1 : ℂ) - (M : ℂ)‖ = M - 1 := by
    rw [show (1 : ℂ) - (M : ℂ) = ((1 - M : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, _root_.abs_of_nonpos (by linarith only [hM])]
    ring
  rw [hsub, norm_one, Complex.norm_real, Real.norm_of_nonneg (by linarith only [hM]), one_pow]
  norm_num only
  have hsq : Real.sqrt 2 * Real.sqrt (1 + M ^ 2) < 4 * (M - 1) := by
    rw [← Real.sqrt_mul (by norm_num), Real.sqrt_lt' (by linarith only [hM])]
    nlinarith only [hM]
  rw [lt_div_iff₀ (by positivity)]
  linarith only [hsq]

/-- Core modulus-gap lemma: for an injective holomorphic `ψ` on `{a < ‖z‖ < b}` with `winding ψ ≠ 0`
and `b / a ≥ C_step`, for ANY `z₁` on `‖z₁‖ = R₁`, on the middle circle `R_mid = √(R₁ R₂)` EITHER
`∀ w, ‖w‖ = R_mid → ‖ψ w‖ < ‖ψ z₁‖ / 10` OR `∀ w, ‖w‖ = R_mid → 10 * ‖ψ z₁‖ < ‖ψ w‖`! -/
theorem norm_gap_step_of_winding_ne_zero :
    ∃ C_step : ℝ, 1 < C_step ∧
      ∀ {a b : ℝ}, 0 < a → C_step * a ≤ b →
        ∀ {ψ : ℂ → ℂ}, DifferentiableOn ℂ ψ {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} →
        Set.InjOn ψ {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} →
        (∀ z, a < ‖z‖ → ‖z‖ < b → ψ z ≠ 0) →
        (∀ R, a < R → R < b → winding ψ R ≠ 0) →
        ∀ {R₁ R₂ : ℝ}, a < R₁ → R₂ < b → C_step * R₁ ≤ R₂ →
        ∀ {z₁ : ℂ}, ‖z₁‖ = R₁ →
        (∀ w : ℂ, ‖w‖ = Real.sqrt (R₁ * R₂) → ‖ψ w‖ < ‖ψ z₁‖ / 10) ∨
        (∀ w : ℂ, ‖w‖ = Real.sqrt (R₁ * R₂) → 10 * ‖ψ z₁‖ < ‖ψ w‖) := by
  let L : ℝ := (160000 : ℝ) ^ 2 * Real.pi ^ 3 + 1
  let C_step : ℝ := Real.exp (4 * L)
  have hL_pos : 0 < L := by positivity
  have hC_gt : 1 < C_step := Real.one_lt_exp_iff.2 (by linarith only [hL_pos])
  refine ⟨C_step, hC_gt, fun {a b} ha _hab {ψ} hψ hinj hnz hw {R₁ R₂} hR₁ hR₂ hratio {z₁} hz₁ => ?_⟩
  have hR₁_pos : 0 < R₁ := ha.trans hR₁
  have hR₁₂ : R₁ < R₂ := lt_of_lt_of_le (by nlinarith only [hR₁_pos, hC_gt]) hratio
  have hR₂_pos : 0 < R₂ := hR₁_pos.trans hR₁₂
  set R_mid : ℝ := Real.sqrt (R₁ * R₂)
  have hRmid_pos : 0 < R_mid := Real.sqrt_pos.2 (mul_pos hR₁_pos hR₂_pos)
  have hR₁_lt_mid : R₁ < R_mid := by
    rw [Real.lt_sqrt hR₁_pos.le]; nlinarith only [hR₁_pos, hR₁₂]
  have hmid_lt_R₂ : R_mid < R₂ := by
    rw [Real.sqrt_lt' hR₂_pos]; nlinarith only [hR₂_pos, hR₁₂]
  have hψz₁_ne : ψ z₁ ≠ 0 := hnz z₁ (hz₁ ▸ hR₁) (hz₁ ▸ (hR₁₂.trans hR₂))
  let h : ℂ → ℂ := fun z => ψ z / ψ z₁
  -- Set `c := R₁ * R₂`, `ε := R₂`, `δ := Real.sqrt (R_mid * R₂)`.
  -- Then `c / ε = R₁`, `annulus c ε = {R₁ < ‖z‖ < R₂}`, and `R_mid ∈ annulus c δ`!
  set c : ℝ := R₁ * R₂
  have hc_pos : 0 < c := mul_pos hR₁_pos hR₂_pos
  set δ : ℝ := Real.sqrt (R_mid * R₂)
  have hδ_pos : 0 < δ := Real.sqrt_pos.2 (mul_pos hRmid_pos hR₂_pos)
  have hmid_lt_δ : R_mid < δ := by rw [Real.lt_sqrt hRmid_pos.le]; nlinarith only [hRmid_pos, hmid_lt_R₂]
  have hδ_lt_R₂ : δ < R₂ := by rw [Real.sqrt_lt' hR₂_pos]; nlinarith only [hR₂_pos, hmid_lt_R₂]
  have hc_lt_δ2 : c < δ ^ 2 := by
    simp only [c, δ]
    rw [Real.sq_sqrt (mul_pos hRmid_pos hR₂_pos).le]
    nlinarith only [hR₁_lt_mid, hR₂_pos]
  have hsub : {z : ℂ | c / R₂ < ‖z‖ ∧ ‖z‖ < R₂} ⊆ {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} := by
    intro z ⟨h1, h2⟩
    have hcR₂ : c / R₂ = R₁ := mul_div_cancel_right₀ R₁ hR₂_pos.ne'
    rw [hcR₂] at h1
    exact ⟨hR₁.trans h1, h2.trans hR₂⟩
  have hh_diff : DifferentiableOn ℂ h {z : ℂ | c / R₂ < ‖z‖ ∧ ‖z‖ < R₂} :=
    (hψ.mono hsub).div_const (ψ z₁)
  have hh_inj : Set.InjOn h {z : ℂ | c / R₂ < ‖z‖ ∧ ‖z‖ < R₂} := by
    intro w₁ hw₁ w₂ hw₂ heq
    exact hinj (hsub hw₁) (hsub hw₂) (div_left_inj' hψz₁_ne |>.1 heq)
  -- `h` omits `0`, `1` (since `ψ z₁ = ψ z₁` and `‖z₁‖ = R₁ = c / R₂`), and `M = max 3 (sup |h| + 1)`.
  have homit0 : (0 : ℂ) ∉ h '' {z : ℂ | c / R₂ < ‖z‖ ∧ ‖z‖ < R₂} := by
    rintro ⟨w, hw, heq⟩
    exact div_ne_zero (hnz w (hsub hw).1 (hsub hw).2) hψz₁_ne heq
  have homit1 : (1 : ℂ) ∉ h '' {z : ℂ | c / R₂ < ‖z‖ ∧ ‖z‖ < R₂} := by
    rintro ⟨w, hw, heq⟩
    have hψeq : ψ w = ψ z₁ := (div_eq_one_iff_eq hψz₁_ne).1 heq
    have hw_eq : w = z₁ := hinj (hsub hw) ⟨hz₁ ▸ hR₁, hz₁ ▸ (hR₁₂.trans hR₂)⟩ hψeq
    have hcR₂ : c / R₂ = R₁ := mul_div_cancel_right₀ R₁ hR₂_pos.ne'
    have h1 := hw.1
    rw [hcR₂, hw_eq, hz₁] at h1
    exact lt_irrefl _ h1
  have hcomp_ann : IsCompact {z : ℂ | R₁ ≤ ‖z‖ ∧ ‖z‖ ≤ R₂} :=
    (isCompact_closedBall (0 : ℂ) R₂).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      fun z hz => by simpa [Metric.mem_closedBall, dist_zero_right] using hz.2
  have hh_cont_cl : ContinuousOn h {z : ℂ | R₁ ≤ ‖z‖ ∧ ‖z‖ ≤ R₂} :=
    ((hψ.div_const (ψ z₁)).continuousOn).mono fun z ⟨h1, h2⟩ => ⟨lt_of_lt_of_le hR₁ h1, lt_of_le_of_lt h2 hR₂⟩
  obtain ⟨B, hB⟩ := hcomp_ann.exists_bound_of_continuousOn hh_cont_cl
  let M : ℝ := max 3 (B + 1)
  have hM3 : 3 ≤ M := le_max_left _ _
  have homitM : (M : ℂ) ∉ h '' {z : ℂ | c / R₂ < ‖z‖ ∧ ‖z‖ < R₂} := by
    rintro ⟨w, hw, heq⟩
    have hcR₂ : c / R₂ = R₁ := mul_div_cancel_right₀ R₁ hR₂_pos.ne'
    have hleB : ‖h w‖ ≤ B := hB w ⟨(by rw [← hcR₂]; exact hw.1.le), hw.2.le⟩
    rw [heq, Complex.norm_real, Real.norm_of_nonneg (by linarith only [hM3])] at hleB
    linarith only [hleB, le_max_right 3 (B + 1)]
  -- Check `4 * √(π^3 / log(R₂ / δ)) < 1 / 4000` from `R₂ / R₁ ≥ exp (4 L)` ⇒ `R₂ / δ ≥ exp L`.
  have hlog_ge : L ≤ Real.log (R₂ / δ) := by
    have hpow : Real.exp (4 * L) ≤ (R₂ / δ) ^ 4 := by
      have h1 : (R₂ / δ) ^ 4 = R₂ / R₁ := by
        have hδ4 : δ ^ 4 = R₁ * R₂ ^ 3 := by
          have hδ2 : δ ^ 2 = R_mid * R₂ := Real.sq_sqrt (mul_pos hRmid_pos hR₂_pos).le
          have hm2 : R_mid ^ 2 = R₁ * R₂ := Real.sq_sqrt (mul_pos hR₁_pos hR₂_pos).le
          calc δ ^ 4 = (δ ^ 2) ^ 2 := by ring
            _ = (R_mid * R₂) ^ 2 := by rw [hδ2]
            _ = R_mid ^ 2 * R₂ ^ 2 := by ring
            _ = R₁ * R₂ ^ 3 := by rw [hm2]; ring
        rw [div_pow, hδ4]
        field_simp [hR₁_pos.ne', hR₂_pos.ne']; ring
      rw [h1, le_div_iff₀ hR₁_pos]
      exact hratio
    have h2 : Real.exp L ≤ R₂ / δ := by
      by_contra hlt; push_neg at hlt
      have h3 : (R₂ / δ) ^ 4 < (Real.exp L) ^ 4 :=
        pow_lt_pow_left₀ hlt (div_pos hR₂_pos hδ_pos).le (by decide : 4 ≠ 0)
      rw [← Real.exp_nat_mul] at h3
      have h4 : ((4 : ℕ) : ℝ) * L = 4 * L := by norm_num
      rw [h4] at h3
      linarith only [hpow, h3]
    rw [← Real.log_exp L]
    exact Real.log_le_log (Real.exp_pos L) h2
  have hη_lt : 4 * Real.sqrt (Real.pi ^ 3 / Real.log (R₂ / δ)) < 1 / 40000 := by
    have hlog_pos : 0 < Real.log (R₂ / δ) := lt_of_lt_of_le hL_pos hlog_ge
    have hpi3 : 0 < Real.pi ^ 3 := pow_pos Real.pi_pos 3
    have hlt1 : Real.pi ^ 3 / Real.log (R₂ / δ) < (1 / 160000 : ℝ) ^ 2 := by
      calc Real.pi ^ 3 / Real.log (R₂ / δ)
          ≤ Real.pi ^ 3 / L := div_le_div_of_nonneg_left hpi3.le hL_pos hlog_ge
        _ < (1 / 160000 : ℝ) ^ 2 := by
            rw [div_lt_iff₀ hL_pos]; nlinarith only [hpi3]
    have hsq : Real.sqrt (Real.pi ^ 3 / Real.log (R₂ / δ)) < 1 / 160000 := by
      rw [Real.sqrt_lt' (by norm_num)]; exact hlt1
    linarith only [hsq]
  have hdiam := chordal_diam_annulus_le (α₁ := (0 : ℂ)) (α₂ := (1 : ℂ)) (α₃ := (M : ℂ))
    hc_pos hδ_pos hδ_lt_R₂ hc_lt_δ2 hh_diff hh_inj
    homit0 homit1 homitM (by linarith only [hη_lt])
    (by have hs := st_dist_zero_one; linarith only [hη_lt, hs])
    (by have hs := st_dist_zero_large hM3; linarith only [hη_lt, hs])
    (by have hs := st_dist_one_large hM3; linarith only [hη_lt, hs])
  have hmid_mem : ∀ w : ℂ, ‖w‖ = R_mid → w ∈ {z : ℂ | c / δ < ‖z‖ ∧ ‖z‖ < δ} := by
    intro w hw
    rw [Set.mem_setOf_eq, hw]
    refine ⟨(div_lt_iff₀ hδ_pos).2 ?_, hmid_lt_δ⟩
    have h1 : R_mid * δ = Real.sqrt (R_mid ^ 2 * (R_mid * R₂)) := by
      rw [Real.sqrt_mul (sq_nonneg R_mid), Real.sqrt_sq hRmid_pos.le]
    have h2 : c < R_mid * δ := by
      calc c = R_mid * R_mid := (Real.mul_self_sqrt (mul_pos hR₁_pos hR₂_pos).le).symm
        _ < R_mid * δ := mul_lt_mul_of_pos_left hmid_lt_δ hRmid_pos
    exact h2
  -- Evaluate `h` at the reference point `w₀ = (R_mid : ℂ)`.
  let w₀ : ℂ := (R_mid : ℂ)
  have hw₀_norm : ‖w₀‖ = R_mid := by rw [Complex.norm_real, Real.norm_of_nonneg hRmid_pos.le]
  have hclose_all : ∀ w : ℂ, ‖w‖ = R_mid → ‖st (h w) - st (h w₀)‖ < 1 / 10000 := fun w hw =>
    lt_of_le_of_lt (hdiam w (hmid_mem w hw) w₀ (hmid_mem w₀ hw₀_norm)) (by linarith only [hη_lt])
  -- Trichotomy on `‖h w₀‖`: `< 1 / 20`, `> 20`, or in `[1 / 20, 20]` (impossible since `winding h R_mid ≠ 0`!).
  by_cases hsmall : ‖h w₀‖ < 1 / 20
  · left
    intro w hw
    have hch := hclose_all w hw
    rw [st_dist] at hch
    have h1 : ‖h w‖ < 1 / 10 := by
      by_contra hge; push_neg at hge
      have hdiff_ge : 1 / 20 < ‖h w - h w₀‖ := by
        have := norm_sub_norm_le (h w) (h w₀); linarith only [this, hge, hsmall]
      have hden_le : Real.sqrt (1 + ‖h w‖ ^ 2) * Real.sqrt (1 + ‖h w₀‖ ^ 2) ≤ 2 * (1 + ‖h w‖) := by
        have ha1 : Real.sqrt (1 + ‖h w‖ ^ 2) ≤ 1 + ‖h w‖ := by
          rw [Real.sqrt_le_left (by positivity)]; nlinarith only [norm_nonneg (h w)]
        have ha2 : Real.sqrt (1 + ‖h w₀‖ ^ 2) ≤ 2 := by
          rw [Real.sqrt_le_left (by norm_num)]; nlinarith only [hsmall, norm_nonneg (h w₀)]
        nlinarith only [ha1, ha2, Real.sqrt_nonneg (1 + ‖h w‖ ^ 2), Real.sqrt_nonneg (1 + ‖h w₀‖ ^ 2)]
      have hnum_ge : 2 * ‖h w - h w₀‖ ≥ ‖h w‖ - 1 / 20 := by
        have := norm_sub_norm_le (h w) (h w₀); linarith only [this, hge, hsmall]
      have hlt' := (div_lt_iff₀ (by positivity)).1 hch
      have hbound : 2 * ‖h w - h w₀‖ < (1 / 10000) * (2 * (1 + ‖h w‖)) := by
        nlinarith only [hlt', hden_le]
      linarith only [hbound, hdiff_ge, hnum_ge, hge]
    have h2 : ‖ψ w‖ / ‖ψ z₁‖ < 1 / 10 := by simpa only [h, norm_div] using h1
    rw [div_lt_iff₀ (norm_pos_iff.2 hψz₁_ne)] at h2
    linarith only [h2]
  · by_cases hbig : 20 < ‖h w₀‖
    · right
      intro w hw
      have hch := hclose_all w hw
      rw [st_dist] at hch
      have h1 : 10 < ‖h w‖ := by
        by_contra hle; push_neg at hle
        have hdiff_ge : ‖h w₀‖ - 10 ≤ ‖h w - h w₀‖ := by
          have := norm_sub_norm_le (h w₀) (h w); rw [norm_sub_rev]; linarith only [this, hle]
        have hden_le : Real.sqrt (1 + ‖h w‖ ^ 2) * Real.sqrt (1 + ‖h w₀‖ ^ 2) ≤ 11 * (1 + ‖h w₀‖) := by
          have ha1 : Real.sqrt (1 + ‖h w‖ ^ 2) ≤ 11 := by
            rw [Real.sqrt_le_left (by norm_num)]; nlinarith only [hle, norm_nonneg (h w)]
          have ha2 : Real.sqrt (1 + ‖h w₀‖ ^ 2) ≤ 1 + ‖h w₀‖ := by
            rw [Real.sqrt_le_left (by positivity)]; nlinarith only [norm_nonneg (h w₀)]
          nlinarith only [ha1, ha2, Real.sqrt_nonneg (1 + ‖h w‖ ^ 2), Real.sqrt_nonneg (1 + ‖h w₀‖ ^ 2)]
        have hlt' := (div_lt_iff₀ (by positivity)).1 hch
        have hbound : 2 * ‖h w - h w₀‖ < (1 / 10000) * (11 * (1 + ‖h w₀‖)) := by
          nlinarith only [hlt', hden_le]
        linarith only [hbound, hdiff_ge, hbig]
      have h2 : 10 < ‖ψ w‖ / ‖ψ z₁‖ := by simpa only [h, norm_div] using h1
      rw [lt_div_iff₀ (norm_pos_iff.2 hψz₁_ne)] at h2
      linarith only [h2]
    · exfalso
      push_neg at hsmall hbig
      have hclose_euc : ∀ w : ℂ, ‖w‖ = R_mid → ‖h w - h w₀‖ < ‖h w₀‖ := by
        intro w hw
        have hch := hclose_all w hw
        rw [st_dist] at hch
        have hlt' := (div_lt_iff₀ (by positivity)).1 hch
        have hhw_le : ‖h w‖ ≤ 25 := by
          by_contra hgt; push_neg at hgt
          have hdiff_ge : ‖h w‖ - 20 ≤ ‖h w - h w₀‖ := by
            have := norm_sub_norm_le (h w) (h w₀); linarith only [this, hbig]
          have hden_le : Real.sqrt (1 + ‖h w‖ ^ 2) * Real.sqrt (1 + ‖h w₀‖ ^ 2) ≤ 21 * (1 + ‖h w‖) := by
            have ha1 : Real.sqrt (1 + ‖h w‖ ^ 2) ≤ 1 + ‖h w‖ := by
              rw [Real.sqrt_le_left (by positivity)]; nlinarith only [norm_nonneg (h w)]
            have ha2 : Real.sqrt (1 + ‖h w₀‖ ^ 2) ≤ 21 := by
              rw [Real.sqrt_le_left (by norm_num)]; nlinarith only [hbig, norm_nonneg (h w₀)]
            nlinarith only [ha1, ha2, Real.sqrt_nonneg (1 + ‖h w‖ ^ 2), Real.sqrt_nonneg (1 + ‖h w₀‖ ^ 2)]
          nlinarith only [hlt', hden_le, hdiff_ge, hgt]
        have hden_le : Real.sqrt (1 + ‖h w‖ ^ 2) * Real.sqrt (1 + ‖h w₀‖ ^ 2) ≤ 26 * 21 := by
          have ha1 : Real.sqrt (1 + ‖h w‖ ^ 2) ≤ 26 := by
            rw [Real.sqrt_le_left (by norm_num)]; nlinarith only [hhw_le, norm_nonneg (h w)]
          have ha2 : Real.sqrt (1 + ‖h w₀‖ ^ 2) ≤ 21 := by
            rw [Real.sqrt_le_left (by norm_num)]; nlinarith only [hbig, norm_nonneg (h w₀)]
          nlinarith only [ha1, ha2, Real.sqrt_nonneg (1 + ‖h w‖ ^ 2), Real.sqrt_nonneg (1 + ‖h w₀‖ ^ 2)]
        linarith only [hlt', hden_le, hsmall]
      have hwh0 : winding h R_mid = 0 :=
        winding_eq_zero_of_close ha.le (hR₁.trans hR₁_lt_mid) (hmid_lt_R₂.trans hR₂)
          (hψ.div_const (ψ z₁)) hclose_euc
      have hwh_eq : winding h R_mid = winding ψ R_mid := by
        unfold winding circleInt h
        congr 1
        refine intervalIntegral.integral_congr fun θ _ => ?_
        have h1 : deriv (fun z => ψ z / ψ z₁) (circPt R_mid θ) = deriv ψ (circPt R_mid θ) / ψ z₁ :=
          deriv_div_const _
        dsimp only
        rw [h1]
        field_simp [hψz₁_ne]
      rw [hwh_eq] at hwh0
      exact hw R_mid (hR₁.trans hR₁_lt_mid) (hmid_lt_R₂.trans hR₂) hwh0

/-! ### Section 4: Round annulus containment and hole-center extraction -/

private lemma isCompact_circle (R : ℝ) : IsCompact {z : ℂ | ‖z‖ = R} := by
  have hcl : IsClosed {z : ℂ | ‖z‖ = R} := isClosed_eq continuous_norm continuous_const
  exact (isCompact_closedBall (0 : ℂ) (max R 0)).of_isClosed_subset hcl fun z hz => by
    rw [Metric.mem_closedBall, dist_zero_right, hz]; exact le_max_left R 0

private lemma isConnected_circle {R : ℝ} (hR : 0 < R) : IsConnected {z : ℂ | ‖z‖ = R} := by
  have himg : (fun θ : ℝ => circPt R θ) '' Set.univ = {z : ℂ | ‖z‖ = R} := by
    ext z
    constructor
    · rintro ⟨θ, _, rfl⟩; exact norm_circPt hR.le θ
    · intro hz
      refine ⟨Complex.arg z, trivial, ?_⟩
      unfold circPt
      rw [← hz]
      exact norm_mul_exp_arg_mul_I z
  rw [← himg]
  exact isConnected_univ.image _
    (continuous_circPt.comp (continuous_const.prod_mk continuous_id)).continuousOn

private lemma isConnected_closedAnnulus {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₁₂ : R₁ ≤ R₂) :
    IsConnected {z : ℂ | R₁ ≤ ‖z‖ ∧ ‖z‖ ≤ R₂} := by
  have himg : (fun p : ℝ × ℝ => circPt p.1 p.2) '' (Set.Icc R₁ R₂ ×ˢ (Set.univ : Set ℝ)) =
      {z : ℂ | R₁ ≤ ‖z‖ ∧ ‖z‖ ≤ R₂} := by
    ext z
    constructor
    · rintro ⟨⟨r, θ⟩, ⟨⟨hr1, hr2⟩, _⟩, rfl⟩
      rw [Set.mem_setOf_eq, norm_circPt (hR₁.le.trans hr1)]
      exact ⟨hr1, hr2⟩
    · intro ⟨h1, h2⟩
      refine ⟨(‖z‖, Complex.arg z), ⟨⟨h1, h2⟩, trivial⟩, ?_⟩
      unfold circPt
      exact norm_mul_exp_arg_mul_I z
  rw [← himg]
  exact ((isConnected_Icc hR₁₂).prod isConnected_univ).image _ continuous_circPt.continuousOn

private lemma isConnected_openAnnulus {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    IsConnected {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} := by
  have himg : (fun p : ℝ × ℝ => circPt p.1 p.2) '' (Set.Ioo a b ×ˢ (Set.univ : Set ℝ)) =
      {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} := by
    ext z
    constructor
    · rintro ⟨⟨r, θ⟩, ⟨⟨hr1, hr2⟩, _⟩, rfl⟩
      rw [Set.mem_setOf_eq, norm_circPt (lt_of_le_of_lt ha hr1).le]
      exact ⟨hr1, hr2⟩
    · intro ⟨h1, h2⟩
      refine ⟨(‖z‖, Complex.arg z), ⟨⟨h1, h2⟩, trivial⟩, ?_⟩
      unfold circPt
      exact norm_mul_exp_arg_mul_I z
  rw [← himg]
  exact ((isConnected_Ioo hab).prod isConnected_univ).image _ continuous_circPt.continuousOn

private lemma circle_gap_uniform {a b C_step ρ : ℝ} (ha : 0 < a) (hC : 1 < C_step)
    (hρa : a < ρ) (hρb : C_step * ρ < b)
    {ψ : ℂ → ℂ} (hψ : DifferentiableOn ℂ ψ {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b})
    (hnz : ∀ z, a < ‖z‖ → ‖z‖ < b → ψ z ≠ 0)
    (hstep : ∀ {z₁ : ℂ}, ‖z₁‖ = ρ →
      (∀ w : ℂ, ‖w‖ = Real.sqrt C_step * ρ → ‖ψ w‖ < ‖ψ z₁‖ / 10) ∨
      (∀ w : ℂ, ‖w‖ = Real.sqrt C_step * ρ → 10 * ‖ψ z₁‖ < ‖ψ w‖)) :
    (∀ z₁ : ℂ, ‖z₁‖ = ρ → ∀ w : ℂ, ‖w‖ = Real.sqrt C_step * ρ → ‖ψ w‖ < ‖ψ z₁‖ / 10) ∨
    (∀ z₁ : ℂ, ‖z₁‖ = ρ → ∀ w : ℂ, ‖w‖ = Real.sqrt C_step * ρ → 10 * ‖ψ z₁‖ < ‖ψ w‖) := by
  have hρ_pos : 0 < ρ := ha.trans hρa
  have hlam_gt : 1 < Real.sqrt C_step := by rw [Real.lt_sqrt zero_le_one]; linarith only [hC]
  have hlam_pos : 0 < Real.sqrt C_step := by positivity
  set R_mid : ℝ := Real.sqrt C_step * ρ
  have hmid_a : a < R_mid := lt_trans hρa (by simp only [R_mid]; nlinarith only [hρ_pos, hlam_gt])
  have hmid_b : R_mid < b := by
    have h1 : Real.sqrt C_step < C_step := by
      rw [Real.sqrt_lt' (by linarith only [hC])]; nlinarith only [hC]
    simp only [R_mid]; nlinarith only [h1, hρ_pos, hρb]
  have hS_comp : IsCompact {w : ℂ | ‖w‖ = R_mid} := isCompact_circle R_mid
  have hS_ne : ({w : ℂ | ‖w‖ = R_mid} : Set ℂ).Nonempty :=
    ⟨(R_mid : ℂ), by rw [Set.mem_setOf_eq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]⟩
  have hcont_S : ContinuousOn (fun w => ‖ψ w‖) {w : ℂ | ‖w‖ = R_mid} :=
    continuous_norm.comp_continuousOn (hψ.continuousOn.mono fun w hw => ⟨hw ▸ hmid_a, hw ▸ hmid_b⟩)
  obtain ⟨w_max, hw_max_mem, hw_max⟩ := hS_comp.exists_isMaxOn hS_ne hcont_S
  obtain ⟨w_min, hw_min_mem, hw_min⟩ := hS_comp.exists_isMinOn hS_ne hcont_S
  let U₁ : Set ℂ := {z : ℂ | ‖ψ w_max‖ < ‖ψ z‖ / 10}
  let U₂ : Set ℂ := {z : ℂ | 10 * ‖ψ z‖ < ‖ψ w_min‖}
  have hopen_ann : IsOpen {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hU₁_open : IsOpen ({z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} ∩ U₁) := by
    have hcont : ContinuousOn (fun z => ‖ψ z‖ / 10) {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} :=
      (continuous_norm.comp_continuousOn hψ.continuousOn).div_const 10
    exact hcont.isOpen_inter_preimage hopen_ann isOpen_Ioi
  have hU₂_open : IsOpen ({z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} ∩ U₂) := by
    have hcont : ContinuousOn (fun z => 10 * ‖ψ z‖) {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} :=
      continuousOn_const.mul (continuous_norm.comp_continuousOn hψ.continuousOn)
    exact hcont.isOpen_inter_preimage hopen_ann isOpen_Iio
  have hcov : {z : ℂ | ‖z‖ = ρ} ⊆ ({z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} ∩ U₁) ∪ ({z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} ∩ U₂) := by
    intro z hz
    have hmem : z ∈ {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} := ⟨hz ▸ hρa, hz ▸ lt_trans (by nlinarith only [hC, hρ_pos]) hρb⟩
    rcases hstep hz with hdec | hinc
    · exact Or.inl ⟨hmem, hdec w_max hw_max_mem⟩
    · exact Or.inr ⟨hmem, hinc w_min hw_min_mem⟩
  have hdisj : Disjoint ({z : ℂ | ‖z‖ = ρ} ∩ ({z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} ∩ U₁))
      ({z : ℂ | ‖z‖ = ρ} ∩ ({z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} ∩ U₂)) := by
    rw [Set.disjoint_left]
    intro z ⟨_, ⟨hz_ann, h1⟩⟩ ⟨_, ⟨_, h2⟩⟩
    have hle : ‖ψ w_min‖ ≤ ‖ψ w_max‖ := hw_min hw_max_mem
    have hpos : 0 < ‖ψ z‖ := norm_pos_iff.2 (hnz z hz_ann.1 hz_ann.2)
    have h1' : ‖ψ w_max‖ < ‖ψ z‖ / 10 := h1
    have h2' : 10 * ‖ψ z‖ < ‖ψ w_min‖ := h2
    linarith only [hle, hpos, h1', h2']
  have hconn := (isConnected_circle hρ_pos).isPreconnected
  have hsub := hconn _ _ hU₁_open hU₂_open hcov
  by_cases h1ne : ({z : ℂ | ‖z‖ = ρ} ∩ ({z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} ∩ U₁)).Nonempty
  · by_cases h2ne : ({z : ℂ | ‖z‖ = ρ} ∩ ({z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} ∩ U₂)).Nonempty
    · obtain ⟨z, hz, hz1, hz2⟩ := hsub h1ne h2ne
      exact (Set.disjoint_left.1 hdisj ⟨hz, hz1⟩ ⟨hz, hz2⟩).elim
    · left
      intro z₁ hz₁ w hw
      have hz_cov := hcov hz₁
      rcases hz_cov with h1 | h2
      · exact lt_of_le_of_lt (hw_max hw) h1.2
      · exact absurd ⟨z₁, hz₁, h2⟩ h2ne
  · right
    intro z₁ hz₁ w hw
    have hz_cov := hcov hz₁
    rcases hz_cov with h1 | h2
    · exact absurd ⟨z₁, hz₁, h1⟩ h1ne
    · exact lt_of_lt_of_le h2.2 (hw_min hw)

private lemma global_monotone_of_winding_ne_zero {a b C_step : ℝ} (ha : 0 < a) (hC : 1 < C_step)
    (hab : C_step * a < b)
    {ψ : ℂ → ℂ} (hψ : DifferentiableOn ℂ ψ {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b})
    (hnz : ∀ z, a < ‖z‖ → ‖z‖ < b → ψ z ≠ 0)
    (hstep_all : ∀ ρ : ℝ, a < ρ → C_step * ρ < b →
      (∀ z₁ : ℂ, ‖z₁‖ = ρ → ∀ w : ℂ, ‖w‖ = Real.sqrt C_step * ρ → ‖ψ w‖ < ‖ψ z₁‖ / 10) ∨
      (∀ z₁ : ℂ, ‖z₁‖ = ρ → ∀ w : ℂ, ‖w‖ = Real.sqrt C_step * ρ → 10 * ‖ψ z₁‖ < ‖ψ w‖)) :
    (∀ ρ : ℝ, a < ρ → C_step * ρ < b →
      ∀ z₁ : ℂ, ‖z₁‖ = ρ → ∀ w : ℂ, ‖w‖ = Real.sqrt C_step * ρ → ‖ψ w‖ < ‖ψ z₁‖ / 10) ∨
    (∀ ρ : ℝ, a < ρ → C_step * ρ < b →
      ∀ z₁ : ℂ, ‖z₁‖ = ρ → ∀ w : ℂ, ‖w‖ = Real.sqrt C_step * ρ → 10 * ‖ψ z₁‖ < ‖ψ w‖) := by
  have hC_pos : 0 < C_step := by linarith only [hC]
  have hlam_gt : 1 < Real.sqrt C_step := by rw [Real.lt_sqrt zero_le_one]; linarith only [hC]
  have hlam_lt : Real.sqrt C_step < C_step := by
    rw [Real.sqrt_lt' hC_pos]; nlinarith only [hC]
  let I : Set ℝ := Set.Ioo a (b / C_step)
  have hI_nonempty : a < b / C_step := (lt_div_iff₀ hC_pos).2 (by linarith only [hab])
  let U₁ : Set ℝ := {ρ ∈ I | ∀ z₁ : ℂ, ‖z₁‖ = ρ → ∀ w : ℂ, ‖w‖ = Real.sqrt C_step * ρ → ‖ψ w‖ < ‖ψ z₁‖ / 10}
  let U₂ : Set ℝ := {ρ ∈ I | ∀ z₁ : ℂ, ‖z₁‖ = ρ → ∀ w : ℂ, ‖w‖ = Real.sqrt C_step * ρ → 10 * ‖ψ z₁‖ < ‖ψ w‖}
  have hopen_ann : IsOpen {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hopen_U₁ : IsOpen U₁ := by
    rw [Metric.isOpen_iff]
    intro ρ ⟨⟨hρa, hρb⟩, hdec⟩
    have hρb' : C_step * ρ < b := by rwa [lt_div_iff₀ hC_pos, mul_comm] at hρb
    have hρ_pos : 0 < ρ := ha.trans hρa
    let g : ℝ × ℝ × ℝ → ℝ := fun t => ‖ψ (circPt t.1 t.2.1)‖ / 10 - ‖ψ (circPt (Real.sqrt C_step * t.1) t.2.2)‖
    let K : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)
    have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
    have hg_cont : ∀ t ∈ Set.Ioo a (b / C_step) ×ˢ K, ContinuousAt g t := by
      intro ⟨r, θ₁, θ₂⟩ ⟨⟨hra, hrb⟩, _⟩
      have hrb' : C_step * r < b := by rwa [lt_div_iff₀ hC_pos, mul_comm] at hrb
      have hr_pos : 0 < r := ha.trans hra
      have h1 : circPt r θ₁ ∈ {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} := by
        rw [Set.mem_setOf_eq, norm_circPt hr_pos.le]; exact ⟨hra, by nlinarith only [hC, hr_pos, hrb']⟩
      have h2 : circPt (Real.sqrt C_step * r) θ₂ ∈ {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} := by
        rw [Set.mem_setOf_eq, norm_circPt (by positivity)]
        exact ⟨lt_trans hra (by nlinarith only [hr_pos, hlam_gt]), by nlinarith only [hlam_lt, hr_pos, hrb']⟩
      have hc1 : ContinuousAt (fun t : ℝ × ℝ × ℝ => ‖ψ (circPt t.1 t.2.1)‖ / 10) (r, θ₁, θ₂) :=
        ((continuous_norm.continuousAt.comp
          ((hψ.continuousOn.continuousAt (hopen_ann.mem_nhds h1)).comp (g := ψ)
            (f := fun t : ℝ × ℝ × ℝ => circPt t.1 t.2.1)
            (continuous_circPt.comp (continuous_fst.prod_mk (continuous_fst.comp continuous_snd))).continuousAt)).div_const 10)
      have hc2 : ContinuousAt (fun t : ℝ × ℝ × ℝ => ‖ψ (circPt (Real.sqrt C_step * t.1) t.2.2)‖) (r, θ₁, θ₂) :=
        continuous_norm.continuousAt.comp
          ((hψ.continuousOn.continuousAt (hopen_ann.mem_nhds h2)).comp (g := ψ)
            (f := fun t : ℝ × ℝ × ℝ => circPt (Real.sqrt C_step * t.1) t.2.2)
            (continuous_circPt.comp ((continuous_const.mul continuous_fst).prod_mk (continuous_snd.comp continuous_snd))).continuousAt)
      exact hc1.sub hc2
    -- By tube lemma / compactness of `K`, `∃ ε > 0` so `(ρ - ε, ρ + ε) ⊆ I` and `g > 0` on `(ρ - ε, ρ + ε) × K`.
    have hpos_K : ∀ p ∈ K, 0 < g (ρ, p) := by
      intro ⟨θ₁, θ₂⟩ _
      have h1 := hdec (circPt ρ θ₁) (norm_circPt hρ_pos.le θ₁)
        (circPt (Real.sqrt C_step * ρ) θ₂) (norm_circPt (by positivity) θ₂)
      show 0 < ‖ψ (circPt ρ θ₁)‖ / 10 - ‖ψ (circPt (Real.sqrt C_step * ρ) θ₂)‖
      linarith only [h1]
    have hloc : ∀ p ∈ K, ∃ δ > 0, Metric.ball ρ δ ⊆ I ∧
        ∀ r ∈ Metric.ball ρ δ, ∀ q ∈ Metric.ball p δ, 0 < g (r, q) := by
      intro p hp
      have hc : ContinuousAt g (ρ, p) := hg_cont (ρ, p) ⟨⟨hρa, hρb⟩, hp⟩
      obtain ⟨δ₁, hδ₁, hmap⟩ := Metric.continuousAt_iff.1 hc (g (ρ, p)) (hpos_K p hp)
      obtain ⟨δ₂, hδ₂, hsubI⟩ := Metric.isOpen_iff.1 isOpen_Ioo ρ ⟨hρa, hρb⟩
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, (Metric.ball_subset_ball (min_le_right _ _)).trans hsubI,
        fun r hr q hq => ?_⟩
      have hdist : dist (r, q) (ρ, p) < δ₁ := by
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨lt_of_lt_of_le (Metric.mem_ball.1 hr) (min_le_left _ _),
          lt_of_lt_of_le (Metric.mem_ball.1 hq) (min_le_left _ _)⟩
      have hlt := hmap hdist
      rw [Real.dist_eq, abs_lt] at hlt
      linarith only [hlt.1]
    choose δ hδ_pos hδ_I hδ_gt using fun p : K => hloc p.1 p.2
    obtain ⟨t, ht⟩ := hK_comp.elim_finite_subcover (fun p : K => Metric.ball p.1 (δ p))
      (fun _ => Metric.isOpen_ball) (fun p hp => Set.mem_iUnion.2 ⟨⟨p, hp⟩, Metric.mem_ball_self (hδ_pos ⟨p, hp⟩)⟩)
    have htne : t.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty.1 hemp] at ht
      have h0 : ((0 : ℝ), (0 : ℝ)) ∈ K := ⟨⟨le_rfl, by positivity⟩, ⟨le_rfl, by positivity⟩⟩
      have := ht h0; simp at this
    let ε := t.inf' htne δ
    have hε : 0 < ε := (Finset.lt_inf'_iff htne).2 fun p _ => hδ_pos p
    refine ⟨ε, hε, fun r hr => ?_⟩
    obtain ⟨p₀, hp₀t⟩ := htne
    have hε_le : ε ≤ δ p₀ := Finset.inf'_le δ hp₀t
    have hrI : r ∈ I := hδ_I p₀ (Metric.ball_subset_ball hε_le hr)
    refine ⟨hrI, fun z₁ hz₁ w hw => ?_⟩
    have hr_pos : 0 < r := ha.trans hrI.1
    -- Represent `z₁ = circPt r θ₁`, `w = circPt (√C_step * r) θ₂` with `θ₁, θ₂ ∈ [0, 2π]`.
    have hex_ang : ∀ (R : ℝ) (z : ℂ), 0 < R → ‖z‖ = R → ∃ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), circPt R θ = z := by
      intro R z hR hz
      by_cases hnonneg : 0 ≤ Complex.arg z
      · refine ⟨Complex.arg z, ⟨hnonneg, by linarith only [Complex.arg_le_pi z, Real.pi_pos]⟩, ?_⟩
        unfold circPt; rw [← hz]; exact norm_mul_exp_arg_mul_I z
      · push_neg at hnonneg
        refine ⟨Complex.arg z + 2 * Real.pi, ⟨by linarith only [Complex.neg_pi_lt_arg z, Real.pi_pos],
          by linarith only [hnonneg]⟩, ?_⟩
        unfold circPt; push_cast
        rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, ← hz]
        exact norm_mul_exp_arg_mul_I z
    obtain ⟨θ₁, hθ₁, hz₁_eq⟩ := hex_ang r z₁ hr_pos hz₁
    obtain ⟨θ₂, hθ₂, hw_eq⟩ := hex_ang (Real.sqrt C_step * r) w (by positivity) hw
    obtain ⟨p, hpt, hpball⟩ := Set.mem_iUnion₂.1 (ht (show (θ₁, θ₂) ∈ K from ⟨hθ₁, hθ₂⟩))
    have hgt := hδ_gt p r (Metric.ball_subset_ball (Finset.inf'_le δ hpt) hr) (θ₁, θ₂) (by exact hpball)
    dsimp only [g] at hgt
    rw [← hz₁_eq, ← hw_eq]
    show ‖ψ (circPt (Real.sqrt C_step * r) θ₂)‖ < ‖ψ (circPt r θ₁)‖ / 10
    linarith only [hgt]
  have hopen_U₂ : IsOpen U₂ := by
    rw [Metric.isOpen_iff]
    intro ρ ⟨⟨hρa, hρb⟩, hinc⟩
    have hρb' : C_step * ρ < b := by rwa [lt_div_iff₀ hC_pos, mul_comm] at hρb
    have hρ_pos : 0 < ρ := ha.trans hρa
    let g : ℝ × ℝ × ℝ → ℝ := fun t => ‖ψ (circPt (Real.sqrt C_step * t.1) t.2.2)‖ - 10 * ‖ψ (circPt t.1 t.2.1)‖
    let K : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)
    have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
    have hg_cont : ∀ t ∈ Set.Ioo a (b / C_step) ×ˢ K, ContinuousAt g t := by
      intro ⟨r, θ₁, θ₂⟩ ⟨⟨hra, hrb⟩, _⟩
      have hrb' : C_step * r < b := by rwa [lt_div_iff₀ hC_pos, mul_comm] at hrb
      have hr_pos : 0 < r := ha.trans hra
      have h1 : circPt r θ₁ ∈ {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} := by
        rw [Set.mem_setOf_eq, norm_circPt hr_pos.le]; exact ⟨hra, by nlinarith only [hC, hr_pos, hrb']⟩
      have h2 : circPt (Real.sqrt C_step * r) θ₂ ∈ {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} := by
        rw [Set.mem_setOf_eq, norm_circPt (by positivity)]
        exact ⟨lt_trans hra (by nlinarith only [hr_pos, hlam_gt]), by nlinarith only [hlam_lt, hr_pos, hrb']⟩
      have hc1 : ContinuousAt (fun t : ℝ × ℝ × ℝ => 10 * ‖ψ (circPt t.1 t.2.1)‖) (r, θ₁, θ₂) :=
        continuousAt_const.mul (continuous_norm.continuousAt.comp
          ((hψ.continuousOn.continuousAt (hopen_ann.mem_nhds h1)).comp (g := ψ)
            (f := fun t : ℝ × ℝ × ℝ => circPt t.1 t.2.1)
            (continuous_circPt.comp (continuous_fst.prod_mk (continuous_fst.comp continuous_snd))).continuousAt))
      have hc2 : ContinuousAt (fun t : ℝ × ℝ × ℝ => ‖ψ (circPt (Real.sqrt C_step * t.1) t.2.2)‖) (r, θ₁, θ₂) :=
        continuous_norm.continuousAt.comp
          ((hψ.continuousOn.continuousAt (hopen_ann.mem_nhds h2)).comp (g := ψ)
            (f := fun t : ℝ × ℝ × ℝ => circPt (Real.sqrt C_step * t.1) t.2.2)
            (continuous_circPt.comp ((continuous_const.mul continuous_fst).prod_mk (continuous_snd.comp continuous_snd))).continuousAt)
      exact hc2.sub hc1
    have hpos_K : ∀ p ∈ K, 0 < g (ρ, p) := by
      intro ⟨θ₁, θ₂⟩ _
      have h1 := hinc (circPt ρ θ₁) (norm_circPt hρ_pos.le θ₁)
        (circPt (Real.sqrt C_step * ρ) θ₂) (norm_circPt (by positivity) θ₂)
      show 0 < ‖ψ (circPt (Real.sqrt C_step * ρ) θ₂)‖ - 10 * ‖ψ (circPt ρ θ₁)‖
      linarith only [h1]
    have hloc : ∀ p ∈ K, ∃ δ > 0, Metric.ball ρ δ ⊆ I ∧
        ∀ r ∈ Metric.ball ρ δ, ∀ q ∈ Metric.ball p δ, 0 < g (r, q) := by
      intro p hp
      have hc : ContinuousAt g (ρ, p) := hg_cont (ρ, p) ⟨⟨hρa, hρb⟩, hp⟩
      obtain ⟨δ₁, hδ₁, hmap⟩ := Metric.continuousAt_iff.1 hc (g (ρ, p)) (hpos_K p hp)
      obtain ⟨δ₂, hδ₂, hsubI⟩ := Metric.isOpen_iff.1 isOpen_Ioo ρ ⟨hρa, hρb⟩
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, (Metric.ball_subset_ball (min_le_right _ _)).trans hsubI,
        fun r hr q hq => ?_⟩
      have hdist : dist (r, q) (ρ, p) < δ₁ := by
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨lt_of_lt_of_le (Metric.mem_ball.1 hr) (min_le_left _ _),
          lt_of_lt_of_le (Metric.mem_ball.1 hq) (min_le_left _ _)⟩
      have hlt := hmap hdist
      rw [Real.dist_eq, abs_lt] at hlt
      linarith only [hlt.1]
    choose δ hδ_pos hδ_I hδ_gt using fun p : K => hloc p.1 p.2
    obtain ⟨t, ht⟩ := hK_comp.elim_finite_subcover (fun p : K => Metric.ball p.1 (δ p))
      (fun _ => Metric.isOpen_ball) (fun p hp => Set.mem_iUnion.2 ⟨⟨p, hp⟩, Metric.mem_ball_self (hδ_pos ⟨p, hp⟩)⟩)
    have htne : t.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty.1 hemp] at ht
      have h0 : ((0 : ℝ), (0 : ℝ)) ∈ K := ⟨⟨le_rfl, by positivity⟩, ⟨le_rfl, by positivity⟩⟩
      have := ht h0; simp at this
    let ε := t.inf' htne δ
    have hε : 0 < ε := (Finset.lt_inf'_iff htne).2 fun p _ => hδ_pos p
    refine ⟨ε, hε, fun r hr => ?_⟩
    obtain ⟨p₀, hp₀t⟩ := htne
    have hε_le : ε ≤ δ p₀ := Finset.inf'_le δ hp₀t
    have hrI : r ∈ I := hδ_I p₀ (Metric.ball_subset_ball hε_le hr)
    refine ⟨hrI, fun z₁ hz₁ w hw => ?_⟩
    have hr_pos : 0 < r := ha.trans hrI.1
    have hex_ang : ∀ (R : ℝ) (z : ℂ), 0 < R → ‖z‖ = R → ∃ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), circPt R θ = z := by
      intro R z hR hz
      by_cases hnonneg : 0 ≤ Complex.arg z
      · refine ⟨Complex.arg z, ⟨hnonneg, by linarith only [Complex.arg_le_pi z, Real.pi_pos]⟩, ?_⟩
        unfold circPt; rw [← hz]; exact norm_mul_exp_arg_mul_I z
      · push_neg at hnonneg
        refine ⟨Complex.arg z + 2 * Real.pi, ⟨by linarith only [Complex.neg_pi_lt_arg z, Real.pi_pos],
          by linarith only [hnonneg]⟩, ?_⟩
        unfold circPt; push_cast
        rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, ← hz]
        exact norm_mul_exp_arg_mul_I z
    obtain ⟨θ₁, hθ₁, hz₁_eq⟩ := hex_ang r z₁ hr_pos hz₁
    obtain ⟨θ₂, hθ₂, hw_eq⟩ := hex_ang (Real.sqrt C_step * r) w (by positivity) hw
    obtain ⟨p, hpt, hpball⟩ := Set.mem_iUnion₂.1 (ht (show (θ₁, θ₂) ∈ K from ⟨hθ₁, hθ₂⟩))
    have hgt := hδ_gt p r (Metric.ball_subset_ball (Finset.inf'_le δ hpt) hr) (θ₁, θ₂) (by exact hpball)
    dsimp only [g] at hgt
    rw [← hz₁_eq, ← hw_eq]
    show 10 * ‖ψ (circPt r θ₁)‖ < ‖ψ (circPt (Real.sqrt C_step * r) θ₂)‖
    linarith only [hgt]
  have hcov : I ⊆ U₁ ∪ U₂ := by
    intro ρ ⟨hρa, hρb⟩
    have hρb' : C_step * ρ < b := by rwa [lt_div_iff₀ hC_pos, mul_comm] at hρb
    rcases hstep_all ρ hρa hρb' with hdec | hinc
    · exact Or.inl ⟨⟨hρa, hρb⟩, hdec⟩
    · exact Or.inr ⟨⟨hρa, hρb⟩, hinc⟩
  have hdisj : Disjoint U₁ U₂ := by
    rw [Set.disjoint_left]
    intro ρ ⟨⟨hρa, hρb⟩, hdec⟩ ⟨_, hinc⟩
    have hρ_pos : 0 < ρ := ha.trans hρa
    have hρb' : C_step * ρ < b := by rwa [lt_div_iff₀ hC_pos, mul_comm] at hρb
    have h1 := hdec (ρ : ℂ) (by rw [Complex.norm_real, Real.norm_of_nonneg hρ_pos.le])
      ((Real.sqrt C_step * ρ : ℝ) : ℂ) (by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)])
    have h2 := hinc (ρ : ℂ) (by rw [Complex.norm_real, Real.norm_of_nonneg hρ_pos.le])
      ((Real.sqrt C_step * ρ : ℝ) : ℂ) (by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)])
    have hpos : 0 < ‖ψ (ρ : ℂ)‖ := norm_pos_iff.2 (hnz (ρ : ℂ)
      (by rw [Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]; exact hρa)
      (by rw [Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]; nlinarith only [hC, hρ_pos, hρb']))
    linarith only [h1, h2, hpos]
  have hconn := (isConnected_Ioo hI_nonempty).isPreconnected
  have hsub := hconn U₁ U₂ hopen_U₁ hopen_U₂ hcov
  by_cases h1ne : (I ∩ U₁).Nonempty
  · by_cases h2ne : (I ∩ U₂).Nonempty
    · obtain ⟨ρ, _, h1, h2⟩ := hsub h1ne h2ne
      exact (Set.disjoint_left.1 hdisj h1 h2).elim
    · left
      intro ρ hρa hρb
      have hρI : ρ ∈ I := ⟨hρa, (lt_div_iff₀ hC_pos).2 (by linarith only [hρb])⟩
      rcases hcov hρI with h1 | h2
      · exact h1.2
      · exact absurd ⟨ρ, hρI, h2⟩ h2ne
  · right
    intro ρ hρa hρb
    have hρI : ρ ∈ I := ⟨hρa, (lt_div_iff₀ hC_pos).2 (by linarith only [hρb])⟩
    rcases hcov hρI with h1 | h2
    · exact absurd ⟨ρ, hρI, h1⟩ h1ne
    · exact h2.2

/-- Increasing case of round-annulus containment: if `ψ` grows by factor `> 10` on every `λ`-step,
then any inner annulus `{R₁ < ‖z‖ < R₂}` with `N + 2` `λ`-buffers on both sides is sandwiched inside
a round annulus `{r_in < ‖w‖ < r_out} ⊆ ψ '' {a < ‖z‖ < b}` with `10^N` buffers on both sides! -/
private lemma round_annulus_of_increasing {a b lam : ℝ} (ha : 0 < a) (hlam : 1 < lam)
    {ψ : ℂ → ℂ} (hψ : DifferentiableOn ℂ ψ {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b})
    (hinj : Set.InjOn ψ {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b})
    (hnz : ∀ z, a < ‖z‖ → ‖z‖ < b → ψ z ≠ 0)
    (hw : ∀ R, a < R → R < b → winding ψ R ≠ 0)
    (hinc : ∀ ρ : ℝ, a < ρ → lam ^ 2 * ρ < b →
      ∀ z₁ : ℂ, ‖z₁‖ = ρ → ∀ w : ℂ, ‖w‖ = lam * ρ → 10 * ‖ψ z₁‖ < ‖ψ w‖)
    {N : ℕ} {R₁ R₂ : ℝ} (hR₁₂ : R₁ < R₂)
    (hbuf_in : a * lam ^ (N + 3) < R₁) (hbuf_out : R₂ * lam ^ (N + 3) < b) :
    ∃ r_in r_mid1 r_mid2 r_out : ℝ,
      0 < r_in ∧ r_in * (10 : ℝ) ^ N ≤ r_mid1 ∧ r_mid1 < r_mid2 ∧ r_mid2 * (10 : ℝ) ^ N ≤ r_out ∧
      (∀ z : ℂ, R₁ < ‖z‖ → ‖z‖ < R₂ → r_mid1 < ‖ψ z‖ ∧ ‖ψ z‖ < r_mid2) ∧
      (∀ w : ℂ, r_in < ‖w‖ → ‖w‖ < r_out → ∃ z : ℂ, a < ‖z‖ ∧ ‖z‖ < b ∧ ψ z = w) := by
  have hlam_pos : 0 < lam := by positivity
  have hlam_pow_ge1 : ∀ k : ℕ, (1 : ℝ) ≤ lam ^ k := fun k => one_le_pow₀ hlam.le
  have hR₁_pos : 0 < R₁ := lt_trans (mul_pos ha (pow_pos hlam_pos _)) hbuf_in
  have hR₂_pos : 0 < R₂ := hR₁_pos.trans hR₁₂
  -- Helper: `max` and `min` of `‖ψ‖` on a circle `{‖z‖ = ρ}`.
  have hex_max : ∀ ρ : ℝ, a < ρ → ρ < b → ∃ M : ℝ, 0 < M ∧
      (∀ z : ℂ, ‖z‖ = ρ → ‖ψ z‖ ≤ M) ∧ ∃ z : ℂ, ‖z‖ = ρ ∧ ‖ψ z‖ = M := by
    intro ρ hρa hρb
    have hρ_pos : 0 < ρ := ha.trans hρa
    have hne : ({z : ℂ | ‖z‖ = ρ} : Set ℂ).Nonempty :=
      ⟨(ρ : ℂ), by rw [Set.mem_setOf_eq, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]⟩
    have hcont : ContinuousOn (fun z => ‖ψ z‖) {z : ℂ | ‖z‖ = ρ} :=
      continuous_norm.comp_continuousOn (hψ.continuousOn.mono fun z hz => ⟨hz ▸ hρa, hz ▸ hρb⟩)
    obtain ⟨z₀, hz₀, hmax⟩ := (isCompact_circle ρ).exists_isMaxOn hne hcont
    exact ⟨‖ψ z₀‖, norm_pos_iff.2 (hnz z₀ (hz₀ ▸ hρa) (hz₀ ▸ hρb)), fun z hz => hmax hz, z₀, hz₀, rfl⟩
  have hex_min : ∀ ρ : ℝ, a < ρ → ρ < b → ∃ m : ℝ, 0 < m ∧
      (∀ z : ℂ, ‖z‖ = ρ → m ≤ ‖ψ z‖) ∧ ∃ z : ℂ, ‖z‖ = ρ ∧ ‖ψ z‖ = m := by
    intro ρ hρa hρb
    have hρ_pos : 0 < ρ := ha.trans hρa
    have hne : ({z : ℂ | ‖z‖ = ρ} : Set ℂ).Nonempty :=
      ⟨(ρ : ℂ), by rw [Set.mem_setOf_eq, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]⟩
    have hcont : ContinuousOn (fun z => ‖ψ z‖) {z : ℂ | ‖z‖ = ρ} :=
      continuous_norm.comp_continuousOn (hψ.continuousOn.mono fun z hz => ⟨hz ▸ hρa, hz ▸ hρb⟩)
    obtain ⟨z₀, hz₀, hmin⟩ := (isCompact_circle ρ).exists_isMinOn hne hcont
    exact ⟨‖ψ z₀‖, norm_pos_iff.2 (hnz z₀ (hz₀ ▸ hρa) (hz₀ ▸ hρb)), fun z hz => hmin hz, z₀, hz₀, rfl⟩
  -- Iterated growth: for `k ≥ 1`, `a < ρ`, `lam ^ (k + 1) * ρ < b`, `10^k * ‖ψ z‖ < ‖ψ w‖` for `‖z‖=ρ, ‖w‖=lam^k * ρ`.
  have hiter : ∀ k : ℕ, ∀ ρ : ℝ, a < ρ → lam ^ (k + 2) * ρ < b →
      ∀ z : ℂ, ‖z‖ = ρ → ∀ w : ℂ, ‖w‖ = lam ^ (k + 1) * ρ → (10 : ℝ) ^ (k + 1) * ‖ψ z‖ < ‖ψ w‖ := by
    intro k
    induction k with
    | zero =>
      intro ρ hρa hρb z hz w hw
      simp only [Nat.zero_add, pow_one] at hw ⊢
      exact hinc ρ hρa hρb z hz w hw
    | succ k ih =>
      intro ρ hρa hρb z hz w hw
      have hρ_pos : 0 < ρ := ha.trans hρa
      set ρ' : ℝ := lam * ρ
      have hρ'a : a < ρ' := lt_trans hρa (by simp only [ρ']; nlinarith only [hρ_pos, hlam])
      have hρ'b : lam ^ (k + 2) * ρ' < b := by
        have : lam ^ (k + 2) * (lam * ρ) = lam ^ (k + 3) * ρ := by ring
        simp only [ρ']; rwa [this]
      have hstep1 : 10 * ‖ψ z‖ < ‖ψ (ρ' : ℂ)‖ :=
        hinc ρ hρa (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hlam.le (by omega)) hρ_pos.le) hρb)
          z hz (ρ' : ℂ) (by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)])
      have hw' : ‖w‖ = lam ^ (k + 1) * ρ' := by
        rw [hw]; simp only [ρ']; ring
      have hstep2 : (10 : ℝ) ^ (k + 1) * ‖ψ (ρ' : ℂ)‖ < ‖ψ w‖ :=
        ih ρ' hρ'a hρ'b (ρ' : ℂ) (by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]) w hw'
      have h10 : (0 : ℝ) < (10 : ℝ) ^ (k + 1) := by positivity
      calc (10 : ℝ) ^ (k + 2) * ‖ψ z‖
          = (10 : ℝ) ^ (k + 1) * (10 * ‖ψ z‖) := by ring
        _ < (10 : ℝ) ^ (k + 1) * ‖ψ (ρ' : ℂ)‖ := mul_lt_mul_of_pos_left hstep1 h10
        _ < ‖ψ w‖ := hstep2
  -- Define radii `r_lo = R₁ / lam^(N+2)`, `r0 = R₁ / lam`, `r3 = lam * R₂`, `r_hi = R₂ * lam^(N+2)`.
  set r_lo : ℝ := R₁ / lam ^ (N + 2)
  set r0 : ℝ := R₁ / lam
  set r3 : ℝ := lam * R₂
  set r_hi : ℝ := R₂ * lam ^ (N + 2)
  have hr_lo_a : a < r_lo := by
    simp only [r_lo]; rw [lt_div_iff₀ (pow_pos hlam_pos _)]
    have h1 : lam ^ (N + 2) ≤ lam ^ (N + 3) := pow_le_pow_right₀ hlam.le (by omega)
    nlinarith only [ha, h1, hbuf_in]
  have hr_lo_lt_r0 : r_lo < r0 := by
    simp only [r_lo, r0]; rw [div_lt_div_iff₀ (pow_pos hlam_pos _) hlam_pos]
    have h1 : lam < lam ^ (N + 2) := by
      have : lam ^ 1 < lam ^ (N + 2) := pow_lt_pow_right₀ hlam (by omega)
      simpa using this
    nlinarith only [hR₁_pos, h1]
  have hr0_lt_R₁ : r0 < R₁ := by
    simp only [r0]; rw [div_lt_iff₀ hlam_pos]; nlinarith only [hR₁_pos, hlam]
  have hR₂_lt_r3 : R₂ < r3 := by simp only [r3]; nlinarith only [hR₂_pos, hlam]
  have hr3_lt_hi : r3 < r_hi := by
    have h1 : lam < lam ^ (N + 2) := by
      have : lam ^ 1 < lam ^ (N + 2) := pow_lt_pow_right₀ hlam (by omega)
      simpa using this
    simp only [r3, r_hi]; nlinarith only [hR₂_pos, h1]
  have hr_hi_b : r_hi < b := by
    have h1 : lam ^ (N + 2) ≤ lam ^ (N + 3) := pow_le_pow_right₀ hlam.le (by omega)
    simp only [r_hi]; nlinarith only [hR₂_pos, h1, hbuf_out]
  have hr0_a : a < r0 := hr_lo_a.trans hr_lo_lt_r0
  have hR₁_a : a < R₁ := hr0_a.trans hr0_lt_R₁
  have hR₂_b : R₂ < b := hR₂_lt_r3.trans (hr3_lt_hi.trans hr_hi_b)
  have hr3_b : r3 < b := hr3_lt_hi.trans hr_hi_b
  have hr_lo_b : r_lo < b := hr_lo_lt_r0.trans (hr0_lt_R₁.trans (hR₁₂.trans hR₂_b))
  have hr0_b : r0 < b := hr0_lt_R₁.trans (hR₁₂.trans hR₂_b)
  have hr3_a : a < r3 := hR₁_a.trans (hR₁₂.trans hR₂_lt_r3)
  have hr_hi_a : a < r_hi := hr3_a.trans hr3_lt_hi
  obtain ⟨r_in, hr_in_pos, hr_in_ge, z_lo, hz_lo_norm, hz_lo_eq⟩ := hex_max r_lo hr_lo_a hr_lo_b
  obtain ⟨M0, hM0_pos, hM0_ge, z_0, hz_0_norm, hz_0_eq⟩ := hex_max r0 hr0_a hr0_b
  obtain ⟨m1, hm1_pos, hm1_le, z_1, hz_1_norm, hz_1_eq⟩ := hex_min R₁ hR₁_a (hR₁₂.trans hR₂_b)
  obtain ⟨M2, hM2_pos, hM2_ge, z_2, hz_2_norm, hz_2_eq⟩ := hex_max R₂ (hR₁_a.trans hR₁₂) hR₂_b
  obtain ⟨m3, hm3_pos, hm3_le, z_3, hz_3_norm, hz_3_eq⟩ := hex_min r3 hr3_a hr3_b
  obtain ⟨r_out, hr_out_pos, hr_out_le, z_hi, hz_hi_norm, hz_hi_eq⟩ := hex_min r_hi hr_hi_a hr_hi_b
  -- Check `r_in * 10^(N+1) < M0` (via `hiter N` from `r_lo` to `r0 = lam^(N+1) * r_lo`).
  have hr0_eq : r0 = lam ^ (N + 1) * r_lo := by
    simp only [r0, r_lo]; field_simp [hlam_pos.ne']; ring
  have hlo_b : lam ^ (N + 2) * r_lo < b := by
    have : lam ^ (N + 2) * r_lo = R₁ := mul_div_cancel₀ R₁ (pow_pos hlam_pos _).ne'
    rw [this]; exact hR₁₂.trans hR₂_b
  have hbuf_in_val : r_in * (10 : ℝ) ^ N ≤ M0 := by
    have h1 := hiter N r_lo hr_lo_a hlo_b z_lo hz_lo_norm z_0 (hz_0_norm.trans hr0_eq)
    rw [hz_lo_eq, hz_0_eq] at h1
    have h10 : (10 : ℝ) ^ N ≤ (10 : ℝ) ^ (N + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith only [h1, h10, hr_in_pos]
  -- Check `m3 * 10^(N+1) < r_out` (via `hiter N` from `r3` to `r_hi = lam^(N+1) * r3`).
  have hr_hi_eq : r_hi = lam ^ (N + 1) * r3 := by
    simp only [r_hi, r3]; ring
  have hr3_hi_b : lam ^ (N + 2) * r3 < b := by
    have : lam ^ (N + 2) * r3 = R₂ * lam ^ (N + 3) := by simp only [r3]; ring
    rwa [this]
  have hbuf_out_val : m3 * (10 : ℝ) ^ N ≤ r_out := by
    have h1 := hiter N r3 hr3_a hr3_hi_b z_3 hz_3_norm z_hi (hz_hi_norm.trans hr_hi_eq)
    rw [hz_3_eq, hz_hi_eq] at h1
    have h10 : (10 : ℝ) ^ N ≤ (10 : ℝ) ^ (N + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith only [h1, h10, hm3_pos]
  -- Check `10 * M0 < m1` (`r0 → R₁ = lam * r0`) and `10 * M2 < m3` (`R₂ → r3 = lam * R₂`).
  have hM0_lt_m1 : 10 * M0 < m1 := by
    have h1 := hinc r0 hr0_a (by
      have : lam ^ 2 * r0 = lam * R₁ := by simp only [r0]; field_simp [hlam_pos.ne']; ring
      rw [this]; exact lt_trans (mul_lt_mul_of_pos_left hR₁₂ hlam_pos) hr3_b)
      z_0 hz_0_norm z_1 (by rw [hz_1_norm]; simp only [r0]; field_simp [hlam_pos.ne'])
    rwa [hz_0_eq, hz_1_eq] at h1
  have hM2_lt_m3 : 10 * M2 < m3 := by
    have h1 := hinc R₂ (hR₁_a.trans hR₁₂) (by
      have hle : lam ^ 2 ≤ lam ^ (N + 3) := pow_le_pow_right₀ hlam.le (by omega)
      nlinarith only [hle, hR₂_pos, hbuf_out])
      z_2 hz_2_norm z_3 hz_3_norm
    rwa [hz_2_eq, hz_3_eq] at h1
  -- Key IVT + `mem_image_of_winding_ne_zero` containment on `{R₁ ≤ ‖z‖ ≤ R₂}`:
  -- Every `z` with `R₁ ≤ ‖z‖ ≤ R₂` satisfies `M0 < ‖ψ z‖ < m3`!
  have hclosed_ann_mem : ∀ z : ℂ, R₁ ≤ ‖z‖ → ‖z‖ ≤ R₂ → M0 < ‖ψ z‖ ∧ ‖ψ z‖ < m3 := by
    have hconn := isConnected_closedAnnulus hR₁_pos hR₁₂.le
    have hcont_norm : ContinuousOn (fun z => ‖ψ z‖) {z : ℂ | R₁ ≤ ‖z‖ ∧ ‖z‖ ≤ R₂} :=
      continuous_norm.comp_continuousOn (hψ.continuousOn.mono fun z ⟨h1, h2⟩ =>
        ⟨lt_of_lt_of_le hR₁_a h1, lt_of_le_of_lt h2 hR₂_b⟩)
    have himg_conn : IsPreconnected ((fun z => ‖ψ z‖) '' {z : ℂ | R₁ ≤ ‖z‖ ∧ ‖z‖ ≤ R₂}) :=
      hconn.isPreconnected.image _ hcont_norm
    intro z hz1 hz2
    constructor
    · by_contra hle; push_neg at hle
      -- At `z_1` (on `‖z‖ = R₁`), `‖ψ z_1‖ = m1 > M0`, while `‖ψ z‖ ≤ M0`.
      -- By IVT on the connected image, `∃ z' ∈ {R₁ ≤ ‖z'‖ ≤ R₂}` with `‖ψ z'‖ = (M0 + m1) / 2 ∈ (M0, m1)`.
      set t : ℝ := (M0 + m1) / 2
      have ht_mem : t ∈ Set.Icc ‖ψ z‖ ‖ψ z_1‖ := by
        rw [hz_1_eq]; simp only [t]; constructor <;> linarith only [hle, hM0_lt_m1, hM0_pos]
      have ht_img := himg_conn.Icc_subset ⟨z, ⟨hz1, hz2⟩, rfl⟩ ⟨z_1, ⟨hz_1_norm.ge, hz_1_norm.le.trans hR₁₂.le⟩, rfl⟩ ht_mem
      obtain ⟨z', ⟨hz'1, hz'2⟩, hψz'⟩ := ht_img
      dsimp only at hψz'
      -- Now `‖ψ‖ ≤ M0 < t = ‖ψ z'‖` on `‖u‖ = r0`, and `‖ψ z'‖ = t < m1 ≤ ‖ψ‖` on `‖u‖ = R₁`!
      obtain ⟨u, hu1, hu2, hψu⟩ := mem_image_of_winding_ne_zero ha.le hψ hr0_a hr0_lt_R₁ (hR₁₂.trans hR₂_b)
        hnz (hw r0 hr0_a hr0_b) (w := ψ z')
        (fun v hv => by rw [hψz']; exact lt_of_le_of_lt (hM0_ge v hv) (by simp only [t]; linarith only [hM0_lt_m1, hM0_pos]))
        (fun v hv => by rw [hψz']; exact lt_of_lt_of_le (by simp only [t]; linarith only [hM0_lt_m1, hM0_pos]) (hm1_le v hv))
      have heq := hinj ⟨hr0_a.trans hu1, hu2.trans (hR₁₂.trans hR₂_b)⟩
        ⟨lt_of_lt_of_le hR₁_a hz'1, lt_of_le_of_lt hz'2 hR₂_b⟩ hψu
      rw [heq] at hu2
      linarith only [hu2, hz'1]
    · by_contra hge; push_neg at hge
      set t : ℝ := (M2 + m3) / 2
      have ht_mem : t ∈ Set.Icc ‖ψ z_2‖ ‖ψ z‖ := by
        rw [hz_2_eq]; simp only [t]; constructor <;> linarith only [hge, hM2_lt_m3, hM2_pos]
      have ht_img := himg_conn.Icc_subset ⟨z_2, ⟨hR₁₂.le.trans hz_2_norm.ge, hz_2_norm.le⟩, rfl⟩ ⟨z, ⟨hz1, hz2⟩, rfl⟩ ht_mem
      obtain ⟨z', ⟨hz'1, hz'2⟩, hψz'⟩ := ht_img
      dsimp only at hψz'
      obtain ⟨u, hu1, hu2, hψu⟩ := mem_image_of_winding_ne_zero ha.le hψ (hR₁_a.trans hR₁₂) hR₂_lt_r3 hr3_b
        hnz (hw R₂ (hR₁_a.trans hR₁₂) hR₂_b) (w := ψ z')
        (fun v hv => by rw [hψz']; exact lt_of_le_of_lt (hM2_ge v hv) (by simp only [t]; linarith only [hM2_lt_m3, hM2_pos]))
        (fun v hv => by rw [hψz']; exact lt_of_lt_of_le (by simp only [t]; linarith only [hM2_lt_m3, hM2_pos]) (hm3_le v hv))
      have heq := hinj ⟨(hR₁_a.trans hR₁₂).trans hu1, hu2.trans hr3_b⟩
        ⟨lt_of_lt_of_le hR₁_a hz'1, lt_of_le_of_lt hz'2 hR₂_b⟩ hψu
      rw [heq] at hu1
      linarith only [hu1, hz'2]
  have hM0_lt_m3 : M0 < m3 := by
    have h1 := hclosed_ann_mem z_1 hz_1_norm.ge (hz_1_norm.le.trans hR₁₂.le)
    linarith only [h1.1, h1.2]
  refine ⟨r_in, M0, m3, r_out, hr_in_pos, hbuf_in_val, hM0_lt_m3, hbuf_out_val,
    fun z hz1 hz2 => hclosed_ann_mem z hz1.le hz2.le, fun w hw1 hw2 => ?_⟩
  obtain ⟨z, hz1, hz2, hψz⟩ := mem_image_of_winding_ne_zero ha.le hψ hr_lo_a
    (hr_lo_lt_r0.trans (hr0_lt_R₁.trans (hR₁₂.trans (hR₂_lt_r3.trans hr3_lt_hi)))) hr_hi_b
    hnz (hw r_lo hr_lo_a hr_lo_b) (w := w)
    (fun v hv => lt_of_le_of_lt (hr_in_ge v hv) hw1)
    (fun v hv => lt_of_lt_of_le hw2 (hr_out_le v hv))
  exact ⟨z, hr_lo_a.trans hz1, hz2.trans hr_hi_b, hψz⟩

/-- Round-annulus containment theorem: for any target buffer factor `K ≥ 1`, there is a universal
domain buffer factor `C_buf > 1` such that for ANY injective nonvanishing holomorphic `ψ` on
`{a < ‖z‖ < b}` (`0 < a < b`) with `winding ψ ≠ 0`, and ANY inner annulus `{R₁ < ‖z‖ < R₂}` with
`a * C_buf < R₁` and `R₂ * C_buf < b`, there is a round annulus `{r_in < ‖w‖ < r_out} ⊆ ψ '' {a < ‖z‖ < b}`
containing `ψ '' {R₁ < ‖z‖ < R₂} ⊆ {r_mid1 < ‖w‖ < r_mid2}` with `r_in * K ≤ r_mid1` and `r_mid2 * K ≤ r_out`. -/
theorem exists_round_annulus_of_winding_ne_zero (K : ℝ) (_hK : 1 ≤ K) :
    ∃ C_buf : ℝ, 1 < C_buf ∧
      ∀ {a b : ℝ}, 0 < a →
        ∀ {ψ : ℂ → ℂ}, DifferentiableOn ℂ ψ {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} →
        Set.InjOn ψ {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} →
        (∀ z, a < ‖z‖ → ‖z‖ < b → ψ z ≠ 0) →
        (∀ R, a < R → R < b → winding ψ R ≠ 0) →
        ∀ {R₁ R₂ : ℝ}, R₁ < R₂ →
        a * C_buf < R₁ → R₂ * C_buf < b →
        ∃ r_in r_mid1 r_mid2 r_out : ℝ,
          0 < r_in ∧ r_in * K ≤ r_mid1 ∧ r_mid1 < r_mid2 ∧ r_mid2 * K ≤ r_out ∧
          (∀ z : ℂ, R₁ < ‖z‖ → ‖z‖ < R₂ → r_mid1 < ‖ψ z‖ ∧ ‖ψ z‖ < r_mid2) ∧
          (∀ w : ℂ, r_in < ‖w‖ → ‖w‖ < r_out → ∃ z : ℂ, a < ‖z‖ ∧ ‖z‖ < b ∧ ψ z = w) := by
  obtain ⟨C_step, hC_gt, hgap⟩ := norm_gap_step_of_winding_ne_zero
  obtain ⟨N, hN⟩ : ∃ N : ℕ, K ≤ (10 : ℝ) ^ N := by
    have ht : Tendsto (fun n : ℕ => (10 : ℝ) ^ n) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 10)
    obtain ⟨N, hN⟩ := (ht.eventually (Filter.eventually_ge_atTop K)).exists
    exact ⟨N, hN⟩
  let lam : ℝ := Real.sqrt C_step
  have hlam : 1 < lam := by rw [Real.lt_sqrt zero_le_one]; linarith only [hC_gt]
  have hlam_sq : lam ^ 2 = C_step := Real.sq_sqrt (by linarith only [hC_gt])
  let C_buf : ℝ := lam ^ (N + 3)
  have hC_buf_gt : 1 < C_buf := one_lt_pow₀ hlam (by omega)
  refine ⟨C_buf, hC_buf_gt, fun {a b} ha {ψ} hψ hinj hnz hw {R₁ R₂} hR₁₂ hbuf_in hbuf_out => ?_⟩
  have hlam_pos : 0 < lam := by positivity
  have hR₁_pos : 0 < R₁ := lt_trans (mul_pos ha (pow_pos hlam_pos _)) hbuf_in
  have hab : C_step * a < b := by
    have h1 : C_step ≤ C_buf := by
      rw [← hlam_sq]; exact pow_le_pow_right₀ hlam.le (by omega)
    have h2 : a * C_step ≤ a * C_buf := mul_le_mul_of_nonneg_left h1 ha.le
    have h3 : R₂ < b := lt_trans (by nlinarith only [hR₁_pos, hR₁₂, hC_buf_gt]) hbuf_out
    nlinarith only [h2, hbuf_in, hR₁₂, h3]
  have hstep_all : ∀ ρ : ℝ, a < ρ → C_step * ρ < b →
      (∀ z₁ : ℂ, ‖z₁‖ = ρ → ∀ w : ℂ, ‖w‖ = lam * ρ → ‖ψ w‖ < ‖ψ z₁‖ / 10) ∨
      (∀ z₁ : ℂ, ‖z₁‖ = ρ → ∀ w : ℂ, ‖w‖ = lam * ρ → 10 * ‖ψ z₁‖ < ‖ψ w‖) := by
    intro ρ hρa hρb
    have hρ_pos : 0 < ρ := ha.trans hρa
    refine circle_gap_uniform ha hC_gt hρa hρb hψ hnz fun {z₁} hz₁ => ?_
    have h1 := hgap ha hab.le hψ hinj hnz hw hρa hρb (le_refl (C_step * ρ)) hz₁
    have hsq : Real.sqrt (ρ * (C_step * ρ)) = lam * ρ := by
      have : ρ * (C_step * ρ) = C_step * ρ ^ 2 := by ring
      rw [this, Real.sqrt_mul (by linarith only [hC_gt]), Real.sqrt_sq hρ_pos.le]
    simpa only [hsq] using h1
  rcases global_monotone_of_winding_ne_zero ha hC_gt hab hψ hnz hstep_all with hdec | hinc
  · -- Decreasing case: apply the increasing case to `ψ_inv := fun z => (ψ z)⁻¹`!
    let ψ_inv : ℂ → ℂ := fun z => (ψ z)⁻¹
    have hψ_inv : DifferentiableOn ℂ ψ_inv {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} :=
      hψ.inv fun z hz => hnz z hz.1 hz.2
    have hinv_inj : Set.InjOn ψ_inv {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} := fun z₁ hz₁ z₂ hz₂ heq =>
      hinj hz₁ hz₂ (inv_injective heq)
    have hinv_nz : ∀ z, a < ‖z‖ → ‖z‖ < b → ψ_inv z ≠ 0 := fun z h1 h2 => inv_ne_zero (hnz z h1 h2)
    have hinv_w : ∀ R, a < R → R < b → winding ψ_inv R ≠ 0 := fun R h1 h2 => by
      rw [winding_inv ha.le h1 h2 hψ hnz]; exact neg_ne_zero.2 (hw R h1 h2)
    have hinv_inc : ∀ ρ : ℝ, a < ρ → lam ^ 2 * ρ < b →
        ∀ z₁ : ℂ, ‖z₁‖ = ρ → ∀ w : ℂ, ‖w‖ = lam * ρ → 10 * ‖ψ_inv z₁‖ < ‖ψ_inv w‖ := by
      intro ρ hρa hρb z₁ hz₁ w hw'
      rw [hlam_sq] at hρb
      have h1 := hdec ρ hρa hρb z₁ hz₁ w hw'
      have hρ_pos : 0 < ρ := ha.trans hρa
      have hlam_lt : lam < C_step := by rw [Real.sqrt_lt' (by linarith only [hC_gt])]; nlinarith only [hC_gt]
      have hz₁_pos : 0 < ‖ψ z₁‖ := norm_pos_iff.2 (hnz z₁ (hz₁ ▸ hρa)
        (hz₁ ▸ lt_trans (by nlinarith only [hC_gt, hρ_pos]) hρb))
      have hw_pos : 0 < ‖ψ w‖ := norm_pos_iff.2 (hnz w
        (hw' ▸ lt_trans hρa (by nlinarith only [hlam, hρ_pos]))
        (hw' ▸ lt_trans (by nlinarith only [hlam_lt, hρ_pos]) hρb))
      simp only [ψ_inv, norm_inv]
      rw [mul_inv_lt_iff₀ hz₁_pos, lt_inv_mul_iff₀ hw_pos]
      linarith only [h1]
    obtain ⟨r_in', r_mid1', r_mid2', r_out', hr_in'_pos, h1', h2', h3', hcont', hsurj'⟩ :=
      round_annulus_of_increasing ha hlam hψ_inv hinv_inj hinv_nz hinv_w hinv_inc hR₁₂ hbuf_in hbuf_out
    have hr_mid1'_pos : 0 < r_mid1' := lt_of_lt_of_le (by positivity) h1'
    have hr_mid2'_pos : 0 < r_mid2' := hr_mid1'_pos.trans h2'
    have hr_out'_pos : 0 < r_out' := lt_of_lt_of_le (by positivity) h3'
    refine ⟨r_out'⁻¹, r_mid2'⁻¹, r_mid1'⁻¹, r_in'⁻¹, inv_pos.2 hr_out'_pos, ?_, ?_, ?_, ?_, ?_⟩
    · rw [inv_mul_le_iff₀ hr_out'_pos, le_mul_inv_iff₀ hr_mid2'_pos]
      have : K ≤ (10 : ℝ) ^ N := hN
      nlinarith only [h3', this, hr_mid2'_pos]
    · exact inv_strictAnti₀ hr_mid1'_pos h2'
    · rw [inv_mul_le_iff₀ hr_mid1'_pos, le_mul_inv_iff₀ hr_in'_pos]
      have : K ≤ (10 : ℝ) ^ N := hN
      nlinarith only [h1', this, hr_in'_pos]
    · intro z hz1 hz2
      have h := hcont' z hz1 hz2
      simp only [ψ_inv, norm_inv] at h
      have hR₁_a : a < R₁ := lt_trans (by nlinarith only [ha, hC_buf_gt]) hbuf_in
      have hR₂_b : R₂ < b := lt_trans (by nlinarith only [hR₁_pos, hR₁₂, hC_buf_gt]) hbuf_out
      have hψ_pos : 0 < ‖ψ z‖ := norm_pos_iff.2 (hnz z (hR₁_a.trans hz1) (hz2.trans hR₂_b))
      constructor
      · have h1 := inv_strictAnti₀ (inv_pos.2 hψ_pos) h.2; rwa [inv_inv] at h1
      · have h1 := inv_strictAnti₀ hr_mid1'_pos h.1; rwa [inv_inv] at h1
    · intro w hw1 hw2
      have hw_pos : 0 < ‖w‖ := lt_trans (inv_pos.2 hr_out'_pos) hw1
      have hinv1 : r_in' < ‖w⁻¹‖ := by
        rw [norm_inv]; have h1 := inv_strictAnti₀ hw_pos hw2; rwa [inv_inv] at h1
      have hinv2 : ‖w⁻¹‖ < r_out' := by
        rw [norm_inv]; have h1 := inv_strictAnti₀ (inv_pos.2 hr_out'_pos) hw1; rwa [inv_inv] at h1
      obtain ⟨z, hz1, hz2, hψz⟩ := hsurj' w⁻¹ hinv1 hinv2
      exact ⟨z, hz1, hz2, inv_injective hψz⟩
  · -- Increasing case directly!
    have hinc' : ∀ ρ : ℝ, a < ρ → lam ^ 2 * ρ < b →
        ∀ z₁ : ℂ, ‖z₁‖ = ρ → ∀ w : ℂ, ‖w‖ = lam * ρ → 10 * ‖ψ z₁‖ < ‖ψ w‖ := by
      intro ρ hρa hρb; rw [hlam_sq] at hρb; exact hinc ρ hρa hρb
    obtain ⟨r_in, r_mid1, r_mid2, r_out, hr_in_pos, h1, h2, h3, hcont, hsurj⟩ :=
      round_annulus_of_increasing ha hlam hψ hinj hnz hw hinc' hR₁₂ hbuf_in hbuf_out
    have hr_mid1_pos : 0 < r_mid1 := lt_of_lt_of_le (by positivity) h1
    have hr_mid2_pos : 0 < r_mid2 := hr_mid1_pos.trans h2
    refine ⟨r_in, r_mid1, r_mid2, r_out, hr_in_pos, ?_, h2, ?_, hcont, hsurj⟩
    · nlinarith only [h1, hN, hr_in_pos]
    · nlinarith only [h3, hN, hr_mid2_pos]

private lemma winding_sub_locally_constant {a b R : ℝ} (ha : 0 ≤ a) (hRa : a < R) (hRb : R < b)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b})
    {w₀ : ℂ} (hw₀ : w₀ ∉ F '' {z : ℂ | ‖z‖ = R}) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w : ℂ, ‖w - w₀‖ < δ →
      w ∉ F '' {z : ℂ | ‖z‖ = R} ∧ winding (fun z => F z - w) R = winding (fun z => F z - w₀) R := by
  have hR_pos : 0 < R := lt_of_le_of_lt ha hRa
  have hS_ne : ({z : ℂ | ‖z‖ = R} : Set ℂ).Nonempty :=
    ⟨(R : ℂ), by rw [Set.mem_setOf_eq, Complex.norm_real, Real.norm_of_nonneg hR_pos.le]⟩
  have hcont : ContinuousOn (fun z => ‖F z - w₀‖) {z : ℂ | ‖z‖ = R} :=
    continuous_norm.comp_continuousOn ((hF.sub (differentiableOn_const w₀)).continuousOn.mono
      fun z hz => ⟨hz ▸ hRa, hz ▸ hRb⟩)
  obtain ⟨z_min, hz_min, hmin⟩ := (isCompact_circle R).exists_isMinOn hS_ne hcont
  have hd_pos : 0 < ‖F z_min - w₀‖ := norm_pos_iff.2 (sub_ne_zero.2 fun heq => hw₀ ⟨z_min, hz_min, heq⟩)
  refine ⟨‖F z_min - w₀‖, hd_pos, fun w hw => ?_⟩
  have hnot : w ∉ F '' {z : ℂ | ‖z‖ = R} := by
    rintro ⟨z, hz, rfl⟩
    have h1 : ‖F z_min - w₀‖ ≤ ‖F z - w₀‖ := hmin hz
    linarith only [h1, hw]
  refine ⟨hnot, ?_⟩
  have hFw0 : DifferentiableOn ℂ (fun z => F z - w₀) {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} :=
    hF.sub (differentiableOn_const w₀)
  have hFw : DifferentiableOn ℂ (fun z => F z - w) {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} :=
    hF.sub (differentiableOn_const w)
  rw [winding_eq_logDeriv_int ha hRa hRb hFw, winding_eq_logDeriv_int ha hRa hRb hFw0]
  congr 1
  refine logDeriv_linear_homotopy
    (contDiff_comp_circPt ha hRa hRb hFw0) (contDiff_comp_circPt ha hRa hRb hFw)
    (by simp [circPt_periodic]) (by simp [circPt_periodic]) fun t ⟨ht0, ht1⟩ θ _ => ?_
  have hz_norm : ‖circPt R θ‖ = R := norm_circPt hR_pos.le θ
  have hle : ‖F z_min - w₀‖ ≤ ‖F (circPt R θ) - w₀‖ := hmin hz_norm
  have heq : ((1 - t : ℝ) : ℂ) * (F (circPt R θ) - w₀) + (t : ℂ) * (F (circPt R θ) - w) =
      (F (circPt R θ) - w₀) - (t : ℂ) * (w - w₀) := by push_cast; ring
  rw [heq]
  intro hzero
  have h1 : F (circPt R θ) - w₀ = (t : ℂ) * (w - w₀) := sub_eq_zero.1 hzero
  have h2 : ‖F (circPt R θ) - w₀‖ = t * ‖w - w₀‖ := by
    rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0]
  have h3 : t * ‖w - w₀‖ ≤ ‖w - w₀‖ := by nlinarith only [ht1, norm_nonneg (w - w₀)]
  linarith only [hle, h2, h3, hw]

private lemma winding_sub_const_on_connected {a b R : ℝ} (ha : 0 ≤ a) (hRa : a < R) (hRb : R < b)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b})
    {S : Set ℂ} (hS_conn : IsPreconnected S) (hS_disj : Disjoint S (F '' {z : ℂ | ‖z‖ = R}))
    {w₁ w₂ : ℂ} (hw₁ : w₁ ∈ S) (hw₂ : w₂ ∈ S) :
    winding (fun z => F z - w₁) R = winding (fun z => F z - w₂) R := by
  let c₀ : ℂ := winding (fun z => F z - w₁) R
  let U₁ : Set ℂ := {w : ℂ | w ∉ F '' {z : ℂ | ‖z‖ = R} ∧ winding (fun z => F z - w) R = c₀}
  let U₂ : Set ℂ := {w : ℂ | w ∉ F '' {z : ℂ | ‖z‖ = R} ∧ winding (fun z => F z - w) R ≠ c₀}
  have hU₁_open : IsOpen U₁ := by
    rw [Metric.isOpen_iff]
    intro w ⟨hwnot, hweq⟩
    obtain ⟨δ, hδ, hloc⟩ := winding_sub_locally_constant ha hRa hRb hF hwnot
    exact ⟨δ, hδ, fun y hy => by
      have hy' := hloc y (by simpa [Metric.mem_ball, dist_eq_norm] using hy)
      exact ⟨hy'.1, hy'.2.trans hweq⟩⟩
  have hU₂_open : IsOpen U₂ := by
    rw [Metric.isOpen_iff]
    intro w ⟨hwnot, hwne⟩
    obtain ⟨δ, hδ, hloc⟩ := winding_sub_locally_constant ha hRa hRb hF hwnot
    exact ⟨δ, hδ, fun y hy => by
      have hy' := hloc y (by simpa [Metric.mem_ball, dist_eq_norm] using hy)
      exact ⟨hy'.1, fun he => hwne (hy'.2.symm.trans he)⟩⟩
  have hcov : S ⊆ U₁ ∪ U₂ := fun w hw => by
    have hwnot : w ∉ F '' {z : ℂ | ‖z‖ = R} := Set.disjoint_left.1 hS_disj hw
    by_cases he : winding (fun z => F z - w) R = c₀
    · exact Or.inl ⟨hwnot, he⟩
    · exact Or.inr ⟨hwnot, he⟩
  by_contra hne
  have h1ne : (S ∩ U₁).Nonempty := ⟨w₁, hw₁, Set.disjoint_left.1 hS_disj hw₁, rfl⟩
  have h2ne : (S ∩ U₂).Nonempty := ⟨w₂, hw₂, Set.disjoint_left.1 hS_disj hw₂, fun h => hne h.symm⟩
  obtain ⟨w, _, hw1, hw2⟩ := hS_conn U₁ U₂ hU₁_open hU₂_open hcov h1ne h2ne
  exact hw2.2 hw1.2

private lemma winding_sub_eq_of_collar {a b R₁ R₂ : ℝ} (ha : 0 ≤ a) (hR₁ : a < R₁) (hR₁₂ : R₁ ≤ R₂) (hR₂ : R₂ < b)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b})
    {w : ℂ} (hnot : ∀ z : ℂ, R₁ ≤ ‖z‖ → ‖z‖ ≤ R₂ → F z ≠ w) :
    winding (fun z => F z - w) R₁ = winding (fun z => F z - w) R₂ := by
  have hopen_ann : IsOpen {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hK_comp : IsCompact {z : ℂ | R₁ ≤ ‖z‖ ∧ ‖z‖ ≤ R₂} :=
    (isCompact_closedBall (0 : ℂ) R₂).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      fun z hz => by simpa [Metric.mem_closedBall, dist_zero_right] using hz.2
  have hopen_nz : IsOpen {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b ∧ F z ≠ w} := by
    have h1 : IsOpen ({z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} ∩ F ⁻¹' {w}ᶜ) :=
      hF.continuousOn.isOpen_inter_preimage hopen_ann isOpen_ne
    convert h1 using 1; ext z; simp [and_assoc]
  -- Find `ε > 0` so `{R₁ - ε < ‖z‖ < R₂ + ε} ⊆ {a < ‖z‖ < b ∧ F z ≠ w}`.
  have hcont_norm : ContinuousOn (fun z => ‖F z - w‖) {z : ℂ | R₁ ≤ ‖z‖ ∧ ‖z‖ ≤ R₂} :=
    continuous_norm.comp_continuousOn ((hF.sub (differentiableOn_const w)).continuousOn.mono
      fun z ⟨h1, h2⟩ => ⟨lt_of_lt_of_le hR₁ h1, lt_of_le_of_lt h2 hR₂⟩)
  have hR₁_pos : 0 < R₁ := lt_of_le_of_lt ha hR₁
  have hK_ne : ({z : ℂ | R₁ ≤ ‖z‖ ∧ ‖z‖ ≤ R₂} : Set ℂ).Nonempty :=
    ⟨(R₁ : ℂ), by rw [Set.mem_setOf_eq, Complex.norm_real, Real.norm_of_nonneg hR₁_pos.le]; exact ⟨le_rfl, hR₁₂⟩⟩
  have hex_ε : ∃ ε : ℝ, 0 < ε ∧ a ≤ R₁ - ε ∧ R₂ + ε ≤ b ∧
      ∀ z : ℂ, R₁ - ε < ‖z‖ → ‖z‖ < R₂ + ε → F z ≠ w := by
    have hloc : ∀ z ∈ {z : ℂ | R₁ ≤ ‖z‖ ∧ ‖z‖ ≤ R₂}, ∃ r > 0,
        Metric.ball z (2 * r) ⊆ {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b ∧ F z ≠ w} := by
      intro z ⟨h1, h2⟩
      obtain ⟨r, hr, hbr⟩ := Metric.isOpen_iff.1 hopen_nz z ⟨lt_of_lt_of_le hR₁ h1, lt_of_le_of_lt h2 hR₂, hnot z h1 h2⟩
      exact ⟨r / 2, half_pos hr, by simpa [mul_div_cancel₀] using hbr⟩
    choose r hr hbr using fun z : {z : ℂ // R₁ ≤ ‖z‖ ∧ ‖z‖ ≤ R₂} => hloc z.1 z.2
    obtain ⟨t, ht⟩ := hK_comp.elim_finite_subcover (fun z : {z : ℂ // R₁ ≤ ‖z‖ ∧ ‖z‖ ≤ R₂} => Metric.ball z.1 (r z))
      (fun _ => Metric.isOpen_ball) (fun z hz => Set.mem_iUnion.2 ⟨⟨z, hz⟩, Metric.mem_ball_self (hr ⟨z, hz⟩)⟩)
    have htne : t.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty.1 hemp] at ht
      obtain ⟨z₀, hz₀⟩ := hK_ne; have := ht hz₀; simp at this
    let δ := t.inf' htne r
    have hδ : 0 < δ := (Finset.lt_inf'_iff htne).2 fun z _ => hr z
    let ε := min (min (R₁ - a) (b - R₂)) (δ / 2)
    have hε : 0 < ε := lt_min (lt_min (sub_pos.2 hR₁) (sub_pos.2 hR₂)) (half_pos hδ)
    refine ⟨ε, hε, by linarith only [min_le_left (min (R₁ - a) (b - R₂)) (δ / 2), min_le_left (R₁ - a) (b - R₂)],
      by linarith only [min_le_left (min (R₁ - a) (b - R₂)) (δ / 2), min_le_right (R₁ - a) (b - R₂)], fun z h1 h2 => ?_⟩
    by_cases hmid : R₁ ≤ ‖z‖ ∧ ‖z‖ ≤ R₂
    · exact hnot z hmid.1 hmid.2
    · have hz_pos : 0 < ‖z‖ := by
        have : ε ≤ R₁ - a := (min_le_left _ _).trans (min_le_left _ _)
        linarith only [ha, hR₁, h1, this]
      have hε_δ : ε ≤ δ / 2 := min_le_right _ _
      have hex_proj : ∃ z₀ ∈ {z : ℂ | R₁ ≤ ‖z‖ ∧ ‖z‖ ≤ R₂}, dist z z₀ < δ := by
        by_cases hlt1 : ‖z‖ < R₁
        · refine ⟨((R₁ / ‖z‖ : ℝ) : ℂ) * z, ?_, ?_⟩
          · have hn : ‖((R₁ / ‖z‖ : ℝ) : ℂ) * z‖ = R₁ := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hR₁_pos.le hz_pos.le),
                div_mul_cancel₀ _ hz_pos.ne']
            exact ⟨hn.ge, hn.le.trans hR₁₂⟩
          · rw [dist_eq_norm]
            have hsub : z - ((R₁ / ‖z‖ : ℝ) : ℂ) * z = (((1 - R₁ / ‖z‖ : ℝ) : ℂ)) * z := by push_cast; ring
            rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, _root_.abs_of_nonpos (by
              have : 1 ≤ R₁ / ‖z‖ := (one_le_div hz_pos).2 hlt1.le; linarith only [this])]
            have : -(1 - R₁ / ‖z‖) * ‖z‖ = R₁ - ‖z‖ := by
              rw [neg_sub, sub_mul, div_mul_cancel₀ _ hz_pos.ne', one_mul]
            rw [this]; linarith only [h1, hε_δ, hδ]
        · push_neg at hlt1
          have hgt2 : R₂ < ‖z‖ := lt_of_not_ge fun hle2 => hmid ⟨hlt1, hle2⟩
          have hR₂_pos : 0 < R₂ := hR₁_pos.trans_le hR₁₂
          refine ⟨((R₂ / ‖z‖ : ℝ) : ℂ) * z, ?_, ?_⟩
          · have hn : ‖((R₂ / ‖z‖ : ℝ) : ℂ) * z‖ = R₂ := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hR₂_pos.le hz_pos.le),
                div_mul_cancel₀ _ hz_pos.ne']
            exact ⟨hR₁₂.trans hn.ge, hn.le⟩
          · rw [dist_eq_norm]
            have hsub : z - ((R₂ / ‖z‖ : ℝ) : ℂ) * z = (((1 - R₂ / ‖z‖ : ℝ) : ℂ)) * z := by push_cast; ring
            rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, _root_.abs_of_nonneg (by
              have : R₂ / ‖z‖ ≤ 1 := (div_le_one hz_pos).2 hgt2.le; linarith only [this])]
            have : (1 - R₂ / ‖z‖) * ‖z‖ = ‖z‖ - R₂ := by
              rw [sub_mul, one_mul, div_mul_cancel₀ _ hz_pos.ne']
            rw [this]; linarith only [h2, hε_δ, hδ]
      obtain ⟨z₀, hz₀, hdz⟩ := hex_proj
      obtain ⟨z₁, hz₁t, hdz₁⟩ := Set.mem_iUnion₂.1 (ht hz₀)
      have hδ_le : δ ≤ r z₁ := Finset.inf'_le r hz₁t
      have hball : z ∈ Metric.ball z₁.1 (2 * r z₁) := by
        rw [Metric.mem_ball] at hdz₁ ⊢
        have := dist_triangle z z₀ z₁.1
        linarith only [this, hdz, hdz₁, hδ_le]
      exact (hbr z₁ hball).2.2
  obtain ⟨ε, hε, ha_le, hb_le, hcol⟩ := hex_ε
  exact (winding_eq_of_annulus (ha.trans ha_le)
    ((hF.sub (differentiableOn_const w)).mono fun z ⟨h1, h2⟩ => ⟨lt_of_le_of_lt ha_le h1, lt_of_lt_of_le h2 hb_le⟩)
    (fun z h1 h2 => sub_ne_zero.2 (hcol z h1 h2))
    (by linarith only [hε]) hR₁₂ (by linarith only [hε])).symm

/-- Hole-center extraction: for ANY `0 ≤ a < b` (including punctured discs `a = 0`) and ANY
injective holomorphic map `F` on `{a < ‖z‖ < b}`, there exists a point `w₀ ∉ F '' {a < ‖z‖ < b}`
around which `F - w₀` has nonzero winding on every circle `R ∈ (a, b)`! -/
theorem exists_hole_center_of_injOn {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b})
    (hinj : Set.InjOn F {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b}) :
    ∃ w₀ : ℂ, w₀ ∉ F '' {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} ∧
      ∀ R : ℝ, a < R → R < b → winding (fun z => F z - w₀) R ≠ 0 := by
  -- Pick `a < R₁ < ‖z₁‖ < R₂ < b` inside `(a, b)`.
  let R₁ : ℝ := a + (b - a) / 4
  let R_mid : ℝ := a + (b - a) / 2
  let R₂ : ℝ := a + 3 * (b - a) / 4
  have hR₁a : a < R₁ := by simp only [R₁]; linarith only [hab]
  have hR₁m : R₁ < R_mid := by simp only [R₁, R_mid]; linarith only [hab]
  have hmR₂ : R_mid < R₂ := by simp only [R_mid, R₂]; linarith only [hab]
  have hR₂b : R₂ < b := by simp only [R₂]; linarith only [hab]
  let z₁ : ℂ := (R_mid : ℂ)
  have hz₁_norm : ‖z₁‖ = R_mid := by
    rw [Complex.norm_real, Real.norm_of_nonneg (lt_of_le_of_lt ha (hR₁a.trans hR₁m)).le]
  have hjump := winding_sub_jump ha hF hinj hR₁a (hz₁_norm ▸ hR₁m) (hz₁_norm ▸ hmR₂) hR₂b
  let c_in : ℂ := winding (fun z => F z - F z₁) R₁
  let c_out : ℂ := winding (fun z => F z - F z₁) R₂
  -- Helper: compact `K(R, c) = {w | w ∈ F '' {‖u‖ = R} ∨ winding (F - w) R = c}` when `c ≠ 0`.
  have hK_compact : ∀ (R : ℝ) (hRa : a < R) (hRb : R < b) (c : ℂ), c ≠ 0 →
      IsCompact {w : ℂ | w ∈ F '' {z : ℂ | ‖z‖ = R} ∨ winding (fun z => F z - w) R = c} := by
    intro R hRa hRb c hc
    have hR_pos : 0 < R := lt_of_le_of_lt ha hRa
    have hS_comp : IsCompact {z : ℂ | ‖z‖ = R} := isCompact_circle R
    have hF_cont : ContinuousOn F {z : ℂ | ‖z‖ = R} := hF.continuousOn.mono fun z hz => ⟨hz ▸ hRa, hz ▸ hRb⟩
    obtain ⟨M, hM⟩ := hS_comp.exists_bound_of_continuousOn hF_cont
    have hcl : IsClosed {w : ℂ | w ∈ F '' {z : ℂ | ‖z‖ = R} ∨ winding (fun z => F z - w) R = c} := by
      rw [← isOpen_compl_iff, Metric.isOpen_iff]
      intro w hw
      rw [Set.mem_compl_iff, Set.mem_setOf_eq, not_or] at hw
      obtain ⟨δ, hδ, hloc⟩ := winding_sub_locally_constant ha hRa hRb hF hw.1
      refine ⟨δ, hδ, fun y hy => ?_⟩
      have hy' := hloc y (by simpa [Metric.mem_ball, dist_eq_norm] using hy)
      rw [Set.mem_compl_iff, Set.mem_setOf_eq, not_or]
      exact ⟨hy'.1, fun he => hw.2 (hy'.2.symm.trans he)⟩
    refine (isCompact_closedBall (0 : ℂ) (max M 0 + 1)).of_isClosed_subset hcl fun w hw => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    rcases hw with ⟨z, hz, rfl⟩ | hweq
    · have := hM z hz; linarith only [this, le_max_left M 0]
    · by_contra hgt; push_neg at hgt
      have h0 : winding (fun z => F z - w) R = 0 :=
        winding_sub_eq_zero_of_gt ha hRa hRb hF fun z hz => by
          have := hM z hz; linarith only [this, le_max_left M 0, hgt]
      exact hc (hweq.symm.trans h0)
  by_cases hcin : c_in ≠ 0
  · -- Case 1: `c_in ≠ 0`. Nested compact sets `K_up(k)` for `R_k ↑ b`.
    have hgt_R₁ : ∀ R : ℝ, R₁ ≤ R → R < b → ∀ z : ℂ, R < ‖z‖ → ‖z‖ < b →
        winding (fun u => F u - F z) R = c_in := by
      intro R hR1 hRb z hzR hzb
      have h1 : winding (fun u => F u - F z) R₁ = c_in := by
        refine winding_sub_const_on_connected ha hR₁a (hR₁m.trans (hmR₂.trans hR₂b)) hF
          ((isConnected_openAnnulus (lt_of_le_of_lt ha hR₁a).le (hR₁m.trans (hmR₂.trans hR₂b))).isPreconnected.image _
            (hF.continuousOn.mono fun u ⟨h1, h2⟩ => ⟨hR₁a.trans h1, h2⟩))
          (by
            rw [Set.disjoint_left]
            rintro _ ⟨u, ⟨hu1, hu2⟩, rfl⟩ ⟨v, hv, heq⟩
            have heq' := hinj ⟨hR₁a.trans hu1, hu2⟩ ⟨hv ▸ hR₁a, hv ▸ (hR₁m.trans (hmR₂.trans hR₂b))⟩ heq.symm
            rw [heq', hv] at hu1; exact lt_irrefl _ hu1)
          ⟨z, ⟨lt_of_le_of_lt hR1 hzR, hzb⟩, rfl⟩ ⟨z₁, ⟨hz₁_norm ▸ hR₁m, hz₁_norm ▸ (hmR₂.trans hR₂b)⟩, rfl⟩
      have h2 : winding (fun u => F u - F z) R₁ = winding (fun u => F u - F z) R :=
        winding_sub_eq_of_collar ha hR₁a hR1 hRb hF fun u hu1 hu2 heq => by
          have heq' := hinj ⟨lt_of_lt_of_le hR₁a hu1, lt_of_le_of_lt hu2 hRb⟩
            ⟨lt_of_lt_of_le (hR₁a.trans_le hR1) hzR.le, hzb⟩ heq
          rw [heq'] at hu2; linarith only [hu2, hzR]
      exact h2.symm.trans h1
    let seqR : ℕ → ℝ := fun k => b - (b - R₁) / ((k : ℝ) + 1)
    have hseqR_ge : ∀ k : ℕ, R₁ ≤ seqR k := fun k => by
      simp only [seqR]
      have h1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have h2 : (b - R₁) / ((k : ℝ) + 1) ≤ b - R₁ := div_le_self (by linarith only [hR₁m, hmR₂, hR₂b]) h1
      linarith only [h2]
    have hseqR_lt : ∀ k : ℕ, seqR k < b := fun k => by
      simp only [seqR]
      have hpos : 0 < (b - R₁) / ((k : ℝ) + 1) := div_pos (by linarith only [hR₁m, hmR₂, hR₂b]) (by positivity)
      linarith only [hpos]
    have hseqR_mono : Monotone seqR := fun k₁ k₂ hk => by
      simp only [seqR]
      have hle : (b - R₁) / ((k₂ : ℝ) + 1) ≤ (b - R₁) / ((k₁ : ℝ) + 1) :=
        div_le_div_of_nonneg_left (by linarith only [hR₁m, hmR₂, hR₂b]) (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hk 1)
      linarith only [hle]
    let K : ℕ → Set ℂ := fun k =>
      {w : ℂ | w ∈ F '' {z : ℂ | ‖z‖ = seqR k} ∨ winding (fun z => F z - w) (seqR k) = c_in}
    have hK_anti : Antitone K := by
      intro k₁ k₂ hk w hw
      by_contra hnot
      rw [Set.mem_setOf_eq, not_or] at hnot
      have hnot_ann : ∀ z : ℂ, seqR k₁ ≤ ‖z‖ → ‖z‖ ≤ seqR k₂ → F z ≠ w := by
        intro z hz1 hz2 heq
        rcases hz1.eq_or_lt with h1 | h1
        · exact hnot.1 ⟨z, h1.symm, heq⟩
        · have h2 := hgt_R₁ (seqR k₁) (hseqR_ge k₁) (hseqR_lt k₁) z h1 (lt_of_le_of_lt hz2 (hseqR_lt k₂))
          rw [heq] at h2; exact hnot.2 h2
      have hweq := winding_sub_eq_of_collar ha (hR₁a.trans_le (hseqR_ge k₁)) (hseqR_mono hk) (hseqR_lt k₂) hF hnot_ann
      rcases hw with ⟨z, hz, rfl⟩ | hwc
      · exact hnot_ann z (hz ▸ hseqR_mono hk) hz.le rfl
      · exact hnot.2 (hweq.trans hwc)
    have hK_ne : ∀ k : ℕ, (K k).Nonempty := fun k => by
      let r' : ℝ := (seqR k + b) / 2
      have hr'1 : seqR k < r' := left_lt_add_div_two.2 (hseqR_lt k)
      have hr'2 : r' < b := add_div_two_lt_right.2 (hseqR_lt k)
      have hr'_pos : 0 < r' := lt_of_le_of_lt ha ((hR₁a.trans_le (hseqR_ge k)).trans hr'1)
      exact ⟨F (r' : ℂ), Or.inr (hgt_R₁ (seqR k) (hseqR_ge k) (hseqR_lt k) (r' : ℂ)
        (by rw [Complex.norm_real, Real.norm_of_nonneg hr'_pos.le]; exact hr'1)
        (by rw [Complex.norm_real, Real.norm_of_nonneg hr'_pos.le]; exact hr'2))⟩
    obtain ⟨w₀, hw₀_inter⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      K (fun k => hK_anti (Nat.le_succ k)) hK_ne (hK_compact (seqR 0) (hR₁a.trans_le (hseqR_ge 0)) (hseqR_lt 0) c_in hcin)
      (fun k => (hK_compact (seqR k) (hR₁a.trans_le (hseqR_ge k)) (hseqR_lt k) c_in hcin).isClosed)
    have hw₀_all : ∀ k : ℕ, w₀ ∈ K k := Set.mem_iInter.1 hw₀_inter
    have hw₀_not : w₀ ∉ F '' {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} := by
      rintro ⟨z, ⟨hza, hzb⟩, rfl⟩
      -- Pick `k` large enough that `max R₁ ‖z‖ < seqR k` (possible since `seqR k → b`).
      obtain ⟨k, hk⟩ : ∃ k : ℕ, max R₁ ‖z‖ < seqR k := by
        have hm : max R₁ ‖z‖ < b := max_lt (hR₁m.trans (hmR₂.trans hR₂b)) hzb
        obtain ⟨k, hk⟩ := exists_nat_gt ((b - R₁) / (b - max R₁ ‖z‖))
        refine ⟨k, ?_⟩
        change max R₁ ‖z‖ < b - (b - R₁) / ((k : ℝ) + 1)
        have hpos : 0 < b - max R₁ ‖z‖ := sub_pos.2 hm
        have h1 : (b - R₁) / ((k : ℝ) + 1) < b - max R₁ ‖z‖ := by
          rw [div_lt_iff₀ (by positivity)]
          have h2 := (div_lt_iff₀ hpos).1 hk
          nlinarith only [h2, hpos]
        linarith only [h1]
      have hz_lt : ‖z‖ < seqR k := (le_max_right _ _).trans_lt hk
      have hR1_lt : R₁ < seqR k := (le_max_left _ _).trans_lt hk
      have hw_k : F z ∈ K k := hw₀_all k
      have hnotS : F z ∉ F '' {u : ℂ | ‖u‖ = seqR k} := by
        rintro ⟨u, hu, heq⟩
        have heq' := hinj ⟨hu ▸ (hR₁a.trans hR1_lt), hu ▸ hseqR_lt k⟩ ⟨hza, hzb⟩ heq
        rw [heq'] at hu; exact hz_lt.ne hu
      have hwk_eq : winding (fun u => F u - F z) (seqR k) = c_in := hw_k.resolve_left hnotS
      let r₂ : ℝ := (R₁ + seqR k) / 2
      have hr₂_1 : R₁ < r₂ := left_lt_add_div_two.2 hR1_lt
      have hr₂_2 : r₂ < seqR k := add_div_two_lt_right.2 hR1_lt
      have hr₂_pos : 0 < r₂ := lt_of_le_of_lt ha (hR₁a.trans hr₂_1)
      let z₂ : ℂ := (r₂ : ℂ)
      have hz₂_norm : ‖z₂‖ = r₂ := by rw [Complex.norm_real, Real.norm_of_nonneg hr₂_pos.le]
      have hconst := winding_sub_const_on_connected ha (hR₁a.trans hR1_lt) (hseqR_lt k) hF
        ((isConnected_openAnnulus ha (hR₁a.trans hR1_lt)).isPreconnected.image _
          (hF.continuousOn.mono fun u ⟨h1, h2⟩ => ⟨h1, h2.trans (hseqR_lt k)⟩))
        (by
          rw [Set.disjoint_left]
          rintro _ ⟨u, ⟨hu1, hu2⟩, rfl⟩ ⟨v, hv, heq⟩
          have heq' := hinj ⟨hu1, hu2.trans (hseqR_lt k)⟩ ⟨hv ▸ (hR₁a.trans hR1_lt), hv ▸ hseqR_lt k⟩ heq.symm
          rw [heq', hv] at hu2; exact lt_irrefl _ hu2)
        ⟨z, ⟨hza, hz_lt⟩, rfl⟩ ⟨z₂, ⟨hz₂_norm ▸ (hR₁a.trans hr₂_1), hz₂_norm ▸ hr₂_2⟩, rfl⟩
      have hj2 := winding_sub_jump ha hF hinj hR₁a (hz₂_norm ▸ hr₂_1) (hz₂_norm ▸ hr₂_2) (hseqR_lt k)
      have h_in2 : winding (fun u => F u - F z₂) R₁ = c_in :=
        hgt_R₁ R₁ le_rfl (hR₁m.trans (hmR₂.trans hR₂b)) z₂ (hz₂_norm ▸ hr₂_1) (hz₂_norm ▸ (hr₂_2.trans (hseqR_lt k)))
      have hcontra : (1 : ℂ) = 0 := by linear_combination -hj2 - h_in2 - hconst + hwk_eq
      exact one_ne_zero hcontra
    refine ⟨w₀, hw₀_not, fun R hRa hRb => ?_⟩
    have hnz : ∀ z, a < ‖z‖ → ‖z‖ < b → F z - w₀ ≠ 0 :=
      fun z h1 h2 h0 => hw₀_not ⟨z, ⟨h1, h2⟩, sub_eq_zero.1 h0⟩
    have hw0_eq : winding (fun z => F z - w₀) (seqR 0) = c_in :=
      (hw₀_all 0).resolve_left fun ⟨z, hz, heq⟩ =>
        hw₀_not ⟨z, ⟨hz ▸ (hR₁a.trans_le (hseqR_ge 0)), hz ▸ hseqR_lt 0⟩, heq⟩
    rw [winding_eq_of_annulus_symm ha (hF.sub (differentiableOn_const w₀)) hnz hRa hRb
      (hR₁a.trans_le (hseqR_ge 0)) (hseqR_lt 0), hw0_eq]
    exact hcin
  · -- Case 2: `c_in = 0`, so `c_out = 1 ≠ 0`! Nested compact sets `K_down(k)` for `R_k ↓ a`.
    push_neg at hcin
    have hcout : c_out = 1 := by
      have : c_out - c_in = 1 := hjump
      rw [hcin, sub_zero] at this; exact this
    have hcout_ne : c_out ≠ 0 := hcout ▸ one_ne_zero
    have hlt_R₂ : ∀ R : ℝ, a < R → R ≤ R₂ → ∀ z : ℂ, a < ‖z‖ → ‖z‖ < R →
        winding (fun u => F u - F z) R = c_out := by
      intro R hRa hR2 z hza hzR
      have h1 : winding (fun u => F u - F z) R₂ = c_out := by
        refine winding_sub_const_on_connected ha (hR₁a.trans (hR₁m.trans hmR₂)) hR₂b hF
          ((isConnected_openAnnulus ha (hR₁a.trans (hR₁m.trans hmR₂))).isPreconnected.image _
            (hF.continuousOn.mono fun u ⟨h1, h2⟩ => ⟨h1, h2.trans hR₂b⟩))
          (by
            rw [Set.disjoint_left]
            rintro _ ⟨u, ⟨hu1, hu2⟩, rfl⟩ ⟨v, hv, heq⟩
            have heq' := hinj ⟨hu1, hu2.trans hR₂b⟩ ⟨hv ▸ (hR₁a.trans (hR₁m.trans hmR₂)), hv ▸ hR₂b⟩ heq.symm
            rw [heq', hv] at hu2; exact lt_irrefl _ hu2)
          ⟨z, ⟨hza, lt_of_lt_of_le hzR hR2⟩, rfl⟩ ⟨z₁, ⟨hz₁_norm ▸ (hR₁a.trans hR₁m), hz₁_norm ▸ hmR₂⟩, rfl⟩
      have h2 : winding (fun u => F u - F z) R = winding (fun u => F u - F z) R₂ :=
        winding_sub_eq_of_collar ha hRa hR2 hR₂b hF fun u hu1 hu2 heq => by
          have heq' := hinj ⟨lt_of_lt_of_le hRa hu1, lt_of_le_of_lt hu2 hR₂b⟩
            ⟨hza, hzR.trans (hR2.trans_lt hR₂b)⟩ heq
          rw [heq'] at hu1; linarith only [hu1, hzR]
      exact h2.trans h1
    let seqR : ℕ → ℝ := fun k => a + (R₂ - a) / ((k : ℝ) + 1)
    have hseqR_gt : ∀ k : ℕ, a < seqR k := fun k => by
      simp only [seqR]
      have hpos : 0 < (R₂ - a) / ((k : ℝ) + 1) := div_pos (by linarith only [hR₁a, hR₁m, hmR₂]) (by positivity)
      linarith only [hpos]
    have hseqR_le : ∀ k : ℕ, seqR k ≤ R₂ := fun k => by
      simp only [seqR]
      have h1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have h2 : (R₂ - a) / ((k : ℝ) + 1) ≤ R₂ - a := div_le_self (by linarith only [hR₁a, hR₁m, hmR₂]) h1
      linarith only [h2]
    have hseqR_anti : Antitone seqR := fun k₁ k₂ hk => by
      simp only [seqR]
      have hle : (R₂ - a) / ((k₂ : ℝ) + 1) ≤ (R₂ - a) / ((k₁ : ℝ) + 1) :=
        div_le_div_of_nonneg_left (by linarith only [hR₁a, hR₁m, hmR₂]) (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hk 1)
      linarith only [hle]
    let K : ℕ → Set ℂ := fun k =>
      {w : ℂ | w ∈ F '' {z : ℂ | ‖z‖ = seqR k} ∨ winding (fun z => F z - w) (seqR k) = c_out}
    have hK_anti : Antitone K := by
      intro k₁ k₂ hk w hw
      by_contra hnot
      rw [Set.mem_setOf_eq, not_or] at hnot
      have hnot_ann : ∀ z : ℂ, seqR k₂ ≤ ‖z‖ → ‖z‖ ≤ seqR k₁ → F z ≠ w := by
        intro z hz1 hz2 heq
        rcases hz2.eq_or_lt with h2 | h2
        · exact hnot.1 ⟨z, h2, heq⟩
        · have h1 := hlt_R₂ (seqR k₁) (hseqR_gt k₁) (hseqR_le k₁) z (lt_of_lt_of_le (hseqR_gt k₂) hz1) h2
          rw [heq] at h1; exact hnot.2 h1
      have hweq := winding_sub_eq_of_collar ha (hseqR_gt k₂) (hseqR_anti hk) (lt_of_le_of_lt (hseqR_le k₁) hR₂b) hF hnot_ann
      rcases hw with ⟨z, hz, rfl⟩ | hwc
      · exact hnot_ann z hz.ge (hz ▸ hseqR_anti hk) rfl
      · exact hnot.2 (hweq.symm.trans hwc)
    have hK_ne : ∀ k : ℕ, (K k).Nonempty := fun k => by
      let r' : ℝ := (a + seqR k) / 2
      have hr'1 : a < r' := left_lt_add_div_two.2 (hseqR_gt k)
      have hr'2 : r' < seqR k := add_div_two_lt_right.2 (hseqR_gt k)
      have hr'_pos : 0 < r' := lt_of_le_of_lt ha hr'1
      exact ⟨F (r' : ℂ), Or.inr (hlt_R₂ (seqR k) (hseqR_gt k) (hseqR_le k) (r' : ℂ)
        (by rw [Complex.norm_real, Real.norm_of_nonneg hr'_pos.le]; exact hr'1)
        (by rw [Complex.norm_real, Real.norm_of_nonneg hr'_pos.le]; exact hr'2))⟩
    obtain ⟨w₀, hw₀_inter⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      K (fun k => hK_anti (Nat.le_succ k)) hK_ne (hK_compact (seqR 0) (hseqR_gt 0) (lt_of_le_of_lt (hseqR_le 0) hR₂b) c_out hcout_ne)
      (fun k => (hK_compact (seqR k) (hseqR_gt k) (lt_of_le_of_lt (hseqR_le k) hR₂b) c_out hcout_ne).isClosed)
    have hw₀_all : ∀ k : ℕ, w₀ ∈ K k := Set.mem_iInter.1 hw₀_inter
    have hw₀_not : w₀ ∉ F '' {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} := by
      rintro ⟨z, ⟨hza, hzb⟩, rfl⟩
      obtain ⟨k, hk⟩ : ∃ k : ℕ, seqR k < min R₂ ‖z‖ := by
        have hm : a < min R₂ ‖z‖ := lt_min (hR₁a.trans (hR₁m.trans hmR₂)) hza
        obtain ⟨k, hk⟩ := exists_nat_gt ((R₂ - a) / (min R₂ ‖z‖ - a))
        refine ⟨k, ?_⟩
        change a + (R₂ - a) / ((k : ℝ) + 1) < min R₂ ‖z‖
        have hpos : 0 < min R₂ ‖z‖ - a := sub_pos.2 hm
        have h1 : (R₂ - a) / ((k : ℝ) + 1) < min R₂ ‖z‖ - a := by
          rw [div_lt_iff₀ (by positivity)]
          have h2 := (div_lt_iff₀ hpos).1 hk
          nlinarith only [h2, hpos]
        linarith only [h1]
      have hz_gt : seqR k < ‖z‖ := hk.trans_le (min_le_right _ _)
      have hR2_gt : seqR k < R₂ := hk.trans_le (min_le_left _ _)
      have hw_k : F z ∈ K k := hw₀_all k
      have hnotS : F z ∉ F '' {u : ℂ | ‖u‖ = seqR k} := by
        rintro ⟨u, hu, heq⟩
        have heq' := hinj ⟨hu ▸ hseqR_gt k, hu ▸ (hR2_gt.trans hR₂b)⟩ ⟨hza, hzb⟩ heq
        rw [heq'] at hu; exact hz_gt.ne' hu
      have hwk_eq : winding (fun u => F u - F z) (seqR k) = c_out := hw_k.resolve_left hnotS
      let r₂ : ℝ := (seqR k + R₂) / 2
      have hr₂_1 : seqR k < r₂ := left_lt_add_div_two.2 hR2_gt
      have hr₂_2 : r₂ < R₂ := add_div_two_lt_right.2 hR2_gt
      have hr₂_pos : 0 < r₂ := lt_of_le_of_lt ha ((hseqR_gt k).trans hr₂_1)
      let z₂ : ℂ := (r₂ : ℂ)
      have hz₂_norm : ‖z₂‖ = r₂ := by rw [Complex.norm_real, Real.norm_of_nonneg hr₂_pos.le]
      have hconst := winding_sub_const_on_connected ha (hseqR_gt k) (hR2_gt.trans hR₂b) hF
        ((isConnected_openAnnulus (lt_of_le_of_lt ha (hseqR_gt k)).le (hR2_gt.trans hR₂b)).isPreconnected.image _
          (hF.continuousOn.mono fun u ⟨h1, h2⟩ => ⟨(hseqR_gt k).trans h1, h2⟩))
        (by
          rw [Set.disjoint_left]
          rintro _ ⟨u, ⟨hu1, hu2⟩, rfl⟩ ⟨v, hv, heq⟩
          have heq' := hinj ⟨(hseqR_gt k).trans hu1, hu2⟩ ⟨hv ▸ hseqR_gt k, hv ▸ (hR2_gt.trans hR₂b)⟩ heq.symm
          rw [heq', hv] at hu1; exact lt_irrefl _ hu1)
        ⟨z, ⟨hz_gt, hzb⟩, rfl⟩ ⟨z₂, ⟨hz₂_norm ▸ hr₂_1, hz₂_norm ▸ (hr₂_2.trans hR₂b)⟩, rfl⟩
      have hj2 := winding_sub_jump ha hF hinj (hseqR_gt k) (hz₂_norm ▸ hr₂_1) (hz₂_norm ▸ hr₂_2) hR₂b
      have h_out2 : winding (fun u => F u - F z₂) R₂ = c_out :=
        hlt_R₂ R₂ (hR₁a.trans (hR₁m.trans hmR₂)) le_rfl z₂ (hz₂_norm ▸ ((hseqR_gt k).trans hr₂_1)) (hz₂_norm ▸ hr₂_2)
      have hcontra : (1 : ℂ) = 0 := by linear_combination -hj2 + h_out2 + hconst - hwk_eq
      exact one_ne_zero hcontra
    refine ⟨w₀, hw₀_not, fun R hRa hRb => ?_⟩
    have hnz : ∀ z, a < ‖z‖ → ‖z‖ < b → F z - w₀ ≠ 0 :=
      fun z h1 h2 h0 => hw₀_not ⟨z, ⟨h1, h2⟩, sub_eq_zero.1 h0⟩
    have hw0_eq : winding (fun z => F z - w₀) (seqR 0) = c_out :=
      (hw₀_all 0).resolve_left fun ⟨z, hz, heq⟩ =>
        hw₀_not ⟨z, ⟨hz ▸ hseqR_gt 0, hz ▸ lt_of_le_of_lt (hseqR_le 0) hR₂b⟩, heq⟩
    rw [winding_eq_of_annulus_symm ha (hF.sub (differentiableOn_const w₀)) hnz hRa hRb
      (hseqR_gt 0) (lt_of_le_of_lt (hseqR_le 0) hR₂b), hw0_eq]
    exact hcout_ne

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactMarksNoLoss.ComplexAnnulus
end
