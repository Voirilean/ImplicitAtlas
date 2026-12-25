import Mathlib
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Fourier.OneD.ApproxIdentity
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Fourier.OneD.Convolution
noncomputable section
open MeasureTheory Real Filter
open scoped ENNReal Topology ContDiff
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Fourier

private theorem heatIntegrable (t : ℝ) (ht : 0 < t) : Integrable (gaussH t) volume := by
  change Integrable (fun x : ℝ => Real.exp (-(4 * π ^ 2 * t * x ^ 2))) volume
  convert integrable_exp_neg_mul_sq (by positivity : 0 < 4 * π ^ 2 * t) using 1
  funext x; congr 1; ring

private theorem heatContinuous (t : ℝ) : Continuous (gaussH t) := by unfold gaussH; fun_prop

 theorem fourier1D_plancherel {f : ℝ → ℂ} (hv : ∀ m : ℕ, ContDiff ℝ m f) (hs : HasCompactSupport f) :
    Integrable (fun ξ => ‖fourier1D f ξ‖ ^ 2) volume ∧ ∫ ξ, ‖fourier1D f ξ‖ ^ 2 ∂volume = ∫ x, ‖f x‖ ^ 2 ∂volume := by
  have hc : Continuous f := (hv 0).continuous
  have hi : Integrable f volume := hc.integrable_of_hasCompactSupport hs
  let g : ℝ → ℂ := fun x => starRingEnd ℂ (f (-x))
  have hneg : Integrable (fun x => f (-x)) volume := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp hi.aestronglyMeasurable |>.2 hi
  have hg : Integrable g volume := by
    apply hneg.norm.mono' (f := g)
    · exact (Complex.continuous_conj.comp (hc.comp continuous_neg)).aestronglyMeasurable
    · exact Eventually.of_forall fun x => by simp [g]
  let F := conv1D f g
  have hF : Integrable F volume := conv1D_integrable hi hg
  have hFc : Continuous F := by
    have heq : F = convolution f g (ContinuousLinearMap.mul ℂ ℂ) volume := by
      funext x; rw [convolution_eq_swap]; rfl
    rw [heq]
    exact hs.continuous_convolution_left (ContinuousLinearMap.mul ℂ ℂ) hc hg.locallyIntegrable
  let d : ℝ → ℝ := fun x => ‖fourier1D f x‖^2
  have hd : Continuous d := (continuous_fourier1D hi).norm.pow 2
  have hd0 (x : ℝ) : 0 ≤ d x := by dsimp [d]; positivity
  have d_bound (x : ℝ) : d x ≤ (∫ y, ‖f y‖ ∂volume)^2 := by
    have h := norm_fourier1D_le hi x
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have hFhat (x : ℝ) : fourier1D F x = (d x : ℂ) := by
    change fourier1D (conv1D f g) x = _
    rw [fourier1D_conv hi hg]
    change fourier1D f x * fourier1D (fun y => starRingEnd ℂ (f (-y))) x = _
    rw [fourier1D_conj (fun y => f (-y)), fourier1D_comp_neg, neg_neg, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hF0 : F 0 = ((∫ x, ‖f x‖^2 ∂volume : ℝ) : ℂ) := by
    change (∫ y, f (0-y) * starRingEnd ℂ (f (-y))) = _
    simp only [zero_sub, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    change (∫ y, ((‖f (-y)‖ ^ 2 : ℝ) : ℂ)) = _
    calc _ = ((∫ y, ‖f (-y)‖ ^ 2 ∂volume : ℝ) : ℂ) := integral_ofReal (𝕜 := ℂ) (f := fun y : ℝ => ‖f (-y)‖ ^ 2)
         _ = _ := congrArg Complex.ofReal (integral_neg_eq_self (fun y : ℝ => ‖f y‖ ^ 2) volume)
  let t : ℕ → ℝ := fun n => ((n:ℝ)+1)⁻¹
  have ht (n : ℕ) : 0 < t n := by dsimp [t]; positivity
  have htlim : Tendsto t atTop (𝓝 0) := by
    apply tendsto_inv_atTop_zero.comp
    apply tendsto_atTop.2
    intro b
    filter_upwards [tendsto_atTop.1 (tendsto_natCast_atTop_atTop (R := ℝ)) b] with n hn
    linarith
  let w : ℕ → ℝ → ℝ := fun n x => d x * gaussH (t n) x
  have hwc (n : ℕ) : Continuous (w n) := hd.mul (heatContinuous _)
  have hw0 (n : ℕ) (x : ℝ) : 0 ≤ w n x := mul_nonneg (hd0 x) (Real.exp_pos _).le
  have hwi (n : ℕ) : Integrable (w n) volume := by
    exact (heatIntegrable (t n) (ht n)).bdd_mul hd.aestronglyMeasurable ⟨_, fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hd0 x)]; exact d_bound x⟩
  have hwmono : Monotone fun n => fun x => ENNReal.ofReal (w n x) := by
    intro i j hij x
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (hd0 x)
    apply Real.exp_le_exp.mpr
    have hti : t j ≤ t i := by
      dsimp [t]
      apply inv_anti₀ (by positivity)
      exact add_le_add_right (by exact_mod_cast hij) _
    have he : 0 ≤ 4 * π^2 * x^2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hti he
    change -(4 * π ^ 2 * t i * x ^ 2) ≤ -(4 * π ^ 2 * t j * x ^ 2)
    nlinarith only [hmul]
  have hwlim (x : ℝ) : Tendsto (fun n => ENNReal.ofReal (w n x)) atTop (𝓝 (ENNReal.ofReal (d x))) := by
    apply ENNReal.tendsto_ofReal
    have hcont : Continuous (fun s : ℝ => d x * gaussH s x) := by unfold gaussH; fun_prop
    simpa [w, gaussH] using (hcont.continuousAt.tendsto.comp htlim)
  have hsup (x : ℝ) : (⨆ n, ENNReal.ofReal (w n x)) = ENNReal.ofReal (d x) :=
    tendsto_nhds_unique (tendsto_atTop_iSup (fun i j hij => hwmono hij x)) (hwlim x)
  have hMCT : (∫⁻ x, ENNReal.ofReal (d x) ∂volume) = ⨆ n, ∫⁻ x, ENNReal.ofReal (w n x) ∂volume := by
    calc _ = ∫⁻ x, ⨆ n, ENNReal.ofReal (w n x) ∂volume := by simp only [hsup]
         _ = _ := lintegral_iSup (fun n => (hwc n).measurable.ennreal_ofReal) hwmono
  have hheat (n : ℕ) : ((∫ x, w n x ∂volume : ℝ) : ℂ) = conv1D F (fun y => (gaussK (t n) y : ℂ)) 0 := by
    have he := conv1D_gauss hF (t n) (ht n) 0
    simp only [hFhat, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, ← Complex.ofReal_mul, integral_ofReal] at he
    exact (integral_ofReal (𝕜 := ℂ) (f := w n) (μ := volume)).symm.trans he
  have hlimC : Tendsto (fun n => conv1D F (fun y => (gaussK (t n) y : ℂ)) 0) atTop (𝓝 (F 0)) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨δ,hδ,h⟩ := gaussK_approx_identity hF hFc.continuousAt ε hε
    have hev := (tendsto_order.1 htlim).2 δ hδ
    obtain ⟨N,hN⟩ := eventually_atTop.1 hev
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm]
    exact h (t n) ⟨ht n,hN n hn⟩
  have hlimR : Tendsto (fun n => ∫ x, w n x ∂volume) atTop (𝓝 (∫ x, ‖f x‖^2 ∂volume)) := by
    have hh := Complex.continuous_re.continuousAt.tendsto.comp hlimC
    simpa only [← hheat, hF0, Function.comp_def, Complex.ofReal_re] using hh
  have hlinlim : Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (w n x) ∂volume) atTop (𝓝 (ENNReal.ofReal (∫ x, ‖f x‖ ^ 2 ∂volume))) := by
    have hh := ENNReal.tendsto_ofReal hlimR
    simpa only [ofReal_integral_eq_lintegral_ofReal (hwi _) (Eventually.of_forall (hw0 _))] using hh
  have hiSupLim : Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (w n x) ∂volume) atTop (𝓝 (⨆ n, ∫⁻ x, ENNReal.ofReal (w n x) ∂volume)) :=
    tendsto_atTop_iSup (fun i j hij => lintegral_mono (hwmono hij))
  have hlin : (∫⁻ x, ENNReal.ofReal (d x) ∂volume) = ENNReal.ofReal (∫ x, ‖f x‖ ^ 2 ∂volume) := hMCT.trans (tendsto_nhds_unique hiSupLim hlinlim)
  have hdi : Integrable d volume := by
    refine ⟨hd.aestronglyMeasurable, (hasFiniteIntegral_iff_norm d).2 ?_⟩
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hd0 _), hlin] using ENNReal.ofReal_lt_top (r := ∫ x, ‖f x‖ ^ 2 ∂volume)
  refine ⟨hdi, ?_⟩
  have hreal := (ofReal_integral_eq_lintegral_ofReal hdi (Eventually.of_forall hd0)).trans hlin
  have h1 : 0 ≤ ∫ x, d x ∂volume := integral_nonneg hd0
  have h2 : 0 ≤ ∫ x, ‖f x‖ ^ 2 ∂volume := integral_nonneg fun x => sq_nonneg _
  simpa only [ENNReal.toReal_ofReal h1, ENNReal.toReal_ofReal h2] using congrArg ENNReal.toReal hreal
end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Fourier
