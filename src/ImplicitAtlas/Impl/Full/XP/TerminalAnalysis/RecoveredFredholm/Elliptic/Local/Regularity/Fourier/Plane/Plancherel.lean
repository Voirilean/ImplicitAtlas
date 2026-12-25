import Mathlib
import ImplicitAtlas.Specs.Full.EL.EllipticLocal
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Fourier.Plane.Defs
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Fourier.Plane.Fubini
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Fourier.Plane.Slices
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Fourier.OneD.Plancherel

/-!
# Plancherel theorem on the plane

For a smooth compactly supported real function on the plane, the unitary plane Fourier transform
preserves the `L²` norm: one-dimensional Plancherel in each coordinate and Tonelli
(Folland, *Real Analysis*, Theorem 8.29; Pardon, Appendix B.5.2, p. 146).
-/

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Fourier

open MeasureTheory
open Real
open ImplicitAtlas.Full.EL

/-- The plane Fourier transform of an integrable function is measurable. -/
private lemma measurable_planeFourier {v : PlaneCoord → ℝ} (hv : Continuous v) :
    Measurable (planeFourier v) := by
  have hF : Continuous (fun p : PlaneCoord × PlaneCoord =>
      Complex.exp (((-2 : ℝ) * π : ℂ) * Complex.I * ((∑ d, p.2 d * p.1 d : ℝ) : ℂ)) *
        (v p.2 : ℂ)) := by
    have hsum : Continuous (fun p : PlaneCoord × PlaneCoord => (∑ d, p.2 d * p.1 d : ℝ)) :=
      continuous_finset_sum _ fun d _ =>
        ((continuous_planeCoord_apply d).comp continuous_snd).mul
          ((continuous_planeCoord_apply d).comp continuous_fst)
    exact (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp hsum))).mul
      (Complex.continuous_ofReal.comp (hv.comp continuous_snd))
  exact (hF.stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure PlaneCoord))).measurable

private lemma lintegral_sq {f : ℝ → ℂ} (hf : Integrable (fun x => ‖f x‖ ^ 2) volume) :
    ENNReal.ofReal (∫ x, ‖f x‖ ^ 2 ∂volume) = ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂volume :=
  ofReal_integral_eq_lintegral_ofReal hf (Filter.Eventually.of_forall fun _ => sq_nonneg _)

/-- **Plancherel theorem on the plane** for smooth compactly supported real functions. -/
theorem planeFourier_plancherel {v : PlaneCoord → ℝ} (hv : ∀ m : ℕ, ContDiff ℝ m v)
    (hs : HasCompactSupport v) :
    Integrable (fun ξ => ‖planeFourier v ξ‖ ^ 2) volume ∧
      ∫ ξ, ‖planeFourier v ξ‖ ^ 2 ∂volume = ∫ x, v x ^ 2 ∂volume := by
  have hc : Continuous v := (hv 0).continuous
  have hvi : Integrable (fun x => (v x : ℂ)) volume := integrable_coe_of_compact_support hc hs
  set W : ℝ → ℝ → ℂ := fun c b => fourier1D (fun a => (v (planePt a b) : ℂ)) c with hW
  have hWm : Measurable (fun p : ℝ × ℝ => W p.1 p.2) := slice_measurable hc hs
  have hG : Measurable (Function.uncurry fun c b => ENNReal.ofReal (‖W c b‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp (hWm.norm.pow_const 2)
  have hpt : ∀ a b : ℝ, Continuous (fun a => planePt a b) := fun _ b => by
    unfold planePt
    fun_prop
  -- the slices in the first coordinate
  have hline : ∀ b : ℝ, (∀ m : ℕ, ContDiff ℝ m (fun a => (v (planePt a b) : ℂ))) ∧
      HasCompactSupport (fun a => (v (planePt a b) : ℂ)) := by
    intro b
    constructor
    · intro m
      have h : ContDiff ℝ m (fun a : ℝ => planePt a b) := by
        unfold planePt
        exact (contDiff_id.smul contDiff_const).add contDiff_const
      exact Complex.ofRealCLM.contDiff.comp ((hv m).comp h)
    · refine HasCompactSupport.intro (hs.isCompact.image (continuous_planeCoord_apply 0))
        fun a ha => ?_
      have h : planePt a b ∉ tsupport v := fun h => ha ⟨_, h, planePt_apply_zero a b⟩
      rw [image_eq_zero_of_nmem_tsupport h, Complex.ofReal_zero]
  have hsq : ∀ b : ℝ, Integrable (fun a => v (planePt a b) ^ 2) volume := by
    intro b
    have h1 : Continuous (fun a => v (planePt a b) ^ 2) := (hc.comp (hpt 0 b)).pow 2
    have h2 : HasCompactSupport (fun a => v (planePt a b) ^ 2) := by
      have h3 := (hline b).2.comp_left (g := fun z : ℂ => z.re ^ 2) (by simp)
      simpa [Function.comp_def] using h3
    exact h1.integrable_of_hasCompactSupport h2
  have hb : ∀ c : ℝ, (∀ m : ℕ, ContDiff ℝ m (W c)) ∧ HasCompactSupport (W c) := fun c =>
    ⟨fun m => slice_contDiff hv hs m c, slice_compact_support hs c⟩
  have hbsq : ∀ c : ℝ, Integrable (fun b => ‖W c b‖ ^ 2) volume := by
    intro c
    have h1 : Continuous (fun b => ‖W c b‖ ^ 2) := ((hb c).1 0).continuous.norm.pow 2
    have h2 : HasCompactSupport (fun b => ‖W c b‖ ^ 2) :=
      (hb c).2.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp)
    exact h1.integrable_of_hasCompactSupport h2
  have hm : Measurable (fun ξ => ‖planeFourier v ξ‖ ^ 2) :=
    (measurable_planeFourier hc).norm.pow_const 2
  have key : ∫⁻ ξ, ENNReal.ofReal (‖planeFourier v ξ‖ ^ 2) ∂volume =
      ∫⁻ x, ENNReal.ofReal (v x ^ 2) ∂volume := by
    rw [plane_lintegral_iterated hm, plane_lintegral_iterated (hc.measurable.pow_const 2)]
    have h1 : ∀ c : ℝ, ∫⁻ η, ENNReal.ofReal (‖planeFourier v (planePt c η)‖ ^ 2) ∂volume =
        ∫⁻ b, ENNReal.ofReal (‖W c b‖ ^ 2) ∂volume := by
      intro c
      have hft : ∀ η, planeFourier v (planePt c η) = fourier1D (W c) η := fun η => by
        rw [planeFourier_iterated hvi, planePt_apply_zero, planePt_apply_one]
      have hp := fourier1D_plancherel (hb c).1 (hb c).2
      simp only [hft]
      rw [← lintegral_sq hp.1, hp.2, lintegral_sq (hbsq c)]
    have h2 : ∀ b : ℝ, ∫⁻ c, ENNReal.ofReal (‖W c b‖ ^ 2) ∂volume =
        ∫⁻ a, ENNReal.ofReal (v (planePt a b) ^ 2) ∂volume := by
      intro b
      have hp := fourier1D_plancherel (hline b).1 (hline b).2
      have hn : ∀ a, ‖(v (planePt a b) : ℂ)‖ ^ 2 = v (planePt a b) ^ 2 := fun a => by
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      simp only [hn] at hp
      rw [← lintegral_sq (f := fun c => W c b) hp.1,
        ← ofReal_integral_eq_lintegral_ofReal (hsq b)
          (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
      exact congrArg ENNReal.ofReal hp.2
    simp only [h1]
    rw [lintegral_lintegral_swap hG.aemeasurable]
    simp only [h2]
    refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
    have hp2 : Continuous (fun p : ℝ × ℝ => planePt p.2 p.1) := by
      unfold planePt
      fun_prop
    exact ENNReal.measurable_ofReal.comp ((hc.comp hp2).pow 2).measurable
  have hv2 : Integrable (fun x => v x ^ 2) volume :=
    (hc.pow 2).integrable_of_hasCompactSupport
      (hs.comp_left (g := fun t : ℝ => t ^ 2) (by simp))
  have hn1 : 0 ≤ᵐ[(volume : Measure PlaneCoord)] fun ξ => ‖planeFourier v ξ‖ ^ 2 :=
    Filter.Eventually.of_forall fun _ => sq_nonneg _
  have hn2 : 0 ≤ᵐ[(volume : Measure PlaneCoord)] fun x => v x ^ 2 :=
    Filter.Eventually.of_forall fun _ => sq_nonneg _
  constructor
  · refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hn1, key]
    exact (hasFiniteIntegral_iff_ofReal hn2).1 hv2.hasFiniteIntegral
  · rw [integral_eq_lintegral_of_nonneg_ae hn1 hm.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae hn2 hv2.aestronglyMeasurable, key]

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Fourier
