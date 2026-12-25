import ImplicitAtlas.Specs.Full.EL.AsymptoticAnalysis
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.Energy.Inequality.PeriodicIBP
noncomputable section
open MeasureTheory ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open scoped ContDiff Manifold RealInnerProductSpace
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.EnergyIneq
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.EnergyIneq
theorem verify_PR_ANALYSIS_EL2_ASY_DECAY_ENERGY_INEQ_IBP {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (B : ℝ × V → V →L[ℝ] V) (r₀ : ℝ) (hr₀ : 0 < r₀)
    (hB : ContDiffOn ℝ ∞ B {p : ℝ × V | ‖p.2‖ < r₀} ∧
      ∀ v : V, ‖v‖ < r₀ → Function.Periodic (fun t : ℝ => B (t,v)) 1)
    (f g : ℝ → V) (hf : ContDiff ℝ ∞ f ∧ Function.Periodic f 1)
    (hg : ContDiff ℝ ∞ g ∧ Function.Periodic g 1) (hsmall : ∀ t : ℝ, ‖f t‖ < r₀) :
    (∫ t : ℝ, ⟪f t, B (t, f t) (deriv g t)⟫ ∂orbitMeasure) =
      -(∫ t : ℝ, ⟪deriv f t, B (t, f t) (g t)⟫ ∂orbitMeasure) -
        ∫ t : ℝ, ⟪f t, fderiv ℝ B (t, f t) (1, deriv f t) (g t)⟫ ∂orbitMeasure :=
  periodic_integrationByParts B r₀ hr₀ hB f g hf hg hsmall
end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.EnergyIneq