import ImplicitAtlas.Specs.Full.EL.AsymptoticAnalysis
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.Energy.Inequality.Taylor
noncomputable section
open MeasureTheory ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open scoped ContDiff Manifold RealInnerProductSpace
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.EnergyIneq
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.EnergyIneq
theorem verify_PR_ANALYSIS_EL2_ASY_DECAY_ENERGY_INEQ_TAYLOR {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (B : ℝ × V → V →L[ℝ] V) (Q : ℝ × V → V)
    (r₀ : ℝ) (hr₀ : 0 < r₀)
    (hRem : ContDiffOn ℝ ∞ B {p : ℝ × V | ‖p.2‖ < r₀} ∧
      ContDiffOn ℝ ∞ Q {p : ℝ × V | ‖p.2‖ < r₀} ∧
      (∀ t : ℝ, B (t,0) = 0 ∧ Q (t,0) = 0 ∧ fderiv ℝ (fun v : V => Q (t,v)) 0 = 0)) :
    ∃ c : ℝ, RemainderBounds B Q r₀ c :=
  remainderBounds_exist B Q r₀ hr₀ hRem
end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.EnergyIneq