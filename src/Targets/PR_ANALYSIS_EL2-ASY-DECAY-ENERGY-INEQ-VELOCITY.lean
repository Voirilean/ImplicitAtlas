import ImplicitAtlas.Specs.Full.EL.AsymptoticAnalysis
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.Energy.Inequality.VelocityStep
noncomputable section
open MeasureTheory ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open scoped ContDiff Manifold RealInnerProductSpace
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.EnergyIneq
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.EnergyIneq
theorem verify_PR_ANALYSIS_EL2_ASY_DECAY_ENERGY_INEQ_VELOCITY {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (L K : ℝ → V →L[ℝ] V)
    (B : ℝ × V → V →L[ℝ] V) (Q : ℝ × V → V) (gap r₀ c : ℝ) (hg : 0 < gap)
    (hc : RemainderBounds B Q r₀ c) (hL : ∀ t : ℝ, ∀ v : V, ‖L t v‖ = ‖v‖)
    (hK : Continuous K)
    (hspec : ∀ f : ℝ → V, ContDiff ℝ ∞ f → Function.Periodic f 1 →
      gap ^ 2 * orbitEnergy f ≤ orbitEnergy (orbitT L K f)) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ r₀ / 2 → ∀ f g : ℝ → V,
      ContDiff ℝ ∞ f → Function.Periodic f 1 → ContDiff ℝ ∞ g → Function.Periodic g 1 →
      (∀ t : ℝ, g t + orbitT L K f t + B (t, f t) (deriv f t) + Q (t, f t) = 0) →
      (∀ t : ℝ, ‖f t‖ < ε) →
      orbitEnergy g ≤ (1 + κ * ε) ^ 2 * orbitEnergy (orbitT L K f) ∧
        (max 0 (1 - κ * ε)) ^ 2 * orbitEnergy (orbitT L K f) ≤ orbitEnergy g :=
  c117_velocity L K B Q gap r₀ c hg hc hL hK hspec
end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.EnergyIneq
