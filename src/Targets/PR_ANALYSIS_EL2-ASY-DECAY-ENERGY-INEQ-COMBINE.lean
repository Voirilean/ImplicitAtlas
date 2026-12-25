import ImplicitAtlas.Specs.Full.EL.AsymptoticAnalysis
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.Energy.Inequality.SliceEstimate
noncomputable section
open MeasureTheory ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open scoped ContDiff Manifold RealInnerProductSpace
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.EnergyIneq
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.EnergyIneq
theorem verify_PR_ANALYSIS_EL2_ASY_DECAY_ENERGY_INEQ_COMBINE {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (L K : ℝ → V →L[ℝ] V)
    (B : ℝ × V → V →L[ℝ] V) (Q : ℝ × V → V) (r₀ gap μ c : ℝ) (hr₀ : 0 < r₀) (hg : 0 < gap)
    (hμ : μ < 1) (hc : RemainderBounds B Q r₀ c) (hL : ∀ t : ℝ, ∀ v : V, ‖L t v‖ = ‖v‖)
    (hK : Continuous K)
    (hspec : ∀ f : ℝ → V, ContDiff ℝ ∞ f → Function.Periodic f 1 →
      gap ^ 2 * orbitEnergy f ≤ orbitEnergy (orbitT L K f))
    (hsymm : ∀ f g : ℝ → V, ContDiff ℝ ∞ f → Function.Periodic f 1 →
      ContDiff ℝ ∞ g → Function.Periodic g 1 →
      (∫ t : ℝ, ⟪f t, orbitT L K g t⟫ ∂orbitMeasure) =
        (∫ t : ℝ, ⟪orbitT L K f t, g t⟫ ∂orbitMeasure))
    (hB : ContDiffOn ℝ ∞ B {p : ℝ × V | ‖p.2‖ < r₀} ∧
      ∀ v : V, ‖v‖ < r₀ → Function.Periodic (fun t : ℝ => B (t,v)) 1)
    (hQ : ContDiffOn ℝ ∞ Q {p : ℝ × V | ‖p.2‖ < r₀}) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ r₀ ∧
      ∀ f g w : ℝ → V, ContDiff ℝ ∞ f → Function.Periodic f 1 →
      ContDiff ℝ ∞ g → Function.Periodic g 1 →
      (∀ t : ℝ, g t + orbitT L K f t + B (t, f t) (deriv f t) + Q (t, f t) = 0) →
      (∀ t : ℝ, w t + orbitT L K g t + (fderiv ℝ B (t, f t) (0, g t)) (deriv f t) +
        B (t, f t) (deriv g t) + fderiv ℝ Q (t, f t) (0, g t) = 0) →
      (∀ t : ℝ, ‖f t‖ < ε) →
      (2 * max μ (1/2) * gap) ^ 2 * orbitEnergy f ≤
        2 * orbitEnergy g + 2 * (∫ t : ℝ, ⟪f t, w t⟫ ∂orbitMeasure) :=
  sliceEnergyLowerBound L K B Q r₀ gap μ c hr₀ hg hμ hc hL hK hspec hsymm hB hQ
end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.EnergyIneq