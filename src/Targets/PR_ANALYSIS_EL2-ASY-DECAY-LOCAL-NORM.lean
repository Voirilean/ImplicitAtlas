import ImplicitAtlas.Specs.Full.EL.AsymptoticAnalysis
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.LocalNorm
noncomputable section
open MeasureTheory ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open scoped ContDiff Manifold RealInnerProductSpace

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay

theorem verify_decay_local_norm {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (μ gap : ℝ) (r : CylinderRegion) (ξ : PlaneCoord → V)
    (hcont : ContinuousOn ξ (cylinderDomain r))
    (hperiod : ∀ x ∈ cylinderDomain r, ξ (x + planeDir 0) = ξ x)
    (hc : ∀ s ∈ ({s : ℝ | !₂[0,s] ∈ cylinderDomain r}), circleNorm ξ s ≤
          r.decayBound μ gap s (endpointNorms r ξ).1 (endpointNorms r ξ).2) :
    ∀ x ∈ cylinderDomain r, 1 ≤ r.distance x →
      Real.sqrt (∫ q in localSquare, ‖ξ (x + q - localCentre)‖ ^ 2) ≤
      Real.exp |μ * gap| *
        r.decayBound μ gap (x 1) (endpointNorms r ξ).1 (endpointNorms r ξ).2 :=
  circleToSquare μ gap r ξ hcont hperiod hc

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay
