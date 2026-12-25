import ImplicitAtlas.Specs.Full.EL.AsymptoticAnalysis
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.Energy.Regularity
noncomputable section
open MeasureTheory ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open scoped ContDiff Manifold RealInnerProductSpace
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay
theorem verify_PR_ANALYSIS_EL2_ASY_DECAY_ENERGY_REG {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (r : CylinderRegion) (hr : ∀ a b, r = .finite a b → a < b) (ε : ℝ) (hε : 0 < ε)
    (ξ : PlaneCoord → V) (hξ : ContinuousOn ξ (cylinderDomain r) ∧
      ContDiffOn ℝ ∞ ξ (interior (cylinderDomain r)) ∧
      (∀ x ∈ cylinderDomain r, ξ (x + planeDir 0) = ξ x ∧ ‖ξ x‖ < ε)) :
    ContinuousOn (fun s : ℝ => (circleNorm ξ s)^2) ({s : ℝ | !₂[0,s] ∈ cylinderDomain r}) ∧
        ContDiffOn ℝ 2 (fun s : ℝ => (circleNorm ξ s)^2) (interior ({s : ℝ | !₂[0,s] ∈ cylinderDomain r})) ∧
        (∃ B : ℝ, ∀ s ∈ ({s : ℝ | !₂[0,s] ∈ cylinderDomain r}), circleNorm ξ s ≤ B) ∧
      (∀ s ∈ interior ({s : ℝ | !₂[0,s] ∈ cylinderDomain r}), deriv (deriv (fun s : ℝ => (circleNorm ξ s)^2)) s = (2 * (∫ t : ℝ, ‖fderiv ℝ ξ !₂[t,s] (planeDir 1)‖^2 ∂orbitMeasure) +
        2 * (∫ t : ℝ, ⟪ξ !₂[t,s], fderiv ℝ (fun x : PlaneCoord =>
          fderiv ℝ ξ x (planeDir 1)) !₂[t,s] (planeDir 1)⟫ ∂orbitMeasure))) :=
  cylinderEnergyRegularity r hr ε hε ξ hξ
end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay
