import ImplicitAtlas.Specs.Full.EL.AsymptoticAnalysis
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.Energy.Inequality.Slice
noncomputable section
open MeasureTheory ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open scoped ContDiff Manifold RealInnerProductSpace
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.EnergyIneq
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.EnergyIneq
theorem verify_PR_ANALYSIS_EL2_ASY_DECAY_ENERGY_INEQ_SLICE {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (r : CylinderRegion) (ξ : PlaneCoord → V)
    (hξ : ContDiffOn ℝ ∞ ξ (interior (cylinderDomain r)))
    (hper : ∀ x ∈ cylinderDomain r, ξ (x + planeDir 0) = ξ x)
    {s : ℝ} (hs : s ∈ interior ({s : ℝ | !₂[0,s] ∈ cylinderDomain r})) :
    (ContDiff ℝ ∞ (fun t : ℝ => ξ !₂[t,s]) ∧ Function.Periodic (fun t : ℝ => ξ !₂[t,s]) 1 ∧
      ContDiff ℝ ∞ (fun t : ℝ => fderiv ℝ ξ !₂[t,s] (planeDir 1)) ∧
      Function.Periodic (fun t : ℝ => fderiv ℝ ξ !₂[t,s] (planeDir 1)) 1 ∧
      ContDiff ℝ ∞ (fun t : ℝ => fderiv ℝ ξ !₂[t,s] (planeDir 0)) ∧
      Function.Periodic (fun t : ℝ => fderiv ℝ ξ !₂[t,s] (planeDir 0)) 1) ∧
    (deriv (fun t : ℝ => ξ !₂[t,s]) = (fun t => fderiv ℝ ξ !₂[t,s] (planeDir 0)) ∧
      deriv (fun t : ℝ => fderiv ℝ ξ !₂[t,s] (planeDir 1)) =
        (fun t => fderiv ℝ (fun x => fderiv ℝ ξ x (planeDir 1)) !₂[t,s] (planeDir 0)) ∧
      (fun t => fderiv ℝ (fun x => fderiv ℝ ξ x (planeDir 0)) !₂[t,s] (planeDir 1)) =
        (fun t => fderiv ℝ (fun x => fderiv ℝ ξ x (planeDir 1)) !₂[t,s] (planeDir 0))) :=
  slice_smooth r ξ hξ hper hs
end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.EnergyIneq