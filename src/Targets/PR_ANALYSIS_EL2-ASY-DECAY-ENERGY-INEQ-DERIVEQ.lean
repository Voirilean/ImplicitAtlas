import ImplicitAtlas.Specs.Full.EL.AsymptoticAnalysis
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.Energy.Inequality.DerivedEquation
noncomputable section
open MeasureTheory ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open scoped ContDiff Manifold RealInnerProductSpace
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.EnergyIneq
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.EnergyIneq
theorem verify_PR_ANALYSIS_EL2_ASY_DECAY_ENERGY_INEQ_DERIVEQ {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (L K : ℝ → V →L[ℝ] V) (B : ℝ × V → V →L[ℝ] V) (Q : ℝ × V → V)
    (r₀ : ℝ) (hr₀ : 0 < r₀)
    (hBQ : ContDiffOn ℝ ∞ B {p : ℝ × V | ‖p.2‖ < r₀} ∧
      ContDiffOn ℝ ∞ Q {p : ℝ × V | ‖p.2‖ < r₀})
    (r : CylinderRegion) (ξ : PlaneCoord → V) (ε : ℝ) (hε : ε ≤ r₀)
    (hξ : ContDiffOn ℝ ∞ ξ (interior (cylinderDomain r)))
    (hsmall : ∀ x ∈ cylinderDomain r, ‖ξ x‖ < ε)
    (hpde : ∀ x ∈ interior (cylinderDomain r),
      fderiv ℝ ξ x (planeDir 1) + L (x 0) (fderiv ℝ ξ x (planeDir 0)) + K (x 0) (ξ x) +
        B (x 0, ξ x) (fderiv ℝ ξ x (planeDir 0)) + Q (x 0, ξ x) = 0)
    (x : PlaneCoord) (hx : x ∈ interior (cylinderDomain r)) :
    fderiv ℝ (fun y => fderiv ℝ ξ y (planeDir 1)) x (planeDir 1) +
      L (x 0) (fderiv ℝ (fun y => fderiv ℝ ξ y (planeDir 0)) x (planeDir 1)) +
      K (x 0) (fderiv ℝ ξ x (planeDir 1)) +
      (fderiv ℝ B (x 0, ξ x) (0, fderiv ℝ ξ x (planeDir 1))) (fderiv ℝ ξ x (planeDir 0)) +
      B (x 0, ξ x) (fderiv ℝ (fun y => fderiv ℝ ξ y (planeDir 0)) x (planeDir 1)) +
      fderiv ℝ Q (x 0, ξ x) (0, fderiv ℝ ξ x (planeDir 1)) = 0 :=
  derivedEquation L K B Q r₀ hr₀ hBQ r ξ ε hε hξ hsmall hpde x hx
end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.EnergyIneq