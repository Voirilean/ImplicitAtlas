import Mathlib
import ImplicitAtlas.Specs.Full.EL.AsymptoticAnalysis
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.LocalGraph
noncomputable section
open MeasureTheory ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open scoped ContDiff Manifold RealInnerProductSpace Topology
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay
theorem verify_LG_ASSEMBLE {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Nontrivial V]
    (δ : ℝ) (hδ : 0 < δ) (K : ℝ × V → V →L[ℝ] V) (R : ℝ × V → V)
    (hc : ContDiffOn ℝ ∞ K {p : ℝ × V | ‖p.2‖ < δ} ∧
    ContDiffOn ℝ ∞ R {p : ℝ × V | ‖p.2‖ < δ} ∧
    (∀ t z, ‖z‖ < δ → K (t+1,z) = K (t,z)) ∧
    (∀ t z, ‖z‖ < δ → R (t+1,z) = R (t,z)) ∧
    (∀ t z, ‖z‖ < δ → ∀ v, K (t,z) (K (t,z) v) = -v) ∧
    (∀ t, R (t,0) = 0)) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ δ ∧ ∃ C : ℕ → ℝ, (∀ k, 0 < C k) ∧
    ∀ (r : CylinderRegion) (ξ : PlaneCoord → V),
      ContDiffOn ℝ ∞ ξ (interior (cylinderDomain r)) →
      (∀ x ∈ cylinderDomain r, ‖ξ x‖ < ε) →
      (∀ x ∈ interior (cylinderDomain r),
      fderiv ℝ ξ x (planeDir 1) +
        K (x 0, ξ x) (fderiv ℝ ξ x (planeDir 0)) + R (x 0, ξ x) = 0) →
      ∀ x ∈ cylinderDomain r, 1 ≤ r.distance x → ∀ k : ℕ,
      ‖iteratedFDeriv ℝ k ξ x‖ ≤
        C k * Real.sqrt (∫ q in localSquare, ‖ξ (x + q - localCentre)‖ ^ 2) :=
  graphLocalBound δ hδ K R hc

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay
