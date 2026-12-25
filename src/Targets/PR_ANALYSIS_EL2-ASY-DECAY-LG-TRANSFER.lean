import Mathlib
import ImplicitAtlas.Specs.Full.EL.AsymptoticAnalysis
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.LocalGraph.Transfer
noncomputable section
open MeasureTheory ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open scoped ContDiff Manifold RealInnerProductSpace Topology
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay
theorem verify_LG_TRANSFER {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Nontrivial V] {K : ℝ × V → V →L[ℝ] V} {R : ℝ × V → V}
    (G : GraphDiscModel K R) (δ : ℝ) (hδ : 0 < δ) :
    ∃ T : ℝ, 0 < T ∧ ∀ e : ℝ, 0 < e → ∃ ε : ℝ, 0 < ε ∧ ε ≤ δ ∧
    ∀ (r : CylinderRegion) (ξ : PlaneCoord → V),
      ContDiffOn ℝ ∞ ξ (interior (cylinderDomain r)) →
      (∀ x ∈ cylinderDomain r, ‖ξ x‖ < ε) →
      (∀ x ∈ interior (cylinderDomain r),
      fderiv ℝ ξ x (planeDir 1) +
        K (x 0, ξ x) (fderiv ℝ ξ x (planeDir 0)) + R (x 0, ξ x) = 0) →
      ∀ x ∈ cylinderDomain r, 1 ≤ r.distance x →
        let f := fun q : PlaneCoord => G.emb (ξ (x + q - localCentre))
        (∀ q ∈ localSquare, ‖f q‖ < e) ∧
        IsLocalDisc (G.j (x 0)) (G.u + f) ∧
        (∀ k : ℕ, ‖iteratedFDeriv ℝ k ξ x‖ ≤ T * ‖iteratedFDeriv ℝ k f localCentre‖) ∧
        Real.sqrt (∫ q in localSquare, ‖f q‖ ^ 2) ≤
          T * Real.sqrt (∫ q in localSquare, ‖ξ (x + q - localCentre)‖ ^ 2) :=
  graphDiscTransfer G δ hδ

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay
