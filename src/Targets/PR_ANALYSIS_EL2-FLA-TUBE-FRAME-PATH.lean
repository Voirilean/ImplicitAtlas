import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Frame.Path.Basic

noncomputable section
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN MeasureTheory
open scoped Manifold ContDiff ENNReal Topology
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Frame
theorem verify_PR_ANALYSIS_EL2_FLA_TUBE_FRAME_PATH :
  ∀ (n : ℕ) (e : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)),
      0 < LinearMap.det e.toLinearEquiv.toLinearMap →
      ∃ Q : ℝ → (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ),
        ContDiff ℝ ∞ (fun z : ℝ × (Fin n → ℝ) => Q z.1 z.2) ∧
        (∀ t : ℝ, t ≤ 0 → Q t = ContinuousLinearEquiv.refl ℝ (Fin n → ℝ)) ∧
        (∀ t : ℝ, 1 ≤ t → Q t = e) ∧
        (∀ t : ℝ, 0 < LinearMap.det (Q t).toLinearEquiv.toLinearMap) := smoothPositivePath
end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Frame
end
