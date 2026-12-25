import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Frame.Local.Basic

noncomputable section
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN MeasureTheory
open scoped Manifold ContDiff ENNReal Topology
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Frame
theorem verify_PR_ANALYSIS_EL2_FLA_TUBE_FRAME_LOCAL :
  ∀ (T : FloerTarget) (γ : FloerTime → T.M),
      ContMDiff 𝓘(ℝ, ℝ) T.I ∞ (fun t : ℝ => γ (t : FloerTime)) →
      ∃ n : ℕ, Nonempty (OrientedLoopAtlas T γ n) := orientedLocalFrames
end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Frame
end
