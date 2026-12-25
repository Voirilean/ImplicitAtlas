import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Frame.Interval.Basic

noncomputable section
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN MeasureTheory
open scoped Manifold ContDiff ENNReal Topology
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Frame
theorem verify_PR_ANALYSIS_EL2_FLA_TUBE_FRAME_INTERVAL :
  ∀ (T : FloerTarget) (γ : FloerTime → T.M) (n : ℕ)
      (A : OrientedLoopAtlas T γ n), Nonempty (OrientedIntervalFrame A) := orientedIntervalFrame
end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Frame
end
