import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Exp.Basic

open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN MeasureTheory
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Exp
open scoped Manifold ContDiff ENNReal Topology

theorem verify_PR_ANALYSIS_EL2_FLA_TUBE_EXP_ASM :
    ∀ (T : FloerTarget) (p : FloerEnd T) (n : ℕ)
      (frame : ∀ t : FloerTime, (Fin n → ℝ) ≃L[ℝ] TangentSpace T.I (p.loop t)),
    SmoothFrame T p n frame → Nonempty (FloerTube p) :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Exp.floerTubeOfFrame
