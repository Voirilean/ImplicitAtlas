import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Exp.Deriv.Basic

open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN MeasureTheory
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Exp
open scoped Manifold ContDiff ENNReal Topology

theorem verify_PR_ANALYSIS_EL2_FLA_TUBE_EXP_DERIV :
    ∀ (T : FloerTarget) (p : FloerEnd T) (n : ℕ)
      (frame : ∀ t : FloerTime, (Fin n → ℝ) ≃L[ℝ] TangentSpace T.I (p.loop t)),
    ∀ (A : TubePath T p n frame) (B : TubeInverse A), ∀ t v,
      mfderiv T.I 𝓘(ℝ, Fin n → ℝ) (B.log t) (p.loop t) (frame t v) = v :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Exp.tubeLogDerivative
