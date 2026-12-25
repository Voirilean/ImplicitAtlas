import ImplicitAtlas.Specs.Full.DM.CousinDatum
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.Cousin.Nonlinear.Solve.Basic

open ImplicitAtlas.Full.DM

theorem verify_univ_cousin_solve :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      (m : ℕ) (D : CousinDatum E m), D.LinearSolvable → D.Solvable :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.cousin_solve
