import ImplicitAtlas.Specs.Full.XP.ProjectStatement
import ImplicitAtlas.Impl.Full.AN.TerminalAnalysis.SimplexBoundaryLaws
import ImplicitAtlas.Impl.Full.AN.TerminalAnalysis.SimplexOrientationLines

open ImplicitAtlas.Full.AN

namespace ImplicitAtlas.Full.XP

theorem verify_PRB04 : (∀ (n : ℕ) (k : Fin (n + 1)), ∃ β, ConcatenationLaw n k β) ∧ (∀ (n : ℕ) (k : {j : Fin (n + 1) // 0 < j.val ∧ j.val < n}), ∃ δ, DeletionLaw n k δ) :=
  ImplicitAtlas.Full.AN.Impl.TerminalAnalysis.simplexBoundaryLaws

end ImplicitAtlas.Full.XP
