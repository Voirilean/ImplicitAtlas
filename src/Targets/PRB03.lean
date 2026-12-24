import ImplicitAtlas.Specs.Full.XP.ProjectStatement
import ImplicitAtlas.Impl.Full.AN.TerminalAnalysis.SimplexOrientationLines

open ImplicitAtlas.Full.AN

namespace ImplicitAtlas.Full.XP

theorem verify_PRB03 : ∀ (n : ℕ), IsOrientationLine (simplexOrientation n) :=
  ImplicitAtlas.Full.AN.Impl.TerminalAnalysis.simplexOrientationLines

end ImplicitAtlas.Full.XP
