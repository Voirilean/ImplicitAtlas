import ImplicitAtlas.Specs.Full.XP.ProjectStatement
import ImplicitAtlas.Impl.Full.DM.TerminalAnalysis.RigidificationExistence

open ImplicitAtlas.Full.DM

namespace ImplicitAtlas.Full.XP
open GW

theorem verify_PRC01 : ∀ (g n : ℕ) (C : MarkedCurve g n), Nonempty (Rigidification C) :=
  ImplicitAtlas.Full.DM.Impl.TerminalAnalysis.rigidificationExistence

end ImplicitAtlas.Full.XP
