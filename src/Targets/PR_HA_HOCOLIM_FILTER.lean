import ImplicitAtlas.Specs.Full.XP.ProjectStatement
import ImplicitAtlas.Specs.Full.HA.HomotopyTensor
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.DiagramGluing.Filtration.Proof

open CategoryTheory
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.DR

namespace ImplicitAtlas.Full.XP

theorem verify_PR_HA_HOCOLIM_FILTER :
    ∀ (R : Type) [CommRing R] (S : Type) [PartialOrder S] [Fintype S],
      HocolimTerminalStatement R S ∧ HocolimQuasiIsoStatement R S :=
  diagram_filtration_proved

end ImplicitAtlas.Full.XP
