import ImplicitAtlas.Specs.Full.XP.ProjectStatement
import ImplicitAtlas.Specs.Full.HA.HomotopyTensor
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.DiagramGluing.EZQuasiIso.Proof

open CategoryTheory
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.DR

namespace ImplicitAtlas.Full.XP

theorem verify_PR_HA_HOCOLIM_EZQISO :
    ∀ (R : Type) [CommRing R] (S T : Type) [PartialOrder S] [Fintype S] [PartialOrder T] [Fintype T],
      EZQuasiIsoStatement R S T :=
  diagram_ez_quasiiso_proved

end ImplicitAtlas.Full.XP
