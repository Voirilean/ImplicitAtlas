import ImplicitAtlas.Specs.Full.XP.ProjectStatement
import ImplicitAtlas.Specs.Full.HA.HomotopyTensor
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.DiagramGluing.EZChain.Proof

open CategoryTheory
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.DR

namespace ImplicitAtlas.Full.XP

theorem verify_PR_HA_HOCOLIM_EZCHAIN :
    ∀ (R : Type) [CommRing R] (S T : Type) [PartialOrder S] [Fintype S] [PartialOrder T] [Fintype T],
      EZCommutesStatement R S T :=
  diagram_ez_commutes_proved

end ImplicitAtlas.Full.XP
