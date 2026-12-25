import ImplicitAtlas.Specs.Full.HA.PureDiagramGluing
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.RelativeDuality.ChainAxioms.Proof

open CategoryTheory CategoryTheory.Limits
open ImplicitAtlas.Full.HA

namespace ImplicitAtlas.Full.XP

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 300000 in
theorem verify_pr_ha_duality_chain_axioms : ∀ (R : Type) [CommRing R] (m : ℤ) (X : Type) [TopologicalSpace X],
    SupportHomotopyKSheaf R m X :=
  chain_axioms_proved

end ImplicitAtlas.Full.XP
