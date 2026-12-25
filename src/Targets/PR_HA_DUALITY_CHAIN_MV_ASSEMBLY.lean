import ImplicitAtlas.Specs.Full.HA.RelativeDuality
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.RelativeDuality.ChainAxioms.MVAssembly.Proof

open CategoryTheory CategoryTheory.Limits
open ImplicitAtlas.Full.HA

namespace ImplicitAtlas.Full.XP

theorem verify_pr_ha_duality_chain_mv_assembly : ∀ (R : Type) [CommRing R] (m : ℤ) (X : Type) [TopologicalSpace X],
    SupportClosedMayerVietoris R m X :=
  chain_closed_mv

end ImplicitAtlas.Full.XP
