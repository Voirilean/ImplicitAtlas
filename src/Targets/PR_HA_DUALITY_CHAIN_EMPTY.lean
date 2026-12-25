import ImplicitAtlas.Specs.Full.HA.RelativeDuality
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.RelativeDuality.ChainAxioms.Empty.Proof

open CategoryTheory CategoryTheory.Limits
open ImplicitAtlas.Full.HA

namespace ImplicitAtlas.Full.XP

theorem verify_pr_ha_duality_chain_empty : ∀ (R : Type) [CommRing R] (m : ℤ) (X : Type) [TopologicalSpace X],
    SupportEmptyAcyclic R m X :=
  chain_empty_acyclic

end ImplicitAtlas.Full.XP
