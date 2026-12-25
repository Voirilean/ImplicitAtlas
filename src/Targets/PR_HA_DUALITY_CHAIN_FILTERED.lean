import ImplicitAtlas.Specs.Full.HA.RelativeDuality
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.RelativeDuality.ChainAxioms.Filtered.Proof

open CategoryTheory CategoryTheory.Limits
open ImplicitAtlas.Full.HA

namespace ImplicitAtlas.Full.XP

theorem verify_pr_ha_duality_chain_filtered : ∀ (R : Type) [CommRing R] (m : ℤ) (X : Type) [TopologicalSpace X],
    SupportFilteredQuasiIso R m X :=
  chain_filtered_qiso

end ImplicitAtlas.Full.XP
