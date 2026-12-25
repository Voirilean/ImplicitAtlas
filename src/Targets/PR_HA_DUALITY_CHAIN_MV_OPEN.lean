import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.RelativeDuality.ChainAxioms.MVOpen.Proof

open CategoryTheory CategoryTheory.Limits
open ImplicitAtlas.Full.HA

namespace ImplicitAtlas.Full.XP

theorem verify_pr_ha_duality_chain_mv_open : ∀ (R : Type) [CommRing R] (m : ℤ) (Y : Type) [TopologicalSpace Y] (U V : Set Y),
    IsOpen U → IsOpen V → Acyclic (openMVSquare R m Y U V).tot :=
  open_mv_acyclic

end ImplicitAtlas.Full.XP
