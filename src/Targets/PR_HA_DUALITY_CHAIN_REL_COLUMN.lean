import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.RelativeDuality.ChainAxioms.Column.Proof

open CategoryTheory CategoryTheory.Limits
open ImplicitAtlas.Full.HA

namespace ImplicitAtlas.Full.XP

theorem verify_pr_ha_duality_chain_rel_column : ∀ (R : Type) [CommRing R] (m : ℤ) (X : Type) [TopologicalSpace X] (W : Set X),
    Acyclic (relColumnSquare R m X W).tot :=
  rel_column_acyclic

end ImplicitAtlas.Full.XP
