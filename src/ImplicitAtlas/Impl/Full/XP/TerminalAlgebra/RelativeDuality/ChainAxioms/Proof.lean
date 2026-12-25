import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.RelativeDuality.ChainAxioms.Empty.Proof
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.RelativeDuality.ChainAxioms.MVAssembly.Proof
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.RelativeDuality.ChainAxioms.Filtered.Proof

/-!
# Pardon, Lemma A.6.3 · the supported singular chains form a homotopy `K`-sheaf

Assembly of the three parts (i) `chain_empty_acyclic`, (ii) `chain_closed_mv` and
(iii) `chain_filtered_qiso`.
-/

namespace ImplicitAtlas.Full.XP

open ImplicitAtlas.Full.HA

theorem chain_axioms_proved (R : Type) [CommRing R] (m : ℤ) (X : Type) [TopologicalSpace X] :
    SupportHomotopyKSheaf R m X :=
  ⟨chain_empty_acyclic R m X, chain_closed_mv R m X, chain_filtered_qiso R m X⟩

end ImplicitAtlas.Full.XP
