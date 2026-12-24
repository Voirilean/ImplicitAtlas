import ImplicitAtlas.Specs.Full.HA.HomotopyDescent
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.Descent.FilteredProof

open CategoryTheory
open ImplicitAtlas.Full.HA

namespace ImplicitAtlas.Full.XP

theorem verify_pr_ha_filter :
  ∀ {R X : Type} [CommRing R] [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X],
  (∀ F : KComplex R X, DescentStatement.filteredIntersection F) ∧
  (∀ (F : KComplex R X) (S : Set X) [LocallyCompactSpace S], DescentStatement.restriction F S) :=
  filtered_proved

end ImplicitAtlas.Full.XP
