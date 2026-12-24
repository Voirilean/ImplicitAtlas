import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.Descent.Restriction

open CategoryTheory
open ImplicitAtlas.Full.HA

namespace ImplicitAtlas.Full.XP

theorem filtered_proved :
  ∀ {R X : Type} [CommRing R] [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X],
  (∀ F : KComplex R X, DescentStatement.filteredIntersection F) ∧
  (∀ (F : KComplex R X) (S : Set X) [LocallyCompactSpace S], DescentStatement.restriction F S) :=
  ⟨filtered_intersection_proof,restriction_proof⟩

end ImplicitAtlas.Full.XP
