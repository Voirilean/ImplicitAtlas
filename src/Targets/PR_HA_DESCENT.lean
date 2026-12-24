import ImplicitAtlas.Specs.Full.XP.ProjectStatement
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.Descent.Proof

open CategoryTheory
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.DR

namespace ImplicitAtlas.Full.XP

theorem verify_pr_ha_descent :
  (∀ {R X : Type} [CommRing R] [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X],
      (∀ {F G : KComplex R X} (u : KArrow F G), DescentStatement.quasiIso u) ∧
      (∀ {F G : KComplex R X} (u : KArrow F G), DescentStatement.coneClosed u) ∧
      (∀ {F : KComplex R X} {n : ℕ} (P : KFiltration F n), DescentStatement.extension P) ∧
      (∀ (F : KComplex R X) (i : ℤ), DescentStatement.lowest F i) ∧
      (∀ F : KComplex R X, DescentStatement.filteredIntersection F) ∧
      (∀ (F : KComplex R X) (S : Set X) [LocallyCompactSpace S], DescentStatement.restriction F S) ∧
      (∀ F : KComplex R X, DescentStatement.strongVanishing F) ∧
      (∀ F : KComplex R X, DescentStatement.openClosed F)) :=
  descent_proved

end ImplicitAtlas.Full.XP
