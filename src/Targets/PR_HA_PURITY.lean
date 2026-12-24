import ImplicitAtlas.Specs.Full.HA.HomotopyDescent
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.Descent.Purity.Proof

open CategoryTheory
open ImplicitAtlas.Full.HA

namespace ImplicitAtlas.Full.XP

theorem verify_pr_ha_purity :
  ∀ {R X : Type} [CommRing R] [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X],
  (∀ F : KComplex R X, DescentStatement.strongVanishing F) ∧
  (∀ F : KComplex R X, DescentStatement.openClosed F) :=
  purity_proved

end ImplicitAtlas.Full.XP
