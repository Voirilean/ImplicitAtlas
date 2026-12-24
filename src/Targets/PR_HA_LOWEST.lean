import ImplicitAtlas.Specs.Full.HA.HomotopyDescent
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.Descent.LowestSheaf.Proof

open CategoryTheory
open ImplicitAtlas.Full.HA

namespace ImplicitAtlas.Full.XP

theorem verify_pr_ha_lowest :
  ∀ {R X : Type} [CommRing R] [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X],
  ∀ (F : KComplex R X) (i : ℤ), DescentStatement.lowest F i :=
  lowest_proved

end ImplicitAtlas.Full.XP
