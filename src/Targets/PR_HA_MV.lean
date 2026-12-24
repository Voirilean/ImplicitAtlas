import ImplicitAtlas.Specs.Full.HA.HomotopyDescent
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.Descent.MVTotal.Proof

open CategoryTheory
open ImplicitAtlas.Full.HA

namespace ImplicitAtlas.Full.XP

theorem verify_pr_ha_mv :
  ∀ {R X : Type} [CommRing R] [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X],
  (∀ {F G : KComplex R X} (u : KArrow F G), DescentStatement.quasiIso u) ∧
  (∀ {F G : KComplex R X} (u : KArrow F G), DescentStatement.coneClosed u) ∧
  (∀ {F : KComplex R X} {n : ℕ} (P : KFiltration F n), DescentStatement.extension P) :=
  mv_proved

end ImplicitAtlas.Full.XP
