import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.Descent.MVTotal.Proof
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.Descent.Purity.Proof

open CategoryTheory
open ImplicitAtlas.Full.HA

namespace ImplicitAtlas.Full.XP

theorem descent_proved :
  (∀ {R X : Type} [CommRing R] [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X],
      (∀ {F G : KComplex R X} (u : KArrow F G), DescentStatement.quasiIso u) ∧
      (∀ {F G : KComplex R X} (u : KArrow F G), DescentStatement.coneClosed u) ∧
      (∀ {F : KComplex R X} {n : ℕ} (P : KFiltration F n), DescentStatement.extension P) ∧
      (∀ (F : KComplex R X) (i : ℤ), DescentStatement.lowest F i) ∧
      (∀ F : KComplex R X, DescentStatement.filteredIntersection F) ∧
      (∀ (F : KComplex R X) (S : Set X) [LocallyCompactSpace S], DescentStatement.restriction F S) ∧
      (∀ F : KComplex R X, DescentStatement.strongVanishing F) ∧
      (∀ F : KComplex R X, DescentStatement.openClosed F)) := by
  intro R X _ _ _ _
  obtain ⟨hQuasi, hCone, hExtension⟩ := mv_proved (R := R) (X := X)
  obtain ⟨hFiltered, hRestriction⟩ := filtered_proved (R := R) (X := X)
  obtain ⟨hStrong, hCover⟩ := purity_proved (R := R) (X := X)
  exact ⟨fun u => hQuasi u, fun u => hCone u, fun P => hExtension P,
    lowest_proved, hFiltered, hRestriction, hStrong, hCover⟩

end ImplicitAtlas.Full.XP
