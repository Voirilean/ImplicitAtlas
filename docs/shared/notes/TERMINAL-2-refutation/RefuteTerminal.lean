import Mathlib
import ImplicitAtlas.Specs.Full.XP.ProjectStatement
import ImplicitAtlas.Specs.Full.HA.IntervalTotalization

/-!
# Refutation of the locked target of card `PR_HA_DR`

The locked target `ImplicitAtlas.Full.XP.verify_pr_ha_dr` asks for
`HA.HomologicalAlgebra ∧ DR.DerivedPairings ∧ pureComparisonAll`.
Its `HA.HomologicalAlgebra` conjunct contains (verbatim, in `Specs/Full/HA/PureDiagramGluing.lean`)
the A.8.1 statement

  `∀ (R : Type) [CommRing R] (X S : Type) [TopologicalSpace X] [PartialOrder S] [Fintype S],
      HocolimHomotopyKStatement R X S`

with **no** `[T2Space X] [LocallyCompactSpace X]` hypotheses.  Pardon's Convention A.0.1 says
that in Appendix A "space" means locally compact Hausdorff space, and the same spec file
already guards the A.2 descent statements with `[T2Space X] [LocallyCompactSpace X]`.

This file proves that the unguarded A.8.1 conjunct is false: take `R = ℤ`, `X = ℚ`, `S = Fin 0`
and the unique (empty) homotopy `K`-diagram.  `homKDiagram` holds vacuously, while
`totalKDiagram` is some `KComplex ℤ ℚ`; every `KComplex` on `ℚ` fails `compactContinuity`
at `K = {0}` because no compact subset of `ℚ` has `0` in its interior
(`Rat.interior_compact_eq_empty`).  Hence `HA.HomologicalAlgebra` is false, and so is the
whole locked target.

No forbidden placeholder or extra assumption is used in this file.
-/

open CategoryTheory
open ImplicitAtlas
open ImplicitAtlas.Full
open ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.XP

noncomputable section

namespace PRHADRRefute

/-- The unique homotopy `K`-diagram indexed by the empty poset `Fin 0`. -/
def emptyDiagram (R X : Type) [CommRing R] [TopologicalSpace X] : KDiagram R X (Fin 0) where
  obj a := Fin.elim0 a
  map {a} := Fin.elim0 a
  map_id _ {a} := Fin.elim0 a
  map_comp _ {a} := Fin.elim0 a

/-- Any diagram indexed by `Fin 0` vacuously satisfies `homKDiagram`. -/
theorem homKDiagram_emptyDiagram (R X : Type) [CommRing R] [TopologicalSpace X] :
    homKDiagram (emptyDiagram R X) :=
  fun a => Fin.elim0 a

/-- No compact subset of `ℚ` contains `0` in its interior (`Rat.interior_compact_eq_empty`). -/
theorem rat_zero_not_mem_interior_of_isCompact {L : Set ℚ} (hL : IsCompact L) :
    (0 : ℚ) ∉ interior L := by
  rw [Rat.interior_compact_eq_empty hL]
  simp

/-- Every `KComplex` on `ℚ` fails `compactContinuity` at `K = {0}` (already on the zero class). -/
theorem not_compactContinuity_rat {R : Type} [CommRing R] (F : KComplex R ℚ) :
    ¬ compactContinuity F := by
  intro hcont
  let K : KSet ℚ := ⟨{(0 : ℚ)}, isCompact_singleton⟩
  obtain ⟨L, hL, _, _, _⟩ := (hcont K 0).1 (0 : (F.obj K).homology 0)
  exact rat_zero_not_mem_interior_of_isCompact L.2 (hL (Set.mem_singleton (0 : ℚ)))

/-- The totalization of the empty diagram on `ℚ` fails `homK`. -/
theorem not_homK_totalKDiagram_empty_rat :
    ¬ homK (totalKDiagram (emptyDiagram ℤ ℚ)) :=
  fun h => not_compactContinuity_rat (totalKDiagram (emptyDiagram ℤ ℚ)) h.2.2

/-- The unguarded A.8.1 statement fails for `R = ℤ`, `X = ℚ`, `S = Fin 0`. -/
theorem not_hocolim : ¬ HocolimHomotopyKStatement ℤ ℚ (Fin 0) := by
  intro h
  exact not_homK_totalKDiagram_empty_rat
    (h (emptyDiagram ℤ ℚ) (homKDiagram_emptyDiagram ℤ ℚ))

/-- `HA.HomologicalAlgebra` (verbatim as in `Specs/Full/HA/PureDiagramGluing.lean`) is false,
because its A.8.1 conjunct is the unguarded `HocolimHomotopyKStatement` statement. -/
theorem not_homologicalAlgebra : ¬ HA.HomologicalAlgebra := by
  intro h
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  exact not_hocolim (h10 ℤ ℚ (Fin 0))

/-- `ImplicitAtlas.Full.XP.ProjectTheorem` (the 24-conjunct locked statement of
`src/Targets/TERMINAL-2.lean`, `verify_terminal`) is false: its conjunct
`HA.HomologicalAlgebra` is false. -/
theorem not_projectTheorem : ¬ ImplicitAtlas.Full.XP.ProjectTheorem := by
  intro h
  rcases h with ⟨_, _, _, _, _, _, _, _, _, hHA, _⟩
  exact not_homologicalAlgebra hHA

/-- The locked target `verify_terminal : ProjectTheorem` of `TERMINAL-2` is false. -/
theorem not_verify_terminal : ¬ ImplicitAtlas.Full.XP.ProjectTheorem :=
  not_projectTheorem

end PRHADRRefute
end

#print axioms PRHADRRefute.not_verify_terminal
