import Mathlib
import ImplicitAtlas.Specs.Full.HA.PureDiagramGluing

/-!
# Projections out of `HomologicalAlgebra` (Pardon, Appendix A.0–A.8)

`HomologicalAlgebra` is the right-nested conjunction of eleven open statements (see
`notes/HA08.tex`).  This file records the unfolding of `pureComparisonClaim` and the projections
of the conjuncts that downstream cards (§4, §6, A.9 and the expansion card XP03) consume
directly: the pure comparison of Proposition A.5.4, the homotopy-colimit and Eilenberg–Zilber
statements of A.7, and Lemmas A.8.1 and A.8.2.  No statement is proved here; each lemma only
extracts a conjunct of a given hypothesis `h : HomologicalAlgebra`.
-/

open CategoryTheory CategoryTheory.Limits

noncomputable section
namespace ImplicitAtlas.Full.HA

/-- Unfolding of `pureComparisonClaim`: for every pure `F`, the comparison map is a
quasi-isomorphism. -/
theorem pureComparisonClaim_iff (R : Type) [CommRing R] (X : Type) [TopologicalSpace X]
    [T2Space X] [CompactSpace X] :
    pureComparisonClaim R X ↔ ∀ F : KComplex R X, pureK F → comparison F := Iff.rfl

namespace HomologicalAlgebra

/-- Proposition A.5.4, (A.5.1), extracted from `HomologicalAlgebra`. -/
theorem pureComparison (h : HomologicalAlgebra) (R : Type) [CommRing R] (X : Type)
    [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    CompactCech.PureComparisonStatement R X :=
  (h.2.1 R X).1

/-- Proposition A.5.4, (A.5.2), extracted from `HomologicalAlgebra`. -/
theorem pureColumnsComparison (h : HomologicalAlgebra) (R : Type) [CommRing R] (X : Type)
    [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    CompactCech.PureColumnsComparisonStatement R X :=
  (h.2.1 R X).2.1

/-- Lemma A.7.3, extracted from `HomologicalAlgebra`. -/
theorem hocolimTerminal (h : HomologicalAlgebra) (R : Type) [CommRing R] (S : Type)
    [PartialOrder S] [Fintype S] : HocolimTerminalStatement R S :=
  (h.2.2.2.2.2.2.2.1 R S).1

/-- Lemma A.7.4, extracted from `HomologicalAlgebra`. -/
theorem hocolimQuasiIso (h : HomologicalAlgebra) (R : Type) [CommRing R] (S : Type)
    [PartialOrder S] [Fintype S] : HocolimQuasiIsoStatement R S :=
  (h.2.2.2.2.2.2.2.1 R S).2

/-- (A.7.2) is a chain map, extracted from `HomologicalAlgebra`. -/
theorem ezCommutes (h : HomologicalAlgebra) (R : Type) [CommRing R] (S T : Type)
    [PartialOrder S] [Fintype S] [PartialOrder T] [Fintype T] : EZCommutesStatement R S T :=
  (h.2.2.2.2.2.2.2.2.1 R S T).1

/-- Footnote 46: (A.7.2) is a quasi-isomorphism, extracted from `HomologicalAlgebra`. -/
theorem ezQuasiIso (h : HomologicalAlgebra) (R : Type) [CommRing R] (S T : Type)
    [PartialOrder S] [Fintype S] [PartialOrder T] [Fintype T] : EZQuasiIsoStatement R S T :=
  (h.2.2.2.2.2.2.2.2.1 R S T).2

/-- Lemma A.8.1, extracted from `HomologicalAlgebra`. -/
theorem hocolimHomotopyK (h : HomologicalAlgebra) (R : Type) [CommRing R] (X S : Type)
    [TopologicalSpace X] [PartialOrder S] [Fintype S] : HocolimHomotopyKStatement R X S :=
  h.2.2.2.2.2.2.2.2.2.1 R X S

/-- Lemma A.8.2, extracted from `HomologicalAlgebra`. -/
theorem pureGluing (h : HomologicalAlgebra) (R : Type) [CommRing R] (X ι : Type)
    [TopologicalSpace X] [T2Space X] [DecidableEq ι] [Fintype ι] : PureGluingStatement R X ι :=
  h.2.2.2.2.2.2.2.2.2.2 R X ι

end HomologicalAlgebra

end ImplicitAtlas.Full.HA
end
