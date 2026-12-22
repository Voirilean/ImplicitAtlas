import Mathlib
import ImplicitAtlas.Specs.Full.HA.PureDiagramGluing
import ImplicitAtlas.Specs.Full.VA.AtlasProduct

/-!
# XP01 · General comparison: from an atlas with groups to the virtual class functional

Pardon, *Implicit atlases and virtual fundamental classes* (arXiv:1309.2370v6),
§§4.1–4.4, 5.1.1 and A.5.4 (pp. 34–43, 124–125).

This file only **states** closed propositions; nothing here is assumed to hold.
Every component is a closed `Prop` (no free variables) whose quantifier shape is the
universal one of the paper, and `GeneralComparison` is their conjunction. The unfolding
laws (projections, and the derivation of the corresponding conjuncts of `VA.VirtualCycle`)
are in `ImplicitAtlas.Impl.Full.XP.GeneralComparison.Basic`.

* `pureComparisonAll` — Proposition A.5.4 (A.5.1), p. 124: for every commutative ring `R`
  and every compact Hausdorff space, every pure homotopy K-sheaf `F•` satisfies
  `H•F•(X) = Ȟ•(X; H⁰F•)`. Theorem 4.3.4 is proved from it (p. 39: "By Proposition A.5.4,
  this is a consequence of Proposition 4.3.3") and (4.0.1)–(4.0.2) "follow from
  Proposition A.5.4" (p. 34).
* `atlasAndLine` — for **every** implicit atlas (no finiteness, no condition on the groups):
  a finite covering subatlas exists (Definition 5.1.1, p. 41: "exists by compactness") and
  the virtual orientation sheaf exists over every ring in which the orders `#Γ_α` are
  invertible (Definitions 4.1.2–4.1.3, pp. 34–35).
* `absoluteAndRelative` — Theorem 4.3.4, p. 39, for finite atlases: the absolute and the
  relative virtual cohomology are calculated by the orientation sheaves (4.0.1)–(4.0.2), p. 34.
* `universalFunctional` — Definition 5.1.1 (5.1.1)–(5.1.4), p. 41: for every atlas, every
  ring with `#Γ_α` invertible, every orientation system and every compatible identification
  `e`, the virtual fundamental class functional exists and is unique; every finite covering
  subatlas gives the same functional ((5.1.2)–(5.1.3)).
-/

noncomputable section
namespace ImplicitAtlas.Full.XP

/-- Proposition A.5.4 (A.5.1), p. 124: `Ȟ•` of a pure homotopy K-sheaf, for an arbitrary
commutative coefficient ring `R` and an arbitrary compact Hausdorff space. -/
def pureComparisonAll : Prop :=
  ∀ (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X],
    HA.pureComparisonClaim R X

/-- Definition 5.1.1 (finite covering subatlas, "exists by compactness", p. 41) and
Definitions 4.1.2–4.1.3 (virtual orientation sheaf, pp. 34–35), for an arbitrary atlas. -/
def atlasAndLine : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (ι : Type) [DecidableEq ι] (d : ℤ) (A : GA.Atlas X ι d),
    GA.FiniteSubatlasExists A ∧ ∀ (R : Type) [CommRing R], GA.OrientationExists A R

/-- Theorem 4.3.4 (p. 39), absolute and relative, i.e. (4.0.1)–(4.0.2) (p. 34), for finite atlases. -/
def absoluteAndRelative : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (ι : Type) [DecidableEq ι] [Fintype ι]
    (d : ℤ) (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R),
    VA.pureComparison A R h

/-- Definition 5.1.1 (5.1.1)–(5.1.4), p. 41: once a compatible identification `e` is fixed,
every finite covering subatlas gives the same functional, which therefore exists and is unique. -/
def universalFunctional : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (ι : Type) [DecidableEq ι] (d : ℤ) (A : GA.Atlas X ι d)
    (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R) (O : GA.OrientationSystem X R),
    GA.LocallyOrientable A → ∀ e : GA.ChartIdentification A R O,
    GA.CompatibleIdentification A R O e → ∃! v, VA.IsVFCWith A R h O e v

/-- The closed statement of card XP01: the conjunction of the four universal statements
(Pardon A.5.4, 4.1.2–4.1.3, 5.1.1, 4.3.4). It is a premise for the sink card XP03, never an
assumption inside this card. -/
def GeneralComparison : Prop :=
  pureComparisonAll ∧ atlasAndLine ∧ absoluteAndRelative ∧ universalFunctional

end ImplicitAtlas.Full.XP
end
