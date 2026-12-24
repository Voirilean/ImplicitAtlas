import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.GA.Labels
import ImplicitAtlas.Specs.Full.GA.QuotientFootprints
import ImplicitAtlas.Specs.Full.GA.Restriction
import ImplicitAtlas.Specs.Full.GA.OrientationExistence
import ImplicitAtlas.Specs.Full.GA.BoundaryRestriction

/-!
# Pardon 3.1.1, 3.2.3, 4.1.3, 4.4.2, 5.1.1, 5.2.1–5.2.3 and A.6.2: the geometry of implicit atlases

Card GA07 (SPEC sink of the GA group). The three names locked by `Targets/GA07.lean`
(`IsRelativeSection`, `IsOrientation`, `OrientationExists`) are the definitions of
`OrientationSystem.lean` (4.1.3), `OrientationDescent.lean` (4.1.3, card VO01) and
`OrientationExistence.lean` (4.1.3, card VO02). They are re-exported here unchanged; the
locked equivalences hold by `Iff.rfl`.

`AtlasGeometry` is the parameter-free transparent statement of all conclusions of §3 and §4.1
that are to be proved on the raw data of GA01–GA06, VO01 and VO02. Every quantifier ranges over
the original mathematical input (label systems, chart systems, footprints, atlases, coefficient
rings); the constructions and compatibility conclusions of the paper are on the conclusion side.
Nothing is added to the data of an atlas, and no smoothness hypothesis (charted-space structure
or `Atlas.SmoothStructure`) is used: the topological statements and the smooth conditions of
3.1.3 are kept apart.
-/

namespace ImplicitAtlas.Full.GA

/-! ### Pardon 3.1.1 (i)–(ii) and 4.0.1: finite covering groups and real obstruction representations -/

/-- The statements of card GA01 for every label system on an arbitrary index set, every pair of
finite index sets `I ⊆ J` and every coefficient ring: the product formula for the order of `Γ_I`
(`cardGamma`), invertibility of `|Γ_I|` (`unitsAtGamma`), the splitting `Γ_J ≅ Γ_I × Γ_{J ∖ I}`
(`gammaSplit`, `gammaExtendRes`), the equivariant splitting `E_J ≅ E_I × E_{J ∖ I}`
(`eRes_equivariant`, `eSplit`), the dimension formula and the direct sum decomposition of `E_I`
(`dimEDecomposition`, `EDirectSum`) and the coordinate model `E_a ≅ ℝ^{dim a}`
(`coordinateModel`). -/
def LabelsGeometry : Prop :=
  ∀ (ι : Type) (L : Labels.{0,0} ι) [DecidableEq ι] (I J : Finset ι) (h : I ⊆ J) (R : Type)
    [CommRing R] [FiniteDimensional ℝ (E L I)],
    cardGamma L I ∧ unitsAtGamma L I R ∧ gammaSplit L h ∧ gammaExtendRes L h ∧
      eRes_equivariant L h ∧ eSplit L h ∧ dimEDecomposition L I ∧ EDirectSum L I ∧
      ∀ a : ι, coordinateModel L a

/-! ### Pardon 3.1.1 (vi)–(vii): quotient footprints -/

/-- The statements of cards GA02–GA03 for every chart system on an arbitrary index set and every
compatible system of footprints: compatibility (`Compatible`) is an input axiom of
Def. 3.1.1 (i)–(iv) and Def. 3.2.1(i), not a consequence of raw footprint maps. The kernel of
`Γ_J → Γ_I` is `Γ_{J ∖ I}` (`GammaKernelEquiv`) and the footprint of `ψ_{IJ}` is the quotient of
the extra coordinates by the action of that kernel (`FootprintQuotientHomeo`). -/
def FootprintGeometry : Prop :=
  ∀ (ι : Type) (L : Labels.{0,0} ι) [DecidableEq ι] (C : Charts.{0,0,0} L) (P : Footprints C)
    (I J : Finset ι) (h : I ⊆ J),
    Compatible P → GammaKernelEquiv L h ∧ FootprintQuotientHomeo P h

/-! ### Pardon 3.2.3, 5.1.1 and 5.2.1–5.2.3: the boundary atlas, finite subatlases, restriction and shrinking -/

/-- The actual additional conditions to check when restricting an atlas to open chart data.
The reverse composition, identity, coordinate and boundary axioms, local projection and
kernel freeness are inherited from the original atlas. The six conditions below describe
the possibly missing compatibility, regularity and covering conditions on the restricted
data; no assumption of validity of the whole atlas or of VFC invariance is made. -/
structure ShrinkAdmissible {ι X : Type} [DecidableEq ι] [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {d : ℤ} {A : Atlas X ι d} (Sh : Shrinking A) : Prop where
  intermediate : ∀ I J K : Finset ι, I ⊆ J → J ⊆ K → ∀ z x,
    Foot Sh.transitions I K z x → ∃ y, Foot Sh.transitions J K z y ∧ Foot Sh.transitions I J y x
  foot_union : ∀ I J K : Finset ι, I ⊆ J → I ⊆ K →
    Sh.charts.foot I J ∩ Sh.charts.foot I K = Sh.charts.foot I (J ∪ K)
  foot_inverse : ∀ I J K : Finset ι, J ⊆ K → ∀ y x, Foot Sh.transitions I J y x →
    (x ∈ Sh.charts.foot I K ↔ y ∈ Sh.charts.foot J K)
  regular_open : ∀ I, IsOpen (Sh.charts.reg I)
  regular_lift : ∀ (I J : Finset ι), I ⊆ J → ∀ y x,
    Foot Sh.transitions I J y x → x ∈ Sh.charts.reg I → y ∈ Sh.charts.reg J
  covering : ∀ x : X, ∃ (I : Finset ι) (y : Sh.charts.space I),
    y ∈ Sh.charts.reg I ∧ Foot Sh.transitions ∅ I y (Sh.base x)

/-- For every atlas on an arbitrary index set: the boundary atlas of 3.2.3 is an implicit atlas of
dimension `d - 1` (`BoundaryRestrictionValid`); the atlas is covered by a finite subatlas
(`FiniteSubatlasExists`, 5.1.1) and finite subatlases are stable under union
(`FiniteSubatlasUnion`); the restriction to a subset `S` of the index set is an atlas iff `S` is
a subatlas (`RestrictionIffSubatlas`, 5.2.1); a raw shrinking satisfies the full atlas axioms
(`ShrinkValid`) precisely when the remaining checks `ShrinkAdmissible` hold. Lemma 5.2.2
assumes a valid shrinking and concerns VFC invariance, stated separately. -/
def RestrictionGeometry : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (d : ℤ) (A : Atlas X ι d),
    BoundaryRestrictionValid A ∧ FiniteSubatlasExists A ∧ FiniteSubatlasUnion A ∧
      (∀ S : Set ι, RestrictionIffSubatlas A S) ∧ ∀ Sh : Shrinking A, ShrinkValid Sh ↔ ShrinkAdmissible Sh

/-! ### Pardon 4.1.3 and A.6.2: existence and uniqueness of the virtual orientation sheaf -/

/-- For every atlas and every coefficient ring: the virtual orientation sheaf is unique up to a
unique isomorphism compatible with the chart identifications (`OrientationUniqueIsomorphism`); if
the orders of the covering groups are units in `R` and the atlas is locally orientable, the
virtual orientation sheaf exists (`OrientationExists`) and induces an orientation of the boundary
atlas (`BoundaryOrientationExists`). -/
def OrientationGeometry : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (d : ℤ) (A : Atlas X ι d) (R : Type) [CommRing R],
    OrientationUniqueIsomorphism A R ∧
      ∀ h : BoundaryRestrictionValid A, OrientationExists A R → BoundaryOrientationExists A R h

/-! ### Pardon 4.1.3, 4.4.2 and A.6.2: descent to the boundary and relative extension by zero -/

/-- For every pair of compatible orientations `O` on `X` and `Obd` on its boundary atlas, the
sheaf of relative sections of `O` (extension by zero of the interior restriction) and the stalk
sequence `0 → o_{∂X} → o_X → j_! j^* o_X → 0` are exact and agree with the chart orientations
(`RelativeBoundaryExact`, card VO02). -/
def RelativeOrientationGeometry : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (d : ℤ) (A : Atlas X ι d) (R : Type) [CommRing R] (h : BoundaryRestrictionValid A)
    (O : OrientationSystem X R) (Obd : OrientationSystem ↥A.boundary R)
    (e : OrientationIdentification A R O) (he : CompatibleIdentification A R O e)
    (eb : OrientationIdentification (boundaryAtlas A h) R Obd)
    (heb : CompatibleIdentification (boundaryAtlas A h) R Obd eb),
    RelativeBoundaryExact A h O Obd e he eb heb

/-! ### Pardon §3 and §4.1: the summary statement -/

/-- All conclusions of Pardon §3 and §4.1 on the geometry of implicit atlases: finite groups and
representations on arbitrary index sets, quotient footprints, the boundary atlas and its induced
orientation, finite subatlases, restriction and shrinking, local orientability and gluing of the
virtual orientation sheaf, and the relative extension by zero. Parameter-free and transparent;
each conjunct quantifies the original mathematical input and states the paper's conclusion. -/
def AtlasGeometry : Prop :=
  LabelsGeometry ∧ FootprintGeometry ∧ RestrictionGeometry ∧ OrientationGeometry ∧
    RelativeOrientationGeometry

end ImplicitAtlas.Full.GA


