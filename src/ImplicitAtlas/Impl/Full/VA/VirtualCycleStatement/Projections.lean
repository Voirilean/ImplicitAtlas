import Mathlib
import ImplicitAtlas.Specs.Full.VA.VirtualCycleStatement

/-!
# Decomposition of `VirtualCycle` (card VA08B)

Projection lemmas of the sink statement `ImplicitAtlas.Full.VA.VirtualCycle` onto the single
statements of Pardon §§4–6 that it conjoins (see the module documentation of
`ImplicitAtlas.Specs.Full.VA.VirtualCycleStatement` for the list, the Pardon sources and the
quantified raw inputs).  Every lemma has the form `VirtualCycle.<name> (H : VirtualCycle) …`
and is proved by projecting the corresponding conjunct; the lemmas `orientedIdentification`,
`relativeIdentification`, `absoluteIdentification` additionally unpack the bundle
`OrientedComparisonStatement` (Prop. 4.3.3) under its hypothesis `GA.LocallyOrientable`.
Nothing is proved here: the content of §§4–6 is the pending conclusion carried by
`VirtualCycle`.
-/

noncomputable section
namespace ImplicitAtlas.Full.VA

open CategoryTheory
open StratumTotal


/-! ### Conjunct 1 — §4.1–4.2, Def. 4.2.6–7 (VA03) -/

/-- `VirtualTotalStatement`: freeness of the twisted invariants, base change, the obstruction
pushforward under enlargement, and the fundamental class of the obstruction vector spaces. -/
theorem VirtualCycle.virtualTotal(H : VirtualCycle) {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type) [CommRing R]
    (h : GA.UnitsAt A.lab R) : VirtualTotalStatement (A := A) (R := R) (h := h) :=
  H.1 A R h

/-- §4.1: the twisted invariants of the model representations are free. -/
theorem VirtualCycle.virtualFree(H : VirtualCycle) {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type) [CommRing R]
    (h : GA.UnitsAt A.lab R) : VirtualFreeStatement A R :=
  (H.1 A R h).1

/-- §4.1: base change of the twisted invariants. -/
theorem VirtualCycle.virtualBaseChange(H : VirtualCycle) {X : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type)
    [CommRing R] (h : GA.UnitsAt A.lab R) : VirtualBaseChangeStatement A R h :=
  (H.1 A R h).2.1

/-- §4.2, Def. 4.2.6: the obstruction pushforward is compatible with enlargement. -/
theorem VirtualCycle.enlargementPush(H : VirtualCycle) {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type) [CommRing R]
    (h : GA.UnitsAt A.lab R) (S : Set ι) [Fintype ↥S] (g : GA.RestrictionValid A S)
    (u : GA.UnitsAt (A.restrict S g).lab R) : EnlargementPushStatement A R S g h u :=
  (H.1 A R h).2.2.1 S g u

/-- §4.2, Def. 4.2.7: the fundamental class of the obstruction vector spaces of a restriction. -/
theorem VirtualCycle.enlargementFundamental(H : VirtualCycle) {X : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type)
    [CommRing R] (h : GA.UnitsAt A.lab R) (S : Set ι) [Fintype ↥S]
    (g : GA.RestrictionValid A S) : EnlargementFundamentalStatement R A.lab S :=
  (H.1 A R h).2.2.2 S g

/-! ### Conjuncts 2–3 — §4.2, Def. 4.2.1 (VA01) -/

/-- The equivariant deformation spaces are manifolds with boundary (guarded by the
nonnegativity hypothesis `0 ≤ d + dim E_𝒜 + #I`). -/
theorem VirtualCycle.deformationManifold(H : VirtualCycle) {X : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
    (I J : Finset ι)
    (hdim : 0 ≤ d + (GA.dimE A.lab Finset.univ : ℤ) + (I.card : ℤ)) :
    DeformationManifoldStatement (A := A) I J :=
  (H.2.1 A).1 I J hdim

/-- The embeddings of the boundary parts of the deformation spaces are boundary-tame
(guarded by the nonnegativity hypothesis `0 ≤ d + dim E_𝒜 + #I`). -/
theorem VirtualCycle.boundaryTameEmbedding(H : VirtualCycle) {X : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
    (I J : Finset ι)
    (hdim : 0 ≤ d + (GA.dimE A.lab Finset.univ : ℤ) + (I.card : ℤ)) :
    BoundaryTameEmbeddingStatement (A := A) I J :=
  (H.2.1 A).2.1 I J hdim

/-- The extension maps (4.2.1) for every extension `𝒜 ⊆ 𝒜′` of the atlas on the same space. -/
theorem VirtualCycle.extensionMap(H : VirtualCycle) {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
    {ι' : Type} [DecidableEq ι'] [Fintype ι'] {d' : ℤ} (A' : GA.Atlas X ι' d') (f : ι ↪ ι')
    (I I' J' J : Finset ι) (hI : I ⊆ I') (hI' : I' ⊆ J') (hJ : J' ⊆ J) (K : KSet X) :
    ExtensionMapStatement (A := A) (I := I) (J := J) (A' := A') (f := f) (I' := I') (J' := J')
      (hI := hI) (hI' := hI') (hJ := hJ) (K := K) :=
  (H.2.1 A).2.2 A' f I I' J' J hI hI' hJ K

/-- Compatibility of the equivariant deformation spaces with the PhaseOne deformation spaces
over the trivial-group atlas. -/
theorem VirtualCycle.trivialCompat(H : VirtualCycle) {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (B : ImplicitAtlas.Atlas X ι d) :
    TrivialCompatStatement B :=
  H.2.2.1 B

/-! ### Conjunct 4 — §4.3, Lemmas 4.3.1–4.3.2 and Prop. 4.3.3 (VA04) -/

/-- Lemma 4.3.2: the partial and total virtual complexes are pure, and the comparison maps
(A.5.1) are defined. -/
theorem VirtualCycle.pureComparison(H : VirtualCycle) {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type) [CommRing R]
    (h : GA.UnitsAt A.lab R) : pureComparison A R h :=
  (H.2.2.2.1 A R h).1

/-- Lemma 4.3.1: the slice models compute the twisted invariants. -/
theorem VirtualCycle.sliceQuasiIso(H : VirtualCycle) {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type) [CommRing R]
    (h : GA.UnitsAt A.lab R) : SliceQuasiIsoStatement A R :=
  (H.2.2.2.1 A R h).2.1

/-- Lemma 4.3.2: purity of the partial virtual complexes. -/
theorem VirtualCycle.partialPurity(H : VirtualCycle) {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type) [CommRing R]
    (h : GA.UnitsAt A.lab R) : PartialPurityStatement A R :=
  (H.2.2.2.1 A R h).2.2.1

/-- The zeroth partial complexes, for every orientation system. -/
theorem VirtualCycle.partialZeroth(H : VirtualCycle) {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type) [CommRing R]
    (h : GA.UnitsAt A.lab R) (O : GA.OrientationSystem X R) : PartialZerothStatement A R O :=
  (H.2.2.2.1 A R h).2.2.2.1 O

/-- Proposition 4.3.3: the bundle of identifications with the orientation complexes. -/
theorem VirtualCycle.orientedComparison(H : VirtualCycle) {X : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type)
    [CommRing R] (h : GA.UnitsAt A.lab R) : OrientedComparisonStatement A R h :=
  (H.2.2.2.1 A R h).2.2.2.2

/-- Proposition 4.3.3 for an orientation system with compatible frames: there are normal
product laws such that the zeroth partial complexes are computed, the partial complexes glue,
the identifications with the orientation complexes exist and are unique, and the comparison
isomorphisms of (A.5.1) exist in every degree. -/
theorem VirtualCycle.orientedIdentification(H : VirtualCycle) {X : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type)
    [CommRing R] (h : GA.UnitsAt A.lab R) (hA : GA.LocallyOrientable A)
    (O : GA.OrientationSystem X R) (e : GA.OrientationIdentification A R O)
    (he : GA.CompatibleIdentification A R O e) :
    ∃ u : GA.NormalProductLaws A R,
      PartialZerothStatement A R O ∧ NormalizedGluingStatement A R h O u e ∧
      AbsoluteGluingStatement A R h O u e ∧
      (∃! j, IsRelativeOrientationIdentification A R h O u e j) ∧
      (∃! j, IsAbsoluteOrientationIdentification A R h O u e j) ∧
      (∀ q : ℤ, (relativeIdentification A R h O q).Nonempty) ∧
      (∀ q : ℤ, (absoluteIdentification A R h O q).Nonempty) :=
  ((H.2.2.2.1 A R h).2.2.2.2 hA).2.2.2 O e he

/-- Proposition 4.3.3: the comparison `H^q_vir(X rel ∂) ≅ Ȟ^q(X; o_{X rel ∂})` of (A.5.1). -/
theorem VirtualCycle.relativeIdentification(H : VirtualCycle) {X : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type)
    [CommRing R] (h : GA.UnitsAt A.lab R) (hA : GA.LocallyOrientable A)
    (O : GA.OrientationSystem X R) (e : GA.OrientationIdentification A R O)
    (he : GA.CompatibleIdentification A R O e) (q : ℤ) :
    (relativeIdentification A R h O q).Nonempty :=
  ((((H.2.2.2.1 A R h).2.2.2.2 hA).2.2.2 O e he).choose_spec).2.2.2.2.2.1 q

/-- Proposition 4.3.3: the comparison `H^q_vir(X) ≅ Ȟ^q(X; o_X)` of (A.5.1). -/
theorem VirtualCycle.absoluteIdentification(H : VirtualCycle) {X : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type)
    [CommRing R] (h : GA.UnitsAt A.lab R) (hA : GA.LocallyOrientable A)
    (O : GA.OrientationSystem X R) (e : GA.OrientationIdentification A R O)
    (he : GA.CompatibleIdentification A R O e) (q : ℤ) :
    (absoluteIdentification A R h O q).Nonempty :=
  ((((H.2.2.2.1 A R h).2.2.2.2 hA).2.2.2 O e he).choose_spec).2.2.2.2.2.2 q

/-! ### Conjunct 5 — §4.3, Thm 4.3.4 (VA04) -/

/-- Thm 4.3.4: the absolute virtual cochains are the cone of the boundary arrow (the cone
identification is constructed). -/
theorem VirtualCycle.virtualCone(H : VirtualCycle) {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type) [CommRing R]
    (h : GA.UnitsAt A.lab R) : Nonempty (VirtualCone A R h) :=
  (H.2.2.2.2.1 A R h).1

/-- Thm 4.3.4: the boundary long exact sequence, for the cone identification. -/
theorem VirtualCycle.virtualLongExact(H : VirtualCycle) {X : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type)
    [CommRing R] (h : GA.UnitsAt A.lab R) (φ : VirtualCone A R h) :
    VirtualLongExactStatement (A := A) (R := R) (h := h) (φ := φ) :=
  (H.2.2.2.2.1 A R h).2 φ

/-! ### Conjunct 6 — §4.4, Prop. 4.4.2 (VA04) -/

/-- Proposition 4.4.2: the pair sequence. -/
theorem VirtualCycle.pairSequence(H : VirtualCycle) {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type) [CommRing R]
    (h : GA.UnitsAt A.lab R) (O : GA.OrientationSystem X R) (hb : GA.BoundaryRestrictionValid A)
    (Obd : GA.OrientationSystem ↥A.boundary R) (e : GA.OrientationIdentification A R O)
    (he : GA.CompatibleIdentification A R O e)
    (eb : GA.OrientationIdentification (GA.boundaryAtlas A hb) R Obd)
    (heb : GA.CompatibleIdentification (GA.boundaryAtlas A hb) R Obd eb) :
    PairSequenceStatement (A := A) (R := R) (O := O) (hb := hb) (Obd := Obd) (e := e)
      (he := he) (eb := eb) (heb := heb) (h := h) :=
  H.2.2.2.2.2.1 A R h O hb Obd e he eb heb

/-! ### Conjuncts 7–9 — §5.1–5.2, Def. 5.1.1 and Lemmas 5.2.1–5.2.6 (VA05) -/

/-- Def. 5.1.1 / Lemma 5.2.1: existence and uniqueness of the virtual fundamental class
functional. -/
theorem VirtualCycle.functionalExistence(H : VirtualCycle) {X : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type)
    [CommRing R] (h : GA.UnitsAt A.lab R) (O : GA.OrientationSystem X R) :
    functionalExistence (A := A) (R := R) (h := h) (O := O) :=
  (H.2.2.2.2.2.2.1 A R h O).1

/-- Lemma 5.2.2: independence of the covering subatlas. -/
theorem VirtualCycle.subatlasInvariance(H : VirtualCycle) {X : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type)
    [CommRing R] (h : GA.UnitsAt A.lab R) (O : GA.OrientationSystem X R) :
    SubatlasInvarianceStatement (A := A) (R := R) (h := h) (O := O) :=
  (H.2.2.2.2.2.2.1 A R h O).2.1

/-- Lemma 5.2.2: independence of the charts (shrinking). -/
theorem VirtualCycle.shrinkInvariance(H : VirtualCycle) {X : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type)
    [CommRing R] (h : GA.UnitsAt A.lab R) (O : GA.OrientationSystem X R) :
    ShrinkInvarianceStatement (A := A) (R := R) (h := h) (O := O) :=
  (H.2.2.2.2.2.2.1 A R h O).2.2.1

/-- Lemma 5.2.2: independence of the identification. -/
theorem VirtualCycle.identificationChange(H : VirtualCycle) {X : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type)
    [CommRing R] (h : GA.UnitsAt A.lab R) (O : GA.OrientationSystem X R) :
    IdentificationChangeStatement (A := A) (R := R) (h := h) (O := O) :=
  (H.2.2.2.2.2.2.1 A R h O).2.2.2.1

/-- The virtual fundamental class of a regular atlas is the usual fundamental class. -/
theorem VirtualCycle.regularFundamental(H : VirtualCycle) {X : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type)
    [CommRing R] (h : GA.UnitsAt A.lab R) (O : GA.OrientationSystem X R) :
    RegularFundamentalStatement (A := A) (R := R) (h := h) (O := O) :=
  (H.2.2.2.2.2.2.1 A R h O).2.2.2.2.1

/-- (5.1.2): the comparison under enlargement. -/
theorem VirtualCycle.enlargementComparison(H : VirtualCycle) {X : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type)
    [CommRing R] (h : GA.UnitsAt A.lab R) (O : GA.OrientationSystem X R) :
    EnlargementComparisonStatement (A := A) (R := R) (h := h) (O := O) :=
  (H.2.2.2.2.2.2.1 A R h O).2.2.2.2.2

/-- Lemma 5.2.4: the boundary class. -/
theorem VirtualCycle.boundaryClass(H : VirtualCycle) {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type) [CommRing R]
    (h : GA.UnitsAt A.lab R) (O : GA.OrientationSystem X R) (hb : GA.BoundaryRestrictionValid A)
    (Obd : GA.OrientationSystem ↥A.boundary R) (e : GA.OrientationIdentification A R O)
    (he : GA.CompatibleIdentification A R O e)
    (eb : GA.OrientationIdentification (GA.boundaryAtlas A hb) R Obd)
    (heb : GA.CompatibleIdentification (GA.boundaryAtlas A hb) R Obd eb) :
    BoundaryClassStatement (A := A) (R := R) (h := h) (O := O) (hb := hb) (Obd := Obd)
      (e := e) (he := he) (eb := eb) (heb := heb) :=
  (H.2.2.2.2.2.2.2.1 A R h O hb Obd e he eb heb).1

/-- Lemma 5.2.5: the pushforward of the boundary class vanishes. -/
theorem VirtualCycle.boundaryPushZero(H : VirtualCycle) {X : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type)
    [CommRing R] (h : GA.UnitsAt A.lab R) (O : GA.OrientationSystem X R)
    (hb : GA.BoundaryRestrictionValid A) (Obd : GA.OrientationSystem ↥A.boundary R)
    (e : GA.OrientationIdentification A R O) (he : GA.CompatibleIdentification A R O e)
    (eb : GA.OrientationIdentification (GA.boundaryAtlas A hb) R Obd)
    (heb : GA.CompatibleIdentification (GA.boundaryAtlas A hb) R Obd eb) :
    BoundaryPushZeroStatement (A := A) (R := R) (h := h) (O := O) (hb := hb) (Obd := Obd)
      (e := e) (he := he) (eb := eb) (heb := heb) :=
  (H.2.2.2.2.2.2.2.1 A R h O hb Obd e he eb heb).2.1

/-- Remark 5.2.7: the cobordism statement. -/
theorem VirtualCycle.cobordism(H : VirtualCycle) {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type) [CommRing R]
    (h : GA.UnitsAt A.lab R) (O : GA.OrientationSystem X R) (hb : GA.BoundaryRestrictionValid A)
    (Obd : GA.OrientationSystem ↥A.boundary R) (e : GA.OrientationIdentification A R O)
    (he : GA.CompatibleIdentification A R O e)
    (eb : GA.OrientationIdentification (GA.boundaryAtlas A hb) R Obd)
    (heb : GA.CompatibleIdentification (GA.boundaryAtlas A hb) R Obd eb) :
    CobordismStatement (A := A) (R := R) (h := h) (O := O) (hb := hb) (Obd := Obd)
      (e := e) (he := he) (eb := eb) (heb := heb) :=
  (H.2.2.2.2.2.2.2.1 A R h O hb Obd e he eb heb).2.2

/-- Lemma 5.2.3: the disjoint union statement. -/
theorem VirtualCycle.disjointUnion(H : VirtualCycle) (R : Type) [CommRing R] : DisjointUnionStatement R :=
  (H.2.2.2.2.2.2.2.2.1 R).1

/-- The pushforward correspondence along closed embeddings. -/
theorem VirtualCycle.pushCorrespondence(H : VirtualCycle) (R : Type) [CommRing R] :
    PushCorrespondenceStatement R :=
  (H.2.2.2.2.2.2.2.2.1 R).2

/-! ### Conjunct 10 — §6.1, Def. 6.1.1–6.1.2, 6.1.6 and Lemma 6.1.5 (VA06) -/

/-- Def. 6.1.1–6.1.2: the boundary stratification of a cell-like stratification is cell-like. -/
theorem VirtualCycle.cellLikeBoundary(H : VirtualCycle) {M S : Type} [TopologicalSpace M] [PartialOrder S]
    (σ : Stratification M S) (n : ℤ) : CellLikeBoundaryStatement σ n :=
  ((H.2.2.2.2.2.2.2.2.2.1).1 σ n).1

/-- Lemma 6.1.5 (ii)–(v): the local properties of cell-like stratifications. -/
theorem VirtualCycle.cellLikeLocalProperties(H : VirtualCycle) {M S : Type} [TopologicalSpace M] [PartialOrder S]
    (σ : Stratification M S) (n : ℤ) : CellLikeLocalPropertiesStatement (σ := σ) (n := n) :=
  ((H.2.2.2.2.2.2.2.2.2.1).1 σ n).2.1

/-- Def. 6.1.1: the restriction of a cell-like stratification to a closed stratum is
cell-like (of the dimension of the stratum). -/
theorem VirtualCycle.cellLikeRestrictClosed(H : VirtualCycle) {M S : Type} [TopologicalSpace M] [PartialOrder S]
    (σ : Stratification M S) (n : ℤ) (s : S) : CellLikeRestrictClosedStatement σ n s :=
  ((H.2.2.2.2.2.2.2.2.2.1).1 σ n).2.2 s

/-- Def. 6.1.6: a stratified implicit atlas restricts to its boundary. -/
theorem VirtualCycle.boundaryStratifiedRestriction(H : VirtualCycle) {X S : Type} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [PartialOrder S] [Fintype S] {ι : Type} [DecidableEq ι] {d : ℤ}
    (SA : StratifiedAtlas X S ι d) :
    StratifiedAtlas.BoundaryStratifiedRestrictionStatement (SA := SA) :=
  ((H.2.2.2.2.2.2.2.2.2.1).2 SA).1

/-- Def. 6.1.6: a stratified implicit atlas restricts to every closed stratum. -/
theorem VirtualCycle.closedStratumRestriction(H : VirtualCycle) {X S : Type} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [PartialOrder S] [Fintype S] {ι : Type} [DecidableEq ι] {d : ℤ}
    (SA : StratifiedAtlas X S ι d) (s : S) :
    StratifiedAtlas.ClosedStratumRestrictionStatement (SA := SA) s :=
  ((H.2.2.2.2.2.2.2.2.2.1).2 SA).2 s

/-! ### Conjunct 11 — §6.2, Def. 6.2.2 and Prop. 6.2.3 (VA07) -/

/-- p. 49: the coboundary maps of the stratified atlas anticommute (`d² = 0`). -/
theorem VirtualCycle.coboundaryAnticommute(H : VirtualCycle) {X S : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [PartialOrder S] [Fintype S] {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
    (SA : StratifiedAtlas X S ι d) : CoboundaryAnticommute SA :=
  (H.2.2.2.2.2.2.2.2.2.2.1 SA).1

/-- Def. 6.2.2: the stratified total complex is a complex. -/
theorem VirtualCycle.stratumSquareZero(H : VirtualCycle) {X S : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [PartialOrder S] [Fintype S] {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
    (SA : StratifiedAtlas X S ι d) (hv : ClosedStratumValid SA) (R : Type) [CommRing R]
    (h : GA.UnitsAt SA.atlas.lab R) : StratumSquareZeroStatement (SA := SA) (hv := hv) (R := R)
      (h := h) :=
  ((H.2.2.2.2.2.2.2.2.2.2.1 SA).2 hv R h).1

/-- The lower strata do not contribute to the virtual cochains on an open stratum. -/
theorem VirtualCycle.stratumSupport(H : VirtualCycle) {X S : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [PartialOrder S] [Fintype S] {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
    (SA : StratifiedAtlas X S ι d) (hv : ClosedStratumValid SA) (R : Type) [CommRing R]
    (h : GA.UnitsAt SA.atlas.lab R) : StratumSupportStatement (SA := SA) (hv := hv) (R := R)
      (h := h) :=
  ((H.2.2.2.2.2.2.2.2.2.2.1 SA).2 hv R h).2.1

/-- Proposition 6.2.3: (6.2.6) is a quasi-isomorphism. -/
theorem VirtualCycle.stratumQuasiIso(H : VirtualCycle) {X S : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [PartialOrder S] [Fintype S] {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
    (SA : StratifiedAtlas X S ι d) (hv : ClosedStratumValid SA) (R : Type) [CommRing R]
    (h : GA.UnitsAt SA.atlas.lab R) (F : StratumFrames SA) :
    StratumQuasiIsoStatement (SA := SA) (hv := hv) (R := R) (h := h) (F := F) :=
  (((H.2.2.2.2.2.2.2.2.2.2.1 SA).2 hv R h).2.2 F).1

/-- Proposition 6.2.3: the commutative diagram of sheaves of cohomology. -/
theorem VirtualCycle.stratumOrientationSquare(H : VirtualCycle) {X S : Type} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [PartialOrder S] [Fintype S] {ι : Type} [DecidableEq ι]
    [Fintype ι] {d : ℤ} (SA : StratifiedAtlas X S ι d) (hv : ClosedStratumValid SA) (R : Type)
    [CommRing R] (h : GA.UnitsAt SA.atlas.lab R) (F : StratumFrames SA) :
    StratumOrientationSquareStatement (SA := SA) (hv := hv) (R := R) (h := h) (F := F) :=
  (((H.2.2.2.2.2.2.2.2.2.2.1 SA).2 hv R h).2.2 F).2

/-! ### Conjunct 12 — §6.3, Def. 6.3.1–6.3.2 (VA08A): product atlas and exterior product -/

/-- Def. 6.3.1: the product implicit atlas `𝒜 ⊔ ℬ` on `X × Y` together with its deformation
spaces (for atlases with coefficients in which the group orders are units). -/
theorem VirtualCycle.productAtlasData(H : VirtualCycle) {X Y : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] {ι κ : Type} [DecidableEq ι]
    [DecidableEq κ] {d e : ℤ} [Fintype ι] [Fintype κ] (A : GA.Atlas X ι d) (B : GA.Atlas Y κ e)
    (R : Type) [CommRing R] (hA : GA.UnitsAt A.lab R) (hB : GA.UnitsAt B.lab R) :
    ∃ P : GA.Atlas (X × Y) (ι ⊕ κ) (d + e), ProductAtlasData A B P ∧
      ProductDeformStatement A B P :=
  let ⟨P, _, hD, hDef, _⟩ := H.2.2.2.2.2.2.2.2.2.2.2.1 A B R hA hB
  ⟨P, hD, hDef⟩

/-- Def. 6.3.1–6.3.2: a relative exterior product (6.3.1)–(6.3.3) on the product atlas,
induced through Def. A.7.5 and inducing the map of sheaves of (6.3.3). -/
theorem VirtualCycle.productExteriorProduct(H : VirtualCycle) {X Y : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] {ι κ : Type} [DecidableEq ι]
    [DecidableEq κ] {d e : ℤ} [Fintype ι] [Fintype κ] (A : GA.Atlas X ι d) (B : GA.Atlas Y κ e)
    (R : Type) [CommRing R] (hA : GA.UnitsAt A.lab R) (hB : GA.UnitsAt B.lab R) :
    ∃ P : GA.Atlas (X × Y) (ι ⊕ κ) (d + e), ∃ hP : GA.UnitsAt P.lab R,
      ProductAtlasData A B P ∧ ProductDeformStatement A B P ∧
      ∃ T : RelativeExteriorProduct A B P hA hB hP,
        RelativeExteriorProductInducedStatement A B P hA hB hP T ∧
        RelativeExteriorProductSheafStatement A B P hA hB hP T :=
  H.2.2.2.2.2.2.2.2.2.2.2.1 A B R hA hB

/-! ### Conjunct 13 — §6.3, Def. 6.3.2 (VA08A): associativity -/

/-- "(6.3.1) is associative": for the three-fold product atlases there are exterior products
and a comparison `w` under `Homeomorph.prodAssoc` making the associativity diagram commute. -/
theorem VirtualCycle.exteriorProductAssoc(H : VirtualCycle) {X Y Z : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [TopologicalSpace Z]
    [CompactSpace Z] [T2Space Z] {ι κ μ : Type} [DecidableEq ι] [DecidableEq κ] [DecidableEq μ]
    [Fintype ι] [Fintype κ] [Fintype μ] {d e f : ℤ} (A : GA.Atlas X ι d) (B : GA.Atlas Y κ e)
    (C : GA.Atlas Z μ f) (R : Type) [CommRing R] (hA : GA.UnitsAt A.lab R)
    (hB : GA.UnitsAt B.lab R) (hC : GA.UnitsAt C.lab R) (P : GA.Atlas (X × Y) (ι ⊕ κ) (d + e))
    (S : GA.Atlas (Y × Z) (κ ⊕ μ) (e + f))
    (Q : GA.Atlas ((X × Y) × Z) ((ι ⊕ κ) ⊕ μ) ((d + e) + f))
    (Q' : GA.Atlas (X × (Y × Z)) (ι ⊕ (κ ⊕ μ)) (d + (e + f)))
    (hABP : ProductAtlasData A B P) (hBCS : ProductAtlasData B C S)
    (hPCQ : ProductAtlasData P C Q) (hASQ : ProductAtlasData A S Q')
    (hP : GA.UnitsAt P.lab R) (hS : GA.UnitsAt S.lab R) (hQ : GA.UnitsAt Q.lab R)
    (hQ' : GA.UnitsAt Q'.lab R) :
    ∃ (T₁ : RelativeExteriorProduct A B P hA hB hP)
      (T₂ : RelativeExteriorProduct P C Q hP hC hQ)
      (T₃ : RelativeExteriorProduct B C S hB hC hS)
      (T₄ : RelativeExteriorProduct A S Q' hA hS hQ')
      (w : ∀ (KL : KSet ((X × Y) × Z)) (KR : KSet (X × (Y × Z))),
        Homeomorph.prodAssoc X Y Z '' KL.val = KR.val → (
          (virtualRel Q' R hQ').obj KR ⟶ (virtualRel Q R hQ).obj KL)),
      RelativeExteriorProductAssocStatement A B C P S Q Q' hA hB hC hP hS hQ hQ' T₁ T₂ T₃ T₄ w :=
  H.2.2.2.2.2.2.2.2.2.2.2.2.1 A B C R hA hB hC P S Q Q' hABP hBCS hPCQ hASQ hP hS hQ hQ'

/-! ### Conjuncts 14–15 — §6.3, Def. 6.3.1 (VA08A): products of stratifications -/

/-- Def. 6.3.1: the product of two stratifications is a stratification. -/
theorem VirtualCycle.productStratification(H : VirtualCycle) {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] {S₁ S₂ : Type} [PartialOrder S₁] [PartialOrder S₂]
    (σ₁ : Stratification X S₁) (σ₂ : Stratification Y S₂) :
    ProductStratificationStatement σ₁ σ₂ :=
  (H.2.2.2.2.2.2.2.2.2.2.2.2.2.1).1 σ₁ σ₂

/-- Def. 6.3.1: the Koszul product of two systems of orientation data (with its coboundary
laws). -/
theorem VirtualCycle.productOrientation(H : VirtualCycle) {S₁ S₂ : Type} [PartialOrder S₁] [PartialOrder S₂]
    {dim₁ : S₁ → ℤ} {dim₂ : S₂ → ℤ} (O₁ : StratumOrientationData S₁ dim₁)
    (O₂ : StratumOrientationData S₂ dim₂) : ProductOrientationStatement O₁ O₂ :=
  (H.2.2.2.2.2.2.2.2.2.2.2.2.2.1).2 O₁ O₂

/-- Def. 6.3.1: the product of two stratified implicit atlases. -/
theorem VirtualCycle.productStratifiedAtlas(H : VirtualCycle) {X Y : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] {S₁ S₂ : Type}
    [PartialOrder S₁] [PartialOrder S₂] [Fintype S₁] [Fintype S₂] {ι κ : Type} [DecidableEq ι]
    [DecidableEq κ] {d e : ℤ} (SA : StratifiedAtlas X S₁ ι d) (SB : StratifiedAtlas Y S₂ κ e) :
    ProductStratifiedAtlasStatement SA SB :=
  H.2.2.2.2.2.2.2.2.2.2.2.2.2.2 SA SB

end ImplicitAtlas.Full.VA
end
