import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.VA.EquivariantDeformation
import ImplicitAtlas.Specs.Full.VA.CellStrata
import ImplicitAtlas.Specs.Full.VA.VirtualPresheaves
import ImplicitAtlas.Specs.Full.VA.OrientedComparison
import ImplicitAtlas.Specs.Full.VA.VirtualFunctional
import ImplicitAtlas.Specs.Full.VA.VirtualTotal
import ImplicitAtlas.Specs.Full.VA.StratumTotal
import ImplicitAtlas.Specs.Full.VA.VirtualScalars
import ImplicitAtlas.Specs.Full.VA.AtlasProductCore

/-!
# `VirtualCycle` — the acceptance statement of Pardon §§4–6 for implicit atlases (card VA08B)

Pardon, *Implicit atlases and integral virtual fundamental classes* (arXiv:1309.2370v6),
Sections 4–6 (pp. 33–51): the row `VA.VirtualCycle` of `docs/shared/notes/pardon-full-scope.md`.
This is the sink statement of the VA group (`VA08B`); every conjunct quantifies the *raw*
mathematical inputs (compact Hausdorff space, finite implicit atlas, coefficient ring with the
unit hypothesis `GA.UnitsAt` "the group orders are units", orientation system, stratification,
stratified atlas, a pair of atlases) and asserts a conclusion of §§4–6 that is still to be
proved.  Nothing is assumed: the hypotheses occurring inside a conjunct (`GA.LocallyOrientable`,
`GA.CompatibleIdentification`, `IsRelativeOrientationIdentification`, …) are the hypotheses of
the quoted statement of Pardon, and every datum that the paper constructs (the product atlas,
the cone identification, the exterior product, the comparison under the associativity
homeomorphism) is quantified existentially, on the conclusion side.

The conjuncts, in order (source card in brackets):

1. §4.1–4.2, Def. 4.2.6–7 [VA03]: `VirtualTotalStatement` — `VirtualFreeStatement`,
   `VirtualBaseChangeStatement`, `EnlargementPushStatement`, `EnlargementFundamentalStatement`.
2. §4.2, Def. 4.2.1 [VA01]: `DeformationManifoldStatement`, `BoundaryTameEmbeddingStatement`
   and the extension map (4.2.1) for every atlas extension (`ExtensionMapStatement`).  The
   manifold and boundary-tame-embedding clauses are guarded by the nonnegativity hypothesis
   `0 ≤ d + dim E_𝒜 + #I`; without it the empty atlas of virtual dimension `-1` refutes the
   conclusion (see `docs/shared/notes/XT3_VIRTUAL_CYCLE-refutation/Refute.lean`).
3. §4.2, Def. 4.2.1, compatibility with the PhaseOne deformation spaces [VA01]:
   `TrivialCompatStatement`.
4. §4.3, Lemmas 4.3.1–4.3.2 and Prop. 4.3.3 [VA04]: `pureComparison`, `SliceQuasiIsoStatement`,
   `PartialPurityStatement`, `PartialZerothStatement` (every orientation system),
   `OrientedComparisonStatement` (the bundle: existence and uniqueness of the identifications,
   the gluing of the partial complexes, `relativeIdentification`, `absoluteIdentification`).
5. §4.3, Thm 4.3.4 [VA04]: the cone identification exists (`Nonempty (VirtualCone A R h)`) and
   the boundary long exact sequence `VirtualLongExactStatement` holds for every cone datum.
6. §4.4, Prop. 4.4.2 [VA04]: `PairSequenceStatement` for every orientation system on `X` and on
   `∂X` and every pair of compatible identifications.
7. §5.1–5.2, Def. 5.1.1, Lemmas 5.2.1, 5.2.2, 5.2.6 and (5.1.2) [VA05]: `functionalExistence`,
   `SubatlasInvarianceStatement`, `ShrinkInvarianceStatement`, `IdentificationChangeStatement`,
   `RegularFundamentalStatement`, `EnlargementComparisonStatement`.
8. §5.2, Lemmas 5.2.4–5.2.5 and Remark 5.2.7 [VA05]: `BoundaryClassStatement`,
   `BoundaryPushZeroStatement`, `CobordismStatement`.
9. §5.2, Lemma 5.2.3 and the pushforward correspondence along closed embeddings [VA05]:
   `DisjointUnionStatement`, `PushCorrespondenceStatement`.
10. §6.1, Def. 6.1.1–6.1.2 and Lemma 6.1.5 (ii)–(v) [VA06]: `CellLikeBoundaryStatement`,
    `CellLikeRestrictClosedStatement`, `CellLikeLocalPropertiesStatement`; Def. 6.1.6:
    `BoundaryStratifiedRestrictionStatement`, `ClosedStratumRestrictionStatement`.
11. §6.2, Def. 6.2.2 and Prop. 6.2.3 [VA07]: `CoboundaryAnticommute` (p. 49: `d² = 0` by
    Lemma 6.1.5 and the compatibility of the coboundary maps with the geometric boundary maps),
    `StratumSquareZeroStatement`, `StratumQuasiIsoStatement`, `StratumOrientationSquareStatement`,
    `StratumSupportStatement` for every `ClosedStratumValid`, coefficient ring, unit hypothesis
    and trivialization `StratumFrames` of the top strata (the cancellation hypothesis
    `InteriorFacesCancel` sits inside the statements).
12. §6.3, Def. 6.3.1–6.3.2 [VA08A]: the product atlas `A ⊔ B` with its deformation spaces, and a
    relative exterior product (6.3.1)–(6.3.3) which is induced through Def. A.7.5
    (`RelativeExteriorProductInducedStatement`) and induces the map of sheaves of (6.3.3)
    (`RelativeExteriorProductSheafStatement`).
13. §6.3, Def. 6.3.2 ("(6.3.1) is associative") [VA08A]:
    `RelativeExteriorProductAssocStatement` for the three-fold products, through a comparison
    `w` under `Homeomorph.prodAssoc`.
14. §6.3, Def. 6.3.1 (products of stratifications and of Koszul orientation data)
    [VA08A]: `ProductStratificationStatement` and `ProductOrientationStatement` (two
    separate universal conjuncts).
15. §6.3, Def. 6.3.1 (product of stratified implicit atlases) [VA08A]:
    `ProductStratifiedAtlasStatement`.

The decomposition into single statements is provided in
`ImplicitAtlas.Impl.Full.VA.VirtualCycleStatement.Projections`.
-/

noncomputable section
namespace ImplicitAtlas.Full.VA

open CategoryTheory
open StratumTotal

/-- The virtual fundamental cycle theorem for implicit atlases (Pardon §§4–6), stated over the
raw inputs: see the module documentation for the list of conjuncts and their sources.  Each
conjunct is a pending conclusion of the indicated section; nothing is assumed. -/
def VirtualCycle : Prop :=
  (-- §4.1–4.2, Def. 4.2.6–7 (VA03): freeness of the twisted invariants, base change,
   -- the obstruction pushforward under enlargement and the fundamental class of the
   -- obstruction vector spaces
   ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {ι : Type} [DecidableEq ι]
     [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R),
     VirtualTotalStatement (A := A) (R := R) (h := h))
  ∧ (-- §4.2, Def. 4.2.1 (VA01): the equivariant deformation spaces are manifolds with
     -- boundary, with boundary-tame embeddings (guarded by nonnegative dimension
     -- `d + dim E_𝒜 + #I ≥ 0`), and the extension maps (4.2.1) exist for every
     -- extension `𝒜 ⊆ 𝒜′` of the atlas on the same space
     ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {ι : Type} [DecidableEq ι]
       [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d),
       (∀ I J : Finset ι,
         0 ≤ d + (GA.dimE A.lab Finset.univ : ℤ) + (I.card : ℤ) →
           DeformationManifoldStatement (A := A) I J) ∧
       (∀ I J : Finset ι,
         0 ≤ d + (GA.dimE A.lab Finset.univ : ℤ) + (I.card : ℤ) →
           BoundaryTameEmbeddingStatement (A := A) I J) ∧
       (∀ {ι' : Type} [DecidableEq ι'] [Fintype ι'] {d' : ℤ} (A' : GA.Atlas X ι' d')
           (f : ι ↪ ι') (I I' J' J : Finset ι), ∀ hI : I ⊆ I', ∀ hI' : I' ⊆ J', ∀ hJ : J' ⊆ J,
           ∀ K : KSet X,
           ExtensionMapStatement (A := A) (I := I) (J := J) (A' := A') (f := f) (I' := I')
             (J' := J') (hI := hI) (hI' := hI') (hJ := hJ) (K := K)))
  ∧ (-- §4.2, Def. 4.2.1 (VA01): compatibility with the PhaseOne deformation spaces over the
     -- trivial-group atlas
     ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {ι : Type} [DecidableEq ι]
       [Fintype ι] {d : ℤ} (B : ImplicitAtlas.Atlas X ι d),
       TrivialCompatStatement B)
  ∧ (-- §4.3, Lemmas 4.3.1–4.3.2 and Prop. 4.3.3 (VA04): purity of the partial and total
     -- virtual complexes, the comparison (A.5.1), the slice models, the zeroth partial
     -- complexes, and the bundle of identifications with the orientation complexes
     ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {ι : Type} [DecidableEq ι]
       [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R),
       pureComparison (A := A) (R := R) (h := h) ∧
       SliceQuasiIsoStatement (A := A) (R := R) ∧
       PartialPurityStatement (A := A) (R := R) ∧
       (∀ O : GA.OrientationSystem X R, PartialZerothStatement (A := A) (R := R) (O := O)) ∧
       OrientedComparisonStatement (A := A) (R := R) (h := h))
  ∧ (-- §4.3, Thm 4.3.4 (VA04): the absolute virtual cochains are the cone of the boundary
     -- arrow (the identification is constructed, "homotopy colimits commute with cones"), and
     -- the boundary long exact sequence is exact for the cone identification
     ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {ι : Type} [DecidableEq ι]
       [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R),
       Nonempty (VirtualCone A R h) ∧
       ∀ φ : VirtualCone A R h, VirtualLongExactStatement (A := A) (R := R) (h := h) (φ := φ))
  ∧ (-- §4.4, Prop. 4.4.2 (VA04): the pair sequence for every orientation data on `X` and `∂X`
     ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {ι : Type} [DecidableEq ι]
       [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)
       (O : GA.OrientationSystem X R) (hb : GA.BoundaryRestrictionValid A)
       (Obd : GA.OrientationSystem ↥A.boundary R) (e : GA.OrientationIdentification A R O)
       (he : GA.CompatibleIdentification A R O e)
       (eb : GA.OrientationIdentification (GA.boundaryAtlas A hb) R Obd)
       (heb : GA.CompatibleIdentification (GA.boundaryAtlas A hb) R Obd eb),
       PairSequenceStatement (A := A) (R := R) (O := O) (hb := hb) (Obd := Obd) (e := e)
         (he := he) (eb := eb) (heb := heb) (h := h))
  ∧ (-- §5.1–5.2, Def. 5.1.1, Lemmas 5.2.1, 5.2.2, 5.2.6 and (5.1.2) (VA05): existence and
     -- uniqueness of the virtual fundamental class functional, its independence of the
     -- covering subatlas, of the charts and of the identification, the regular case and the
     -- comparison under enlargement
     ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {ι : Type} [DecidableEq ι]
       [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)
       (O : GA.OrientationSystem X R),
       functionalExistence (A := A) (R := R) (h := h) (O := O) ∧
       SubatlasInvarianceStatement (A := A) (R := R) (h := h) (O := O) ∧
       ShrinkInvarianceStatement (A := A) (R := R) (h := h) (O := O) ∧
       IdentificationChangeStatement (A := A) (R := R) (h := h) (O := O) ∧
       RegularFundamentalStatement (A := A) (R := R) (h := h) (O := O) ∧
       EnlargementComparisonStatement (A := A) (R := R) (h := h) (O := O))
  ∧ (-- §5.2, Lemmas 5.2.4–5.2.5 and Remark 5.2.7 (VA05): the boundary class, the vanishing of
     -- the pushforward of the boundary class, and the cobordism statement
     ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {ι : Type} [DecidableEq ι]
       [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)
       (O : GA.OrientationSystem X R) (hb : GA.BoundaryRestrictionValid A)
       (Obd : GA.OrientationSystem ↥A.boundary R) (e : GA.OrientationIdentification A R O)
       (he : GA.CompatibleIdentification A R O e)
       (eb : GA.OrientationIdentification (GA.boundaryAtlas A hb) R Obd)
       (heb : GA.CompatibleIdentification (GA.boundaryAtlas A hb) R Obd eb),
       BoundaryClassStatement (A := A) (R := R) (h := h) (O := O) (hb := hb) (Obd := Obd)
         (e := e) (he := he) (eb := eb) (heb := heb) ∧
       BoundaryPushZeroStatement (A := A) (R := R) (h := h) (O := O) (hb := hb) (Obd := Obd)
         (e := e) (he := he) (eb := eb) (heb := heb) ∧
       CobordismStatement (A := A) (R := R) (h := h) (O := O) (hb := hb) (Obd := Obd)
         (e := e) (he := he) (eb := eb) (heb := heb))
  ∧ (-- §5.2, Lemma 5.2.3 and the pushforward correspondence along closed embeddings (VA05)
     ∀ (R : Type) [CommRing R], DisjointUnionStatement (R := R) ∧ PushCorrespondenceStatement (R := R))
  ∧ (-- §6.1, Def. 6.1.1–6.1.2 and Lemma 6.1.5 (VA06): the induced stratifications of a
     -- cell-like stratification are cell-like and the local properties of cell-like
     -- stratifications hold …
     (∀ {M S : Type} [TopologicalSpace M] [PartialOrder S] (σ : Stratification M S) (n : ℤ),
         CellLikeBoundaryStatement σ n ∧ CellLikeLocalPropertiesStatement (σ := σ) (n := n) ∧
         ∀ s : S, CellLikeRestrictClosedStatement σ n s) ∧
     -- … and §6.1, Def. 6.1.6 (VA06): a stratified atlas restricts to its boundary and to
     -- every closed stratum, with the twisted orientation data
     ∀ {X S : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PartialOrder S] [Fintype S]
       {ι : Type} [DecidableEq ι] {d : ℤ} (SA : StratifiedAtlas X S ι d),
       StratifiedAtlas.BoundaryStratifiedRestrictionStatement (SA := SA) ∧
       ∀ s : S, StratifiedAtlas.ClosedStratumRestrictionStatement (SA := SA) s)
  ∧ (-- §6.2, Def. 6.2.2 and Prop. 6.2.3 (VA07): the coboundary maps anticommute, the
     -- stratified total complex is a complex, and (6.2.6) is a quasi-isomorphism compatible
     -- with the diagrams of sheaves of Prop. 4.3.3; the lower strata do not contribute on
     -- the open stratum
     ∀ {X S : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PartialOrder S] [Fintype S]
       {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (SA : StratifiedAtlas X S ι d),
       CoboundaryAnticommute (SA := SA) ∧
       ∀ (hv : ClosedStratumValid SA) (R : Type) [CommRing R] (h : GA.UnitsAt SA.atlas.lab R),
         StratumSquareZeroStatement (SA := SA) (hv := hv) (R := R) (h := h) ∧
         StratumSupportStatement (SA := SA) (hv := hv) (R := R) (h := h) ∧
         ∀ F : StratumFrames SA,
           StratumQuasiIsoStatement (SA := SA) (hv := hv) (R := R) (h := h) (F := F) ∧
           StratumOrientationSquareStatement (SA := SA) (hv := hv) (R := R) (h := h) (F := F))
  ∧ (-- §6.3, Def. 6.3.1–6.3.2 (VA08A): the product implicit atlas `A ⊔ B` on `X × Y`, its
     -- deformation spaces, and a relative exterior product (6.3.1)–(6.3.3) with all its
     -- compatibilities, induced through Def. A.7.5 and inducing the map of sheaves of (6.3.3)
     ∀ {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace Y]
       [CompactSpace Y] [T2Space Y] {ι κ : Type} [DecidableEq ι] [DecidableEq κ] {d e : ℤ}
       [Fintype ι] [Fintype κ] (A : GA.Atlas X ι d) (B : GA.Atlas Y κ e) (R : Type) [CommRing R]
       (hA : GA.UnitsAt A.lab R) (hB : GA.UnitsAt B.lab R),
       ∃ P : GA.Atlas (X × Y) (ι ⊕ κ) (d + e), ∃ hP : GA.UnitsAt P.lab R,
         ProductAtlasData A B P ∧ ProductDeformStatement A B P ∧
         ∃ T : RelativeExteriorProduct A B P hA hB hP,
           RelativeExteriorProductInducedStatement A B P hA hB hP T ∧
           RelativeExteriorProductSheafStatement A B P hA hB hP T)
  ∧ (-- §6.3, Def. 6.3.2 (VA08A): "(6.3.1) is associative" — for the three-fold product
     -- atlases, through a comparison `w` under the associativity homeomorphism
     ∀ {X Y Z : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace Y]
       [CompactSpace Y] [T2Space Y] [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
       {ι κ μ : Type} [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] [Fintype ι] [Fintype κ]
       [Fintype μ] {d e f : ℤ} (A : GA.Atlas X ι d) (B : GA.Atlas Y κ e) (C : GA.Atlas Z μ f)
       (R : Type) [CommRing R] (hA : GA.UnitsAt A.lab R) (hB : GA.UnitsAt B.lab R)
       (hC : GA.UnitsAt C.lab R) (P : GA.Atlas (X × Y) (ι ⊕ κ) (d + e))
       (S : GA.Atlas (Y × Z) (κ ⊕ μ) (e + f))
       (Q : GA.Atlas ((X × Y) × Z) ((ι ⊕ κ) ⊕ μ) ((d + e) + f))
       (Q' : GA.Atlas (X × (Y × Z)) (ι ⊕ (κ ⊕ μ)) (d + (e + f))),
       ProductAtlasData A B P → ProductAtlasData B C S → ProductAtlasData P C Q →
       ProductAtlasData A S Q' →
       ∀ (hP : GA.UnitsAt P.lab R) (hS : GA.UnitsAt S.lab R) (hQ : GA.UnitsAt Q.lab R)
         (hQ' : GA.UnitsAt Q'.lab R),
         ∃ (T₁ : RelativeExteriorProduct A B P hA hB hP)
           (T₂ : RelativeExteriorProduct P C Q hP hC hQ)
           (T₃ : RelativeExteriorProduct B C S hB hC hS)
           (T₄ : RelativeExteriorProduct A S Q' hA hS hQ')
           (w : ∀ (KL : KSet ((X × Y) × Z)) (KR : KSet (X × (Y × Z))),
             Homeomorph.prodAssoc X Y Z '' KL.val = KR.val → (
               (virtualRel Q' R hQ').obj KR ⟶ (virtualRel Q R hQ).obj KL)),
           RelativeExteriorProductAssocStatement A B C P S Q Q' hA hB hC hP hS hQ hQ' T₁ T₂ T₃ T₄ w)
  ∧ (-- §6.3, Def. 6.3.1 (VA08A): products of stratifications and of orientation data
     -- (the Koszul grading)
     (∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {S₁ S₂ : Type} [PartialOrder S₁]
         [PartialOrder S₂] (σ₁ : Stratification X S₁) (σ₂ : Stratification Y S₂),
         ProductStratificationStatement σ₁ σ₂) ∧
     (∀ {S₁ S₂ : Type} [PartialOrder S₁] [PartialOrder S₂] {dim₁ : S₁ → ℤ} {dim₂ : S₂ → ℤ}
         (O₁ : StratumOrientationData S₁ dim₁) (O₂ : StratumOrientationData S₂ dim₂),
         ProductOrientationStatement O₁ O₂))
  ∧ (-- §6.3, Def. 6.3.1 (VA08A): the product of two stratified implicit atlases
     ∀ {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace Y]
       [CompactSpace Y] [T2Space Y] {S₁ S₂ : Type} [PartialOrder S₁] [PartialOrder S₂]
       [Fintype S₁] [Fintype S₂] {ι κ : Type} [DecidableEq ι] [DecidableEq κ] {d e : ℤ}
       (SA : StratifiedAtlas X S₁ ι d) (SB : StratifiedAtlas Y S₂ κ e),
       ProductStratifiedAtlasStatement SA SB)

end ImplicitAtlas.Full.VA
end
