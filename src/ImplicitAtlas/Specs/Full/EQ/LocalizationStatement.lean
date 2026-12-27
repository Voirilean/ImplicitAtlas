import ImplicitAtlas.Specs.Full.EQ.MixedComplex
import ImplicitAtlas.Specs.Full.EQ.OrbitComparison
import ImplicitAtlas.Specs.Full.EQ.BorelDress
import ImplicitAtlas.Impl.Full.FA.NovikovNerve.Convolution
import ImplicitAtlas.Specs.Full.EQ.SimplexComparison
import ImplicitAtlas.Specs.Full.FA.ResolutionPinning
import ImplicitAtlas.Impl.Full.EQ.MFChainOps.Cycle
import ImplicitAtlas.Impl.Full.FA.AugmentedFlow.Reindex
import ImplicitAtlas.Impl.Full.EQ.MFChainOps.CellSteps
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.DiagramGluing.EZChain.Proof

/-! Pardon, arXiv:1309.2370v6, §8: closure of the circle-equivariant statements.
The five group statements are propositions, not assumptions of the construction. -/
noncomputable section
open CategoryTheory MonoidalCategory
open scoped Classical
namespace ImplicitAtlas.Full.EQ
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 2000000

/-- §8.1: the Gysin sequence of the Dress model, its compatibility, and Lemmas 8.1.2–4. -/
def CircleGysinStatement : Prop :=
  ES1Exists ∧ PrincipalImpliesSerre ∧ BorelProjectionPrincipal ∧
  (∀ (E : Type) [TopologicalSpace E] (b : Rotation E),
    ModelComputesBorel b ∧ Lemma813 b ∧ Lemma814 b ∧
    ∀ e₀ : E, Lemma812 b e₀ ∧
      ∀ (X : Type) [TopologicalSpace X] (a : Rotation X) (A : Set X),
        GysinSequence a b e₀ A) ∧
  RestrictionInjective ∧ ProductPreservesEquiv ∧ ProductChainMap ∧
    ProductAssociativity ∧ ProductGysinCompatible

/-- §8.6.1–2: vanishing of the quotient pushforward, not of the general virtual class itself. -/
def CircleVanishingStatement : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (ι : Type) [DecidableEq ι] (d : ℤ) (A : GA.Atlas X ι d) (C : CircleAtlas A)
    (R : Type) [CommRing R],
      OrbitVFCVanishingStatement C R ∧ OrbitPullZeroStatement C R ∧ OrbitVFCZeroStatement C R

/-- Def. 8.4.2, Lemma 8.5.1, Proposition 8.5.2 and Theorem 8.5.3:
from raw finite atlas, coefficient and compact support data the circle model
exists, is pure under the hypotheses of §8.5, and compares on all compact sets. -/
def CircleQuotientComparisonStatement : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (ι : Type) [DecidableEq ι] [Fintype ι] (d : ℤ) (A : GA.Atlas X ι d)
    (C : CircleAtlas A) [CompactSpace (Orbits C.base)]
    (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)
    (hc : ∀ K : KSet (Orbits C.base), IsCompact (orbitSupport C.base K.1)),
      ∃ P : CirclePartial A C R h hc, ∃ v : CircleVirtual P,
        CircleDegreeShapeStatement R P ∧ CircleHomotopyKStatement R P ∧
        OrbitPartialPurityStatement P ∧ OrbitPartialZerothStatement P ∧
        OrbitPurityStatement P ∧ OrbitZerothStatement P v ∧ OrbitComparisonStatement P v

/-- §§8.7.1–4: ordinary and equivariant MF augmented spectral sequences and descent. -/
def CircleMFStatement : Prop :=
  AugmentedE1Statement ∧ AugmentedE2Statement ∧ AugmentedRelativeStatement ∧
  EquivariantAugmentedStatement ∧
  ∀ (Z : FA.SemiBase.{0}) (P : FA.Generators.{0,0} Z)
    (D : FA.FlowCategoryDiagram Z P), Proposition8711 D ∧ AugmentedDescentStatement (Z := Z) (P := P)

section Localization
variable {Z : FA.SimpBase.{0}} {P : FA.Generators.{0,0} Z.toSemiBase}
variable {H : Type} [Group H]

/-- Thm. 8.7.13: the compatible S¹-actions on the original flow diagram and all
corner thickenings; the H-action, strata, face, product and base maps commute. -/
structure CircleFlowStructure (E : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H)
    (A : FA.EquivariantCornerAtlas E) where
  rotation : ∀ t : FA.FlowTriple P, Rotation ↥(E.X.obj t)
  level : ∀ t r x, (E.stratification t).level ((rotation t).act r x) =
    (E.stratification t).level x
  Hcomm : ∀ g t r x, (rotation (E.gen.triple g t)).act r (E.act g t x) =
    E.act g t ((rotation t).act r x)
  face : ∀ (t : FA.FlowTriple P) (k : Fin (t.n+1)) (h0 : 0<k.val) (hn : k.val<t.n) r x,
    (rotation t).act r (E.X.face t k h0 hn x) =
    E.X.face t k h0 hn ((rotation (t.omit k h0 hn)).act r x)
  prod : ∀ (t : FA.FlowTriple P) (k : Fin (t.n+1))
    (q : P.gen (Z.toSemiBase.vertexAt t.σ k))
    (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q)
    (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q) r x y,
    (rotation t).act r (E.X.prod t k q hl hr
      ((FA.TopCat.tensorHomeo (E.X.obj (t.left k q hl)) (E.X.obj (t.right k q hr))).symm (x,y))) =
    E.X.prod t k q hl hr
      ((FA.TopCat.tensorHomeo (E.X.obj (t.left k q hl)) (E.X.obj (t.right k q hr))).symm
        ((rotation (t.left k q hl)).act r x, (rotation (t.right k q hr)).act r y))
  atlasCircle : ∀ t s, CircleAtlas (A.atlas t s).atlas
  atlasBase : ∀ t s r (x : FA.CornerSpace E.toFlowCategoryDiagram t s),
    ((atlasCircle t s).base.act r x).1 = (rotation t).act r x.1
  atlasLevel : ∀ t s I r y, (A.atlas t s).chartLevel I ((atlasCircle t s).chart I |>.act r y) =
    (A.atlas t s).chartLevel I y
  atlasHcomm : ∀ g t s I r y,
    A.chartAct g t s I ((atlasCircle t s).chart I |>.act r y) =
    ((atlasCircle (E.gen.triple g t) (E.strataAct g s)).chart _).act r
      (A.chartAct g t s I y)
  atlasFace : ∀ {T X : FA.FlowTriple P} (d : FA.FaceDatum T X) s I r y,
    A.identification.face d s I ((atlasCircle X s).chart I |>.act r y) =
    ((atlasCircle T (FA.faceStratum E.X d s)).chart _).act r
      (A.identification.face d s I y)
  atlasProd : ∀ {T X Y : FA.FlowTriple P} (d : FA.ProdDatum T X Y) s u I J r x y,
    A.identification.prod d s u I J
      (((atlasCircle X s).chart I).act r x, ((atlasCircle Y u).chart J).act r y) =
    ((atlasCircle T (FA.prodStratum E.X d s u)).chart _).act r
      (A.identification.prod d s u I J (x,y))

/-- Thm. 8.7.13: an admissible triple on a completely degenerate simplex.
A lifted proof of admissibility accounts for empty inadmissible spaces. -/
def degenerateTriple (v : Z.cell 0) (n : ℕ) (p q : P.gen v)
    (h : 0 < n ∨ P.action v p < P.action v q) : FA.FlowTriple P :=
  ⟨n, FA.degenerateSimplex Z v n,
    cast (congrArg P.gen (FA.degenerateSimplex_vertex Z v n).symm) p,
    cast (congrArg P.gen (FA.degenerateSimplex_lastVertex Z v n).symm) q,
    by rcases h with h | h
       · exact Or.inl h
       · exact Or.inr (by simpa only [FA.action_cast P (FA.degenerateSimplex_vertex Z v n).symm, FA.action_cast P (FA.degenerateSimplex_lastVertex Z v n).symm] using h)⟩

/-- Thm. 8.7.13, (8.7.36)–(8.7.42): an invariant closed partition with
almost-free second piece and the degeneracy emptiness condition. -/
structure ClosedFlowPartition {E : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H}
    {A : FA.EquivariantCornerAtlas E} (C : CircleFlowStructure E A) where
  pieces : ∀ t : FA.FlowTriple P, ClosedPieces ↥(E.X.obj t)
  circleInvariant : ∀ t r x, (pieces t).side ((C.rotation t).act r x) = (pieces t).side x
  HInvariant : ∀ g t x, (pieces (E.gen.triple g t)).side (E.act g t x) = (pieces t).side x
  almostFree : ∀ t x, (pieces t).side x = true →
    ((C.rotation t).stabilizer x : Set Circle).Finite
  productRules : ∀ (t : FA.FlowTriple P) (k : Fin (t.n+1)) (q : P.gen (Z.toSemiBase.vertexAt t.σ k))
    (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q)
    (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q),
    productPieces (pieces (t.left k q hl)) (pieces (t.right k q hr)) (pieces t)
      (fun x y => E.X.prod t k q hl hr
        ((FA.TopCat.tensorHomeo (E.X.obj (t.left k q hl)) (E.X.obj (t.right k q hr))).symm (x,y)))
  faceRules : ∀ (t : FA.FlowTriple P) (k : Fin (t.n+1)) (h0 : 0<k.val) (hn : k.val<t.n),
    facePieces (pieces (t.omit k h0 hn)) (pieces t) (E.X.face t k h0 hn)
  zeroDegenerate : ∀ (v : Z.cell 0),
    zeroDegeneracy (fun n p q => Σ h : PLift (0 < n ∨ P.action v p < P.action v q),
      ↥(E.X.obj (degenerateTriple v n p q h.down)))
      (fun n p q x => (pieces (degenerateTriple v n p q x.1.down)).side x.2)

/-- (8.7.37),(8.7.41): the localized diagram is the specified closed subspace,
with the original H-action and product/face maps restricted to it. -/
structure ClosedFlowInclusion {E : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H}
    {A : FA.EquivariantCornerAtlas E} {C : CircleFlowStructure E A}
    (B : ClosedFlowPartition C) (E0 : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H) where
  gen_eq : E0.gen = E.gen
  incl : ∀ t : FA.FlowTriple P, ↥(E0.X.obj t) ≃ₜ ↥((B.pieces t).pieceZero)
  face : ∀ (t : FA.FlowTriple P) (k : Fin (t.n+1)) (h0 : 0<k.val) (hn : k.val<t.n) x,
    (incl t (E0.X.face t k h0 hn x)).1 =
      E.X.face t k h0 hn (incl (t.omit k h0 hn) x).1
  prod : ∀ (t : FA.FlowTriple P) (k : Fin (t.n+1)) (q : P.gen (Z.toSemiBase.vertexAt t.σ k))
    (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q)
    (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q) x y,
    (incl t (E0.X.prod t k q hl hr
      ((FA.TopCat.tensorHomeo (E0.X.obj (t.left k q hl)) (E0.X.obj (t.right k q hr))).symm (x,y)))).1 =
    E.X.prod t k q hl hr
      ((FA.TopCat.tensorHomeo (E.X.obj (t.left k q hl)) (E.X.obj (t.right k q hr))).symm
        ((incl (t.left k q hl) x).1, (incl (t.right k q hr) y).1))
  Hcomm : ∀ g t x, HEq (incl (E0.gen.triple g t) (E0.act g t x)).1
    (E.act g t (incl t x).1)
  stratum : ∀ t, E0.X.Strata t ↪o E.X.Strata t
  stratum_factors : ∀ t s, (stratum t s).1 = s.1
  stratum_level : ∀ t x, stratum t ((E0.stratification t).level x) =
    (E.stratification t).level (incl t x).1
  codim : ∀ t s, (stratum t s).codim = s.codim

/-- (8.7.43): the first thickening is the complement of the second closed
piece transported to the chart by the original footprint map. -/
def removedPiece {E : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H}
    {A : FA.EquivariantCornerAtlas E} {C : CircleFlowStructure E A}
    (B : ClosedFlowPartition C) (t : FA.FlowTriple P) (s : E.X.Strata t)
    (I : Finset (FA.cornerIndex E.toFlowCategoryDiagram A.index t s)) :
    Set ((A.atlas t s).atlas.charts.space I) :=
  {y | ∃ x : FA.CornerSpace E.toFlowCategoryDiagram t s,
    (B.pieces t).side x.1 = true ∧
    GA.Foot (A.atlas t s).atlas.transitions ∅ I y ((A.atlas t s).atlas.base x)}

 /-- The localized corner atlas uses the same chart labels and the complement
of the second base piece in every thickening, as in (8.7.43). -/
def LocalizedCornerAtlas {E : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H}
    {A : FA.EquivariantCornerAtlas E} {C : CircleFlowStructure E A}
    {B : ClosedFlowPartition C} {E0 : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H}
    (i : ClosedFlowInclusion B E0) (A0 : FA.EquivariantCornerAtlas E0) : Prop :=
  ∀ t s, ∃ r : FA.cornerIndex E0.toFlowCategoryDiagram A0.index t s ≃
      FA.cornerIndex E.toFlowCategoryDiagram A.index t (i.stratum t s),
    (∀ a, FA.labelAt (A0.atlas t s).atlas.lab a =
      FA.labelAt (A.atlas t (i.stratum t s)).atlas.lab (r a)) ∧
    ∃ e : ∀ J : Finset (FA.cornerIndex E0.toFlowCategoryDiagram A0.index t s),
      (A0.atlas t s).atlas.charts.space J ≃ₜ
        ↥((removedPiece B t (i.stratum t s) (J.image r))ᶜ),
      (∀ x : FA.CornerSpace E0.toFlowCategoryDiagram t s,
        HEq (e ∅ ((A0.atlas t s).atlas.base x)).1
          ((A.atlas t (i.stratum t s)).atlas.base
            ⟨(i.incl t x.1).1, by
              have hx := x.2
              change (E0.stratification t).level x.1 ≤ s at hx
              change (E.stratification t).level (i.incl t x.1).1 ≤ i.stratum t s
              rw [← i.stratum_level]
              exact (i.stratum t).monotone hx⟩)) ∧
      (∀ J a y, HEq ((A0.atlas t s).atlas.charts.coord J a y)
        ((A.atlas t (i.stratum t s)).atlas.charts.coord (J.image r)
          ⟨r a.1, Finset.mem_image_of_mem r a.2⟩ (e J y).1)) ∧
      (∀ J y, y ∈ (A0.atlas t s).atlas.charts.reg J ↔
        (e J y).1 ∈ (A.atlas t (i.stratum t s)).atlas.charts.reg (J.image r)) ∧
      (∀ J y, y ∈ (A0.atlas t s).atlas.charts.bd J ↔
        (e J y).1 ∈ (A.atlas t (i.stratum t s)).atlas.charts.bd (J.image r)) ∧
      (∀ J K y x, GA.Foot (A0.atlas t s).atlas.transitions J K y x ↔
        GA.Foot (A.atlas t (i.stratum t s)).atlas.transitions (J.image r) (K.image r)
          (e K y).1 (e J x).1) ∧
      (∀ J K x, x ∈ (A0.atlas t s).atlas.charts.foot J K ↔
        (e J x).1 ∈ (A.atlas t (i.stratum t s)).atlas.charts.foot (J.image r) (K.image r)) ∧
      (∀ J, ∃ g : GA.Gamma (A0.atlas t s).atlas.lab J ≃
          GA.Gamma (A.atlas t (i.stratum t s)).atlas.lab (J.image r),
        (∀ h a, HEq (h a) (g h ⟨r a.1, Finset.mem_image_of_mem r a.2⟩)) ∧
        ∀ h y, (e J ((A0.atlas t s).atlas.charts.act J h y)).1 =
          (A.atlas t (i.stratum t s)).atlas.charts.act (J.image r) (g h) (e J y).1)

end Localization

/-! ### The new chain model of §8.7.3, not the §7 singular-chain model. -/
open scoped TensorProduct

section MFModel
variable {I A X : Type} [TopologicalSpace X]

/-- (8.7.23): chains carried by the subspace are generated by the actual
augmented generators whose images lie in the subspace. -/
def mfPairSupported (Y : MFSet I) (A : Type) (T : Set X) (n : ℕ) :
    Submodule ℤ (augmentedChain Y A X n) :=
  Submodule.span ℤ {c | ∃ (g : AugmentedGenN Y A X n) (a : AugmentedOr Y A X g.1),
    Set.range g.1.f ⊆ T ∧
    c = DirectSum.lof ℤ (AugmentedGenN Y A X n) (fun z => AugmentedOr Y A X z.1) g a}

/-- The same MF member, simplex indices and orientation are used when
postcomposing an augmented generator with a map of spaces. -/
def mfPostcompose (Y : MFSet I) (A : Type) {V : Type} [TopologicalSpace V]
    (f : ContinuousMap X V) (n : ℕ) : augmentedChain Y A X n →ₗ[ℤ] augmentedChain Y A V n :=
  DirectSum.toModule ℤ _ _ (fun g =>
    DirectSum.lof ℤ (AugmentedGenN Y A V n) (fun z => AugmentedOr Y A V z.1)
      ⟨⟨g.1.i, g.1.k, fun x => f (g.1.f x), f.continuous.comp g.1.cont⟩, g.2⟩)

/-- (8.7.24), ordinary chains of a pair over R. The degreewise linear presentation
and differential are fixed on generators, rather than identified with old singular chains. -/
structure MFPairModel (Y : MFSet I) (A : Type) (T : Set X)
    (R : Type) [CommRing R] where
  horiz : AugmentedHorizontal Y A X
  C : ChainComplex (ModuleCat.{0} R) ℕ
  rep : ∀ n, ↥(C.X n) ≃ₗ[R]
    TensorProduct ℤ R (augmentedChain Y A X n ⧸ mfPairSupported Y A T n)
  differential : ∀ n (r : R) (x : augmentedChain Y A X (n + 1)),
    rep n ((C.d (n + 1) n).hom ((rep (n + 1)).symm
      (r ⊗ₜ[ℤ] (Submodule.mkQ (mfPairSupported Y A T (n + 1))) x))) =
      r ⊗ₜ[ℤ] (Submodule.mkQ (mfPairSupported Y A T n)) (augmentedTotalDiff horiz n x)

/-- The induced chain map is determined on every chain representative. -/
def MFPairModel.Induced {Y : MFSet I} {A : Type}
    {V : Type} [TopologicalSpace V] {T : Set X} {U : Set V}
    {R : Type} [CommRing R] (M : MFPairModel Y A T R) (N : MFPairModel Y A U R)
    (f : ContinuousMap X V) (g : M.C ⟶ N.C) : Prop :=
  ∀ n (r : R) (x : augmentedChain Y A X n),
    N.rep n ((g.f n).hom ((M.rep n).symm
      (r ⊗ₜ[ℤ] (Submodule.mkQ (mfPairSupported Y A T n)) x))) =
      r ⊗ₜ[ℤ] (Submodule.mkQ (mfPairSupported Y A U n)) (mfPostcompose Y A f n x)

/-- `g` is the comparison of the singular chains of the pair with the MF model: on every singular
simplex it is the image under `F` (Lemma 8.7.7).  Since the classes of simplices generate, `g` is
determined by `F` and the model. -/
def SimplexFrame.IsComparison {Y : MFSet I} (F : SimplexFrame Y) {A S : Type}
    [TopologicalSpace S] {T : Set S} {R : Type} [CommRing R] (M : MFPairModel Y A T R)
    (g : HA.singularPair R T ⟶ M.C) : Prop :=
  ∀ (n : ℕ) (σ : VA.SingularIndex S n), ∃ c : augmentedChain Y A S n, F.IsImage n σ c ∧
    M.rep n ((g.f n).hom (((HA.singularPairProj R T).f n).hom (Finsupp.single σ 1))) =
      (1 : R) ⊗ₜ[ℤ] (Submodule.mkQ (mfPairSupported Y A T n)) c

end MFModel

/-! The partial virtual terms use the actual normal deformation spaces, the
support complement, the boundary part, and the twisted group-invariant chains.
The ordinary fixed fundamental cycles still use singular simplices as in §7. -/

section MFAtlas
variable {I X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
  (A : GA.Atlas X ι d) (Y : MFSet I) (Jdx : Type) (R : Type) [CommRing R]

/-- Relative and boundary partial terms of §4.2.4--5 with the §8.7.3
singular-chain model substituted in both. -/
structure MFAtlasTerm (U V : Finset ι) where
  rel : MFPairModel Y Jdx (VA.supp A U V (VA.fullSupport X))ᶜ R
  bd : MFPairModel Y Jdx (VA.boundarySupport A U V (VA.fullSupport X))ᶜ R
  act : GA.Gamma A.lab Finset.univ → (rel.C ⟶ rel.C)
  act_eq : ∀ g, rel.Induced rel ⟨VA.deformAct A U V g, VA.continuous_deformAct A U V g⟩ (act g)
  act_one : act 1 = 𝟙 _
  act_mul : ∀ g h, act (g * h) = act h ≫ act g
  bdAct : GA.Gamma A.lab Finset.univ → (bd.C ⟶ bd.C)
  bdAct_eq : ∀ g, bd.Induced bd (VA.boundaryAct A U V g) (bdAct g)
  bdAct_one : bdAct 1 = 𝟙 _
  bdAct_mul : ∀ g h, bdAct (g * h) = bdAct h ≫ bdAct g
  incl : bd.C ⟶ rel.C
  incl_eq : bd.Induced rel ⟨Subtype.val, continuous_subtype_val⟩ incl
  incl_comm : ∀ g, bdAct g ≫ incl = incl ≫ act g

/-- The actual twisted partial relative complex. -/
def MFAtlasTerm.relCx {U V : Finset ι} (M : MFAtlasTerm A Y Jdx R U V) : HA.ComplexOf R :=
  (HA.regradeFunctor R (d + (GA.dimE A.lab Finset.univ : ℤ))).obj
    (VA.fixedChains R A.lab Finset.univ M.rel.C M.act)

/-- The boundary partial complex before taking the cone. -/
def MFAtlasTerm.bdCx {U V : Finset ι} (M : MFAtlasTerm A Y Jdx R U V) : HA.ComplexOf R :=
  (HA.regradeFunctor R (d + (GA.dimE A.lab Finset.univ : ℤ))).obj
    (VA.fixedChains R A.lab Finset.univ M.bd.C M.bdAct)

def MFAtlasTerm.inclCx {U V : Finset ι} (M : MFAtlasTerm A Y Jdx R U V) : M.bdCx ⟶ M.relCx :=
  (HA.regradeFunctor R (d + (GA.dimE A.lab Finset.univ : ℤ))).map
    (VA.fixedMap R A.lab Finset.univ M.bd.C M.bdAct M.rel.C M.act M.incl M.incl_comm)

/-- (4.2.8)--(4.2.10) and (8.7.23): interval transfer maps on the new
model, before normalization. The transfer is induced by the actual deformation map. -/
structure MFAtlasAssembly (units : GA.UnitsAt A.lab R) where
  term : ∀ U V, MFAtlasTerm A Y Jdx R U V
  rawTransfer : ∀ {U V U' V'} (a : U ⊆ U') (b : U' ⊆ V') (c : V' ⊆ V),
    (term U V).rel.C ⟶ (term U' V').rel.C
  rawTransfer_eq : ∀ {U V U' V'} (a : U ⊆ U') (b : U' ⊆ V') (c : V' ⊆ V),
    (term U V).rel.Induced (term U' V').rel (VA.deformMap A U V a b c) (rawTransfer a b c)
  transfer_comm : ∀ {U V U' V'} (a : U ⊆ U') (b : U' ⊆ V') (c : V' ⊆ V) g,
    (term U V).act g ≫ rawTransfer a b c = rawTransfer a b c ≫ (term U' V').act g
  bdTransfer : ∀ {U V U' V'} (a : U ⊆ U') (b : U' ⊆ V') (c : V' ⊆ V),
    (term U V).bd.C ⟶ (term U' V').bd.C
  bdTransfer_eq : ∀ {U V U' V'} (a : U ⊆ U') (b : U' ⊆ V') (c : V' ⊆ V),
    (term U V).bd.Induced (term U' V').bd (VA.boundaryDeformMap A U V a b c) (bdTransfer a b c)
  bdTransfer_comm : ∀ {U V U' V'} (a : U ⊆ U') (b : U' ⊆ V') (c : V' ⊆ V) g,
    (term U V).bdAct g ≫ bdTransfer a b c = bdTransfer a b c ≫ (term U' V').bdAct g
  relDiag : HA.Diagram R (Finset ι)
  bdDiag : HA.Diagram R (Finset ι)
  relIso : ∀ U V (h : U ≤ V), relDiag.obj U V h ≅ (term U V).relCx
  bdIso : ∀ U V (h : U ≤ V), bdDiag.obj U V h ≅ (term U V).bdCx
  bdArrow : HA.DiagramHom bdDiag relDiag
  bdArrow_eq : ∀ U V (h : U ≤ V),
    (bdIso U V h).inv ≫ bdArrow.app U V h ≫ (relIso U V h).hom = (term U V).inclCx
  transfer_eq : ∀ {U V U' V'} (h : U ≤ V) (a : U ≤ U') (b : U' ≤ V') (c : V' ≤ V),
    (relIso U V h).inv ≫ relDiag.map h b a c ≫ (relIso U' V' b).hom =
      VA.transitionWeight A.lab R units V V' •
        (HA.regradeFunctor R (d + (GA.dimE A.lab Finset.univ : ℤ))).map
          (VA.fixedMap R A.lab Finset.univ (term U V).rel.C (term U V).act
            (term U' V').rel.C (term U' V').act (rawTransfer a b c) (transfer_comm a b c))
  bdTransfer_diagram : ∀ {U V U' V'} (h : U ≤ V) (a : U ≤ U') (b : U' ≤ V') (c : V' ≤ V),
    (bdIso U V h).inv ≫ bdDiag.map h b a c ≫ (bdIso U' V' b).hom =
      VA.transitionWeight A.lab R units V V' •
        (HA.regradeFunctor R (d + (GA.dimE A.lab Finset.univ : ℤ))).map
          (VA.fixedMap R A.lab Finset.univ (term U V).bd.C (term U V).bdAct
            (term U' V').bd.C (term U' V').bdAct (bdTransfer a b c) (bdTransfer_comm a b c))

def MFAtlasAssembly.virtualRel {units : GA.UnitsAt A.lab R}
    (M : MFAtlasAssembly A Y Jdx R units) := HA.totalDiagram M.relDiag

def MFAtlasAssembly.virtualBd {units : GA.UnitsAt A.lab R}
    (M : MFAtlasAssembly A Y Jdx R units) := HA.totalDiagram M.bdDiag

end MFAtlas/-- The normalized MF model on the actual relative obstruction space
`(E,E\{0})` in (8.7.23). -/
structure MFObstructionModel {I ι : Type} [DecidableEq ι]
    (Y : MFSet I) (Jdx : Type) (R : Type) [CommRing R]
    (L : GA.Labels.{0,0} ι) (U : Finset ι) where
  raw : MFPairModel Y Jdx ({0}ᶜ : Set (GA.E L U)) R
  act : GA.Gamma L U → (raw.C ⟶ raw.C)
  act_eq : ∀ g, raw.Induced raw (GA.rhoMap L U g) (act g)
  act_one : act 1 = 𝟙 _
  act_mul : ∀ g h, act (g * h) = act h ≫ act g

def MFObstructionModel.cx {I ι : Type} [DecidableEq ι]
    {Y : MFSet I} {Jdx R : Type} [CommRing R]
    {L : GA.Labels.{0,0} ι} {U : Finset ι} (M : MFObstructionModel Y Jdx R L U) :
    HA.ComplexOf R :=
  (HA.regradeFunctor R (GA.dimE L U : ℤ)).obj (VA.fixedChains R L U M.raw.C M.act)

/-- The normalized obstruction projection (4.2.7), (4.2.12),
with the MF pair model of (8.7.23) in place of singular chains.
The map is the weighted actual projection on vertex terms and zero on
positive flag degrees. -/
structure MFLocalPush {I X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} {A : GA.Atlas X ι d}
    {Y : MFSet I} {Jdx R : Type} [CommRing R] {units : GA.UnitsAt A.lab R}
    (M : MFAtlasAssembly A Y Jdx R units)
    (O : MFObstructionModel Y Jdx R A.lab Finset.univ) where
  raw : ∀ U, (M.term U U).rel.C ⟶ O.raw.C
  raw_eq : ∀ U, (M.term U U).rel.Induced O.raw (VA.obstructionProj A U U) (raw U)
  equiv : ∀ U g, (M.term U U).act g ≫ raw U = raw U ≫ O.act g
  push : VA.Offset.translate d M.virtualRel ⟶ O.cx
  vertex_eq : ∀ U, VA.Offset.translateMap d (HA.vertexIncl M.relDiag U) ≫ push =
    VA.transitionWeight A.lab R units U ∅ •
      (VA.Offset.translateMap d (M.relIso U U le_rfl).hom ≫
        VA.Offset.map d (GA.dimE A.lab Finset.univ : ℤ)
          (VA.fixedMap R A.lab Finset.univ (M.term U U).rel.C (M.term U U).act
            O.raw.C O.act (raw U) (equiv U)))
  positive_zero : ∀ p q (y : HA.flagColumn M.relDiag (p+1) (d+q+((p+1 : ℕ) : ℤ))),
    (push.f q).hom (HA.flagSumIn M.relDiag (p+1) (d+q) y) = 0
/-- A term `(s,s)` of a homotopy colimit, placed in the shifted total complex: the embeddings
(7.3.5) for the MF diagrams. -/
def mfEmbed {R : Type} [CommRing R] {S : Type} [PartialOrder S] [Fintype S] [DecidableEq S]
    (diag : HA.Diagram R S) (s : S) {W V F : HA.ComplexOf R} (J : W ⟶ V)
    (e : diag.obj s s le_rfl ≅ V) {k : ℤ}
    (iso : F ≅ FA.AugmentedFlow.shiftCx k (HA.totalDiagram diag)) (n m : ℤ) (hm : n = m - k) :
    W.X n →ₗ[R] F.X m :=
  (iso.inv.f m).hom.comp
    ((((HA.totalDiagram diag).XIsoOfEq hm).hom.hom).comp
      (((J ≫ e.inv ≫ HA.vertexIncl diag s).f n).hom))

open ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA ImplicitAtlas.Full.EQ.MFChainOps

/-! ### Fixed-chain step formulas -/

open ImplicitAtlas.Full.EQ.MFChainOps.Canonical

section ReadFixed
variable {I : Type} {Y : MFSet I} {A X : Type} [TopologicalSpace X] {T : Set X}
  {R : Type} [CommRing R] {ι : Type} [DecidableEq ι] [Fintype ι]

/-- A fixed chain of a `MFPairModel`, read through `rep` as a chain of the pair with its
orientation line. -/
def readFixed (L : GA.Labels.{0,0} ι) (M : MFPairModel Y A T R)
    (act : GA.Gamma L Finset.univ → (M.C ⟶ M.C)) (n : ℕ) :
    (VA.fixedChains R L Finset.univ M.C act).X n →ₗ[R]
      PairChain R Y A X T n ⊗[R] Line R (CellSteps.obsSpace L) :=
  (TensorProduct.congr (M.rep n)
      (LinearEquiv.refl R (Line R (CellSteps.obsSpace L)))).toLinearMap ∘ₗ
    VA.fixedVal R L Finset.univ M.C act n

theorem readFixed_injective (L : GA.Labels.{0,0} ι) (M : MFPairModel Y A T R)
    (act : GA.Gamma L Finset.univ → (M.C ⟶ M.C)) (n : ℕ) :
    Function.Injective (readFixed L M act n) :=
  (TensorProduct.congr (M.rep n)
      (LinearEquiv.refl R (Line R (CellSteps.obsSpace L)))).injective.comp
    (VA.fixedVal_injective R L Finset.univ M.C act n)

theorem castX_injective (C : HA.ComplexOf R) {a b : ℤ} (h : a = b) :
    Function.Injective (HA.castX C h) := by
  subst h
  intro x y hxy
  exact hxy

end ReadFixed

section Canonical
variable {I I' : Type} {Y : MFSet I} {Y' : MFSet I'} {A A' X V : Type} [TopologicalSpace X]
  [TopologicalSpace V] {T : Set X} {U : Set V} {R : Type} [CommRing R]

/-- The canonical formula `Φ_{κ,en}` for two given orders of the chain indices. -/
def stepCanonical {F F' : ObsSpace} {New : Type} [Fintype New]
    (κ : StepData R Y Y' A A' X V T U F F' New) (o : LinearOrder A) (o' : LinearOrder A')
    {k : ℕ} (en : Fin k ≃ New) (n : ℕ) :
    PairChain R Y A X T n ⊗[R] Line R F →ₗ[R]
      PairChain R Y' A' V U (n + κ.degree) ⊗[R] Line R F' :=
  letI := o
  letI := o'
  κ.canonical en n

end Canonical

section CanonicalProduct
variable {I1 I2 I3 I' : Type} {Y1 : MFSet I1} {Y2 : MFSet I2} {Y3 : MFSet I3} {Y' : MFSet I'}
  {A1 A2 A' X1 X2 X' : Type} [TopologicalSpace X1] [TopologicalSpace X2] [TopologicalSpace X']
  {T1 : Set X1} {T2 : Set X2} {T' : Set X'} {R : Type} [CommRing R]

/-- The canonical product formula for three given orders of the chain indices. -/
def stepCanonicalProd (μ : (Y1.toFaceIndex.prod Y2.toFaceIndex).Hom Y3.toFaceIndex)
    (hμ : μ.Valid) {F1 F2 F' : ObsSpace} {New : Type} [Fintype New]
    (κ : StepData R Y3 Y' (A1 ⊕ₗ A2) A' (X1 × X2) X' (prodSub T1 T2) T' (F1.prod F2) F' New)
    (o1 : LinearOrder A1) (o2 : LinearOrder A2) (o' : LinearOrder A')
    {k : ℕ} (en : Fin k ≃ New) (p q : ℕ) :
    (PairChain R Y1 A1 X1 T1 p ⊗[R] Line R F1) ⊗[R]
        (PairChain R Y2 A2 X2 T2 q ⊗[R] Line R F2) →ₗ[R]
      PairChain R Y' A' X' T' (p + q + κ.degree) ⊗[R] Line R F' :=
  letI := o1
  letI := o2
  letI := o'
  canonicalProd R μ hμ κ en p q

end CanonicalProduct

section FixedStep
variable {I I' : Type} {Y : MFSet I} {Y' : MFSet I'}
  {A A' : Type} {R : Type} [CommRing R]
  {X V : Type} [TopologicalSpace X] [TopologicalSpace V] {T : Set X} {U : Set V}
  {ι κ : Type} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ]

/-- `FixedStepFormula δ L L' step ...` pins a map between the regraded fixed-chain complexes of
two `MFPairModel`s to the canonical formula `Φ` of the step `step` of (7.3.3)--(7.3.9).
`col`, `col'` are the regrading constants `d + dimE` of the two terms. -/
structure FixedStepFormula (δ : ℤ)
    (L : GA.Labels.{0,0} ι) (L' : GA.Labels.{0,0} κ) {New : Type} [Fintype New]
    (step : StepData R Y Y' A A' X V T U (CellSteps.obsSpace L) (CellSteps.obsSpace L') New)
    (M : MFPairModel Y A T R) (N : MFPairModel Y' A' U R)
    (act : GA.Gamma L Finset.univ → (M.C ⟶ M.C))
    (act' : GA.Gamma L' Finset.univ → (N.C ⟶ N.C))
    (col col' : ℤ) where
  /-- The degrees of the two terms differ by the shift and the new obstruction dimensions. -/
  deg_eq : col' = col + δ + (step.degree : ℤ)
  comp : (HA.regradeFunctor R col).obj (VA.fixedChains R L Finset.univ M.C act) ⟶
    FA.AugmentedFlow.shiftCx (-δ)
      ((HA.regradeFunctor R col').obj (VA.fixedChains R L' Finset.univ N.C act'))
  /-- On every chain degree, and for every enumeration of the new indices, `comp` is `Φ`. -/
  pinned : ∀ {k : ℕ} (en : Fin k ≃ New) (n : ℕ)
      (x : (VA.fixedChains R L Finset.univ M.C act).X n),
    readFixed L' N act' (n + step.degree)
      ((HA.regradeIso R col' _ (n + step.degree)).hom.hom
        (HA.castX _ (by omega : col - (n : ℤ) - -δ = col' - ((n + step.degree : ℕ) : ℤ))
          ((comp.f (col - (n : ℤ))).hom ((HA.regradeIso R col _ n).inv.hom x)))) =
    stepCanonical step M.horiz.indexOrder N.horiz.indexOrder en n (readFixed L M act n x)

/-- The formula determines the map: two solutions for the same step agree. -/
theorem FixedStepFormula.comp_unique {δ : ℤ}
    {L : GA.Labels.{0,0} ι} {L' : GA.Labels.{0,0} κ} {New : Type} [Fintype New]
    {step : StepData R Y Y' A A' X V T U (CellSteps.obsSpace L) (CellSteps.obsSpace L') New}
    {M : MFPairModel Y A T R} {N : MFPairModel Y' A' U R}
    {act : GA.Gamma L Finset.univ → (M.C ⟶ M.C)}
    {act' : GA.Gamma L' Finset.univ → (N.C ⟶ N.C)} {col col' : ℤ}
    (F G : FixedStepFormula δ L L' step M N act act' col col') : F.comp = G.comp := by
  apply HomologicalComplex.Hom.ext
  funext q
  by_cases hq : q ≤ col
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, q = col - (n : ℤ) := ⟨(col - q).toNat, by omega⟩
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    obtain ⟨x, rfl⟩ : ∃ x, v = (HA.regradeIso R col
        (VA.fixedChains R L Finset.univ M.C act) n).inv.hom x :=
      ⟨(HA.regradeIso R col (VA.fixedChains R L Finset.univ M.C act) n).hom.hom v,
        ((HA.regradeIso R col (VA.fixedChains R L Finset.univ M.C act)
          n).toLinearEquiv.symm_apply_apply v).symm⟩
    have h := (F.pinned (Fintype.equivFin New).symm n x).trans
      (G.pinned (Fintype.equivFin New).symm n x).symm
    have h' := (HA.regradeIso R col' (VA.fixedChains R L' Finset.univ N.C act')
      (n + step.degree)).toLinearEquiv.injective (readFixed_injective _ _ _ _ h)
    have h'' := castX_injective _ _ h'
    exact h''
  · exact (HA.regrade_isZero_of_lt R col q _ (by omega)).eq_of_src _ _

end FixedStep

section ProdStep
variable {I1 I2 I3 : Type} {Y1 : MFSet I1} {Y2 : MFSet I2} {Y3 : MFSet I3}
  {A1 A2 A3 X1 X2 X3 : Type} [TopologicalSpace X1] [TopologicalSpace X2] [TopologicalSpace X3]
  {T1 : Set X1} {T2 : Set X2} {T3 : Set X3} {R : Type} [CommRing R]
  {ι1 ι2 ι3 : Type} [DecidableEq ι1] [Fintype ι1] [DecidableEq ι2] [Fintype ι2]
  [DecidableEq ι3] [Fintype ι3]

/-- The product analogue of `FixedStepFormula` ((7.3.6), (7.3.8)): the canonical product formula
of the two factors, multiplied by `ε q` for the chain degree `q` of the second factor. -/
structure ProdStepFormula (μ : (Y1.toFaceIndex.prod Y2.toFaceIndex).Hom Y3.toFaceIndex)
    (hμ : μ.Valid) (L1 : GA.Labels.{0,0} ι1) (L2 : GA.Labels.{0,0} ι2) (L3 : GA.Labels.{0,0} ι3)
    {New : Type} [Fintype New]
    (step : StepData R Y3 Y3 (A1 ⊕ₗ A2) A3 (X1 × X2) X3 (prodSub T1 T2) T3
      ((CellSteps.obsSpace L1).prod (CellSteps.obsSpace L2)) (CellSteps.obsSpace L3) New)
    (M1 : MFPairModel Y1 A1 T1 R) (M2 : MFPairModel Y2 A2 T2 R) (N : MFPairModel Y3 A3 T3 R)
    (act1 : GA.Gamma L1 Finset.univ → (M1.C ⟶ M1.C))
    (act2 : GA.Gamma L2 Finset.univ → (M2.C ⟶ M2.C))
    (act3 : GA.Gamma L3 Finset.univ → (N.C ⟶ N.C))
    (col1 col2 col3 : ℤ) (ε : ℕ → R) where
  deg_eq : col3 = col1 + col2 + (step.degree : ℤ)
  comp : HA.tensorCx
      ((HA.regradeFunctor R col1).obj (VA.fixedChains R L1 Finset.univ M1.C act1))
      ((HA.regradeFunctor R col2).obj (VA.fixedChains R L2 Finset.univ M2.C act2)) ⟶
    (HA.regradeFunctor R col3).obj (VA.fixedChains R L3 Finset.univ N.C act3)
  pinned : ∀ {k : ℕ} (en : Fin k ≃ New) (n1 n2 : ℕ)
      (x : (VA.fixedChains R L1 Finset.univ M1.C act1).X n1)
      (y : (VA.fixedChains R L2 Finset.univ M2.C act2).X n2),
    readFixed L3 N act3 (n1 + n2 + step.degree)
      ((HA.regradeIso R col3 _ (n1 + n2 + step.degree)).hom.hom
        (HA.castX _ (by omega : col1 - (n1 : ℤ) + (col2 - (n2 : ℤ)) =
            col3 - ((n1 + n2 + step.degree : ℕ) : ℤ))
          ((comp.f (col1 - (n1 : ℤ) + (col2 - (n2 : ℤ)))).hom
            (HA.tensorIn _ _ _ (col1 - (n1 : ℤ)) (col2 - (n2 : ℤ)) rfl
              ((HA.regradeIso R col1 _ n1).inv.hom x ⊗ₜ[R]
                (HA.regradeIso R col2 _ n2).inv.hom y))))) =
    ε n2 • stepCanonicalProd μ hμ step M1.horiz.indexOrder M2.horiz.indexOrder
      N.horiz.indexOrder en n1 n2
      (readFixed L1 M1 act1 n1 x ⊗ₜ[R] readFixed L2 M2 act2 n2 y)

/-- The product formula determines the map. -/
theorem ProdStepFormula.comp_unique
    {μ : (Y1.toFaceIndex.prod Y2.toFaceIndex).Hom Y3.toFaceIndex} {hμ : μ.Valid}
    {L1 : GA.Labels.{0,0} ι1} {L2 : GA.Labels.{0,0} ι2} {L3 : GA.Labels.{0,0} ι3}
    {New : Type} [Fintype New]
    {step : StepData R Y3 Y3 (A1 ⊕ₗ A2) A3 (X1 × X2) X3 (prodSub T1 T2) T3
      ((CellSteps.obsSpace L1).prod (CellSteps.obsSpace L2)) (CellSteps.obsSpace L3) New}
    {M1 : MFPairModel Y1 A1 T1 R} {M2 : MFPairModel Y2 A2 T2 R} {N : MFPairModel Y3 A3 T3 R}
    {act1 : GA.Gamma L1 Finset.univ → (M1.C ⟶ M1.C)}
    {act2 : GA.Gamma L2 Finset.univ → (M2.C ⟶ M2.C)}
    {act3 : GA.Gamma L3 Finset.univ → (N.C ⟶ N.C)} {col1 col2 col3 : ℤ} {ε : ℕ → R}
    (F G : ProdStepFormula μ hμ L1 L2 L3 step M1 M2 N act1 act2 act3 col1 col2 col3 ε) :
    F.comp = G.comp := by
  apply HomologicalComplex.Hom.ext
  funext m
  apply ModuleCat.hom_ext
  refine DirectSum.linearMap_ext R fun ij => TensorProduct.ext' fun u v => ?_
  obtain ⟨⟨i, j⟩, hij⟩ := ij
  change (F.comp.f m).hom (HA.tensorIn _ _ m i j hij (u ⊗ₜ[R] v)) =
    (G.comp.f m).hom (HA.tensorIn _ _ m i j hij (u ⊗ₜ[R] v))
  by_cases hi : i ≤ col1
  swap
  · have hu : u = 0 := by
      simpa using congrArg (fun f => ModuleCat.Hom.hom f u)
        ((HA.regrade_isZero_of_lt R col1 i
          (VA.fixedChains R L1 Finset.univ M1.C act1) (by omega)).eq_of_src (𝟙 _) 0)
    rw [hu, TensorProduct.zero_tmul, map_zero, map_zero, map_zero]
  by_cases hj : j ≤ col2
  swap
  · have hv : v = 0 := by
      simpa using congrArg (fun f => ModuleCat.Hom.hom f v)
        ((HA.regrade_isZero_of_lt R col2 j
          (VA.fixedChains R L2 Finset.univ M2.C act2) (by omega)).eq_of_src (𝟙 _) 0)
    rw [hv, TensorProduct.tmul_zero, map_zero, map_zero, map_zero]
  obtain ⟨n1, rfl⟩ : ∃ n1 : ℕ, i = col1 - (n1 : ℤ) := ⟨(col1 - i).toNat, by omega⟩
  obtain ⟨n2, rfl⟩ : ∃ n2 : ℕ, j = col2 - (n2 : ℤ) := ⟨(col2 - j).toNat, by omega⟩
  subst hij
  obtain ⟨x, rfl⟩ : ∃ x, u = (HA.regradeIso R col1
      (VA.fixedChains R L1 Finset.univ M1.C act1) n1).inv.hom x :=
    ⟨(HA.regradeIso R col1 (VA.fixedChains R L1 Finset.univ M1.C act1) n1).hom.hom u,
      ((HA.regradeIso R col1 (VA.fixedChains R L1 Finset.univ M1.C act1)
        n1).toLinearEquiv.symm_apply_apply u).symm⟩
  obtain ⟨y, rfl⟩ : ∃ y, v = (HA.regradeIso R col2
      (VA.fixedChains R L2 Finset.univ M2.C act2) n2).inv.hom y :=
    ⟨(HA.regradeIso R col2 (VA.fixedChains R L2 Finset.univ M2.C act2) n2).hom.hom v,
      ((HA.regradeIso R col2 (VA.fixedChains R L2 Finset.univ M2.C act2)
        n2).toLinearEquiv.symm_apply_apply v).symm⟩
  have h := (F.pinned (Fintype.equivFin New).symm n1 n2 x y).trans
    (G.pinned (Fintype.equivFin New).symm n1 n2 x y).symm
  have h' := (HA.regradeIso R col3 (VA.fixedChains R L3 Finset.univ N.C act3)
    (n1 + n2 + step.degree)).toLinearEquiv.injective (readFixed_injective _ _ _ _ h)
  have h'' := castX_injective _ _ h'
  exact h''

end ProdStep

/-! ### Diagram-level canonical steps -/

section AtlasStep
variable {X X' : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace X'] [CompactSpace X'] [T2Space X']
  {ι κ : Type} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ]
  {d d' : ℤ} {A : GA.Atlas X ι d} {A' : GA.Atlas X' κ d'}
  {I I' : Type} {Y : MFSet I} {Y' : MFSet I'} {Jdx Jdx' : Type}
  {R : Type} [CommRing R]
  (units : GA.UnitsAt A.lab R) (units' : GA.UnitsAt A'.lab R)
  (src : MFAtlasAssembly A Y Jdx R units) (tgt : MFAtlasAssembly A' Y' Jdx' R units')

/-- The canonical steps over all terms `(U,V)`, from the relative term of `A` to the relative
term of `A'`. -/
abbrev RelStepFamily (A : GA.Atlas X ι d) (A' : GA.Atlas X' κ d') (Y : MFSet I) (Y' : MFSet I')
    (Jdx Jdx' R : Type) [CommRing R] (j : ι → κ) (hj : Function.Injective j) (New : Type)
    [Fintype New] :=
  ∀ (U V : Finset ι), U ≤ V → StepData R Y Y' Jdx Jdx'
    ↥(VA.deform A U V) ↥(VA.deform A' (U.map (⟨j, hj⟩ : ι ↪ κ)) (V.map (⟨j, hj⟩ : ι ↪ κ)))
    (VA.supp A U V (VA.fullSupport X))ᶜ
    (VA.supp A' (U.map (⟨j, hj⟩ : ι ↪ κ)) (V.map (⟨j, hj⟩ : ι ↪ κ)) (VA.fullSupport X'))ᶜ
    (CellSteps.obsSpace A.lab) (CellSteps.obsSpace A'.lab) New

/-- The canonical steps from the relative term of `A` to the boundary term of `A'`. -/
abbrev BdStepFamily (A : GA.Atlas X ι d) (A' : GA.Atlas X' κ d') (Y : MFSet I) (Y' : MFSet I')
    (Jdx Jdx' R : Type) [CommRing R] (j : ι → κ) (hj : Function.Injective j) (New : Type)
    [Fintype New] :=
  ∀ (U V : Finset ι), U ≤ V → StepData R Y Y' Jdx Jdx'
    ↥(VA.deform A U V)
    ↥(VA.boundaryPart A' (U.map (⟨j, hj⟩ : ι ↪ κ)) (V.map (⟨j, hj⟩ : ι ↪ κ)))
    (VA.supp A U V (VA.fullSupport X))ᶜ
    (VA.boundarySupport A' (U.map (⟨j, hj⟩ : ι ↪ κ)) (V.map (⟨j, hj⟩ : ι ↪ κ))
      (VA.fullSupport X'))ᶜ
    (CellSteps.obsSpace A.lab) (CellSteps.obsSpace A'.lab) New

/-- A canonical contribution of one `MFAtlasAssembly` diagram into another along an injection
`j` of the atlas index sets, with term shifts `δ`: the relative diagrams are pinned
componentwise to the canonical steps `step`, and the naturality is kept as data. -/
structure MFAtlasStep (j : ι → κ) (hj : Function.Injective j) (δ : ℤ) {New : Type}
    [Fintype New] (step : RelStepFamily A A' Y Y' Jdx Jdx' R j hj New) where
  hmono : StrictMono (fun U : Finset ι => U.map (⟨j, hj⟩ : ι ↪ κ))
  termRel : ∀ (U V : Finset ι) (h : U ≤ V),
    FixedStepFormula δ A.lab A'.lab (step U V h) (src.term U V).rel
      (tgt.term (U.map (⟨j, hj⟩ : ι ↪ κ)) (V.map (⟨j, hj⟩ : ι ↪ κ))).rel
      (src.term U V).act (tgt.term _ _).act
      (d + (GA.dimE A.lab Finset.univ : ℤ)) (d' + (GA.dimE A'.lab Finset.univ : ℤ))
  objRel : ∀ (U V : Finset ι) (h : U ≤ V),
    src.relDiag.obj U V h ⟶ FA.AugmentedFlow.shiftCx (-δ)
      (tgt.relDiag.obj (U.map (⟨j, hj⟩ : ι ↪ κ)) (V.map (⟨j, hj⟩ : ι ↪ κ))
        (Finset.map_subset_map.mpr h))
  objRel_eq : ∀ (U V : Finset ι) (h : U ≤ V),
    objRel U V h = (src.relIso U V h).hom ≫ (termRel U V h).comp ≫
      FA.AugmentedFlow.shiftMap (tgt.relIso (U.map (⟨j, hj⟩ : ι ↪ κ)) (V.map (⟨j, hj⟩ : ι ↪ κ)) (Finset.map_subset_map.mpr h)).inv (-δ)
  naturalityRel : ∀ {a b c e : Finset ι} (h : a ≤ b) (i : c ≤ e) (l : a ≤ c) (r : e ≤ b),
    src.relDiag.map h i l r ≫ objRel c e i =
      objRel a b h ≫ FA.AugmentedFlow.shiftMap
        (tgt.relDiag.map (Finset.map_subset_map.mpr h) (Finset.map_subset_map.mpr i)
          (Finset.map_subset_map.mpr l) (Finset.map_subset_map.mpr r)) (-δ)

namespace MFAtlasStep

variable {units units' src tgt}
variable {New : Type} [Fintype New]

/-- The diagram map on the relative diagrams underlying a `MFAtlasStep`. -/
def homRel (j : ι → κ) (hj : Function.Injective j) (δ : ℤ)
    {step : RelStepFamily A A' Y Y' Jdx Jdx' R j hj New}
    (s : MFAtlasStep (units := units) (units' := units') src tgt j hj δ step) :
    HA.DiagramHom src.relDiag
      (FA.AugmentedFlow.comapDiagram (fun U : Finset ι => U.map (⟨j, hj⟩ : ι ↪ κ)) s.hmono
        (FA.AugmentedFlow.shiftDiagram (-δ) tgt.relDiag)) where
  app U V h := s.objRel U V h
  naturality h i l r := s.naturalityRel h i l r

/-- The total map on the relative homotopy colimits induced by a `MFAtlasStep`:
`totalDiagram src.relDiag ⟶ shiftCx (-δ) (totalDiagram tgt.relDiag)`. -/
def totalRel (j : ι → κ) (hj : Function.Injective j) (δ : ℤ)
    {step : RelStepFamily A A' Y Y' Jdx Jdx' R j hj New}
    (s : MFAtlasStep (units := units) (units' := units') src tgt j hj δ step) :
    src.virtualRel ⟶ FA.AugmentedFlow.shiftCx (-δ) tgt.virtualRel :=
  HA.totalMap (s.homRel j hj δ) ≫
    FA.AugmentedFlow.reindexTotal (fun U : Finset ι => U.map (⟨j, hj⟩ : ι ↪ κ)) s.hmono
      (FA.AugmentedFlow.shiftDiagram (-δ) tgt.relDiag) ≫
    FA.AugmentedFlow.totalShift (-δ) tgt.relDiag

end MFAtlasStep

/-- Morphism from a doubly shifted complex to the shift by the sum. -/
def shiftCxAddHom {R : Type} [CommRing R] (a b : ℤ) (C : HA.ComplexOf R) :
    FA.AugmentedFlow.shiftCx a (FA.AugmentedFlow.shiftCx b C) ⟶
      FA.AugmentedFlow.shiftCx (a + b) C where
  f q := ModuleCat.ofHom (HA.castX C (by omega : q - a - b = q - (a + b)))
  comm' i j hij := by
    rw [ComplexShape.up_Rel] at hij
    subst hij
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact HA.castX_d C (by omega : i - a - b = i - (a + b))
      (by omega : i + 1 - a - b = i + 1 - (a + b)) x

lemma eqToHom_hom_comp {R : Type} [CommRing R] {M N P : ModuleCat R} (h : M = N) (k : N = P)
    (x : M) : (eqToHom k).hom ((eqToHom h).hom x) = (eqToHom (h.trans k)).hom x := by
  subst h
  rfl
def shiftCxZeroIso {R : Type} [CommRing R] (C : HA.ComplexOf R) :
    FA.AugmentedFlow.shiftCx 0 C ≅ C where
  hom :=
    { f q := ModuleCat.ofHom (HA.castX C (by omega : q - 0 = q))
      comm' i j hij := by
        rw [ComplexShape.up_Rel] at hij
        subst hij
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        exact HA.castX_d C (by omega : i - 0 = i) (by omega : i + 1 - 0 = i + 1) x }
  inv :=
    { f q := ModuleCat.ofHom (HA.castX C (by omega : q = q - 0))
      comm' i j hij := by
        rw [ComplexShape.up_Rel] at hij
        subst hij
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        exact HA.castX_d C (by omega : i = i - 0) (by omega : i + 1 = i + 1 - 0) x }
  hom_inv_id := by
    apply HomologicalComplex.Hom.ext
    funext q
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change C.X (q - 0) at x
    show (eqToHom (congrArg C.X (by omega : q = q - 0))).hom
      ((eqToHom (congrArg C.X (by omega : q - 0 = q))).hom x) = x
    rw [eqToHom_hom_comp]
    simp [HA.castX]
  inv_hom_id := by
    apply HomologicalComplex.Hom.ext
    funext q
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change C.X q at x
    show (eqToHom (congrArg C.X (by omega : q - 0 = q))).hom
      ((eqToHom (congrArg C.X (by omega : q = q - 0))).hom x) = x
    rw [eqToHom_hom_comp]
    simp [HA.castX]

/-- The total map at cochain shifts `a`, `b`: a `MFAtlasStep` of shift `δ` gives a map
`shiftCx a src.virtualRel ⟶ shiftCx b tgt.virtualRel` when `a - δ = b`. -/
def totalAt (j : ι → κ) (hj : Function.Injective j) (δ : ℤ) {New : Type} [Fintype New]
    {step : RelStepFamily A A' Y Y' Jdx Jdx' R j hj New}
    (s : MFAtlasStep (units := units) (units' := units') src tgt j hj δ step)
    (a b : ℤ) (hab : a + -δ = b) :
    FA.AugmentedFlow.shiftCx a src.virtualRel ⟶
      FA.AugmentedFlow.shiftCx b tgt.virtualRel :=
  FA.AugmentedFlow.shiftMap (s.totalRel j hj δ) a ≫
    shiftCxAddHom a (-δ) tgt.virtualRel ≫
      eqToHom (congrArg (fun k => FA.AugmentedFlow.shiftCx k tgt.virtualRel) hab)

/-- Boundary version: a diagram map from the relative diagram of `src` to the boundary
diagram of `tgt` (the pushforward into the boundary of (7.3.4)). -/
structure MFAtlasBdStep (j : ι → κ) (hj : Function.Injective j) (δ : ℤ) {New : Type}
    [Fintype New] (step : BdStepFamily A A' Y Y' Jdx Jdx' R j hj New) where
  hmono : StrictMono (fun U : Finset ι => U.map (⟨j, hj⟩ : ι ↪ κ))
  term : ∀ (U V : Finset ι) (h : U ≤ V),
    FixedStepFormula δ A.lab A'.lab (step U V h) (src.term U V).rel
      (tgt.term (U.map (⟨j, hj⟩ : ι ↪ κ)) (V.map (⟨j, hj⟩ : ι ↪ κ))).bd
      (src.term U V).act (tgt.term _ _).bdAct
      (d + (GA.dimE A.lab Finset.univ : ℤ)) (d' + (GA.dimE A'.lab Finset.univ : ℤ))
  obj : ∀ (U V : Finset ι) (h : U ≤ V),
    src.relDiag.obj U V h ⟶ FA.AugmentedFlow.shiftCx (-δ)
      (tgt.bdDiag.obj (U.map (⟨j, hj⟩ : ι ↪ κ)) (V.map (⟨j, hj⟩ : ι ↪ κ))
        (Finset.map_subset_map.mpr h))
  obj_eq : ∀ (U V : Finset ι) (h : U ≤ V),
    obj U V h = (src.relIso U V h).hom ≫ (term U V h).comp ≫
      FA.AugmentedFlow.shiftMap (tgt.bdIso (U.map (⟨j, hj⟩ : ι ↪ κ))
        (V.map (⟨j, hj⟩ : ι ↪ κ)) (Finset.map_subset_map.mpr h)).inv (-δ)
  naturality : ∀ {a b c e : Finset ι} (h : a ≤ b) (i : c ≤ e) (l : a ≤ c) (r : e ≤ b),
    src.relDiag.map h i l r ≫ obj c e i =
      obj a b h ≫ FA.AugmentedFlow.shiftMap
        (tgt.bdDiag.map (Finset.map_subset_map.mpr h) (Finset.map_subset_map.mpr i)
          (Finset.map_subset_map.mpr l) (Finset.map_subset_map.mpr r)) (-δ)

namespace MFAtlasBdStep

variable {units units' src tgt}
variable {New : Type} [Fintype New]

def hom (j : ι → κ) (hj : Function.Injective j) (δ : ℤ)
    {step : BdStepFamily A A' Y Y' Jdx Jdx' R j hj New}
    (s : MFAtlasBdStep (units := units) (units' := units') src tgt j hj δ step) :
    HA.DiagramHom src.relDiag
      (FA.AugmentedFlow.comapDiagram (fun U : Finset ι => U.map (⟨j, hj⟩ : ι ↪ κ)) s.hmono
        (FA.AugmentedFlow.shiftDiagram (-δ) tgt.bdDiag)) where
  app U V h := s.obj U V h
  naturality h i l r := s.naturality h i l r

/-- Total map `src.virtualRel ⟶ shiftCx (-δ) tgt.virtualBd`. -/
def total (j : ι → κ) (hj : Function.Injective j) (δ : ℤ)
    {step : BdStepFamily A A' Y Y' Jdx Jdx' R j hj New}
    (s : MFAtlasBdStep (units := units) (units' := units') src tgt j hj δ step) :
    src.virtualRel ⟶ FA.AugmentedFlow.shiftCx (-δ) tgt.virtualBd :=
  HA.totalMap (s.hom j hj δ) ≫
    FA.AugmentedFlow.reindexTotal (fun U : Finset ι => U.map (⟨j, hj⟩ : ι ↪ κ)) s.hmono
      (FA.AugmentedFlow.shiftDiagram (-δ) tgt.bdDiag) ≫
    FA.AugmentedFlow.totalShift (-δ) tgt.bdDiag

/-- The total map of a boundary step at cochain shifts `a`, `b`. -/
def totalAt (j : ι → κ) (hj : Function.Injective j) (δ : ℤ)
    {step : BdStepFamily A A' Y Y' Jdx Jdx' R j hj New}
    (s : MFAtlasBdStep (units := units) (units' := units') src tgt j hj δ step)
    (a b : ℤ) (hab : a + -δ = b) :
    FA.AugmentedFlow.shiftCx a src.virtualRel ⟶
      FA.AugmentedFlow.shiftCx b tgt.virtualBd :=
  FA.AugmentedFlow.shiftMap (s.total j hj δ) a ≫
    shiftCxAddHom a (-δ) tgt.virtualBd ≫
      eqToHom (congrArg (fun k => FA.AugmentedFlow.shiftCx k tgt.virtualBd) hab)

end MFAtlasBdStep

/-- The canonical face map on total complexes `relDiag X → bdDiag T` from a diagram hom. -/
def diagramFaceMap {S T : Type} [PartialOrder S] [Fintype S] [DecidableEq S]
    [PartialOrder T] [Fintype T] [DecidableEq T] {R : Type} [CommRing R]
    (F : HA.Diagram R S) (G : HA.Diagram R T)
    (f : S → T) (hf : StrictMono f)
    (h : HA.DiagramHom F (FA.AugmentedFlow.comapDiagram f hf
      (FA.AugmentedFlow.shiftDiagram (-1) G))) :
    HA.totalDiagram F ⟶ FA.AugmentedFlow.shiftCx (-1) (HA.totalDiagram G) :=
  HA.totalMap h ≫ FA.AugmentedFlow.reindexTotal f hf
      (FA.AugmentedFlow.shiftDiagram (-1) G) ≫
    FA.AugmentedFlow.totalShift (-1) G

/-- The canonical face pushforward `(7.3.7)`: through the boundary of `T` and then into the
relative complex. -/
def diagramFacePush {S T : Type} [PartialOrder S] [Fintype S] [DecidableEq S]
    [PartialOrder T] [Fintype T] [DecidableEq T] {R : Type} [CommRing R]
    (F : HA.Diagram R S) (Gbd Grel : HA.Diagram R T)
    (f : S → T) (hf : StrictMono f)
    (h : HA.DiagramHom F (FA.AugmentedFlow.comapDiagram f hf
      (FA.AugmentedFlow.shiftDiagram (-1) Gbd)))
    (bdArrow : HA.DiagramHom Gbd Grel) :
    HA.totalDiagram F ⟶ FA.AugmentedFlow.shiftCx (-1) (HA.totalDiagram Grel) :=
  diagramFaceMap F Gbd f hf h ≫ FA.AugmentedFlow.shiftMap (HA.totalMap bdArrow) (-1)

/-- The canonical product map `(7.3.6)` through the boundary of `T`. -/
def diagramProdMap {S₁ S₂ T : Type} [PartialOrder S₁] [Fintype S₁] [DecidableEq S₁]
    [PartialOrder S₂] [Fintype S₂] [DecidableEq S₂]
    [PartialOrder T] [Fintype T] [DecidableEq T] {R : Type} [CommRing R]
    (FX : HA.Diagram R S₁) (FY : HA.Diagram R S₂) (Gbd : HA.Diagram R T)
    (f : S₁ × S₂ → T) (hf : StrictMono f)
    (h : HA.DiagramHom ((FX).tensor (FY)) (FA.AugmentedFlow.comapDiagram f hf
      (FA.AugmentedFlow.shiftDiagram (-1) Gbd)))
    (hez : HA.EZCommutes FX FY) :
    HA.tensorCx (HA.totalDiagram FX) (HA.totalDiagram FY) ⟶
      FA.AugmentedFlow.shiftCx (-1) (HA.totalDiagram Gbd) :=
  HA.ezArrow hez ≫ HA.totalMap h ≫ FA.AugmentedFlow.reindexTotal f hf
      (FA.AugmentedFlow.shiftDiagram (-1) Gbd) ≫
    FA.AugmentedFlow.totalShift (-1) Gbd

/-- The canonical product pushforward `(7.3.6)` into the relative complex. -/
def diagramProdPush {S₁ S₂ T : Type} [PartialOrder S₁] [Fintype S₁] [DecidableEq S₁]
    [PartialOrder S₂] [Fintype S₂] [DecidableEq S₂]
    [PartialOrder T] [Fintype T] [DecidableEq T] {R : Type} [CommRing R]
    (FX : HA.Diagram R S₁) (FY : HA.Diagram R S₂) (Gbd Grel : HA.Diagram R T)
    (f : S₁ × S₂ → T) (hf : StrictMono f)
    (h : HA.DiagramHom ((FX).tensor (FY)) (FA.AugmentedFlow.comapDiagram f hf
      (FA.AugmentedFlow.shiftDiagram (-1) Gbd)))
    (hez : HA.EZCommutes FX FY) (bdArrow : HA.DiagramHom Gbd Grel) :
    HA.tensorCx (HA.totalDiagram FX) (HA.totalDiagram FY) ⟶
      FA.AugmentedFlow.shiftCx (-1) (HA.totalDiagram Grel) :=
  diagramProdMap FX FY Gbd f hf h hez ≫
    FA.AugmentedFlow.shiftMap (HA.totalMap bdArrow) (-1)

/-- The canonical obstruction face map `(7.3.7)`. -/
def diagramObsFace {S T : Type} [PartialOrder S] [Fintype S] [DecidableEq S]
    [PartialOrder T] [Fintype T] [DecidableEq T] {R : Type} [CommRing R]
    (F : HA.Diagram R S) (G : HA.Diagram R T) (f : S → T) (hf : StrictMono f)
    (h : HA.DiagramHom F (FA.AugmentedFlow.comapDiagram f hf G)) :
    HA.totalDiagram F ⟶ HA.totalDiagram G :=
  HA.totalMap h ≫ FA.AugmentedFlow.reindexTotal f hf G

/-- The canonical obstruction product map `(7.3.8)`. -/
def diagramObsProd {S₁ S₂ T : Type} [PartialOrder S₁] [Fintype S₁] [DecidableEq S₁]
    [PartialOrder S₂] [Fintype S₂] [DecidableEq S₂]
    [PartialOrder T] [Fintype T] [DecidableEq T] {R : Type} [CommRing R]
    (FX : HA.Diagram R S₁) (FY : HA.Diagram R S₂) (G : HA.Diagram R T)
    (f : S₁ × S₂ → T) (hf : StrictMono f)
    (h : HA.DiagramHom ((FX).tensor (FY)) (FA.AugmentedFlow.comapDiagram f hf G))
    (hez : HA.EZCommutes FX FY) :
    HA.tensorCx (HA.totalDiagram FX) (HA.totalDiagram FY) ⟶ HA.totalDiagram G :=
  HA.ezArrow hez ≫ HA.totalMap h ≫ FA.AugmentedFlow.reindexTotal f hf G

end AtlasStep

/-! ### Diagram-level canonical product steps -/

section AtlasProdStep
variable {X1 X2 X3 : Type} [TopologicalSpace X1] [CompactSpace X1] [T2Space X1]
  [TopologicalSpace X2] [CompactSpace X2] [T2Space X2]
  [TopologicalSpace X3] [CompactSpace X3] [T2Space X3]
  {ι1 ι2 ι3 : Type} [DecidableEq ι1] [Fintype ι1] [DecidableEq ι2] [Fintype ι2]
  [DecidableEq ι3] [Fintype ι3]
  {d1 d2 d3 : ℤ} {A1 : GA.Atlas X1 ι1 d1} {A2 : GA.Atlas X2 ι2 d2} {A3 : GA.Atlas X3 ι3 d3}
  {I1 I2 I3 : Type} {Y1 : MFSet I1} {Y2 : MFSet I2} {Y3 : MFSet I3} {Jdx1 Jdx2 Jdx3 : Type}
  {R : Type} [CommRing R]
  {units1 : GA.UnitsAt A1.lab R} {units2 : GA.UnitsAt A2.lab R} {units3 : GA.UnitsAt A3.lab R}

/-- The canonical product steps over all pairs of terms. -/
abbrev ProdStepFamily (A1 : GA.Atlas X1 ι1 d1) (A2 : GA.Atlas X2 ι2 d2) (A3 : GA.Atlas X3 ι3 d3)
    (Y3 : MFSet I3) (Jdx1 Jdx2 Jdx3 R : Type) [CommRing R] (j : ι1 ⊕ ι2 → ι3)
    (hj : Function.Injective j) (New : Type) [Fintype New] :=
  ∀ (U₁ V₁ : Finset ι1), U₁ ≤ V₁ → ∀ (U₂ V₂ : Finset ι2), U₂ ≤ V₂ →
    StepData R Y3 Y3 (Jdx1 ⊕ₗ Jdx2) Jdx3 (↥(VA.deform A1 U₁ V₁) × ↥(VA.deform A2 U₂ V₂))
      ↥(VA.deform A3 ((VA.productIndex U₁ U₂).map (⟨j, hj⟩ : ι1 ⊕ ι2 ↪ ι3))
        ((VA.productIndex V₁ V₂).map (⟨j, hj⟩ : ι1 ⊕ ι2 ↪ ι3)))
      (prodSub (VA.supp A1 U₁ V₁ (VA.fullSupport X1))ᶜ (VA.supp A2 U₂ V₂ (VA.fullSupport X2))ᶜ)
      (VA.supp A3 ((VA.productIndex U₁ U₂).map (⟨j, hj⟩ : ι1 ⊕ ι2 ↪ ι3))
        ((VA.productIndex V₁ V₂).map (⟨j, hj⟩ : ι1 ⊕ ι2 ↪ ι3)) (VA.fullSupport X3))ᶜ
      ((CellSteps.obsSpace A1.lab).prod (CellSteps.obsSpace A2.lab))
      (CellSteps.obsSpace A3.lab) New

/-- A canonical product of two `MFAtlasAssembly` diagrams into a third one along an injection
`j` of the atlas index sets: the terms are pinned to the canonical product formula of the steps
`step`, with signs `ε`, and the naturality is kept as data. -/
structure MFAtlasProdStep (src1 : MFAtlasAssembly A1 Y1 Jdx1 R units1)
    (src2 : MFAtlasAssembly A2 Y2 Jdx2 R units2) (tgt : MFAtlasAssembly A3 Y3 Jdx3 R units3)
    (j : ι1 ⊕ ι2 → ι3) (hj : Function.Injective j)
    (μ : (Y1.toFaceIndex.prod Y2.toFaceIndex).Hom Y3.toFaceIndex) (hμ : μ.Valid)
    {New : Type} [Fintype New] (step : ProdStepFamily A1 A2 A3 Y3 Jdx1 Jdx2 Jdx3 R j hj New)
    (ε : ℕ → R) where
  hmono : StrictMono (fun p : Finset ι1 × Finset ι2 =>
    (VA.productIndex p.1 p.2).map (⟨j, hj⟩ : ι1 ⊕ ι2 ↪ ι3))
  term : ∀ (U₁ V₁ : Finset ι1) (h₁ : U₁ ≤ V₁) (U₂ V₂ : Finset ι2) (h₂ : U₂ ≤ V₂),
    ProdStepFormula μ hμ A1.lab A2.lab A3.lab (step U₁ V₁ h₁ U₂ V₂ h₂)
      (src1.term U₁ V₁).rel (src2.term U₂ V₂).rel
      (tgt.term ((VA.productIndex U₁ U₂).map (⟨j, hj⟩ : ι1 ⊕ ι2 ↪ ι3))
        ((VA.productIndex V₁ V₂).map (⟨j, hj⟩ : ι1 ⊕ ι2 ↪ ι3))).rel
      (src1.term U₁ V₁).act (src2.term U₂ V₂).act (tgt.term _ _).act
      (d1 + (GA.dimE A1.lab Finset.univ : ℤ)) (d2 + (GA.dimE A2.lab Finset.univ : ℤ))
      (d3 + (GA.dimE A3.lab Finset.univ : ℤ)) ε
  obj : ∀ (a b : Finset ι1 × Finset ι2) (h : a ≤ b),
    (src1.relDiag.tensor src2.relDiag).obj a b h ⟶
      tgt.relDiag.obj ((VA.productIndex a.1 a.2).map (⟨j, hj⟩ : ι1 ⊕ ι2 ↪ ι3))
        ((VA.productIndex b.1 b.2).map (⟨j, hj⟩ : ι1 ⊕ ι2 ↪ ι3)) (hmono.monotone h)
  obj_eq : ∀ (a b : Finset ι1 × Finset ι2) (h : a ≤ b),
    obj a b h = HA.tensorMap (src1.relIso a.1 b.1 h.1).hom (src2.relIso a.2 b.2 h.2).hom ≫
      (term a.1 b.1 h.1 a.2 b.2 h.2).comp ≫ (tgt.relIso _ _ (hmono.monotone h)).inv
  naturality : ∀ {a b c e : Finset ι1 × Finset ι2} (h : a ≤ b) (i : c ≤ e) (l : a ≤ c)
      (r : e ≤ b),
    (src1.relDiag.tensor src2.relDiag).map h i l r ≫ obj c e i =
      obj a b h ≫ tgt.relDiag.map (hmono.monotone h) (hmono.monotone i) (hmono.monotone l)
        (hmono.monotone r)

namespace MFAtlasProdStep

variable {src1 : MFAtlasAssembly A1 Y1 Jdx1 R units1} {src2 : MFAtlasAssembly A2 Y2 Jdx2 R units2}
  {tgt : MFAtlasAssembly A3 Y3 Jdx3 R units3} {j : ι1 ⊕ ι2 → ι3} {hj : Function.Injective j}
  {μ : (Y1.toFaceIndex.prod Y2.toFaceIndex).Hom Y3.toFaceIndex} {hμ : μ.Valid}
  {New : Type} [Fintype New] {step : ProdStepFamily A1 A2 A3 Y3 Jdx1 Jdx2 Jdx3 R j hj New}
  {ε : ℕ → R}

/-- The diagram map on the product diagram underlying a `MFAtlasProdStep`. -/
def hom (s : MFAtlasProdStep src1 src2 tgt j hj μ hμ step ε) :
    HA.DiagramHom (src1.relDiag.tensor src2.relDiag)
      (FA.AugmentedFlow.comapDiagram (fun p : Finset ι1 × Finset ι2 =>
        (VA.productIndex p.1 p.2).map (⟨j, hj⟩ : ι1 ⊕ ι2 ↪ ι3)) s.hmono tgt.relDiag) where
  app a b h := s.obj a b h
  naturality h i l r := s.naturality h i l r

/-- The total map `hocolim ⊗ hocolim ⟶ hocolim`, through the Eilenberg--Zilber map (A.7.2). -/
def total (s : MFAtlasProdStep src1 src2 tgt j hj μ hμ step ε) :
    HA.tensorCx src1.virtualRel src2.virtualRel ⟶ tgt.virtualRel :=
  HA.ezArrow (ImplicitAtlas.Full.XP.diagram_ez_commutes_proved R _ _ src1.relDiag src2.relDiag) ≫
    HA.totalMap s.hom ≫
    FA.AugmentedFlow.reindexTotal (fun p : Finset ι1 × Finset ι2 =>
      (VA.productIndex p.1 p.2).map (⟨j, hj⟩ : ι1 ⊕ ι2 ↪ ι3)) s.hmono tgt.relDiag

end MFAtlasProdStep

end AtlasProdStep

/-! ### Elementary lemmas used in the pinning fields -/

section PinningLemmas
open ImplicitAtlas.Full.FA

/-- `restrIdx` is injective: it only restricts the `OccursAbove` proof of a corner slot. -/
theorem restrIdx_injective {Z : FA.SemiBase.{0}} {P : FA.Generators.{0,0} Z}
    {D : FA.FlowCategoryDiagram Z P} (Abar : FA.FlowTriple P → Type)
    {t : FA.FlowTriple P} {s s' : D.X.Strata t} (h : s ≤ s') :
    Function.Injective (FA.restrIdx (D := D) (Abar := Abar) (t := t) (s := s) (s' := s') h) := by
  intro a b hab
  rcases a with ⟨⟨x, hx⟩, ax⟩
  rcases b with ⟨⟨y, hy⟩, ay⟩
  simp only [FA.restrIdx] at hab
  injection hab with h1 h2
  injection h1 with hxy
  subst hxy
  refine Sigma.ext rfl ?_
  simpa using h2

/-- If a pair `(s',u')` above `(s,u)` is not a top pair, then `(s,u)` is not a top pair. -/
theorem not_topPair_of_not_topPair {Z : FA.SemiBase.{0}} {P : FA.Generators.{0,0} Z}
    {W : FA.FModule TopCat.{0} P} {t : FA.FlowTriple P}
    {s u s' u' : FA.FModule.Strata W t} (h : s ≤ u) (i : s' ≤ u')
    (l : s ≤ s') (r : u' ≤ u)
    (hnt : ¬ (s'.codim = 0 ∧ u'.codim = 0)) :
    ¬ (s.codim = 0 ∧ u.codim = 0) := by
  rintro ⟨hs, hu⟩
  apply hnt
  have h1 : s'.codim ≤ s.codim := FA.FModule.Strata.codim_antitone l
  have h2 : u'.codim ≤ s'.codim := FA.FModule.Strata.codim_antitone i
  exact ⟨by omega, by omega⟩

/-- The corner inclusion of a face is injective. -/
theorem faceIdx_injective {Z : FA.SemiBase.{0}} {P : FA.Generators.{0,0} Z}
    {D : FA.FlowCategoryDiagram Z P} {Abar : FA.CornerAtlas D} [∀ t, Finite (Abar.index t)]
    {R : Type} [CommRing R] (geom : FA.AugmentedFlow.AugmentationData Abar R)
    {T X : FA.FlowTriple P} (d : FA.FaceDatum T X) (u : D.X.Strata X) :
    Function.Injective (FA.faceIdx Abar.index d u) := fun _ _ h =>
  (FA.AugmentedFlow.faceRestrMap geom d (le_refl u)).idx.injective (Subtype.ext h)

/-- A face stratum is never the top pair. -/
theorem not_topPair_faceStratum {Z : FA.SemiBase.{0}} {P : FA.Generators.{0,0} Z}
    {D : FA.FlowCategoryDiagram Z P} {T X : FA.FlowTriple P} (d : FA.FaceDatum T X)
    (s u : D.X.Strata X) :
    ¬ ((FA.faceStratum D.X d s).codim = 0 ∧ (FA.faceStratum D.X d u).codim = 0) := by
  rintro ⟨h, -⟩
  rw [FA.AugmentedFlow.codim_faceStratum] at h
  omega

/-- A product stratum is never the top pair. -/
theorem not_topPair_prodStratum {Z : FA.SemiBase.{0}} {P : FA.Generators.{0,0} Z}
    {D : FA.FlowCategoryDiagram Z P} {T X X' : FA.FlowTriple P} (d : FA.ProdDatum T X X')
    (s u : D.X.Strata X) (s' u' : D.X.Strata X') :
    ¬ ((FA.prodStratum D.X d s s').codim = 0 ∧ (FA.prodStratum D.X d u u').codim = 0) := by
  rintro ⟨h, -⟩
  rw [FA.AugmentedFlow.codim_prodStratum] at h
  omega

/-- The MF-set morphism of a face datum, taken from a choice for the faces of every triple. -/
def faceMorAt {Z : FA.SemiBase} {P : FA.Generators Z} {D : FA.FlowCategoryDiagram Z P}
    (Y : MFFModule D)
    (μ : ∀ (t : FA.FlowTriple P) (k : Fin (t.n + 1)) (h0 : 0 < k.val) (hn : k.val < t.n),
      (Y.mf (t.omit k h0 hn)).toFaceIndex.Hom (Y.mf t).toFaceIndex)
    (hμ : ∀ t k h0 hn, (μ t k h0 hn).Valid) {T X : FA.FlowTriple P} (d : FA.FaceDatum T X) :
    {φ : (Y.mf X).toFaceIndex.Hom (Y.mf T).toFaceIndex // φ.Valid} := by
  obtain ⟨k, h0, hn, rfl⟩ := d
  exact ⟨μ T k h0 hn, hμ T k h0 hn⟩

/-- The MF-set morphism of a product datum, taken from a choice for the products of every
triple. -/
def prodMorAt {Z : FA.SemiBase} {P : FA.Generators Z} {D : FA.FlowCategoryDiagram Z P}
    (Y : MFFModule D)
    (μ : ∀ (t : FA.FlowTriple P) (k : Fin (t.n + 1)) (q : P.gen (Z.vertexAt t.σ k))
      (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q)
      (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q),
      ((Y.mf (t.left k q hl)).toFaceIndex.prod (Y.mf (t.right k q hr)).toFaceIndex).Hom
        (Y.mf t).toFaceIndex)
    (hμ : ∀ t k q hl hr, (μ t k q hl hr).Valid) {T X X' : FA.FlowTriple P}
    (d : FA.ProdDatum T X X') :
    {φ : ((Y.mf X).toFaceIndex.prod (Y.mf X').toFaceIndex).Hom (Y.mf T).toFaceIndex // φ.Valid} := by
  obtain ⟨k, q, hl, hr, rfl, rfl⟩ := d
  exact ⟨μ T k q hl hr, hμ T k q hl hr⟩

end PinningLemmas



section NewResolution
variable {Z : FA.SemiBase.{0}} {P : FA.Generators.{0,0} Z} {H : Type} [Group H]
variable (E : FA.EquivariantFlowCategoryDiagram Z P H)
  (A : FA.EquivariantCornerAtlas E) (ω : FA.CornerAtlas.EquivariantCoherentOrientation E A)
  (R : Type) [CommRing R]

/-- §8.7.4: the additional choices of saturated MF and circle-MF F-modules on
the pullback to a simplex, with the support and monomorphic boundary data of
Proposition 8.7.11. This is the geometric choice, not the existence proposition.

Not yet pinned: the face and product maps of the F-modules `relative`, `boundary`,
`obstruction`, the transition maps of `relDiag`, `bdDiag`, `obsDiag`, and `bdNatural` are free
data.  Do not attempt `FA.boundaryLifting`/`FA.hornLifting` for these cells before they are
pinned to the maps of §7.3. -/
structure MFAugmentedResolutionCell (n : ℕ) extends FA.ResolutionAtlasData E A ω n where
  Y : MFFModule (FA.ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram
  Ycirc : CircleMFFModule (FA.ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram
  toOrd : FA.FModule.Hom Ycirc.toFModule Y.toFModule
  /-- over every `(σ,p,q)` the map `Y^{S¹} → Y` is a morphism of MF-sets (forgetting `S¹`) -/
  toOrdMem : ∀ t, ∃ ψ : (Ycirc.mf t).M.toFaceIndex.Hom (Y.mf t).toFaceIndex, ψ.Valid ∧
    ∀ j x, Y.point t (toOrd.app t ((Ycirc.point t).symm ⟨j, x⟩)) = ⟨ψ.toFun j, ψ.cellMap j x⟩
  support : ∀ t, Nonempty (Y.Idx t) ↔ (FA.ResolutionPullback.diagram E toSemiMap.toHom).X.Supp t
  supportCircle : ∀ t, Nonempty (Ycirc.Idx t) ↔ (FA.ResolutionPullback.diagram E toSemiMap.toHom).X.Supp t
  saturated : ∀ t, (Y.mf t).toFaceIndex.IsSaturated
  saturatedCircle : ∀ t, (Ycirc.mf t).IsSaturated
  monoOrd : ∀ (t : FA.FlowTriple _) (h : Y.toFModule.Supp t)
    [Limits.HasColimit (Y.toFModule.boundaryDiagram t h)],
    Function.Injective ⇑(Y.toFModule.boundaryMap t h)
  monoCircle : ∀ (t : FA.FlowTriple _) (h : Ycirc.toFModule.Supp t) (hb : Ycirc.bundle.Supp t)
    [Limits.HasColimit (Ycirc.toFModule.boundaryDiagram t h)]
    [Limits.HasColimit (Ycirc.bundle.boundaryDiagram t hb)],
    principalMono ⇑(Ycirc.toFModule.boundaryMap t h) ⇑(Ycirc.bundle.boundaryMap t hb)
  subAtlas : FA.CornerAtlas (FA.ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram
  subIndex : ∀ t, subAtlas.index t ≃ ↥(B t)
  [subFinite : ∀ t, Finite (subAtlas.index t)]
  subChart : ∀ t s (J : Finset (FA.cornerIndex (FA.ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram subAtlas.index t s)),
    (subAtlas.atlas t s).atlas.charts.space J ≃ₜ
      ((FA.ResolutionPullback.atlas A toSemiMap.toHom).atlas t s).atlas.charts.space
        (J.image (fun a => ⟨a.1, (subIndex a.1.1.triple a.2).val⟩))
  subRestr : ∀ t s,
    FA.IsRestriction (subAtlas.atlas t s).atlas.toPre ((FA.ResolutionPullback.atlas A toSemiMap.toHom).atlas t s).atlas.toPre
      (fun a => ⟨a.1, (subIndex a.1.1.triple a.2).val⟩)
      (fun x y => x = y) (subChart t s)
  -- (7.3.3)--(7.3.9): the fixed simplicial obstruction cycles are those of `geom`.
  -- Geometric corner identifications and fixed singular simplicial obstruction cycles.
  geom : FA.AugmentedFlow.AugmentationData subAtlas R
  localModel : ∀ (t : FA.FlowTriple _) (s u : (FA.ResolutionPullback.diagram E toSemiMap.toHom).X.Strata t) (h : s ≤ u),
    MFAtlasAssembly (FA.AugmentedFlow.closedA geom t h) (Y.mf t)
      (implicitAtlasIndex (FA.ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram subAtlas.index t) R (geom.units t u)
  obsModel : ∀ (t : FA.FlowTriple _) (u : (FA.ResolutionPullback.diagram E toSemiMap.toHom).X.Strata t),
    MFObstructionModel (Y.mf t)
      (implicitAtlasIndex (FA.ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram subAtlas.index t) R
      (subAtlas.atlas t u).atlas.lab Finset.univ
  localPush : ∀ t s u (h : s ≤ u), MFLocalPush (localModel t s u h) (obsModel t u)
  /-- (7.3.3) The transition datum for `relDiag` (and for `bdDiag` away from the top pair):
  increasing the stratum is the pushforward along the deformation-space inclusion (6.2.5);
  enlarging the atlas is transport followed by `×[E_{A_{≥u'}\setminus A_{≥u}}]`
  ((4.2.14) and the per-index Eilenberg--Zilber product of §8.7.3); the shift is
  `codim s - codim s'`. -/
  relStep : ∀ {t : FA.FlowTriple _} {s u s' u' : (FA.ResolutionPullback.diagram E toSemiMap.toHom).X.Strata t}
    (h : s ≤ u) (i : s' ≤ u') (l : s ≤ s') (r : u' ≤ u),
    MFAtlasStep (A := FA.AugmentedFlow.closedA geom t h)
      (A' := FA.AugmentedFlow.closedA geom t i)
      (units := geom.units t u) (units' := geom.units t u')
      (src := localModel t s u h) (tgt := localModel t s' u' i)
      (j := fun a => FA.restrIdx (D := (FA.ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram)
        (Abar := subAtlas.index) (t := t) (s := u') (s' := u) r a)
      (hj := restrIdx_injective (D := (FA.ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram)
        (Abar := subAtlas.index) (t := t) (s := u') (s' := u) r)
      ((s.codim : ℤ) - (s'.codim : ℤ))
      (step := fun U V hUV => CellSteps.transStep geom h i l r (Y.mf t) U V hUV _
        (restrIdx_injective (D := (FA.ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram) (Abar := subAtlas.index)
          (t := t) (s := u') (s' := u) r) (fun _ => rfl))
  /-- (7.3.9) The transition datum for `obsDiag`: the obstruction transition map is
  multiplication by the fixed cycle `×[E_{A(t')\setminus A(t)}]` on the new obstruction
  space; the term is not shifted. -/
  obsStep : ∀ {t : FA.FlowTriple _} {s u s' u' : (FA.ResolutionPullback.diagram E toSemiMap.toHom).X.Strata t}
    (h : s ≤ u) (i : s' ≤ u') (l : s ≤ s') (r : u' ≤ u),
    FixedStepFormula (δ := 0)
      (L := (subAtlas.atlas t u).atlas.lab) (L' := (subAtlas.atlas t u').atlas.lab)
      (step := CellSteps.transObsStep geom h i l r (Y.mf t))
      (M := (obsModel t u).raw) (N := (obsModel t u').raw)
      (act := (obsModel t u).act) (act' := (obsModel t u').act)
      ((GA.dimE (subAtlas.atlas t u).atlas.lab Finset.univ : ℤ))
      ((GA.dimE (subAtlas.atlas t u').atlas.lab Finset.univ : ℤ))
  /-- (7.3.4) The transition datum into the top boundary term `(s',u')` with
  `codim s' = codim u' = 0`: the map from the relative terms is the pushforward into the
  boundary, with shift `codim s`. -/
  bdTopStep : ∀ {t : FA.FlowTriple _} {s u s' u' : (FA.ResolutionPullback.diagram E toSemiMap.toHom).X.Strata t}
    (h : s ≤ u) (i : s' ≤ u') (l : s ≤ s') (r : u' ≤ u),
    ∀ (hnts : ¬ (s.codim = 0 ∧ u.codim = 0)) (hs' : s'.codim = 0), u'.codim = 0 →
    MFAtlasBdStep (A := FA.AugmentedFlow.closedA geom t h)
      (A' := FA.AugmentedFlow.closedA geom t i)
      (units := geom.units t u) (units' := geom.units t u')
      (src := localModel t s u h) (tgt := localModel t s' u' i)
      (j := fun a => FA.restrIdx (D := (FA.ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram)
        (Abar := subAtlas.index) (t := t) (s := u') (s' := u) r a)
      (hj := restrIdx_injective (D := (FA.ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram)
        (Abar := subAtlas.index) (t := t) (s := u') (s' := u) r)
      (s.codim : ℤ)
      (step := fun U V hUV => CellSteps.topStep geom h i (CellSteps.lt_of_top h l hnts hs') r
        (Y.mf t) U V hUV _
        (restrIdx_injective (D := (FA.ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram) (Abar := subAtlas.index)
          (t := t) (s := u') (s' := u) r) (fun _ => rfl))
  -- Second homotopy colimit over the actual stratum poset (7.3.3--5).
  relDiag : ∀ t, HA.Diagram R ((FA.ResolutionPullback.diagram E toSemiMap.toHom).X.Strata t)
  bdDiag : ∀ t, HA.Diagram R ((FA.ResolutionPullback.diagram E toSemiMap.toHom).X.Strata t)
  obsDiag : ∀ t, HA.Diagram R ((FA.ResolutionPullback.diagram E toSemiMap.toHom).X.Strata t)
  relTermIso : ∀ t s u (h : s ≤ u), (relDiag t).obj s u h ≅
    FA.AugmentedFlow.shiftCx (s.codim : ℤ) (localModel t s u h).virtualRel
  bdTermIso : ∀ t s u (h : s ≤ u), (bdDiag t).obj s u h ≅
    (if s.codim = 0 ∧ u.codim = 0 then (localModel t s u h).virtualBd
     else FA.AugmentedFlow.shiftCx (s.codim : ℤ) (localModel t s u h).virtualRel)
  obsTermIso : ∀ t s u (h : s ≤ u), (obsDiag t).obj s u h ≅ (obsModel t u).cx
  pushNat : ∀ t, HA.DiagramHom (FA.AugmentedFlow.shiftDiagram (-t.vdim) (relDiag t)) (obsDiag t)
  pushNat_eq : ∀ t s u (h : s ≤ u), (pushNat t).app s u h =
    FA.AugmentedFlow.shiftMap (relTermIso t s u h).hom (-t.vdim) ≫
      FA.AugmentedFlow.translateShift (localModel t s u h).virtualRel t.vdim (s.codim : ℤ)
        ((subAtlas.atlas t u).baseStrata.dim ⟨s,h⟩)
          (by rw [subAtlas.baseStrata_eq]; exact (FA.ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram.stratification_dim t s) ≫
      (localPush t s u h).push ≫ (obsTermIso t s u h).inv
  bdNatural : ∀ t, HA.DiagramHom (bdDiag t) (relDiag t)
  -- (7.3.3)--(7.3.9): pinning of the transition maps through `relTermIso`, `bdTermIso`,
  -- `obsTermIso` to the canonical term maps.
  /-- (7.3.3) The transition map of `relDiag` is the canonical step: stratum enlargement is
  the pushforward along the deformation-space inclusion (6.2.5), atlas enlargement is
  transport followed by `×[E_{A_{≥u'}\setminus A_{≥u}}]` ((4.2.14) and the per-index
  Eilenberg--Zilber product of §8.7.3), in the chain model (8.7.24); the term is shifted by
  `codim s`. -/
  relPinned : ∀ {t : FA.FlowTriple _} {s u s' u' : (FA.ResolutionPullback.diagram E toSemiMap.toHom).X.Strata t}
    (h : s ≤ u) (i : s' ≤ u') (l : s ≤ s') (r : u' ≤ u),
    let j := fun a => FA.restrIdx (D := (FA.ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram)
      (Abar := subAtlas.index) (t := t) (s := u') (s' := u) r a
    let hj := restrIdx_injective (D := (FA.ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram)
      (Abar := subAtlas.index) (t := t) (s := u') (s' := u) r
    (relTermIso t s u h).inv ≫ (relDiag t).map h i l r ≫ (relTermIso t s' u' i).hom =
      totalAt (A := FA.AugmentedFlow.closedA geom t h)
        (A' := FA.AugmentedFlow.closedA geom t i)
        (units := geom.units t u) (units' := geom.units t u')
        (src := localModel t s u h) (tgt := localModel t s' u' i)
        (j := j) (hj := hj) (δ := (s.codim : ℤ) - (s'.codim : ℤ))
        (relStep h i l r) (s.codim : ℤ) (s'.codim : ℤ) (by ring)
  /-- (7.3.4) Away from the top pair, the `bdDiag` transition is the same canonical step as
  `relDiag`. -/
  bdPinned_nonTop : ∀ {t : FA.FlowTriple _} {s u s' u' : (FA.ResolutionPullback.diagram E toSemiMap.toHom).X.Strata t}
    (h : s ≤ u) (i : s' ≤ u') (l : s ≤ s') (r : u' ≤ u)
    (hnt : ¬ (s'.codim = 0 ∧ u'.codim = 0)),
    let j := fun a => FA.restrIdx (D := (FA.ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram)
      (Abar := subAtlas.index) (t := t) (s := u') (s' := u) r a
    let hj := restrIdx_injective (D := (FA.ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram)
      (Abar := subAtlas.index) (t := t) (s := u') (s' := u) r
    let hnts := not_topPair_of_not_topPair h i l r hnt
    let e_s : (bdDiag t).obj s u h ≅
        FA.AugmentedFlow.shiftCx (s.codim : ℤ) (localModel t s u h).virtualRel :=
      (bdTermIso t s u h).trans (eqToIso (if_neg hnts))
    let e_t : (bdDiag t).obj s' u' i ≅
        FA.AugmentedFlow.shiftCx (s'.codim : ℤ) (localModel t s' u' i).virtualRel :=
      (bdTermIso t s' u' i).trans (eqToIso (if_neg hnt))
    e_s.inv ≫ (bdDiag t).map h i l r ≫ e_t.hom =
      totalAt (A := FA.AugmentedFlow.closedA geom t h)
        (A' := FA.AugmentedFlow.closedA geom t i)
        (units := geom.units t u) (units' := geom.units t u')
        (src := localModel t s u h) (tgt := localModel t s' u' i)
        (j := j) (hj := hj) (δ := (s.codim : ℤ) - (s'.codim : ℤ))
        (relStep h i l r) (s.codim : ℤ) (s'.codim : ℤ) (by ring)
  /-- (7.3.4) Entering the top boundary pair is the canonical pushforward into the boundary;
  the source pair is non-top and the shift is `codim s`. -/
  bdPinned_top : ∀ {t : FA.FlowTriple _} {s u s' u' : (FA.ResolutionPullback.diagram E toSemiMap.toHom).X.Strata t}
    (h : s ≤ u) (i : s' ≤ u') (l : s ≤ s') (r : u' ≤ u)
    (hnts : ¬ (s.codim = 0 ∧ u.codim = 0)) (htop : s'.codim = 0 ∧ u'.codim = 0),
    let j := fun a => FA.restrIdx (D := (FA.ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram)
      (Abar := subAtlas.index) (t := t) (s := u') (s' := u) r a
    let hj := restrIdx_injective (D := (FA.ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram)
      (Abar := subAtlas.index) (t := t) (s := u') (s' := u) r
    let e_s : (bdDiag t).obj s u h ≅
        FA.AugmentedFlow.shiftCx (s.codim : ℤ) (localModel t s u h).virtualRel :=
      (bdTermIso t s u h).trans (eqToIso (if_neg hnts))
    let e_t : (bdDiag t).obj s' u' i ≅ (localModel t s' u' i).virtualBd :=
      (bdTermIso t s' u' i).trans (eqToIso (if_pos htop))
    e_s.inv ≫ (bdDiag t).map h i l r ≫ e_t.hom =
      MFAtlasBdStep.totalAt (A := FA.AugmentedFlow.closedA geom t h)
          (A' := FA.AugmentedFlow.closedA geom t i)
          (units := geom.units t u) (units' := geom.units t u')
          (src := localModel t s u h) (tgt := localModel t s' u' i)
          (j := j) (hj := hj) (δ := (s.codim : ℤ))
          (bdTopStep h i l r hnts htop.1 htop.2) (s.codim : ℤ) 0 (by ring) ≫
        (shiftCxZeroIso (localModel t s' u' i).virtualBd).hom
  /-- (7.3.9) The transition map of `obsDiag` is multiplication by the fixed cycle
  `×[E_{A(t')\setminus A(t)}]` on the new obstruction space. -/
  obsPinned : ∀ {t : FA.FlowTriple _} {s u s' u' : (FA.ResolutionPullback.diagram E toSemiMap.toHom).X.Strata t}
    (h : s ≤ u) (i : s' ≤ u') (l : s ≤ s') (r : u' ≤ u),
    (obsTermIso t s u h).inv ≫ (obsDiag t).map h i l r ≫ (obsTermIso t s' u' i).hom =
      (obsStep h i l r).comp ≫ (shiftCxZeroIso (obsModel t u').cx).hom
  /-- (7.3.5) Away from the top pair, `bdNatural` is the identity between the common
  relative term. -/
  bdNatural_pinned_nonTop : ∀ {t : FA.FlowTriple _} {s u : (FA.ResolutionPullback.diagram E toSemiMap.toHom).X.Strata t}
    (h : s ≤ u) (hnt : ¬ (s.codim = 0 ∧ u.codim = 0)),
    let e_b : (bdDiag t).obj s u h ≅
        FA.AugmentedFlow.shiftCx (s.codim : ℤ) (localModel t s u h).virtualRel :=
      (bdTermIso t s u h).trans (eqToIso (if_neg hnt))
    e_b.inv ≫ (bdNatural t).app s u h ≫ (relTermIso t s u h).hom = 𝟙 _
  /-- (7.3.5) On the top pair, `bdNatural` is the inclusion of the boundary complex. -/
  bdNatural_pinned_top : ∀ {t : FA.FlowTriple _} {s u : (FA.ResolutionPullback.diagram E toSemiMap.toHom).X.Strata t}
    (h : s ≤ u) (htop : s.codim = 0 ∧ u.codim = 0),
    let e_b : (bdDiag t).obj s u h ≅ (localModel t s u h).virtualBd :=
      (bdTermIso t s u h).trans (eqToIso (if_pos htop))
    let e_r : (relDiag t).obj s u h ≅ (localModel t s u h).virtualRel :=
      (relTermIso t s u h).trans
        (eqToIso (congrArg (fun k : ℤ => FA.AugmentedFlow.shiftCx k (localModel t s u h).virtualRel)
          (by omega : (s.codim : ℤ) = 0))) |>.trans (shiftCxZeroIso _)
    e_b.inv ≫ (bdNatural t).app s u h ≫ e_r.hom =
      HA.totalMap (localModel t s u h).bdArrow
  /-- The product atlas of Definition 6.3.2 for every product decomposition. -/
  productInput : ∀ {T X Y : FA.FlowTriple (FA.Generators.pullback toSemiMap.toHom P)}
    (d : FA.ProdDatum T X Y), FA.AugmentedFlow.ProductInput geom d
  /-- The Eilenberg--Zilber compatibility of the relative diagrams (Appendix A.7). -/
  relEZ : ∀ {T X Y : FA.FlowTriple (FA.Generators.pullback toSemiMap.toHom P)}
    (d : FA.ProdDatum T X Y), HA.EZCommutes (relDiag X) (relDiag Y)
  /-- The Eilenberg--Zilber compatibility of the obstruction diagrams. -/
  obsEZ : ∀ {T X Y : FA.FlowTriple (FA.Generators.pullback toSemiMap.toHom P)}
    (d : FA.ProdDatum T X Y), HA.EZCommutes (obsDiag X) (obsDiag Y)
  /-- (7.3.7), (8.7.14) The face map of the relative diagrams into the shifted boundary
  diagram, with component formula: atlas face transport, `×[E_{new indices}]`, and the
  MF-set face morphism; degree `+1` (term shift `-1`), sign `geom.faceSign d s u`. -/
  faceHom : ∀ {T X : FA.FlowTriple (FA.Generators.pullback toSemiMap.toHom P)}
    (d : FA.FaceDatum T X),
    HA.DiagramHom (relDiag X)
      (FA.AugmentedFlow.comapDiagram
        (FA.faceStratum (W := (FA.ResolutionPullback.diagram E toSemiMap.toHom).X) d)
        (FA.AugmentedFlow.faceStratum_strictMono
          (D := (FA.ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram) d)
        (FA.AugmentedFlow.shiftDiagram (-1) (bdDiag T)))
  /-- (7.3.6), (8.7.15) The product map of the relative diagrams into the shifted boundary
  diagram, with component formula: exterior product on disjoint indices, product atlas
  (Def. 6.3.2), MF-set product morphism; degree `+1`, Koszul sign of `shiftedProd`,
  orientation sign from the product input. -/
  prodHom : ∀ {T X Y : FA.FlowTriple (FA.Generators.pullback toSemiMap.toHom P)}
    (d : FA.ProdDatum T X Y),
    HA.DiagramHom ((relDiag X).tensor (relDiag Y))
      (FA.AugmentedFlow.comapDiagram
        (fun p : (FA.ResolutionPullback.diagram E toSemiMap.toHom).X.Strata X × (FA.ResolutionPullback.diagram E toSemiMap.toHom).X.Strata Y =>
          FA.prodStratum (W := (FA.ResolutionPullback.diagram E toSemiMap.toHom).X) d p.1 p.2)
        (FA.AugmentedFlow.prodStratum_strictMono
          (D := (FA.ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram) d)
        (FA.AugmentedFlow.shiftDiagram (-1) (bdDiag T)))
  /-- (7.3.7) The face map of the obstruction diagrams; sign `geom.obsFaceSign`. -/
  obsFaceHom : ∀ {T X : FA.FlowTriple (FA.Generators.pullback toSemiMap.toHom P)}
    (d : FA.FaceDatum T X),
    HA.DiagramHom (obsDiag X)
      (FA.AugmentedFlow.comapDiagram
        (FA.faceStratum (W := (FA.ResolutionPullback.diagram E toSemiMap.toHom).X) d)
        (FA.AugmentedFlow.faceStratum_strictMono
          (D := (FA.ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram) d)
        (obsDiag T))
  /-- (7.3.8) The product map of the obstruction diagrams; sign `ProductInput.obsSign`. -/
  obsProdHom : ∀ {T X Y : FA.FlowTriple (FA.Generators.pullback toSemiMap.toHom P)}
    (d : FA.ProdDatum T X Y),
    HA.DiagramHom ((obsDiag X).tensor (obsDiag Y))
      (FA.AugmentedFlow.comapDiagram
        (fun p : (FA.ResolutionPullback.diagram E toSemiMap.toHom).X.Strata X × (FA.ResolutionPullback.diagram E toSemiMap.toHom).X.Strata Y =>
          FA.prodStratum (W := (FA.ResolutionPullback.diagram E toSemiMap.toHom).X) d p.1 p.2)
        (FA.AugmentedFlow.prodStratum_strictMono
          (D := (FA.ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram) d)
        (obsDiag T))
  -- (7.3.6)--(7.3.8): the face and product maps are pinned to the canonical steps.
  /-- (8.7.14): one MF-set morphism for every face, shared by all the face data. -/
  faceMor : ∀ (t : FA.FlowTriple (FA.Generators.pullback toSemiMap.toHom P)) (k : Fin (t.n + 1))
    (h0 : 0 < k.val) (hn : k.val < t.n),
    (Y.mf (t.omit k h0 hn)).toFaceIndex.Hom (Y.mf t).toFaceIndex
  faceMor_spec : ∀ t k h0 hn, (faceMor t k h0 hn).Valid ∧ ∀ j x,
    Y.point t (Y.toFModuleData.face t k h0 hn ((Y.point (t.omit k h0 hn)).symm ⟨j, x⟩)) =
      ⟨(faceMor t k h0 hn).toFun j, (faceMor t k h0 hn).cellMap j x⟩
  /-- (8.7.15): one MF-set morphism for every product, shared by all the product data. -/
  prodMor : ∀ (t : FA.FlowTriple (FA.Generators.pullback toSemiMap.toHom P)) (k : Fin (t.n + 1))
    (q : (FA.Generators.pullback toSemiMap.toHom P).gen (FA.SemiBase.vertexAt _ t.σ k))
    (hl : 0 < k.val ∨ (FA.Generators.pullback toSemiMap.toHom P).action _ t.p <
      (FA.Generators.pullback toSemiMap.toHom P).action _ q)
    (hr : k.val < t.n ∨ (FA.Generators.pullback toSemiMap.toHom P).action _ q <
      (FA.Generators.pullback toSemiMap.toHom P).action _ t.q),
    ((Y.mf (t.left k q hl)).toFaceIndex.prod (Y.mf (t.right k q hr)).toFaceIndex).Hom
      (Y.mf t).toFaceIndex
  prodMor_spec : ∀ t k q hl hr, (prodMor t k q hl hr).Valid ∧ ∀ i j x y,
    Y.point t (Y.toFModuleData.prod t k q hl hr ((ImplicitAtlas.Full.FA.TopCat.tensorHomeo
        (Y.toFModuleData.obj (t.left k q hl)) (Y.toFModuleData.obj (t.right k q hr))).symm
        ⟨(Y.point (t.left k q hl)).symm ⟨i, x⟩, (Y.point (t.right k q hr)).symm ⟨j, y⟩⟩)) =
      ⟨(prodMor t k q hl hr).toFun (i, j), (prodMor t k q hl hr).cellMap (i, j) (x, y)⟩
  /-- (7.3.7) The canonical relative face step: transport along the face of the atlas, `×[E_α]`
  for the new indices, and the MF-set face morphism; no shift of the term. -/
  relFaceStep : ∀ {T X : FA.FlowTriple (FA.Generators.pullback toSemiMap.toHom P)}
    (d : FA.FaceDatum T X) (s u : (FA.ResolutionPullback.diagram E toSemiMap.toHom).X.Strata X) (h : s ≤ u),
    MFAtlasStep (A := FA.AugmentedFlow.closedA geom X h)
      (A' := FA.AugmentedFlow.closedA geom T (FA.faceStratum_mono (FA.ResolutionPullback.diagram E toSemiMap.toHom).X d h))
      (units := geom.units X u) (units' := geom.units T (FA.faceStratum (FA.ResolutionPullback.diagram E toSemiMap.toHom).X d u))
      (src := localModel X s u h)
      (tgt := localModel T (FA.faceStratum (FA.ResolutionPullback.diagram E toSemiMap.toHom).X d s) (FA.faceStratum (FA.ResolutionPullback.diagram E toSemiMap.toHom).X d u)
        (FA.faceStratum_mono (FA.ResolutionPullback.diagram E toSemiMap.toHom).X d h))
      (j := FA.faceIdx (D := (FA.ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram) subAtlas.index d u)
      (hj := faceIdx_injective geom d u) 0
      (step := fun U V hUV => CellSteps.faceStep geom d h (Y.mf X) (Y.mf T)
        (faceMorAt Y faceMor (fun t k h0 hn => (faceMor_spec t k h0 hn).1) d).1
        (faceMorAt Y faceMor (fun t k h0 hn => (faceMor_spec t k h0 hn).1) d).2
        U V hUV _ (faceIdx_injective geom d u) (fun _ => rfl))
  /-- (7.3.7) `faceHom` is the canonical face step into the boundary of `T`. -/
  faceHom_pinned : ∀ {T X : FA.FlowTriple (FA.Generators.pullback toSemiMap.toHom P)}
    (d : FA.FaceDatum T X) (s u : (FA.ResolutionPullback.diagram E toSemiMap.toHom).X.Strata X) (h : s ≤ u),
    (faceHom d).app s u h =
      (relTermIso X s u h).hom ≫
        totalAt (A := FA.AugmentedFlow.closedA geom X h)
          (A' := FA.AugmentedFlow.closedA geom T (FA.faceStratum_mono (FA.ResolutionPullback.diagram E toSemiMap.toHom).X d h))
          (units := geom.units X u) (units' := geom.units T (FA.faceStratum (FA.ResolutionPullback.diagram E toSemiMap.toHom).X d u))
          (src := localModel X s u h)
          (tgt := localModel T (FA.faceStratum (FA.ResolutionPullback.diagram E toSemiMap.toHom).X d s) (FA.faceStratum (FA.ResolutionPullback.diagram E toSemiMap.toHom).X d u)
            (FA.faceStratum_mono (FA.ResolutionPullback.diagram E toSemiMap.toHom).X d h))
          (j := FA.faceIdx (D := (FA.ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram) subAtlas.index d u)
          (hj := faceIdx_injective geom d u) (δ := 0) (relFaceStep d s u h)
          (s.codim : ℤ) (s.codim : ℤ) (by ring) ≫
        FA.AugmentedFlow.shiftCast (-1) ((FA.faceStratum (FA.ResolutionPullback.diagram E toSemiMap.toHom).X d s).codim : ℤ) (s.codim : ℤ)
          (by rw [FA.AugmentedFlow.codim_faceStratum]; push_cast; ring) _ ≫
        FA.AugmentedFlow.shiftMap
          ((bdTermIso T (FA.faceStratum (FA.ResolutionPullback.diagram E toSemiMap.toHom).X d s) (FA.faceStratum (FA.ResolutionPullback.diagram E toSemiMap.toHom).X d u)
              (FA.faceStratum_mono (FA.ResolutionPullback.diagram E toSemiMap.toHom).X d h)).trans
            (eqToIso (if_neg (not_topPair_faceStratum d s u)))).inv (-1)
  /-- (7.3.6) The canonical relative product step: exterior product, product atlas
  (Def. 6.3.2), `×[E_α]` for the new indices, and the MF-set product morphism. -/
  relProdStep : ∀ {T X X' : FA.FlowTriple (FA.Generators.pullback toSemiMap.toHom P)}
    (d : FA.ProdDatum T X X') (sX uX : (FA.ResolutionPullback.diagram E toSemiMap.toHom).X.Strata X) (hX : sX ≤ uX)
    (sY uY : (FA.ResolutionPullback.diagram E toSemiMap.toHom).X.Strata X') (hY : sY ≤ uY),
    MFAtlasProdStep (localModel X sX uX hX) (localModel X' sY uY hY)
      (localModel T (FA.prodStratum (FA.ResolutionPullback.diagram E toSemiMap.toHom).X d sX sY) (FA.prodStratum (FA.ResolutionPullback.diagram E toSemiMap.toHom).X d uX uY)
        (FA.prodStratum_mono (FA.ResolutionPullback.diagram E toSemiMap.toHom).X d hX hY))
      (FA.prodIdx (D := (FA.ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram) subAtlas.index d uX uY)
      (CellSteps.prodIdx_injective (productInput d) hX hY)
      (prodMorAt Y prodMor (fun t k q hl hr => (prodMor_spec t k q hl hr).1) d).1
      (prodMorAt Y prodMor (fun t k q hl hr => (prodMor_spec t k q hl hr).1) d).2
      (step := fun U₁ V₁ h₁ U₂ V₂ h₂ => CellSteps.prodStep (productInput d) hX hY (Y.mf T)
        U₁ V₁ U₂ V₂ h₁ h₂ _ (CellSteps.prodIdx_injective (productInput d) hX hY) (fun _ => rfl))
      (fun q => ImplicitAtlas.Full.EQ.MFChainOps.Canonical.relProdSign R
        ((subAtlas.atlas X uX).baseStrata.dim ⟨sX, hX⟩)
        ((subAtlas.atlas X' uY).baseStrata.dim ⟨sY, hY⟩)
        (GA.dimE (subAtlas.atlas X uX).atlas.lab Finset.univ)
        (GA.dimE (subAtlas.atlas X' uY).atlas.lab Finset.univ) q X.vdim (sY.codim : ℤ))
  /-- (7.3.6) `prodHom` is the canonical product step into the boundary of `T`, with the Koszul
  sign of the shifts. -/
  prodHom_pinned : ∀ {T X X' : FA.FlowTriple (FA.Generators.pullback toSemiMap.toHom P)}
    (d : FA.ProdDatum T X X') (a b : (FA.ResolutionPullback.diagram E toSemiMap.toHom).X.Strata X × (FA.ResolutionPullback.diagram E toSemiMap.toHom).X.Strata X') (h : a ≤ b),
    (prodHom d).app a b h =
      HA.tensorMap (relTermIso X a.1 b.1 h.1).hom (relTermIso X' a.2 b.2 h.2).hom ≫
        FA.AugmentedFlow.shiftTensor (a.1.codim : ℤ) (a.2.codim : ℤ) _ _ ≫
        FA.AugmentedFlow.shiftMap (relProdStep d a.1 b.1 h.1 a.2 b.2 h.2).total
          ((a.1.codim : ℤ) + (a.2.codim : ℤ)) ≫
        FA.AugmentedFlow.shiftCast (-1) ((FA.prodStratum (FA.ResolutionPullback.diagram E toSemiMap.toHom).X d a.1 a.2).codim : ℤ)
          ((a.1.codim : ℤ) + (a.2.codim : ℤ))
          (by rw [FA.AugmentedFlow.codim_prodStratum]; push_cast; ring) _ ≫
        FA.AugmentedFlow.shiftMap
          ((bdTermIso T (FA.prodStratum (FA.ResolutionPullback.diagram E toSemiMap.toHom).X d a.1 a.2) (FA.prodStratum (FA.ResolutionPullback.diagram E toSemiMap.toHom).X d b.1 b.2)
              (FA.prodStratum_mono (FA.ResolutionPullback.diagram E toSemiMap.toHom).X d h.1 h.2)).trans
            (eqToIso (if_neg (not_topPair_prodStratum d a.1 b.1 a.2 b.2)))).inv (-1)
  /-- (7.3.7) The canonical obstruction face step. -/
  obsFaceStep : ∀ {T X : FA.FlowTriple (FA.Generators.pullback toSemiMap.toHom P)}
    (d : FA.FaceDatum T X) (u : (FA.ResolutionPullback.diagram E toSemiMap.toHom).X.Strata X),
    FixedStepFormula (δ := 0)
      (L := (subAtlas.atlas X u).atlas.lab)
      (L' := (subAtlas.atlas T (FA.faceStratum (FA.ResolutionPullback.diagram E toSemiMap.toHom).X d u)).atlas.lab)
      (step := CellSteps.faceObsStep geom d u (Y.mf X) (Y.mf T)
        (faceMorAt Y faceMor (fun t k h0 hn => (faceMor_spec t k h0 hn).1) d).1
        (faceMorAt Y faceMor (fun t k h0 hn => (faceMor_spec t k h0 hn).1) d).2)
      (M := (obsModel X u).raw) (N := (obsModel T (FA.faceStratum (FA.ResolutionPullback.diagram E toSemiMap.toHom).X d u)).raw)
      (act := (obsModel X u).act) (act' := (obsModel T (FA.faceStratum (FA.ResolutionPullback.diagram E toSemiMap.toHom).X d u)).act)
      ((GA.dimE (subAtlas.atlas X u).atlas.lab Finset.univ : ℤ))
      ((GA.dimE (subAtlas.atlas T (FA.faceStratum (FA.ResolutionPullback.diagram E toSemiMap.toHom).X d u)).atlas.lab Finset.univ : ℤ))
  obsFaceHom_pinned : ∀ {T X : FA.FlowTriple (FA.Generators.pullback toSemiMap.toHom P)}
    (d : FA.FaceDatum T X) (s u : (FA.ResolutionPullback.diagram E toSemiMap.toHom).X.Strata X) (h : s ≤ u),
    (obsFaceHom d).app s u h =
      (obsTermIso X s u h).hom ≫ (obsFaceStep d u).comp ≫
        (shiftCxZeroIso (obsModel T (FA.faceStratum (FA.ResolutionPullback.diagram E toSemiMap.toHom).X d u)).cx).hom ≫
        (obsTermIso T (FA.faceStratum (FA.ResolutionPullback.diagram E toSemiMap.toHom).X d s) (FA.faceStratum (FA.ResolutionPullback.diagram E toSemiMap.toHom).X d u)
          (FA.faceStratum_mono (FA.ResolutionPullback.diagram E toSemiMap.toHom).X d h)).inv
  /-- (7.3.8) The canonical obstruction product step. -/
  obsProdStep : ∀ {T X X' : FA.FlowTriple (FA.Generators.pullback toSemiMap.toHom P)}
    (d : FA.ProdDatum T X X') (uX : (FA.ResolutionPullback.diagram E toSemiMap.toHom).X.Strata X) (uY : (FA.ResolutionPullback.diagram E toSemiMap.toHom).X.Strata X'),
    ProdStepFormula (prodMorAt Y prodMor (fun t k q hl hr => (prodMor_spec t k q hl hr).1) d).1
      (prodMorAt Y prodMor (fun t k q hl hr => (prodMor_spec t k q hl hr).1) d).2
      (subAtlas.atlas X uX).atlas.lab (subAtlas.atlas X' uY).atlas.lab
      (subAtlas.atlas T (FA.prodStratum (FA.ResolutionPullback.diagram E toSemiMap.toHom).X d uX uY)).atlas.lab
      (CellSteps.prodObsStep (productInput d) uX uY (Y.mf T))
      (obsModel X uX).raw (obsModel X' uY).raw (obsModel T (FA.prodStratum (FA.ResolutionPullback.diagram E toSemiMap.toHom).X d uX uY)).raw
      (obsModel X uX).act (obsModel X' uY).act (obsModel T (FA.prodStratum (FA.ResolutionPullback.diagram E toSemiMap.toHom).X d uX uY)).act
      ((GA.dimE (subAtlas.atlas X uX).atlas.lab Finset.univ : ℤ))
      ((GA.dimE (subAtlas.atlas X' uY).atlas.lab Finset.univ : ℤ))
      ((GA.dimE (subAtlas.atlas T (FA.prodStratum (FA.ResolutionPullback.diagram E toSemiMap.toHom).X d uX uY)).atlas.lab Finset.univ : ℤ))
      (fun q => ImplicitAtlas.Full.EQ.MFChainOps.Canonical.obsProdSign R
        (GA.dimE (subAtlas.atlas X uX).atlas.lab Finset.univ)
        (GA.dimE (subAtlas.atlas X' uY).atlas.lab Finset.univ) q)
  obsProdHom_pinned : ∀ {T X X' : FA.FlowTriple (FA.Generators.pullback toSemiMap.toHom P)}
    (d : FA.ProdDatum T X X') (a b : (FA.ResolutionPullback.diagram E toSemiMap.toHom).X.Strata X × (FA.ResolutionPullback.diagram E toSemiMap.toHom).X.Strata X') (h : a ≤ b),
    (obsProdHom d).app a b h =
      HA.tensorMap (obsTermIso X a.1 b.1 h.1).hom (obsTermIso X' a.2 b.2 h.2).hom ≫
        (obsProdStep d b.1 b.2).comp ≫
        (obsTermIso T (FA.prodStratum (FA.ResolutionPullback.diagram E toSemiMap.toHom).X d a.1 a.2) (FA.prodStratum (FA.ResolutionPullback.diagram E toSemiMap.toHom).X d b.1 b.2)
          (FA.prodStratum_mono (FA.ResolutionPullback.diagram E toSemiMap.toHom).X d h.1 h.2)).inv
  relative : FA.FModule (FA.SuperComplex R) (FA.Generators.pullback toSemiMap.toHom P)
  boundary : FA.FModule (FA.SuperComplex R) (FA.Generators.pullback toSemiMap.toHom P)
  obstruction : FA.FModule (FA.SuperComplex R) (FA.Generators.pullback toSemiMap.toHom P)
  -- Shift by `-vdim`: `λ`, of cochain degree `-vdim`, is a degree-`0` chain (Def. 7.5.3 (iv)).
  relIso : ∀ t, relative.obj t ≅
    FA.AugmentedFlow.shiftCx (-t.vdim) (HA.totalDiagram (relDiag t))
  bdIso : ∀ t, boundary.obj t ≅
    FA.AugmentedFlow.shiftCx (-t.vdim) (HA.totalDiagram (bdDiag t))
  obsIso : ∀ t, obstruction.obj t ≅ HA.totalDiagram (obsDiag t)
  bdArrow : boundary ⟶ relative
  bdArrow_eq : ∀ t, (bdIso t).inv ≫ bdArrow.app t ≫ (relIso t).hom =
    FA.AugmentedFlow.shiftMap (HA.totalMap (bdNatural t)) (-t.vdim)
  /-- (7.3.7) The face map of `relative` is pinned by `ResolutionPinning.IsPinnedFace` to
  the composite through `bdDiag T` and `bdNatural T`: componentwise `faceHom d`, then the
  boundary-to-relative arrow, with the degree shift `-1` absorbed by `shiftedFace`. -/
  relFacePinned : ∀ {T X : FA.FlowTriple (FA.Generators.pullback toSemiMap.toHom P)}
    (d : FA.FaceDatum T X),
    FA.ResolutionPinning.IsPinnedFace relative relIso d
      (FA.ResolutionPinning.shiftedFace (-X.vdim) (-T.vdim)
        (by rw [FA.AugmentedFlow.vdim_face d]; ring)
        (diagramFacePush (relDiag X) (bdDiag T) (relDiag T)
          (fun s => FA.faceStratum (W := (FA.ResolutionPullback.diagram E toSemiMap.toHom).X) d s)
          (FA.AugmentedFlow.faceStratum_strictMono
            (D := (FA.ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram) d)
          (faceHom d) (bdNatural T)))
  /-- (7.3.7) The face map of `boundary` is pinned to the boundary-to-relative arrow
  followed by the relative face map through `bdDiag T`. -/
  bdFacePinned : ∀ {T X : FA.FlowTriple (FA.Generators.pullback toSemiMap.toHom P)}
    (d : FA.FaceDatum T X),
    FA.ResolutionPinning.IsPinnedFace boundary bdIso d
      (FA.AugmentedFlow.shiftMap (HA.totalMap (bdNatural X)) (-X.vdim) ≫
        FA.ResolutionPinning.shiftedFace (-X.vdim) (-T.vdim)
          (by rw [FA.AugmentedFlow.vdim_face d]; ring)
          (diagramFaceMap (relDiag X) (bdDiag T)
            (fun s => FA.faceStratum (W := (FA.ResolutionPullback.diagram E toSemiMap.toHom).X) d s)
            (FA.AugmentedFlow.faceStratum_strictMono
              (D := (FA.ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram) d)
            (faceHom d)))
  /-- (7.3.6)/(7.3.8) The product map of `relative` is pinned by `IsPinnedProd` to
  `diagramProdPush` built from `prodHom d` and the product atlas, with the Koszul sign of
  `shiftedProd` and the Eilenberg--Zilber compatibility `relEZ d`. -/
  relProdPinned : ∀ {T X Y : FA.FlowTriple (FA.Generators.pullback toSemiMap.toHom P)}
    (d : FA.ProdDatum T X Y),
    FA.ResolutionPinning.IsPinnedProd relative relIso d
      (FA.ResolutionPinning.shiftedProd (-X.vdim) (-Y.vdim) (-T.vdim)
        (by rw [FA.AugmentedFlow.vdim_prod d]; ring)
        (diagramProdPush (relDiag X) (relDiag Y) (bdDiag T) (relDiag T)
          (fun p : (FA.ResolutionPullback.diagram E toSemiMap.toHom).X.Strata X × (FA.ResolutionPullback.diagram E toSemiMap.toHom).X.Strata Y =>
            FA.prodStratum (W := (FA.ResolutionPullback.diagram E toSemiMap.toHom).X) d p.1 p.2)
          (FA.AugmentedFlow.prodStratum_strictMono
            (D := (FA.ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram) d)
          (prodHom d) (relEZ d) (bdNatural T)))
  /-- (7.3.6) The product map of `boundary` is pinned to the tensor of the two boundary
  arrows followed by the relative product map through `bdDiag T`. -/
  bdProdPinned : ∀ {T X Y : FA.FlowTriple (FA.Generators.pullback toSemiMap.toHom P)}
    (d : FA.ProdDatum T X Y),
    FA.ResolutionPinning.IsPinnedProd boundary bdIso d
      (HA.tensorMap
          (FA.AugmentedFlow.shiftMap (HA.totalMap (bdNatural X)) (-X.vdim))
          (FA.AugmentedFlow.shiftMap (HA.totalMap (bdNatural Y)) (-Y.vdim)) ≫
        FA.ResolutionPinning.shiftedProd (-X.vdim) (-Y.vdim) (-T.vdim)
          (by rw [FA.AugmentedFlow.vdim_prod d]; ring)
          (diagramProdMap (relDiag X) (relDiag Y) (bdDiag T)
            (fun p : (FA.ResolutionPullback.diagram E toSemiMap.toHom).X.Strata X × (FA.ResolutionPullback.diagram E toSemiMap.toHom).X.Strata Y =>
              FA.prodStratum (W := (FA.ResolutionPullback.diagram E toSemiMap.toHom).X) d p.1 p.2)
            (FA.AugmentedFlow.prodStratum_strictMono
              (D := (FA.ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram) d)
            (prodHom d) (relEZ d)))
  /-- (7.3.7) The face map of `obstruction` is pinned to the obstruction face map. -/
  obsFacePinned : ∀ {T X : FA.FlowTriple (FA.Generators.pullback toSemiMap.toHom P)}
    (d : FA.FaceDatum T X),
    FA.ResolutionPinning.IsPinnedFace obstruction obsIso d
      (diagramObsFace (obsDiag X) (obsDiag T)
        (fun s => FA.faceStratum (W := (FA.ResolutionPullback.diagram E toSemiMap.toHom).X) d s)
        (FA.AugmentedFlow.faceStratum_strictMono
          (D := (FA.ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram) d)
        (obsFaceHom d))
  /-- (7.3.8) The product map of `obstruction` is pinned to the obstruction product map
  with the Eilenberg--Zilber compatibility `obsEZ d`. -/
  obsProdPinned : ∀ {T X Y : FA.FlowTriple (FA.Generators.pullback toSemiMap.toHom P)}
    (d : FA.ProdDatum T X Y),
    FA.ResolutionPinning.IsPinnedProd obstruction obsIso d
      (diagramObsProd (obsDiag X) (obsDiag Y) (obsDiag T)
        (fun p : (FA.ResolutionPullback.diagram E toSemiMap.toHom).X.Strata X × (FA.ResolutionPullback.diagram E toSemiMap.toHom).X.Strata Y =>
          FA.prodStratum (W := (FA.ResolutionPullback.diagram E toSemiMap.toHom).X) d p.1 p.2)
        (FA.AugmentedFlow.prodStratum_strictMono
          (D := (FA.ResolutionPullback.diagram E toSemiMap.toHom).toFlowCategoryDiagram) d)
        (obsProdHom d) (obsEZ d))
  relSupp : ∀ t, relative.Supp t → (FA.ResolutionPullback.diagram E toSemiMap.toHom).X.Supp t
  obsSupp : ∀ t, obstruction.Supp t → (FA.ResolutionPullback.diagram E toSemiMap.toHom).X.Supp t
  chainSystem : FA.Resolution.ChainSystemData relative FA.FreeResolution.cochainDegree
  relAct : ∀ (g : H) t, relative.obj t ⟶ relative.obj ((FA.ResolutionPullback.diagram E toSemiMap.toHom).gen.triple g t)
  relAct_one : ∀ t, HEq (relAct 1 t) (𝟙 (relative.obj t))
  relAct_mul : ∀ g h t, HEq (relAct (g * h) t)
    (relAct h t ≫ relAct g ((FA.ResolutionPullback.diagram E toSemiMap.toHom).gen.triple h t))
  chain_invariant : ∀ g t, HEq
    (((relAct g t).f (FA.FreeResolution.cochainDegree t)).hom (chainSystem.chain t))
    (chainSystem.chain ((FA.ResolutionPullback.diagram E toSemiMap.toHom).gen.triple g t))
  mu : ∀ t, (boundary.obj t).X (FA.FreeResolution.cochainDegree t + 1)
  mu_closed : ∀ t, ((boundary.obj t).d (FA.FreeResolution.cochainDegree t + 1)
    (FA.FreeResolution.cochainDegree t + 2)).hom (mu t) = 0
  d_chain : ∀ t, ((relative.obj t).d (FA.FreeResolution.cochainDegree t)
    (FA.FreeResolution.cochainDegree t + 1)).hom (chainSystem.chain t) =
    ((bdArrow.app t).f (FA.FreeResolution.cochainDegree t + 1)).hom (mu t)
  coneIso : ∀ t (h : (FA.ResolutionPullback.diagram E toSemiMap.toHom).X.Supp t),
    (CochainComplex.mappingCone (bdArrow.app t)).homology (FA.FreeResolution.cochainDegree t) ≅
      ModuleCat.of R ↥(GA.coeffSections ((FA.ResolutionPullback.orientation ω toSemiMap.toHom).O t
          (FA.FModule.Strata.top (FA.ResolutionPullback.diagram E toSemiMap.toHom).X t h)) R)
  pair_class : ∀ t (h : (FA.ResolutionPullback.diagram E toSemiMap.toHom).X.Supp t),
    ∃ z : (CochainComplex.mappingCone (bdArrow.app t)).cycles (FA.FreeResolution.cochainDegree t),
      ((CochainComplex.mappingCone (bdArrow.app t)).iCycles
          (FA.FreeResolution.cochainDegree t)).hom z =
        ((CochainComplex.mappingCone.inl (bdArrow.app t)).v
            (FA.FreeResolution.cochainDegree t + 1) (FA.FreeResolution.cochainDegree t)
            (by omega)).hom (-(mu t)) +
          ((CochainComplex.mappingCone.inr (bdArrow.app t)).f
            (FA.FreeResolution.cochainDegree t)).hom (chainSystem.chain t) ∧
      (coneIso t h).hom.hom (((CochainComplex.mappingCone (bdArrow.app t)).homologyπ
          (FA.FreeResolution.cochainDegree t)).hom z) =
        -- the fundamental class is `(-1)^{vdim t} · f*ω_t`; see `ResolutionChainData.pair_class`
        ((t.vdim.negOnePow : ℤˣ) : ℤ) •
        GA.oneSection ((FA.ResolutionPullback.orientation ω toSemiMap.toHom).O t
          (FA.FModule.Strata.top (FA.ResolutionPullback.diagram E toSemiMap.toHom).X t h)) R
        ((FA.ResolutionPullback.orientation ω toSemiMap.toHom).ω t h)
        ((FA.ResolutionPullback.orientation ω toSemiMap.toHom).ω_section t h)
  replacement : obstruction.CofibrantReplacement
  /-- (7.3.10): `s_*` as a map of `F`-modules. -/
  sStar : FA.FModule.Hom relative obstruction
  sStar_eq : ∀ t, sStar.app t ≫ (obsIso t).hom =
    (relIso t).hom ≫ FA.AugmentedFlow.totalUnshift (-t.vdim) (relDiag t) ≫ HA.totalMap (pushNat t)
  /-- (7.5.3 (v)): the system of chains `λ̃` on `Q` lifting `s_*λ`. -/
  lamSystem : FA.Resolution.ChainSystemData replacement.Q FA.FreeResolution.cochainDegree
  pi_lamTilde : ∀ t, ((replacement.π.app t).f (FA.FreeResolution.cochainDegree t)).hom
      (lamSystem.chain t) =
    ((sStar.app t).f (FA.FreeResolution.cochainDegree t)).hom (chainSystem.chain t)
  replacementAct : ∀ (g : H) t, replacement.Q.obj t ⟶ replacement.Q.obj ((FA.ResolutionPullback.diagram E toSemiMap.toHom).gen.triple g t)
  replacementAct_one : ∀ t, HEq (replacementAct 1 t) (𝟙 (replacement.Q.obj t))
  replacementAct_mul : ∀ g h t, HEq (replacementAct (g*h) t)
    (replacementAct h t ≫ replacementAct g ((FA.ResolutionPullback.diagram E toSemiMap.toHom).gen.triple h t))
  lamTilde_invariant : ∀ g t, HEq
    (((replacementAct g t).f (FA.FreeResolution.cochainDegree t)).hom (lamSystem.chain t))
    (lamSystem.chain ((FA.ResolutionPullback.diagram E toSemiMap.toHom).gen.triple g t))
  const : FA.FModule (FA.SuperComplex R) (FA.Generators.pullback toSemiMap.toHom P)
  constIso : ∀ t, R ≃ₗ[R] (const.obj t).X 0
  const_vanish : ∀ t i, i ≠ 0 → Subsingleton ↥((const.obj t).X i)
  /-- The product maps of `R` are multiplication. -/
  const_prod : ∀ (t : FA.FlowTriple (FA.Generators.pullback toSemiMap.toHom P)) (k : Fin (t.n + 1))
    (q : (FA.Generators.pullback toSemiMap.toHom P).gen (FA.SemiBase.vertexAt _ t.σ k))
    (hl : 0 < k.val ∨ (FA.Generators.pullback toSemiMap.toHom P).action _ t.p <
      (FA.Generators.pullback toSemiMap.toHom P).action _ q)
    (hr : k.val < t.n ∨ (FA.Generators.pullback toSemiMap.toHom P).action _ q <
      (FA.Generators.pullback toSemiMap.toHom P).action _ t.q) (a b : R),
    ((const.prod t k q hl hr).f 0).hom
        (FA.FreeResolution.tensorElem _ _ 0 0 0 rfl ((constIso (t.left k q hl)) a)
          ((constIso (t.right k q hr)) b)) =
      (constIso t) (a * b)
  /-- The face maps of `R` are identities. -/
  const_face : ∀ (t : FA.FlowTriple (FA.Generators.pullback toSemiMap.toHom P)) (k : Fin (t.n + 1))
    (h0 : 0 < k.val) (hn : k.val < t.n) (a : R),
    ((const.face t k h0 hn).f 0).hom ((constIso (t.omit k h0 hn)) a) = (constIso t) a
  fundamentalCycle : ∀ t, (obstruction.obj t).X 0
  fundamental_closed : ∀ t, ((obstruction.obj t).d 0 1).hom (fundamentalCycle t) = 0
  /-- The normalization of the MF model by the comparison with singular chains (Lemma 8.7.7):
  for one comparison frame `F`, the fundamental cycle is the image of a vector cycle representing
  the fundamental class, and `coneIso` is the orientation identification (4.3.1) read on the
  images of the singular virtual cochains of the top closed stratum atlas. -/
  normalized : ∀ t (h : (FA.ResolutionPullback.diagram E toSemiMap.toHom).X.Supp t),
    ∃ F : SimplexFrame (Y.mf t),
    (∃ (c : FA.AugmentedFlow.VectorCycle R
          (subAtlas.atlas t (FA.FModule.Strata.top (FA.ResolutionPullback.diagram E toSemiMap.toHom).X t h)).atlas.lab Finset.univ)
        (ι : VA.vectorPair R
            (subAtlas.atlas t (FA.FModule.Strata.top (FA.ResolutionPullback.diagram E toSemiMap.toHom).X t h)).atlas.lab
            Finset.univ ⟶
          (obsModel t (FA.FModule.Strata.top (FA.ResolutionPullback.diagram E toSemiMap.toHom).X t h)).raw.C)
        (hι : ∀ g, VA.vectorAction R
              (subAtlas.atlas t (FA.FModule.Strata.top (FA.ResolutionPullback.diagram E toSemiMap.toHom).X t h)).atlas.lab
              Finset.univ g ≫ ι =
            ι ≫ (obsModel t (FA.FModule.Strata.top (FA.ResolutionPullback.diagram E toSemiMap.toHom).X t h)).act g),
      F.IsComparison (obsModel t (FA.FModule.Strata.top (FA.ResolutionPullback.diagram E toSemiMap.toHom).X t h)).raw ι ∧
      fundamentalCycle t =
        ((obsIso t).inv.f 0).hom
          (((HA.vertexIncl (obsDiag t) (FA.FModule.Strata.top (FA.ResolutionPullback.diagram E toSemiMap.toHom).X t h)).f 0).hom
            (((obsTermIso t _ _ le_rfl).inv.f 0).hom
              ((((HA.regradeFunctor R
                  (GA.dimE (subAtlas.atlas t
                    (FA.FModule.Strata.top (FA.ResolutionPullback.diagram E toSemiMap.toHom).X t h)).atlas.lab Finset.univ : ℤ)).map
                (VA.fixedMap R _ Finset.univ _ _ _ _ ι hι)).f 0).hom c.val)))) ∧
    (∃ (Jrel : HA.DiagramHom
          (VA.relDiagram (FA.AugmentedFlow.closedA geom t
              (le_refl (FA.FModule.Strata.top (FA.ResolutionPullback.diagram E toSemiMap.toHom).X t h))) R
            (geom.units t (FA.FModule.Strata.top (FA.ResolutionPullback.diagram E toSemiMap.toHom).X t h))
            ⟨Set.univ, isCompact_univ⟩)
          (localModel t _ _ (le_refl (FA.FModule.Strata.top (FA.ResolutionPullback.diagram E toSemiMap.toHom).X t h))).relDiag)
        (Jbd : HA.DiagramHom
          (VA.bdDiagram (FA.AugmentedFlow.closedA geom t
              (le_refl (FA.FModule.Strata.top (FA.ResolutionPullback.diagram E toSemiMap.toHom).X t h))) R
            (geom.units t (FA.FModule.Strata.top (FA.ResolutionPullback.diagram E toSemiMap.toHom).X t h))
            ⟨Set.univ, isCompact_univ⟩)
          (localModel t _ _ (le_refl (FA.FModule.Strata.top (FA.ResolutionPullback.diagram E toSemiMap.toHom).X t h))).bdDiag),
      (∀ U V (hUV : U ≤ V), ∃ (ι : _ ⟶
            ((localModel t _ _ (le_refl (FA.FModule.Strata.top (FA.ResolutionPullback.diagram E toSemiMap.toHom).X t h))).term
              U V).rel.C)
          (hι : ∀ g, VA.deformChainAct (FA.AugmentedFlow.closedA geom t
                (le_refl (FA.FModule.Strata.top (FA.ResolutionPullback.diagram E toSemiMap.toHom).X t h))) R U V
                ⟨Set.univ, isCompact_univ⟩ g ≫ ι =
              ι ≫ ((localModel t _ _
                (le_refl (FA.FModule.Strata.top (FA.ResolutionPullback.diagram E toSemiMap.toHom).X t h))).term U V).act g),
        F.IsComparison ((localModel t _ _
            (le_refl (FA.FModule.Strata.top (FA.ResolutionPullback.diagram E toSemiMap.toHom).X t h))).term U V).rel ι ∧
        Jrel.app U V hUV ≫ ((localModel t _ _
            (le_refl (FA.FModule.Strata.top (FA.ResolutionPullback.diagram E toSemiMap.toHom).X t h))).relIso U V hUV).hom =
          (HA.regradeFunctor R _).map (VA.fixedMap R _ Finset.univ _ _ _ _ ι hι)) ∧
      (∀ U V (hUV : U ≤ V), ∃ (ι : _ ⟶
            ((localModel t _ _ (le_refl (FA.FModule.Strata.top (FA.ResolutionPullback.diagram E toSemiMap.toHom).X t h))).term
              U V).bd.C)
          (hι : ∀ g, VA.boundaryChainAct (FA.AugmentedFlow.closedA geom t
                (le_refl (FA.FModule.Strata.top (FA.ResolutionPullback.diagram E toSemiMap.toHom).X t h))) R U V
                ⟨Set.univ, isCompact_univ⟩ g ≫ ι =
              ι ≫ ((localModel t _ _
                (le_refl (FA.FModule.Strata.top (FA.ResolutionPullback.diagram E toSemiMap.toHom).X t h))).term U V).bdAct g),
        F.IsComparison ((localModel t _ _
            (le_refl (FA.FModule.Strata.top (FA.ResolutionPullback.diagram E toSemiMap.toHom).X t h))).term U V).bd ι ∧
        Jbd.app U V hUV ≫ ((localModel t _ _
            (le_refl (FA.FModule.Strata.top (FA.ResolutionPullback.diagram E toSemiMap.toHom).X t h))).bdIso U V hUV).hom =
          (HA.regradeFunctor R _).map (VA.fixedMap R _ Finset.univ _ _ _ _ ι hι)) ∧
      FA.ResolutionPinning.ConePinned geom
        (FA.FModule.Strata.top (FA.ResolutionPullback.diagram E toSemiMap.toHom).X t h)
        ((FA.ResolutionPullback.atlas A toSemiMap.toHom).atlas t (FA.FModule.Strata.top (FA.ResolutionPullback.diagram E toSemiMap.toHom).X t h)).atlas
        ((FA.ResolutionPullback.orientation ω toSemiMap.toHom).O t (FA.FModule.Strata.top (FA.ResolutionPullback.diagram E toSemiMap.toHom).X t h))
        ((FA.ResolutionPullback.orientation ω toSemiMap.toHom).isOrientation t (FA.FModule.Strata.top (FA.ResolutionPullback.diagram E toSemiMap.toHom).X t h))
        (fun a => ⟨a.1, (subIndex a.1.1.triple a.2).val⟩)
        (fun I => ⟨fun y => subChart t (FA.FModule.Strata.top (FA.ResolutionPullback.diagram E toSemiMap.toHom).X t h) I y.val,
          (subChart t (FA.FModule.Strata.top (FA.ResolutionPullback.diagram E toSemiMap.toHom).X t h) I).continuous.comp
            continuous_subtype_val⟩)
        (bdArrow.app t) (FA.FreeResolution.cochainDegree t)
        (mfEmbed (bdDiag t) (FA.FModule.Strata.top (FA.ResolutionPullback.diagram E toSemiMap.toHom).X t h)
          (HA.totalMap Jbd ≫ eqToHom (if_pos
            ⟨(FA.FModule.Strata.codim_eq_zero_iff _ t h _).mpr rfl,
              (FA.FModule.Strata.codim_eq_zero_iff _ t h _).mpr rfl⟩).symm)
          (bdTermIso t _ _ le_rfl) (bdIso t) (0 + 1) (FA.FreeResolution.cochainDegree t + 1)
          (by unfold FA.FreeResolution.cochainDegree; omega))
        (mfEmbed (relDiag t) (FA.FModule.Strata.top (FA.ResolutionPullback.diagram E toSemiMap.toHom).X t h)
          (HA.totalMap Jrel ≫ FA.AugmentedFlow.toShift
            ((FA.FModule.Strata.top (FA.ResolutionPullback.diagram E toSemiMap.toHom).X t h).codim : ℤ)
            (by rw [(FA.FModule.Strata.codim_eq_zero_iff _ t h _).mpr rfl]; rfl) _)
          (relTermIso t _ _ le_rfl) (relIso t) 0 (FA.FreeResolution.cochainDegree t)
          (by unfold FA.FreeResolution.cochainDegree; omega))
        (coneIso t h).hom.hom)
  fundamentalMap : FA.FModule.Hom replacement.Q const
  /-- (vi) `[[E]]` sends the fundamental class to `1`, on the support of `f*X` and on closed
  lifts `w ∈ Q_0` of the fundamental cycle. The support hypothesis is needed because
  `C_•(E;B)⁺` is supported in `supp X` (Def 7.3.3 and the remark after it); the hypothesis
  `dw = 0` is needed because `[E]` is a homology class. -/
  fundamental_to_one : ∀ (t : FA.FlowTriple (FA.Generators.pullback toSemiMap.toHom P))
    (_ : (FA.ResolutionPullback.diagram E toSemiMap.toHom).X.Supp t)
    (w : ↥((replacement.Q.obj t).X 0)),
    ((replacement.Q.obj t).d 0 1).hom w = 0 →
    ((replacement.π.app t).f 0).hom w = fundamentalCycle t →
      ((fundamentalMap.app t).f 0).hom w = (constIso t) 1
  fundamental_invariant : ∀ g t w,
    (constIso ((FA.ResolutionPullback.diagram E toSemiMap.toHom).gen.triple g t)).symm
      (((fundamentalMap.app ((FA.ResolutionPullback.diagram E toSemiMap.toHom).gen.triple g t)).f 0).hom (((replacementAct g t).f 0).hom w)) =
    (constIso t).symm (((fundamentalMap.app t).f 0).hom w)

attribute [instance] MFAugmentedResolutionCell.subFinite

variable {E A ω R}

/-- The chain `λ̃_{σ,p,q}` of the MF resolution cell, of cochain degree `-vdim`. -/
def MFAugmentedResolutionCell.lamTilde {n : ℕ} (ρ : MFAugmentedResolutionCell E A ω R n)
    (t : FA.FlowTriple (FA.Generators.pullback ρ.toSemiMap.toHom P)) :
    (ρ.replacement.Q.obj t).X (FA.FreeResolution.cochainDegree t) :=
  ρ.lamSystem.chain t

/-- (7.7.3) in the new MF model: evaluation of the actual lifted obstruction chain, in virtual
dimension `0` (`R` is concentrated in degree `0`). -/
def mfCoefficient {n : ℕ} (ρ : MFAugmentedResolutionCell E A ω R n)
    (t : FA.FlowTriple (FA.Generators.pullback ρ.toSemiMap.toHom P)) : R :=
  if h : t.vdim = 0 then
    (ρ.constIso t).symm (((ρ.fundamentalMap.app t).f 0).hom
      (((ρ.replacement.Q.obj t).XIsoOfEq
        (show FA.FreeResolution.cochainDegree t = 0 by
          unfold FA.FreeResolution.cochainDegree; omega)).hom.hom (ρ.lamTilde t)))
  else 0

def mfCoefficientAt {n : ℕ} (ρ : MFAugmentedResolutionCell E A ω R n)
    {m : ℕ} (σ : (FA.SemiBase.stdSimplex n).cell m)
    (p : (FA.Generators.pullback ρ.toSemiMap.toHom P).gen ((FA.SemiBase.stdSimplex n).vertex σ))
    (q : (FA.Generators.pullback ρ.toSemiMap.toHom P).gen ((FA.SemiBase.stdSimplex n).lastVertex σ)) : R :=
  if h : 0 < m ∨ (FA.Generators.pullback ρ.toSemiMap.toHom P).action _ p <
      (FA.Generators.pullback ρ.toSemiMap.toHom P).action _ q then
    mfCoefficient ρ ⟨m, σ, p, q, h⟩ else 0

/-- §8.7.4: face restrictions of actual new resolution cells.

The face, product and transition maps of the F-modules in a cell are not yet pinned (see
`MFAugmentedResolutionCell`): do not attempt `FA.boundaryLifting`/`FA.hornLifting` for the
resulting resolution before they are. -/
structure MFResolutionFaceData where
  face : ∀ {m k} (_ : MFAugmentedResolutionCell E A ω R m)
    (f : Fin (k+1) → Fin (m+1)), StrictMono f → MFAugmentedResolutionCell E A ω R k
  base_face : ∀ {m k} (ρ : MFAugmentedResolutionCell E A ω R m)
    (f : Fin (k+1) → Fin (m+1)) (hf : StrictMono f) {j : ℕ}
    (τ : (FA.SemiBase.stdSimplex k).cell j),
    (face ρ f hf).toSemiMap.app j τ = ρ.toSemiMap.app j ⟨f ∘ τ.1, hf.comp τ.2⟩
  coefficient_face : ∀ {m k} (ρ : MFAugmentedResolutionCell E A ω R m)
    (f : Fin (k+1) → Fin (m+1)) (hf : StrictMono f) {j : ℕ}
    (τ : (FA.SemiBase.stdSimplex k).cell j)
    (p : (FA.Generators.pullback (face ρ f hf).toSemiMap.toHom P).gen ((FA.SemiBase.stdSimplex k).vertex τ))
    (q : (FA.Generators.pullback (face ρ f hf).toSemiMap.toHom P).gen ((FA.SemiBase.stdSimplex k).lastVertex τ)),
    mfCoefficientAt (face ρ f hf) τ p q = mfCoefficientAt ρ ⟨f ∘ τ.1, hf.comp τ.2⟩
      (cast (congrArg P.gen (base_face ρ f hf _)) p)
      (cast (congrArg P.gen (base_face ρ f hf _)) q)
  face_id : ∀ {m} (ρ : MFAugmentedResolutionCell E A ω R m), face ρ id strictMono_id = ρ
  face_comp : ∀ {m j k} (ρ : MFAugmentedResolutionCell E A ω R m)
    (g : Fin (j+1) → Fin (m+1)) (hg : StrictMono g) (f : Fin (k+1) → Fin (j+1)) (hf : StrictMono f),
    face (face ρ g hg) f hf = face ρ (g ∘ f) (hg.comp hf)

def mfResolutionSemiBase (F : MFResolutionFaceData (E := E) (A := A) (ω := ω) (R := R)) : FA.SemiBase where
  cell n := MFAugmentedResolutionCell E A ω R n
  face ρ f hf := F.face ρ f hf
  face_id ρ := F.face_id ρ
  face_comp ρ g hg f hf := F.face_comp ρ g hg f hf

/-- The nerve map evaluates the new MF coefficients on every simplex,
with the same Novikov carrier as Definition 7.7.3. -/
def IsMFResolutionDiagram {F : MFResolutionFaceData (E := E) (A := A) (ω := ω) (R := R)}
    {S : Type} [Ring S] {G : FA.GradedRingStr S}
    (Ht : FA.DgNerveDiagram.{0,1,0} (mfResolutionSemiBase F) S G)
    (carrierEquiv : ∀ v : (mfResolutionSemiBase F).cell 0,
      (Ht.obj v).carrier ≃ FA.novikovSubmodule R
        (P.grade (v.toSemiMap.app 0 (FA.topStdSimplex 0)))
        (P.action (v.toSemiMap.app 0 (FA.topStdSimplex 0)))) : Prop :=
  ∀ {n : ℕ} (ρ : (mfResolutionSemiBase F).cell n)
    (x : (Ht.obj ((mfResolutionSemiBase F).vertex ρ)).carrier)
    (q : P.gen (((mfResolutionSemiBase F).lastVertex ρ).toSemiMap.app 0 (FA.topStdSimplex 0))),
    (carrierEquiv ((mfResolutionSemiBase F).lastVertex ρ)
      ((Ht.map ρ).toLinearMap x)).val q =
      ∑ᶠ p : P.gen (((mfResolutionSemiBase F).vertex ρ).toSemiMap.app 0 (FA.topStdSimplex 0)),
        (carrierEquiv ((mfResolutionSemiBase F).vertex ρ) x).val p *
          mfCoefficientAt ρ (FA.topStdSimplex n)
            (cast (congrArg P.gen (F.base_face ρ (fun _ => 0) (FA.strictMono_fin_one _) (FA.topStdSimplex 0))) p)
            (cast (congrArg P.gen (F.base_face ρ (fun _ => Fin.last n) (FA.strictMono_fin_one _) (FA.topStdSimplex 0))) q)

/-- The coefficient ring and each carrier are the actual graded Novikov
completion, with the given H-action, not an arbitrary choice of ring. -/
def IsMFNovikovCarrier {Z : FA.SemiBase.{0}} {P : FA.Generators.{0,0} Z}
    {H : Type} [Group H] (E : FA.EquivariantFlowCategoryDiagram Z P H)
    {R : Type} [CommRing R] {Γ : FA.GradedActionGroup H}
    {G : FA.GradedRingStr (FA.NovikovRing R Γ)} (v : Z.cell 0)
    (M : FA.GradedModule.{0,0} (FA.NovikovRing R Γ) G)
    (e : M.carrier ≃ FA.novikovSubmodule R (P.grade v) (P.action v)) : Prop :=
  letI : MulAction H (P.gen v) :=
    { smul := fun h p => E.gen.act v h p
      one_smul := fun p => E.gen.act_one v p
      mul_smul := fun g h p => E.gen.act_mul v g h p }
  (∀ x y, e (x+y) = e x + e y) ∧
  (∀ k x, x ∈ M.piece k ↔ (e x).val ∈ FA.novikovPiece R (P.grade v) (P.action v) k) ∧
  ∀ (c : FA.NovikovRing R Γ) x,
    (e (c • x)).val = FA.novikovAct c.val (e x).val
end NewResolution/-! ### Equivariant augmented terms of the mixed resolution (8.7.26--27),
     (8.7.45--54). The actual generator carries the map over the universal bundle. -/
section MFEquiv
variable {I X : Type} [TopologicalSpace X] (Y : CircleMFSet I) (Jdx : Type) (a : Rotation X)

/-- Equivariant chains supported on an invariant subspace, expressed on
the projection of the actual equivariant generator to X. -/
def mfEquivSupported (T : Set X) (n : ℕ) :
    Submodule ℤ (augmentedEquivChain Y Jdx X a n) :=
  Submodule.span ℤ {c | ∃ (g : EquivariantAugmentedGenN Y Jdx X a n)
    (u : EquivariantAugmentedOr Y Jdx X a g.1),
    Set.range (fun x => (g.1.f x).1) ⊆ T ∧ c =
      DirectSum.lof ℤ (EquivariantAugmentedGenN Y Jdx X a n)
        (fun z => EquivariantAugmentedOr Y Jdx X a z.1) g u}

/-- The relative circle-MF model, including its actual total differential. -/
structure MFEquivPairModel (T : Set X) (R : Type) [CommRing R] where
  horiz : EquivariantAugmentedHorizontal Y Jdx X a
  C : ChainComplex (ModuleCat.{0} R) ℕ
  rep : ∀ n, ↥(C.X n) ≃ₗ[R]
    TensorProduct ℤ R (augmentedEquivChain Y Jdx X a n ⧸ mfEquivSupported Y Jdx a T n)
  differential : ∀ n (r : R) (x : augmentedEquivChain Y Jdx X a (n+1)),
    rep n ((C.d (n+1) n).hom ((rep (n+1)).symm
      (r ⊗ₜ[ℤ] (Submodule.mkQ (mfEquivSupported Y Jdx a T (n+1))) x))) =
      r ⊗ₜ[ℤ] (Submodule.mkQ (mfEquivSupported Y Jdx a T n))
        (augmentedEquivTotalDiff Y Jdx X a horiz n x)
/-- Equivariant postcomposition (8.7.27) keeps the universal bundle component
and the oriented member fixed. -/
def mfEquivPostcompose {V : Type} [TopologicalSpace V] (b : Rotation V)
    (f : ContinuousMap X V) (he : IsEquivariant a b f) (n : ℕ) :
    augmentedEquivChain Y Jdx X a n →ₗ[ℤ] augmentedEquivChain Y Jdx V b n :=
  DirectSum.toModule ℤ _ _ (fun g =>
    DirectSum.lof ℤ (EquivariantAugmentedGenN Y Jdx V b n)
      (fun z => EquivariantAugmentedOr Y Jdx V b z.1)
      ⟨⟨g.1.i, g.1.k, fun z => (f (g.1.f z).1, (g.1.f z).2),
        (f.continuous.comp g.1.cont.fst).prod_mk g.1.cont.snd,
        g.1.over, by
          intro c x v
          change (f (g.1.f ((Y.S.rotM g.1.i).act c x, v)).1,
            (g.1.f ((Y.S.rotM g.1.i).act c x, v)).2) =
            (b.act c (f (g.1.f (x,v)).1), Y.P.rot.act c (g.1.f (x,v)).2)
          rw [g.1.equiv c x v]
          exact Prod.ext (he c _) rfl⟩, g.2⟩)

/-- An actual induced map on the circle-MF pair, on chain representatives. -/
def MFEquivPairModel.Induced {Y : CircleMFSet I} {Jdx : Type} {a : Rotation X} {V : Type} [TopologicalSpace V] {b : Rotation V}
    {T : Set X} {U : Set V} {R : Type} [CommRing R]
    (M : MFEquivPairModel Y Jdx a T R) (N : MFEquivPairModel Y Jdx b U R)
    (f : ContinuousMap X V) (he : IsEquivariant a b f) (g : M.C ⟶ N.C) : Prop :=
  ∀ n (r : R) (x : augmentedEquivChain Y Jdx X a n),
    N.rep n ((g.f n).hom ((M.rep n).symm
      (r ⊗ₜ[ℤ] (Submodule.mkQ (mfEquivSupported Y Jdx a T n)) x))) =
      r ⊗ₜ[ℤ] (Submodule.mkQ (mfEquivSupported Y Jdx b U n))
        (mfEquivPostcompose Y Jdx a b f he n x)
end MFEquiv

section MFEquivAtlas
variable {I X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
  (A : GA.Atlas X ι d) (C : CircleAtlas A) (Y : CircleMFSet I) (Jdx R : Type) [CommRing R]

/-- Actual normal-deformation terms of the circle-MF virtual complex, with
the shift by one in equivariant chain degree required by Definition 8.4.2. -/
structure MFEquivAtlasTerm (U V : Finset ι) where
  rel : MFEquivPairModel Y Jdx (C.deformRotation U V)
    (VA.supp A U V (VA.fullSupport X))ᶜ R
  bd : MFEquivPairModel Y Jdx
    ((C.deformRotation U V).restrict (VA.boundaryPart A U V)
      (fun t x hx => (C.deform_boundary U V t x).mpr hx))
    (VA.boundarySupport A U V (VA.fullSupport X))ᶜ R
  act : GA.Gamma A.lab Finset.univ → (rel.C ⟶ rel.C)
  act_eq : ∀ g, rel.Induced rel ⟨VA.deformAct A U V g, VA.continuous_deformAct A U V g⟩
    (fun c x => (C.deform_commutes U V g c x).symm) (act g)
  act_one : act 1 = 𝟙 _
  act_mul : ∀ g h, act (g*h) = act h ≫ act g
  bdAct : GA.Gamma A.lab Finset.univ → (bd.C ⟶ bd.C)
  bdAct_eq : ∀ g, bd.Induced bd (VA.boundaryAct A U V g)
    (fun c x => Subtype.ext ((C.deform_commutes U V g c x.1).symm)) (bdAct g)
  bdAct_one : bdAct 1 = 𝟙 _
  bdAct_mul : ∀ g h, bdAct (g*h) = bdAct h ≫ bdAct g
  incl : bd.C ⟶ rel.C
  incl_eq : bd.Induced rel ⟨Subtype.val, continuous_subtype_val⟩ (fun _ _ => rfl) incl
  incl_comm : ∀ g, bdAct g ≫ incl = incl ≫ act g

def MFEquivAtlasTerm.relCx {U V : Finset ι} (M : MFEquivAtlasTerm A C Y Jdx R U V) :=
  (HA.regradeFunctor R (d + (GA.dimE A.lab Finset.univ : ℤ) - 1)).obj
    (VA.fixedChains R A.lab Finset.univ M.rel.C M.act)

def MFEquivAtlasTerm.bdCx {U V : Finset ι} (M : MFEquivAtlasTerm A C Y Jdx R U V) :=
  (HA.regradeFunctor R (d + (GA.dimE A.lab Finset.univ : ℤ) - 1)).obj
    (VA.fixedChains R A.lab Finset.univ M.bd.C M.bdAct)

structure MFEquivAtlasAssembly where
  term : ∀ U V, MFEquivAtlasTerm A C Y Jdx R U V
  units : GA.UnitsAt A.lab R
  relTransfer : ∀ {U V U' V'} (a : U ⊆ U') (b : U' ⊆ V') (c : V' ⊆ V),
    (term U V).rel.C ⟶ (term U' V').rel.C
  relTransfer_eq : ∀ {U V U' V'} (a : U ⊆ U') (b : U' ⊆ V') (c : V' ⊆ V),
    (term U V).rel.Induced (term U' V').rel (VA.deformMap A U V a b c)
      (C.deformMap_equivariant U V a b c) (relTransfer a b c)
  relTransfer_comm : ∀ {U V U' V'} (a : U ⊆ U') (b : U' ⊆ V') (c : V' ⊆ V) g,
    (term U V).act g ≫ relTransfer a b c = relTransfer a b c ≫ (term U' V').act g
  bdTransfer : ∀ {U V U' V'} (a : U ⊆ U') (b : U' ⊆ V') (c : V' ⊆ V),
    (term U V).bd.C ⟶ (term U' V').bd.C
  bdTransfer_eq : ∀ {U V U' V'} (a : U ⊆ U') (b : U' ⊆ V') (c : V' ⊆ V),
    (term U V).bd.Induced (term U' V').bd (VA.boundaryDeformMap A U V a b c)
      (fun t x => Subtype.ext (C.deformMap_equivariant U V a b c t x.1)) (bdTransfer a b c)
  bdTransfer_comm : ∀ {U V U' V'} (a : U ⊆ U') (b : U' ⊆ V') (c : V' ⊆ V) g,
    (term U V).bdAct g ≫ bdTransfer a b c = bdTransfer a b c ≫ (term U' V').bdAct g
  relDiag : HA.Diagram R (Finset ι)
  bdDiag : HA.Diagram R (Finset ι)
  relIso : ∀ U V (h : U ≤ V), relDiag.obj U V h ≅ (term U V).relCx
  bdIso : ∀ U V (h : U ≤ V), bdDiag.obj U V h ≅ (term U V).bdCx
  bdArrow : HA.DiagramHom bdDiag relDiag
  relTransfer_diagram : ∀ {U V U' V'} (h : U ≤ V) (a : U ≤ U') (b : U' ≤ V') (c : V' ≤ V),
    (relIso U V h).inv ≫ relDiag.map h b a c ≫ (relIso U' V' b).hom =
      VA.transitionWeight A.lab R units V V' •
        (HA.regradeFunctor R (d + (GA.dimE A.lab Finset.univ : ℤ)-1)).map
          (VA.fixedMap R A.lab Finset.univ (term U V).rel.C (term U V).act
            (term U' V').rel.C (term U' V').act (relTransfer a b c) (relTransfer_comm a b c))
  bdTransfer_diagram : ∀ {U V U' V'} (h : U ≤ V) (a : U ≤ U') (b : U' ≤ V') (c : V' ≤ V),
    (bdIso U V h).inv ≫ bdDiag.map h b a c ≫ (bdIso U' V' b).hom =
      VA.transitionWeight A.lab R units V V' •
        (HA.regradeFunctor R (d + (GA.dimE A.lab Finset.univ : ℤ)-1)).map
          (VA.fixedMap R A.lab Finset.univ (term U V).bd.C (term U V).bdAct
            (term U' V').bd.C (term U' V').bdAct (bdTransfer a b c) (bdTransfer_comm a b c))
  bdArrow_eq : ∀ U V (h : U ≤ V),
    (bdIso U V h).inv ≫ bdArrow.app U V h ≫ (relIso U V h).hom =
      (HA.regradeFunctor R (d + (GA.dimE A.lab Finset.univ : ℤ)-1)).map
        (VA.fixedMap R A.lab Finset.univ (term U V).bd.C (term U V).bdAct
          (term U V).rel.C (term U V).act (term U V).incl (term U V).incl_comm)

def MFEquivAtlasAssembly.virtualRel (M : MFEquivAtlasAssembly A C Y Jdx R) :=
  HA.totalDiagram M.relDiag

def MFEquivAtlasAssembly.virtualBd (M : MFEquivAtlasAssembly A C Y Jdx R) :=
  HA.totalDiagram M.bdDiag
end MFEquivAtlas

instance closedPiecesCompactZero {X : Type} [TopologicalSpace X] [CompactSpace X]
    (B : ClosedPieces X) : CompactSpace ↥B.pieceZero :=
  isCompact_iff_compactSpace.mp B.closed_and_cover.1.isCompact

instance closedPiecesCompactOne {X : Type} [TopologicalSpace X] [CompactSpace X]
    (B : ClosedPieces X) : CompactSpace ↥B.pieceOne :=
  isCompact_iff_compactSpace.mp B.closed_and_cover.2.1.isCompact

section MixedLocal
variable {I I' X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
  (A : GA.Atlas X ι d) (B : ClosedPieces X) (Y : MFSet I) (Yc : CircleMFSet I')
  (Jdx R : Type) [CommRing R]

/-- (8.7.43), a split local atlas: the two thickenings are obtained by
removing the opposite piece of the original zero set. Their charts and labels
are identified with the original restricted charts. -/
def mfRemoved (side : Bool) (U : Finset ι) : Set (A.charts.space U) :=
  {y | ∃ x : X, B.side x = side ∧ GA.Foot A.transitions ∅ U y (A.base x)}

structure MFSplitLocalModel where
  A0 : GA.Atlas ↥B.pieceZero ι d
  A1 : GA.Atlas ↥B.pieceOne ι d
  label0 : A0.lab = A.lab
  label1 : A1.lab = A.lab
  chart0 : ∀ U, A0.charts.space U ≃ₜ ↥((mfRemoved A B true U)ᶜ)
  chart1 : ∀ U, A1.charts.space U ≃ₜ ↥((mfRemoved A B false U)ᶜ)
  base0 : ∀ x, (chart0 ∅ (A0.base x)).1 = A.base x.1
  base1 : ∀ x, (chart1 ∅ (A1.base x)).1 = A.base x.1
  foot0 : ∀ U V y x, GA.Foot A0.transitions U V y x ↔
    GA.Foot A.transitions U V (chart0 V y).1 (chart0 U x).1
  foot1 : ∀ U V y x, GA.Foot A1.transitions U V y x ↔
    GA.Foot A.transitions U V (chart1 V y).1 (chart1 U x).1
  coord0 : ∀ U a y, HEq (A0.charts.coord U a y) (A.charts.coord U a (chart0 U y).1)
  coord1 : ∀ U a y, HEq (A1.charts.coord U a y) (A.charts.coord U a (chart1 U y).1)
  reg0 : ∀ U y, y ∈ A0.charts.reg U ↔ (chart0 U y).1 ∈ A.charts.reg U
  reg1 : ∀ U y, y ∈ A1.charts.reg U ↔ (chart1 U y).1 ∈ A.charts.reg U
  bd0 : ∀ U y, y ∈ A0.charts.bd U ↔ (chart0 U y).1 ∈ A.charts.bd U
  bd1 : ∀ U y, y ∈ A1.charts.bd U ↔ (chart1 U y).1 ∈ A.charts.bd U
  act0 : ∀ U g y, (chart0 U (A0.charts.act U g y)).1 =
    A.charts.act U (cast (congrArg (fun L => GA.Gamma L U) label0) g) (chart0 U y).1
  act1 : ∀ U g y, (chart1 U (A1.charts.act U g y)).1 =
    A.charts.act U (cast (congrArg (fun L => GA.Gamma L U) label1) g) (chart1 U y).1
  C1 : CircleAtlas A1
  units0 : GA.UnitsAt A0.lab R
  M0 : MFAtlasAssembly A0 Y Jdx R units0
  orbit_units : orbitUnits R C1.base Set.univ
  M1 : MFEquivAtlasAssembly A1 C1 Yc Jdx R
end MixedLocal

section MixedResolution
variable {Z : FA.SimpBase.{0}} {P : FA.Generators.{0,0} Z.toSemiBase}
  {H : Type} [Group H]
  {E : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H}
  {A : FA.EquivariantCornerAtlas E}
  {ω : FA.CornerAtlas.EquivariantCoherentOrientation E A}
  {C : CircleFlowStructure E A} (B : ClosedFlowPartition C)
  {R : Type} [CommRing R]

/-- (8.7.45)--(8.7.54): an actual mixed resolution choice above a
new-model simplex, with the split chart assemblies of its pullback.
The mixed obstruction term is on the actual obstruction vectors, shifted by one. -/
structure MFMixedCell {n : ℕ} (ρ : MFAugmentedResolutionCell E A ω R n) where
  piece : ∀ t s u (h : s ≤ u),
    ClosedPieces ↥(VA.closedStratum (ρ.subAtlas.atlas t u).baseStrata ⟨s,h⟩)
  piece_eq : ∀ t s u h x, (piece t s u h).side x =
    (B.pieces (t.along ρ.toSemiMap.toHom)).side
      (cast (congrArg (fun (W : FA.FModule TopCat (FA.Generators.pullback ρ.toSemiMap.toHom P)) => ↥(W.obj t)) ρ.pullback_fmodule) x.1.1)
  localModel : ∀ t s u (h : s ≤ u),
    MFSplitLocalModel (FA.AugmentedFlow.closedA ρ.geom t h) (piece t s u h)
      (ρ.Y.mf t) (ρ.Ycirc.mf t)
      (implicitAtlasIndex ρ.pullbackDiagram.toFlowCategoryDiagram ρ.subAtlas.index t) R
  relDiag0 : ∀ t, HA.Diagram R (ρ.pullbackDiagram.X.Strata t)
  relDiag1 : ∀ t, HA.Diagram R (ρ.pullbackDiagram.X.Strata t)
  bdDiag0 : ∀ t, HA.Diagram R (ρ.pullbackDiagram.X.Strata t)
  bdDiag1 : ∀ t, HA.Diagram R (ρ.pullbackDiagram.X.Strata t)
  relIso0 : ∀ t s u (h : s ≤ u), (relDiag0 t).obj s u h ≅
    FA.AugmentedFlow.shiftCx (s.codim : ℤ) (localModel t s u h).M0.virtualRel
  relIso1 : ∀ t s u (h : s ≤ u), (relDiag1 t).obj s u h ≅
    FA.AugmentedFlow.shiftCx (s.codim : ℤ) (localModel t s u h).M1.virtualRel
  bdIso0 : ∀ t s u (h : s ≤ u), (bdDiag0 t).obj s u h ≅
    (if s.codim = 0 ∧ u.codim = 0 then (localModel t s u h).M0.virtualBd
     else FA.AugmentedFlow.shiftCx (s.codim : ℤ) (localModel t s u h).M0.virtualRel)
  bdIso1 : ∀ t s u (h : s ≤ u), (bdDiag1 t).obj s u h ≅
    (if s.codim = 0 ∧ u.codim = 0 then (localModel t s u h).M1.virtualBd
     else FA.AugmentedFlow.shiftCx (s.codim : ℤ) (localModel t s u h).M1.virtualRel)
  W_vir : FA.FModule (FA.SuperComplex R) (FA.Generators.pullback ρ.toSemiMap.toHom P)
  W_bd : FA.FModule (FA.SuperComplex R) (FA.Generators.pullback ρ.toSemiMap.toHom P)
  W_obs : FA.FModule (FA.SuperComplex R) (FA.Generators.pullback ρ.toSemiMap.toHom P)
  Mvir : MixedFModuleDecomposition R W_vir
  Mbd : MixedFModuleDecomposition R W_bd
  Mobs : MixedFModuleDecomposition R W_obs
  pieceRel0 : ∀ t, Mvir.piece0 t ≅
    FA.AugmentedFlow.shiftCx (-t.vdim) (HA.totalDiagram (relDiag0 t))
  pieceRel1 : ∀ t, Mvir.piece1 t ≅
    FA.AugmentedFlow.shiftCx (-t.vdim) (HA.totalDiagram (relDiag1 t))
  pieceBd0 : ∀ t, Mbd.piece0 t ≅ FA.AugmentedFlow.shiftCx (-t.vdim) (HA.totalDiagram (bdDiag0 t))
  pieceBd1 : ∀ t, Mbd.piece1 t ≅ FA.AugmentedFlow.shiftCx (-t.vdim) (HA.totalDiagram (bdDiag1 t))
  faceVir : MixedFModuleFaceCompat Mvir
  prodVir : MixedFModuleProductCompat Mvir
  faceBd : MixedFModuleFaceCompat Mbd
  prodBd : MixedFModuleProductCompat Mbd
  faceObs : MixedFModuleFaceCompat Mobs
  prodObs : MixedFModuleProductCompat Mobs
  obsEq0 : ∀ t, Mobs.piece0 t ≅ ρ.obstruction.obj t
  obsRaw1 : ∀ t u, MFEquivPairModel (ρ.Ycirc.mf t)
    (implicitAtlasIndex ρ.pullbackDiagram.toFlowCategoryDiagram ρ.subAtlas.index t)
    (Rotation.trivial (GA.E (ρ.subAtlas.atlas t u).atlas.lab Finset.univ)) ({0}ᶜ) R
  obsRawAct : ∀ t u, GA.Gamma (ρ.subAtlas.atlas t u).atlas.lab Finset.univ →
    ((obsRaw1 t u).C ⟶ (obsRaw1 t u).C)
  obsDiag1 : ∀ t, HA.Diagram R (ρ.pullbackDiagram.X.Strata t)
  obsTermIso1 : ∀ t s u (h : s ≤ u), (obsDiag1 t).obj s u h ≅
    (HA.regradeFunctor R ((GA.dimE (ρ.subAtlas.atlas t u).atlas.lab Finset.univ : ℤ) - 1)).obj
      (VA.fixedChains R (ρ.subAtlas.atlas t u).atlas.lab Finset.univ
        (obsRaw1 t u).C (obsRawAct t u))
  obsEq1 : ∀ t, Mobs.piece1 t ≅ HA.totalDiagram (obsDiag1 t)
  -- Comparison (8.7.45)--(8.7.46) and pushforward (8.7.53).
  relInc : ∀ t, Mvir.piece0 t ⟶ ρ.relative.obj t
  relTransfer : ∀ t, Mvir.piece1 t ⟶ ρ.relative.obj t
  bdInc : ∀ t, Mbd.piece0 t ⟶ ρ.boundary.obj t
  bdTransfer : ∀ t, Mbd.piece1 t ⟶ ρ.boundary.obj t
  compareRel : MixedVirtualComparisonStatement Mvir relInc relTransfer
  compareBd : MixedVirtualComparisonStatement Mbd bdInc bdTransfer
  maps : MixedObstructionFModuleMaps R W_vir W_obs ρ.obstruction Mobs
  ordinaryMap_eq : ∀ t q x, maps.ordIso t q x = ((obsEq0 t).hom.f q).hom x
  -- The lifted chain and fundamental evaluation of (8.7.54).
  chainSystem : FA.Resolution.ChainSystemData W_vir FA.FreeResolution.cochainDegree
  relAct : ∀ (g : H) t, W_vir.obj t ⟶ W_vir.obj (ρ.pullbackDiagram.gen.triple g t)
  relAct_one : ∀ t, HEq (relAct 1 t) (𝟙 (W_vir.obj t))
  relAct_mul : ∀ g h t, HEq (relAct (g*h) t)
    (relAct h t ≫ relAct g (ρ.pullbackDiagram.gen.triple h t))
  chain_invariant : ∀ g t, HEq
    (((relAct g t).f (FA.FreeResolution.cochainDegree t)).hom (chainSystem.chain t))
    (chainSystem.chain (ρ.pullbackDiagram.gen.triple g t))
  replacement : W_obs.CofibrantReplacement
  /-- The system of chains `λ̃` on `Q` lifting `s_*λ`. -/
  liftSystem : FA.Resolution.ChainSystemData replacement.Q FA.FreeResolution.cochainDegree
  liftAct : ∀ (g : H) t, replacement.Q.obj t ⟶ replacement.Q.obj (ρ.pullbackDiagram.gen.triple g t)
  liftAct_one : ∀ t, HEq (liftAct 1 t) (𝟙 (replacement.Q.obj t))
  liftAct_mul : ∀ g h t, HEq (liftAct (g*h) t)
    (liftAct h t ≫ liftAct g (ρ.pullbackDiagram.gen.triple h t))
  lift_invariant : ∀ g t, HEq
    (((liftAct g t).f (FA.FreeResolution.cochainDegree t)).hom (liftSystem.chain t))
    (liftSystem.chain (ρ.pullbackDiagram.gen.triple g t))
  lifted_eq : ∀ t, ((replacement.π.app t).f (FA.FreeResolution.cochainDegree t)).hom
      (liftSystem.chain t) =
    ((maps.pushHom.app t).f (FA.FreeResolution.cochainDegree t)).hom (chainSystem.chain t)
  bdArrow : W_bd ⟶ W_vir
  mu : ∀ t, (W_bd.obj t).X (FA.FreeResolution.cochainDegree t + 1)
  mu_closed : ∀ t, ((W_bd.obj t).d (FA.FreeResolution.cochainDegree t+1)
    (FA.FreeResolution.cochainDegree t+2)).hom (mu t) = 0
  d_chain : ∀ t, ((W_vir.obj t).d (FA.FreeResolution.cochainDegree t)
    (FA.FreeResolution.cochainDegree t+1)).hom (chainSystem.chain t) =
    ((bdArrow.app t).f (FA.FreeResolution.cochainDegree t+1)).hom (mu t)
  coneIso : ∀ t (h : ρ.pullbackDiagram.X.Supp t),
    (CochainComplex.mappingCone (bdArrow.app t)).homology (FA.FreeResolution.cochainDegree t) ≅
      ModuleCat.of R ↥(GA.coeffSections (ρ.pullbackOrientation.O t
          (FA.FModule.Strata.top ρ.pullbackDiagram.X t h)) R)
  pair_class : ∀ t (h : ρ.pullbackDiagram.X.Supp t),
    ∃ z : (CochainComplex.mappingCone (bdArrow.app t)).cycles (FA.FreeResolution.cochainDegree t),
      ((CochainComplex.mappingCone (bdArrow.app t)).iCycles (FA.FreeResolution.cochainDegree t)).hom z =
        ((CochainComplex.mappingCone.inl (bdArrow.app t)).v (FA.FreeResolution.cochainDegree t+1)
          (FA.FreeResolution.cochainDegree t) (by omega)).hom (-(mu t)) +
        ((CochainComplex.mappingCone.inr (bdArrow.app t)).f (FA.FreeResolution.cochainDegree t)).hom
          (chainSystem.chain t) ∧
      (coneIso t h).hom.hom (((CochainComplex.mappingCone (bdArrow.app t)).homologyπ
        (FA.FreeResolution.cochainDegree t)).hom z) =
          -- the sign convention of `ResolutionChainData.pair_class`
          ((t.vdim.negOnePow : ℤˣ) : ℤ) •
          GA.oneSection (ρ.pullbackOrientation.O t
            (FA.FModule.Strata.top ρ.pullbackDiagram.X t h)) R
            (ρ.pullbackOrientation.ω t h) (ρ.pullbackOrientation.ω_section t h)
  fundamental : FA.FModule.Hom replacement.Q ρ.const
  liftToOrdGysin : replacement.Q ⟶ ρ.replacement.Q
  liftToOrdZero : replacement.Q ⟶ ρ.replacement.Q
  liftGysin_comm : liftToOrdGysin ≫ ρ.replacement.π = replacement.π ≫ maps.gysinHom
  liftZero_comm : liftToOrdZero ≫ ρ.replacement.π = replacement.π ≫ maps.zeroHom
  fundamental_gysin : liftToOrdGysin ≫ ρ.fundamentalMap = fundamental
  fundamental_zero : liftToOrdZero ≫ ρ.fundamentalMap = fundamental

/-- The lifted chain `λ̃_{σ,p,q}` of the mixed cell, of cochain degree `-vdim`. -/
def MFMixedCell.lifted {B : ClosedFlowPartition C} {n : ℕ}
    {ρ : MFAugmentedResolutionCell E A ω R n}
    (M : MFMixedCell B ρ) (t : FA.FlowTriple (FA.Generators.pullback ρ.toSemiMap.toHom P)) :
    (M.replacement.Q.obj t).X (FA.FreeResolution.cochainDegree t) :=
  M.liftSystem.chain t

/-- The mixed-resolution coefficient, computed by the actual fundamental
class map of (8.7.54), not an unrelated scalar, in virtual dimension `0`. -/
def mfMixedCoefficient {n : ℕ} {ρ : MFAugmentedResolutionCell E A ω R n}
    (M : MFMixedCell B ρ) (t : FA.FlowTriple (FA.Generators.pullback ρ.toSemiMap.toHom P)) : R :=
  if h : t.vdim = 0 then
    (ρ.constIso t).symm (((M.fundamental.app t).f 0).hom
      (((M.replacement.Q.obj t).XIsoOfEq
        (show FA.FreeResolution.cochainDegree t = 0 by
          unfold FA.FreeResolution.cochainDegree; omega)).hom.hom (M.lifted t)))
  else 0
end MixedResolution/-- The coefficient at any face of a mixed resolution simplex, with the
same zero convention for inadmissible triples as the ordinary resolution. -/
def mfMixedCoefficientAt {Z : FA.SimpBase.{0}} {P : FA.Generators.{0,0} Z.toSemiBase}
    {H : Type} [Group H] {E : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H}
    {A : FA.EquivariantCornerAtlas E} {ω : FA.CornerAtlas.EquivariantCoherentOrientation E A}
    {C : CircleFlowStructure E A} {B : ClosedFlowPartition C} {R : Type} [CommRing R]
    {n : ℕ} {ρ : MFAugmentedResolutionCell E A ω R n} (M : MFMixedCell B ρ)
    {m : ℕ} (σ : (FA.SemiBase.stdSimplex n).cell m)
    (p : (FA.Generators.pullback ρ.toSemiMap.toHom P).gen ((FA.SemiBase.stdSimplex n).vertex σ))
    (q : (FA.Generators.pullback ρ.toSemiMap.toHom P).gen ((FA.SemiBase.stdSimplex n).lastVertex σ)) : R :=
  if h : 0 < m ∨ (FA.Generators.pullback ρ.toSemiMap.toHom P).action _ p <
      (FA.Generators.pullback ρ.toSemiMap.toHom P).action _ q then
    mfMixedCoefficient B M ⟨m,σ,p,q,h⟩ else 0

/-- Equation (8.7.44) with the middle resolution supplied with actual mixed
MF data on every simplex, and with the middle nerve coefficients determined
by evaluation of its lifted chain as in (8.7.54). -/
structure MFMixedNerveData {Z : FA.SimpBase.{0}} {P : FA.Generators.{0,0} Z.toSemiBase}
    {H : Type} [Group H] {E : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H}
    {A : FA.EquivariantCornerAtlas E} {ω : FA.CornerAtlas.EquivariantCoherentOrientation E A}
    {C : CircleFlowStructure E A} (B : ClosedFlowPartition C) (R : Type) [CommRing R]
    {S : Type} [Ring S] {G : FA.GradedRingStr S}
    (zz : MixedResolutionZigZag.{0,0} Z S G) where
  cell : ∀ {n}, zz.ZtildeB.cell n → MFAugmentedResolutionCell E A ω R n
  mixed : ∀ {n} (v : zz.ZtildeB.cell n), MFMixedCell B (cell v)
  proj_eq : ∀ {n} (v : zz.ZtildeB.cell n),
    (cell v).toSemiMap.app n (FA.topStdSimplex n) = zz.projB.app n v
  face_eq : ∀ {m k} (v : zz.ZtildeB.cell m) (f : Fin (k+1) → Fin (m+1)) (hf : StrictMono f)
    {j : ℕ} (τ : (FA.SemiBase.stdSimplex k).cell j),
    (cell (zz.ZtildeB.face v f hf)).toSemiMap.app j τ =
      (cell v).toSemiMap.app j ⟨f ∘ τ.1, hf.comp τ.2⟩
  coeff_face : ∀ {m k} (v : zz.ZtildeB.cell m) (f : Fin (k+1) → Fin (m+1)) (hf : StrictMono f)
    {j : ℕ} (τ : (FA.SemiBase.stdSimplex k).cell j),
    HEq (mfMixedCoefficientAt (mixed (zz.ZtildeB.face v f hf)) τ)
      (mfMixedCoefficientAt (mixed v) ⟨f ∘ τ.1, hf.comp τ.2⟩)
  carrier : ∀ v : zz.ZtildeB.cell 0,
    (zz.diagB.obj v).carrier ≃ FA.novikovSubmodule R
      (P.grade (zz.projB.app 0 v)) (P.action (zz.projB.app 0 v))
  left_base : ∀ {n} (v : zz.ZtildeB.cell n),
    zz.projB.app 0 (zz.ZtildeB.vertex v) =
      (cell v).toSemiMap.app 0 ((FA.SemiBase.stdSimplex n).vertex (FA.topStdSimplex n))
  right_base : ∀ {n} (v : zz.ZtildeB.cell n),
    zz.projB.app 0 (zz.ZtildeB.lastVertex v) =
      (cell v).toSemiMap.app 0 ((FA.SemiBase.stdSimplex n).lastVertex (FA.topStdSimplex n))
  nerve_eq : ∀ {n} (v : zz.ZtildeB.cell n)
    (x : (zz.diagB.obj (zz.ZtildeB.vertex v)).carrier)
    (q : P.gen (zz.projB.app 0 (zz.ZtildeB.lastVertex v))),
    (carrier (zz.ZtildeB.lastVertex v) ((zz.diagB.map v).toLinearMap x)).val q =
      ∑ᶠ p : P.gen (zz.projB.app 0 (zz.ZtildeB.vertex v)),
        (carrier (zz.ZtildeB.vertex v) x).val p *
          mfMixedCoefficientAt (mixed v) (FA.topStdSimplex n)
            (cast (congrArg P.gen (left_base v)) p) (cast (congrArg P.gen (right_base v)) q)

/-- Theorem 8.7.13, pp. 90--94. Both resolutions are the new model of §8.7.4.
The diagonal spaces over degenerate simplices are assumed regular
(`FA.DegenerateDiagonalRegular`, the form of Definition 7.7.6 (i)–(ii) used for Floer descent):
`DegenerateSystemConditions` alone constrains a function `orient` unrelated to `ω`, and allows
`ω = 0`, for which the degenerate edges cannot act by the identity.  The localized orientation
`ω0` is only asserted to exist; it is not identified with the restriction of `ω`, since the
library has no restriction operator for coherent orientations.
The geometric premises of Definition 7.7.6 are used; the existence and lifting
properties of the augmented resolutions, their mixed comparison, and the
descent are conclusions. In particular no identification with §7's *old*
resolution is made (Remark 8.7.12). -/
def CircleLocalizationStatement : Prop :=
  ∀ (Z : FA.SimpBase.{0}) (P : FA.Generators.{0,0} Z.toSemiBase)
    (H : Type) [Group H]
    (E : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H)
    (A : FA.EquivariantCornerAtlas E) (ω : FA.CornerAtlas.EquivariantCoherentOrientation E A)
    (R : Type) [CommRing R] (Γ : FA.GradedActionGroup H)
    (G : FA.GradedRingStr (FA.NovikovRing R Γ))
    (reg : ∀ (v : Z.cell 0) (p : P.gen v),
      Set (FA.degenerateFlowSpace E (FA.degenerateSimplex Z v)
        (FA.degenerateSimplex_vertex Z v) (FA.degenerateSimplex_lastVertex Z v) 1 p p))
    (orient : ∀ (v : Z.cell 0) (p : P.gen v),
      FA.degenerateFlowSpace E (FA.degenerateSimplex Z v)
        (FA.degenerateSimplex_vertex Z v) (FA.degenerateSimplex_lastVertex Z v) 1 p p → R),
  let S := FA.NovikovRing R Γ
  (∀ k (x : S), x ∈ G.piece k ↔ x.val ∈ FA.novikovPiece R Γ.gr Γ.a k) →
  (Γ.gr = E.gen.gr ∧ Γ.a = E.gen.a) →
  (∀ v : Z.cell 0, FA.DegenerateSystemConditions E (FA.degenerateSimplex Z v)
    (FA.degenerateSimplex_vertex Z v) (FA.degenerateSimplex_lastVertex Z v) R (reg v) (orient v)) →
  (∀ t s, GA.UnitsAt (A.atlas t s).atlas.lab R) →
  FA.DegenerateDiagonalRegular E A ω →
  ∀ (C : CircleFlowStructure E A) (B : ClosedFlowPartition C),
    (∀ t, orbitUnits R (C.rotation t) (B.pieces t).pieceOne) →
    ∃ (E0 : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H)
      (i : ClosedFlowInclusion B E0) (A0 : FA.EquivariantCornerAtlas E0),
    LocalizedCornerAtlas i A0 ∧
    ∃ (ω0 : FA.CornerAtlas.EquivariantCoherentOrientation E0 A0)
      (F : MFResolutionFaceData (E := E) (A := A) (ω := ω) (R := R))
      (F0 : MFResolutionFaceData (E := E0) (A := A0) (ω := ω0) (R := R))
      (π : FA.SemiMap (mfResolutionSemiBase F) Z.toSemiBase)
      (π0 : FA.SemiMap (mfResolutionSemiBase F0) Z.toSemiBase)
      (Ht : FA.DgNerveDiagram.{0,1,0} (mfResolutionSemiBase F) S G)
      (Ht0 : FA.DgNerveDiagram.{0,1,0} (mfResolutionSemiBase F0) S G)
      (carrierEquiv : ∀ v : (mfResolutionSemiBase F).cell 0,
        (Ht.obj v).carrier ≃ FA.novikovSubmodule R
          (P.grade (v.toSemiMap.app 0 (FA.topStdSimplex 0)))
          (P.action (v.toSemiMap.app 0 (FA.topStdSimplex 0))))
      (carrierEquiv0 : ∀ v : (mfResolutionSemiBase F0).cell 0,
        (Ht0.obj v).carrier ≃ FA.novikovSubmodule R
          (P.grade (v.toSemiMap.app 0 (FA.topStdSimplex 0)))
          (P.action (v.toSemiMap.app 0 (FA.topStdSimplex 0))))
      (reg0 : ∀ (v : Z.cell 0) (p : P.gen v),
        Set (FA.degenerateFlowSpace E0 (FA.degenerateSimplex Z v)
          (FA.degenerateSimplex_vertex Z v) (FA.degenerateSimplex_lastVertex Z v) 1 p p))
      (orient0 : ∀ (v : Z.cell 0) (p : P.gen v),
        FA.degenerateFlowSpace E0 (FA.degenerateSimplex Z v)
          (FA.degenerateSimplex_vertex Z v) (FA.degenerateSimplex_lastVertex Z v) 1 p p → R),
    (Γ.gr = E0.gen.gr ∧ Γ.a = E0.gen.a) ∧
    (∀ v : Z.cell 0, FA.DegenerateSystemConditions E0 (FA.degenerateSimplex Z v)
      (FA.degenerateSimplex_vertex Z v) (FA.degenerateSimplex_lastVertex Z v) R (reg0 v) (orient0 v)) ∧
    (∀ {n : ℕ} (ρ : (mfResolutionSemiBase F).cell n), π.app n ρ = ρ.toSemiMap.app n (FA.topStdSimplex n)) ∧
    (∀ {n : ℕ} (ρ : (mfResolutionSemiBase F0).cell n), π0.app n ρ = ρ.toSemiMap.app n (FA.topStdSimplex n)) ∧
    (∀ v, IsMFNovikovCarrier E (v.toSemiMap.app 0 (FA.topStdSimplex 0)) (Ht.obj v) (carrierEquiv v)) ∧
    (∀ v, IsMFNovikovCarrier E0 (v.toSemiMap.app 0 (FA.topStdSimplex 0)) (Ht0.obj v) (carrierEquiv0 v)) ∧
    IsMFResolutionDiagram Ht carrierEquiv ∧ IsMFResolutionDiagram Ht0 carrierEquiv0 ∧
    FA.boundaryLifting π ∧ FA.hornLifting π ∧ FA.boundaryLifting π0 ∧ FA.hornLifting π0 ∧
    ∃ (zz : MixedResolutionZigZag.{0,0} Z S G)
      (j : FA.SemiMap zz.Ztilde (mfResolutionSemiBase F))
      (j0 : FA.SemiMap zz.Ztilde0 (mfResolutionSemiBase F0))
      (M : MFMixedNerveData (ω := ω) B R zz),
    (∀ v, IsMFNovikovCarrier E (zz.projB.app 0 v) (zz.diagB.obj v) (M.carrier v)) ∧
    π.comp j = zz.proj ∧ π0.comp j0 = zz.proj0 ∧
    Nonempty (FA.DescentComparison j zz.diag Ht.toH0Diagram) ∧
    Nonempty (FA.DescentComparison j0 zz.diag0 Ht0.toH0Diagram) ∧
    -- The two maps from the mixed construction compare the actual coefficients of its endpoints.
    (∀ {n} (v : zz.ZtildeA.cell n),
      let ρ := j.app n (zz.mapAToBase.app n v)
      let σ := M.cell (zz.mapAToB.app n v)
      ρ.toSemiMap = σ.toSemiMap ∧
      HEq (mfCoefficientAt ρ (FA.topStdSimplex n))
        (mfMixedCoefficientAt (M.mixed (zz.mapAToB.app n v)) (FA.topStdSimplex n))) ∧
    (∀ {n} (v : zz.ZtildeC.cell n),
      let ρ := j0.app n (zz.mapCTo0.app n v)
      let σ := M.cell (zz.mapCToB.app n v)
      ρ.toSemiMap = σ.toSemiMap ∧
      HEq (mfCoefficientAt ρ (FA.topStdSimplex n))
        (mfMixedCoefficientAt (M.mixed (zz.mapCToB.app n v)) (FA.topStdSimplex n))) ∧
    MixedDescentComparisonStatement zz ∧
    ∃ c : MixedComparisonIsos zz,
      c.HorizontalCompatible ∧
      Nonempty (FA.DescentComparison π Ht c.H) ∧
      Nonempty (FA.DescentComparison π0 Ht0 c.H0) ∧
      Nonempty (FA.DescentComparison π Ht c.H0) ∧
      (∀ φ : FA.H0DiagramIso c.H c.H0,
        (∀ v : Z.cell 0,
          FA.DgModule.ChainHomotopic (φ.vertexIso v).toFun (c.isoTotal.vertexIso v).toFun) →
          FA.H0DiagramIso.Equiv φ c.isoTotal)

/-- Optional project interface, not part of Pardon Theorem 8.7.13:
if independent comparisons between each old and corresponding new Floer
descent are supplied, the new localization isomorphism transports across them.
Remark 8.7.12 specifically leaves those independent comparisons open. -/
def OldNewLocalizationBridge : Prop :=
  ∀ (Z : FA.SemiBase.{0}) (S : Type) [Ring S] (G : FA.GradedRingStr S)
    (old old0 new new0 : FA.H0Diagram.{0,0,0} Z S G),
    Nonempty (FA.H0DiagramIso old new) →
    Nonempty (FA.H0DiagramIso new new0) →
    Nonempty (FA.H0DiagramIso new0 old0) →
    Nonempty (FA.H0DiagramIso old old0)/-- §8, transparent conjunction of the five families of unproved statements. -/
def CircleLocalization : Prop :=
  CircleGysinStatement ∧ CircleVanishingStatement ∧ CircleQuotientComparisonStatement ∧
    CircleMFStatement ∧ CircleLocalizationStatement

end ImplicitAtlas.Full.EQ
end
