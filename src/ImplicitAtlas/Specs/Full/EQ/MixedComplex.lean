import Mathlib
import ImplicitAtlas.Specs.Full.EQ.ClosedPieces
import ImplicitAtlas.Specs.Full.EQ.CircleVirtual
import ImplicitAtlas.Specs.Full.EQ.FlowFaceChains
import ImplicitAtlas.Specs.Full.FA.FlowCategory
import ImplicitAtlas.Specs.Full.FA.ChainSystem
import ImplicitAtlas.Specs.Full.FA.DegenerateDescent
import ImplicitAtlas.Specs.Full.FA.RegularCounting

/-!
# EQ08-B · Pardon §8.7, (8.7.44)–(8.7.54): Mixed augmented chains, `id ⊕ π!`, `id ⊕ 0`,
and comparison of the decompositions

Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of pseudo-holomorphic curves* (arXiv:1309.2370v6), §8.7, equations (8.7.44)–(8.7.54) (pp. 93–94), together with the matrix
coefficients (8.7.55)–(8.7.57) entering Theorem 8.7.13.

## Contents

1. **Locked target definitions (`mixedGysin`, `mixedZero`)** — Pardon (8.7.53):
   the two maps `id ⊕ π!` and `id ⊕ 0` on `C•(E; A)₊ ⊕ C^{S¹}_{•−1}(E; A)₊ → C•(E; A)₊`.
2. **Mixed virtual chains on `X₀ ⊔ X₁`** — Pardon (8.7.45)–(8.7.46):
   direct sum of the ordinary virtual chains of `X₀ rel ∂` (`VA.partialRel` / `VA.partialAbs`)
   with the `S¹`-equivariant virtual chains of `X₁ rel ∂` (`CirclePartial.rel` / `.abs`,
   chain degree `circleChainDegree`, pushforward `CircleVirtual.pushVirtual`).
3. **Mixed F-module structure and obstruction maps** — Pardon (8.7.45)–(8.7.53):
   product maps (8.7.47)–(8.7.50) and face maps (8.7.51)–(8.7.52) on the direct sum,
   reusing `FA.FModule`, `FA.ChainSystem`, and the augmented chain complexes of
   `FlowFaceChains.lean`; plus `mixedGysin` and `mixedZero` as morphisms of `FA.FModule`.
4. **Mixed systems of chains and matrix coefficients** — Pardon (8.7.55)–(8.7.57):
   `λ = λ₀ ⊕ λ₁`, lifted chains `λ̃`, and `[[E]]` producing the matrix coefficients under
   `id ⊕ π!` and `id ⊕ 0`.
5. **The five-stage resolution zig-zag (8.7.44) and comparison isomorphisms (8.7.54)**:
   `Z̃• ← Z̃ₐ• → Z̃ᵦ• ← Z̃ᶜ• → Z̃₀•` of `FA.DgNerveDiagram`s, trivial Kan fibration conditions
   (`FA.boundaryLifting`, `FA.hornLifting`, `FA.IsResolutionDiagram`), and canonical
   comparison isomorphisms (`FA.H0DiagramIso`) with cocycle conditions by Lemma 7.7.5.

All §8 conclusions are stated as unproved propositions (`def ... : Prop`) quantified over
raw data only; no conclusion of §8 is assumed as a hypothesis.
-/

noncomputable section

set_option maxHeartbeats 4000000

open CategoryTheory MonoidalCategory

namespace ImplicitAtlas.Full.EQ

/-! ## Section 1: Pardon (8.7.53) — `id ⊕ π!` and `id ⊕ 0` (locked target definitions) -/

/-- Pardon §8.7, (8.7.53) (p. 94): the first comparison map `id ⊕ π! : A × B → A` on
`C•(E; A)₊ ⊕ C^{S¹}_{•−1}(E; A)₊ → C•(E; A)₊`, where `tr = π!` is the pushforward along
`π : E ×_{S¹} ES¹ → E` of Lemma 8.1.2. -/
def mixedGysin {A B : Type} [Add A] (tr : B → A) (x : A × B) : A :=
  x.1 + tr x.2

/-- Pardon §8.7, (8.7.53) (p. 94): the second comparison map `id ⊕ 0 : A × B → A` on
`C•(E; A)₊ ⊕ C^{S¹}_{•−1}(E; A)₊ → C•(E; A)₊`, projecting onto the first summand. -/
def mixedZero {A B : Type} [Add A] (x : A × B) : A :=
  x.1

/-- Pardon §8.7, (8.7.53) (p. 94): when `π! = 0`, `mixedGysin 0` agrees with `mixedZero`. -/
theorem mixedGysin_zero {A B : Type} [AddMonoid A] (x : A × B) :
    mixedGysin (0 : B → A) x = mixedZero x := by
  simp [mixedGysin, mixedZero]

/-- Pardon §8.7, (8.7.53) (p. 94): `mixedGysin` acts as the identity on the first summand
when `tr 0 = 0`. -/
theorem mixedGysin_fst {A B : Type} [AddMonoid A] [Zero B] (tr : B → A) (htr : tr 0 = 0) (a : A) :
    mixedGysin tr (a, 0) = a := by
  simp [mixedGysin, htr]

/-- Pardon §8.7, (8.7.53) (p. 94): `mixedZero` acts as the identity on the first summand. -/
theorem mixedZero_fst {A B : Type} [Add A] [Zero B] (a : A) :
    mixedZero (B := B) (a, 0) = a := rfl

/-- Pardon §8.7, (8.7.53) (p. 94): `mixedGysin` restricts to `tr = π!` on the second summand. -/
theorem mixedGysin_snd {A B : Type} [AddMonoid A] (tr : B → A) (b : B) :
    mixedGysin tr (0, b) = tr b := by
  simp [mixedGysin]

/-- Pardon §8.7, (8.7.53) (p. 94): `mixedZero` vanishes on the second summand. -/
theorem mixedZero_snd {A B : Type} [AddMonoid A] (b : B) :
    mixedZero (A := A) (0, b) = 0 := rfl

/-! ## Section 2: Pardon (8.7.45)–(8.7.46) — Mixed virtual chains of `X₀ rel ∂` and `X₁ rel ∂` -/

section MixedVirtual

variable {X₀ X₁ : Type} [TopologicalSpace X₀] [CompactSpace X₀] [T2Space X₀]
  [TopologicalSpace X₁] [CompactSpace X₁] [T2Space X₁]
  {ι₀ ι₁ : Type} [DecidableEq ι₀] [Fintype ι₀] [DecidableEq ι₁] [Fintype ι₁]
  {d : ℤ} (R : Type) [CommRing R]

/-- Pardon §8.7, (8.7.45)–(8.7.46) (p. 93): the mixed partial virtual chains at level `(I₀, J₀)`
for `X₀` and `(I₁, J₁)` for `X₁`, obtained by taking the direct sum of the ordinary virtual chains
`VA.partialRel A₀ R I₀ J₀` (on `X₀ rel ∂`) with the `S¹`-equivariant virtual chains
`P.rel I₁ J₁` of `CirclePartial` (on `X₁ rel ∂`, with chain degree `circleChainDegree` and
stabiliser-order invertibility `h₁ : GA.UnitsAt A₁.lab R`). -/
def mixedPartialRelCarrier
    (A₀ : GA.Atlas X₀ ι₀ d) (A₁ : GA.Atlas X₁ ι₁ d) (C₁ : CircleAtlas A₁)
    [CompactSpace (Orbits C₁.base)] {h₁ : GA.UnitsAt A₁.lab R}
    {hcmp : ∀ K : KSet (Orbits C₁.base), IsCompact (orbitSupport C₁.base K.1)}
    (P₁ : CirclePartial A₁ C₁ R h₁ hcmp)
    (I₀ J₀ : Finset ι₀) (I₁ J₁ : Finset ι₁)
    (K₀ : KSet X₀) (K₁ : KSet (Orbits C₁.base)) (q : ℤ) : Type :=
  (((VA.partialRel A₀ R I₀ J₀).obj K₀).X q) × (((P₁.rel I₁ J₁).obj K₁).X q)

/-- Pardon §8.7, (8.7.45)–(8.7.46) (p. 93): the absolute counterpart of `mixedPartialRelCarrier`,
direct-summing `VA.partialAbs A₀ R I₀ J₀` with `CirclePartial.abs I₁ J₁`. -/
def mixedPartialAbsCarrier
    (A₀ : GA.Atlas X₀ ι₀ d) (A₁ : GA.Atlas X₁ ι₁ d) (C₁ : CircleAtlas A₁)
    [CompactSpace (Orbits C₁.base)] {h₁ : GA.UnitsAt A₁.lab R}
    {hcmp : ∀ K : KSet (Orbits C₁.base), IsCompact (orbitSupport C₁.base K.1)}
    (P₁ : CirclePartial A₁ C₁ R h₁ hcmp)
    (I₀ J₀ : Finset ι₀) (I₁ J₁ : Finset ι₁)
    (K₀ : KSet X₀) (K₁ : KSet (Orbits C₁.base)) (q : ℤ) : Type :=
  (((VA.partialAbs A₀ R I₀ J₀).obj K₀).X q) × (((P₁.abs I₁ J₁).obj K₁).X q)

/-- Pardon §8.7, (8.7.45)–(8.7.46) and (8.7.53) (pp. 93–94): the mixed virtual-level pushforward
on degree `q` combining the ordinary virtual pushforward `pushOrd` on `X₀ rel ∂` with the
`S¹`-equivariant virtual pushforward `v₁.pushVirtual` of `CircleVirtual` on `X₁ rel ∂`. -/
def mixedVirtualPushforward
    {A₀ : GA.Atlas X₀ ι₀ d} {A₁ : GA.Atlas X₁ ι₁ d} {C₁ : CircleAtlas A₁}
    [CompactSpace (Orbits C₁.base)] {h₀ : GA.UnitsAt A₀.lab R} {h₁ : GA.UnitsAt A₁.lab R}
    {hcmp : ∀ K : KSet (Orbits C₁.base), IsCompact (orbitSupport C₁.base K.1)}
    {P₁ : CirclePartial A₁ C₁ R h₁ hcmp}
    (v₁ : CircleVirtual P₁)
    (pushOrd : (VA.virtualRel A₀ R h₀).obj ⟨Set.univ, isCompact_univ⟩ ⟶
      (HA.regradeFunctor R (d + (GA.dimE A₀.lab Finset.univ : ℤ))).obj
        (VA.vectorChains R A₀.lab Finset.univ))
    (q : ℤ)
    (x : (((VA.virtualRel A₀ R h₀).obj ⟨Set.univ, isCompact_univ⟩).X q) ×
      (((circleVirtualRel P₁).obj (fullOrbitSupport C₁.base)).X q)) :
    (((HA.regradeFunctor R (d + (GA.dimE A₀.lab Finset.univ : ℤ))).obj
        (VA.vectorChains R A₀.lab Finset.univ)).X q) ×
      (((HA.regradeFunctor R (d + (GA.dimE A₁.lab Finset.univ : ℤ))).obj P₁.minus).X q) :=
  ((pushOrd.f q).hom x.1, (v₁.pushVirtual.f q).hom x.2)

/-- Pardon §8.7, (8.7.45)–(8.7.46) (p. 93): degree-vanishing condition for the `S¹`-equivariant
summand of the mixed virtual chains, forced by `circleChainDegree d dimE_A₁ q < 0`. -/
def MixedVirtualDegreeBound
    {A₁ : GA.Atlas X₁ ι₁ d} {C₁ : CircleAtlas A₁}
    [CompactSpace (Orbits C₁.base)] {h₁ : GA.UnitsAt A₁.lab R}
    {hcmp : ∀ K : KSet (Orbits C₁.base), IsCompact (orbitSupport C₁.base K.1)}
    (P₁ : CirclePartial A₁ C₁ R h₁ hcmp) : Prop :=
  CircleDegreeShapeStatement R P₁

/-- Pardon (8.7.45) and §8.7.3: degreewise mixed augmented boundary chains
in the MF and circle-MF models. The integer modules have a finite two-summand
direct sum, represented by their product. -/
abbrev mixedAugmentedBoundaryCarrier {I J A X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y]
    (M : MFSet I) (N : CircleMFSet J) (a : Rotation Y) (n m : ℕ) : Type :=
  augmentedChain M A X n × augmentedEquivChain N A Y a m

/-- Pardon (8.7.46) and §8.7.3: relative mixed augmented chains. For the
equivariant quotient the submodule of chains supported on the boundary
is provided explicitly, mirroring the ordinary relative-chain quotient. -/
abbrev mixedAugmentedRelativeCarrier {I I' J A X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y]
    (M : MFSet I) (M' : MFSet I') (N : CircleMFSet J) (a : Rotation Y)
    (X' : Set X) (φ : M'.toFaceIndex.Hom M.toFaceIndex) (n m : ℕ)
    (boundaryEquiv : Submodule ℤ (augmentedEquivChain N A Y a m)) : Type :=
  augmentedRelativeChain M M' A X X' φ n ×
    (augmentedEquivChain N A Y a m ⧸ boundaryEquiv)

end MixedVirtual

/-! ## Section 3: Pardon (8.7.45)–(8.7.53) — Mixed F-module structure and `id ⊕ π!`, `id ⊕ 0` -/

section MixedFModule

variable {Z : FA.SemiBase.{0}} {P : FA.Generators.{0, 0} Z}

/-- Pardon §8.7, (8.7.45)–(8.7.52) (pp. 93–94): a direct-sum decomposition of an F-module of
chain complexes `W : FA.FModule (FA.SuperComplex R) P` into its `X₀`-summand `piece0` (ordinary
augmented virtual chains of `X₀ rel ∂`) and `X₁`-summand `piece1` (`S¹`-equivariant augmented
virtual chains of `X₁ rel ∂`), together with the six component structure maps:
* (8.7.47) `prod00 : piece0(left) ⊗ piece0(right) ⟶ piece0(t)`
* (8.7.48) `prod01 : piece0(left) ⊗ piece1(right) ⟶ piece1(t)`
* (8.7.49) `prod10 : piece1(left) ⊗ piece0(right) ⟶ piece1(t)`
* (8.7.50) `prod11 : piece1(left) ⊗ piece1(right) ⟶ piece1(t)`
* (8.7.51) `face0  : piece0(omit) ⟶ piece0(t)`
* (8.7.52) `face1  : piece1(omit) ⟶ piece1(t)`
constructed just as in Definitions 7.3.2–7.3.3. -/
structure MixedFModuleDecomposition (R : Type) [CommRing R]
    (W : FA.FModule (FA.SuperComplex R) P) where
  /-- The `X₀ rel ∂` ordinary virtual chain complex summand over each flow triple `t`. -/
  piece0 : FA.FlowTriple P → FA.SuperComplex R
  /-- The `X₁ rel ∂` `S¹`-equivariant virtual chain complex summand over each flow triple `t`. -/
  piece1 : FA.FlowTriple P → FA.SuperComplex R
  /-- Degree-wise identification of `W.obj t` with `piece0 t × piece1 t` (8.7.45)–(8.7.46). -/
  split : ∀ (t : FA.FlowTriple P) (q : ℤ),
    ((W.obj t).X q : Type) ≃ ((piece0 t).X q : Type) × ((piece1 t).X q : Type)
  /-- (8.7.47): product map `X₀ × Y₀ → Z₀` on the `0`-summand. -/
  prod00 : ∀ (t : FA.FlowTriple P) (k : Fin (t.n + 1)) (q : P.gen (Z.vertexAt t.σ k))
    (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q)
    (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q),
    piece0 (t.left k q hl) ⊗ piece0 (t.right k q hr) ⟶ piece0 t
  /-- (8.7.48): mixed product map `X₀ × Y₁ → Z₁` into the `1`-summand. -/
  prod01 : ∀ (t : FA.FlowTriple P) (k : Fin (t.n + 1)) (q : P.gen (Z.vertexAt t.σ k))
    (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q)
    (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q),
    piece0 (t.left k q hl) ⊗ piece1 (t.right k q hr) ⟶ piece1 t
  /-- (8.7.49): mixed product map `X₁ × Y₀ → Z₁` into the `1`-summand. -/
  prod10 : ∀ (t : FA.FlowTriple P) (k : Fin (t.n + 1)) (q : P.gen (Z.vertexAt t.σ k))
    (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q)
    (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q),
    piece1 (t.left k q hl) ⊗ piece0 (t.right k q hr) ⟶ piece1 t
  /-- (8.7.50): `S¹`-equivariant product map `X₁ × Y₁ → Z₁` on the `1`-summand. -/
  prod11 : ∀ (t : FA.FlowTriple P) (k : Fin (t.n + 1)) (q : P.gen (Z.vertexAt t.σ k))
    (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q)
    (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q),
    piece1 (t.left k q hl) ⊗ piece1 (t.right k q hr) ⟶ piece1 t
  /-- (8.7.51): face map `X₀ → Y₀` on the `0`-summand. -/
  face0 : ∀ (t : FA.FlowTriple P) (k : Fin (t.n + 1)) (h0 : 0 < k.val) (hn : k.val < t.n),
    piece0 (t.omit k h0 hn) ⟶ piece0 t
  /-- (8.7.52): `S¹`-equivariant face map `X₁ → Y₁` on the `1`-summand. -/
  face1 : ∀ (t : FA.FlowTriple P) (k : Fin (t.n + 1)) (h0 : 0 < k.val) (hn : k.val < t.n),
    piece1 (t.omit k h0 hn) ⟶ piece1 t

/-- Pardon §8.7, (8.7.51)–(8.7.52) (p. 94): compatibility of the F-module face maps of `W`
with the direct-sum decomposition `W.obj t ≃ piece0 t ⊕ piece1 t`. -/
def MixedFModuleFaceCompat {R : Type} [CommRing R]
    {W : FA.FModule (FA.SuperComplex R) P}
    (M : MixedFModuleDecomposition R W) : Prop :=
  ∀ (t : FA.FlowTriple P) (k : Fin (t.n + 1)) (h0 : 0 < k.val) (hn : k.val < t.n)
    (q : ℤ) (x : ((W.obj (t.omit k h0 hn)).X q : Type)),
    M.split t q (((W.face t k h0 hn).f q).hom x) =
      (((M.face0 t k h0 hn).f q).hom (M.split (t.omit k h0 hn) q x).1,
       ((M.face1 t k h0 hn).f q).hom (M.split (t.omit k h0 hn) q x).2)

/-- Pardon (8.7.47)–(8.7.52): compatibility of the six component maps with the actual
F-module maps. The two inclusions are chain maps, realizing the two summands under the
degreewise splitting. This is a proposition, not a field assumed of the input decomposition. -/
def MixedFModuleProductCompat {R : Type} [CommRing R]
    {W : FA.FModule (FA.SuperComplex R) P}
    (M : MixedFModuleDecomposition R W) : Prop :=
  ∃ (i0 : ∀ t, M.piece0 t ⟶ W.obj t) (i1 : ∀ t, M.piece1 t ⟶ W.obj t),
    (∀ t q (x : ((M.piece0 t).X q : Type)),
      M.split t q (((i0 t).f q).hom x) = (x, 0)) ∧
    (∀ t q (x : ((M.piece1 t).X q : Type)),
      M.split t q (((i1 t).f q).hom x) = (0, x)) ∧
    (∀ t q (x : ((M.piece0 t).X q : Type)) (y : ((M.piece1 t).X q : Type)),
      M.split t q (((i0 t).f q).hom x + ((i1 t).f q).hom y) = (x, y)) ∧
    (∀ (t : FA.FlowTriple P) (k : Fin (t.n + 1)) (q : P.gen (Z.vertexAt t.σ k))
      (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q)
      (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q),
      ((i0 (t.left k q hl)) ⊗ (i0 (t.right k q hr))) ≫ W.prod t k q hl hr =
        M.prod00 t k q hl hr ≫ i0 t ∧
      ((i0 (t.left k q hl)) ⊗ (i1 (t.right k q hr))) ≫ W.prod t k q hl hr =
        M.prod01 t k q hl hr ≫ i1 t ∧
      ((i1 (t.left k q hl)) ⊗ (i0 (t.right k q hr))) ≫ W.prod t k q hl hr =
        M.prod10 t k q hl hr ≫ i1 t ∧
      ((i1 (t.left k q hl)) ⊗ (i1 (t.right k q hr))) ≫ W.prod t k q hl hr =
        M.prod11 t k q hl hr ≫ i1 t) ∧
    (∀ (t : FA.FlowTriple P) (k : Fin (t.n + 1)) (h0 : 0 < k.val) (hn : k.val < t.n),
      i0 (t.omit k h0 hn) ≫ W.face t k h0 hn = M.face0 t k h0 hn ≫ i0 t ∧
      i1 (t.omit k h0 hn) ≫ W.face t k h0 hn = M.face1 t k h0 hn ≫ i1 t)

/-- Pardon (8.7.45)–(8.7.46): on a boundary or relative augmented model the
comparison to ordinary chains is the sum of the ordinary inclusion and equivariant
transfer. Both component maps here are raw chain maps with common target. -/
def MixedVirtualComparisonStatement {R : Type} [CommRing R]
    {W O : FA.FModule (FA.SuperComplex R) P}
    (M : MixedFModuleDecomposition R W)
    (inc : ∀ t, M.piece0 t ⟶ O.obj t)
    (transfer : ∀ t, M.piece1 t ⟶ O.obj t) : Prop :=
  ∃ f : W ⟶ O, ∀ t q (x : ((W.obj t).X q : Type)),
    ((f.app t).f q).hom x =
      ((inc t).f q).hom (M.split t q x).1 +
      ((transfer t).f q).hom (M.split t q x).2

/-- Pardon §8.7, (8.7.45)–(8.7.52) (pp. 93–94): compatibility of the mixed F-module of augmented
chains with a closed partition `ClosedPieces` on the flow category diagram `D` (from EQ08-A)
and with the MF-set / `S¹`-MF-set F-modules `Y, Y^{S¹}` (from EQ07 `FlowFaceChains.lean`). -/
def MixedAugmentedFModuleStatement (R : Type) [CommRing R]
    (D : FA.FlowCategoryDiagram Z P)
    (pieces : ∀ t : FA.FlowTriple P, ClosedPieces ↥(D.X.obj t))
    (Y : MFFModule D) (Ycirc : CircleMFFModule D)
    (W : FA.FModule (FA.SuperComplex R) P)
    (M : MixedFModuleDecomposition R W) : Prop :=
  (∀ (t : FA.FlowTriple P) (k : Fin (t.n + 1)) (q : P.gen (Z.vertexAt t.σ k))
    (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q)
    (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q),
    productPieces (pieces (t.left k q hl)) (pieces (t.right k q hr)) (pieces t)
      (fun x y => D.X.prod t k q hl hr
        ((FA.TopCat.tensorHomeo (D.X.obj (t.left k q hl)) (D.X.obj (t.right k q hr))).symm (x, y)))) →
  (∀ (t : FA.FlowTriple P) (k : Fin (t.n + 1)) (h0 : 0 < k.val) (hn : k.val < t.n),
    facePieces (pieces (t.omit k h0 hn)) (pieces t) (D.X.face t k h0 hn)) →
  (∀ t, (Y.mf t).toFaceIndex.IsSaturated) →
  (∀ t, (Ycirc.mf t).IsSaturated) →
  MixedFModuleFaceCompat M ∧ MixedFModuleProductCompat M

/-- Pardon §8.7, (8.7.53) (p. 94): the two maps `id ⊕ π!` (`mixedGysin`) and `id ⊕ 0`
(`mixedZero`) realized as morphisms of F-modules of complexes
`W_obs ⟶ W_ord` (from `C•(E; A)₊ ⊕ C^{S¹}_{•−1}(E; A)₊` to `C•(E; A)₊`), together with the
pushforward morphism `pushHom : W_vir ⟶ W_obs` from the mixed virtual chain F-module. -/
structure MixedObstructionFModuleMaps (R : Type) [CommRing R]
    (W_vir W_obs W_ord : FA.FModule (FA.SuperComplex R) P)
    (M_obs : MixedFModuleDecomposition R W_obs) where
  /-- Pushforward morphism of F-modules `C•^{vir}(X₀ rel ∂)₊ ⊕ C^{S¹,vir}_{•−1}(X₁ rel ∂)₊ →
  C•(E; A)₊ ⊕ C^{S¹}_{•−1}(E; A)₊`. -/
  pushHom : W_vir ⟶ W_obs
  /-- The Gysin transfer `π! : C^{S¹}_{•−1}(E; A)₊ → C•(E; A)₊` (Lemma 8.1.2) on each triple
  and degree. -/
  piBang : ∀ (t : FA.FlowTriple P) (q : ℤ),
    ((M_obs.piece1 t).X q : Type) → ((M_obs.piece0 t).X q : Type)
  /-- Identification of the `0`-summand of `W_obs` with `W_ord`. -/
  ordIso : ∀ (t : FA.FlowTriple P) (q : ℤ),
    ((M_obs.piece0 t).X q : Type) ≃ ((W_ord.obj t).X q : Type)
  /-- (8.7.53) first map `id ⊕ π! : W_obs ⟶ W_ord` as a morphism of F-modules. -/
  gysinHom : W_obs ⟶ W_ord
  /-- (8.7.53) second map `id ⊕ 0 : W_obs ⟶ W_ord` as a morphism of F-modules. -/
  zeroHom : W_obs ⟶ W_ord
  /-- Pointwise agreement of `gysinHom` with `mixedGysin (piBang t q)` under `M_obs.split`. -/
  gysinHom_eq : ∀ (t : FA.FlowTriple P) (q : ℤ) (x : ((W_obs.obj t).X q : Type)),
    (ordIso t q).symm (((gysinHom.app t).f q).hom x) =
      mixedGysin (piBang t q) (M_obs.split t q x)
  /-- Pointwise agreement of `zeroHom` with `mixedZero` under `M_obs.split`. -/
  zeroHom_eq : ∀ (t : FA.FlowTriple P) (q : ℤ) (x : ((W_obs.obj t).X q : Type)),
    (ordIso t q).symm (((zeroHom.app t).f q).hom x) =
      mixedZero (M_obs.split t q x)

/-- Pardon §8.7, (8.7.53) (p. 94): if `π! = 0` on a triple `t` and degree `q`, then the two
F-module maps `gysinHom` and `zeroHom` agree there. -/
theorem MixedObstructionFModuleMaps.gysin_eq_zero_of_piBang_zero {R : Type} [CommRing R]
    {W_vir W_obs W_ord : FA.FModule (FA.SuperComplex R) P}
    {M_obs : MixedFModuleDecomposition R W_obs}
    (maps : MixedObstructionFModuleMaps R W_vir W_obs W_ord M_obs)
    (t : FA.FlowTriple P) (q : ℤ) (h0 : maps.piBang t q = 0)
    (x : ((W_obs.obj t).X q : Type)) :
    ((maps.gysinHom.app t).f q).hom x = ((maps.zeroHom.app t).f q).hom x := by
  apply (maps.ordIso t q).symm.injective
  rw [maps.gysinHom_eq, maps.zeroHom_eq, h0]
  exact mixedGysin_zero (M_obs.split t q x)

end MixedFModule

/-! ## Section 4: Pardon (8.7.55)–(8.7.57) — Mixed chains `λ = λ₀ ⊕ λ₁`, `λ̃`, and `[[E]]` -/

section MixedChains

variable {Z : FA.SemiBase.{0}} {P : FA.Generators.{0, 0} Z}

/-- Pardon §8.7, (8.7.55)–(8.7.57) (p. 94): a mixed system of chains `λ = λ₀ ⊕ λ₁` in the
mixed augmented F-module `W`, together with the lifted obstruction chains `λ̃` and the
fundamental class map `[[E]]` yielding matrix coefficients under `id ⊕ π!` and `id ⊕ 0`. -/
structure MixedChainCoefficientData (W_vir W_obs W_ord : FA.FModule (FA.SuperComplex ℤ) P)
    (M_vir : MixedFModuleDecomposition ℤ W_vir)
    (M_obs : MixedFModuleDecomposition ℤ W_obs)
    (maps : MixedObstructionFModuleMaps ℤ W_vir W_obs W_ord M_obs)
    (deg : FA.FlowTriple P → ℤ) (R : Type) [CommRing R] where
  /-- The system of chains `λ = λ₀ ⊕ λ₁` in `W_vir` (Def. 7.5.1 / `FA.ChainSystem`). -/
  lam : FA.ChainSystem W_vir deg
  /-- The lifted chain `λ̃` in the cofibrant replacement / obstruction F-module `W_obs` (8.7.55). -/
  lamTilde : ∀ t : FA.FlowTriple P, ((W_obs.obj t).X (deg t) : Type)
  /-- Compatibility of `λ̃` with the pushforward `maps.pushHom` of `λ` (up to the lift). -/
  lamTilde_split_eq : ∀ t : FA.FlowTriple P,
    M_obs.split t (deg t) (lamTilde t) =
      M_obs.split t (deg t) (((maps.pushHom.app t).f (deg t)).hom (lam.chain t))
  /-- The fundamental class evaluation `[[E]] : W_ord(t)_{deg t} → R` (8.7.56)–(8.7.57). -/
  fundClass : ∀ t : FA.FlowTriple P, ((W_ord.obj t).X (deg t) : Type) → R
  /-- The `X₀`-component `λ₀` of `λ` extracted via `M_vir.split`. -/
  lam0 : ∀ t : FA.FlowTriple P, ((M_vir.piece0 t).X (deg t) : Type) :=
    fun t => (M_vir.split t (deg t) (lam.chain t)).1
  /-- The `X₁`-component `λ₁` of `λ` extracted via `M_vir.split`. -/
  lam1 : ∀ t : FA.FlowTriple P, ((M_vir.piece1 t).X (deg t) : Type) :=
    fun t => (M_vir.split t (deg t) (lam.chain t)).2

/-- Pardon §8.7, (8.7.55)–(8.7.56) (p. 94): the matrix coefficient `[[E]]((id ⊕ π!)(λ̃)) ∈ R`
obtained by evaluating the fundamental class `[[E]]` after applying `id ⊕ π!` (`mixedGysin`). -/
def MixedChainCoefficientData.coeffGysin
    {W_vir W_obs W_ord : FA.FModule (FA.SuperComplex ℤ) P}
    {M_vir : MixedFModuleDecomposition ℤ W_vir}
    {M_obs : MixedFModuleDecomposition ℤ W_obs}
    {maps : MixedObstructionFModuleMaps ℤ W_vir W_obs W_ord M_obs}
    {deg : FA.FlowTriple P → ℤ} {R : Type} [CommRing R]
    (D : MixedChainCoefficientData W_vir W_obs W_ord M_vir M_obs maps deg R)
    (t : FA.FlowTriple P) : R :=
  D.fundClass t (((maps.gysinHom.app t).f (deg t)).hom (D.lamTilde t))

/-- Pardon §8.7, (8.7.57) (p. 94): the matrix coefficient `[[E]]((id ⊕ 0)(λ̃)) ∈ R`
obtained by evaluating the fundamental class `[[E]]` after applying `id ⊕ 0` (`mixedZero`),
which sees only the `X₀`-summand `λ₀`. -/
def MixedChainCoefficientData.coeffZero
    {W_vir W_obs W_ord : FA.FModule (FA.SuperComplex ℤ) P}
    {M_vir : MixedFModuleDecomposition ℤ W_vir}
    {M_obs : MixedFModuleDecomposition ℤ W_obs}
    {maps : MixedObstructionFModuleMaps ℤ W_vir W_obs W_ord M_obs}
    {deg : FA.FlowTriple P → ℤ} {R : Type} [CommRing R]
    (D : MixedChainCoefficientData W_vir W_obs W_ord M_vir M_obs maps deg R)
    (t : FA.FlowTriple P) : R :=
  D.fundClass t (((maps.zeroHom.app t).f (deg t)).hom (D.lamTilde t))

/-- Pardon §8.7, (8.7.55)–(8.7.57) (p. 94): when `π! = 0` at triple `t`, the two matrix
coefficients `coeffGysin` and `coeffZero` coincide. -/
theorem MixedChainCoefficientData.coeffGysin_eq_coeffZero_of_piBang_zero
    {W_vir W_obs W_ord : FA.FModule (FA.SuperComplex ℤ) P}
    {M_vir : MixedFModuleDecomposition ℤ W_vir}
    {M_obs : MixedFModuleDecomposition ℤ W_obs}
    {maps : MixedObstructionFModuleMaps ℤ W_vir W_obs W_ord M_obs}
    {deg : FA.FlowTriple P → ℤ} {R : Type} [CommRing R]
    (D : MixedChainCoefficientData W_vir W_obs W_ord M_vir M_obs maps deg R)
    (t : FA.FlowTriple P) (h0 : maps.piBang t (deg t) = 0) :
    D.coeffGysin t = D.coeffZero t := by
  unfold coeffGysin coeffZero
  rw [maps.gysin_eq_zero_of_piBang_zero t (deg t) h0]

/-- Pardon (8.7.54), resolution data (i)--(iii): a lifted system on the cofibrant
obstruction model maps to the complete mixed pushforward, not just the ordinary summand.
The target of the fundamental-class F-module map is denoted by N (the coefficient object).
The chain maps and their lifting relation are stated as existence, rather than assumed. -/
def MixedLiftStatement (W Q O N : FA.FModule (FA.SuperComplex ℤ) P)
    (push : W ⟶ O) (aug : Q ⟶ O) (deg : FA.FlowTriple P → ℤ)
    (lam : FA.ChainSystem W deg)
    (fundamental : ∀ t, ((Q.obj t).X (deg t) : Type))
    (equivariantCycles : ∀ t, Set ((Q.obj t).X (deg t) : Type))
    (unitClass : ∀ t, ((N.obj t).X (deg t) : Type)) : Prop :=
  ∃ (lift : FA.ChainSystem Q deg) (eval : Q ⟶ N),
    (∀ t, ((aug.app t).f (deg t)).hom (lift.chain t) =
      ((push.app t).f (deg t)).hom (lam.chain t)) ∧
    (∀ t, ((eval.app t).f (deg t)).hom (fundamental t) = unitClass t) ∧
    (∀ t x, x ∈ equivariantCycles t → ((eval.app t).f (deg t)).hom x = 0)

end MixedChains

/-! ## Section 5: Pardon (8.7.44) & (8.7.54) — Five-stage resolution zig-zag and comparison -/

section ResolutionComparison

universe uS uM

/-- Pardon §8.7, (8.7.44) (p. 93): the five-stage resolution zig-zag
`Z̃• ← Z̃ₐ• → Z̃ᵦ• ← Z̃ᶜ• → Z̃₀•`
over a base simplicial set `Z• : FA.SimpBase`, together with the projections to `Z•` and the
five `FA.DgNerveDiagram`s over the graded ring `(S, G)`.
* `Ztilde` (`Z̃•`): ordinary resolution of `X` using the augmented model.
* `ZtildeA` (`Z̃ₐ•`): split-thickening resolution with `id ⊕ π!` comparing `Z̃•` and `Z̃ᵦ•`.
* `ZtildeB` (`Z̃ᵦ•`): mixed augmented chain resolution (8.7.45)–(8.7.52) with `id ⊕ π!`.
* `ZtildeC` (`Z̃ᶜ•`): mixed augmented chain resolution with `id ⊕ 0` comparing `Z̃ᵦ•` and `Z̃₀•`.
* `Ztilde0` (`Z̃₀•`): ordinary resolution of the closed piece `X₀`. -/
structure MixedResolutionZigZag (Z : FA.SimpBase.{0}) (S : Type uS) [Ring S]
    (G : FA.GradedRingStr S) where
  /-- `Z̃•` in (8.7.44). -/
  Ztilde : FA.SemiBase.{0}
  /-- `Z̃ₐ•` in (8.7.44). -/
  ZtildeA : FA.SemiBase.{0}
  /-- `Z̃ᵦ•` in (8.7.44). -/
  ZtildeB : FA.SemiBase.{0}
  /-- `Z̃ᶜ•` in (8.7.44). -/
  ZtildeC : FA.SemiBase.{0}
  /-- `Z̃₀•` in (8.7.44). -/
  Ztilde0 : FA.SemiBase.{0}
  /-- Projection `π : Z̃• → Z•`. -/
  proj : FA.SemiMap Ztilde Z.toSemiBase
  /-- Projection `πₐ : Z̃ₐ• → Z•`. -/
  projA : FA.SemiMap ZtildeA Z.toSemiBase
  /-- Projection `πᵦ : Z̃ᵦ• → Z•`. -/
  projB : FA.SemiMap ZtildeB Z.toSemiBase
  /-- Projection `πᶜ : Z̃ᶜ• → Z•`. -/
  projC : FA.SemiMap ZtildeC Z.toSemiBase
  /-- Projection `π₀ : Z̃₀• → Z•`. -/
  proj0 : FA.SemiMap Ztilde0 Z.toSemiBase
  /-- Left arrow `Z̃ₐ• → Z̃•` of (8.7.44). -/
  mapAToBase : FA.SemiMap ZtildeA Ztilde
  /-- Right arrow `Z̃ₐ• → Z̃ᵦ•` of (8.7.44). -/
  mapAToB : FA.SemiMap ZtildeA ZtildeB
  /-- Left arrow `Z̃ᶜ• → Z̃ᵦ•` of (8.7.44). -/
  mapCToB : FA.SemiMap ZtildeC ZtildeB
  /-- Right arrow `Z̃ᶜ• → Z̃₀•` of (8.7.44). -/
  mapCTo0 : FA.SemiMap ZtildeC Ztilde0
  /-- Commutativity of `Z̃ₐ• → Z̃• → Z•` with `πₐ`. -/
  commA_left : proj.comp mapAToBase = projA
  /-- Commutativity of `Z̃ₐ• → Z̃ᵦ• → Z•` with `πₐ`. -/
  commA_right : projB.comp mapAToB = projA
  /-- Commutativity of `Z̃ᶜ• → Z̃ᵦ• → Z•` with `πᶜ`. -/
  commC_left : projB.comp mapCToB = projC
  /-- Commutativity of `Z̃ᶜ• → Z̃₀• → Z•` with `πᶜ`. -/
  commC_right : proj0.comp mapCTo0 = projC
  /-- `DgNerveDiagram` on `Z̃•`. -/
  diag : FA.DgNerveDiagram.{uS, 0, uM} Ztilde S G
  /-- `DgNerveDiagram` on `Z̃ₐ•`. -/
  diagA : FA.DgNerveDiagram.{uS, 0, uM} ZtildeA S G
  /-- `DgNerveDiagram` on `Z̃ᵦ•`. -/
  diagB : FA.DgNerveDiagram.{uS, 0, uM} ZtildeB S G
  /-- `DgNerveDiagram` on `Z̃ᶜ•`. -/
  diagC : FA.DgNerveDiagram.{uS, 0, uM} ZtildeC S G
  /-- `DgNerveDiagram` on `Z̃₀•`. -/
  diag0 : FA.DgNerveDiagram.{uS, 0, uM} Ztilde0 S G

/-- Pardon §8.7, (8.7.44) & Prop. 7.7.4 (p. 93): the degenerate 1-simplex hypothesis of
Lemma 7.7.5 / Prop. 7.7.4 for a single `DgNerveDiagram` over `π : Z̃• → Z•`: every 1-simplex
with coinciding endpoints projecting to a degenerate 1-simplex of `Z•` induces the identity in
`H⁰(Ch_S)`. -/
def DegenerateEdgeIdentity {Z : FA.SimpBase.{0}} {T : FA.SemiBase.{0}}
    {S : Type uS} [Ring S] {G : FA.GradedRingStr S}
    (π : FA.SemiMap T Z.toSemiBase) (Htilde : FA.DgNerveDiagram.{uS, 0, uM} T S G) : Prop :=
  ∀ (e : T.cell 1) (h : T.vertex e = T.lastVertex e),
    FA.IsDegenerate Z (π.app 1 e) →
    FA.DgModule.ChainHomotopic
      ((FA.DgModule.ChainMap.cast (congrArg Htilde.vertexDg h.symm)).comp (Htilde.edgeChainMap e))
      (FA.DgModule.ChainMap.id (Htilde.vertexDg (T.vertex e)))

/-- Pardon §8.7, (8.7.44) (p. 93): the statement that each of the five projections
`Z̃•, Z̃ₐ•, Z̃ᵦ•, Z̃ᶜ•, Z̃₀• → Z•` is a trivial Kan fibration (`FA.boundaryLifting` of Prop. 7.5.5
and `FA.hornLifting` of Lemma 7.7.5) and satisfies the degenerate-edge identity of Prop. 7.7.4. -/
def MixedZigZagTrivialKanStatement {Z : FA.SimpBase.{0}} {S : Type uS} [Ring S]
    {G : FA.GradedRingStr S} (zz : MixedResolutionZigZag.{uS, uM} Z S G) : Prop :=
  (FA.boundaryLifting zz.proj ∧ FA.hornLifting zz.proj ∧ DegenerateEdgeIdentity zz.proj zz.diag) ∧
  (FA.boundaryLifting zz.projA ∧ FA.hornLifting zz.projA ∧ DegenerateEdgeIdentity zz.projA zz.diagA) ∧
  (FA.boundaryLifting zz.projB ∧ FA.hornLifting zz.projB ∧ DegenerateEdgeIdentity zz.projB zz.diagB) ∧
  (FA.boundaryLifting zz.projC ∧ FA.hornLifting zz.projC ∧ DegenerateEdgeIdentity zz.projC zz.diagC) ∧
  (FA.boundaryLifting zz.proj0 ∧ FA.hornLifting zz.proj0 ∧ DegenerateEdgeIdentity zz.proj0 zz.diag0)

/-- Pardon §8.7, (8.7.44) (p. 93): identification of the two outer diagrams `Z̃•` and `Z̃₀•` of
the zig-zag with resolution diagrams in the sense of `FA.IsResolutionDiagram` (Def. 7.7.3). -/
def MixedOuterResolutionCondition {Z : FA.SimpBase.{0}} {P : FA.Generators.{0, 0} Z.toSemiBase}
    {H : Type} [Group H]
    (E E₀ : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H)
    (A : FA.EquivariantCornerAtlas E) (ω : FA.CornerAtlas.EquivariantCoherentOrientation E A)
    (A₀ : FA.EquivariantCornerAtlas E₀) (ω₀ : FA.CornerAtlas.EquivariantCoherentOrientation E₀ A₀)
    (R : Type) [CommRing R]
    (F : FA.ResolutionFaceData E A ω R) (F₀ : FA.ResolutionFaceData E₀ A₀ ω₀ R)
    {S : Type uS} [Ring S] {G : FA.GradedRingStr S}
    (Htilde : FA.DgNerveDiagram.{uS, 1, uM} (FA.resolutionSemiBase F) S G)
    (Htilde0 : FA.DgNerveDiagram.{uS, 1, uM} (FA.resolutionSemiBase F₀) S G)
    (carrierEquiv : ∀ v : (FA.resolutionSemiBase F).cell 0,
      (Htilde.obj v).carrier ≃
        FA.novikovSubmodule R
          (P.grade (v.toSemiMap.app 0 (FA.topStdSimplex 0)))
          (P.action (v.toSemiMap.app 0 (FA.topStdSimplex 0))))
    (carrierEquiv0 : ∀ v : (FA.resolutionSemiBase F₀).cell 0,
      (Htilde0.obj v).carrier ≃
        FA.novikovSubmodule R
          (P.grade (v.toSemiMap.app 0 (FA.topStdSimplex 0)))
          (P.action (v.toSemiMap.app 0 (FA.topStdSimplex 0)))) : Prop :=
  FA.IsResolutionDiagram Htilde carrierEquiv ∧ FA.IsResolutionDiagram Htilde0 carrierEquiv0

/-- Pardon §8.7, (8.7.54) (p. 94): the five descended `FA.H0Diagram`s on `Z•` obtained by
Lemma 7.7.5 from the zig-zag (8.7.44), together with their `FA.DescentComparison`s, the four
stepwise canonical comparison isomorphisms (`FA.H0DiagramIso`), and their cocycle compatibility
conditions with the zig-zag comparison maps. -/
structure MixedComparisonIsos {Z : FA.SimpBase.{0}} {S : Type uS} [Ring S]
    {G : FA.GradedRingStr S} (zz : MixedResolutionZigZag.{uS, uM} Z S G) where
  /-- Descended diagram `H` from `Z̃•`. -/
  H : FA.H0Diagram.{uS, 0, uM} Z.toSemiBase S G
  /-- Descended diagram `Hₐ` from `Z̃ₐ•`. -/
  HA : FA.H0Diagram.{uS, 0, uM} Z.toSemiBase S G
  /-- Descended diagram `Hᵦ` from `Z̃ᵦ•`. -/
  HB : FA.H0Diagram.{uS, 0, uM} Z.toSemiBase S G
  /-- Descended diagram `Hᶜ` from `Z̃ᶜ•`. -/
  HC : FA.H0Diagram.{uS, 0, uM} Z.toSemiBase S G
  /-- Descended diagram `H₀` from `Z̃₀•`. -/
  H0 : FA.H0Diagram.{uS, 0, uM} Z.toSemiBase S G
  /-- Descent comparison for `Z̃• → Z•`. -/
  comp : FA.DescentComparison zz.proj zz.diag H
  /-- Descent comparison for `Z̃ₐ• → Z•`. -/
  compA : FA.DescentComparison zz.projA zz.diagA HA
  /-- Descent comparison for `Z̃ᵦ• → Z•`. -/
  compB : FA.DescentComparison zz.projB zz.diagB HB
  /-- Descent comparison for `Z̃ᶜ• → Z•`. -/
  compC : FA.DescentComparison zz.projC zz.diagC HC
  /-- Descent comparison for `Z̃₀• → Z•`. -/
  comp0 : FA.DescentComparison zz.proj0 zz.diag0 H0
  /-- (8.7.54) comparison isomorphism `H ≅ Hₐ`. -/
  isoToA : FA.H0DiagramIso H HA
  /-- (8.7.54) comparison isomorphism `Hₐ ≅ Hᵦ`. -/
  isoAToB : FA.H0DiagramIso HA HB
  /-- (8.7.54) comparison isomorphism `Hᵦ ≅ Hᶜ`. -/
  isoBToC : FA.H0DiagramIso HB HC
  /-- (8.7.54) comparison isomorphism `Hᶜ ≅ H₀`. -/
  isoCTo0 : FA.H0DiagramIso HC H0
  /-- Composite canonical comparison isomorphism `H ≅ H₀` (8.7.54). -/
  isoTotal : FA.H0DiagramIso H H0
  /-- Cocycle condition on vertices: `isoTotal` is chain homotopic at every vertex `v : Z.cell 0`
  to the composite `isoCTo0 ∘ isoBToC ∘ isoAToB ∘ isoToA`. -/
  cocycle_total : ∀ v : Z.cell 0,
    FA.DgModule.ChainHomotopic
      (isoTotal.vertexIso v).toFun
      ((isoCTo0.vertexIso v).toFun.comp
        ((isoBToC.vertexIso v).toFun.comp
          ((isoAToB.vertexIso v).toFun.comp (isoToA.vertexIso v).toFun)))

/-- Pardon (8.7.44), (8.7.54): a horizontal comparison of the two nerve diagrams
is compatible with their descent isomorphisms at each lifted vertex. The equality
of their projections supplies the necessary transport in the descended target. -/
def MixedHorizontalCompatible {Z : FA.SimpBase.{0}} {T U : FA.SemiBase.{0}}
    {S : Type uS} [Ring S] {G : FA.GradedRingStr S}
    (p : FA.SemiMap T Z.toSemiBase) (q : FA.SemiMap U Z.toSemiBase)
    (u : FA.SemiMap T U) (comm : q.comp u = p)
    (D : FA.DgNerveDiagram.{uS, 0, uM} T S G)
    (E : FA.DgNerveDiagram.{uS, 0, uM} U S G)
    (H K : FA.H0Diagram.{uS, 0, uM} Z.toSemiBase S G)
    (cD : FA.DescentComparison p D H) (cE : FA.DescentComparison q E K)
    (iso : ∀ v, FA.DgModule.ChainMap (H.obj v) (K.obj v)) : Prop :=
  ∃ h : FA.DescentComparison u D E.toH0Diagram,
    ∀ v : T.cell 0,
      FA.DgModule.ChainHomotopic
        ((iso (p.app 0 v)).comp (cD.vertexIso v).toFun)
        ((FA.DgModule.ChainMap.cast
            (congrArg K.obj (congrArg (fun m => m.app 0 v) comm))).comp
          ((cE.vertexIso (u.app 0 v)).toFun.comp (h.vertexIso v).toFun))

/-- Pardon (8.7.54): the four horizontal comparisons commute with the chosen descents;
the two left-pointing arrows use the inverse of the corresponding descended isomorphism. -/
def MixedComparisonIsos.HorizontalCompatible {Z : FA.SimpBase.{0}}
    {S : Type uS} [Ring S] {G : FA.GradedRingStr S}
    {zz : MixedResolutionZigZag.{uS, uM} Z S G}
    (c : MixedComparisonIsos zz) : Prop :=
  MixedHorizontalCompatible zz.projA zz.proj zz.mapAToBase zz.commA_left
    zz.diagA zz.diag c.HA c.H c.compA c.comp (fun v => (c.isoToA.vertexIso v).invFun) ∧
  MixedHorizontalCompatible zz.projA zz.projB zz.mapAToB zz.commA_right
    zz.diagA zz.diagB c.HA c.HB c.compA c.compB (fun v => (c.isoAToB.vertexIso v).toFun) ∧
  MixedHorizontalCompatible zz.projC zz.projB zz.mapCToB zz.commC_left
    zz.diagC zz.diagB c.HC c.HB c.compC c.compB (fun v => (c.isoBToC.vertexIso v).invFun) ∧
  MixedHorizontalCompatible zz.projC zz.proj0 zz.mapCTo0 zz.commC_right
    zz.diagC zz.diag0 c.HC c.H0 c.compC c.comp0 (fun v => (c.isoCTo0.vertexIso v).toFun)

/-- Pardon §8.7, (8.7.44) & (8.7.54) (pp. 93–94): the comparison statement asserting that
the five-stage zig-zag `zz` satisfies `MixedZigZagTrivialKanStatement` (each of
`Z̃•, Z̃ₐ•, Z̃ᵦ•, Z̃ᶜ•, Z̃₀• → Z•` is a trivial Kan fibration satisfying Prop. 7.5.5 and Prop. 7.7.4),
by Lemma 7.7.5 the five descended `FA.H0Diagram`s exist and are canonically isomorphic via
`MixedComparisonIsos`, uniquely up to `FA.H0DiagramIso.Equiv`. -/
def MixedDescentComparisonStatement {Z : FA.SimpBase.{0}} {S : Type uS} [Ring S]
    {G : FA.GradedRingStr S} (zz : MixedResolutionZigZag.{uS, uM} Z S G) : Prop :=
  MixedZigZagTrivialKanStatement zz ∧
  ∃ c : MixedComparisonIsos zz, c.HorizontalCompatible ∧
    ∀ φ : FA.H0DiagramIso c.H c.H0,
      (∀ v : Z.cell 0,
        FA.DgModule.ChainHomotopic (φ.vertexIso v).toFun (c.isoTotal.vertexIso v).toFun) →
      FA.H0DiagramIso.Equiv φ c.isoTotal

end ResolutionComparison

end ImplicitAtlas.Full.EQ

end
