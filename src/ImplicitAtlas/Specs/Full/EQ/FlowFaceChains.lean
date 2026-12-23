import Mathlib
import ImplicitAtlas.Specs.Full.EQ.PrincipalFaces
import ImplicitAtlas.Specs.Full.FA.FlowDescent
import ImplicitAtlas.Specs.Full.FA.FlowCategory
import ImplicitAtlas.Specs.Full.FA.FModuleModels

/-!
# EQ07 · Pardon Prop. 8.7.11 and §§8.7.2–8.7.4: MF decompositions of F-modules and augmented chains
(arXiv:1309.2370v6, pp. 86–91: (8.7.14)–(8.7.17), (8.7.23)–(8.7.35), Proposition 8.7.11)

## Overview

* §8.7.3 (pp. 88–89).  The chains of the virtual cochain complexes `C•_vir(X; A)_+` are redefined
  with the *augmented* model of chains on `X`: generators are maps (8.7.24)
  `M_i × ∏_α Δ^{i_α} → X` with `i ∈ Y(σ,p,q)`, `i_α ∈ ℤ_{≥0}` finitely supported over the
  implicit-atlas index set (8.7.25) (the index sets `Ā(σ',p',q')` of Definition 7.2.4 running over
  the triples that occur as factors of strata of `X(σ,p,q)`, as in (7.2.1)).  `augmentedSource`,
  `augmentedDegree`, `AugmentedGen`, `augmentedChain`, `augmentedDiff` give the ordinary model,
  `EquivariantAugmentedGen` and `augmentedEquivChain` the `S¹`-equivariant model (8.7.27);
  `augmentedPush` is the pushforward along a morphism of MF-sets, and
  `augmentedSupported`/`augmentedRelativeChain` the relative chains `C•(X;Y) = C•(X)/C•(Y)` of
  (8.7.23).
* The double complex bigrading (`p = Σ_α i_α`, `q = dim M_i`) is recorded by the column complexes
  `augmentedChainK`/`augmentedColumnHomology` (fixed multi-degree) and by `AugmentedHorizontal`,
  the horizontal differential coming from the Eilenberg–Zilber subdivision (Remark 4.2.2).  The
  statements (8.7.28)–(8.7.31), relative sequence for (8.7.23), and (8.7.32)–(8.7.35) are `AugmentedE1Statement`,
  `AugmentedE2Statement`, `AugmentedRelativeStatement`, and their `S¹`-versions.
* §8.7.2 (p. 87).  An F-module of MF-sets is `MFFModule`: an F-module of total spaces (so the laws
  of Definition 7.1.4 hold) together with a decomposition into members forming an MF-set over each
  triple, such that the structure maps send members into members ((8.7.14)–(8.7.15)).
  `CircleMFFModule` is the `S¹`-version; `Proposition8711` states Proposition 8.7.11 (support,
  saturation, the principal-monomorphic boundary maps (8.7.16)–(8.7.17)).
* §8.7.4 (p. 90).  `AugmentedSystem` is the choice of a system of augmented models;
  `AugmentedDescentStatement` says that the descent object valued in `H⁰(Ch)` is computed by it.

No comparison with the old model of §7 (8.7.12) is used anywhere.
-/

noncomputable section
open Set Filter Topology
open scoped TensorProduct
open CategoryTheory MonoidalCategory Limits

namespace ImplicitAtlas.Full.EQ

/-! ### §8.7.3: the sources (8.7.24) and degrees of the generators -/

/-- The standard closed `n`-simplex as a space: the polyhedron of the cell `simplexCells n`
of `ManifoldFaces`.  The simplex factors `Δ^{i_α}` of (8.7.24). -/
abbrev mfSimplex (n : ℕ) : Type := stdSimplex ℝ (Fin (n + 1))

/-- (8.7.24): the source of a generator of the augmented model: the manifold `M` carrying, for
each index `a`, `k a` copies of the simplex (`k` finitely supported, so a finite product). -/
def augmentedSource (M A : Type) (k : A →₀ ℕ) : Type := M × ((a : A) → mfSimplex (k a))

@[simp] theorem augmentedSource_def (M A : Type) (k : A →₀ ℕ) :
    augmentedSource M A k = (M × ((a : A) → mfSimplex (k a))) := rfl

/-- (8.7.24): the total degree of a generator: `q + Σ_a k a` where `q = dim M_i` (the bigrading
of §8.7.3 is `p = Σ_a k a`, `q = dim M_i`). -/
def augmentedDegree {A : Type} (q : ℕ) (k : A →₀ ℕ) : ℕ := q + k.sum (fun _ n => n)

@[simp] theorem augmentedDegree_def {A : Type} (q : ℕ) (k : A →₀ ℕ) :
    augmentedDegree q k = q + k.sum (fun _ n => n) := rfl

/-- The product topology on the source (8.7.24): the topology of `M × ∏ Δ^{i_α}`. -/
instance instTopologicalSpaceAugmentedSource (M A : Type) [TopologicalSpace M] (k : A →₀ ℕ) :
    TopologicalSpace (augmentedSource M A k) :=
  (inferInstance : TopologicalSpace (M × ((a : A) → mfSimplex (k a))))

/-- §8.7.2 (p. 87): a map `(i, t) : N × E' → N' × E` is *principal-monomorphic* when both `i`
and `t` are injective.  This is the injectivity required of the boundary maps (8.7.16)–(8.7.17)
of a saturated system. -/
def principalMono {I J E F : Type} (i : I → J) (t : E → F) : Prop :=
  Function.Injective i ∧ Function.Injective t

@[simp] theorem principalMono_iff {I J E F : Type} (i : I → J) (t : E → F) :
    principalMono i t ↔ Function.Injective i ∧ Function.Injective t := Iff.rfl

/-! ### (8.7.25): the index set of the generators -/

section Index

variable {Z : FA.SemiBase} {P : FA.Generators Z}

/-- (8.7.25), the triples: the triples `(σ',p',q')` occurring as a factor of a stratum of
`X(σ,p,q)`.  The index set of the generators is the disjoint union of the implicit-atlas index
sets `Ā(σ',p',q')` (Definition 7.2.4) over these triples, exactly as in (7.2.1). -/
def implicitAtlasTriples (X : FA.FlowCategoryDiagram Z P) (t : FA.FlowTriple P) : Type :=
  {t' : FA.FlowTriple P // ∃ s : FA.FModule.Strata X.X t, ∃ i : Fin s.1.m, s.1.factor i = t'}

/-- (8.7.25): the index set `∐_{(σ',p',q')} Ā(σ',p',q')` for a choice `A` of implicit-atlas index
sets (`A t' = Ā(σ',p',q')`, the index set of the implicit atlas over the stratum of `t'`). -/
def implicitAtlasIndex (X : FA.FlowCategoryDiagram Z P) (A : FA.FlowTriple P → Type)
    (t : FA.FlowTriple P) : Type :=
  (t' : implicitAtlasTriples X t) × A t'.1

end Index

/-! ### (8.7.23)–(8.7.24): the augmented chains -/

section AugmentedChains

/-- (8.7.24)–(8.7.25).  A generator of the augmented model `C•_vir(X; A)_+` of the chains on `X`
supported on the MF-set `Y`: a member `M_i` of `Y`, a multi-degree `(i_α)_α` on the index set
(finitely supported), and a map (8.7.24) `M_i × ∏_α Δ^{i_α} → X`, continuous on the product cells. -/
structure AugmentedGen {I : Type} (Y : MFSet I) (A : Type) (X : Type) [TopologicalSpace X] where
  /-- the member `M_i` of the MF-set -/
  i : I
  /-- the multi-degree `(i_α)_α` -/
  k : A →₀ ℕ
  /-- the map (8.7.24) -/
  f : augmentedSource (Y.toFaceIndex.cell i) A k → X
  /-- continuity on the product cells (the source carries the product topology) -/
  cont : Continuous f

/-- The total degree of a generator: `dim M_i + Σ_α i_α`. -/
def AugmentedGen.degree {I : Type} (Y : MFSet I) (A : Type) {X : Type} [TopologicalSpace X]
    (g : AugmentedGen Y A X) : ℕ :=
  augmentedDegree (Y.toFaceIndex.obj g.i).topDim g.k

/-- Generators of total degree `n`. -/
abbrev AugmentedGenN {I : Type} (Y : MFSet I) (A : Type) (X : Type) [TopologicalSpace X] (n : ℕ) :
    Type :=
  {g : AugmentedGen Y A X // AugmentedGen.degree Y A g = n}

/-- The orientation module of the manifold of a generator (as `MFOr`). -/
abbrev AugmentedOr {I : Type} (Y : MFSet I) (A : Type) (X : Type) [TopologicalSpace X]
    (g : AugmentedGen Y A X) : Type :=
  OrMod (Y.toFaceIndex.obj g.i).carrier

/-- The augmented chain group: the direct sum over the generators of degree `n` of their
orientation modules. -/
abbrev augmentedChain {I : Type} (Y : MFSet I) (A : Type) (X : Type) [TopologicalSpace X] (n : ℕ) :
    Type :=
  DirectSum (AugmentedGenN Y A X n) (fun g => AugmentedOr Y A X g.1)

open Classical in
/-- The differential on a generator (the vertical differential of the double complex, of
bidegree `(0, -1)`): the sum over the codimension-one faces `s` of `M_i` for which the restricted
generator is continuous, with the identity on the simplex factors and the orientation map of the
face (exactly as `mfDiffGen`). -/
def augmentedDiffGen {I : Type} (Y : MFSet I) (A : Type) (X : Type) [TopologicalSpace X] (n : ℕ)
    (g : AugmentedGenN Y A X (n + 1)) : AugmentedOr Y A X g.1 →ₗ[ℤ] augmentedChain Y A X n :=
  ∑ᶠ s : Y.toFaceIndex.face g.1.i,
    if h : (Y.toFaceIndex.obj (Y.toFaceIndex.child g.1.i s)).topDim + 1
        = (Y.toFaceIndex.obj g.1.i).topDim ∧
        Continuous (fun z : Y.toFaceIndex.cell (Y.toFaceIndex.child g.1.i s) ×
            ((a : A) → mfSimplex (g.1.k a)) => g.1.f (Y.toFaceIndex.incl g.1.i s z.1, z.2)) then
      (DirectSum.lof ℤ (AugmentedGenN Y A X n) (fun q => AugmentedOr Y A X q.1)
        ⟨⟨Y.toFaceIndex.child g.1.i s, g.1.k,
          fun z : Y.toFaceIndex.cell (Y.toFaceIndex.child g.1.i s) ×
            ((a : A) → mfSimplex (g.1.k a)) => g.1.f (Y.toFaceIndex.incl g.1.i s z.1, z.2),
          h.2⟩, by
          show (Y.toFaceIndex.obj (Y.toFaceIndex.child g.1.i s)).topDim
            + g.1.k.sum (fun _ n => n) = n
          have h1 := h.1
          have h2 : (Y.toFaceIndex.obj g.1.i).topDim + g.1.k.sum (fun _ n => n) = n + 1 := g.2
          omega⟩) ∘ₗ
      faceOr Y.toFaceIndex g.1.i s
    else 0

open Classical in
/-- The differential `d` of the augmented chains (degree `-1`). -/
def augmentedDiff {I : Type} (Y : MFSet I) (A : Type) (X : Type) [TopologicalSpace X] (n : ℕ) :
    augmentedChain Y A X (n + 1) →ₗ[ℤ] augmentedChain Y A X n :=
  DirectSum.toModule ℤ (AugmentedGenN Y A X (n + 1)) (augmentedChain Y A X n)
    (fun g => augmentedDiffGen Y A X n g)

/-- Cycles of degree `n` (everything in degree zero). -/
def augmentedCycles {I : Type} (Y : MFSet I) (A : Type) (X : Type) [TopologicalSpace X] :
    (n : ℕ) → Submodule ℤ (augmentedChain Y A X n)
  | 0 => ⊤
  | n + 1 => LinearMap.ker (augmentedDiff Y A X n)

/-- Boundaries of degree `n`. -/
def augmentedBoundaries {I : Type} (Y : MFSet I) (A : Type) (X : Type) [TopologicalSpace X]
    (n : ℕ) : Submodule ℤ (augmentedChain Y A X n) :=
  LinearMap.range (augmentedDiff Y A X n)

/-- The homology of the augmented chains. -/
abbrev augmentedHomology {I : Type} (Y : MFSet I) (A : Type) (X : Type) [TopologicalSpace X]
    (n : ℕ) : Type :=
  (augmentedCycles Y A X n) ⧸ (augmentedBoundaries Y A X n).comap (augmentedCycles Y A X n).subtype

/-! #### The column complex of a fixed multi-degree (the `E¹` page) -/

/-- Generators of the column of multi-degree `k` and total degree `n` (bidegree `(p, q)` with
`p = Σ_α k α` and `q = dim M_i`). -/
abbrev AugmentedGenKN {I : Type} (Y : MFSet I) (A : Type) (X : Type) [TopologicalSpace X]
    (k : A →₀ ℕ) (n : ℕ) : Type :=
  {g : AugmentedGenN Y A X n // g.1.k = k}

/-- The chains of the column of multi-degree `k`. -/
abbrev augmentedChainK {I : Type} (Y : MFSet I) (A : Type) (X : Type) [TopologicalSpace X]
    (k : A →₀ ℕ) (n : ℕ) : Type :=
  DirectSum (AugmentedGenKN Y A X k n) (fun g => AugmentedOr Y A X g.1.1)

open Classical in
/-- The vertical differential on the column of multi-degree `k` (it preserves the multi-degree). -/
def augmentedDiffGenK {I : Type} (Y : MFSet I) (A : Type) (X : Type) [TopologicalSpace X]
    (k : A →₀ ℕ) (n : ℕ) (g : AugmentedGenKN Y A X k (n + 1)) :
    AugmentedOr Y A X g.1.1 →ₗ[ℤ] augmentedChainK Y A X k n :=
  ∑ᶠ s : Y.toFaceIndex.face g.1.1.i,
    if h : (Y.toFaceIndex.obj (Y.toFaceIndex.child g.1.1.i s)).topDim + 1
        = (Y.toFaceIndex.obj g.1.1.i).topDim ∧
        Continuous (fun z : Y.toFaceIndex.cell (Y.toFaceIndex.child g.1.1.i s) ×
            ((a : A) → mfSimplex (g.1.1.k a)) => g.1.1.f (Y.toFaceIndex.incl g.1.1.i s z.1, z.2)) then
      (DirectSum.lof ℤ (AugmentedGenKN Y A X k n) (fun q => AugmentedOr Y A X q.1.1)
        ⟨⟨⟨Y.toFaceIndex.child g.1.1.i s, g.1.1.k,
          fun z : Y.toFaceIndex.cell (Y.toFaceIndex.child g.1.1.i s) ×
            ((a : A) → mfSimplex (g.1.1.k a)) => g.1.1.f (Y.toFaceIndex.incl g.1.1.i s z.1, z.2),
          h.2⟩, by
          show (Y.toFaceIndex.obj (Y.toFaceIndex.child g.1.1.i s)).topDim
            + g.1.1.k.sum (fun _ n => n) = n
          have h1 := h.1
          have h2 : (Y.toFaceIndex.obj g.1.1.i).topDim + g.1.1.k.sum (fun _ n => n) = n + 1 := g.1.2
          omega⟩, g.2⟩) ∘ₗ
      faceOr Y.toFaceIndex g.1.1.i s
    else 0

open Classical in
/-- The differential of the column complex of multi-degree `k`. -/
def augmentedDiffK {I : Type} (Y : MFSet I) (A : Type) (X : Type) [TopologicalSpace X]
    (k : A →₀ ℕ) (n : ℕ) : augmentedChainK Y A X k (n + 1) →ₗ[ℤ] augmentedChainK Y A X k n :=
  DirectSum.toModule ℤ (AugmentedGenKN Y A X k (n + 1)) (augmentedChainK Y A X k n)
    (fun g => augmentedDiffGenK Y A X k n g)

/-- Cycles of the column of multi-degree `k`. -/
def augmentedCyclesK {I : Type} (Y : MFSet I) (A : Type) (X : Type) [TopologicalSpace X]
    (k : A →₀ ℕ) : (n : ℕ) → Submodule ℤ (augmentedChainK Y A X k n)
  | 0 => ⊤
  | n + 1 => LinearMap.ker (augmentedDiffK Y A X k n)

/-- Boundaries of the column of multi-degree `k`. -/
def augmentedBoundariesK {I : Type} (Y : MFSet I) (A : Type) (X : Type) [TopologicalSpace X]
    (k : A →₀ ℕ) (n : ℕ) : Submodule ℤ (augmentedChainK Y A X k n) :=
  LinearMap.range (augmentedDiffK Y A X k n)

/-- The homology of the column of multi-degree `k`: the `E¹` term of bidegree `(Σ k, n)`. -/
abbrev augmentedColumnHomology {I : Type} (Y : MFSet I) (A : Type) (X : Type) [TopologicalSpace X]
    (k : A →₀ ℕ) (n : ℕ) : Type :=
  (augmentedCyclesK Y A X k n) ⧸ (augmentedBoundariesK Y A X k n).comap
    (augmentedCyclesK Y A X k n).subtype

/-! #### Pushforward and relative chains -/

open Classical in
/-- The image of a generator under a morphism of MF-sets `φ : Y → Y'` composed with a continuous
map `τ : X → X''` (the pushforward (8.7.25) of the generators, and with it of the chains, along a
map of systems): the member is sent to `φ(M_i)`, the multi-degree is unchanged, and the map is
conjugated by the cell homeomorphism; the orientation is transported.  Generators whose image
member has a different dimension, or whose conjugated map is not continuous, are sent to `0`
(as in `mfPushGen`). -/
def augmentedPushGen {I I' : Type} (Y : MFSet I) (Y' : MFSet I') (A : Type) (X X'' : Type)
    [TopologicalSpace X] [TopologicalSpace X''] (φ : Y.toFaceIndex.Hom Y'.toFaceIndex) (τ : X → X'')
    (n : ℕ) (g : AugmentedGenN Y A X n) :
    AugmentedOr Y A X g.1 →ₗ[ℤ] augmentedChain Y' A X'' n :=
  if h : Continuous (fun z : Y'.toFaceIndex.cell (φ.toFun g.1.i) ×
        ((a : A) → mfSimplex (g.1.k a)) => τ (g.1.f ((φ.cellMap g.1.i).symm z.1, z.2))) ∧
      (Y'.toFaceIndex.obj (φ.toFun g.1.i)).topDim = (Y.toFaceIndex.obj g.1.i).topDim then
    (DirectSum.lof ℤ (AugmentedGenN Y' A X'' n) (fun q => AugmentedOr Y' A X'' q.1)
      ⟨⟨φ.toFun g.1.i, g.1.k, fun z : Y'.toFaceIndex.cell (φ.toFun g.1.i) ×
        ((a : A) → mfSimplex (g.1.k a)) => τ (g.1.f ((φ.cellMap g.1.i).symm z.1, z.2)), h.1⟩, by
        show (Y'.toFaceIndex.obj (φ.toFun g.1.i)).topDim + g.1.k.sum (fun _ n => n) = n
        have h1 := h.2
        have h2 : (Y.toFaceIndex.obj g.1.i).topDim + g.1.k.sum (fun _ n => n) = n := g.2
        omega⟩) ∘ₗ
      specLinearMap (IsTransportedOrientation (φ.cellMap g.1.i))
  else 0

open Classical in
/-- The pushforward of the augmented chains along a morphism of MF-sets and a continuous map. -/
def augmentedPush {I I' : Type} (Y : MFSet I) (Y' : MFSet I') (A : Type) (X X'' : Type)
    [TopologicalSpace X] [TopologicalSpace X''] (φ : Y.toFaceIndex.Hom Y'.toFaceIndex) (τ : X → X'')
    (n : ℕ) : augmentedChain Y A X n →ₗ[ℤ] augmentedChain Y' A X'' n :=
  DirectSum.toModule ℤ (AugmentedGenN Y A X n) (augmentedChain Y' A X'' n)
    (fun g => augmentedPushGen Y Y' A X X'' φ τ n g)

/-- The chains on `X` carried by a sub-MF-set `Y' → Y` (a model of the boundary `∂Y`, (8.7.23)):
the image of the chains of `Y'` with values in the subspace `X' ⊆ X`, under the pushforward. -/
def augmentedSupported {I I' : Type} (Y : MFSet I) (Y' : MFSet I') (A : Type) (X : Type)
    [TopologicalSpace X] (X' : Set X) (φ : Y'.toFaceIndex.Hom Y.toFaceIndex) (n : ℕ) :
    Submodule ℤ (augmentedChain Y A X n) :=
  LinearMap.range (augmentedPush Y' Y A X' X φ (fun z => (z : X)) n)

/-- Relative augmented chains `C•(X; X') = C•(X)/C•(X')` (8.7.23: `C•_vir(X rel ∂X; A)_+`). -/
abbrev augmentedRelativeChain {I I' : Type} (Y : MFSet I) (Y' : MFSet I') (A : Type) (X : Type)
    [TopologicalSpace X] (X' : Set X) (φ : Y'.toFaceIndex.Hom Y.toFaceIndex) (n : ℕ) : Type :=
  (augmentedChain Y A X n) ⧸ (augmentedSupported Y Y' A X X' φ n)

/-! #### The double complex structure and the `E²` statements -/

/-- §8.7.3: the data of the horizontal differential of the double complex of augmented chains (the
Eilenberg–Zilber subdivision of `Δ^p × Δ^q`, Remark 4.2.2, applied at each index `α`), of
bidegree `(-1, 0)`, together with the vanishing of the squares of the vertical, horizontal and
total differentials. -/
structure AugmentedHorizontal {I : Type} (Y : MFSet I) (A : Type) (X : Type) [TopologicalSpace X] where
  /-- the horizontal differential -/
  d : (n : ℕ) → augmentedChain Y A X (n + 1) →ₗ[ℤ] augmentedChain Y A X n
  /-- the vertical differential squares to zero -/
  vcomp : ∀ n, (augmentedDiff Y A X n).comp (augmentedDiff Y A X (n + 1)) = 0
  /-- the horizontal differential squares to zero -/
  dcomp : ∀ n, (d n).comp (d (n + 1)) = 0
  /-- the total differential squares to zero -/
  totcomp : ∀ n, (augmentedDiff Y A X n + d n).comp (augmentedDiff Y A X (n + 1) + d (n + 1)) = 0

/-- The total differential of the double complex of augmented chains. -/
def augmentedTotalDiff {I A X : Type} [TopologicalSpace X] {Y : MFSet I} (h : AugmentedHorizontal Y A X)
    (n : ℕ) : augmentedChain Y A X (n + 1) →ₗ[ℤ] augmentedChain Y A X n :=
  augmentedDiff Y A X n + h.d n

theorem augmentedTotalDiff_comp {I A X : Type} [TopologicalSpace X] {Y : MFSet I}
    (h : AugmentedHorizontal Y A X) (n : ℕ) :
    (augmentedTotalDiff h n).comp (augmentedTotalDiff h (n + 1)) = 0 :=
  h.totcomp n

/-- Cycles of the total complex. -/
def augmentedTotalCycles {I A X : Type} [TopologicalSpace X] {Y : MFSet I} (h : AugmentedHorizontal Y A X) :
    (n : ℕ) → Submodule ℤ (augmentedChain Y A X n)
  | 0 => ⊤
  | n + 1 => LinearMap.ker (augmentedTotalDiff h n)

/-- Boundaries of the total complex. -/
def augmentedTotalBoundaries {I A X : Type} [TopologicalSpace X] {Y : MFSet I} (h : AugmentedHorizontal Y A X)
    (n : ℕ) : Submodule ℤ (augmentedChain Y A X n) :=
  LinearMap.range (augmentedTotalDiff h n)

/-- The homology of the total complex of the augmented double complex. -/
abbrev augmentedTotalHomology {I A X : Type} [TopologicalSpace X] {Y : MFSet I} (h : AugmentedHorizontal Y A X)
    (n : ℕ) : Type :=
  (augmentedTotalCycles h n) ⧸ (augmentedTotalBoundaries h n).comap (augmentedTotalCycles h n).subtype

/-! #### The relative double complex -/

/-- §8.7.3: the double complex structure induced on the relative chains (8.7.23)
`C•_vir(X rel ∂X; A)_+`: the vertical and horizontal differentials induced on the quotient by
those of `Y` over `X`, and the vanishing of the square of the relative total differential. -/
structure AugmentedRelativeHorizontal {I I' : Type} (Y : MFSet I) (Y' : MFSet I') (A : Type)
    (X : Type) [TopologicalSpace X] (X' : Set X) (φ : Y'.toFaceIndex.Hom Y.toFaceIndex)
    (h : AugmentedHorizontal Y A X) where
  /-- the vertical differential induced on the relative chains -/
  d : (n : ℕ) → augmentedRelativeChain Y Y' A X X' φ (n + 1) →ₗ[ℤ] augmentedRelativeChain Y Y' A X X' φ n
  /-- it is induced by `augmentedDiff` -/
  induced : ∀ (n : ℕ) (x : augmentedChain Y A X (n + 1)),
    d n ((Submodule.mkQ (augmentedSupported Y Y' A X X' φ (n + 1))) x) =
      (Submodule.mkQ (augmentedSupported Y Y' A X X' φ n)) (augmentedDiff Y A X n x)
  /-- the horizontal differential induced on the relative chains -/
  e : (n : ℕ) → augmentedRelativeChain Y Y' A X X' φ (n + 1) →ₗ[ℤ] augmentedRelativeChain Y Y' A X X' φ n
  /-- it is induced by `h.d` -/
  inducedh : ∀ (n : ℕ) (x : augmentedChain Y A X (n + 1)),
    e n ((Submodule.mkQ (augmentedSupported Y Y' A X X' φ (n + 1))) x) =
      (Submodule.mkQ (augmentedSupported Y Y' A X X' φ n)) (h.d n x)
  /-- the relative total differential squares to zero -/
  totcomp : ∀ n, (d n + e n).comp (d (n + 1) + e (n + 1)) = 0

/-- The total differential of the relative double complex. -/
def augmentedRelativeTotalDiff {I I' : Type} (Y : MFSet I) (Y' : MFSet I') (A : Type) (X : Type)
    [TopologicalSpace X] (X' : Set X) (φ : Y'.toFaceIndex.Hom Y.toFaceIndex)
    (h : AugmentedHorizontal Y A X) (hr : AugmentedRelativeHorizontal Y Y' A X X' φ h) (n : ℕ) :
    augmentedRelativeChain Y Y' A X X' φ (n + 1) →ₗ[ℤ] augmentedRelativeChain Y Y' A X X' φ n :=
  hr.d n + hr.e n

theorem augmentedRelativeTotalDiff_comp {I I' : Type} (Y : MFSet I) (Y' : MFSet I') (A : Type)
    (X : Type) [TopologicalSpace X] (X' : Set X) (φ : Y'.toFaceIndex.Hom Y.toFaceIndex)
    (h : AugmentedHorizontal Y A X) (hr : AugmentedRelativeHorizontal Y Y' A X X' φ h) (n : ℕ) :
    (augmentedRelativeTotalDiff Y Y' A X X' φ h hr n).comp
      (augmentedRelativeTotalDiff Y Y' A X X' φ h hr (n + 1)) = 0 :=
  hr.totcomp n

/-- Cycles of the relative total complex. -/
def augmentedRelativeTotalCycles {I I' : Type} (Y : MFSet I) (Y' : MFSet I') (A : Type) (X : Type)
    [TopologicalSpace X] (X' : Set X) (φ : Y'.toFaceIndex.Hom Y.toFaceIndex)
    (h : AugmentedHorizontal Y A X) (hr : AugmentedRelativeHorizontal Y Y' A X X' φ h) :
    (n : ℕ) → Submodule ℤ (augmentedRelativeChain Y Y' A X X' φ n)
  | 0 => ⊤
  | n + 1 => LinearMap.ker (augmentedRelativeTotalDiff Y Y' A X X' φ h hr n)

/-- Boundaries of the relative total complex. -/
def augmentedRelativeTotalBoundaries {I I' : Type} (Y : MFSet I) (Y' : MFSet I') (A : Type)
    (X : Type) [TopologicalSpace X] (X' : Set X) (φ : Y'.toFaceIndex.Hom Y.toFaceIndex)
    (h : AugmentedHorizontal Y A X) (hr : AugmentedRelativeHorizontal Y Y' A X X' φ h) (n : ℕ) :
    Submodule ℤ (augmentedRelativeChain Y Y' A X X' φ n) :=
  LinearMap.range (augmentedRelativeTotalDiff Y Y' A X X' φ h hr n)

/-- The homology of the relative total complex. -/
abbrev augmentedRelativeTotalHomology {I I' : Type} (Y : MFSet I) (Y' : MFSet I') (A : Type)
    (X : Type) [TopologicalSpace X] (X' : Set X) (φ : Y'.toFaceIndex.Hom Y.toFaceIndex)
    (h : AugmentedHorizontal Y A X) (hr : AugmentedRelativeHorizontal Y Y' A X X' φ h) (n : ℕ) : Type :=
  (augmentedRelativeTotalCycles Y Y' A X X' φ h hr n) ⧸
    (augmentedRelativeTotalBoundaries Y Y' A X X' φ h hr n).comap
      (augmentedRelativeTotalCycles Y Y' A X X' φ h hr n).subtype

end AugmentedChains

/-! ### (8.7.26)–(8.7.27): the equivariant augmented chains -/

section EquivariantChains

/-- (8.7.27).  A generator of the equivariant augmented model: a member of the `S¹`-MF-set `Y`, a
multi-degree `k`, and a commuting diagram of `S¹`-equivariant maps over `M_i → (BS¹)_Y`
```
M_i × ∏ Δ^{i_α} ------> X × (ES¹)_Y
       |                      |
       v                      v
      M_i ------> (ES¹)_Y
```
(the `S¹`-action on the simplex factors is trivial, the one on `M_i` is that of `Y`). -/
structure EquivariantAugmentedGen {I : Type} (Y : CircleMFSet I) (A : Type) (X : Type)
    [TopologicalSpace X] (a : Rotation X) where
  /-- the member `M_i` -/
  i : I
  /-- the multi-degree `(i_α)_α` -/
  k : A →₀ ℕ
  /-- the equivariant map `M_i × ∏Δ^{i_α} → X × (ES¹)_Y` -/
  f : augmentedSource (Y.M.toFaceIndex.cell i) A k → X × Y.P.E
  /-- continuity -/
  cont : Continuous f
  /-- the map lies over `c_i ∘ fst : M_i × ∏Δ → (ES¹)_Y` -/
  over : ∀ (x : Y.M.toFaceIndex.cell i) (v : (a : A) → mfSimplex (k a)), (f (x, v)).2 = Y.S.c i x
  /-- `S¹`-equivariance: the action on `M_i` is the given one, on the simplices trivial, on `X` via
  `a`, and on `(ES¹)_Y` via the bundle action -/
  equiv : ∀ (c : Circle) (x : Y.M.toFaceIndex.cell i) (v : (a : A) → mfSimplex (k a)),
    f ((Y.S.rotM i).act c x, v) = (a.act c (f (x, v)).1, Y.P.rot.act c (f (x, v)).2)

/-- The total degree of an equivariant generator: `dim N_i + Σ_α i_α` (the orientation is that of
the quotient manifold `N_i`, as in `CGen`). -/
def EquivariantAugmentedGen.degree {I : Type} (Y : CircleMFSet I) (A : Type) {X : Type}
    [TopologicalSpace X] (a : Rotation X) (g : EquivariantAugmentedGen Y A X a) : ℕ :=
  augmentedDegree (Y.S.Nobj g.i).topDim g.k

/-- Equivariant generators of total degree `n`. -/
abbrev EquivariantAugmentedGenN {I : Type} (Y : CircleMFSet I) (A : Type) (X : Type)
    [TopologicalSpace X] (a : Rotation X) (n : ℕ) : Type :=
  {g : EquivariantAugmentedGen Y A X a // EquivariantAugmentedGen.degree Y A a g = n}

/-- The orientation module of the quotient manifold of a generator (as `COr`). -/
abbrev EquivariantAugmentedOr {I : Type} (Y : CircleMFSet I) (A : Type) (X : Type)
    [TopologicalSpace X] (a : Rotation X) (g : EquivariantAugmentedGen Y A X a) : Type :=
  OrMod (Y.S.Nobj g.i).carrier

/-- The equivariant augmented chain group (8.7.26). -/
abbrev augmentedEquivChain {I : Type} (Y : CircleMFSet I) (A : Type) (X : Type) [TopologicalSpace X]
    (a : Rotation X) (n : ℕ) : Type :=
  DirectSum (EquivariantAugmentedGenN Y A X a n) (fun g => EquivariantAugmentedOr Y A X a g.1)

open Classical in
/-- The differential on an equivariant generator: the sum over the codimension-one faces `s` of
`M_i` for which the restricted generator is again an equivariant generator (continuous, over the
face's map to `(ES¹)_Y`, and equivariant), with the orientation map of `cFaceOr`. -/
def augmentedEquivDiffGen {I : Type} (Y : CircleMFSet I) (A : Type) (X : Type) [TopologicalSpace X]
    (a : Rotation X) (n : ℕ) (g : EquivariantAugmentedGenN Y A X a (n + 1)) :
    EquivariantAugmentedOr Y A X a g.1 →ₗ[ℤ] augmentedEquivChain Y A X a n :=
  ∑ᶠ s : Y.M.toFaceIndex.face g.1.i,
    if h : (Y.S.Nobj (Y.M.toFaceIndex.child g.1.i s)).topDim + 1 = (Y.S.Nobj g.1.i).topDim ∧
        Continuous (fun z : Y.M.toFaceIndex.cell (Y.M.toFaceIndex.child g.1.i s) ×
          ((a : A) → mfSimplex (g.1.k a)) => g.1.f (Y.M.toFaceIndex.incl g.1.i s z.1, z.2)) ∧
        (∀ (x : Y.M.toFaceIndex.cell (Y.M.toFaceIndex.child g.1.i s))
            (v : (a : A) → mfSimplex (g.1.k a)),
            (g.1.f (Y.M.toFaceIndex.incl g.1.i s x, v)).2 = Y.S.c _ x) ∧
        (∀ (c : Circle) (x : Y.M.toFaceIndex.cell (Y.M.toFaceIndex.child g.1.i s))
            (v : (a : A) → mfSimplex (g.1.k a)),
            g.1.f (Y.M.toFaceIndex.incl g.1.i s ((Y.S.rotM _).act c x), v) =
              (a.act c (g.1.f (Y.M.toFaceIndex.incl g.1.i s x, v)).1,
                Y.P.rot.act c (g.1.f (Y.M.toFaceIndex.incl g.1.i s x, v)).2)) then
      (DirectSum.lof ℤ (EquivariantAugmentedGenN Y A X a n)
        (fun q => EquivariantAugmentedOr Y A X a q.1)
        ⟨⟨Y.M.toFaceIndex.child g.1.i s, g.1.k,
          fun z : Y.M.toFaceIndex.cell (Y.M.toFaceIndex.child g.1.i s) ×
            ((a : A) → mfSimplex (g.1.k a)) => g.1.f (Y.M.toFaceIndex.incl g.1.i s z.1, z.2),
          h.2.1, h.2.2.1, h.2.2.2⟩, by
          show (Y.S.Nobj (Y.M.toFaceIndex.child g.1.i s)).topDim + g.1.k.sum (fun _ n => n) = n
          have h1 := h.1
          have h2 : (Y.S.Nobj g.1.i).topDim + g.1.k.sum (fun _ n => n) = n + 1 := g.2
          omega⟩) ∘ₗ
      cFaceOr Y.S g.1.i s
    else 0

open Classical in
/-- The differential of the equivariant augmented chains (degree `-1`). -/
def augmentedEquivDiff {I : Type} (Y : CircleMFSet I) (A : Type) (X : Type) [TopologicalSpace X]
    (a : Rotation X) (n : ℕ) : augmentedEquivChain Y A X a (n + 1) →ₗ[ℤ] augmentedEquivChain Y A X a n :=
  DirectSum.toModule ℤ (EquivariantAugmentedGenN Y A X a (n + 1)) (augmentedEquivChain Y A X a n)
    (fun g => augmentedEquivDiffGen Y A X a n g)

/-- Cycles of the equivariant augmented chains. -/
def augmentedEquivCycles {I : Type} (Y : CircleMFSet I) (A : Type) (X : Type) [TopologicalSpace X]
    (a : Rotation X) : (n : ℕ) → Submodule ℤ (augmentedEquivChain Y A X a n)
  | 0 => ⊤
  | n + 1 => LinearMap.ker (augmentedEquivDiff Y A X a n)

/-- Boundaries of the equivariant augmented chains. -/
def augmentedEquivBoundaries {I : Type} (Y : CircleMFSet I) (A : Type) (X : Type) [TopologicalSpace X]
    (a : Rotation X) (n : ℕ) : Submodule ℤ (augmentedEquivChain Y A X a n) :=
  LinearMap.range (augmentedEquivDiff Y A X a n)

/-- The homology of the equivariant augmented chains. -/
abbrev augmentedEquivHomology {I : Type} (Y : CircleMFSet I) (A : Type) (X : Type) [TopologicalSpace X]
    (a : Rotation X) (n : ℕ) : Type :=
  (augmentedEquivCycles Y A X a n) ⧸ (augmentedEquivBoundaries Y A X a n).comap
    (augmentedEquivCycles Y A X a n).subtype

/-- (8.7.27): the forgetful maps from the equivariant augmented model to the ordinary augmented
model of the underlying MF-set exist (degree shifted by one, as in `forgetMap`) and are chain
maps. -/
def HasAugmentedForgetMap {I : Type} (Y : CircleMFSet I) (A : Type) (X : Type) [TopologicalSpace X]
    (a : Rotation X) : Prop :=
  ∃ F : ∀ n, augmentedEquivChain Y A X a n →ₗ[ℤ] augmentedChain Y.M A X (n + 1),
    ∀ n, (augmentedDiff Y.M A X (n + 1)).comp (F (n + 1)) = (F n).comp (augmentedEquivDiff Y A X a n)

/-- §8.7.3: the horizontal differential of the equivariant double complex, as data. -/
structure EquivariantAugmentedHorizontal {I : Type} (Y : CircleMFSet I) (A : Type) (X : Type)
    [TopologicalSpace X] (a : Rotation X) where
  /-- the horizontal differential -/
  d : (n : ℕ) → augmentedEquivChain Y A X a (n + 1) →ₗ[ℤ] augmentedEquivChain Y A X a n
  /-- the vertical differential squares to zero -/
  vcomp : ∀ n, (augmentedEquivDiff Y A X a n).comp (augmentedEquivDiff Y A X a (n + 1)) = 0
  /-- the horizontal differential squares to zero -/
  dcomp : ∀ n, (d n).comp (d (n + 1)) = 0
  /-- the total differential squares to zero -/
  totcomp : ∀ n, (augmentedEquivDiff Y A X a n + d n).comp
    (augmentedEquivDiff Y A X a (n + 1) + d (n + 1)) = 0

/-- The total differential of the equivariant double complex. -/
def augmentedEquivTotalDiff {I : Type} (Y : CircleMFSet I) (A : Type) (X : Type) [TopologicalSpace X]
    (a : Rotation X) (h : EquivariantAugmentedHorizontal Y A X a) (n : ℕ) :
    augmentedEquivChain Y A X a (n + 1) →ₗ[ℤ] augmentedEquivChain Y A X a n :=
  augmentedEquivDiff Y A X a n + h.d n

theorem augmentedEquivTotalDiff_comp {I : Type} (Y : CircleMFSet I) (A : Type) (X : Type)
    [TopologicalSpace X] (a : Rotation X) (h : EquivariantAugmentedHorizontal Y A X a) (n : ℕ) :
    (augmentedEquivTotalDiff Y A X a h n).comp (augmentedEquivTotalDiff Y A X a h (n + 1)) = 0 :=
  h.totcomp n

/-- Cycles of the equivariant total complex. -/
def augmentedEquivTotalCycles {I : Type} (Y : CircleMFSet I) (A : Type) (X : Type) [TopologicalSpace X]
    (a : Rotation X) (h : EquivariantAugmentedHorizontal Y A X a) :
    (n : ℕ) → Submodule ℤ (augmentedEquivChain Y A X a n)
  | 0 => ⊤
  | n + 1 => LinearMap.ker (augmentedEquivTotalDiff Y A X a h n)

/-- Boundaries of the equivariant total complex. -/
def augmentedEquivTotalBoundaries {I : Type} (Y : CircleMFSet I) (A : Type) (X : Type)
    [TopologicalSpace X] (a : Rotation X) (h : EquivariantAugmentedHorizontal Y A X a) (n : ℕ) :
    Submodule ℤ (augmentedEquivChain Y A X a n) :=
  LinearMap.range (augmentedEquivTotalDiff Y A X a h n)

/-- The homology of the equivariant total complex. -/
abbrev augmentedEquivTotalHomology {I : Type} (Y : CircleMFSet I) (A : Type) (X : Type)
    [TopologicalSpace X] (a : Rotation X) (h : EquivariantAugmentedHorizontal Y A X a) (n : ℕ) : Type :=
  (augmentedEquivTotalCycles Y A X a h n) ⧸ (augmentedEquivTotalBoundaries Y A X a h n).comap
    (augmentedEquivTotalCycles Y A X a h n).subtype

end EquivariantChains

/-! ### (8.7.28)–(8.7.35): the spectral sequence statements -/

/-- (8.7.28)–(8.7.29), (8.7.30): for a saturated MF-set `Y`, the `E¹` term of the augmented
double complex, i.e. the homology of the column of each multi-degree `k` (the differential being
the vertical one, which decreases `q = dim M_i`), is the MF homology `H^Y_•(X)`; the double complex
is the direct sum of its columns over the tuples `{i_α}`. -/
def AugmentedE1Statement : Prop :=
  ∀ {I : Type} (Y : MFSet I), Y.toFaceIndex.IsSaturated →
    ∀ (A : Type) (X : Type) [TopologicalSpace X] (k : A →₀ ℕ),
      ∃ φ : ∀ q, augmentedColumnHomology Y A X k q →ₗ[ℤ] mfHomology Y.toFaceIndex X q,
        ∀ q, Function.Bijective ⇑(φ q)

/-- (8.7.31): the augmented model computes singular homology: the total homology of the augmented
double complex of a saturated MF-set is the MF homology of the standard simplex model, i.e.
`E²_{p,q} = H_q(X)` for `p = 0` and `0` otherwise. -/
def AugmentedE2Statement : Prop :=
  ∀ {I : Type} (Y : MFSet I), Y.toFaceIndex.IsSaturated →
    ∀ (A : Type) (X : Type) [TopologicalSpace X] (h : AugmentedHorizontal Y A X) (n : ℕ),
      ∃ Δ : MFSet ℕ, IsSimplexModel Δ.toFaceIndex ∧
        Nonempty (augmentedTotalHomology h n ≃ₗ[ℤ] mfHomology Δ.toFaceIndex X n)

/-- The relative augmented chains of (8.7.23) and their double complex in §8.7.3.
For an inclusion of saturated models whose actual pushforward is injective and commutes with
both differentials, the quotient inherits the differentials and there is a natural long exact
sequence in total homology. The two degree-preserving maps are induced by the inclusion and
quotient on chain representatives; the connecting map sends a relative cycle represented by
`x` to the unique preimage of its boundary under the inclusion. All maps are taken together
in every degree, including surjectivity of the quotient map on homology in degree zero. -/
def AugmentedRelativeStatement : Prop :=
  ∀ {I I' : Type} (Y : MFSet I) (Y' : MFSet I'), Y.toFaceIndex.IsSaturated →
    Y'.toFaceIndex.IsSaturated →
    ∀ (A : Type) (X : Type) [TopologicalSpace X] (X' : Set X) (φ : Y'.toFaceIndex.Hom Y.toFaceIndex)
      (h : AugmentedHorizontal Y A X) (h' : AugmentedHorizontal Y' A X'),
      let inc := augmentedPush Y' Y A X' X φ (fun z => (z : X))
      let quot := fun n => Submodule.mkQ (augmentedSupported Y Y' A X X' φ n)
      (∀ n, Function.Injective (inc n)) →
      (∀ n, (augmentedDiff Y A X n).comp (inc (n + 1)) =
        (inc n).comp (augmentedDiff Y' A X' n)) →
      (∀ n, (h.d n).comp (inc (n + 1)) = (inc n).comp (h'.d n)) →
      ∃ (hr : AugmentedRelativeHorizontal Y Y' A X X' φ h)
        (ι : ∀ n, augmentedTotalHomology h' n →ₗ[ℤ] augmentedTotalHomology h n)
        (π : ∀ n, augmentedTotalHomology h n →ₗ[ℤ]
          augmentedRelativeTotalHomology Y Y' A X X' φ h hr n)
        (δ : ∀ n, augmentedRelativeTotalHomology Y Y' A X X' φ h hr (n + 1) →ₗ[ℤ]
          augmentedTotalHomology h' n),
        -- Inclusion and projection are the maps of cycles modulo boundaries.
        (∀ n (z : augmentedTotalCycles h' n), ∃ w : augmentedTotalCycles h n,
          w.val = inc n z.val ∧ ι n (Submodule.mkQ _ z) = Submodule.mkQ _ w) ∧
        (∀ n (z : augmentedTotalCycles h n),
          ∃ w : augmentedRelativeTotalCycles Y Y' A X X' φ h hr n,
            w.val = quot n z.val ∧ π n (Submodule.mkQ _ z) = Submodule.mkQ _ w) ∧
        -- Boundary of a lift gives the connecting map, for every choice of lift.
        (∀ n (z : augmentedRelativeTotalCycles Y Y' A X X' φ h hr (n + 1))
          (x : augmentedChain Y A X (n + 1)), quot (n + 1) x = z.val →
          ∃ y : augmentedTotalCycles h' n,
            inc n y.val = augmentedTotalDiff h n x ∧
            δ n (Submodule.mkQ _ z) = Submodule.mkQ _ y) ∧
        -- Exactness at H_n(X), H_{n+1}(X,X'), H_n(X') and the degree-zero endpoint.
        (∀ n, LinearMap.ker (π n) = LinearMap.range (ι n)) ∧
        (∀ n, LinearMap.ker (δ n) = LinearMap.range (π (n + 1))) ∧
        (∀ n, LinearMap.ker (ι n) = LinearMap.range (δ n)) ∧
        LinearMap.range (π 0) = ⊤

/-- (8.7.34)–(8.7.35): the `S¹`-equivariant version.  For a saturated `S¹`-MF-set the equivariant
`E¹` term is the equivariant MF homology `H^{S¹}_•(X)` (`cHomology`), and the equivariant total
homology is the equivariant homology of the equivariant simplex model. -/
def EquivariantAugmentedStatement : Prop :=
  (∀ {I : Type} (Y : CircleMFSet I), Y.IsSaturated →
      ∀ (A : Type) (X : Type) [TopologicalSpace X] (a : Rotation X) (_k : A →₀ ℕ),
        ∃ φ : ∀ q, augmentedEquivHomology Y A X a q →ₗ[ℤ] cHomology Y.S X a q,
          ∀ q, Function.Bijective ⇑(φ q)) ∧
  (∀ {P : PLBundle} {M : FaceIndex (SimplexIndex P)} (Δ : CircleStructure M P),
      IsCircleSimplexModel Δ → ∀ {I : Type} (Y : CircleMFSet I), Y.IsSaturated →
      ∀ (A : Type) (X : Type) [TopologicalSpace X] (a : Rotation X)
        (h : EquivariantAugmentedHorizontal Y A X a) (n : ℕ),
        Nonempty (augmentedEquivTotalHomology Y A X a h n ≃ₗ[ℤ] cHomology Δ X a n))

/-! ### §8.7.2: F-modules of MF-sets -/

section FModuleOfMFSets

variable {Z : FA.SemiBase} {P : FA.Generators Z}

/-- §8.7.2 (p. 87): an F-module of MF-sets over the flow category diagram `D`.  It is an F-module
of spaces (so that the laws (i)–(iii) of Definition 7.1.4 hold for the structure maps), whose
object over `(σ,p,q)` is the disjoint union of the members of an MF-set `Y(σ,p,q)`, in such a way
that the structure maps (8.7.14)–(8.7.15) send members into members: the image of a member is
contained in a single member, through a continuous map. -/
structure MFFModule (D : FA.FlowCategoryDiagram Z P) extends FA.FModule TopCat P where
  /-- the index set of the MF-set `Y(σ,p,q)` -/
  Idx : FA.FlowTriple P → Type
  /-- the MF-set `Y(σ,p,q)` -/
  mf : (t : FA.FlowTriple P) → MFSet (Idx t)
  /-- the space of the F-module over `t` is the disjoint union of the members of `Y(t)` -/
  point : ∀ t, (obj t : Type) ≃ₜ ((j : Idx t) × (mf t).toFaceIndex.cell j)
  /-- (8.7.14): the face maps send the member `j` of `Y(σ|[k̂],p,q)` into a single member of
  `Y(σ,p,q)`, continuously -/
  faceMem : ∀ (t : FA.FlowTriple P) (k : Fin (t.n + 1)) (h0 : 0 < k.val) (hn : k.val < t.n)
    (j : Idx (t.omit k h0 hn)), ∃ (j' : Idx t)
      (g : ContinuousMap ((mf (t.omit k h0 hn)).toFaceIndex.cell j) ((mf t).toFaceIndex.cell j')),
      ∀ x, point t (toFModuleData.face t k h0 hn ((point (t.omit k h0 hn)).symm ⟨j, x⟩)) =
        ⟨j', g x⟩
  /-- (8.7.15): the product maps send the members `(j, j')` into a single member, continuously -/
  prodMem : ∀ (t : FA.FlowTriple P) (k : Fin (t.n + 1)) (q : P.gen (Z.vertexAt t.σ k))
    (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q) (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q)
    (p : Idx (t.left k q hl) × Idx (t.right k q hr)), ∃ (j'' : Idx t)
      (g : ContinuousMap (((mf (t.left k q hl)).toFaceIndex.cell p.1) ×
        (mf (t.right k q hr)).toFaceIndex.cell p.2) ((mf t).toFaceIndex.cell j'')),
      ∀ x y, point t (prod t k q hl hr ((ImplicitAtlas.Full.FA.TopCat.tensorHomeo
          (obj (t.left k q hl)) (obj (t.right k q hr))).symm
          ⟨(point (t.left k q hl)).symm ⟨p.1, x⟩, (point (t.right k q hr)).symm ⟨p.2, y⟩⟩)) =
        ⟨j'', g (x, y)⟩

/-- §8.7.2 (p. 87): the `S¹`-version.  An F-module of `S¹`-MF-sets: an F-module of spaces that are
disjoint unions of the members of `S¹`-MF-sets `Y^{S¹}(σ,p,q)`, the structure maps sending
members into members, together with the F-module of the total spaces `(ES¹)_{Y^{S¹}(σ,p,q)}`
of the bundles (a principal `S¹`-bundle over each member), whose object over `t` is identified
with the total space over `Y^{S¹}(t)`. -/
structure CircleMFFModule (D : FA.FlowCategoryDiagram Z P) extends FA.FModule TopCat P where
  /-- the index set of the `S¹`-MF-set `Y^{S¹}(σ,p,q)` -/
  Idx : FA.FlowTriple P → Type
  /-- the `S¹`-MF-set `Y^{S¹}(σ,p,q)` -/
  mf : (t : FA.FlowTriple P) → CircleMFSet (Idx t)
  /-- the space over `t` is the disjoint union of the members of `Y^{S¹}(t)` -/
  point : ∀ t, (obj t : Type) ≃ₜ ((j : Idx t) × (mf t).M.toFaceIndex.cell j)
  /-- (8.7.14): the face maps send members into members, continuously -/
  faceMem : ∀ (t : FA.FlowTriple P) (k : Fin (t.n + 1)) (h0 : 0 < k.val) (hn : k.val < t.n)
    (j : Idx (t.omit k h0 hn)), ∃ (j' : Idx t)
      (g : ContinuousMap ((mf (t.omit k h0 hn)).M.toFaceIndex.cell j)
        ((mf t).M.toFaceIndex.cell j')),
      ∀ x, point t (toFModuleData.face t k h0 hn ((point (t.omit k h0 hn)).symm ⟨j, x⟩)) =
        ⟨j', g x⟩
  /-- (8.7.15): the product maps send members into members, continuously -/
  prodMem : ∀ (t : FA.FlowTriple P) (k : Fin (t.n + 1)) (q : P.gen (Z.vertexAt t.σ k))
    (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q) (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q)
    (p : Idx (t.left k q hl) × Idx (t.right k q hr)), ∃ (j'' : Idx t)
      (g : ContinuousMap (((mf (t.left k q hl)).M.toFaceIndex.cell p.1) ×
        (mf (t.right k q hr)).M.toFaceIndex.cell p.2) ((mf t).M.toFaceIndex.cell j'')),
      ∀ x y, point t (prod t k q hl hr ((ImplicitAtlas.Full.FA.TopCat.tensorHomeo
          (obj (t.left k q hl)) (obj (t.right k q hr))).symm
          ⟨(point (t.left k q hl)).symm ⟨p.1, x⟩, (point (t.right k q hr)).symm ⟨p.2, y⟩⟩)) =
        ⟨j'', g (x, y)⟩
  /-- the F-module of the total spaces `(ES¹)_{Y^{S¹}(σ,p,q)}` of the bundles -/
  bundle : FA.FModule TopCat P
  /-- over `t`, the total space is the one over `Y^{S¹}(t)` -/
  bundlePoint : ∀ t, (bundle.obj t : Type) ≃ₜ (mf t).P.E

/-- Proposition 8.7.11 (p. 87).  The saturated system of generators exists: there is an F-module
of MF-sets `Y` and an `S¹`-version `Y^{S¹}` with a map `Y^{S¹} → Y` of F-modules, such that
(7.1.5)–(7.1.7) the supports of `Y`, of `Y^{S¹}` and of `X` agree, the MF-sets are saturated,
and the boundary maps (8.7.16)–(8.7.17) are injective, jointly on `Y^{S¹}` and on the bundle
total spaces (`principalMono`).  This is the existence statement for a *saturated system*; it is
the content of Proposition 8.7.11 and is left unproved here. -/
def Proposition8711 (D : FA.FlowCategoryDiagram Z P) : Prop :=
  ∃ (Y : MFFModule D) (Ycirc : CircleMFFModule D) (φ : FA.FModule.Hom Ycirc.toFModule Y.toFModule),
    -- (7.1.5)–(7.1.7): supp Y = supp Y^{S¹} = supp X
    (∀ t, Nonempty (Y.Idx t) ↔ D.X.Supp t) ∧
    (∀ t, Nonempty (Ycirc.Idx t) ↔ D.X.Supp t) ∧
    -- saturation of the MF-sets
    (∀ t, (Y.mf t).toFaceIndex.IsSaturated) ∧ (∀ t, (Ycirc.mf t).IsSaturated) ∧
    -- (8.7.16)
    (∀ (t : FA.FlowTriple P) (h : Y.toFModule.Supp t)
        [HasColimit (Y.toFModule.boundaryDiagram t h)],
        Function.Injective ⇑(Y.toFModule.boundaryMap t h)) ∧
    -- (8.7.17)
    (∀ (t : FA.FlowTriple P) (h : Ycirc.toFModule.Supp t)
        (hb : Ycirc.bundle.Supp t)
        [HasColimit (Ycirc.toFModule.boundaryDiagram t h)]
        [HasColimit (Ycirc.bundle.boundaryDiagram t hb)],
        principalMono ⇑(Ycirc.toFModule.boundaryMap t h) ⇑(Ycirc.bundle.boundaryMap t hb))

/-! ### §8.7.4: the augmented model as a descent object -/

/-- §8.7.4 (p. 90): a *system of augmented models*: the choice of an F-module of MF-sets, of the
implicit-atlas index sets `Ā(σ,p,q)` (8.7.25), and of the horizontal differential of the augmented
double complex over every `X(σ,p,q)`. -/
structure AugmentedSystem (D : FA.FlowCategoryDiagram Z P) where
  /-- the F-module of MF-sets -/
  Y : MFFModule D
  /-- the choice of implicit-atlas index sets `Ā(σ',p',q')` -/
  A : FA.FlowTriple P → Type
  /-- the horizontal differential over `X(σ,p,q)` -/
  horiz : ∀ t, AugmentedHorizontal (Y.mf t) (implicitAtlasIndex D A t) ↥(D.X.obj t)

/-- §8.7.4: the descent object of the functor `H⁰(Ch)` (the `0`-th homology of the augmented
double complex) is computed by a system of augmented models: there is a system whose MF-sets are
saturated and such that the total homology of the augmented double complex over each
`X(σ,p,q)` is the MF homology of `X(σ,p,q)` (computed by the standard simplex model). -/
def AugmentedDescentStatement : Prop :=
  ∀ (D : FA.FlowCategoryDiagram Z P), ∃ S : AugmentedSystem D,
    (∀ t, (S.Y.mf t).toFaceIndex.IsSaturated) ∧
    ∃ Δ : MFSet ℕ, IsSimplexModel Δ.toFaceIndex ∧
      ∀ t n, Nonempty (augmentedTotalHomology (S.horiz t) n ≃ₗ[ℤ] mfHomology Δ.toFaceIndex ↥(D.X.obj t) n)

end FModuleOfMFSets

end ImplicitAtlas.Full.EQ

end
