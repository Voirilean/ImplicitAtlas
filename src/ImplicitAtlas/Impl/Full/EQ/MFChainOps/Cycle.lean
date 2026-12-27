import ImplicitAtlas.Impl.Full.EQ.MFChainOps.Relabel

/-!
# Multi-index crossing operations for the canonical pinning formulas

This file packages the element-level raw operations used by the pinning fields of
`ImplicitAtlas.Full.EQ.MFPinning`: crossing at an index with a chosen singular chain
(`augmentedCross`) and pushing forward along a morphism of MF-sets and a continuous map
(`augmentedPush`), including a finite sequence of index crossings at distinct indices.
-/

open Set
open scoped TensorProduct

noncomputable section

namespace ImplicitAtlas.Full.EQ.MFChainOps

open Classical
open ImplicitAtlas.Full.HA.SmallChains (Pt)

/-- A single crossing datum: an index `a`, a factor space `E` with its topology, the degree
`m` of a singular chain `τ`, and the chain `τ` itself. -/
structure CycleStep (R : Type) [CommRing R] (A : Type) where
  a : A
  E : Type
  top : TopologicalSpace E
  m : ℕ
  τ : HA.singularChain R E m

attribute [instance] CycleStep.top

variable {R : Type} [CommRing R] {I I' : Type} {Y : MFSet I} {Y' : MFSet I'} {A : Type}
  [LinearOrder A] {X : Type} [TopologicalSpace X]

/-- Crossing an element of the `R`-linearized augmented chains with a singular chain `τ` at
the index `a` (elementwise version of `augmentedCross`; the degree is `N`, and the operation is
zero unless `N = n + m`). -/
def crossStep (a : A) (n N : ℕ) {m : ℕ} {E : Type} [TopologicalSpace E]
    (τ : HA.singularChain R E m) (z : R ⊗[ℤ] augmentedChain Y A X n) :
    R ⊗[ℤ] augmentedChain Y A (X × E) N :=
  τ.sum fun σ c => c • TensorProduct.map LinearMap.id (augmentedCross a n N (HA.SmallChains.single ℤ σ 1)) z

/-- The ambient space obtained by crossing with the factor spaces of a list of steps. -/
def crossSpace : List (CycleStep R A) → Type → Type
  | [], X => X
  | s :: l, X => crossSpace l (X × s.E)

instance crossSpaceTop : (l : List (CycleStep R A)) → (X : Type) → [TopologicalSpace X] →
    TopologicalSpace (crossSpace l X)
  | [], _, inst => inst
  | s :: l, X, inst => by
      haveI : TopologicalSpace (X × s.E) := inferInstance
      exact crossSpaceTop l (X × s.E)

/-- Total degree added by a list of crossings. -/
def stepDegree : List (CycleStep R A) → ℕ
  | [] => 0
  | s :: l => s.m + stepDegree l

/-- Iterated crossing along a list of steps. -/
def crossSteps : (l : List (CycleStep R A)) → (X : Type) → [TopologicalSpace X] → (n : ℕ) →
    (R ⊗[ℤ] augmentedChain Y A X n) →
    R ⊗[ℤ] augmentedChain Y A (crossSpace l X) (n + stepDegree l)
  | [], X, _, n, z => z
  | s :: l, X, _, n, z =>
      letI : TopologicalSpace s.E := s.top
      let z1 : R ⊗[ℤ] augmentedChain Y A (X × s.E) (n + s.m) :=
        crossStep s.a n (n + s.m) s.τ z
      let rec' := crossSteps l (X × s.E) (n + s.m) z1
      Eq.mp (congrArg (fun k => R ⊗[ℤ] augmentedChain Y A (crossSpace l (X × s.E)) k)
        (by simp only [stepDegree]; omega : (n + s.m) + stepDegree l = n + stepDegree (s :: l))) rec'

/-- Raw composite: cross along a list of steps, then push forward along a morphism of MF-sets
and a continuous map on the final ambient space. -/
def pushCrossSteps {X' : Type} [TopologicalSpace X'] (l : List (CycleStep R A))
    (φ : Y.toFaceIndex.Hom Y'.toFaceIndex) (f : C(crossSpace l X, X')) (n : ℕ)
    (z : R ⊗[ℤ] augmentedChain Y A X n) :
    R ⊗[ℤ] augmentedChain Y' A X' (n + stepDegree l) :=
  TensorProduct.map LinearMap.id
    (augmentedPush Y Y' A (crossSpace l X) X' φ f (n + stepDegree l))
    (crossSteps l X n z)

/-- Raw composite without crossing steps: a pure pushforward. -/
def pushRaw {X' : Type} [TopologicalSpace X']
    (φ : Y.toFaceIndex.Hom Y'.toFaceIndex) (f : C(X, X')) (n : ℕ)
    (z : R ⊗[ℤ] augmentedChain Y A X n) :
    R ⊗[ℤ] augmentedChain Y' A X' n :=
  TensorProduct.map LinearMap.id (augmentedPush Y Y' A X X' φ f n) z

section Relabel

variable {A' : Type} [LinearOrder A']

/-- Raw composite of a §7.3 step: the crossings `×[E_α]` along a list of cycle steps, then a
rewriting of the chain index set `A ↪ A'`, then the pushforward along a morphism of MF-sets and
a continuous map of the deformation spaces. -/
def rawStep (l : List (CycleStep R A)) (e : A ↪ A')
    (φ : Y.toFaceIndex.Hom Y'.toFaceIndex) {X' : Type} [TopologicalSpace X']
    (f : C(crossSpace l X, X')) (n : ℕ) (z : R ⊗[ℤ] augmentedChain Y A X n) :
    R ⊗[ℤ] augmentedChain Y' A' X' (n + stepDegree l) :=
  TensorProduct.map LinearMap.id
    (augmentedPush Y Y' A' (crossSpace l X) X' φ f (n + stepDegree l))
    (TensorProduct.map LinearMap.id (relabel (Y := Y) e (n + stepDegree l))
      (crossSteps l X n z))

end Relabel

end ImplicitAtlas.Full.EQ.MFChainOps
end
