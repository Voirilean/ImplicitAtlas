import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import Mathlib.Analysis.Convex.Combination

/-!
# Statements for the inductive fitting of chart simplices (Whitehead triangulation)

Shared statements of the four steps of `XT3_TRF_FIT_ASSEMBLY`: thick subdivisions, the piecewise
linear pushout, the secant linearization in one chart and the gluing of one chart simplex.
References: J. H. C. Whitehead, On C¹-complexes (1940); Munkres, Elementary Differential
Topology, §9–§10; Rourke–Sanderson, Introduction to PL Topology, Ch. 2.
-/

open scoped Classical Manifold ContDiff Topology BigOperators

noncomputable section

namespace ImplicitAtlas.Specs.Full.XP.TrfFitting

/-- The map determined by the values `p` of the vertices, in barycentric coordinates. -/
def lin {V E : Type} [Fintype V] [AddCommGroup E] [Module ℝ E] (p : V → E) (t : V → ℝ) : E :=
  ∑ v, t v • p v

/-- The closed geometric face spanned by the vertex set `A`. -/
def face {V : Type} [Fintype V] (A : Finset V) : Set (V → ℝ) :=
  {w | (∀ v, 0 ≤ w v) ∧ ∑ v, w v = 1 ∧ ∀ v, w v ≠ 0 → v ∈ A}

/-- The geometric realization of a family of vertex sets. -/
def real {V : Type} [Fintype V] (F : Finset (Finset V)) : Set (V → ℝ) :=
  ⋃ A ∈ F, face A

/-- Closure under subsets. -/
def IsComplex {V : Type} (F : Finset (Finset V)) : Prop :=
  ∀ A ∈ F, ∀ B ⊆ A, B ∈ F

/-- A triangulated piece of the manifold: `g` embeds the realization of `F`, is `C¹` on every
face and is locally bounded below in every chart. -/
structure Good (B : Type) [TopologicalSpace B] (n : ℕ) [ChartedSpace (VFC.Rn n) B]
    {V : Type} [Fintype V] (F : Finset (Finset V)) (g : (V → ℝ) → B) : Prop where
  complex : IsComplex F
  injOn : Set.InjOn g (real F)
  smooth : ∀ A ∈ F, ∃ Φ : (V → ℝ) → B, ∀ x ∈ face A,
    ContMDiffAt 𝓘(ℝ, V → ℝ) 𝓘(ℝ, VFC.Rn n) 1 Φ x ∧ Φ x = g x
  lower : ∀ x ∈ real F, ∀ e ∈ atlas (VFC.Rn n) B, g x ∈ e.source →
    ∃ c > (0 : ℝ), ∃ s > (0 : ℝ), ∀ y ∈ real F, ∀ z ∈ real F, dist y x < s → dist z x < s →
      g y ∈ e.source ∧ g z ∈ e.source ∧ c * dist y z ≤ dist (e (g y)) (e (g z))

/-- Every finite complex has arbitrarily fine subdivisions of uniformly bounded thickness:
interpolation of `η`-Lipschitz vertex data on a simplex is `κ η`-Lipschitz. -/
def ThickSubdivision : Prop :=
  ∀ (V : Type) [Fintype V] (F : Finset (Finset V)), IsComplex F →
    ∃ κ : ℝ, ∀ δ : ℝ, 0 < δ →
      ∃ (W : Type) (_ : Fintype W) (G : Finset (Finset W)) (q : W → V → ℝ),
        IsComplex G ∧
        Set.BijOn (lin q) (real G) (real F) ∧
        (∀ B ∈ G, ∃ A ∈ F, ∀ w ∈ B, q w ∈ face A) ∧
        (∀ B ∈ G, ∀ w ∈ B, ∀ w' ∈ B, dist (q w) (q w') ≤ δ) ∧
        (∀ B ∈ G, ∀ t ∈ face B, ∀ t' ∈ face B, ∀ (u : W → ℝ) (η : ℝ), 0 ≤ η →
          (∀ w ∈ B, ∀ w' ∈ B, |u w - u w'| ≤ η * dist (q w) (q w')) →
          |lin u t - lin u t'| ≤ κ * η * dist (lin q t) (lin q t'))

/-- Two finite complexes glued along a piecewise linear identification of subpolyhedra can be
triangulated compatibly. The identification is `x ~ y` for `x ∈ |F₁|`, `lin p x = lin r y`. -/
def PLPushout : Prop :=
  ∀ (n : ℕ) (V U : Type) [Fintype V] [Fintype U]
    (F F₁ : Finset (Finset V)) (p : V → VFC.Rn n) (H : Finset (Finset U)) (r : U → VFC.Rn n),
    IsComplex F → IsComplex F₁ → F₁ ⊆ F → IsComplex H →
    Set.InjOn (lin p) (real F₁) → Set.InjOn (lin r) (real H) →
    ∃ (W : Type) (_ : Fintype W) (Ga Gb : Finset (Finset W)) (a : W → V → ℝ) (b : W → U → ℝ),
      IsComplex Ga ∧ IsComplex Gb ∧
      Set.BijOn (lin a) (real Ga) (real F) ∧ Set.BijOn (lin b) (real Gb) (real H) ∧
      (∀ B ∈ Ga, ∃ A ∈ F, ∀ w ∈ B, a w ∈ face A) ∧
      (∀ B ∈ Gb, ∃ A ∈ H, ∀ w ∈ B, b w ∈ face A) ∧
      (∀ z ∈ real Ga, ∀ z' ∈ real Gb,
        (z = z' ↔ lin a z ∈ real F₁ ∧ lin p (lin a z) = lin r (lin b z')))

/-- Secant linearization in one chart: the embedding can be changed so that all faces meeting a
prescribed compact set of the chart are affine in chart coordinates, keeping a given compact set
covered. -/
def Linearize : Prop :=
  ∀ (B : Type) [TopologicalSpace B] [T2Space B] [SecondCountableTopology B] [CompactSpace B]
    (n : ℕ) [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    (V : Type) [Fintype V] (F : Finset (Finset V)) (g : (V → ℝ) → B), Good B n F g →
    ∀ C : Set B, IsCompact C → C ⊆ interior (g '' real F) →
    ∀ e ∈ atlas (VFC.Rn n) B, ∀ K : Set (VFC.Rn n), IsCompact K → K ⊆ e.target →
    ∃ (W : Type) (_ : Fintype W) (G : Finset (Finset W)) (g' : (W → ℝ) → B)
      (p : W → VFC.Rn n) (G₁ : Finset (Finset W)),
      Good B n G g' ∧ C ⊆ interior (g' '' real G) ∧ IsComplex G₁ ∧ G₁ ⊆ G ∧
      (∀ x ∈ real G₁, g' x ∈ e.source ∧ e (g' x) = lin p x) ∧
      (∀ A ∈ G, (∃ x ∈ face A, g' x ∈ e.source ∧ e (g' x) ∈ K) → A ∈ G₁)

/-- Gluing one chart simplex to a complex which is affine in chart coordinates near it. -/
def GlueStep : Prop :=
  ∀ (B : Type) [TopologicalSpace B] [T2Space B] [SecondCountableTopology B] [CompactSpace B]
    (n : ℕ) [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    (V : Type) [Fintype V] (F : Finset (Finset V)) (g : (V → ℝ) → B), Good B n F g →
    ∀ C : Set B, IsCompact C → C ⊆ interior (g '' real F) →
    ∀ e ∈ atlas (VFC.Rn n) B, ∀ r : Fin (n + 1) → VFC.Rn n, AffineIndependent ℝ r →
    lin r '' stdSimplex ℝ (Fin (n + 1)) ⊆ e.target →
    ∀ (p : V → VFC.Rn n) (F₁ : Finset (Finset V)), IsComplex F₁ → F₁ ⊆ F →
    (∀ x ∈ real F₁, g x ∈ e.source ∧ e (g x) = lin p x) →
    (∀ A ∈ F, (∃ x ∈ face A, g x ∈ e.source ∧
      e (g x) ∈ lin r '' stdSimplex ℝ (Fin (n + 1))) → A ∈ F₁) →
    ∀ D : Set B, IsCompact D →
    D ⊆ e.symm '' (lin r '' {w : Fin (n + 1) → ℝ | (∀ i, 0 < w i) ∧ ∑ i, w i = 1}) →
    ∃ (W : Type) (_ : Fintype W) (G : Finset (Finset W)) (g' : (W → ℝ) → B),
      Good B n G g' ∧ C ∪ D ⊆ interior (g' '' real G)

end ImplicitAtlas.Specs.Full.XP.TrfFitting

end
