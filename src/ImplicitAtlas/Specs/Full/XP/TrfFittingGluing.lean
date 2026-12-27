import ImplicitAtlas.Specs.Full.XP.TrfFitting

open scoped Classical Manifold ContDiff Topology BigOperators

noncomputable section

namespace ImplicitAtlas.Specs.Full.XP.TrfFittingGluing

open ImplicitAtlas.Specs.Full.XP.TrfFitting

/-- The simplicial complex of all faces of the standard simplex on `U`. -/
def simplexComplex (U : Type) [Fintype U] : Finset (Finset U) :=
  Finset.univ.powerset

/-- The raw hypotheses of one chart-simplex gluing step (the antecedent of `GlueStep`). -/
structure GlueInput
    (B : Type) [TopologicalSpace B] [T2Space B] [SecondCountableTopology B] [CompactSpace B]
    (n : ℕ) [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    (V : Type) [Fintype V] (F : Finset (Finset V)) (g : (V → ℝ) → B) where
  good : Good B n F g
  C : Set B
  C_compact : IsCompact C
  C_sub : C ⊆ interior (g '' real F)
  e : PartialHomeomorph B (VFC.Rn n)
  e_mem : e ∈ atlas (VFC.Rn n) B
  r : Fin (n + 1) → VFC.Rn n
  r_ind : AffineIndependent ℝ r
  r_sub : lin r '' stdSimplex ℝ (Fin (n + 1)) ⊆ e.target
  p : V → VFC.Rn n
  F₁ : Finset (Finset V)
  F₁_complex : IsComplex F₁
  F₁_sub : F₁ ⊆ F
  F₁_affine : ∀ x ∈ real F₁, g x ∈ e.source ∧ e (g x) = lin p x
  F₁_capture : ∀ A ∈ F,
    (∃ x ∈ face A, g x ∈ e.source ∧
      e (g x) ∈ lin r '' stdSimplex ℝ (Fin (n + 1))) → A ∈ F₁
  D : Set B
  D_compact : IsCompact D
  D_sub : D ⊆ e.symm '' (lin r '' {w : Fin (n + 1) → ℝ | (∀ i, 0 < w i) ∧ ∑ i, w i = 1})

/-- Combinatorial data produced by `PLPushout` for gluing `F` (along `F₁`) to the standard
simplex complex on `Fin (n + 1)`. -/
structure PushoutData
    (W : Type) [Fintype W] {n : ℕ} {V : Type} [Fintype V]
    (F : Finset (Finset V)) (F₁ : Finset (Finset V)) (p : V → VFC.Rn n)
    (r : Fin (n + 1) → VFC.Rn n) where
  Ga : Finset (Finset W)
  Gb : Finset (Finset W)
  a : W → V → ℝ
  b : W → Fin (n + 1) → ℝ
  complex_a : IsComplex Ga
  complex_b : IsComplex Gb
  bij_a : Set.BijOn (lin a) (real Ga) (real F)
  bij_b : Set.BijOn (lin b) (real Gb) (real (simplexComplex (Fin (n + 1))))
  face_a : ∀ A ∈ Ga, ∃ A' ∈ F, ∀ w ∈ A, a w ∈ face A'
  face_b : ∀ A ∈ Gb, ∃ A' ∈ simplexComplex (Fin (n + 1)), ∀ w ∈ A, b w ∈ face A'
  glue : ∀ z ∈ real Ga, ∀ z' ∈ real Gb,
    (z = z' ↔ lin a z ∈ real F₁ ∧ lin p (lin a z) = lin r (lin b z'))

/-- The union complex of the two pushout complexes. -/
def gluedComplex
    {n : ℕ} {V W : Type} [Fintype V] [Fintype W]
    {F F₁ : Finset (Finset V)} {p : V → VFC.Rn n}
    {r : Fin (n + 1) → VFC.Rn n} (P : PushoutData W F F₁ p r) : Finset (Finset W) :=
  P.Ga ∪ P.Gb

/-- The piecewise affine glued map: `g ∘ lin a` on the chart side and
`e.symm ∘ lin r ∘ lin b` on the simplex side. -/
def gluedMap
    {B : Type} [TopologicalSpace B] {n : ℕ} [ChartedSpace (VFC.Rn n) B]
    {V W : Type} [Fintype V] [Fintype W]
    {F F₁ : Finset (Finset V)} {p : V → VFC.Rn n} {r : Fin (n + 1) → VFC.Rn n}
    (P : PushoutData W F F₁ p r) (g : (V → ℝ) → B)
    (e : PartialHomeomorph B (VFC.Rn n)) (z : W → ℝ) : B :=
  if z ∈ real P.Ga then g (lin P.a z) else e.symm (lin r (lin P.b z))

/-- Step 1: the simplex complex is a complex, `lin r` is injective on its realization, and
`PLPushout` yields the combinatorial pushout datum. -/
def PushoutStep : Prop :=
  PLPushout →
  ∀ (B : Type) [TopologicalSpace B] [T2Space B] [SecondCountableTopology B] [CompactSpace B]
    (n : ℕ) [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    (V : Type) [Fintype V] (F : Finset (Finset V)) (g : (V → ℝ) → B)
    (hi : GlueInput B n V F g),
    ∃ (W : Type) (_ : Fintype W),
      Nonempty (PushoutData W F hi.F₁ hi.p hi.r)

/-- Step 2: the glued map is injective on the union complex and is `C¹` on every face. -/
def InjSmoothStep : Prop :=
  ∀ (B : Type) [TopologicalSpace B] [T2Space B] [SecondCountableTopology B] [CompactSpace B]
    (n : ℕ) [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    (V : Type) [Fintype V] (F : Finset (Finset V)) (g : (V → ℝ) → B)
    (hi : GlueInput B n V F g)
    (W : Type) [Fintype W]
    (P : PushoutData W F hi.F₁ hi.p hi.r),
    Set.InjOn (gluedMap P g hi.e) (real (gluedComplex P)) ∧
    ∀ A ∈ gluedComplex P, ∃ Φ : (W → ℝ) → B, ∀ x ∈ face A,
      ContMDiffAt 𝓘(ℝ, W → ℝ) 𝓘(ℝ, VFC.Rn n) 1 Φ x ∧
        Φ x = gluedMap P g hi.e x

/-- Step 3: the glued map satisfies the local chart lower Lipschitz bound (`Good.lower`). -/
def LowerStep : Prop :=
  ∀ (B : Type) [TopologicalSpace B] [T2Space B] [SecondCountableTopology B] [CompactSpace B]
    (n : ℕ) [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    (V : Type) [Fintype V] (F : Finset (Finset V)) (g : (V → ℝ) → B)
    (hi : GlueInput B n V F g)
    (W : Type) [Fintype W]
    (P : PushoutData W F hi.F₁ hi.p hi.r),
    ∀ x ∈ real (gluedComplex P), ∀ e' ∈ atlas (VFC.Rn n) B,
      gluedMap P g hi.e x ∈ e'.source →
      ∃ c > (0 : ℝ), ∃ s > (0 : ℝ), ∀ y ∈ real (gluedComplex P),
        ∀ z ∈ real (gluedComplex P), dist y x < s → dist z x < s →
          gluedMap P g hi.e y ∈ e'.source ∧ gluedMap P g hi.e z ∈ e'.source ∧
          c * dist y z ≤ dist (e' (gluedMap P g hi.e y)) (e' (gluedMap P g hi.e z))

/-- Step 4: the compact sets `C` and `D` lie in the interior of the glued realization. -/
def CoverStep : Prop :=
  ∀ (B : Type) [TopologicalSpace B] [T2Space B] [SecondCountableTopology B] [CompactSpace B]
    (n : ℕ) [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    (V : Type) [Fintype V] (F : Finset (Finset V)) (g : (V → ℝ) → B)
    (hi : GlueInput B n V F g)
    (W : Type) [Fintype W]
    (P : PushoutData W F hi.F₁ hi.p hi.r),
    hi.C ∪ hi.D ⊆ interior (gluedMap P g hi.e '' real (gluedComplex P))

end ImplicitAtlas.Specs.Full.XP.TrfFittingGluing

end
