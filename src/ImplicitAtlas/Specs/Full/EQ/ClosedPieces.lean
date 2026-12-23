import Mathlib

/-!
Pardon §8.7, (8.7.36)–(8.7.43) (pp. 92–93): closed partitions into two pieces,
product and face compatibility rules, the split thickening `Vᶜ ⊕ Uᶜ`, and
degenerate-simplex emptiness for Theorem 8.7.13.
-/

namespace ImplicitAtlas.Full.EQ

/-- Pardon §8.7, (8.7.36) (p. 92): a decomposition `X = X₀ ⊔ X₁` of a topological space
into two disjoint closed pieces, encoded by a `Bool`-valued indicator `side : X → Bool`
where `side x = false` denotes the first piece `X₀` and `side x = true` denotes the
second piece `X₁`. -/
structure ClosedPieces (X : Type) [TopologicalSpace X] where
  /-- Indicator of the closed partition: `false` for `X₀`, `true` for `X₁`. -/
  side : X → Bool
  /-- Closedness of the first piece `X₀ = {x | side x = false}` in (8.7.36). -/
  closed_zero : IsClosed {x | side x = false}
  /-- Closedness of the second piece `X₁ = {x | side x = true}` in (8.7.36). -/
  closed_one : IsClosed {x | side x = true}

/-- Pardon §8.7, (8.7.36) (p. 92): the first closed piece `X₀ = {x | p.side x = false}`. -/
def ClosedPieces.pieceZero {X : Type} [TopologicalSpace X] (p : ClosedPieces X) : Set X :=
  {x | p.side x = false}

/-- Pardon §8.7, (8.7.36) (p. 92): the second closed piece `X₁ = {x | p.side x = true}`. -/
def ClosedPieces.pieceOne {X : Type} [TopologicalSpace X] (p : ClosedPieces X) : Set X :=
  {x | p.side x = true}

/-- Pardon §8.7, (8.7.36) (p. 92): the two pieces `X₀` and `X₁` cover `X`. -/
theorem ClosedPieces.pieceZero_union_pieceOne {X : Type} [TopologicalSpace X]
    (p : ClosedPieces X) :
    {x | p.side x = false} ∪ {x | p.side x = true} = Set.univ := by
  ext x
  simp [Bool.eq_false_or_eq_true]

/-- Pardon §8.7, (8.7.36) (p. 92): the two pieces `X₀` and `X₁` are disjoint. -/
theorem ClosedPieces.pieceZero_disjoint_pieceOne {X : Type} [TopologicalSpace X]
    (p : ClosedPieces X) :
    Disjoint {x | p.side x = false} {x | p.side x = true} := by
  rw [Set.disjoint_left]
  intro x hx0 hx1
  simp only [Set.mem_setOf_eq] at hx0 hx1
  rw [hx0] at hx1
  exact Bool.false_ne_true hx1

/-- Pardon §8.7, (8.7.36) (p. 92): both pieces are closed and together cover `X`. -/
theorem ClosedPieces.closed_and_cover {X : Type} [TopologicalSpace X]
    (p : ClosedPieces X) :
    IsClosed {x | p.side x = false} ∧ IsClosed {x | p.side x = true} ∧
      {x | p.side x = false} ∪ {x | p.side x = true} = Set.univ :=
  ⟨p.closed_zero, p.closed_one, p.pieceZero_union_pieceOne⟩

/-- Pardon §8.7, (8.7.37)–(8.7.40) (p. 92): compatibility of a product map `f : X → Y → Z`
with closed partitions on `X`, `Y`, and `Z`. The map sends `X₀ × Y₀` into `Z₀` (8.7.37)
and sends `X₀ × Y₁`, `X₁ × Y₀`, and `X₁ × Y₁` into `Z₁` (8.7.38)–(8.7.40), which is
equivalently `r.side (f x y) = (p.side x || q.side y)`. -/
def productPieces {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (p : ClosedPieces X) (q : ClosedPieces Y) (r : ClosedPieces Z) (f : X → Y → Z) : Prop :=
  ∀ x y, r.side (f x y) = (p.side x || q.side y)

/-- Pardon §8.7, (8.7.41)–(8.7.42) (p. 92): compatibility of a face map `f : X → Y`
(source first) with closed partitions on `X` and `Y`, sending `X₀` into `Y₀` (8.7.41)
and `X₁` into `Y₁` (8.7.42). -/
def facePieces {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (p : ClosedPieces X) (q : ClosedPieces Y) (f : X → Y) : Prop :=
  ∀ x, q.side (f x) = p.side x

/-- Pardon §8.7, (8.7.43) (p. 93): the split thickening `(T \ V) ⊔ (T \ U)` associated to
closed subsets `U, V ⊆ T` (representing `X₀, X₁` inside a thickening `T`), encoded as
the disjoint union `(↥(Vᶜ)) ⊕ (↥(Uᶜ))` in `Type`. -/
def splitThickening {T : Type} (U V : Set T) : Type :=
  (↥(Vᶜ)) ⊕ (↥(Uᶜ))

/-- Pardon §8.7, p. 92 (Theorem 8.7.13 hypothesis on completely degenerate simplices):
for every `p ≠ q`, if `X(σ₀, p, q)₀ = ∅` at the vertex level `n = 0` (encoded as
`∀ x, s 0 p q x ≠ false`), then `X(σₙ, p, q)₀ = ∅` for all `n` (encoded as
`∀ n x, s n p q x ≠ false`). -/
def zeroDegeneracy {P : Type} (X : ℕ → P → P → Type) (s : ∀ n p q, X n p q → Bool) : Prop :=
  ∀ p q, p ≠ q → (∀ x, s 0 p q x ≠ false) → ∀ n x, s n p q x ≠ false

/-- Pardon §8.7, (8.7.37) (p. 92): under `productPieces`, a pair of points from `X₀ × Y₀`
maps into `Z₀`. -/
theorem productPieces_false_false {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {p : ClosedPieces X} {q : ClosedPieces Y} {r : ClosedPieces Z}
    {f : X → Y → Z} (h : productPieces p q r f) {x : X} {y : Y}
    (hx : p.side x = false) (hy : q.side y = false) :
    r.side (f x y) = false := by
  simp [h x y, hx, hy]

/-- Pardon §8.7, (8.7.38) (p. 92): under `productPieces`, `X₀ × Y₁` maps into `Z₁`. -/
theorem productPieces_false_true {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {p : ClosedPieces X} {q : ClosedPieces Y} {r : ClosedPieces Z}
    {f : X → Y → Z} (h : productPieces p q r f) {x : X} {y : Y}
    (hx : p.side x = false) (hy : q.side y = true) :
    r.side (f x y) = true := by
  simp [h x y, hx, hy]

/-- Pardon §8.7, (8.7.39) (p. 92): under `productPieces`, `X₁ × Y₀` maps into `Z₁`. -/
theorem productPieces_true_false {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {p : ClosedPieces X} {q : ClosedPieces Y} {r : ClosedPieces Z}
    {f : X → Y → Z} (h : productPieces p q r f) {x : X} {y : Y}
    (hx : p.side x = true) (hy : q.side y = false) :
    r.side (f x y) = true := by
  simp [h x y, hx, hy]

/-- Pardon §8.7, (8.7.40) (p. 92): under `productPieces`, `X₁ × Y₁` maps into `Z₁`. -/
theorem productPieces_true_true {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {p : ClosedPieces X} {q : ClosedPieces Y} {r : ClosedPieces Z}
    {f : X → Y → Z} (h : productPieces p q r f) {x : X} {y : Y}
    (hx : p.side x = true) (hy : q.side y = true) :
    r.side (f x y) = true := by
  simp [h x y, hx, hy]

/-- Converse and characterization of Pardon §8.7, (8.7.37) (p. 92): `f x y ∈ Z₀` if and only
if `x ∈ X₀` and `y ∈ Y₀`. -/
theorem productPieces_eq_false_iff {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {p : ClosedPieces X} {q : ClosedPieces Y} {r : ClosedPieces Z}
    {f : X → Y → Z} (h : productPieces p q r f) (x : X) (y : Y) :
    r.side (f x y) = false ↔ p.side x = false ∧ q.side y = false := by
  rw [h x y, Bool.or_eq_false_iff]

/-- Characterization of Pardon §8.7, (8.7.38)–(8.7.40) (p. 92): `f x y ∈ Z₁` if and only if
`x ∈ X₁` or `y ∈ Y₁`. -/
theorem productPieces_eq_true_iff {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {p : ClosedPieces X} {q : ClosedPieces Y} {r : ClosedPieces Z}
    {f : X → Y → Z} (h : productPieces p q r f) (x : X) (y : Y) :
    r.side (f x y) = true ↔ p.side x = true ∨ q.side y = true := by
  rw [h x y, Bool.or_eq_true]

/-- Pardon §8.7, (8.7.41) (p. 92): under `facePieces`, `X₀` maps into `Y₀`. -/
theorem facePieces_false {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {p : ClosedPieces X} {q : ClosedPieces Y} {f : X → Y}
    (h : facePieces p q f) {x : X} (hx : p.side x = false) :
    q.side (f x) = false := by
  rw [h x, hx]

/-- Pardon §8.7, (8.7.42) (p. 92): under `facePieces`, `X₁` maps into `Y₁`. -/
theorem facePieces_true {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {p : ClosedPieces X} {q : ClosedPieces Y} {f : X → Y}
    (h : facePieces p q f) {x : X} (hx : p.side x = true) :
    q.side (f x) = true := by
  rw [h x, hx]

/-- Characterization of Pardon §8.7, (8.7.41)–(8.7.42) (p. 92) on the first piece. -/
theorem facePieces_eq_false_iff {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {p : ClosedPieces X} {q : ClosedPieces Y} {f : X → Y}
    (h : facePieces p q f) (x : X) :
    q.side (f x) = false ↔ p.side x = false := by
  rw [h x]

/-- Characterization of Pardon §8.7, (8.7.41)–(8.7.42) (p. 92) on the second piece. -/
theorem facePieces_eq_true_iff {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {p : ClosedPieces X} {q : ClosedPieces Y} {f : X → Y}
    (h : facePieces p q f) (x : X) :
    q.side (f x) = true ↔ p.side x = true := by
  rw [h x]

/-- Pardon §8.7, p. 92: equivalent `Bool` reformulation of `zeroDegeneracy` stating that
if `X(σ₀, p, q)₀ = ∅` (so every point has `side = true`), then every point of `X(σₙ, p, q)`
also has `side = true`. -/
theorem zeroDegeneracy_eq_true {P : Type} {X : ℕ → P → P → Type}
    {s : ∀ n p q, X n p q → Bool} (h : zeroDegeneracy X s)
    {p q : P} (hpq : p ≠ q) (h0 : ∀ x, s 0 p q x = true) (n : ℕ) (x : X n p q) :
    s n p q x = true := by
  have hne : s n p q x ≠ false := h p q hpq (fun y => by simp [h0 y]) n x
  cases hs : s n p q x with
  | false => exact False.elim (hne hs)
  | true => rfl

end ImplicitAtlas.Full.EQ
