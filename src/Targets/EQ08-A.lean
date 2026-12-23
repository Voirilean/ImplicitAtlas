import Mathlib
import ImplicitAtlas.Specs.Full.EQ.ClosedPieces

open ImplicitAtlas.Full.EQ

example {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (p : ClosedPieces X) (q : ClosedPieces Y) (r : ClosedPieces Z) (f : X → Y → Z) :
    productPieces p q r f ↔ ∀ x y, r.side (f x y) = (p.side x || q.side y) := Iff.rfl

example {T : Type} (U V : Set T) :
    splitThickening (T := T) U V = ((↥(Vᶜ)) ⊕ (↥(Uᶜ))) := rfl

example {P : Type} (X : ℕ → P → P → Type) (s : ∀ n p q, X n p q → Bool) :
    zeroDegeneracy X s ↔
      ∀ p q, p ≠ q → (∀ x, s 0 p q x ≠ false) → ∀ n x, s n p q x ≠ false := Iff.rfl

example {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (p : ClosedPieces X) (q : ClosedPieces Y) (f : X → Y) :
    facePieces p q f ↔ ∀ x, q.side (f x) = p.side x := Iff.rfl

/-- (8.7.37): the product map sends `X₀ × Y₀` into `Z₀`. -/
example {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (p : ClosedPieces X) (q : ClosedPieces Y) (r : ClosedPieces Z) (f : X → Y → Z)
    (h : productPieces p q r f) (x : X) (y : Y) (hx : p.side x = false) (hy : q.side y = false) :
    r.side (f x y) = false := by
  simp [h x y, hx, hy]

/-- (8.7.38)–(8.7.40): every other combination is sent into `Z₁`. -/
example {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (p : ClosedPieces X) (q : ClosedPieces Y) (r : ClosedPieces Z) (f : X → Y → Z)
    (h : productPieces p q r f) (x : X) (y : Y) (hx : p.side x = false) (hy : q.side y = true) :
    r.side (f x y) = true := by
  simp [h x y, hx, hy]

/-- Converse to (8.7.37): a point of `Z₀` only arises from `X₀ × Y₀`. -/
example {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (p : ClosedPieces X) (q : ClosedPieces Y) (r : ClosedPieces Z) (f : X → Y → Z)
    (h : productPieces p q r f) (x : X) (y : Y) (hr : r.side (f x y) = false) :
    p.side x = false ∧ q.side y = false := by
  rw [h x y] at hr
  exact Bool.or_eq_false_iff.mp hr

/-- (8.7.36): the two pieces are closed and cover the space. -/
example {X : Type} [TopologicalSpace X] (p : ClosedPieces X) :
    IsClosed {x | p.side x = false} ∧ IsClosed {x | p.side x = true} ∧
      {x | p.side x = false} ∪ {x | p.side x = true} = Set.univ := by
  refine ⟨p.closed_zero, p.closed_one, ?_⟩
  ext x
  simp [Bool.eq_false_or_eq_true]
