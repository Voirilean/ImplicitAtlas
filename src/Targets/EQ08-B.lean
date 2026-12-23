import Mathlib
import ImplicitAtlas.Specs.Full.EQ.MixedComplex

open ImplicitAtlas.Full.EQ

example {A B : Type} [Add A] (tr : B → A) (x : A × B) :
    mixedGysin tr x = x.1 + tr x.2 ∧ mixedZero x = x.1 := ⟨rfl, rfl⟩

/-- (8.7.53): on the first summand both maps are the identity. -/
example {A B : Type} [AddMonoid A] [Zero B] (tr : B → A) (hadd : ∀ y, tr y = 0) (a : A) :
    mixedGysin tr (a, 0) = a ∧ mixedZero (a, 0) = a := by
  refine ⟨?_, rfl⟩
  simp [mixedGysin, hadd]

/-- (8.7.53): `id ⊕ 0` is `id ⊕ π!` for `π! = 0`. -/
example {A B : Type} [AddMonoid A] (x : A × B) : mixedGysin (0 : B → A) x = mixedZero x :=
  mixedGysin_zero x
