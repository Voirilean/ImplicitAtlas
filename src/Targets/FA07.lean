import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.FA.FlowIndex
import ImplicitAtlas.Specs.Full.FA.NovikovNerve

noncomputable section
namespace ImplicitAtlas.Full.FA

example {R T : Type} [Zero R] (gr : T → ℤ) (a : T → ℝ) (c : T → R) :
    c ∈ novikovSeries gr a ↔ {n : ℤ | ∃ t, c t ≠ 0 ∧ gr t = n}.Finite ∧
      ∀ M : ℝ, {t | c t ≠ 0 ∧ a t < M}.Finite := Iff.rfl
example {A C : Type} [AddCommGroup C] {B : ℕ → Type} (n : ℕ)
    (left : ∀ k, A → B k) (right : ∀ k, B k → C) (face : ℕ → A → C) :
    dgCompatibility n left right face ↔
    ∀ x : A, (∑ k ∈ Finset.range (n+1), (-1 : ℤ)^k • right k (left k x)) =
      ∑ k ∈ Finset.Ico 1 n, (-1 : ℤ)^k • face k x := Iff.rfl

end ImplicitAtlas.Full.FA
end
