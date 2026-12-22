import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.FA.FlowAtlas
import ImplicitAtlas.Specs.Full.FA.AugmentedFlow

noncomputable section
namespace ImplicitAtlas.Full.FA

variable {S : Type} [PartialOrder S] [OrderTop S] [DecidableEq S] {M : Type*}
example (codim : S → ℕ) (rel : ∀ s t : S, s ≤ t → ℤ → M)
    (s t : S) (h : s ≤ t) (q : ℤ) :
    augmentedRelative codim rel s t h q = rel s t h (q - (codim s : ℤ)) := rfl
example (codim : S → ℕ) (rel : ∀ s t : S, s ≤ t → ℤ → M) (bdry : ℤ → M)
    (s t : S) (h : s ≤ t) (q : ℤ) :
    augmentedBoundary codim rel bdry s t h q =
      if s = ⊤ ∧ t = ⊤ then bdry (q - 1) else rel s t h (q - (codim s : ℤ)) := rfl

end ImplicitAtlas.Full.FA
end
