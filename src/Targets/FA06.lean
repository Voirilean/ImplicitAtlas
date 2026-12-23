import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.FA.AugmentedFlow
import ImplicitAtlas.Specs.Full.FA.CofibrantFlow
import ImplicitAtlas.Specs.Full.FA.Resolution

noncomputable section
namespace ImplicitAtlas.Full.FA

example {M : Type} [AddCommGroup M] {P : ℕ → Type}
    (n : ℕ) (g : ℤ) (products : ∀ k, P k →₀ M) (faces : ℕ → M) :
    systemBoundary n g products faces =
    (∑ k ∈ Finset.range (n+1), flowSign k g • ((products k).sum fun _ x => x)) -
    (∑ k ∈ Finset.Ico 1 n, flowSign k g • faces k) := rfl
example {T Z : SemiBase} (π : SemiMap T Z) : boundaryLifting π ↔
  ∀ (n : ℕ) (σ : Z.cell n) (b : LiftBoundary π σ), ∃ τ : T.cell n,
    π.app n τ = σ ∧ ∀ m h f hf, T.face τ f hf = b.part m h f hf := Iff.rfl

end ImplicitAtlas.Full.FA
end
