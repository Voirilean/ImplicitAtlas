import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.FA.BoundaryLifting

namespace ImplicitAtlas.Full.FA

example {T Z : SemiBase} (π : SemiMap T Z) : boundaryLifting π ↔ ∀ (n : ℕ) (σ : Z.cell n) (b : LiftBoundary π σ), ∃ τ : T.cell n, π.app n τ = σ ∧ ∀ m h f hf, T.face τ f hf = b.part m h f hf := Iff.rfl

end ImplicitAtlas.Full.FA