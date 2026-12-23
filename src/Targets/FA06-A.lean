import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.FA.FlowAtlas
import ImplicitAtlas.Specs.Full.FA.FlowCofibration
import ImplicitAtlas.Specs.Full.FA.AugmentedFlow
import ImplicitAtlas.Specs.Full.FA.ChainSystem

namespace ImplicitAtlas.Full.FA

example {M : Type} [AddCommGroup M] {P : ℕ → Type} (n : ℕ) (g : ℤ) (products : ∀ k, P k →₀ M) (faces : ℕ → M) : systemBoundary n g products faces = (∑ k ∈ Finset.range (n+1), flowSign k g • ((products k).sum fun _ x => x)) - (∑ k ∈ Finset.Ico 1 n, flowSign k g • faces k) := rfl

end ImplicitAtlas.Full.FA