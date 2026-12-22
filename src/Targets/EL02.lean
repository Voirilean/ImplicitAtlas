import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.EL.WeakDerivatives
import ImplicitAtlas.Specs.Full.EL.SobolevBundle

noncomputable section
namespace ImplicitAtlas.Full.EL

example {W V I J : Type} [AddCommGroup W] [Module ℝ W]
    [AddCommGroup V] [Module ℝ V] (a b : I → W →ₗ[ℝ] V)
    (m : J → W →ₗ[ℝ] V) (T : J → Submodule ℝ V) (ξ : W) :
    ξ ∈ matchedSections a b m T ↔
      (∀ i, a i ξ = b i ξ) ∧ ∀ j, m j ξ ∈ T j := Iff.rfl
example (k l : ℕ) (p : ℝ) :
    evaluationOrder k l p ↔ 1 < p ∧ 2 < ((k : ℝ) - (l : ℝ)) * p := Iff.rfl

end ImplicitAtlas.Full.EL
end
