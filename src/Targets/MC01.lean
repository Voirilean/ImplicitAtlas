import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.HF.ContinuationSimplex
import ImplicitAtlas.Specs.Full.MC.MorseSmale

noncomputable section
namespace ImplicitAtlas.Full.MC

example (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type} [TopologicalSpace M] [ChartedSpace E M] (f : M → ℝ) (p : M) :
    p ∈ criticalLocus E f ↔
    fderiv ℝ (fun v : E => f ((chartAt E p).symm v)) (chartAt E p p) = 0 := Iff.rfl
example {E : Type} [AddCommGroup E] [Module ℝ E] (U S : Submodule ℝ E) :
    transverseTangents U S ↔ U ⊔ S = ⊤ := Iff.rfl

end ImplicitAtlas.Full.MC
end
