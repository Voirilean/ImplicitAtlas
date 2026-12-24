import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.AT.HamiltonEquation
import ImplicitAtlas.Specs.Full.HF.FloerCalculation
import ImplicitAtlas.Specs.Full.AT.ArnoldStatement

noncomputable section
namespace ImplicitAtlas.Full.AT

open scoped Manifold ContDiff
example : arnoldTheorem ↔
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
      [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
      (sympForm : LocalTwoForm E M) (H : ℝ → M → ℝ),
        symplecticInCharts E sympForm → periodicHamiltonian E H →
          (∃! flow : ℝ → M → M, solvesHamilton E sympForm H flow) ∧
          ∀ flow : ℝ → M → M, solvesHamilton E sympForm H flow →
            ImplicitAtlas.Full.HF.contractibleOrbitBound E flow := Iff.rfl

end ImplicitAtlas.Full.AT
end
