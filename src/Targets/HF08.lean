import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.HF.MorseLocalization
import ImplicitAtlas.Specs.Full.HF.FreeRankBound
import ImplicitAtlas.Specs.Full.HF.FloerCalculation

noncomputable section
namespace ImplicitAtlas.Full.HF

example (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type} [TopologicalSpace M] [ChartedSpace E M]
    (flow : ℝ → M → M) :
    timeOneRegular E flow ↔ ∀ x : M, flow 1 x = x → ∀ v : E,
      fderiv ℝ (fun y : E => chartAt E x (flow 1 ((chartAt E x).symm y))) (chartAt E x x) v = v →
      v = 0 := Iff.rfl
example (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type} [TopologicalSpace M] [ChartedSpace E M]
    (flow : ℝ → M → M) :
    contractibleOrbitBound E flow ↔
      timeOneRegular E flow →
      {x : M | flow 1 x = x}.Finite ∧
      (∑ k ∈ Finset.range (Module.finrank ℝ E + 1), Module.finrank ℚ (VFC.HQ k M)) ≤
        (contractibleFixed (flow 1) (fun x z => flow (Complex.arg z.val / (2 * Real.pi)) x)).ncard ∧
      (contractibleFixed (flow 1) (periodLoop flow)).ncard ≤ {x : M | flow 1 x = x}.ncard :=
  Iff.rfl
example (R : Type) [CommRing R] (F : Type) [AddCommGroup F] [Module R F]
    (H : Type) [AddCommGroup H] :
    floerModuleComparison R F H ↔ Nonempty (F ≃ₗ[R] TensorProduct ℤ R H) := Iff.rfl

end ImplicitAtlas.Full.HF
end
