import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.AN.NodeResolution
import ImplicitAtlas.Specs.Full.EL.FredholmDeterminant
import ImplicitAtlas.Specs.Full.AN.WeightedSobolev

noncomputable section
namespace ImplicitAtlas.Full.AN

example {I : Type} (k : ℕ) (δ : ℝ) (gap : I → ℝ) :
    admissibleWeight k δ gap ↔ 6 ≤ k ∧ 0 < δ ∧ δ < 1 ∧ ∀ i, δ < gap i := Iff.rfl
example {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (k : ℕ) (δ N S : ℝ) (s : Ω → ℝ) (jets : Ω → ℕ → ℝ) :
    weightedFinite μ k δ (fun x => neckDistance N S (s x)) jets ↔
      MeasureTheory.Integrable (fun x =>
        (∑ j ∈ Finset.range (k+1), (jets x j)^2) *
          Real.exp (2 * δ * min (s x - N) (6 * S - N - s x))) μ := Iff.rfl

end ImplicitAtlas.Full.AN
end
