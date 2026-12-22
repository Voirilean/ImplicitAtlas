import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.AT.ClosedSymplecticForm
import ImplicitAtlas.Specs.Full.AT.HamiltonEquation

noncomputable section
namespace ImplicitAtlas.Full.AT

open scoped Manifold ContDiff
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]
example (H : ℝ → M → ℝ) : periodicHamiltonian E H ↔
    (∀ t : ℝ, ∀ x : M, H (t + 1) x = H t x) ∧
    ∀ (p : M) (t : ℝ), ∀ y ∈ (chartAt E p).target,
      ContDiffAt ℝ ∞ (fun z : ℝ × E => H z.1 ((chartAt E p).symm z.2)) (t, y) := Iff.rfl
example (sympForm : LocalTwoForm E M) (H : ℝ → M → ℝ) (flow : ℝ → M → M) :
    solvesHamilton E sympForm H flow ↔
    (∀ x : M, flow 0 x = x) ∧ Continuous (fun z : ℝ × M => flow z.1 z.2) ∧
    ∀ (t : ℝ) (x p : M), flow t x ∈ (chartAt E p).source →
      ∃ v : E, HasDerivAt (fun s : ℝ => chartAt E p (flow s x)) v t ∧
        ∀ w : E, sympForm p (chartAt E p (flow t x)) v w =
          -(fderiv ℝ (fun z : E => H t ((chartAt E p).symm z)) (chartAt E p (flow t x)) w) :=
  Iff.rfl

end ImplicitAtlas.Full.AT
end
