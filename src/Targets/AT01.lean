import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.GW.TameGeometry
import ImplicitAtlas.Specs.Full.AT.ClosedSymplecticForm

noncomputable section
namespace ImplicitAtlas.Full.AT

open scoped Manifold ContDiff
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]
example (sympForm : LocalTwoForm E M) (p : M) (y : E) :
    formClosedAt E sympForm p y ↔ ∀ u v w : E,
      fderiv ℝ (fun z => sympForm p z v w) y u + fderiv ℝ (fun z => sympForm p z w u) y v +
      fderiv ℝ (fun z => sympForm p z u v) y w = 0 := Iff.rfl
example (sympForm : LocalTwoForm E M) : symplecticInCharts E sympForm ↔
    (∀ p : M, ∀ y ∈ (chartAt E p).target,
      ImplicitAtlas.Full.GW.symplecticFiber (sympForm p y) ∧
      (∀ u v : E, ContDiffAt ℝ ∞ (fun z => sympForm p z u v) y) ∧ formClosedAt E sympForm p y) ∧
    ∀ p q x : M, x ∈ (chartAt E p).source → x ∈ (chartAt E q).source →
      ∀ u v : E,
        let D := fderiv ℝ (fun z : E => chartAt E q ((chartAt E p).symm z)) (chartAt E p x)
        sympForm p (chartAt E p x) u v = sympForm q (chartAt E q x) (D u) (D v) := Iff.rfl

end ImplicitAtlas.Full.AT
end
