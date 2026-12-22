import Mathlib
import ImplicitAtlas.Specs.Full.HF.CappedOrbits
import ImplicitAtlas.Specs.Full.HF.ContinuationFamilies

noncomputable section
namespace ImplicitAtlas.Full.HF
open scoped Manifold ContDiff

example {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
    [ChartedSpace E X] (M : GW.ClosedSymplectic E X) (n : ℕ) (H : HFamily M n) :
    IsHFamily M H ↔ (HFamilySmooth H ∧ ConstantNearVertices H ∧ RegularAtVertices M H) := Iff.rfl

example {n m : ℕ} {α : Type} (f : Fin (m + 1) → Fin (n + 1)) (F : (Fin n → ℝ) → α) (x : Fin m → ℝ) :
    pullback f F x = F (simplexMap f x) := rfl

example {n : ℕ} (x : Fin n → ℝ) (j : Fin n) :
    simplexMap (id : Fin (n + 1) → Fin (n + 1)) x j =
      ∑ r : Fin (n + 1), if n ≤ j.val + r.val then simplexBary x r else 0 := rfl

end ImplicitAtlas.Full.HF
end