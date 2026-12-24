import ImplicitAtlas.Impl.Full.FC.FloerVertex.Comparison
import ImplicitAtlas.Specs.Full.HF.FreeRankBound

/-! Pardon §10.7: the actual finite MF matrix and its integral singular-homology
comparison. No homology equivalence or square-zero law is assumed in liftData. -/
noncomputable section
open scoped Classical DirectSum TensorProduct
namespace ImplicitAtlas.Full.FC

abbrev totalIntegral (X : WT.ClosedTarget) :=
  ⨁ k : ℕ, ↥(((HA.singularFunctor ℤ).obj X.space).homology k)

variable (X : WT.ClosedTarget) (v : Vertex X)
variable [Fintype (orbits X v)] (l : liftData X v)

/-- Intersect the actual image with cycles, expressed inside the cycle submodule.
When the differential squares to zero this is the entire image. -/
def boundaries : Submodule (coeff X) (LinearMap.ker (differentialLinear X v l)) :=
  (LinearMap.range (differentialLinear X v l)).comap
    (LinearMap.ker (differentialLinear X v l)).subtype

/-- Actual kernel modulo boundaries. The square-zero requirement is a
separate conclusion of the Floer calculation, not an input to this type. -/
abbrev floerH :=
  (LinearMap.ker (differentialLinear X v l)) ⧸ boundaries X v l

/-- Pardon Theorem 10.7.1, without the expected canonicity of Remark 10.7.2.
The quantification includes existence of a regular vertex and a genuine
MF lift for every regular vertex, and the calculation for every lift. -/
def calculationTheorem : Prop :=
  ∀ X : WT.ClosedTarget, Nonempty (Vertex X) ∧ ∀ v : Vertex X,
    Nonempty (Fintype (orbits X v)) ∧ Nonempty (liftData X v) ∧
    ∀ [Fintype (orbits X v)] (l : liftData X v),
      (∀ c, differential X v l (differential X v l c) = 0) ∧
      Nonempty (floerH X v l ≃ₗ[coeff X] TensorProduct ℤ (coeff X) (totalIntegral X))

end ImplicitAtlas.Full.FC
end
