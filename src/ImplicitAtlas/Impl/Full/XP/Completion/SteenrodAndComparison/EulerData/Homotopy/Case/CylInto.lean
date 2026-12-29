import Mathlib
import ImplicitAtlas.Specs.Full.SA.CylinderOrientation

open TopologicalSpace Bundle
open scoped Manifold ContDiff
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case

section CylInto

variable {B : Type} [TopologicalSpace B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  (S : ContMDiffSection (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (VFC.Rn r) ∞
    (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))

/-- The projection of the cylinder zero set into a neighbourhood `U ⊆ B`. -/
def cylInto (U : Opens B) (hSU : ∀ q : ↥(famZeros S), q.val.1 ∈ U) : C(↥(famZeros S), U) :=
  ⟨fun q => ⟨q.val.1, hSU q⟩,
    (continuous_fst.comp continuous_subtype_val).subtype_mk _⟩

end CylInto

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case

end
