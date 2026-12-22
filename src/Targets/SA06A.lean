import Mathlib
import ImplicitAtlas.Specs.SectionCompatibility
import ImplicitAtlas.Specs.Full.GA.Atlas
import ImplicitAtlas.Specs.Full.SA.SectionAtlas

open Bundle
open scoped Manifold ContDiff
noncomputable section
namespace ImplicitAtlas.Full.SA

variable {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
  {ι : Type} [DecidableEq ι] {k : ι → ℕ}
  (s : VFC.Sec n r E) (D : Thickening n r E k)

example [CompactSpace ↥(VFC.zeros s)]
    (h : IsAtlas (sectionCharts s D) (sectionFootprints s D) ((n : ℤ) - r)) :
    sectionGAAtlas s D h = GA.ofTrivial (sectionAtlas s D h) := rfl

end ImplicitAtlas.Full.SA
end
