import ImplicitAtlas.Specs.SectionCompatibility
import ImplicitAtlas.Impl.PhaseOne.Sections.Transversality.Projection.Main

open Bundle
open scoped Manifold ContDiff
noncomputable section
namespace ImplicitAtlas.PhaseOne

variable {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
  {ι : Type} {k : ι → ℕ} (s : VFC.Sec n r E) (D : Thickening n r E k)
variable [DecidableEq ι]

theorem verify_p02g (I J : Finset ι) (y : ↥(thickSpace s D J))
    (x : ↥(thickSpace s D I))
    (hf : Foot (sectionCharts s D) (sectionFootprints s D) I J y x)
    (hx : x ∈ thickRegular s D I) :
    ProjectionAt (sectionCharts s D) ((n : ℤ) - r) I J y :=
  projectionAt_of_foot s D I J y x hf hx

end ImplicitAtlas.PhaseOne
end
