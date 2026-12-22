import ImplicitAtlas.Specs.SectionCompatibility

open CategoryTheory
noncomputable section
namespace ImplicitAtlas

open Bundle
open scoped Manifold ContDiff


variable {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
  {ι : Type} {k : ι → ℕ}
  (s : VFC.Sec n r E) (D : Thickening n r E k)
variable [DecidableEq ι]



theorem verify_d17_compat : Compatible (sectionCharts s D) (sectionFootprints s D) :=
  sectionCompatible s D

theorem verify_d17_cover : regularCover s D ↔
    ∀ x : (sectionCharts s D).space ∅, ∃ (I : Finset ι) (y : (sectionCharts s D).space I),
      y ∈ (sectionCharts s D).reg I ∧
        Foot (sectionCharts s D) (sectionFootprints s D) ∅ I y x :=
  sectionCover_iff s D

theorem verify_d17_bundle [CompactSpace ↥(VFC.zeros s)]
    (h : IsAtlas (sectionCharts s D) (sectionFootprints s D) ((n : ℤ) - r)) :
    sectionAtlas s D h =
      (⟨sectionCharts s D, sectionFootprints s D, sectionBase s D, h⟩ :
        Atlas ↥(VFC.zeros s) ι ((n : ℤ) - r)) := rfl

end ImplicitAtlas
end
