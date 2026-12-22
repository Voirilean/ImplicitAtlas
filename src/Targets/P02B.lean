import ImplicitAtlas.Specs.SectionCompatibility
import ImplicitAtlas.Impl.PhaseOne.Sections.Transversality.ChartChange.Main

open Bundle
open scoped Manifold ContDiff
noncomputable section
namespace ImplicitAtlas.PhaseOne

variable {B : Type} [TopologicalSpace B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
  {ι : Type} {k : ι → ℕ} (s : VFC.Sec n r E) (D : Thickening n r E k)

theorem verify_p02b (I : Finset ι) (p : ↥(thickSpace s D I)) (x₀ : B)
    (hc : p.val.1 ∈ (chartAt (VFC.Rn n) x₀).source)
    (he : p.val.1 ∈ (trivializationAt (VFC.Rn r) E x₀).baseSet) :
    Function.Surjective (thickVertical s D I p.val) ↔
      Function.Surjective
        (fderiv ℝ (thickLocal s D I x₀) (chartAt (VFC.Rn n) x₀ p.val.1, p.val.2)) :=
  thickVertical_surjective_iff s D I p x₀ hc he

end ImplicitAtlas.PhaseOne
end
