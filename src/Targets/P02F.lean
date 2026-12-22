import ImplicitAtlas.Specs.SectionCompatibility
import ImplicitAtlas.Impl.PhaseOne.Sections.Transversality.ThickChart.Main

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

theorem verify_p02f (J : Finset ι) (x₀ : B) (y : ↥(thickSpace s D J))
    (hc : y.val.1 ∈ (chartAt (VFC.Rn n) x₀).source)
    (he : y.val.1 ∈ (trivializationAt (VFC.Rn r) E x₀).baseSet) :
    ∃ Φ : PartialHomeomorph ↥(thickSpace s D J)
        {z : VFC.Rn n × Obs k J // thickLocal s D J x₀ z = 0},
      y ∈ Φ.source ∧ ∀ p ∈ Φ.source,
        (Φ p).val = (chartAt (VFC.Rn n) x₀ p.val.1, p.val.2) :=
  thickChart_exists s D J x₀ y hc he

end ImplicitAtlas.PhaseOne
end
