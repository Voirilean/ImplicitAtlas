import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Impl.PhaseOne.Sections.Transversality.Result

open CategoryTheory CategoryTheory.Limits Bundle
open scoped Manifold ContDiff
noncomputable section
namespace ImplicitAtlas.PhaseOne

theorem verify_p02
    {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ}
    [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    (s : VFC.Sec n r E) (hc : IsCompact (VFC.zeros s))
    {m : ℕ} {k : Fin m → ℕ} (D : Thickening n r E k) (h : regularCover s D) :
    IsAtlas (sectionCharts s D) (sectionFootprints s D) ((n : ℤ) - r) :=
  atlasOfRegularCover s hc D h

end ImplicitAtlas.PhaseOne
end
