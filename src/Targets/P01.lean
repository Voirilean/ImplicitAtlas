import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Impl.PhaseOne.Sections.FiniteCover.Result

open CategoryTheory CategoryTheory.Limits Bundle
open scoped Manifold ContDiff
noncomputable section
namespace ImplicitAtlas.PhaseOne

theorem verify_p01
    {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ}
    [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    (s : VFC.Sec n r E) (hc : IsCompact (VFC.zeros s)) :
    ∃ (m : ℕ) (k : Fin m → ℕ) (D : Thickening n r E k), regularCover s D :=
  finiteRegularCover s hc

end ImplicitAtlas.PhaseOne
end
