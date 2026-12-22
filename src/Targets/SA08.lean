import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import VirtualFundamentalClass.Specs.VirtualFundamentalClass
import ImplicitAtlas.Specs.Full.SA.DerivedVirtualClass
import ImplicitAtlas.Specs.Full.SA.SectionEuler
import ImplicitAtlas.Specs.Full.SA.NeighborhoodShadow
import ImplicitAtlas.Specs.Full.SA.SectionComparison

noncomputable section
namespace ImplicitAtlas.Full.SA

open Bundle
open scoped Manifold ContDiff
example {B : Type} [TopologicalSpace B] {n r : ℕ}
    [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    (oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, VFC.Rn n) x) (Fin n))
    (oE : ∀ x : B, Orientation ℝ (E x) (Fin r))
    (s : VFC.Sec n r E) (d : ℕ) (z : SteenrodH ℚ ↥(VFC.zeros s) (d : ℤ)) :
    SectionAgreement oB oE s d z ↔
      ∃ v : VFC.LocalClass d (VFC.zeros s), IsWindowShadow d (VFC.zeros s) z v ∧
        VFC.realizes oB oE s v ∧
        ∀ w : VFC.LocalClass d (VFC.zeros s), VFC.realizes oB oE s w →
          v = w ∧ VFC.ambient s v = VFC.ambient s w := Iff.rfl

end ImplicitAtlas.Full.SA
end
