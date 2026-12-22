import ImplicitAtlas.Specs.SectionFootprints

open Bundle
open scoped Manifold ContDiff
noncomputable section
namespace ImplicitAtlas
variable {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
  {ι : Type} {k : ι → ℕ}
  (s : VFC.Sec n r E) (D : Thickening n r E k)
variable [DecidableEq ι]

def verify_d10_psi : Footprints (sectionCharts s D) := sectionFootprints s D
theorem verify_d10_graph (I J : Finset ι) (h : I ⊆ J)
    (y : ↥(thickSpace s D J)) (x : ↥(thickSpace s D I)) :
    Foot (sectionCharts s D) (sectionFootprints s D) I J y x ↔
    y ∈ extraZero (sectionCharts s D) I J ∧ x.val.1 = y.val.1 ∧
    ∀ a : ↥I, x.val.2 a = y.val.2 ⟨a.val,h a.property⟩ :=
  sectionFoot_iff s D I J h y x

end ImplicitAtlas
end
