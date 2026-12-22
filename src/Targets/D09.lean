import ImplicitAtlas.Specs.SectionCharts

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

theorem verify_d09_dim : (sectionCharts s D).dim = k := rfl
theorem verify_d09_space (I : Finset ι) :
    (sectionCharts s D).space I = TopCat.of ↥(thickSpace s D I) := rfl
theorem verify_d09_coord (I : Finset ι) (a : ↥I) (x : ↥(thickSpace s D I)) :
    (sectionCharts s D).coord I a x = x.val.2 a := rfl
theorem verify_d09_open (I J : Finset ι) :
    (sectionCharts s D).footprint I J = thickOpen s D I J := rfl
theorem verify_d09_reg (I : Finset ι) :
    (sectionCharts s D).reg I = thickRegular s D I := rfl
theorem verify_d09_base (x : ↥(VFC.zeros s)) :
    (sectionBase s D x).val.1 = x.val := sectionBase_fst s D x
def verify_d09_homeo : ↥(VFC.zeros s) ≃ₜ (sectionCharts s D).space ∅ := sectionBase s D

end ImplicitAtlas
end
