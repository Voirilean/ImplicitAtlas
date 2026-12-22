import ImplicitAtlas.Specs.SectionThickening

open Bundle
open scoped Manifold ContDiff
noncomputable section
namespace ImplicitAtlas

variable {B : Type} [TopologicalSpace B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
  {ι : Type} {k : ι → ℕ}


variable (s : VFC.Sec n r E) (D : Thickening n r E k)

theorem verify_d02_open (a : ι) : IsOpen (D.V a) := D.isOpen_V a

theorem verify_d02_smooth (a : ι) :
    ContMDiffOn (𝓘(ℝ, VFC.Rn n).prod 𝓘(ℝ, VFC.Rn (k a)))
      (𝓘(ℝ, VFC.Rn n).prod 𝓘(ℝ, VFC.Rn r)) ∞
      (fun p : B × VFC.Rn (k a) => TotalSpace.mk' (VFC.Rn r) p.1 (D.L a p.1 p.2))
      {p | p.1 ∈ D.V a} := D.smooth a

theorem verify_d02_eq (I : Finset ι) (x : B) (e : Obs k I) :
    thickEq s D I x e = s x + ∑ a : ↥I, (D.L a.val x : VFC.Rn (k a.val) →ₗ[ℝ] E x) (e a) := rfl

theorem verify_d02_space (I : Finset ι) (p : B × Obs k I) :
    p ∈ thickSpace s D I ↔ (∀ a ∈ I, p.1 ∈ D.V a) ∧ thickEq s D I p.1 p.2 = 0 := Iff.rfl

theorem verify_d02_footprint (I J : Finset ι) (p : ↥(thickSpace s D I)) :
    p ∈ thickOpen s D I J ↔ ∀ a ∈ J, p.val.1 ∈ D.V a := Iff.rfl

theorem verify_d02_empty (x : B) :
    (x, (0 : Obs k ∅)) ∈ thickSpace s D ∅ ↔ x ∈ VFC.zeros s := thick_empty s D x

end ImplicitAtlas
end
