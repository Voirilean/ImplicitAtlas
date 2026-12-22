import ImplicitAtlas.Specs.SectionRegular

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


theorem verify_d03_vertical (I : Finset ι) (p : B × Obs k I) :
    thickVertical s D I p =
  fderiv ℝ (fun u : VFC.Rn n × Obs k I =>
    let y := (chartAt (VFC.Rn n) p.1).symm u.1
    (trivializationAt (VFC.Rn r) E p.1
      (TotalSpace.mk' (VFC.Rn r) y (thickEq s D I y u.2))).2)
    (chartAt (VFC.Rn n) p.1 p.1, p.2) := rfl

theorem verify_d03_regular (I : Finset ι) (p : ↥(thickSpace s D I)) :
    p ∈ thickRegular s D I ↔ Function.Surjective (thickVertical s D I p.val) := Iff.rfl

theorem verify_d03_cover :
    regularCover s D ↔ ∀ x ∈ VFC.zeros s,
      ∃ (I : Finset ι) (h : (x, (0 : Obs k I)) ∈ thickSpace s D I),
        (⟨(x, 0), h⟩ : ↥(thickSpace s D I)) ∈ thickRegular s D I := Iff.rfl

end ImplicitAtlas
end
