import ImplicitAtlas.Specs.CechAugmentationLimit
import ImplicitAtlas.Impl.PhaseOne.Comparison.Augmentation.Merged.Defs

open CategoryTheory
noncomputable section
namespace ImplicitAtlas.PhaseOne

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]

theorem verify_p03ba {n : ℕ} (D : CompactCover X (n + 2)) : (mergedCover D).Refines D (mergeFun n) :=
  mergedCover_refines D

theorem verify_p03ba_zero (F : KPresheaf X) {n : ℕ} (D : CompactCover X (n + 2)) (q : ℤ)
    (z : (cechTotal (mergedCover D) F).X q) : z ∈ coarseFil F D 0 q :=
  mem_coarseFil_zero z

theorem verify_p03ba_zero' (F : KPresheaf X) {n : ℕ} (D : CompactCover X (n + 2)) (q : ℤ)
    (z : (cechTotal D F).X q) : z ∈ fineFil F D 0 q :=
  mem_fineFil_zero z

example (n : ℕ) : mergeFun n 0 = 0 ∧ mergeFun n 1 = 0 := ⟨rfl, rfl⟩

end ImplicitAtlas.PhaseOne
end
