import ImplicitAtlas.Specs.CechAugmentationLimit
import ImplicitAtlas.Impl.PhaseOne.Comparison.Augmentation.Merged.Defs
import ImplicitAtlas.Impl.PhaseOne.Comparison.Augmentation.Merged.FilStable

open CategoryTheory
noncomputable section
namespace ImplicitAtlas.PhaseOne

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]

theorem verify_p03bc_d (F : KPresheaf X) {n : ℕ} (D : CompactCover X (n + 2)) (k : ℕ) (q : ℤ)
    (z : (cechTotal (mergedCover D) F).X q) (hz : z ∈ coarseFil F D k q) :
    (cechTotal (mergedCover D) F).d q (q + 1) z ∈ coarseFil F D k (q + 1) :=
  cechD_mem_coarseFil F D k q z hz

theorem verify_p03bc_d' (F : KPresheaf X) {n : ℕ} (D : CompactCover X (n + 2)) (k : ℕ) (q : ℤ)
    (z : (cechTotal D F).X q) (hz : z ∈ fineFil F D k q) :
    (cechTotal D F).d q (q + 1) z ∈ fineFil F D k (q + 1) :=
  cechD_mem_fineFil F D k q z hz

theorem verify_p03bc_r (F : KPresheaf X) {n : ℕ} (D : CompactCover X (n + 2)) (k : ℕ) (q : ℤ)
    (z : (cechTotal (mergedCover D) F).X q) (hz : z ∈ coarseFil F D k q) :
    (cechRefine (mergedCover D) D (mergeFun n) (mergedCover_refines D) F).f q z ∈ fineFil F D k q :=
  refine_mem_fineFil F D k q z hz

theorem verify_p03bc_t (F : KPresheaf X) {n : ℕ} (D : CompactCover X (n + 2)) (k : ℕ)
    (hk : 2 * (n + 1) ≤ k) (q : ℤ) (z : (cechTotal (mergedCover D) F).X q)
    (hz : z ∈ coarseFil F D k q) : z = 0 :=
  coarseFil_eq_zero_of_top F D k hk q z hz

theorem verify_p03bc_t' (F : KPresheaf X) {n : ℕ} (D : CompactCover X (n + 2)) (k : ℕ)
    (hk : 2 * (n + 1) ≤ k) (q : ℤ) (z : (cechTotal D F).X q)
    (hz : z ∈ fineFil F D k q) : z = 0 :=
  fineFil_eq_zero_of_top F D k hk q z hz

end ImplicitAtlas.PhaseOne
end
