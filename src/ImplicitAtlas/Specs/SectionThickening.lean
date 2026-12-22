import ImplicitAtlas.Specs.ChartData
import VirtualFundamentalClass.Specs.RegularSection

/-!
# Thickenings of a smooth section

Pardon, Definition 5.3.1, equation (5.3.1), in the boundaryless model.
The family can be restricted to chosen indices. No covering or compactness
is needed to define its individual spaces.
-/

open Bundle
open scoped Manifold ContDiff
noncomputable section
namespace ImplicitAtlas

variable {B : Type} [TopologicalSpace B]

/-- Local bundle maps from finite dimensional obstruction spaces. Evaluation
is total for convenience, with joint smoothness required over the open only. -/
structure Thickening (n r : ℕ) [ChartedSpace (VFC.Rn n) B]
    [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    (E : B → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    {ι : Type} (k : ι → ℕ) where
  V : ι → Set B
  isOpen_V : ∀ a, IsOpen (V a)
  L : ∀ a x, VFC.Rn (k a) →ₗ[ℝ] E x
  smooth : ∀ a, ContMDiffOn (𝓘(ℝ, VFC.Rn n).prod 𝓘(ℝ, VFC.Rn (k a)))
      (𝓘(ℝ, VFC.Rn n).prod 𝓘(ℝ, VFC.Rn r)) ∞
      (fun p : B × VFC.Rn (k a) => TotalSpace.mk' (VFC.Rn r) p.1 (L a p.1 p.2))
      {p | p.1 ∈ V a}

variable {n r : ℕ} [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
  {ι : Type} {k : ι → ℕ} (s : VFC.Sec n r E) (D : Thickening n r E k)

/-- Left hand side of (5.3.1), valued in the original fibre at the base point. -/
def thickEq (I : Finset ι) (x : B) (e : Obs k I) : E x :=
  s x + ∑ a : ↥I, D.L a.val x (e a)

/-- Restrict to the common domain before imposing the section equation.
The Kuranishi coordinate of a point at index a is its second component at a. -/
def thickSpace (I : Finset ι) : Set (B × Obs k I) :=
  {p | (∀ a ∈ I, p.1 ∈ D.V a) ∧ thickEq s D I p.1 p.2 = 0}

/-- Footprint in the smaller space, used for inclusions I ⊆ J. -/
def thickOpen (I J : Finset ι) : Set ↥(thickSpace s D I) :=
  {p | ∀ a ∈ J, p.val.1 ∈ D.V a}

theorem isOpen_thickOpen (I J : Finset ι) : IsOpen (thickOpen s D I J) := by
  have h : IsOpen (⋂ a ∈ J, D.V a) :=
    isOpen_biInter_finset fun a _ => D.isOpen_V a
  simpa only [thickOpen, Set.preimage, Set.mem_iInter] using
    h.preimage (continuous_fst.comp (continuous_subtype_val (p := thickSpace s D I)))

@[simp] theorem thickEq_zero (I : Finset ι) (x : B) : thickEq s D I x 0 = s x := by
  simp [thickEq]

/-- With no obstruction parameters, membership is exactly vanishing of s. -/
theorem thick_empty (x : B) :
    (x, (0 : Obs k ∅)) ∈ thickSpace s D ∅ ↔ x ∈ VFC.zeros s := by
  simp [thickSpace, VFC.zeros]

end ImplicitAtlas
end
