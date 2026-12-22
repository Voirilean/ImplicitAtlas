import ImplicitAtlas.Specs.SectionCompatibility
import ImplicitAtlas.Impl.PhaseOne.Sections.Transversality.LocalEq.Main

/-!
# Lifting of regular points along footprint maps

Pardon, arXiv:1309.2370, Definition 3.1.1 (x) and (5.3.2) (pp. 31–32, 44), in the boundaryless
model with trivial covering groups.

If `y` is related to `x` by the footprint map of `I ⊆ J` and `x` is a regular point of the
thickening for `I`, then `y` is a regular point of the thickening for `J`: the point `y` is `x` with
the added obstruction coordinates equal to zero, and the derivative of the larger equation along
the extension by zero is the derivative of the smaller one (`thickVertical_obsExtend`), so its
range contains the range of a surjection.
-/

open Bundle
open scoped Manifold ContDiff
noncomputable section
namespace ImplicitAtlas.PhaseOne

variable {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
  {ι : Type} {k : ι → ℕ} (s : VFC.Sec n r E) (D : Thickening n r E k)
variable [DecidableEq ι]

/-- A footprint lift of a regular point is regular. -/
theorem thickRegular_of_foot (I J : Finset ι) (y : ↥(thickSpace s D J))
    (x : ↥(thickSpace s D I))
    (hf : Foot (sectionCharts s D) (sectionFootprints s D) I J y x)
    (hx : x ∈ thickRegular s D I) : y ∈ thickRegular s D J := by
  obtain ⟨hIJ, -⟩ := id hf
  obtain ⟨hz, h1, h2⟩ := (sectionFoot_iff s D I J hIJ y x).1 hf
  have hres : obsRestrict hIJ y.val.2 = x.val.2 := funext fun a => (h2 a).symm
  have hy : y.val = (x.val.1, obsExtend I J x.val.2) := by
    refine Prod.ext h1.symm ?_
    show y.val.2 = obsExtend I J x.val.2
    rw [← hres]
    exact (obsExtend_obsRestrict hIJ y.val.2 fun a ha => hz a ha).symm
  have hV : ∀ a ∈ J, x.val.1 ∈ D.V a := fun a ha => h1 ▸ y.property.1 a ha
  have hxs : Function.Surjective (thickVertical s D I x.val) := hx
  show Function.Surjective (thickVertical s D J y.val)
  intro w
  obtain ⟨⟨v, w'⟩, hvw⟩ := hxs w
  refine ⟨(v, obsExtend I J w'), ?_⟩
  rw [hy, thickVertical_obsExtend s D I J hIJ x.val.1 hV x.val.2 v w']
  exact hvw

end ImplicitAtlas.PhaseOne
end
