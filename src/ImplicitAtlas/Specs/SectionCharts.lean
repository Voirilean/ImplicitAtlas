import ImplicitAtlas.Specs.SectionRegular

/-!
# Chart data of the thickenings of a section

Pardon, arXiv:1309.2370, Definition 5.3.1, equations (5.3.1)–(5.3.2) (p. 44), as chart data
for Definition 3.1.1 (pp. 31–32), in the boundaryless model with trivial covering groups.

Packages `thickSpace` (card D02, the zero set of the thickened equation) together with the
coordinate projections to the obstruction parameters, the footprint opens `thickOpen` and the
regular loci `thickRegular` (card D03) as a `ChartData` (card D01).

## What is defined

* `sectionCharts s D : ChartData ι`:
  * dimension of the `a`-th obstruction space: `k a`;
  * the thickening for `I` is the subspace `thickSpace s D I ⊆ B × Obs k I`
    (Hausdorff, since `B` is);
  * the coordinate at `a ∈ I` is the `a`-component of the obstruction parameter;
  * the footprint of `I` in `J` is `thickOpen s D I J`;
  * the regular locus is `thickRegular s D I`.
* `sectionBase s D`: the homeomorphism `zeros s ≃ₜ thickSpace s D ∅`, `x ↦ (x, 0)`; its inverse
  is the first projection.  It holds for every `s`, including `zeros s = ∅`.

Not asserted: compatibility of footprints, regularity over any cover, projections (ix) or
compactness; none of them is needed to define the data.
-/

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

/-- The chart data of the thickenings of `s` by `D`. -/
def sectionCharts : ChartData ι where
  dim := k
  space I := TopCat.of ↥(thickSpace s D I)
  haus I := inferInstanceAs (T2Space ↥(thickSpace s D I))
  coord _ a x := x.val.2 a
  continuous_coord _ a :=
    (continuous_apply a).comp (continuous_snd.comp continuous_subtype_val)
  footprint I J := thickOpen s D I J
  isOpen_footprint I J _ := isOpen_thickOpen s D I J
  reg I := thickRegular s D I

/-- There is only one obstruction parameter over the empty index set. -/
theorem obs_empty_eq (e : Obs k (∅ : Finset ι)) : e = 0 := by
  funext a
  exact absurd a.property (Finset.not_mem_empty a.val)

omit [T2Space B] in
/-- A point of the thickening for `I = ∅` is determined by its base point. -/
theorem thickSpace_empty_mk (p : ↥(thickSpace s D ∅)) :
    ((p.val.1, (0 : Obs k ∅)) : B × Obs k ∅) = p.val :=
  Prod.ext rfl (obs_empty_eq p.val.2).symm

/-- The base space is homeomorphic to the thickening for the empty index set, by adding the
empty obstruction parameter; the inverse is the first projection. -/
def sectionBase : ↥(VFC.zeros s) ≃ₜ (sectionCharts s D).space ∅ where
  toFun x := ⟨(x.val, 0), (thick_empty s D x.val).2 x.property⟩
  invFun p := ⟨p.val.1, (thick_empty s D p.val.1).1 (by
    rw [thickSpace_empty_mk s D p]
    exact p.property)⟩
  left_inv x := Subtype.ext rfl
  right_inv p := Subtype.ext (thickSpace_empty_mk s D p)
  continuous_toFun :=
    Continuous.subtype_mk (Continuous.prod_mk continuous_subtype_val continuous_const) _
  continuous_invFun :=
    Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _

/-- The base point of `sectionBase x` is `x`. -/
theorem sectionBase_fst (x : ↥(VFC.zeros s)) : (sectionBase s D x).val.1 = x.val := rfl

end ImplicitAtlas
end
