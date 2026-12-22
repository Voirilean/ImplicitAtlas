import ImplicitAtlas.Specs.SectionFootprints

/-!
# Compatibility and regular covers of the thickenings of a section

Pardon, arXiv:1309.2370, Definition 5.3.1, equations (5.3.1)–(5.3.2) (p. 44), against
Definition 3.1.1, conditions (i)–(v) and (x) (pp. 31–32), in the boundaryless model with
trivial covering groups.

## What is proved

* `sectionCompatible s D : Compatible (sectionCharts s D) (sectionFootprints s D)`: the
  footprint maps (the obvious forgetful maps of `sectionFootprints`) satisfy all six conditions
  packaged in `Compatible`, with no hypothesis on `s` or `D`.  Each clause is read off from the
  graph description `sectionFoot_iff`: a point of the larger thickening is related to a point of
  the smaller one exactly when the added coordinates vanish, the base points agree and the
  retained coordinates agree.
* `sectionCover_iff`: the covering condition `regularCover s D`, stated for the zeros of `s`
  (D03), is equivalent to the covering condition (x) for the atlas data, that is, every point of
  the thickening over the empty index set is the image of a regular point under a footprint
  map.  Over `∅` the thickening is `zeros s` (`sectionBase`), and the lift to `I` of a point
  `(x, 0)` is the point `(x, 0)` itself.
* `sectionAtlas s D h`: given a *proof* `h` that the data `sectionCharts s D`,
  `sectionFootprints s D` form an atlas of virtual dimension `n - r`, together with the
  compactness of `zeros s`, the packaged `Atlas` whose base identification is `sectionBase`.

## What is not asserted

* The regular loci need not be everything, nor does any family of obstruction spaces
  automatically satisfy `regularCover`; neither is assumed.
* Openness of the regular loci, lifting of regular points along footprint maps, the local
  projections (ix) and the existence of a finite family with `regularCover` over a compact
  zero set are later tasks.  They enter `sectionAtlas` only through the hypothesis `h`,
  which is never constructed here; the atlas is not chosen otherwise.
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
variable [DecidableEq ι]

/-- The forgetful footprint maps of the thickenings of a section are compatible:
Def. 3.1.1 (i)–(v), as packaged in `Compatible`. -/
theorem sectionCompatible : Compatible (sectionCharts s D) (sectionFootprints s D) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the footprint map of `I ⊆ I` is the identity
    intro I x y
    rw [sectionFoot_iff s D I I (Finset.Subset.refl I) y x]
    constructor
    · rintro ⟨-, h1, h2⟩
      exact Subtype.ext (Prod.ext h1 (funext h2))
    · rintro rfl
      exact ⟨fun a ha => absurd a.property ha, rfl, fun a => rfl⟩
  · -- composition of footprint maps
    intro I J K hIJ hJK z x
    have hIK : I ⊆ K := hIJ.trans hJK
    rw [sectionFoot_iff s D I K hIK z x]
    constructor
    · rintro ⟨hz, h1, h2⟩
      have hzJ : ∀ a : ↥K, a.val ∉ J → z.val.2 a = 0 := fun a ha =>
        hz a (fun haI => ha (hIJ haI))
      refine ⟨⟨(z.val.1, obsRestrict hJK z.val.2),
        restrict_mem_thickSpace s D J K hJK z hzJ⟩, ?_, ?_⟩
      · exact (sectionFoot_iff s D J K hJK z _).2 ⟨hzJ, rfl, fun a => rfl⟩
      · exact (sectionFoot_iff s D I J hIJ _ x).2
          ⟨fun a ha => hz ⟨a.val, hJK a.property⟩ ha, h1, fun a => h2 a⟩
    · rintro ⟨y, hy1, hy2⟩
      obtain ⟨hz, h1, h2⟩ := (sectionFoot_iff s D J K hJK z y).1 hy1
      obtain ⟨hy, h3, h4⟩ := (sectionFoot_iff s D I J hIJ y x).1 hy2
      refine ⟨?_, h3.trans h1, ?_⟩
      · intro a ha
        by_cases haJ : a.val ∈ J
        · have h5 := hy ⟨a.val, haJ⟩ ha
          exact (h2 ⟨a.val, haJ⟩).symm.trans h5
        · exact hz a haJ
      · intro a
        rw [h4 a, h2 ⟨a.val, hIJ a.property⟩]
  · -- the footprint maps preserve the retained coordinates
    intro I J h y x hf a
    exact ((sectionFoot_iff s D I J h y x).1 hf).2.2 a
  · -- the footprint of `I` in `I` is everything
    intro I
    exact Set.eq_univ_of_forall fun p => p.property.1
  · -- intersection of footprints
    intro I J K _ _
    ext p
    constructor
    · rintro ⟨h1, h2⟩ a ha
      rcases Finset.mem_union.mp ha with ha | ha
      · exact h1 a ha
      · exact h2 a ha
    · intro h
      exact ⟨fun a ha => h a (Finset.mem_union_left K ha),
        fun a ha => h a (Finset.mem_union_right J ha)⟩
  · -- footprints are compatible with the footprint maps
    intro I J K _ y x hf
    obtain ⟨hIJ, -⟩ := id hf
    have hbase : x.val.1 = y.val.1 := ((sectionFoot_iff s D I J hIJ y x).1 hf).2.1
    show (∀ a ∈ K, x.val.1 ∈ D.V a) ↔ ∀ a ∈ K, y.val.1 ∈ D.V a
    rw [hbase]

/-- The covering condition `regularCover` on the zeros of `s` is the covering condition (x)
of Def. 3.1.1 for the thickenings: every point of the thickening over `∅` is the image under a
footprint map of a regular point of some thickening. -/
theorem sectionCover_iff : regularCover s D ↔
    ∀ x : (sectionCharts s D).space ∅, ∃ (I : Finset ι) (y : (sectionCharts s D).space I),
      y ∈ (sectionCharts s D).reg I ∧
        Foot (sectionCharts s D) (sectionFootprints s D) ∅ I y x := by
  constructor
  · intro hcov x
    have hmem : (x.val.1, (0 : Obs k ∅)) ∈ thickSpace s D ∅ := by
      rw [thickSpace_empty_mk s D x]
      exact x.property
    obtain ⟨I, h, hreg⟩ := hcov x.val.1 ((thick_empty s D x.val.1).1 hmem)
    refine ⟨I, ⟨(x.val.1, 0), h⟩, hreg, ?_⟩
    exact (sectionFoot_iff s D ∅ I (Finset.empty_subset I) _ x).2
      ⟨fun a _ => rfl, rfl, fun a => absurd a.property (Finset.not_mem_empty _)⟩
  · intro hall x hx
    have hmem : (x, (0 : Obs k ∅)) ∈ thickSpace s D ∅ := (thick_empty s D x).2 hx
    obtain ⟨I, y, hy, hf⟩ := hall ⟨(x, 0), hmem⟩
    obtain ⟨hz, h1, -⟩ :=
      (sectionFoot_iff s D ∅ I (Finset.empty_subset I) y ⟨(x, 0), hmem⟩).1 hf
    have hy0 : y.val.2 = 0 := funext fun a => hz a (Finset.not_mem_empty a.val)
    have hyv : y.val = (x, 0) := Prod.ext h1.symm hy0
    have hmemI : (x, (0 : Obs k I)) ∈ thickSpace s D I := by
      rw [← hyv]
      exact y.property
    refine ⟨I, hmemI, ?_⟩
    have hyeq : (⟨(x, 0), hmemI⟩ : ↥(thickSpace s D I)) = y := Subtype.ext hyv.symm
    rw [hyeq]
    exact hy

/-- The implicit atlas of the thickenings of `s`, assembled from a given proof `h` that the
data form an atlas of virtual dimension `n - r`.  The base identification is `sectionBase`.
Nothing is chosen here: the atlas is exactly the packaged data. -/
def sectionAtlas [CompactSpace ↥(VFC.zeros s)]
    (h : IsAtlas (sectionCharts s D) (sectionFootprints s D) ((n : ℤ) - r)) :
    Atlas ↥(VFC.zeros s) ι ((n : ℤ) - r) :=
  ⟨sectionCharts s D, sectionFootprints s D, sectionBase s D, h⟩

end ImplicitAtlas
end
