import ImplicitAtlas.Specs.SectionCompatibility
import ImplicitAtlas.Impl.PhaseOne.Sections.Transversality.OpenRegular.Main
import ImplicitAtlas.Impl.PhaseOne.Sections.Transversality.RegularLift.Main
import ImplicitAtlas.Impl.PhaseOne.Sections.Transversality.Projection.Main

/-!
# The thickenings of a section with a regular cover form an implicit atlas

Pardon, arXiv:1309.2370, Definition 5.3.1, equations (5.3.1)–(5.3.2) (p. 44), against
Definition 3.1.1 (i)–(x) (pp. 31–32), in the boundaryless model with trivial covering groups.

`atlasOfRegularCover s hc D h` assembles the four clauses of `IsAtlas` for the chart data
`sectionCharts s D` with the forgetful footprints `sectionFootprints s D`, of virtual dimension
`n - r`:

* compatibility (i)–(v): `sectionCompatible`, which needs no hypothesis on `s` or `D`;
* openness of the regular loci (vi): `isOpen_thickRegular` (P02C);
* a footprint lift of a regular point is regular (x), `thickRegular_of_foot` (P02E), and carries
  the local projection (ix), `projectionAt_of_foot` (P02G), also for `I = J`;
* the covering condition (x): `regularCover s D` is the covering condition for the atlas data by
  `sectionCover_iff`.

Only `regularCover s D` is assumed.  The hypothesis `hc : IsCompact (VFC.zeros s)` is not used by
the proof (it is carried so that the statement matches `SectionTheorem`, where compactness of the
zero set is the standing assumption); neither compactness of the base, regularity of all points,
nor orientability is assumed.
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

/-- A regular cover of the zero set by thickenings gives an implicit atlas of virtual dimension
`n - r`.  The compactness hypothesis is not needed by this implication. -/
theorem atlasOfRegularCover (s : VFC.Sec n r E) (_hc : IsCompact (VFC.zeros s))
    {m : ℕ} {k : Fin m → ℕ} (D : Thickening n r E k) (h : regularCover s D) :
    IsAtlas (sectionCharts s D) (sectionFootprints s D) ((n : ℤ) - r) :=
  ⟨sectionCompatible s D,
    fun I => isOpen_thickRegular s D I,
    fun I J y x hf hx =>
      ⟨thickRegular_of_foot s D I J y x hf hx, projectionAt_of_foot s D I J y x hf hx⟩,
    (sectionCover_iff s D).1 h⟩

end ImplicitAtlas.PhaseOne
end
