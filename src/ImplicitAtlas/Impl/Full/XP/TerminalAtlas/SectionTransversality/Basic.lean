import ImplicitAtlas.Impl.PhaseOne.Sections.Transversality.RegularLift.Main
import ImplicitAtlas.Impl.PhaseOne.Sections.Transversality.Projection.Main

/-!
# Transversality axioms (vi) and (ix) for the section chart data

Pardon, arXiv:1309.2370, Definition 3.1.1 (vi), (ix) for the thickenings of
Definition 5.3.1, equations (5.3.1)–(5.3.2). A footprint lift of a regular point
is regular, and near it the larger thickening is a projection onto the added
obstruction coordinates.
-/

open Bundle
open scoped Manifold ContDiff

namespace ImplicitAtlas.Impl.Full.XP.TerminalAtlas.SectionTransversality

/-- Regularity and the local projection model pass along footprint maps. -/
theorem foot_regular_transfer_projection
    {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ}
    [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    (s : VFC.Sec n r E) (ι : Type) [DecidableEq ι] (k : ι → ℕ)
    (D : ImplicitAtlas.Thickening n r E k) (I J : Finset ι)
    (y : (ImplicitAtlas.sectionCharts s D).space J)
    (x : (ImplicitAtlas.sectionCharts s D).space I)
    (hf : ImplicitAtlas.Foot (ImplicitAtlas.sectionCharts s D)
      (ImplicitAtlas.sectionFootprints s D) I J y x)
    (hx : x ∈ (ImplicitAtlas.sectionCharts s D).reg I) :
    y ∈ (ImplicitAtlas.sectionCharts s D).reg J ∧
      ImplicitAtlas.ProjectionAt (ImplicitAtlas.sectionCharts s D) ((n : ℤ) - r) I J y :=
  ⟨ImplicitAtlas.PhaseOne.thickRegular_of_foot s D I J y x hf hx,
    ImplicitAtlas.PhaseOne.projectionAt_of_foot s D I J y x hf hx⟩

end ImplicitAtlas.Impl.Full.XP.TerminalAtlas.SectionTransversality
