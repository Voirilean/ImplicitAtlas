import ImplicitAtlas.Specs.SectionCompatibility
import ImplicitAtlas.Impl.PhaseOne.Sections.Transversality.OpenRegular.Main

/-!
# The regular loci of the section atlas are open

Pardon, *Implicit atlases and intrinsic virtual fundamental classes*, arXiv:1309.2370,
Definition 3.1.1 (viii) (openness axiom: `X_I^reg ⊆ X_I` is open) and Definition 5.3.1,
equation (5.3.2).

The regular locus `(sectionCharts s D).reg I` is by definition `thickRegular s D I`, the set
of points of the thickening at which the joint derivative of the thickened equation is onto.
Its openness is `ImplicitAtlas.PhaseOne.isOpen_thickRegular`.
-/

open Bundle
open scoped Manifold ContDiff

namespace ImplicitAtlas.Impl.Full.XP.TerminalAtlas.SectionRegularOpen

/-- The regular loci of the chart data of the thickenings of a section are open. -/
theorem reg_open {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ}
    [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    (s : VFC.Sec n r E) (ι : Type) (k : ι → ℕ) (D : ImplicitAtlas.Thickening n r E k)
    (I : Finset ι) : IsOpen ((ImplicitAtlas.sectionCharts s D).reg I) :=
  ImplicitAtlas.PhaseOne.isOpen_thickRegular s D I

end ImplicitAtlas.Impl.Full.XP.TerminalAtlas.SectionRegularOpen
