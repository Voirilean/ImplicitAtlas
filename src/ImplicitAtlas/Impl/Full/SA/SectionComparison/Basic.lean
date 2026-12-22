import ImplicitAtlas.Specs.Full.SA.SectionComparison
import ImplicitAtlas.Impl.Full.SA.SteenrodAndComparisonStatement.Basic

/-!
# SA08 · Section comparison — the two SA08A conjuncts of the group summary, by name

The SA group SA01–SA08 is summed up by the transparent parameter-free proposition
`ImplicitAtlas.Full.SA.SteenrodAndComparison : Prop` (card SA08B).  This file proves nothing
new: it routes the two SA08A items that sit inside the seventh component
`NeighborhoodShadowSummary` — `SectionComparisonSummary` (Pardon §5.4.2 versus Prop. 5.3.4,
roadmap §7) and `KernelSignSummary` (the kernel-first sign convention of §5.3.1) — through the
mainline projections of `ImplicitAtlas.Impl.Full.SA.SteenrodAndComparisonStatement.Basic`, and
records the two readings of the locked target of this card that the terminal card needs: the
definitional unfolding of `SectionAgreement`, and its "exactly one realising perturbation class"
consequence.
-/

noncomputable section
namespace ImplicitAtlas.Full.SA.SectionComparison

open Bundle
open scoped Manifold ContDiff

/-- SA08A: the section comparison of Pardon §5.4.2 and Prop. 5.3.4 (roadmap §7) for every
admissible section atlas, projected out of the group summary through the mainline projection
`SteenrodAndComparison.sectionComparison` (`hs.2.2.2.2.2.2.1`). -/
theorem sectionComparisonOf (hs : SteenrodAndComparison) : SectionComparisonSummary :=
  ImplicitAtlas.Full.SA.SteenrodAndComparison.sectionComparison hs

/-- SA08A: the kernel-first sign convention `kernelSign` versus the canonical orientation of
§5.3.1, projected out of the group summary through the mainline projection
`SteenrodAndComparison.kernelSign` (`hs.2.2.2.2.2.2.2`). -/
theorem kernelSignOf (hs : SteenrodAndComparison) : KernelSignSummary :=
  ImplicitAtlas.Full.SA.SteenrodAndComparison.kernelSign hs

/-- The locked target of SA08: `SectionAgreement` unfolds definitionally.  The comparison class
`v` is a window shadow of the rational Steenrod class `z` of the zero locus, it realises the
virtual fundamental class, and it is the only local class that does so, with the same ambient
class as every realising class. -/
theorem sectionAgreement_iff {B : Type} [TopologicalSpace B] {n r : ℕ}
    [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    (oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, VFC.Rn n) x) (Fin n))
    (oE : ∀ x : B, Orientation ℝ (E x) (Fin r))
    (s : VFC.Sec n r E) (d : ℕ) (z : SteenrodH ℚ ↥(VFC.zeros s) (d : ℤ)) :
    SectionAgreement oB oE s d z ↔
      ∃ v : VFC.LocalClass d (VFC.zeros s), IsWindowShadow d (VFC.zeros s) z v ∧
        VFC.realizes oB oE s v ∧
        ∀ w : VFC.LocalClass d (VFC.zeros s), VFC.realizes oB oE s w →
          v = w ∧ VFC.ambient s v = VFC.ambient s w :=
    Iff.rfl

/-- Uniqueness of the realising perturbation class: under `SectionAgreement` the virtual
fundamental class of the section is realised by exactly one local perturbation class of degree
`d`, namely the comparison class. -/
theorem existsUnique_realizes_of_sectionAgreement {B : Type} [TopologicalSpace B] {n r : ℕ}
    [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    (oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, VFC.Rn n) x) (Fin n))
    (oE : ∀ x : B, Orientation ℝ (E x) (Fin r))
    (s : VFC.Sec n r E) (d : ℕ) (z : SteenrodH ℚ ↥(VFC.zeros s) (d : ℤ))
    (h : SectionAgreement oB oE s d z) :
    ∃! v : VFC.LocalClass d (VFC.zeros s), VFC.realizes oB oE s v := by
  obtain ⟨v, hv, hreal, hall⟩ := (sectionAgreement_iff oB oE s d z).mp h
  exact ⟨v, hreal, fun w hw => (hall w hw).1.symm⟩

end ImplicitAtlas.Full.SA.SectionComparison
end
