import VirtualFundamentalClass.Specs.VirtualFundamentalClass
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.Perturbation.Prelim
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.Perturbation.Port.Orientation_TrackEnds
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.Perturbation.Port.Orientation_TrackInterior
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.Perturbation.Port.Orientation_TrackRelativeCycle
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.Perturbation.Port.Orientation_TrackBoundaryClasses

open VFC
/-!
# The collared track bounds (card `P07`)

McDuff–Wehrheim, arXiv:1508.01560, Prop. 8.1.13(ii) and (8.2.2)–(8.2.4) (p. 143, footnote 43).
For a collared family `P` from `s + p` to `s + q`, the zero set in the closed cylinder
`track s P` is compact with smooth interior charts and carries a rational relative chain `b`
which has the prescribed local class at every interior chart, and whose boundary is
`j₁₊ z₁ - j₀₊ z₀`, where `z₀`, `z₁` represent the given fundamental classes.

This is an assembly of the card DAG:
`compact_track_with_ends` (P07A), `track_interior_geometry` (P07B),
`track_relative_cycle` (P07C) and `track_boundary_classes` (P07D).
-/

open CategoryTheory TopCat Bundle AlgebraicTopology
open scoped Manifold ContDiff
noncomputable section
namespace XT3PertGen

theorem collared_track_bounds :
    ∀ {B : Type} [TopologicalSpace B] [T2Space B] 
    {n r : ℕ} [ChartedSpace (Rn n) B] [IsManifold 𝓘(ℝ, Rn n) ∞ B]
    {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (Rn r) E] [VectorBundle ℝ (Rn r) E]
    [ContMDiffVectorBundle ∞ (Rn r) E 𝓘(ℝ, Rn n)]
    (oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, Rn n) x) (Fin n))
    (oE : ∀ x : B, Orientation ℝ (E x) (Fin r)), orientedPair oB oE →
    ∀ s : Sec n r E, ∀ d : ℕ, d + r = n → IsCompact (zeros s) →
  (∀ (W : Windows (zeros s)) (p q : Sec n r E)
    (hp : localized s p W.val) (hq : localized s q W.val)
    (c₀ : HQ d ↥(zeros (s+p))) (c₁ : HQ d ↥(zeros (s+q))),
    fundamental oB oE (s+p) c₀ → fundamental oB oE (s+q) c₁ →
      ∀ P, Collared s p q W.val P → bounds oB oE s p q P c₀ c₁) := by
  intro B _ _ n r _ _ E _ _ _ _ _ _ _ oB oE ho s d hd hcs W p q hp hq c₀ c₁ hc₀ hc₁ P hP
  obtain ⟨hcpt, -⟩ := compact_track_with_ends oB oE ho s d hd hcs W p q hp hq c₀ c₁ hc₀ hc₁ P hP
  have hint := track_interior_geometry oB oE ho s d hd W p q hp hq c₀ c₁ hc₀ hc₁ P hP
  obtain ⟨j₀, j₁, z₀, z₁, b, hj₀, hj₁, hdb, hat⟩ :=
    track_relative_cycle oB oE ho s d hd hcs W p q hp hq c₀ c₁ hc₀ hc₁ P hP
  obtain ⟨hr₀, hr₁⟩ := track_boundary_classes oB oE ho s d hd W p q hp hq c₀ c₁ hc₀ hc₁ P hP
    hcpt hint j₀ j₁ z₀ z₁ b hj₀ hj₁ hdb hat
  exact ⟨hcpt, hint, j₀, j₁, z₀, z₁, b, hj₀, hj₁, hr₀, hr₁, hdb, hat⟩

end XT3PertGen
end
