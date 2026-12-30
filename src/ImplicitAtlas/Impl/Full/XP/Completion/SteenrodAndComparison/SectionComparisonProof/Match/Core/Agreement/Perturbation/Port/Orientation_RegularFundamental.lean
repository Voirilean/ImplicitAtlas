import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.Perturbation.Prelim
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.Perturbation.Port.Geometry_RegularZeroCharts
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.Perturbation.Port.Orientation_ZeroChartSign
import VirtualFundamentalClass.Impl.Homology.SimplexOrientationSheet
import VirtualFundamentalClass.Impl.Homology.PunctureCongruence
import VirtualFundamentalClass.Impl.Homology.CompactOrientationTheorem
import VirtualFundamentalClass.Impl.Homology.RelativeRestrictions

open VFC
open CategoryTheory TopCat Bundle AlgebraicTopology
open scoped Manifold ContDiff
noncomputable section
namespace XT3PertGen

theorem regular_fundamental :
    ∀ {B : Type} [TopologicalSpace B] [T2Space B] 
    {n r : ℕ} [ChartedSpace (Rn n) B] [IsManifold 𝓘(ℝ, Rn n) ∞ B]
    {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (Rn r) E] [VectorBundle ℝ (Rn r) E]
    [ContMDiffVectorBundle ∞ (Rn r) E 𝓘(ℝ, Rn n)]
    (oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, Rn n) x) (Fin n))
    (oE : ∀ x : B, Orientation ℝ (E x) (Fin r)), orientedPair oB oE →
    ∀ s : Sec n r E, ∀ d : ℕ, d + r = n → IsCompact (zeros s) →
  (regular s → regularGeometry oB oE d s ∧
    ∃! c : HQ d ↥(zeros s), fundamental oB oE s c) := by
  intro B _ _ n r _ _ E _ _ _ _ _ _ _ oB oE ho s d hd hc hr
  have hg := regular_zero_charts oB oE ho s d hd hc hr
  letI : CompactSpace ↥(zeros s) := isCompact_iff_compactSpace.mp hc
  haveI : SecondCountableTopology ↥(zeros s) := secondCountable_compact_subset (n := n) hc
  refine ⟨hg, ?_⟩
  let F : ↥(zeros s) → (CQ ↥(zeros s)).X d → Prop := fun x z =>
    ∀ (φ : PartialHomeomorph (Rn d) ↥(zeros s)) (a : ℚ),
      zeroChart oB oE s x φ a → atPoint z x φ a
  have hcharts : ∀ x : ↥(zeros s), ∃ φ : PartialHomeomorph (Rn d) ↥(zeros s),
      0 ∈ φ.source ∧ φ 0 = x := by
    intro x
    obtain ⟨φ, a, hφ⟩ := hg.2 x
    exact ⟨φ, hφ.1, hφ.2.1⟩
  have hsection : germSection Set.univ F := by
    constructor
    · intro x _ z w hz
      constructor
      · intro hw
        obtain ⟨φ, a, hφ⟩ := hg.2 x
        exact (at_point_congruence d x φ a hφ.1 hφ.2.1 z w (hz φ a hφ)).mp (hw φ a hφ)
      · intro h φ a hφ
        exact (at_point_congruence d x φ a hφ.1 hφ.2.1 z w (hz φ a hφ)).mpr h
    · intro x _
      obtain ⟨φ, a, hφ⟩ := hg.2 x
      obtain ⟨U, hU, hxU, _, hs⟩ := zero_chart_sign_near oB oE ho s d hd hr x φ a hφ
      obtain ⟨V, z, hV, hxV, _, hcycle, hval⟩ :=
        simplex_orientation_sheet d x φ a hφ.1 hφ.2.1
      refine ⟨U ∩ V, z, hU.inter hV, ⟨hxU, hxV⟩,
        cycleOver_restrict_subset Set.inter_subset_right z hcycle, ?_⟩
      intro y _ hy ψ b hψ
      obtain ⟨L, hL, hdet, hb⟩ := hs y hy.1 ψ b hψ
      rw [hb]
      exact hval y hy.2 ψ L hψ.1 hψ.2.1 hL hdet
  obtain ⟨c, hc', hu⟩ := compact_orientation_class d hcharts F
    (fun x => hsection.1 x (Set.mem_univ x)) (by
      intro x
      obtain ⟨U, z, hU, hxU, hz, hv⟩ := hsection.2 x (Set.mem_univ x)
      exact ⟨U, z, hU, hxU, hz, fun y => hv y (Set.mem_univ y)⟩)
  exact ⟨c, ⟨hg, hc'⟩, fun e he => hu e he.2⟩

end XT3PertGen
end
