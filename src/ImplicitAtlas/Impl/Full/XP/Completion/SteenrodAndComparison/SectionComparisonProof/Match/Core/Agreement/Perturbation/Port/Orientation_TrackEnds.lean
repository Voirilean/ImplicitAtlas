import VirtualFundamentalClass.Specs.VirtualFundamentalClass
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.Perturbation.Prelim

open VFC
open Filter CategoryTheory TopCat Bundle AlgebraicTopology
open scoped Manifold ContDiff
noncomputable section
namespace XT3PertGen

theorem compact_track_with_ends :
    ∀ {B : Type} [TopologicalSpace B] [T2Space B] 
    {n r : ℕ} [ChartedSpace (Rn n) B] [IsManifold 𝓘(ℝ, Rn n) ∞ B]
    {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (Rn r) E] [VectorBundle ℝ (Rn r) E]
    [ContMDiffVectorBundle ∞ (Rn r) E 𝓘(ℝ, Rn n)]
    (oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, Rn n) x) (Fin n))
    (oE : ∀ x : B, Orientation ℝ (E x) (Fin r)), orientedPair oB oE →
    ∀ s : Sec n r E, ∀ d : ℕ, d + r = n → IsCompact (zeros s) →
  ∀ (W : Windows (zeros s)) (p q : Sec n r E)
    (hp : localized s p W.val) (hq : localized s q W.val)
    (c₀ : HQ d ↥(zeros (s+p))) (c₁ : HQ d ↥(zeros (s+q))),
    fundamental oB oE (s+p) c₀ → fundamental oB oE (s+q) c₁ →
      ∀ P, Collared s p q W.val P → IsCompact (track s P) ∧
  ∃ (j₀ : C(↥(zeros (s+p)), ↥(track s P))) (j₁ : C(↥(zeros (s+q)), ↥(track s P))),
    (∀ x, (j₀ x).val = (0, x.val)) ∧ (∀ x, (j₁ x).val = (1, x.val)) :=
  by
    intro B _ _ n r _ _ E _ _ _ _ _ _ _ oB oE _ s d _ hcs W p q _ _ c₀ c₁ _ _ P hP
    constructor
    · exact isCompact_track_of_collared hcs hP
    · obtain ⟨h₀, h₁⟩ := ends s p q W.val P hP
      have left : ∀ x : ↥(zeros (s+p)), ((0 : ℝ), x.val) ∈ track s P := by
        intro x
        refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
        change x.val ∈ zeros (s + P 0)
        rw [h₀]
        exact x.property
      have right : ∀ x : ↥(zeros (s+q)), ((1 : ℝ), x.val) ∈ track s P := by
        intro x
        refine ⟨⟨zero_le_one, le_rfl⟩, ?_⟩
        change x.val ∈ zeros (s + P 1)
        rw [h₁]
        exact x.property
      exact ⟨⟨fun x => ⟨(0, x.val), left x⟩,
          (continuous_const.prod_mk continuous_subtype_val).subtype_mk left⟩,
        ⟨fun x => ⟨(1, x.val), right x⟩,
          (continuous_const.prod_mk continuous_subtype_val).subtype_mk right⟩,
        fun _ => rfl, fun _ => rfl⟩

end XT3PertGen
end
