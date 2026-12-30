import VirtualFundamentalClass.Specs.VirtualFundamentalClass
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.Perturbation.Port.Orientation_TrackChartTransport
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.Perturbation.Port.Orientation_TrackKernelOrientation

open VFC
open CategoryTheory TopCat Bundle AlgebraicTopology
open scoped Manifold ContDiff
noncomputable section
namespace XT3PertGen

/-- Interior charts of the parameterized zero locus carry the time-first kernel sign. -/
theorem track_interior_geometry :
    ∀ {B : Type} [TopologicalSpace B] [T2Space B] 
    {n r : ℕ} [ChartedSpace (Rn n) B] [IsManifold 𝓘(ℝ, Rn n) ∞ B]
    {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (Rn r) E] [VectorBundle ℝ (Rn r) E]
    [ContMDiffVectorBundle ∞ (Rn r) E 𝓘(ℝ, Rn n)]
    (oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, Rn n) x) (Fin n))
    (oE : ∀ x : B, Orientation ℝ (E x) (Fin r)), orientedPair oB oE →
    ∀ s : Sec n r E, ∀ d : ℕ, d + r = n →
  ∀ (W : Windows (zeros s)) (p q : Sec n r E)
    (_hp : localized s p W.val) (_hq : localized s q W.val)
    (c₀ : HQ d ↥(zeros (s+p))) (c₁ : HQ d ↥(zeros (s+q))),
    fundamental oB oE (s+p) c₀ → fundamental oB oE (s+q) c₁ →
      ∀ P, Collared s p q W.val P → (∀ x : ↥(track s P), x.val.1 ∈ Set.Ioo (0 : ℝ) 1 →
    ∃ (φ : PartialHomeomorph (Rn (d+1)) ↥(track s P)) (a : ℚ),
      trackChart oB oE s P x φ a) := by
  intro B _ _ n r _ _ E _ _ _ _ _ _ _ oB oE ho s d hd W p q hp hq c₀ c₁ h₀ h₁ P hP x hx
  obtain ⟨φ, hz, hφ, hs, hi, hr⟩ :=
    track_chart_transport oB oE ho s d hd W p q hp hq c₀ c₁ h₀ h₁ P hP x hx
  obtain ⟨o, a, ht, ha⟩ :=
    track_kernel_orientation oB oE ho s d hd W p q hp hq c₀ c₁ h₀ h₁ P hP x hx _ hi hr
  exact ⟨φ, a, hz, hφ, hs, o, ht, ha⟩

end XT3PertGen
end

