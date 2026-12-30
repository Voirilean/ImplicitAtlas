import VirtualFundamentalClass.Specs.VirtualFundamentalClass
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.Perturbation.Port.Orientation_RegularFundamental

open VFC
/-!
# A cycle with the right local classes represents the regular fundamental class

MIT 18.905 Thm. 31.9 (uniqueness) and Okonek–Teleman Remark 3.1.  Suppose `c` is a fundamental
class of the zero set of `σ` and `z` is a cycle of the zero set with `atPoint z x φ a` for every
`zeroChart`.  Existence of a `zeroChart` at each zero (`regularGeometry` for `c`) shows that `σ` is
regular: the kernel sign data `L (vⱼ) = bⱼ` for a basis `b` of the fibre makes the vertical
derivative surjective.  Then `[z]` satisfies `fundamental` (same `regularGeometry`, chain `z`
itself), and `regular_fundamental` (`P06`, unique existence) gives `[z] = c`.
-/

open CategoryTheory TopCat Bundle AlgebraicTopology
open scoped Manifold ContDiff
noncomputable section
namespace XT3PertGen

theorem ends_unique :
    ∀ {B : Type} [TopologicalSpace B] [T2Space B] 
    {n r : ℕ} [ChartedSpace (Rn n) B] [IsManifold 𝓘(ℝ, Rn n) ∞ B]
    {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (Rn r) E] [VectorBundle ℝ (Rn r) E]
    [ContMDiffVectorBundle ∞ (Rn r) E 𝓘(ℝ, Rn n)]
    (oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, Rn n) x) (Fin n))
    (oE : ∀ x : B, Orientation ℝ (E x) (Fin r)), orientedPair oB oE →
    ∀ (σ : Sec n r E) (d : ℕ), d + r = n →
    ∀ (c : HQ d ↥(zeros σ)), fundamental oB oE σ c →
    ∀ z : (CQ ↥(zeros σ)).X d,
      (∃ c' : (CQ ↥(zeros σ)).cycles d, (CQ ↥(zeros σ)).iCycles d c' = z) →
      (∀ (x : ↥(zeros σ)) (φ : PartialHomeomorph (Rn d) ↥(zeros σ)) (a : ℚ),
        zeroChart oB oE σ x φ a → atPoint z x φ a) →
      represents z c := by
  intro B _ _ n r _ _ E _ _ _ _ _ _ _ oB oE hor σ d hd c hc z hzc hz
  have hreg : regular σ := by
    intro x hx
    obtain ⟨φ, a, hφ⟩ := hc.1.2 ⟨x, hx⟩
    obtain ⟨_, _, h, b, v, w, hv, hw, ha⟩ := hφ.2.2.2
    intro y
    refine ⟨∑ j, b.repr y j • v j, ?_⟩
    rw [map_sum]
    simp only [map_smul, hv]
    exact b.sum_repr y
  obtain ⟨c', hc'⟩ := hzc
  have hfund : fundamental oB oE σ ((CQ ↥(zeros σ)).homologyπ d c') :=
    ⟨hc.1, z, ⟨c', hc', rfl⟩, hz⟩
  obtain ⟨-, c₀, -, hc₀⟩ := regular_fundamental oB oE hor σ d hd hc.1.1 hreg
  exact ⟨c', hc', (hc₀ _ hfund).trans (hc₀ c hc).symm⟩

end XT3PertGen
end
