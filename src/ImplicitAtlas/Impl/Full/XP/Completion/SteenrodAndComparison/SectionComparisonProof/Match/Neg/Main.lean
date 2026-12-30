import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import VirtualFundamentalClass.Specs.VirtualFundamentalClass
import VirtualFundamentalClass.Specs.RegularSection
import VirtualFundamentalClass.Specs.LocalizedPerturbation

/-!
# Prop. 5.3.4, negative-degree branch (`n < r`)

Pardon, arXiv:1309.2370v6, Proposition 5.3.4: in strictly negative degree the virtual
fundamental class of a section is zero; the geometric content is that the zero set of every
transverse representative is empty.

The upstream statement `VFC.negativeTheorem s` is the conjunction
`(regular s → zeros s = ∅) ∧ ∀ (W) (p), localized s p W.val → zeros (s + p) = ∅`.
Since `localized s p W` by definition carries `regular (s + p)`, both conjuncts follow from
the upstream sanity lemma `VFC.zeros_eq_empty_of_regular_of_lt`, which states that a regular
section of a rank `r` bundle over an `n`-manifold has no zeros when `n < r`.

No compactness or second countability of the base is needed: only the rank inequality
`n < r` and the regularity supplied by `VFC.localized`.
-/

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Neg

theorem proved :
    ∀ (B : Type) [TopologicalSpace B] [T2Space B] (n r : ℕ) [ChartedSpace (VFC.Rn n) B]
    [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B] (E : B → Type) [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    (oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, VFC.Rn n) x) (Fin n))
    (oE : ∀ x : B, Orientation ℝ (E x) (Fin r)) (ι : Type) [DecidableEq ι] [Fintype ι]
    (s : VFC.Sec n r E) [CompactSpace ↥(VFC.zeros s)] (A : SectionDataAtlas s ι)
    [CompactSpace ↥A.toGA.boundary],
    VFC.orientedPair oB oE → IsCompact (VFC.zeros s) → VFC.perturbations s →
    n < r → VFC.negativeTheorem s := by
  intro B _ _ n r _ _ E _ _ _ _ _ _ _ oB oE ι _ _ s _ A _ _ _ _ hn
  refine ⟨fun hs => VFC.zeros_eq_empty_of_regular_of_lt s hs hn, ?_⟩
  intro W p hp
  unfold VFC.localized at hp
  exact VFC.zeros_eq_empty_of_regular_of_lt (s + p) hp.2.2 hn

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Neg
