import ImplicitAtlas.Specs.Full.XP.Completion.SectionMatchShadowParts

/-!
# Flat subgoals for `XT3_SECTION_AGREE_SHADOW_METRIZABLE_PERT`

Decomposes `CanonicalWindowShadowMetrizableReduction` into three independent subgoals:
1. `RegularPerturbations`: regular sections with compact zero locus satisfy `VFC.perturbations`.
2. `PolyhedraCofinalMetrizable`: metrizable smooth manifolds satisfy `PolyhedraCofinal`.
3. `SectionMatchHomotopyPush`: section homotopies with compact zero track in `L` yield equal
   pushforwards of canonical Steenrod virtual classes into `L`.
-/

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPertParts

open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core

/-- Every regular smooth section with compact zero locus on a metrizable Hausdorff smooth manifold
satisfies `VFC.perturbations`. -/
def RegularPerturbations : Prop :=
  ∀ (B : Type) [TopologicalSpace B] [T2Space B] [MetrizableSpace B] (n r : ℕ)
    [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    (E : B → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    (s : VFC.Sec n r E),
    IsCompact (VFC.zeros s) → VFC.regular s → VFC.perturbations s

/-- Every metrizable Hausdorff smooth manifold admits cofinal compact finite polyhedron
neighborhoods for compact subsets. -/
def PolyhedraCofinalMetrizable : Prop :=
  ∀ (B : Type) [TopologicalSpace B] [T2Space B] [MetrizableSpace B] (n : ℕ)
    [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B],
    PolyhedraCofinal B

/-- Pushing the canonical Prop. 5.3.4 Steenrod virtual classes of two sections connected by a
section homotopy with compact zero track contained in a compact set `L` yields the same class in
`SteenrodH ℚ ↥L d`. -/
def SectionMatchHomotopyPush : Prop :=
  ∀ (B : Type) [TopologicalSpace B] [T2Space B] [MetrizableSpace B] (n r : ℕ)
    [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    (E : B → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    (oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, VFC.Rn n) x) (Fin n))
    (oE : ∀ x : B, Orientation ℝ (E x) (Fin r)),
    VFC.orientedPair oB oE →
    ∀ (ι₁ ι₂ : Type) [DecidableEq ι₁] [Fintype ι₁] [DecidableEq ι₂] [Fintype ι₂]
      (s₁ s₂ : VFC.Sec n r E) [CompactSpace ↥(VFC.zeros s₁)] [CompactSpace ↥(VFC.zeros s₂)]
      (A₁ : SectionDataAtlas s₁ ι₁) [CompactSpace ↥A₁.toGA.boundary]
      (A₂ : SectionDataAtlas s₂ ι₂) [CompactSpace ↥A₂.toGA.boundary]
      (D₁ : SectionMatchChoice oB oE s₁ A₁) (D₂ : SectionMatchChoice oB oE s₂ A₂)
      (d : ℕ) (hdr : d + r = n)
      (H : SectionHomotopy r E),
      (∀ x : B, H.val (x, 0) = s₁ x) →
      (∀ x : B, H.val (x, 1) = s₂ x) →
      compactZeroTrack (zeroSectionSet r (E := E)) (H.toMap r) →
      ∀ (L : Set B), IsCompact L →
        (∀ y : B × ℝ, y.2 ∈ Set.Icc (0 : ℝ) 1 →
          H.toMap r y ∈ zeroSectionSet r (E := E) → y.1 ∈ L) →
        ∀ (h1L : VFC.zeros s₁ ⊆ L) (h2L : VFC.zeros s₂ ⊆ L),
          steenrodPushH ℚ (VFC.incl h1L) (d : ℤ) (D₁.z d hdr) =
            steenrodPushH ℚ (VFC.incl h2L) (d : ℤ) (D₂.z d hdr)

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPertParts
end
