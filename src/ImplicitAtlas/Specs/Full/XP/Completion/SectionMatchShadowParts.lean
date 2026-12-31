import ImplicitAtlas.Specs.Full.XP.Completion.SectionMatchAgreeParts

/-!
# Prop. 5.3.4 window-shadow decomposition into three flat subgoals

Following Pardon (arXiv:1309.2370v6, Prop. 5.3.4 & Def. 5.4.2), we decompose
`CanonicalWindowShadow` (with a universal dimension-dependent sign `sign : ℕ → ℕ → ℤˣ`)
into three independent, parallel subgoals:

1. `CanonicalWindowShadowMetrizableRegular`: existence of a universal sign `sign` for which the
   window-shadow identity holds on metrizable Hausdorff manifolds for regular sections (`VFC.regular s`).
2. `CanonicalWindowShadowMetrizableReduction`: for any fixed `sign`, reduction from general sections
   to regular sections on metrizable Hausdorff manifolds via transverse regularization and homotopy
   invariance.
3. `CanonicalWindowShadowHausdorffReduction`: for any fixed `sign`, reduction from general Hausdorff
   manifolds (with compact zero locus) to metrizable open neighborhoods covered by finitely many charts.
-/

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.AgreementParts

/-- Window-shadow identity with sign `sign` on metrizable Hausdorff manifolds for regular sections. -/
def CanonicalWindowShadowMetrizableRegularFor (sign : ℕ → ℕ → ℤˣ) : Prop :=
  ∀ (B : Type) [TopologicalSpace B] [T2Space B] [MetrizableSpace B] (n r : ℕ)
    [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    (E : B → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    (oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, VFC.Rn n) x) (Fin n))
    (oE : ∀ x : B, Orientation ℝ (E x) (Fin r)) (ι : Type) [DecidableEq ι] [Fintype ι]
    (s : VFC.Sec n r E) [CompactSpace ↥(VFC.zeros s)] (A : SectionDataAtlas s ι)
    [CompactSpace ↥A.toGA.boundary],
    VFC.orientedPair oB oE → IsCompact (VFC.zeros s) → VFC.perturbations s →
      VFC.regular s →
      ∀ d : ℕ, ∀ hdr : d + r = n, ∀ D : SectionMatchChoice oB oE s A,
        ∀ v : VFC.LocalClass d (VFC.zeros s), VFC.realizes oB oE s v →
          IsWindowShadow d (VFC.zeros s) (((sign n r : ℤ)) • D.z d hdr) v

/-- Existence of a universal dimension-dependent sign for metrizable regular sections. -/
def CanonicalWindowShadowMetrizableRegular : Prop :=
  ∃ sign : ℕ → ℕ → ℤˣ, CanonicalWindowShadowMetrizableRegularFor sign

/-- Window-shadow identity with sign `sign` on metrizable Hausdorff manifolds for all sections. -/
def CanonicalWindowShadowMetrizableFor (sign : ℕ → ℕ → ℤˣ) : Prop :=
  ∀ (B : Type) [TopologicalSpace B] [T2Space B] [MetrizableSpace B] (n r : ℕ)
    [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    (E : B → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    (oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, VFC.Rn n) x) (Fin n))
    (oE : ∀ x : B, Orientation ℝ (E x) (Fin r)) (ι : Type) [DecidableEq ι] [Fintype ι]
    (s : VFC.Sec n r E) [CompactSpace ↥(VFC.zeros s)] (A : SectionDataAtlas s ι)
    [CompactSpace ↥A.toGA.boundary],
    VFC.orientedPair oB oE → IsCompact (VFC.zeros s) → VFC.perturbations s →
      ∀ d : ℕ, ∀ hdr : d + r = n, ∀ D : SectionMatchChoice oB oE s A,
        ∀ v : VFC.LocalClass d (VFC.zeros s), VFC.realizes oB oE s v →
          IsWindowShadow d (VFC.zeros s) (((sign n r : ℤ)) • D.z d hdr) v

/-- Perturbation/homotopy reduction from regular sections to arbitrary sections on metrizable bases. -/
def CanonicalWindowShadowMetrizableReduction : Prop :=
  ∀ sign : ℕ → ℕ → ℤˣ,
    CanonicalWindowShadowMetrizableRegularFor sign →
      CanonicalWindowShadowMetrizableFor sign

/-- Reduction from general Hausdorff bases with compact zero locus to metrizable open neighborhoods. -/
def CanonicalWindowShadowHausdorffReduction : Prop :=
  ∀ sign : ℕ → ℕ → ℤˣ,
    CanonicalWindowShadowMetrizableFor sign →
      CanonicalWindowShadowFor sign

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.AgreementParts
end
