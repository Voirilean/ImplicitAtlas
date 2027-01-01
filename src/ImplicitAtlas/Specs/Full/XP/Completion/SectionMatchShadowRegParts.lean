import ImplicitAtlas.Specs.Full.XP.Completion.SectionMatchShadowParts

/-!
# Prop. 5.3.4 metrizable regular window-shadow decomposition

Decomposes `CanonicalWindowShadowMetrizableRegular` into two flat parallel subgoals:

1. `RegularZeroPolyhedral`: every compact regular zero locus `↥(VFC.zeros s)` is a
   `FinitePolyhedron` (Cairns–Whitehead triangulation of compact smooth manifolds).
2. `RegularZeroFundamentalMatch`: existence of a universal dimension-dependent sign
   `sign : ℕ → ℕ → ℤˣ` such that on any polyhedral compact regular zero locus `↥(VFC.zeros s)`,
   `polyhedralImage` maps `((sign n r : ℤ)) • D.z d hdr` to the singular fundamental class `c`.
-/

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.AgreementParts

/-- Every compact zero locus of a regular section on a metrizable Hausdorff manifold admits a
finite polyhedral structure. -/
def RegularZeroPolyhedral : Prop :=
  ∀ (B : Type) [TopologicalSpace B] [T2Space B] [MetrizableSpace B] (n r : ℕ)
    [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    (E : B → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    (s : VFC.Sec n r E),
    IsCompact (VFC.zeros s) → VFC.regular s →
      ∀ d : ℕ, d + r = n → FinitePolyhedron ↥(VFC.zeros s)

/-- On any finite-polyhedral compact regular zero locus, `polyhedralImage` carries
`((sign n r : ℤ)) • D.z d hdr` to the singular fundamental class `c`. -/
def RegularZeroFundamentalMatchFor (sign : ℕ → ℕ → ℤˣ) : Prop :=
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
        ∀ c : VFC.HQ d ↥(VFC.zeros s), VFC.fundamental oB oE s c →
          ∀ hZ : FinitePolyhedron ↥(VFC.zeros s),
            polyhedralImage ↥(VFC.zeros s) hZ d (((sign n r : ℤ)) • D.z d hdr) = c

/-- Existence of a universal sign identifying `D.z` with the fundamental class on polyhedral
regular zero loci. -/
def RegularZeroFundamentalMatch : Prop :=
  ∃ sign : ℕ → ℕ → ℤˣ, RegularZeroFundamentalMatchFor sign

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.AgreementParts
end
