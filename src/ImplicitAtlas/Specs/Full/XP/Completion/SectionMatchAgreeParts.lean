import ImplicitAtlas.Specs.Full.XP.Completion.SectionMatchCoreStatements

/-!
# Prop. 5.3.4 core agreement: three independent clauses

Pardon, arXiv:1309.2370v6, Proposition 5.3.4 (p. 45), Definition 5.4.2 and roadmap §7
(`neighborhoodShadow([S]^vir) = [S]^vir_pert`).  The agreement clause of
`SectionMatchAgreementAll` is decomposed into three clauses which are independently
provable for an arbitrary Hausdorff manifold (only the zero set is compact):

1. `PerturbationClassUnique`: existence and uniqueness of the perturbation virtual class
   `v : VFC.LocalClass d (VFC.zeros s)` satisfying `VFC.realizes oB oE s v`
   (upstream regularization theorem / `classTheorem`).
2. `CanonicalWindowShadow`: every such realizing class is the window shadow of the
   canonical comparison Steenrod class `D.z d hdr` of every admissible choice datum `D`
   (Pardon Proposition 5.3.4 and Definition 5.4.2).
3. `RealizationAmbientAgree`: any two realizing classes have the same ambient class
   (the homotopy-invariance clause of the upstream class theorem).

The naming and parameter lists are copied from `SectionMatchAgreementAll` without
adding or dropping hypotheses. -/

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.AgreementParts

/-- The unique realizing perturbation virtual class exists for every degree `d + r = n`. -/
def PerturbationClassUnique : Prop :=
  ∀ (B : Type) [TopologicalSpace B] [T2Space B] (n r : ℕ) [ChartedSpace (VFC.Rn n) B]
    [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B] (E : B → Type) [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace (VFC.Rn r) E)]
    [∀ x, TopologicalSpace (E x)] [FiberBundle (VFC.Rn r) E]
    [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    (oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, VFC.Rn n) x) (Fin n))
    (oE : ∀ x : B, Orientation ℝ (E x) (Fin r)) (ι : Type) [DecidableEq ι] [Fintype ι]
    (s : VFC.Sec n r E) [CompactSpace ↥(VFC.zeros s)] (A : SectionDataAtlas s ι)
    [CompactSpace ↥A.toGA.boundary],
    VFC.orientedPair oB oE → IsCompact (VFC.zeros s) → VFC.perturbations s →
      ∀ d : ℕ, ∀ hdr : d + r = n,
        ∃! v : VFC.LocalClass d (VFC.zeros s), VFC.realizes oB oE s v

/-- Every realizing perturbation class is the window shadow of `sign n r • D.z`, for every
canonical comparison class `D.z` of a `SectionMatchChoice`. -/
def CanonicalWindowShadowFor (sign : ℕ → ℕ → ℤˣ) : Prop :=
  ∀ (B : Type) [TopologicalSpace B] [T2Space B] (n r : ℕ) [ChartedSpace (VFC.Rn n) B]
    [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B] (E : B → Type) [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace (VFC.Rn r) E)]
    [∀ x, TopologicalSpace (E x)] [FiberBundle (VFC.Rn r) E]
    [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    (oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, VFC.Rn n) x) (Fin n))
    (oE : ∀ x : B, Orientation ℝ (E x) (Fin r)) (ι : Type) [DecidableEq ι] [Fintype ι]
    (s : VFC.Sec n r E) [CompactSpace ↥(VFC.zeros s)] (A : SectionDataAtlas s ι)
    [CompactSpace ↥A.toGA.boundary],
    VFC.orientedPair oB oE → IsCompact (VFC.zeros s) → VFC.perturbations s →
      ∀ d : ℕ, ∀ hdr : d + r = n, ∀ D : SectionMatchChoice oB oE s A,
        ∀ v : VFC.LocalClass d (VFC.zeros s), VFC.realizes oB oE s v →
          IsWindowShadow d (VFC.zeros s) (((sign n r : ℤ)) • D.z d hdr) v

/-- The window-shadow clause with one universal sign function. -/
def CanonicalWindowShadow : Prop :=
  ∃ sign : ℕ → ℕ → ℤˣ, CanonicalWindowShadowFor sign

/-- All realizing perturbation classes have the same ambient class. -/
def RealizationAmbientAgree : Prop :=
  ∀ (B : Type) [TopologicalSpace B] [T2Space B] (n r : ℕ) [ChartedSpace (VFC.Rn n) B]
    [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B] (E : B → Type) [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace (VFC.Rn r) E)]
    [∀ x, TopologicalSpace (E x)] [FiberBundle (VFC.Rn r) E]
    [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    (oB : ∀ x : B, Orientation ℝ (TangentSpace 𝓘(ℝ, VFC.Rn n) x) (Fin n))
    (oE : ∀ x : B, Orientation ℝ (E x) (Fin r)) (ι : Type) [DecidableEq ι] [Fintype ι]
    (s : VFC.Sec n r E) [CompactSpace ↥(VFC.zeros s)] (A : SectionDataAtlas s ι)
    [CompactSpace ↥A.toGA.boundary],
    VFC.orientedPair oB oE → IsCompact (VFC.zeros s) → VFC.perturbations s →
      ∀ d : ℕ, ∀ hdr : d + r = n, ∀ v w : VFC.LocalClass d (VFC.zeros s),
        VFC.realizes oB oE s v → VFC.realizes oB oE s w →
          VFC.ambient s v = VFC.ambient s w

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.AgreementParts
end
