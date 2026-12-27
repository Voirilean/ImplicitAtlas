import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Atlas.Basic

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

/-- Def. 5.3.1 带边：柱面 B×[0,1] 截面图册的几何声明 -/
theorem verify_XT3_STEENROD_EULER_DATA_HOMOTOPY_ATLAS :
  ∀ (B : Type) [TopologicalSpace B] [T2Space B] [MetrizableSpace B] (n r : ℕ)
    [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    (E : B → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    (S : ContMDiffSection (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (VFC.Rn r) ∞
      (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n))),
    haveI : VectorBundle ℝ (VFC.Rn r) (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)) :=
      VectorBundle.pullback ℝ (cylProj 𝓘(ℝ, VFC.Rn n))
    haveI : ContMDiffVectorBundle ∞ (VFC.Rn r) (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n))
        (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) :=
      ContMDiffVectorBundle.pullback (VFC.Rn r) E (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1))
        (cylProj 𝓘(ℝ, VFC.Rn n))
    (∀ (ι : Type) [DecidableEq ι]
        (φ : ι → ThickeningDatum (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) r
          (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n))),
      BoundaryAtlasValidClaim S φ ∧
      ∀ [CompactSpace ↥(famZeros S)], BoundaryRestrictionClaim S φ) ∧
    AllDataRegularCoverClaim S ∧
    (∀ (κ ι : Type) (f : κ ↪ ι)
        (φ : ι → ThickeningDatum (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) r
          (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n))),
      ReindexRegularClaim f S φ) ∧
    (∀ (s : VFC.Sec n r E) (h0 : ∀ x, S (x, cylBot) = s x) (ι : Type)
        (φ : ι → ThickeningDatum 𝓘(ℝ, VFC.Rn n) r E),
      CylinderRegularClaim 𝓘(ℝ, VFC.Rn n) s S h0 φ) ∧
    (∀ (s : VFC.Sec n r E), (∀ x, S (x, (⟨1, Set.right_mem_Icc.2 zero_le_one⟩ : Set.Icc (0 : ℝ) 1)) = s x) →
      ∀ (ι : Type) (φ : ι → ThickeningDatum 𝓘(ℝ, VFC.Rn n) r E) (I : Finset ι)
        (z : ↥(famSpace s φ I))
        (w : ↥(famSpace S (fun a => cylinderDatum 𝓘(ℝ, VFC.Rn n) (φ a)) I)),
      w.val = ((z.val.1, (⟨1, Set.right_mem_Icc.2 zero_le_one⟩ : Set.Icc (0 : ℝ) 1)), z.val.2) →
        (z ∈ famRegular s φ I ↔
          w ∈ famRegular S (fun a => cylinderDatum 𝓘(ℝ, VFC.Rn n) (φ a)) I)) ∧
    baseBoundary (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (B × Set.Icc (0 : ℝ) 1) =
      {q | q.2.val = 0 ∨ q.2.val = 1} :=
  @ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Atlas.proved
