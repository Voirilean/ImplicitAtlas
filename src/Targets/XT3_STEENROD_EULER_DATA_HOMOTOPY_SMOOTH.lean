import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Smooth.Basic

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

/-- (5.3.3) 同伦的相对端点光滑化（紧零点轨迹、两端乘积） -/
theorem verify_XT3_STEENROD_EULER_DATA_HOMOTOPY_SMOOTH :
  ∀ (B : Type) [TopologicalSpace B] [T2Space B] [MetrizableSpace B] (n r : ℕ)
    [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    (E : B → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    (s s' : VFC.Sec n r E) (H : SectionHomotopy r E),
    (∀ b, H.val (b, 0) = s b) → (∀ b, H.val (b, 1) = s' b) →
    compactZeroTrack (zeroSectionSet r (E := E)) (H.toMap r) →
  ∀ U : Opens B,
    (∀ (b : B) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → H.val (b, t) = 0 → b ∈ U) →
  ∃ S : ContMDiffSection (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (VFC.Rn r) ∞
      (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)),
    (∀ (x : B) (t : Set.Icc (0 : ℝ) 1), t.val ≤ 1 / 3 → S (x, t) = s x) ∧
    (∀ (x : B) (t : Set.Icc (0 : ℝ) 1), 2 / 3 ≤ t.val → S (x, t) = s' x) ∧
    (∀ q : B × Set.Icc (0 : ℝ) 1, S q = 0 → q.1 ∈ U) ∧
    IsCompact {q : B × Set.Icc (0 : ℝ) 1 | S q = 0} :=
  @ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Smooth.proved
