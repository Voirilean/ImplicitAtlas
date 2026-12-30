import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Data.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.Basic

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData

/-- Pardon §5.3, (5.3.3) and Proposition 5.3.4. The sign is uniform in the
coefficient ring, bundle and section for fixed base dimension and bundle rank. -/
theorem proved :
    (∀ (R : Type) [CommRing R] (B : Type) [TopologicalSpace B] [T2Space B] (n r : ℕ)
      [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
      (E : B → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
      [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
      [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
      [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
      (ι : Type) [DecidableEq ι] (s : VFC.Sec n r E) [CompactSpace ↥(VFC.zeros s)]
      (A : SectionDataAtlas s ι),
      ∀ [MetrizableSpace B], VirtualEulerDataStatement R s A ∧ VirtualHomotopyStatement R s A) ∧
  VirtualEulerSignStatement := by
  refine ⟨?_, Sign.proved⟩
  intro R _ B _ _ n r _ _ E _ _ _ _ _ _ _ ι _ s _ A _
  exact ⟨Data.proved R B n r E ι s A, Homotopy.proved R B n r E ι s A⟩

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData
