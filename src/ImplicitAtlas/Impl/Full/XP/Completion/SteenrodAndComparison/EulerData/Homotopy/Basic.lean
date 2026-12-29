import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Smooth.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Case.Basic

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy

/-- Pardon (5.3.3) on each neighbourhood of the compact zero track of a continuous
homotopy of sections, with the canonical orientation on each endpoint. -/
theorem proved :
  ∀ (R : Type) [CommRing R] (B : Type) [TopologicalSpace B] [T2Space B] (n r : ℕ)
    [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    (E : B → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    (ι : Type) [DecidableEq ι] (s : VFC.Sec n r E) [CompactSpace ↥(VFC.zeros s)]
    (A : SectionDataAtlas s ι),
    ∀ [MetrizableSpace B], VirtualHomotopyStatement R s A := by
  intro R _ B _ _ n r _ _ E _ _ _ _ _ _ _ ι _ s _ A _
  intro s' _ H h₀ h₁ hK ι' _ A' l O θ e O' θ' e' hθ hc he hθ' hc' he'
    h h' v v' hv hv' p hp U hU
  -- Smooth only after U is fixed, so all restriction maps still have the same domain.
  obtain ⟨S, hS₀, hS₁, hSU, hSK⟩ := Smooth.proved B n r E s s' H h₀ h₁ hK U hU
  exact Case.proved R B n r E ι s A s' S hS₀ hS₁ hSK ι' A' l O θ e O' θ' e'
    hθ hc he hθ' hc' he' h h' v v' hv hv' p hp U hSU

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy
