import ImplicitAtlas.Specs.Full.SA.CylinderOrientation
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Bottom.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Basic

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds

/-- The boundary frames have opposite signs at the ends of the cylinder. -/
theorem proved :∀ (R : Type) [CommRing R] (B : Type) [TopologicalSpace B] [T2Space B]
    [TopologicalSpace.MetrizableSpace B] (n r : ℕ) [ChartedSpace (VFC.Rn n) B]
    [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B] (E : B → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    (s s' : VFC.Sec n r E)
    (S : ContMDiffSection (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (VFC.Rn r) ∞
      (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n))),
    IsCylCollar S s s' →
  ∀ (ι : Type) [DecidableEq ι]
    (φ : ι → ThickeningDatum (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) r (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
    [CompactSpace ↥(famZeros S)]
    (hv : (famPre S φ).Valid ((Module.finrank ℝ (VFC.Rn n × EuclideanSpace ℝ (Fin 1)) : ℤ) - r)),
    CylinderEndFrameStatement R S φ hv := by
  intro R _ B _ _ _ n r _ _ E _ _ _ _ _ _ _ s s' S hS ι _ φ _ hv
  intro l O θ e hθ hInt hCompat
  exact ⟨(-1 : ℤˣ) ^ (n + r),
    Bottom.canonicalBottom R B n r E s s' S hS ι φ hv l O θ e hθ hInt hCompat,
    Top.canonicalTop R B n r E s s' S hS ι φ hv l O θ e hθ hInt hCompat⟩

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds
