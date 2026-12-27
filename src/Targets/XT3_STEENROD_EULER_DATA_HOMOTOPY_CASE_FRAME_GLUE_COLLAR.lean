import ImplicitAtlas.Specs.Full.SA.CylinderOrientation
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderGlueCollar.Basic

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

/-- (5.3.3) 柱面纤维比较沿项圈延拓到两端 -/
theorem verify_XT3_STEENROD_EULER_DATA_HOMOTOPY_CASE_FRAME_GLUE_COLLAR : ∀ (R : Type) [CommRing R] (B : Type) [TopologicalSpace B] [T2Space B] [MetrizableSpace B] (n r : ℕ)
    [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    (E : B → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    (s s' : VFC.Sec n r E)
    (S : ContMDiffSection (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (VFC.Rn r) ∞
      (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n))),
    IsCylCollar S s s' →
  ∀ (O : GA.OrientationSystem ↥(famZeros S) R)
    (θ : ∀ x : ↥(famZeros S), 0 < x.val.2.val → x.val.2.val < 1 →
      (O.fiber x ≃ₗ[R] (vectorOrientation R r (E x.val.1) →ₗ[R]
        vectorOrientation R n (TangentFibre n B x.val.1)))),
    (∀ (V : Opens B) (σ : homFamilies R n r (E := E) (ContinuousMap.id B) V)
      (x : ↥(famZeros S)), 0 < x.val.2.val → x.val.2.val < 1 → x.val.1 ∈ V →
      ∃ (N : Opens ↥(famZeros S)) (_ : x ∈ N) (a : O.openModule.obj N),
        ∀ (z : ↥(famZeros S)) (hz : z ∈ N),
          ∃ (h0 : 0 < z.val.2.val) (h1 : z.val.2.val < 1) (hV : z.val.1 ∈ V),
            θ z h0 h1 (HA.openGerm O.openModule N z hz a) = σ.1 ⟨z.val.1, hV⟩) →
    ∃ θ' : CylFibreComparison R S O,
      (∀ (x : ↥(famZeros S)) (h0 : 0 < x.val.2.val) (h1 : x.val.2.val < 1), θ' x = θ x h0 h1) ∧
      IsCylStalkComparison R S O θ' :=
  @ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderGlueCollar.proved
