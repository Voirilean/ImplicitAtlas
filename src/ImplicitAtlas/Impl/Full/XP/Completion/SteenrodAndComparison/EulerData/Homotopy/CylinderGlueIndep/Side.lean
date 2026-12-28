import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderGlueIndep.SideApply
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderGlueIndep.SideChart

/-! The canonical frame at an interior point, read in a chart of a local product structure. -/

noncomputable section
open CategoryTheory TopologicalSpace Bundle Set Filter
open scoped Manifold ContDiff Topology TensorProduct

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderGlueIndep

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA
open ImplicitAtlas.Full.HA.Impl.LocalCross (pointCrossLocalIso)
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Chart
  (castH castH_apply orientPoint orientPoint_apply rankOne_normed)
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Glue
  (resO nrmO glueO resO_glueO nrmO_glueO glueO_res_nrm)

variable {R : Type} [CommRing R] {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
  {ι : Type} [DecidableEq ι]
  (S : ContMDiffSection (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) (VFC.Rn r) ∞
    (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
  (φ : ι → ThickeningDatum (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) r
    (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)))
  [CompactSpace ↥(famZeros S)]
  (hv : (famPre S φ).Valid
    ((Module.finrank ℝ (VFC.Rn n × EuclideanSpace ℝ (Fin 1)) : ℤ) - r))

set_option profiler true
set_option profiler.threshold 3000

local instance : VectorBundle ℝ (VFC.Rn r) (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n)) :=
  VectorBundle.pullback ℝ (cylProj 𝓘(ℝ, VFC.Rn n))

local instance : ContMDiffVectorBundle ∞ (VFC.Rn r) (CylBundle (E := E) 𝓘(ℝ, VFC.Rn n))
    (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1)) :=
  ContMDiffVectorBundle.pullback (VFC.Rn r) E (𝓘(ℝ, VFC.Rn n).prod (𝓡∂ 1))
    (cylProj 𝓘(ℝ, VFC.Rn n))

attribute [local irreducible] cylEq cylChart famEq

set_option maxHeartbeats 3000000 in
/-- One side of the comparison: the chart of the frame relation given by a local product
structure at an interior point. -/
theorem frame_side (l : HA.RelativeShuffleLeibniz R) (H : Finset ι) (x : ↥(famZeros S))
    (w₀ : (boundaryAtlas S φ hv).Regular H) (hy : w₀.val ∉ (boundaryAtlas S φ hv).charts.bd H)
    (pH : GA.Foot (boundaryAtlas S φ hv).transitions ∅ H w₀.val
      ((boundaryAtlas S φ hv).base x))
    (KH : (GA.ObsLine (boundaryAtlas S φ hv).lab H R →ₗ[R]
        GA.chartLine (boundaryAtlas S φ hv) H w₀ R) ≃ₗ[R]
      (vectorOrientation R r (E x.val.1) →ₗ[R]
        vectorOrientation R n (TangentFibre n B x.val.1)))
    (hKH : IsFrame S φ hv l H x w₀ pH hy KH)
    (M : Opens (VFC.Rn r × (boundaryAtlas S φ hv).Regular H)) (hM : ((0 : VFC.Rn r), w₀) ∈ M)
    (ψ : C(M, (B × Set.Icc (0 : ℝ) 1) × Obs (famDim φ) H)) (hψ : LocProd S φ H x.val M ψ)
    (wv : w₀.val.val = (x.val, 0)) :
    ∃ χ : C(M, (VFC.Rn n × VFC.Rn 1) × GA.E (boundaryAtlas S φ hv).lab H),
      (∀ w, χ w = (cylChart (n := n) x.val (ψ w).1, (ψ w).2)) ∧ Function.Injective χ ∧
      χ ⟨((0 : VFC.Rn r), w₀), hM⟩ = (0, 0) ∧
      ∀ ε : vectorOrientation R r (E x.val.1),
        FrameRel (boundaryAtlas S φ hv) l H w₀ hy r (n + 1) M hM χ
          (orientPoint R r
            ((trivializationAt (VFC.Rn r) E x.val.1).continuousLinearEquivAt ℝ x.val.1
              (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn r) E x.val.1)) ε)
          (fun g => HA.pointCross R l (0 : VFC.Rn n) (0 : VFC.Rn 1) n 1
            (orientPoint R n
              ((trivializationAt (VFC.Rn n) (TangentFibre n B) x.val.1).continuousLinearEquivAt ℝ
                x.val.1 (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn n) (TangentFibre n B)
                  x.val.1)) (KH g ε) ⊗ₜ[R] lineGen R)) := by
  obtain ⟨χ, hχ, hinj, hχ0, hχ'⟩ := side_map S φ H x.val w₀ wv M hM ψ hψ
  refine ⟨χ, hχ, hinj, hχ0, ?_⟩
  exact frame_apply S φ hv l H x w₀ hy pH KH hKH M hM ψ hψ.1 hψ.2.1
    (side_base S φ H x.val M ψ hψ) (side_eq S φ H x.val M ψ hψ) χ hχ'

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderGlueIndep

end
