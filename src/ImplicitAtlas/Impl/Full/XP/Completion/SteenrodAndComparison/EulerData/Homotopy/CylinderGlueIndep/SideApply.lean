import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderGlueIndep.SideDefs

/-! The canonical frame relation read as a frame relation of a product chart. -/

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

/-- Replace the two classes of a frame relation by equal ones. -/
theorem frameRel_congr {X κ : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [DecidableEq κ] {e : ℤ} (A : GA.Atlas X κ e) (l : HA.RelativeShuffleLeibniz R)
    (I : Finset κ) (y : A.Regular I) (hy : y.val ∉ A.charts.bd I) (m q : ℕ) {Q : Type}
    [TopologicalSpace Q] [Zero Q] (M : Opens (VFC.Rn m × A.Regular I))
    (hyM : ((0 : VFC.Rn m), y) ∈ M) (χ : C(M, Q × GA.E A.lab I))
    (s s' : HA.pointH R (0 : VFC.Rn m) m)
    (t t' : (GA.ObsLine A.lab I R →ₗ[R] GA.chartLine A I y R) → HA.pointH R (0 : Q) q)
    (hs : s = s') (ht : ∀ g, t g = t' g) (h : FrameRel A l I y hy m q M hyM χ s' t') :
    FrameRel A l I y hy m q M hyM χ s t := by
  obtain rfl := hs
  obtain rfl : t = t' := funext ht
  exact h

/-- Replace the first factor of a crossed point class by an equal one. -/
theorem cross_left_congr (l : HA.RelativeShuffleLeibniz R) (m : ℕ)
    (a a' : HA.pointH R (0 : VFC.Rn m) m) (h : a = a') (b : HA.pointH R (0 : VFC.Rn 1) 1) :
    HA.pointCross R l (0 : VFC.Rn m) (0 : VFC.Rn 1) m 1 (a ⊗ₜ[R] b) =
      HA.pointCross R l (0 : VFC.Rn m) (0 : VFC.Rn 1) m 1 (a' ⊗ₜ[R] b) := by
  subst h
  rfl

set_option maxHeartbeats 3000000 in
/-- The defining relation of the canonical frame, read as a frame relation of a chart whose data
are already in the form required by `IsFrame`. -/
theorem frame_apply (l : HA.RelativeShuffleLeibniz R) (H : Finset ι) (x : ↥(famZeros S))
    (w₀ : (boundaryAtlas S φ hv).Regular H) (hy : w₀.val ∉ (boundaryAtlas S φ hv).charts.bd H)
    (pH : GA.Foot (boundaryAtlas S φ hv).transitions ∅ H w₀.val
      ((boundaryAtlas S φ hv).base x))
    (KH : (GA.ObsLine (boundaryAtlas S φ hv).lab H R →ₗ[R]
        GA.chartLine (boundaryAtlas S φ hv) H w₀ R) ≃ₗ[R]
      (vectorOrientation R r (E x.val.1) →ₗ[R]
        vectorOrientation R n (TangentFibre n B x.val.1)))
    (hKH : IsFrame S φ hv l H x w₀ pH hy KH)
    (M : Opens (VFC.Rn r × (boundaryAtlas S φ hv).Regular H)) (hM : ((0 : VFC.Rn r), w₀) ∈ M)
    (ψ : C(M, (B × Set.Icc (0 : ℝ) 1) × Obs (famDim φ) H)) (hψo : Topology.IsOpenEmbedding ψ)
    (h0 : ∀ m : M, m.val.1 = 0 → ψ m = cylPoint S φ hv H m.val.2)
    (hbase : ∀ m : M, (ψ m).1.1 ∈ (trivializationAt (VFC.Rn r) E x.val.1).baseSet ∧
      (ψ m).1.1 ∈ (chartAt (VFC.Rn n) x.val.1).source)
    (heq : ∀ m : M, (trivializationAt (VFC.Rn r) E x.val.1 (TotalSpace.mk' (VFC.Rn r) (ψ m).1.1
      (famEq S φ H (ψ m).1 (ψ m).2))).2 = m.val.1)
    (χ : C(M, (VFC.Rn n × VFC.Rn 1) × GA.E (boundaryAtlas S φ hv).lab H))
    (hχ : ∀ m : M, χ m =
      ((chartAt (VFC.Rn n) x.val.1 (ψ m).1.1 - chartAt (VFC.Rn n) x.val.1 x.val.1,
          EuclideanSpace.single (0 : Fin 1) (((ψ m).1.2 : ℝ) - (x.val.2 : ℝ))), (ψ m).2))
    (ε : vectorOrientation R r (E x.val.1)) :
    FrameRel (boundaryAtlas S φ hv) l H w₀ hy r (n + 1) M hM χ
      (orientPoint R r
        ((trivializationAt (VFC.Rn r) E x.val.1).continuousLinearEquivAt ℝ x.val.1
          (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn r) E x.val.1)) ε)
      (fun g => HA.pointCross R l (0 : VFC.Rn n) (0 : VFC.Rn 1) n 1
        (orientPoint R n
          ((trivializationAt (VFC.Rn n) (TangentFibre n B) x.val.1).continuousLinearEquivAt ℝ
            x.val.1 (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn n) (TangentFibre n B)
              x.val.1)) (KH g ε) ⊗ₜ[R] lineGen R)) := by
  have hraw : FrameRel (boundaryAtlas S φ hv) l H w₀ hy r (n + 1) M hM χ
      (HA.relCast R (vectorOrientation_eq R r (VFC.Rn r))
        (orientationMap R r
          ((trivializationAt (VFC.Rn r) E x.val.1).continuousLinearEquivAt ℝ x.val.1
            (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn r) E x.val.1)) ε))
      (fun g => HA.pointCross R l (0 : VFC.Rn n) (0 : VFC.Rn 1) n 1
        (HA.relCast R (vectorOrientation_eq R n (VFC.Rn n))
            (orientationMap R n
              ((trivializationAt (VFC.Rn n) (TangentFibre n B) x.val.1).continuousLinearEquivAt ℝ
                x.val.1 (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn n) (TangentFibre n B)
                  x.val.1)) (KH g ε)) ⊗ₜ[R] lineGen R)) :=
    fun ιM hιM hincl hchart k h1 h2 g w a ha =>
      hKH (trivializationAt (VFC.Rn r) E x.val.1)
        (FiberBundle.mem_baseSet_trivializationAt (VFC.Rn r) E x.val.1) M hM ψ hψo h0 hbase heq
        ιM hιM χ hχ hincl hchart k h1 h2 g w ε a ha
  exact frameRel_congr (boundaryAtlas S φ hv) l H w₀ hy r (n + 1) M hM χ _ _ _ _
    (orientPoint_apply R r _ ε)
    (fun g => cross_left_congr l n _ _ (orientPoint_apply R n _ (KH g ε)) (lineGen R)) hraw

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderGlueIndep

end
