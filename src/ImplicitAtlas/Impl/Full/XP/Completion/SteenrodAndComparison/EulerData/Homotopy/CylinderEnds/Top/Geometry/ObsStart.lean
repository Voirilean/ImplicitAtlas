import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Geometry.HomCore
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Geometry.HomDefs

/-!
# The start of the homotopy in coordinates
-/

open CategoryTheory TopologicalSpace Opposite Bundle Topology
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.SA
open ImplicitAtlas.Specs.Full.SA.CylinderTopComparison
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.GA.Impl.ReliefStalk ImplicitAtlas.Full.HA.Impl.LocalExcision
open ImplicitAtlas.Full.HA.PointHomology
open scoped Manifold ContDiff TensorProduct
noncomputable section

set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 100000

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Geometry

attribute [local irreducible] endEq endCz endBase

section Homotopy

variable {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ}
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

variable {I : Finset ι} {x : ↥(famZeros S)} {t₀ : Set.Icc (0:ℝ) 1}
  {e₀ : Trivialization (VFC.Rn r) (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B)}
  [MemTrivializationAtlas e₀] (d : EndData S φ I x t₀ e₀)
  (Mbd : Opens (VFC.Rn r × ↥(endBd S φ hv d)))

theorem obs_start (kc : ↥Mbd → VFC.Rn n × Obs (famDim φ) I) (μ : unitInterval) (ct : ℝ)
    (H : C(↥(endD S φ hv d Mbd) × unitInterval, (VFC.Rn n × VFC.Rn 1) × Obs (famDim φ) I))
    (h0 : ∀ q : ↥(endD S φ hv d Mbd), H (q, 0) =
      (((kc q.1.1).1 - chartAt (VFC.Rn n) x.val.1 x.val.1, ts ct μ q.1.2), (kc q.1.1).2))
    (χb : ↥Mbd → VFC.Rn n × Obs (famDim φ) I)
    (hχb : ∀ q, χb q = ((kc q).1 - chartAt (VFC.Rn n) x.val.1 x.val.1, (kc q).2))
    (q : ↥(endD S φ hv d Mbd)) :
    H (q, 0) = (((χb q.val.1).1, ts ct μ q.val.2), (χb q.val.1).2) :=
  (h0 q).trans (congrArg (fun z : VFC.Rn n × Obs (famDim φ) I => ((z.1, ts ct μ q.val.2), z.2))
    (hχb q.val.1).symm)

end Homotopy

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Geometry
end
