import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Geometry.HomCore
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Geometry.HomDefs
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Geometry.HomNe
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Geometry.HomInj

/-!
# The zeros of the homotopy in coordinates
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

theorem obs_ne (yV : ↥(endBd S φ hv d)) (hyz : endCz S φ hv x t₀ yV.1.val = endBase φ I x.val.1)
    (hm₀ : ((0 : VFC.Rn r), yV) ∈ Mbd) (μ : unitInterval)
    (hd₀ : ((⟨(0, yV), hm₀⟩ : ↥Mbd), μ) ∈ endD S φ hv d Mbd)
    (H : C(↥(endD S φ hv d Mbd) × unitInterval, (VFC.Rn n × VFC.Rn 1) × Obs (famDim φ) I))
    (hz : ∀ (q : ↥(endD S φ hv d Mbd)) (s : unitInterval), H (q, s) = ((0, 0), 0) →
      q.1.1.1.1 = 0 ∧ (endCz S φ hv x t₀ q.1.1.1.2.1.val).1 = (endBase φ I x.val.1).1 ∧
        q.1.2 = μ)
    (q : ↥(endD S φ hv d Mbd)) (s : unitInterval) (hq : q ≠ ⟨_, hd₀⟩) :
    H (q, s) ≠ ((0, 0), 0) :=
  ne_of_unique_zero (D := ↥(endD S φ hv d Mbd)) (J := unitInterval)
    (O := (VFC.Rn n × VFC.Rn 1) × Obs (famDim φ) I)
    (fun q => q.1.1.1.1) (fun q => q.1.1.1.2) (fun q => q.1.2)
    (fun y : ↥(endBd S φ hv d) => (endCz S φ hv x t₀ y.1.val).1)
    (fun q q' a b c => Subtype.ext (Prod.ext (Subtype.ext (Prod.ext a b)) c))
    (fun y z h => endBd_eq_of_cz S φ hv d y z h)
    (fun p => H p) ((0, 0), 0) (endBase φ I x.val.1).1 μ hz
    ⟨(⟨(0, yV), hm₀⟩, μ), hd₀⟩ rfl (congrArg Prod.fst hyz) rfl q s hq

end Homotopy

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Geometry
end
