import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Geometry.Chart
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Geometry.HomGen

/-!
# The pairs of chart points joined by the homotopy
-/

open CategoryTheory TopologicalSpace Opposite Bundle Topology
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.SA
open ImplicitAtlas.Specs.Full.SA.CylinderTopComparison
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.GA.Impl.ReliefStalk ImplicitAtlas.Full.HA.Impl.LocalExcision
open ImplicitAtlas.Full.HA.PointHomology
open scoped Manifold ContDiff TensorProduct
noncomputable section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Geometry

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

/-- The pairs of a boundary chart point and a collar time landing in the interior chart. -/
def endD : Opens (↥Mbd × unitInterval) := pairD (endG S φ hv d) (endDom S φ hv d) Mbd

/-- The interior chart point of such a pair. -/
def endg : C(↥(endD S φ hv d Mbd), ↥(endDom S φ hv d)) :=
  pairg (endG S φ hv d) (endDom S φ hv d) Mbd

theorem endg_fst (q : ↥(endD S φ hv d Mbd)) :
    (endg S φ hv d Mbd q).1.1 = q.1.1.1.1 :=
  pairg_fst (endG S φ hv d) (endDom S φ hv d) Mbd q

theorem endg_snd (q : ↥(endD S φ hv d Mbd)) :
    (endg S φ hv d Mbd q).1.2 = endG S φ hv d (q.1.1.1.2, q.1.2) :=
  pairg_snd (endG S φ hv d) (endDom S φ hv d) Mbd q

end Homotopy

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Geometry
end
