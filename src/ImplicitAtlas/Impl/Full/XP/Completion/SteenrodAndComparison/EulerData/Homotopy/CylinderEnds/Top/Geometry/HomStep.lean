import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Geometry.HomCore
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Geometry.HomDefs
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Geometry.HomEnd
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Geometry.HomInj
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Geometry.HomAux

/-!
# The straight-line homotopy over the pairs of the collar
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

theorem endD_core_homotopy (hMv : ∀ q : ↥Mbd, ‖q.1.1‖ < d.δ)
    (kc : ↥Mbd → VFC.Rn n × Obs (famDim φ) I) (hkc : Continuous kc)
    (hkcd : ∀ q, dist ((kc q, (0:ℝ)) : (VFC.Rn n × Obs (famDim φ) I) × ℝ)
      (endBase φ I x.val.1) < d.δ)
    (hbE : ∀ q : ↥Mbd, endEq S φ I x.val.1 t₀ e₀ (kc q, (0:ℝ)) = q.1.1)
    (hkw : ∀ q : ↥Mbd, q.1.1 = 0 → kc q = (endCz S φ hv x t₀ q.1.2.1.val).1)
    (μ : unitInterval) (ct : ℝ) (hct0 : ct ≠ 0) :
    ∃ H : C(↥(endD S φ hv d Mbd) × unitInterval,
        (VFC.Rn n × VFC.Rn 1) × Obs (famDim φ) I),
      (∀ q : ↥(endD S φ hv d Mbd), H (q, 0) =
        (((kc q.1.1).1 - chartAt (VFC.Rn n) x.val.1 x.val.1, ts ct μ q.1.2), (kc q.1.1).2)) ∧
      (∀ q : ↥(endD S φ hv d Mbd), H (q, 1) =
        (((d.𝔐.Ψ q.1.1.1.1 ((endCz S φ hv x t₀ q.1.1.1.2.1.val).1,
            d.δ/2 * (q.1.2 : ℝ))).1 - chartAt (VFC.Rn n) x.val.1 x.val.1, ts ct μ q.1.2),
          (d.𝔐.Ψ q.1.1.1.1 ((endCz S φ hv x t₀ q.1.1.1.2.1.val).1,
            d.δ/2 * (q.1.2 : ℝ))).2)) ∧
      (∀ (q : ↥(endD S φ hv d Mbd)) (s : unitInterval), H (q, s) = ((0, 0), 0) →
        q.1.1.1.1 = 0 ∧ (endCz S φ hv x t₀ q.1.1.1.2.1.val).1 = (endBase φ I x.val.1).1 ∧
          q.1.2 = μ) := by
  have hv' : Continuous fun q : ↥(endD S φ hv d Mbd) => q.1.1.1.1 :=
    continuous_endD_v S φ hv d Mbd
  have hwcc : Continuous fun q : ↥(endD S φ hv d Mbd) =>
      (endCz S φ hv x t₀ q.1.1.1.2.1.val).1 := continuous_endD_wc S φ hv d Mbd
  have hl' : Continuous fun q : ↥(endD S φ hv d Mbd) => q.1.2 :=
    continuous_snd.comp continuous_subtype_val
  have hkc' : Continuous fun q : ↥(endD S φ hv d Mbd) => kc q.1.1 :=
    hkc.comp (continuous_fst.comp continuous_subtype_val)
  have a1 : ∀ q : ↥(endD S φ hv d Mbd), ‖q.1.1.1.1‖ < d.δ := fun q => hMv q.1.1
  have a2 : ∀ q : ↥(endD S φ hv d Mbd),
      dist ((kc q.1.1, (0:ℝ)) : (VFC.Rn n × Obs (famDim φ) I) × ℝ) (endBase φ I x.val.1) < d.δ :=
    fun q => hkcd q.1.1
  have a3 : ∀ q : ↥(endD S φ hv d Mbd),
      dist (((endCz S φ hv x t₀ q.1.1.1.2.1.val).1, (0:ℝ)) :
        (VFC.Rn n × Obs (famDim φ) I) × ℝ) (endBase φ I x.val.1) < d.δ :=
    endD_wc_dist S φ hv d Mbd
  have a4 : ∀ q : ↥(endD S φ hv d Mbd),
      endEq S φ I x.val.1 t₀ e₀ (kc q.1.1, (0:ℝ)) = q.1.1.1.1 := fun q => hbE q.1.1
  have a5 : ∀ q : ↥(endD S φ hv d Mbd),
      endEq S φ I x.val.1 t₀ e₀ ((endCz S φ hv x t₀ q.1.1.1.2.1.val).1, (0:ℝ)) = 0 :=
    endD_wc_solves S φ hv d Mbd
  have a6 : ∀ q : ↥(endD S φ hv d Mbd), q.1.1.1.1 = 0 →
      kc q.1.1 = (endCz S φ hv x t₀ q.1.1.1.2.1.val).1 := fun q h => hkw q.1.1 h
  exact core_homotopy d (Q := ↥(endD S φ hv d Mbd))
    (fun q => q.1.1.1.1) hv' a1 (fun q => kc q.1.1)
    (fun q => (endCz S φ hv x t₀ q.1.1.1.2.1.val).1) hkc' hwcc a2 a3 a4 a5 a6
    (fun q => q.1.2) hl' μ ct hct0

end Homotopy

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Geometry
end
