import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Geometry.HomCore
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Geometry.HomDefs
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Geometry.HomEnd
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Geometry.HomInj

/-!
# The collar points of the pairs, as data for the homotopy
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

theorem continuous_endD_v :
    Continuous fun q : ↥(endD S φ hv d Mbd) => q.1.1.1.1 :=
  continuous_fst.comp (continuous_subtype_val.comp
    (continuous_fst.comp continuous_subtype_val))

theorem continuous_endD_wc :
    Continuous fun q : ↥(endD S φ hv d Mbd) => (endCz S φ hv x t₀ q.1.1.1.2.1.val).1 :=
  continuous_fst.comp ((continuous_endCzBd S φ hv d).comp
    (continuous_snd.comp (continuous_subtype_val.comp
      (continuous_fst.comp continuous_subtype_val))))

theorem endD_wc_prod (q : ↥(endD S φ hv d Mbd)) :
    (((endCz S φ hv x t₀ q.1.1.1.2.1.val).1, (0:ℝ)) :
        (VFC.Rn n × Obs (famDim φ) I) × ℝ) = endCz S φ hv x t₀ q.1.1.1.2.1.val :=
  Prod.ext rfl (endBd_zero S φ hv d q.1.1.1.2).symm

theorem endD_wc_dist (q : ↥(endD S φ hv d Mbd)) :
    dist (((endCz S φ hv x t₀ q.1.1.1.2.1.val).1, (0:ℝ)) :
      (VFC.Rn n × Obs (famDim φ) I) × ℝ) (endBase φ I x.val.1) < d.δ := by
  have h1 : dist (endCz S φ hv x t₀ q.1.1.1.2.1.val) (endBase φ I x.val.1) < d.δ :=
    q.1.1.1.2.2.2
  rw [endD_wc_prod S φ hv d Mbd q]
  exact h1

theorem endD_wc_solves (q : ↥(endD S φ hv d Mbd)) :
    endEq S φ I x.val.1 t₀ e₀ ((endCz S φ hv x t₀ q.1.1.1.2.1.val).1, (0:ℝ)) = 0 := by
  have h1 : endEq S φ I x.val.1 t₀ e₀ (endCz S φ hv x t₀ q.1.1.1.2.1.val) = 0 :=
    endCz_solves S φ hv d q.1.1.1.2.1.val q.1.1.1.2.2.1 q.1.1.1.2.2.2
  rw [endD_wc_prod S φ hv d Mbd q]
  exact h1

end Homotopy

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Geometry
end
