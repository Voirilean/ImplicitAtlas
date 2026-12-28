import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Geometry.HomCore
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Geometry.HomDefs
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Geometry.HomChi
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Geometry.HomNe
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Geometry.HomStep
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Geometry.ObsStart
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Geometry.ObsEnd
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Geometry.ObsNe
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Geometry.HomInj

/-!
# The homotopy between the two charts, in coordinates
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

/- The assembly is written as a term: destructuring the existence statement with `obtain` makes
elaboration run without end on these large types. -/
theorem end_homotopy_obs (hMv : ∀ q : ↥Mbd, ‖q.1.1‖ < d.δ)
    (kc : ↥Mbd → VFC.Rn n × Obs (famDim φ) I) (hkc : Continuous kc)
    (hkcd : ∀ q, dist ((kc q, (0:ℝ)) : (VFC.Rn n × Obs (famDim φ) I) × ℝ)
      (endBase φ I x.val.1) < d.δ)
    (hbE : ∀ q : ↥Mbd, endEq S φ I x.val.1 t₀ e₀ (kc q, (0:ℝ)) = q.1.1)
    (hkw : ∀ q : ↥Mbd, q.1.1 = 0 → kc q = (endCz S φ hv x t₀ q.1.2.1.val).1)
    (yV : ↥(endBd S φ hv d)) (hyz : endCz S φ hv x t₀ yV.1.val = endBase φ I x.val.1)
    (hm₀ : ((0 : VFC.Rn r), yV) ∈ Mbd) (μ : unitInterval)
    (hd₀ : ((⟨(0, yV), hm₀⟩ : ↥Mbd), μ) ∈ endD S φ hv d Mbd)
    (χb : ↥Mbd → VFC.Rn n × Obs (famDim φ) I)
    (hχb : ∀ q, χb q = ((kc q).1 - chartAt (VFC.Rn n) x.val.1 x.val.1, (kc q).2))
    (τ : ℝ) (hτ : τ = (endTau t₀ (d.δ/2 * (μ:ℝ))).val) (ct : ℝ)
    (hct : ct = endEps t₀ * (d.δ/2)) :
    ∃ H : C(↥(endD S φ hv d Mbd) × unitInterval,
        (VFC.Rn n × VFC.Rn 1) × Obs (famDim φ) I),
      (∀ q : ↥(endD S φ hv d Mbd), H (q, 0) =
        (((χb q.val.1).1, ts ct μ q.val.2), (χb q.val.1).2)) ∧
      (∀ q : ↥(endD S φ hv d Mbd), H (q, 1) =
        (endChi S φ hv d τ (endg S φ hv d Mbd q) :
          (VFC.Rn n × VFC.Rn 1) × Obs (famDim φ) I)) ∧
      (∀ (q : ↥(endD S φ hv d Mbd)) (s : unitInterval), q ≠ ⟨_, hd₀⟩ →
        H (q, s) ≠ ((0, 0), 0)) :=
  Exists.elim (endD_core_homotopy S φ hv d Mbd hMv kc hkc hkcd hbE hkw μ ct
    (by rw [hct]; exact mul_ne_zero (endEps_ne_zero t₀) (half_pos d.hδ).ne'))
    fun H h => ⟨H, obs_start S φ hv d Mbd kc μ ct H h.1 χb hχb,
      obs_end S φ hv d Mbd hMv μ τ hτ ct hct H h.2.1,
      obs_ne S φ hv d Mbd yV hyz hm₀ μ hd₀ H h.2.2⟩

end Homotopy

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Geometry
end
