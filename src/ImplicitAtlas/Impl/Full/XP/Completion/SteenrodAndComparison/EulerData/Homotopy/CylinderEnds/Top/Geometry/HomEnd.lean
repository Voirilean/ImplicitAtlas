import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Geometry.Chart
import ImplicitAtlas.Specs.Full.SA.CylinderTopComparison

/-!
# The interior chart at a collar point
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

/-- The interior chart at a point whose boundary regular point is a collar point. -/
theorem endChi_eq (τ : ℝ) (μ : unitInterval) (hτ : τ = (endTau t₀ (d.δ/2 * (μ:ℝ))).val) (ct : ℝ)
    (hct : ct = endEps t₀ * (d.δ/2)) (m : ↥(endDom S φ hv d)) (v : VFC.Rn r)
    (w : ↥(endBd S φ hv d)) (l : unitInterval) (hm1 : m.1.1 = v)
    (hm2 : m.1.2 = endG S φ hv d (w, l)) (hMv : ‖v‖ < d.δ) :
    (endChi S φ hv d τ m : (VFC.Rn n × VFC.Rn 1) × Obs (famDim φ) I) =
      (((d.𝔐.Ψ v ((endCz S φ hv x t₀ w.1.val).1, d.δ/2 * (l:ℝ))).1 -
          chartAt (VFC.Rn n) x.val.1 x.val.1, ts ct μ l),
        (d.𝔐.Ψ v ((endCz S φ hv x t₀ w.1.val).1, d.δ/2 * (l:ℝ))).2) := by
  have hchi : (endChi S φ hv d τ m : (VFC.Rn n × VFC.Rn 1) × Obs (famDim φ) I) =
      ((chartAt (VFC.Rn n) x.val.1 (endPsi S φ hv d m).1.1 -
          chartAt (VFC.Rn n) x.val.1 x.val.1,
        EuclideanSpace.single (0 : Fin 1) (((endPsi S φ hv d m).1.2 : ℝ) - τ)),
        (endPsi S φ hv d m).2) := rfl
  have hpm : endPm S φ hv d m = endQw S φ hv d w l := by
    have h0 : endPm S φ hv d m = endCz S φ hv x t₀ m.1.2 := rfl
    rw [h0, hm2]
    exact endCz_G S φ hv d w l
  have hqm0 : endQm S φ hv d m =
      (d.𝔐.Ψ m.1.1 (endPm S φ hv d m), (endPm S φ hv d m).2) := rfl
  have hqm : endQm S φ hv d m =
      (d.𝔐.Ψ v (endPw S φ hv d w l), d.δ/2 * (l:ℝ)) := by
    rw [hqm0, hm1, hpm]
    have := psi_psi S φ d.𝔐 0 v (endPw S φ hv d w l) d.hn0
      (hMv.trans d.hδlt) ((endPw_dist S φ hv d _ _).trans d.hδlt) (d.hτs l).1
      ((d.hΨ 0 _ d.hn0δ (endPw_dist S φ hv d w l)).trans (half_lt_self d.𝔐.ha))
    exact Prod.ext this rfl
  have hψ0 : endPsi S φ hv d m = endPoint φ I x.val.1 t₀ (endQm S φ hv d m) := rfl
  have htg : (d.𝔐.Ψ v (endPw S φ hv d w l)).1 ∈ (chartAt (VFC.Rn n) x.val.1).target := by
    have := endQm_target S φ hv d m
    rwa [hqm] at this
  have h1 : (endPsi S φ hv d m).1.1 =
      (chartAt (VFC.Rn n) x.val.1).symm (d.𝔐.Ψ v (endPw S φ hv d w l)).1 := by
    rw [hψ0, hqm]
    rfl
  have h2 : ((endPsi S φ hv d m).1.2 : ℝ) = (endTau t₀ (d.δ/2 * (l:ℝ))).val := by
    rw [hψ0, hqm]
    rfl
  have h3 : (endPsi S φ hv d m).2 = (d.𝔐.Ψ v (endPw S φ hv d w l)).2 := by
    rw [hψ0, hqm]
    rfl
  have hv1 : ((endTau t₀ (d.δ/2 * (l:ℝ))).val : ℝ) - τ = ct * ((l:ℝ) - (μ:ℝ)) := by
    rw [hτ, hct, endTau_collar S φ d, endTau_collar S φ d]
    ring
  have hts : ts ct μ l = EuclideanSpace.single (0 : Fin 1) (ct * ((l:ℝ) - (μ:ℝ))) := by
    have h4 : ts ct μ l = (ct * ((l:ℝ) - μ)) • EuclideanSpace.single (0 : Fin 1) (1:ℝ) := rfl
    rw [h4]
    ext i
    fin_cases i
    simp
  have hw : ((endCz S φ hv x t₀ w.1.val).1, d.δ/2 * (l:ℝ)) = endPw S φ hv d w l := rfl
  rw [hchi, h1, h2, h3, hv1, hts, hw, (chartAt (VFC.Rn n) x.val.1).right_inv htg]

end Homotopy

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Geometry
end
