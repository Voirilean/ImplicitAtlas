import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Chart.Product
import ImplicitAtlas.Specs.Full.SA.SectionEuler
import ImplicitAtlas.Impl.Full.SA.SectionEuler.Coefficients

open Bundle TopologicalSpace
open scoped Manifold ContDiff Topology
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 500000

section TangentChange
open scoped Topology Manifold ContDiff

variable {B : Type} [TopologicalSpace B] {n : ℕ} [ChartedSpace (VFC.Rn n) B]
    [IsManifold 𝓘(ℝ,VFC.Rn n) ∞ B]

def tangentChange (n : ℕ) {B : Type} [TopologicalSpace B] [ChartedSpace (VFC.Rn n) B]
    [IsManifold 𝓘(ℝ,VFC.Rn n) ∞ B] (x b : B) (h : x ∈ (chartAt (VFC.Rn n) b).source) :
    VFC.Rn n ≃L[ℝ] VFC.Rn n :=
  ((trivializationAt (VFC.Rn n) (TangentFibre n B) x).continuousLinearEquivAt ℝ x
    (FiberBundle.mem_baseSet_trivializationAt _ _ _)).symm.trans
      ((trivializationAt (VFC.Rn n) (TangentFibre n B) b).continuousLinearEquivAt ℝ x h)

theorem tangent_derivative (x b : B) (h : x ∈ (chartAt (VFC.Rn n) b).source) :
    let c := chartAt (VFC.Rn n) x
    let d := chartAt (VFC.Rn n) b
    HasStrictFDerivAt (d ∘ c.symm) (tangentChange n x b h : VFC.Rn n →L[ℝ] VFC.Rn n)
      (c x) := by
  intro c d
  have hx : x ∈ c.source := mem_chart_source _ x
  have hc : ContMDiffAt 𝓘(ℝ,VFC.Rn n) 𝓘(ℝ,VFC.Rn n) ∞ c.symm (c x) :=
    contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds (c.map_source hx))
  have hd : ContMDiffAt 𝓘(ℝ,VFC.Rn n) 𝓘(ℝ,VFC.Rn n) ∞ d (c.symm (c x)) :=
    contMDiffOn_chart.contMDiffAt (d.open_source.mem_nhds (by rw [c.left_inv hx]; exact h))
  have hD : ContDiffAt ℝ ∞ (d ∘ c.symm) (c x) := (hd.comp (c x) hc).contDiffAt
  have he : fderiv ℝ (d ∘ c.symm) (c x) =
      (tangentChange n x b h).toContinuousLinearMap := by
    let e := (trivializationAt (VFC.Rn n) (TangentFibre n B) x).continuousLinearEquivAt ℝ x
      (FiberBundle.mem_baseSet_trivializationAt _ _ _)
    have hr : Set.range (𝓘(ℝ,VFC.Rn n) : VFC.Rn n → VFC.Rn n) = Set.univ := Set.range_id
    have ee (v : TangentFibre n B x) : e v = (show VFC.Rn n from v) := by
      change fderivWithin ℝ (c ∘ c.symm) (Set.range (𝓘(ℝ,VFC.Rn n) : VFC.Rn n → VFC.Rn n)) (c x) (show VFC.Rn n from v) = _
      have hid : c ∘ c.symm =ᶠ[𝓝 (c x)] id := by
        filter_upwards [c.open_target.mem_nhds (c.map_source hx)] with y hy
        exact c.right_inv hy
      rw [hr,fderivWithin_univ,hid.fderiv_eq,fderiv_id]
      rfl
    refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨w,rfl⟩ := e.surjective v
    change fderiv ℝ (d ∘ c.symm) (c x) (e w) =
      (trivializationAt (VFC.Rn n) (TangentFibre n B) b).continuousLinearEquivAt ℝ x h
        (e.symm (e w))
    rw [e.symm_apply_apply,ee,← fderivWithin_univ,← hr]
    rfl
  rw [← he]
  exact hD.hasStrictFDerivAt (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))

end TangentChange
#print axioms tangent_derivative
end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Sign.RegularCase
end

