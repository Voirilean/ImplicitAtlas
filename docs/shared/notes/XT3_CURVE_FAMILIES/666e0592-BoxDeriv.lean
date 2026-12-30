import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Box

/-! Differential of the projections to the two factors after changing the model space. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.DM.Impl.Deformation
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Pad

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.Setup
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily

variable {E H W M : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ω M]
  (Λ : (E × W) ≃L[ℂ] H) (U : Opens W)

theorem dleft (x : Box Λ U M) (v : H) :
    (show E from mfderiv 𝓘(ℂ,H) 𝓘(ℂ,E) (left Λ U) x v) = (Λ.symm v).1 := by
  let L := (ContinuousLinearMap.fst ℂ E W).comp Λ.symm.toContinuousLinearMap
  have hd : HasMFDerivAt 𝓘(ℂ,H) 𝓘(ℂ,E) (left Λ U) x L := by
    refine ⟨(left_hol Λ U x).continuousAt, ?_⟩
    have h : writtenInExtChartAt 𝓘(ℂ,H) 𝓘(ℂ,E) x (left Λ U)
        =ᶠ[𝓝[range 𝓘(ℂ,H)] (extChartAt 𝓘(ℂ,H) x x)] L := by
      have hm : (chartAt H x).target ∈ 𝓝[range 𝓘(ℂ,H)] (extChartAt 𝓘(ℂ,H) x x) :=
        mem_nhdsWithin_of_mem_nhds ((chartAt H x).open_target.mem_nhds
          ((chartAt H x).map_source (mem_chart_source H x)))
      filter_upwards [hm] with z hz
      let a := chartAt E (left Λ U x)
      change a (a.symm (Λ.symm z).1) = (Λ.symm z).1
      change Λ.symm z ∈ a.target ×ˢ (chartAt W (right Λ U x)).target at hz
      exact a.right_inv hz.1
    exact L.hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq h
      (h.eq_of_nhdsWithin (mem_range_self _))
  rw [hd.mfderiv]
  rfl

theorem dright (x : Box Λ U M) (v : H) :
    (show W from mfderiv 𝓘(ℂ,H) 𝓘(ℂ,W) (right Λ U) x v) = (Λ.symm v).2 := by
  let L := (ContinuousLinearMap.snd ℂ E W).comp Λ.symm.toContinuousLinearMap
  have hd : HasMFDerivAt 𝓘(ℂ,H) 𝓘(ℂ,W) (right Λ U) x L := by
    refine ⟨(right_hol Λ U x).continuousAt, ?_⟩
    have h : writtenInExtChartAt 𝓘(ℂ,H) 𝓘(ℂ,W) x (right Λ U)
        =ᶠ[𝓝[range 𝓘(ℂ,H)] (extChartAt 𝓘(ℂ,H) x x)] L := by
      have hm : (chartAt H x).target ∈ 𝓝[range 𝓘(ℂ,H)] (extChartAt 𝓘(ℂ,H) x x) :=
        mem_nhdsWithin_of_mem_nhds ((chartAt H x).open_target.mem_nhds
          ((chartAt H x).map_source (mem_chart_source H x)))
      filter_upwards [hm] with z hz
      let a := chartAt W (right Λ U x)
      change a (a.symm (Λ.symm z).2) = (Λ.symm z).2
      change Λ.symm z ∈ (chartAt E (left Λ U x)).target ×ˢ a.target at hz
      exact a.right_inv hz.2
    exact L.hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq h
      (h.eq_of_nhdsWithin (mem_range_self _))
  rw [hd.mfderiv]
  rfl

variable {D N : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
  [TopologicalSpace N] [ChartedSpace D N]

omit [IsManifold 𝓘(ℂ,E) ω M] in
theorem derive {f : N → M} (hf : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ω f) (x : N) (v : D) :
    (show E from mfderiv 𝓘(ℝ,D) 𝓘(ℝ,E) f x v) =
    (show E from mfderiv 𝓘(ℂ,D) 𝓘(ℂ,E) f x v) := by
  rw [mfderiv_real ((hf x).mdifferentiableAt le_top)]

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Pad
