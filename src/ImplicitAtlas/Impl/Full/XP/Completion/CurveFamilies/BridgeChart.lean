import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BridgeSetup

/-! Detect the analytic structure of a component by charts with the same coordinate. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.Setup
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Bridge
open Attach

variable {M X Y : Type} [TopologicalSpace M] [ChartedSpace ℂ M]
  [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y] [ChartedSpace ℂ Y]

theorem local_transfer (i : M → X) (u : PartialHomeomorph M ℂ) (v : PartialHomeomorph X ℂ)
    (hu : ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω u u.source)
    (hu' : ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω u.symm u.target)
    (hv : ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω v v.source)
    (hv' : ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω v.symm v.target)
    (he : ∀ z, v.symm z = i (u.symm z))
    (x : M) (hx : x ∈ u.source) (hy : i x ∈ v.source) (hz : v (i x) = u x) (g : X → Y) :
    ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω i x ∧
      (ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (g ∘ i) x → ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω g (i x)) := by
  constructor
  · have h₁ : u x ∈ v.target := hz ▸ v.map_source hy
    apply ((hv'.contMDiffAt (v.open_target.mem_nhds h₁)).comp x
      (hu.contMDiffAt (u.open_source.mem_nhds hx))).congr_of_eventuallyEq
    filter_upwards [u.open_source.mem_nhds hx] with y h
    rw [Function.comp_apply,he,u.left_inv h]
  intro hg
  have h₁ : v (i x) ∈ u.target := hz.symm ▸ u.map_source hx
  have h₂ := (hu'.contMDiffAt (u.open_target.mem_nhds h₁)).comp (i x)
    (hv.contMDiffAt (v.open_source.mem_nhds hy))
  have h₃ : ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (g ∘ i) ((u.symm ∘ v) (i x)) := by
    rw [Function.comp_apply,hz,u.left_inv hx]
    exact hg
  apply (h₃.comp (i x) h₂).congr_of_eventuallyEq
  filter_upwards [v.open_source.mem_nhds hy] with y h
  exact congrArg g ((v.left_inv h).symm.trans (he _))

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Bridge

