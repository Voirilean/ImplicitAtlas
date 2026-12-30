import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverBound

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.DM.Impl.Deformation
open ImplicitAtlas.Full.DM.Impl.Deformation.SchifferPoints
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ,ℂ) ω M] [CompactSpace M] [ConnectedSpace M]

open ImplicitAtlas.Full.AN.RiemannSphere

omit [T2Space M] [IsManifold 𝓘(ℂ,ℂ) ω M] [CompactSpace M] [ConnectedSpace M] in
theorem local_homeo (F : M → RiemannSphere) (x : M) (u : ℂ → ℂ)
    (ha : AnalyticAt ℂ u (chartAt ℂ x x)) (hd : deriv u (chartAt ℂ x x) ≠ 0)
    (he : ∀ᶠ z in 𝓝 (chartAt ℂ x x), F ((chartAt ℂ x).symm z) = OnePoint.some (u z)) :
    ∃ e : PartialHomeomorph M RiemannSphere, x ∈ e.source ∧ F =ᶠ[𝓝 x] e := by
  have h := ha.contDiffAt (n := ω)
  have hs := ((ha.contDiffAt (n := 1)).hasStrictDerivAt le_rfl).hasStrictFDerivAt_equiv hd
  let H := h.toPartialHomeomorph u hs.hasFDerivAt le_top
  have ht : chartAt ℂ x x ∈ H.source := h.mem_toPartialHomeomorph_source hs.hasFDerivAt le_top
  refine ⟨((chartAt ℂ x).trans H).trans RiemannSphere.chart0.symm,
    ⟨⟨mem_chart_source ℂ x,ht⟩,Set.mem_univ _⟩,?_⟩
  filter_upwards [(chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x),
    ((chartAt ℂ x).continuousAt (mem_chart_source ℂ x)).eventually he] with y hy hh
  rw [(chartAt ℂ x).left_inv hy] at hh
  exact hh

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
