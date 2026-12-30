import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverSchlicht

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {Y M X : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ,ℂ) ω Y]
    [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    [TopologicalSpace X] [ChartedSpace ℂ X] {p : M → X} {f : Y → M}

theorem projection_test {U : Set Y} {y : Y} (ho : IsOpen U) (hy : y ∈ U)
    (hf : ContinuousOn f U) (hi : InjOn f U)
    (hp : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω p) (hfin : ∀ x, (p ⁻¹' {x}).Finite)
    (hh : ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (p ∘ f) y) :
    schlicht f y := by
  let c := chartAt ℂ y
  let V := c.target ∩ c.symm ⁻¹' U
  have hx : y ∈ c.source := mem_chart_source ℂ y
  have ht := c.map_source hx
  have hv : IsOpen V := c.symm.continuousOn.isOpen_inter_preimage c.open_target ho
  have ha : c y ∈ V := ⟨ht,by change c.symm (c y) ∈ U;rw [c.left_inv hx];exact hy⟩
  have h1 : ContinuousOn (f ∘ c.symm) V :=
    hf.comp (c.symm.continuousOn.mono inter_subset_left) fun _ h => h.2
  have h2 : InjOn (f ∘ c.symm) V :=
    fun _ ha _ hb he => c.symm.injOn ha.1 hb.1 (hi ha.2 hb.2 he)
  have hc := (contMDiffOn_chart_symm (I := 𝓘(ℂ,ℂ)) (n := ω) (x := y)).contMDiffAt
    (c.open_target.mem_nhds ht)
  have h3 : ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (p ∘ f) (c.symm (c y)) :=
    by rw [c.left_inv hx];exact hh
  have h4 := surface_sheet (F := p) hv ha h1 h2 (hfin _) (hp _) (h3.comp _ hc)
  have h5 := (contMDiffOn_chart (I := 𝓘(ℂ,ℂ)) (n := ω) (x := y)).contMDiffAt
    (c.open_source.mem_nhds hx)
  refine ⟨(h4.comp y h5).congr_of_eventuallyEq ?_,U,ho.mem_nhds hy,hi⟩
  filter_upwards [c.open_source.mem_nhds hx] with z hz
  exact congrArg f (c.left_inv hz).symm

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
