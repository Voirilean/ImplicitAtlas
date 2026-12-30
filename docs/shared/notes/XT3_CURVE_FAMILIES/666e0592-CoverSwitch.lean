import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverChart

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers


variable {M M' N X : Type} [TopologicalSpace M] [TopologicalSpace M']
  [ChartedSpace ℂ M] [ChartedSpace ℂ M'] [TopologicalSpace N] [ChartedSpace ℂ N]
  [TopologicalSpace X] [ChartedSpace ℂ X]

theorem transfer_hol {U : Set ℂ} (ho : IsOpen U) {u : ℂ → M} {v : ℂ → M'} {g : M → M'}
    (hi : InjOn u U) (hu : ∀ z ∈ U, ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω u z)
    (hv : ∀ z ∈ U, ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω v z)
    (hg : ∀ z ∈ U, g (u z) = v z) {z : ℂ} (hz : z ∈ U) :
    ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω g (u z) := by
  obtain ⟨e,hs,he⟩ := sheet_chart ho hi hu
  rw [← he] at hg hu ⊢
  rw [← hs] at hg hu hv hz
  have ht := e.map_source hz
  have hh := sheet_inverse e ht (hu _ (e.map_target ht))
  apply ((hv _ (e.map_target ht)).comp _ hh).congr_of_eventuallyEq
  filter_upwards [e.open_target.mem_nhds ht] with y hy
  exact (congrArg g (e.right_inv hy)).symm.trans (hg _ (e.map_target hy))

theorem surface_section [T2Space M] [IsManifold 𝓘(ℂ,ℂ) ω N]
    {p : M → X} {f : N → X} {u : N → M} {U : Set N}
    (hp : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω p) (hfin : ∀ x, (p ⁻¹' {x}).Finite)
    (ho : IsOpen U) (hu : ContinuousOn u U) (he : ∀ y ∈ U, p (u y) = f y)
    (hi : InjOn f U) (hf : ∀ y ∈ U, ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω f y)
    (a : N) :
    ∀ z ∈ (chartAt ℂ a).target ∩ (chartAt ℂ a).symm ⁻¹' U,
      ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (u ∘ (chartAt ℂ a).symm) z := by
  let c := chartAt ℂ a
  let V := c.target ∩ c.symm ⁻¹' U
  have hV : IsOpen V := c.symm.isOpen_inter_preimage ho
  have hs : InjOn (u ∘ c.symm) V := by
    intro z hz w hw h
    exact c.symm.injOn hz.1 hw.1 (hi hz.2 hw.2
      ((he _ hz.2).symm.trans ((congrArg p h).trans (he _ hw.2))))
  have hc : ContinuousOn (u ∘ c.symm) V :=
    hu.comp (c.continuousOn_symm.mono inter_subset_left) inter_subset_right
  intro z hz
  apply surface_sheet (F := p) hV hz hc hs (hfin _) (hp _)
  have hh : ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω c.symm z :=
    (contMDiffOn_chart_symm (I := 𝓘(ℂ,ℂ)) (x := a)).contMDiffAt (c.open_target.mem_nhds hz.1)
  apply ((hf _ hz.2).comp z hh).congr_of_eventuallyEq
  filter_upwards [hV.mem_nhds hz] with w hw
  exact he _ hw.2

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
