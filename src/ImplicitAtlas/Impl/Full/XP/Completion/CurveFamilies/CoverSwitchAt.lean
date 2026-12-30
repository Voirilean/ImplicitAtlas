import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverSwitch

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers


variable {M M' N X X' : Type} [TopologicalSpace M] [TopologicalSpace M']
  [ChartedSpace ℂ M] [ChartedSpace ℂ M'] [TopologicalSpace N] [ChartedSpace ℂ N]
  [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace X'] [ChartedSpace ℂ X']
  [T2Space M] [T2Space M'] [IsManifold 𝓘(ℂ,ℂ) ω N]

/-- Matching corresponding local lifts is biholomorphic, even without
assuming that the coordinate map on the base has been inverted globally. -/
theorem switch_at
    {p : M → X} {f : N → X} {u : N → M} {U : Set N}
    {p' : M' → X'} {f' : N → X'} {u' : N → M'} {g : M → M'}
    (hp : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω p) (hfin : ∀ x, (p ⁻¹' {x}).Finite)
    (hp' : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω p') (hfin' : ∀ x, (p' ⁻¹' {x}).Finite)
    (ho : IsOpen U) (hu : ContinuousOn u U) (he : ∀ y ∈ U, p (u y) = f y)
    (hi : InjOn f U) (hf : ∀ y ∈ U, ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω f y)
    (hu' : ContinuousOn u' U) (he' : ∀ y ∈ U, p' (u' y) = f' y)
    (hi' : InjOn f' U) (hf' : ∀ y ∈ U, ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω f' y)
    (hg : ∀ y ∈ U, g (u y) = u' y) {a : N} (ha : a ∈ U) :
    ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω g (u a) := by
  let c := chartAt ℂ a
  let V := c.target ∩ c.symm ⁻¹' U
  have hV : IsOpen V := c.symm.isOpen_inter_preimage ho
  have hs : InjOn (u ∘ c.symm) V := by
    intro z hz w hw h
    exact c.symm.injOn hz.1 hw.1 (hi hz.2 hw.2
      ((he _ hz.2).symm.trans ((congrArg p h).trans (he _ hw.2))))
  have h := mem_chart_source ℂ a
  have hca : c a ∈ V := ⟨c.map_source h,show c.symm (c a) ∈ U from (c.left_inv h).symm ▸ ha⟩
  have hh := transfer_hol (g := g) hV hs (surface_section hp hfin ho hu he hi hf a)
    (surface_section hp' hfin' ho hu' he' hi' hf' a) (fun z hz => hg _ hz.2) hca
  change ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω g (u (c.symm (c a))) at hh
  rwa [c.left_inv h] at hh

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
