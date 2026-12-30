import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverHolLift
import ImplicitAtlas.Impl.Full.DM.RiemannDegreeOne.Basic

noncomputable section
open scoped Topology Real
open Set Filter TopologicalSpace
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

open scoped Manifold ContDiff
open ImplicitAtlas.Full.DM.Impl.RiemannDegreeOne

variable {M N : Type} [TopologicalSpace M] [ChartedSpace ℂ M]
  [TopologicalSpace N] [ChartedSpace ℂ N]

theorem surface_lift {F : M → N} {s : ℂ → M} {a : ℂ}
    (hc : ∀ᶠ z in 𝓝 a, ContinuousAt s z)
    (ha : ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω F (s a))
    (hh : ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (F ∘ s) a)
    (hn : ∀ᶠ z in 𝓝[≠] a, F (s z) ≠ F (s a)) :
    ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω s a := by
  let e := chartAt ℂ (s a)
  let d := chartAt ℂ (F (s a))
  have he : s a ∈ e.source := mem_chart_source ℂ _
  have hd : F (s a) ∈ d.source := mem_chart_source ℂ _
  have hs := hc.self_of_nhds
  have hm := hs.preimage_mem_nhds (e.open_source.mem_nhds he)
  have hm' := hh.continuousAt.preimage_mem_nhds (d.open_source.mem_nhds hd)
  have h1 : ∀ᶠ z in 𝓝 a, ContinuousAt (e ∘ s) z := by
    filter_upwards [hm,hc] with z hz h
    exact (e.continuousAt hz).comp h
  have h2 : localRep (F ∘ s) a =ᶠ[𝓝 a] localRep F (s a) ∘ (e ∘ s) := by
    filter_upwards [hm] with z hz
    change d (F (s z)) = d (F (e.symm (e (s z))))
    rw [e.left_inv hz]
  have h3 : ∀ᶠ z in 𝓝[≠] a, localRep F (s a) (e (s z)) ≠ localRep F (s a) (e (s a)) := by
    filter_upwards [hn,nhdsWithin_le_nhds hm,nhdsWithin_le_nhds hm'] with z hz hz' hz''
    change d (F (e.symm (e (s z)))) ≠ d (F (e.symm (e (s a))))
    rw [e.left_inv hz',e.left_inv he]
    exact fun h => hz (d.injOn hz'' hd h)
  exact contMDiffAt_of_rep hs (analytic_lift (s := e ∘ s) (f := localRep F (s a)) h1
    (localRep_analyticAt ha) ((localRep_analyticAt hh).congr h2) h3)

theorem surface_sheet [T2Space M] {F : M → N} {s : ℂ → M} {U : Set ℂ} {a : ℂ}
    (ho : IsOpen U) (hu : a ∈ U) (hc : ContinuousOn s U) (hi : InjOn s U)
    (hf : (F ⁻¹' {F (s a)}).Finite)
    (ha : ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω F (s a))
    (hh : ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (F ∘ s) a) :
    ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω s a := by
  have he : (F ⁻¹' {F (s a)} \ {s a})ᶜ ∈ 𝓝 (s a) :=
    (hf.diff (t := {s a})).isClosed.isOpen_compl.mem_nhds (fun h => h.2 rfl)
  refine surface_lift ?_ ha hh ?_
  · filter_upwards [ho.mem_nhds hu] with z hz
    exact hc.continuousAt (ho.mem_nhds hz)
  filter_upwards [nhdsWithin_le_nhds (ho.mem_nhds hu),
    nhdsWithin_le_nhds ((hc.continuousAt (ho.mem_nhds hu)).preimage_mem_nhds he),
    self_mem_nhdsWithin] with z hz hz' hne h
  exact hz' ⟨h,fun hx => hne (hi hz hu hx)⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
