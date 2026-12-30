import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverSchlicht

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {X Y M : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [TopologicalSpace M] [ChartedSpace ℂ M]

theorem local_compose {f : X → Y} {g : Y → M} {x : X}
    (hf : schlicht f x) (hg : schlicht g (f x)) : schlicht (g ∘ f) x := by
  obtain ⟨hh,U,hu,hi⟩ := hf
  obtain ⟨hh',V,hv,hj⟩ := hg
  exact ⟨hh'.comp x hh,U ∩ f ⁻¹' V,inter_mem hu (hh.continuousAt.preimage_mem_nhds hv),
    fun _ ha _ hb h => hi ha.1 hb.1 (hj ha.2 hb.2 h)⟩

theorem local_agree {f g : X → M} {x : X}
    (hf : schlicht f x) (he : g =ᶠ[𝓝 x] f) : schlicht g x := by
  obtain ⟨hh,U,hu,hi⟩ := hf
  refine ⟨hh.congr_of_eventuallyEq he,U ∩ {x | g x = f x},inter_mem hu he,?_⟩
  intro a ha b hb h
  exact hi ha.1 hb.1 (ha.2.symm.trans (h.trans hb.2))

theorem local_chart {f : X → M}
    {g : Y → M} (e : PartialHomeomorph X Y)
    (hi : ContMDiffOn 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω e.symm e.target)
    (he : ∀ a ∈ e.source, g (e a) = f a) {x : X} (hx : x ∈ e.source)
    (hf : schlicht f x) : schlicht g (e x) := by
  have h := e.map_source hx
  have h' : schlicht f (e.symm (e x)) := by rw [e.left_inv hx]; exact hf
  have hs : schlicht e.symm (e x) :=
    ⟨hi.contMDiffAt (e.open_target.mem_nhds h),_,e.open_target.mem_nhds h,e.symm.injOn⟩
  apply local_agree (local_compose hs h')
  filter_upwards [e.open_target.mem_nhds h] with y hy
  exact (congrArg g (e.right_inv hy).symm).trans (he _ (e.map_target hy))

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
