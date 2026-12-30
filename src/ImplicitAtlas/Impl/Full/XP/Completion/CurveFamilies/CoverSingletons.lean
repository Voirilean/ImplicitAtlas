import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverChart

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {Y M : Type} [TopologicalSpace Y] [TopologicalSpace M] {f : Y → M}

def singletons (f : Y → M) := {x : M | ∃ y, f y = x ∧ ∀ z, f z = x → z = y}

theorem singletons_open [CompactSpace Y] [T2Space M] (hf : Continuous f) (ho : IsOpenMap f)
    (hl : ∀ y, ∃ U ∈ 𝓝 y, InjOn f U) : IsOpen (singletons f) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨y,rfl,h⟩
  obtain ⟨U,hu,hi⟩ := hl y
  obtain ⟨V,hvu,hv,hy⟩ := mem_nhds_iff.mp hu
  have hc : IsClosed (f '' Vᶜ) := (hv.isClosed_compl.isCompact.image hf).isClosed
  have hne : f y ∉ f '' Vᶜ := by
    rintro ⟨z,hz,he⟩
    exact hz ((h z he).symm ▸ hy)
  filter_upwards [(ho V hv).mem_nhds (mem_image_of_mem _ hy),hc.isOpen_compl.mem_nhds hne]
    with m hm hn
  obtain ⟨z,hz,rfl⟩ := hm
  refine ⟨z,rfl,fun w hw => hi (hvu ?_) (hvu hz) hw⟩
  by_contra h'
  exact hn ⟨w,h',hw⟩

theorem singletons_closed [CompactSpace Y] [T2Space Y] [T2Space M]
    (hf : Continuous f) (ho : IsOpenMap f) : IsClosed (singletons f) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  by_cases hm : x ∈ range f
  · obtain ⟨y,rfl⟩ := hm
    have hn : ∃ z, f z = f y ∧ z ≠ y := by
      by_contra! h
      exact hx ⟨y,rfl,h⟩
    obtain ⟨z,hz,hne⟩ := hn
    obtain ⟨U,V,hu,hv,hzu,hyv,hd⟩ := t2_separation hne
    filter_upwards [(ho U hu).mem_nhds (show f y ∈ f '' U from ⟨z,hzu,hz⟩),
      (ho V hv).mem_nhds (mem_image_of_mem _ hyv)] with m h1 h2
    obtain ⟨a,ha,he⟩ := h1
    obtain ⟨b,hb,he'⟩ := h2
    rintro ⟨c,_,hc⟩
    exact disjoint_left.mp hd ha (((hc a he).trans (hc b he').symm).symm ▸ hb)
  have hc := (isCompact_range hf).isClosed
  filter_upwards [hc.isOpen_compl.mem_nhds hm] with m hm'
  rintro ⟨y,hy,_⟩
  exact hm' ⟨y,hy⟩

theorem bijective_of_single [CompactSpace Y] [T2Space Y] [T2Space M] [ConnectedSpace M]
    (hf : Continuous f) (ho : IsOpenMap f)
    (hl : ∀ y, ∃ U ∈ 𝓝 y, InjOn f U) (h : (singletons f).Nonempty) :
    Function.Bijective f := by
  have hcl : IsClopen (singletons f) := ⟨singletons_closed hf ho,singletons_open hf ho hl⟩
  have hall := hcl.eq_univ h
  have hh : ∀ m, m ∈ singletons f := fun m => hall.symm ▸ mem_univ m
  constructor
  · intro x y he
    obtain ⟨z,_,hz⟩ := hh (f y)
    exact (hz x he).trans (hz y rfl).symm
  intro m
  obtain ⟨z,hz,_⟩ := hh m
  exact ⟨z,hz⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
