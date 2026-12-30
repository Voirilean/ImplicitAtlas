import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverSurfaceLift

noncomputable section
open scoped Topology Real
open Set Filter TopologicalSpace
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

open scoped Manifold ContDiff
open ImplicitAtlas.Full.DM.Impl.RiemannDegreeOne

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M]
  {s : ℂ → M} {U : Set ℂ}

/-- The image of any neighbourhood in the domain of an injective
holomorphic parametrization is a neighbourhood. -/
theorem sheet_open_at (ho : IsOpen U) (hi : InjOn s U) {a : ℂ} (ha : a ∈ U)
    (hh : ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω s a) :
    𝓝 (s a) ≤ map s (𝓝 a) := by
  let e := chartAt ℂ (s a)
  have he : s a ∈ e.source := mem_chart_source ℂ _
  have hm := hh.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds he)
  have hf : AnalyticAt ℂ (e ∘ s) a := localRep_analyticAt hh
  have hn : ¬ ∀ᶠ z in 𝓝 a, (e ∘ s) z = (e ∘ s) a := by
    intro ht
    have h : ∀ᶠ z in 𝓝 a, z = a := by
      filter_upwards [ht,hm,ho.mem_nhds ha] with z hz hz' hu
      exact hi hu ha (e.injOn hz' he hz)
    have ht' : ∀ᶠ z in 𝓝[≠] a, z = a := h.filter_mono nhdsWithin_le_nhds
    have hm' : ∀ᶠ z in 𝓝[≠] a, z ≠ a := self_mem_nhdsWithin
    obtain ⟨z,hz,hz'⟩ := (ht'.and hm').exists
    exact hz' hz
  have hopen := hf.eventually_constant_or_nhds_le_map_nhds.resolve_left hn
  intro V hV
  have h : (e ∘ s) '' (s ⁻¹' V ∩ s ⁻¹' e.source) ∈ 𝓝 (e (s a)) :=
    hopen (image_mem_map (m := e ∘ s) (inter_mem (show s ⁻¹' V ∈ 𝓝 a from hV) hm))
  filter_upwards [(e.continuousAt he).preimage_mem_nhds h,e.open_source.mem_nhds he] with y hy hy'
  obtain ⟨w,⟨hw,hw'⟩,hwy⟩ := hy
  exact e.injOn hw' hy' hwy ▸ (show s w ∈ V from hw)

theorem sheet_chart (ho : IsOpen U) (hi : InjOn s U)
    (hh : ∀ a ∈ U, ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω s a) :
    ∃ e : PartialHomeomorph ℂ M, e.source = U ∧ (e : ℂ → M) = s := by
  classical
  have hex : ∀ y : M, ∃ z : ℂ, ∀ w ∈ U, s w = y → z = w := by
    intro y
    by_cases hy : y ∈ s '' U
    · obtain ⟨z,hz,rfl⟩ := hy
      exact ⟨z,fun w hw h => hi hz hw h.symm⟩
    exact ⟨0,fun w hw h => False.elim (hy ⟨w,hw,h⟩)⟩
  choose v hv' using hex
  have hleft : ∀ a ∈ U, v (s a) = a := fun a ha => hv' _ a ha rfl
  have hright : ∀ y ∈ s '' U, v y ∈ U ∧ s (v y) = y := by
    rintro _ ⟨a,ha,rfl⟩
    rw [hleft _ ha]
    exact ⟨ha,rfl⟩
  have hv : ContinuousOn v (s '' U) := by
    rintro _ ⟨a,ha,rfl⟩
    apply ContinuousAt.continuousWithinAt
    intro V hV
    rw [hleft _ ha] at hV
    apply sheet_open_at ho hi ha (hh _ ha)
    change s ⁻¹' (v ⁻¹' V) ∈ 𝓝 a
    filter_upwards [ho.mem_nhds ha,hV] with w hw hw'
    change v (s w) ∈ V
    rwa [hleft _ hw]
  have hso : IsOpen (s '' U) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨a,ha,rfl⟩
    exact sheet_open_at ho hi ha (hh _ ha) (image_mem_map (ho.mem_nhds ha))
  exact ⟨{ toFun := s
           invFun := v
           source := U
           target := s '' U
           map_source' := fun a ha => ⟨a,ha,rfl⟩
           map_target' := fun y hy => (hright y hy).1
           left_inv' := hleft
           right_inv' := fun y hy => (hright y hy).2
           open_source := ho
           open_target := hso
           continuousOn_toFun := fun a ha => (hh a ha).continuousAt.continuousWithinAt
           continuousOn_invFun := hv },rfl,rfl⟩

theorem sheet_inverse (e : PartialHomeomorph ℂ M) {y : M} (hy : y ∈ e.target)
    (hh : ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω e (e.symm y)) :
    ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω e.symm y := by
  let d := chartAt ℂ y
  let a := d y
  have hm : y ∈ d.source := mem_chart_source ℂ y
  have hd := d.map_source hm
  have hc : ContinuousAt d.symm a := d.continuousAt_symm hd
  have hE : d.symm a = y := d.left_inv hm
  let u : ℂ → ℂ := e.symm ∘ d.symm
  let v : ℂ → ℂ := d ∘ e
  have hu : u a = e.symm y := congrArg e.symm hE
  have hv : AnalyticAt ℂ v (u a) := by
    rw [hu]
    have h := localRep_analyticAt hh
    change AnalyticAt ℂ (fun z => chartAt ℂ (e (e.symm y)) (e z)) (e.symm y) at h
    rw [e.right_inv hy] at h
    exact h
  have h1 : ∀ᶠ z in 𝓝 a, ContinuousAt u z ∧ v (u z) = z := by
    have h2 : d.symm ⁻¹' e.target ∈ 𝓝 a :=
      hc.preimage_mem_nhds (e.open_target.mem_nhds (hE.symm ▸ hy))
    filter_upwards [h2,d.open_target.mem_nhds hd] with z hz hz'
    exact ⟨(e.continuousAt_symm hz).comp (d.continuousAt_symm hz'),
      (congrArg d (e.right_inv hz)).trans (d.right_inv hz')⟩
  have h3 : AnalyticAt ℂ (v ∘ u) a :=
    (analyticAt_id : AnalyticAt ℂ id a).congr (h1.mono fun _ h => h.2.symm)
  refine contMDiffAt_of_rep (e.continuousAt_symm hy) ?_
  change AnalyticAt ℂ u a
  refine analytic_lift (h1.mono fun _ h => h.1) hv h3 ?_
  filter_upwards [h1.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hne
  rw [hz.2,h1.self_of_nhds.2]
  exact hne

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
