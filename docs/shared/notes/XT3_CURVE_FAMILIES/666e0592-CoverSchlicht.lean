import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverSingletons

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {Y M : Type} [TopologicalSpace Y] [TopologicalSpace M] [ChartedSpace ℂ Y]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ,ℂ) ω Y] {f : Y → M}

def schlicht (f : Y → M) (y : Y) : Prop :=
  ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω f y ∧ ∃ U ∈ 𝓝 y, InjOn f U

theorem schlicht_open (h : ∀ y, schlicht f y) : IsOpenMap f := by
  intro U hu
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨y,hy,rfl⟩
  obtain ⟨V,hv,hi⟩ := (h y).2
  let c := chartAt ℂ y
  have hy' : y ∈ c.source := mem_chart_source ℂ y
  have hz := c.map_source hy'
  have he := c.left_inv hy'
  have hm : c.target ∩ c.symm ⁻¹' (U ∩ V) ∈ 𝓝 (c y) :=
    inter_mem (c.open_target.mem_nhds hz) ((c.continuousAt_symm hz).preimage_mem_nhds
      (by rw [he]; exact inter_mem (hu.mem_nhds hy) hv))
  obtain ⟨W,hw,ho,hx⟩ := mem_nhds_iff.mp hm
  have h1 : InjOn (f ∘ c.symm) W := fun _ ha _ hb he' =>
    c.symm.injOn (hw ha).1 (hw hb).1 (hi (hw ha).2.2 (hw hb).2.2 he')
  have h2 : ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (f ∘ c.symm) (c y) := by
    exact (h _).1.comp (c y) ((contMDiffOn_chart_symm (I := 𝓘(ℂ,ℂ)) (n := ω) (x := y)).contMDiffAt
      (c.open_target.mem_nhds hz))
  have h3 := sheet_open_at ho h1 hx h2
  rw [Function.comp_apply,he] at h3
  apply h3
  change (f ∘ c.symm) ⁻¹' (f '' U) ∈ 𝓝 (c y)
  filter_upwards [hm] with w hw'
  exact ⟨_,hw'.2.1,rfl⟩

theorem schlicht_inverse (f : Y ≃ M) (h : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω f) :
    ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω f.symm := by
  intro x
  let y := f.symm x
  let c := chartAt ℂ y
  have hy : y ∈ c.source := mem_chart_source ℂ _
  have hh : ∀ w ∈ c.target, ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (f ∘ c.symm) w :=
    fun w hw => (h _).comp w
      ((contMDiffOn_chart_symm (I := 𝓘(ℂ,ℂ)) (n := ω) (x := y)).contMDiffAt (c.open_target.mem_nhds hw))
  obtain ⟨e,hs,he⟩ := sheet_chart c.open_target
    (show InjOn (f ∘ c.symm) c.target from fun _ ha _ hb h' =>
      c.symm.injOn ha hb (f.injective h')) hh
  have hx : x ∈ e.target := by
    have h1 := e.map_source (hs.symm ▸ c.map_source hy)
    rwa [he,Function.comp_apply,c.left_inv hy,show f y = x from f.apply_symm_apply _] at h1
  have hz : e.symm x ∈ c.target := hs ▸ e.map_target hx
  have hi := sheet_inverse e hx (by rw [he];exact hh _ hz)
  have hi' := (contMDiffOn_chart_symm (I := 𝓘(ℂ,ℂ)) (n := ω) (x := y)).contMDiffAt
    (c.open_target.mem_nhds hz)
  refine (hi'.comp x hi).congr_of_eventuallyEq ?_
  filter_upwards [e.open_target.mem_nhds hx] with m hm
  have h' := e.right_inv hm
  rw [he] at h'
  exact (Equiv.symm_apply_eq _).mpr h'.symm

theorem iso_of_single [T2Space Y] [CompactSpace Y] [T2Space M] [ConnectedSpace M]
    (h : ∀ y, schlicht f y) (hs : (singletons f).Nonempty) :
    ∃ e : Y ≃ₘ^ω⟮𝓘(ℂ,ℂ),𝓘(ℂ,ℂ)⟯ M, (e : Y → M) = f := by
  have hh : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω f := fun y => (h y).1
  let e := Equiv.ofBijective f
    (bijective_of_single hh.continuous (schlicht_open h) (fun y => (h y).2) hs)
  exact ⟨{ toEquiv := e
           contMDiff_toFun := hh
           contMDiff_invFun := schlicht_inverse e hh },rfl⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
