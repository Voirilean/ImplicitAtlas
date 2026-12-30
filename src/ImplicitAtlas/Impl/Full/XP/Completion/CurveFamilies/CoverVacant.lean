import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverSpare

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers


variable {T : Type} [TopologicalSpace T] [T2Space T] [ChartedSpace ℂ T]

theorem open_infinite {U : Set T} (ho : IsOpen U) (hu : U.Nonempty) : U.Infinite := by
  obtain ⟨x,hx⟩ := hu
  intro h
  let c := chartAt ℂ x
  have h₀ := mem_chart_source ℂ x
  have he : (U \ {x})ᶜ ∈ 𝓝 x :=
    (h.diff (t := {x})).isClosed.isOpen_compl.mem_nhds fun h' => h'.2 rfl
  have hm : c.symm ⁻¹' (U ∩ (U \ {x})ᶜ) ∈ 𝓝 (c x) :=
    (c.continuousAt_symm (c.map_source h₀)).preimage_mem_nhds
      (by rw [c.left_inv h₀]; exact inter_mem (ho.mem_nhds hx) he)
  have hf : ∀ᶠ z in 𝓝[≠] c x, z = c x := by
    filter_upwards [nhdsWithin_le_nhds hm,
      nhdsWithin_le_nhds (c.open_target.mem_nhds (c.map_source h₀))] with z hz hz'
    have heq : c.symm z = x := by
      by_contra hn
      exact hz.2 ⟨hz.1,hn⟩
    exact (c.right_inv hz').symm.trans (congrArg c heq)
  obtain ⟨z,hz,hz'⟩ := (hf.and (show ∀ᶠ z in 𝓝[≠] c x, z ≠ c x from self_mem_nhdsWithin)).exists
  exact hz' hz

theorem many_points {U : Set T} (ho : IsOpen U) (hu : U.Nonempty) (n : ℕ) :
    ∃ q : Fin n → T, Function.Injective q ∧ ∀ j, q j ∈ U := by
  classical
  haveI : Infinite U := (open_infinite ho hu).to_subtype
  let e := Infinite.natEmbedding U
  refine ⟨fun j => (e j.val).val,?_,fun j => (e j.val).property⟩
  intro j k h
  exact Fin.ext (e.injective (Subtype.ext h))

theorem many_on_components {U : Set T} (ho : IsOpen U)
    (hm : ∀ x, ∃ y ∈ U, y ∈ connectedComponent x) (n : ℕ) :
    ∃ q : ConnectedComponents T × Fin n → T, Function.Injective q ∧
      ∀ j, q j ∈ U ∧ ConnectedComponents.mk (q j) = j.1 := by
  classical
  haveI : LocallyConnectedSpace T := ChartedSpace.locallyConnectedSpace ℂ _
  have h : ∀ c : ConnectedComponents T, ∃ u : Fin n → T, Function.Injective u ∧
      ∀ i, u i ∈ U ∧ ConnectedComponents.mk (u i) = c := by
    intro c
    obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨y,hy,hy'⟩ := hm x
    obtain ⟨u,hi,hu⟩ := many_points (ho.inter isOpen_connectedComponent) ⟨y,hy,hy'⟩ n
    exact ⟨u,hi,fun i => ⟨(hu i).1,ConnectedComponents.coe_eq_coe'.mpr (hu i).2⟩⟩
  choose u hi hu using h
  refine ⟨fun j => u j.1 j.2,?_,fun j => hu _ _⟩
  rintro ⟨c,i⟩ ⟨c',i'⟩ he
  have hc := (hu c i).2.symm.trans
    ((congrArg ConnectedComponents.mk he).trans (hu c' i').2)
  subst c'
  exact congrArg (Prod.mk c) (hi c he)

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
