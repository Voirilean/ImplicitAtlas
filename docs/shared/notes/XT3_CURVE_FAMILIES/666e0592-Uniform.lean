import Mathlib

/-! Uniform neighbourhoods along compact parameter slices. -/
noncomputable section
open scoped Topology
open Set Filter Metric
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Shrink
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {S : Set X} {y : Y}

theorem uniform (hc : IsCompact S) (P : X → Y → Prop)
    (h : ∀ x ∈ S, ∀ᶠ p in 𝓝 (x,y), P p.1 p.2) : ∀ᶠ u in 𝓝 y, ∀ x ∈ S, P x u := by
  have hloc : ∀ x ∈ S, ∃ W ∈ 𝓝 x, ∀ᶠ u in 𝓝 y, ∀ w ∈ W, P w u := by
    intro x hx
    have hxy := h x hx
    rw [nhds_prod_eq] at hxy
    obtain ⟨pa,hpa,pb,hpb,he⟩ := eventually_prod_iff.mp hxy
    refine ⟨{w | pa w},hpa,?_⟩
    filter_upwards [hpb] with u hu w hw
    exact he hw hu
  choose! W hW hWU using hloc
  obtain ⟨t,ht,hcover⟩ := hc.elim_nhds_subcover W hW
  have h₁ : ∀ᶠ u in 𝓝 y, ∀ x ∈ t, ∀ w ∈ W x, P w u :=
    (eventually_all_finset t).2 fun x hx => hWU x (ht x hx)
  filter_upwards [h₁] with u hu w hw
  obtain ⟨x,hx,hmem⟩ := mem_iUnion₂.mp (hcover hw)
  exact hu x hx w hmem

theorem uniform₂ {Z : Type*} [TopologicalSpace Z] {K : Set Z} (hc : IsCompact S)
    (hk : IsCompact K) (P : X → Z → Y → Prop)
    (h : ∀ x ∈ S, ∀ z ∈ K, ∀ᶠ p in 𝓝 ((x,z),y), P p.1.1 p.1.2 p.2) :
    ∀ᶠ u in 𝓝 y, ∀ x ∈ S, ∀ z ∈ K, P x z u := by
  have hu := uniform (y := y) (hc.prod hk) (fun x => P x.1 x.2)
    (fun x hx => h _ hx.1 _ hx.2)
  exact hu.mono fun _ h x hx z hz => h (x,z) ⟨hx,hz⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Shrink
