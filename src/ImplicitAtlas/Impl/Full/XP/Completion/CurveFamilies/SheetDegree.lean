import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.LocalSheets

noncomputable section
open scoped Topology
open Set Filter TopologicalSpace
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

namespace Covers
variable {E Y I : Type*} [TopologicalSpace E] [TopologicalSpace Y]

omit [TopologicalSpace E] [TopologicalSpace Y] in
theorem sheet_card (p : E → Y) (z : Y) (s : I → E) (hq : Function.Injective s)
    (hy : ∀ i, p (s i) = z) (hy' : ∀ x, p x = z → ∃ i, s i = x) :
    Nat.card {x : E // p x = z} = Nat.card I := by
  let f : I → {x : E // p x = z} := fun i => ⟨s i,hy i⟩
  have hf : Function.Bijective f := by
    refine ⟨fun i j he => hq (congrArg Subtype.val he),?_⟩
    rintro ⟨x,hx⟩
    obtain ⟨i,rfl⟩ := hy' x hx
    exact ⟨i,rfl⟩
  exact Nat.card_congr (Equiv.ofBijective f hf).symm

/-- The unramified sheet number is locally constant. -/
theorem sheet_number [CompactSpace E] [T2Space E] [T2Space Y]
    {p : E → Y} (hp : Continuous p) (y : Y) (hf : {x | p x = y}.Finite)
    (hl : ∀ x, p x = y → ∃ H : PartialHomeomorph E Y,
      x ∈ H.source ∧ p =ᶠ[𝓝 x] H) :
    ∀ᶠ z in 𝓝 y, Nat.card {x : E // p x = z} = Nat.card {x : E // p x = y} := by
  let I := {x : E // p x = y}
  haveI : Finite I := hf.to_subtype
  obtain ⟨s,U,ho,hy,_,hs⟩ := all_sheets hp y (Subtype.val : I → E) Subtype.val_injective
    Subtype.property (fun x hx => ⟨⟨x,hx⟩,rfl⟩) (fun x => hl x x.property)
  filter_upwards [ho.mem_nhds hy] with z hz
  obtain ⟨hc,hi,he⟩ := hs z hz
  exact sheet_card p z _ hi (fun i => (hc i).2.1) he

theorem constant_number {B : Set Y} (hB : IsPreconnected B) (d : Y → ℕ)
    (hd : ∀ y ∈ B, ∀ᶠ z in 𝓝 y, d z = d y) {a : Y} (ha : a ∈ B) :
    ∀ y ∈ B, d y = d a := by
  let U := {x | d x = d a}
  have h : B ⊆ interior U ∪ interior Uᶜ := by
    intro z hz
    by_cases he : d z = d a
    · exact .inl (mem_interior_iff_mem_nhds.mpr
        ((hd z hz).mono fun _ h' => h'.trans he))
    exact .inr (mem_interior_iff_mem_nhds.mpr
      ((hd z hz).mono fun _ h' h'' => he (h'.symm.trans h'')))
  have ha' : a ∈ interior U := mem_interior_iff_mem_nhds.mpr (hd a ha)
  intro y hy
  rcases h hy with hu | hv
  · exact (show y ∈ U from interior_subset hu)
  obtain ⟨w,_,hw,hw'⟩ := hB _ _ isOpen_interior isOpen_interior h ⟨a,ha,ha'⟩ ⟨y,hy,hv⟩
  exact False.elim (interior_subset hw' (interior_subset hw))

end Covers

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
