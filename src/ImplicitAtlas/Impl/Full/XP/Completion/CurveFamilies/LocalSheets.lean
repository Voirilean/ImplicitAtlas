import Mathlib

noncomputable section
open scoped Topology
open Set Filter TopologicalSpace

namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

namespace Covers
variable {E Y I : Type*} [TopologicalSpace E] [TopologicalSpace Y]

/-- A local inverse remains an inverse on a neighbourhood of the section. -/
theorem single_sheet {p : E → Y} {x : E} {y : Y} (hxy : p x = y)
    (H : PartialHomeomorph E Y) (hx : x ∈ H.source) (he : p =ᶠ[𝓝 x] H) :
    ∃ s : Y → E, s y = x ∧ ContinuousAt s y ∧
      (∀ᶠ z in 𝓝 y, ContinuousAt s z ∧ p (s z) = z ∧ ∀ᶠ w in 𝓝 (s z), s (p w) = w) ∧
      (∀ᶠ w in 𝓝 x, s (p w) = w) := by
  have hv : H x = y := he.eq_of_nhds.symm.trans hxy
  have hy : y ∈ H.target := hv ▸ H.map_source hx
  have hi : ∀ᶠ w in 𝓝 x, H.symm (p w) = w := by
    filter_upwards [he,H.open_source.mem_nhds hx] with w hw hs
    rw [hw,H.left_inv hs]
  have hyx : H.symm y = x := by rw [← hv,H.left_inv hx]
  have ht : Tendsto H.symm (𝓝 y) (𝓝 x) := by
    have h := (H.continuousAt_symm hy).tendsto
    rwa [hyx] at h
  refine ⟨H.symm,hyx,H.continuousAt_symm hy,?_,hi⟩
  filter_upwards [H.open_target.mem_nhds hy,ht.eventually he,
    ht.eventually (eventually_eventually_nhds.mpr hi)] with z hz hz' hh
  exact ⟨H.continuousAt_symm hz,hz'.trans (H.right_inv hz),hh⟩

theorem all_sheets [CompactSpace E] [T2Space E] [T2Space Y] [Finite I]
    {p : E → Y} (hp : Continuous p) (y : Y) (q : I → E) (hq : Function.Injective q)
    (hy : ∀ i, p (q i) = y) (hy' : ∀ x, p x = y → ∃ i, q i = x)
    (hl : ∀ i, ∃ H : PartialHomeomorph E Y, q i ∈ H.source ∧ p =ᶠ[𝓝 (q i)] H) :
    ∃ (s : I → Y → E) (U : Set Y), IsOpen U ∧ y ∈ U ∧ (∀ i, s i y = q i) ∧
      ∀ z ∈ U, (∀ i, ContinuousAt (s i) z ∧ p (s i z) = z ∧
        ∀ᶠ w in 𝓝 (s i z), s i (p w) = w) ∧
        Function.Injective (fun i => s i z) ∧ ∀ x, p x = z → ∃ i, s i z = x := by
  classical
  choose H hH hH' using hl
  choose s hs hc hs' hi using fun i => single_sheet (hy i) (H i) (hH i) (hH' i)
  let V := interior {x | ∃ i, s i (p x) = x}
  have hclosed := (isOpen_interior.isClosed_compl.isCompact.image hp :
    IsCompact (p '' Vᶜ)).isClosed
  have hne : y ∉ p '' Vᶜ := by
    rintro ⟨x,hx,he⟩
    obtain ⟨i,rfl⟩ := hy' x he
    exact hx (mem_interior_iff_mem_nhds.mpr ((hi i).mono fun x h => ⟨i,h⟩))
  have hinj : ∀ᶠ z in 𝓝 y, Function.Injective (fun i => s i z) := by
    have ha : ∀ᶠ z in 𝓝 y, ∀ i j, i ≠ j → s i z ≠ s j z := by
      refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
      by_cases h : i = j
      · exact Eventually.of_forall (fun _ h' => False.elim (h' h))
      have hn : s i y ≠ s j y := by rw [hs,hs];exact hq.ne h
      have hh : ∀ᶠ z in 𝓝 y, s i z ≠ s j z :=
        (isClosed_eq continuous_fst continuous_snd).isOpen_compl.mem_nhds hn |>
          ((hc i).prod (hc j))
      exact hh.mono (fun _ h' _ => h')
    exact ha.mono fun _ h i j he => Classical.byContradiction fun h' => h i j h' he
  obtain ⟨U,hU,ho,hu⟩ := mem_nhds_iff.mp
    (inter_mem (hclosed.isOpen_compl.mem_nhds hne) ((eventually_all.mpr hs').and hinj))
  refine ⟨s,U,ho,hu,hs,fun z hz => ⟨(hU hz).2.1,(hU hz).2.2,?_⟩⟩
  intro x hx
  have hv : x ∈ V := Classical.byContradiction fun h => (hU hz).1 ⟨x,h,hx⟩
  rw [← hx]
  have h := interior_subset hv
  exact h
end Covers

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
