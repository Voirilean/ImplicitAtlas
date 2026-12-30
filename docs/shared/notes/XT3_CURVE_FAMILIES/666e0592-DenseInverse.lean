import Mathlib

noncomputable section
open scoped Topology
open Set Filter TopologicalSpace

namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

/-- The inverse of a continuous bijection is continuous if it is so on a dense
stratum with dense inverse image, and that stratum is locally connected even at
the missing points. No compactness of the whole source is required. -/
theorem inverse_of_dense {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    (f : X ≃ Y) (hf : Continuous f) (S : Set Y)
    (hk : ∀ x : X, ∀ U ∈ 𝓝 x, ∃ K, IsCompact K ∧ K ∈ 𝓝 x ∧ K ⊆ U)
    (hd : Dense S) (hd' : Dense (f ⁻¹' S))
    (hl : ∀ y ∉ S, ∀ U ∈ 𝓝 y, ∃ V ∈ 𝓝 y, V ⊆ U ∧ IsPreconnected (V ∩ S))
    (hc : ∀ y ∈ S, ContinuousAt f.symm y) :
    Continuous f.symm := by
  apply continuous_iff_continuousAt.mpr
  intro y
  by_cases hys : y ∈ S
  · exact hc _ hys
  intro A hA
  obtain ⟨K,hK,hx,hKA⟩ := hk _ A hA
  have hclosed := (hK.image hf).isClosed
  have hbound := ((hK.inter_right (isOpen_interior (s := K)).isClosed_compl).image hf).isClosed
  have hy : y ∈ (f '' (K \ interior K))ᶜ := by
    rintro ⟨x,⟨_,hn⟩,rfl⟩
    exact hn (mem_interior_iff_mem_nhds.mpr (by simpa using hx))
  obtain ⟨V,hV,hVU,hconn⟩ := hl _ hys _ (hbound.isOpen_compl.mem_nhds hy)
  have hz : ∀ z ∈ V ∩ S, z ∈ f '' K → z ∈ interior (f '' K) := by
    rintro _ ⟨hv,hs⟩ ⟨x,hk,rfl⟩
    have hi : x ∈ interior K := by
      by_contra hn
      exact hVU hv ⟨x,⟨hk,hn⟩,rfl⟩
    apply mem_interior_iff_mem_nhds.mpr
    have ht : K ∈ 𝓝 (f.symm (f x)) := by
      rw [f.symm_apply_apply]
      exact mem_interior_iff_mem_nhds.mp hi
    filter_upwards [hc _ hs ht] with z h
    exact ⟨f.symm z,h,f.apply_symm_apply z⟩
  have hvs : V ∩ S ⊆ f '' K := by
    have hm : f ⁻¹' V ∈ 𝓝 (f.symm y) := hf.continuousAt (by simpa using hV)
    obtain ⟨x,⟨hxV,hxK⟩,hxS⟩ :=
      mem_closure_iff_nhds.mp (hd' (f.symm y)) _ (inter_mem hm hx)
    have ht : (V ∩ S ∩ interior (f '' K)).Nonempty :=
      ⟨f x,⟨hxV,hxS⟩,hz _ ⟨hxV,hxS⟩ ⟨x,hxK,rfl⟩⟩
    have hsub : V ∩ S ⊆ interior (f '' K) ∪ (f '' K)ᶜ :=
      fun z hz' => (em (z ∈ f '' K)).imp (hz z hz') id
    intro z h
    by_contra hn
    obtain ⟨w,_,hi,hout⟩ := hconn _ _ isOpen_interior hclosed.isOpen_compl hsub ht ⟨z,h,hn⟩
    exact hout (interior_subset hi)
  change f.symm ⁻¹' A ∈ 𝓝 y
  filter_upwards [isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hV)] with z hz'
  have hc' : z ∈ closure (V ∩ S) := by
    apply mem_closure_iff_nhds.mpr
    intro W hW
    obtain ⟨t,⟨ht,hv⟩,hs⟩ := mem_closure_iff_nhds.mp (hd z) _
      (inter_mem hW (mem_interior_iff_mem_nhds.mp hz'))
    exact ⟨t,ht,hv,hs⟩
  obtain ⟨x,hx',rfl⟩ := closure_minimal hvs hclosed hc'
  exact (show f.symm (f x) ∈ A by rw [f.symm_apply_apply]; exact hKA hx')

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
