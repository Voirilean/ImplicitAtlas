import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverCylinder

noncomputable section
open scoped Topology Real
open Set Filter TopologicalSpace
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] [T2Space E] [T2Space X]
  [CompactSpace E] {p : E → X} {s : ℂ → E} {x : X}

theorem ring_connected {a b : ℝ} (ha : 0 ≤ a) (hb : a < b) :
    IsConnected (ringDomain a b) := by
  have he : Complex.exp '' (Complex.exp ⁻¹' ringDomain a b) = ringDomain a b := by
    refine Subset.antisymm (image_preimage_subset _ _) ?_
    intro z hz
    have he := Complex.exp_log (ringDomain_nonzero ha hz)
    exact ⟨_,show Complex.log z ∈ Complex.exp ⁻¹' ringDomain a b by
      rw [mem_preimage,he];exact hz,he⟩
  rw [← he]
  exact (show IsConnected (Complex.exp ⁻¹' ringDomain a b) from
    ⟨ring_log_nonempty ha hb,(ring_log_convex a b).isPreconnected⟩).image _
      Complex.continuous_exp.continuousOn

theorem basis_ring {U : Set ℂ} (hu : U ∈ 𝓝[≠] (0 : ℂ)) :
    ∃ r > 0, ringDomain 0 r ⊆ U ∧ ringDomain 0 r ∈ 𝓝[≠] (0 : ℂ) := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhdsWithin_iff.mp hu
  have he : ringDomain 0 r = Metric.ball (0 : ℂ) r ∩ {0}ᶜ := by
    ext z
    simp [ringDomain,mem_ball_zero_iff,norm_pos_iff,and_comm]
  exact ⟨r,hr,he ▸ h,by rw [he,inter_comm];exact inter_mem_nhdsWithin _ (Metric.ball_mem_nhds _ hr)⟩

/-- A punctured inverse branch above a convergent point has a unique end.
Only properness near the fibre, its finiteness and connected punctured
neighbourhoods are needed. -/
theorem end_limit (hp : Continuous p) (hx : (p ⁻¹' {x}).Finite)
    (hf : Tendsto (p ∘ s) (𝓝[≠] (0 : ℂ)) (𝓝 x))
    (hs : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ContinuousAt s z) :
    ∃ a, p a = x ∧ Tendsto s (𝓝[≠] (0 : ℂ)) (𝓝 a) := by
  let l := map s (𝓝[≠] (0 : ℂ))
  obtain ⟨a,_,hcl⟩ := isCompact_univ (f := l) (le_principal_iff.mpr univ_mem)
  haveI : (𝓝 a ⊓ l).NeBot := hcl
  have hp' : Tendsto p l (𝓝 x) := by
    intro S hS
    exact hf hS
  have he := tendsto_nhds_unique ((hp.tendsto a).mono_left (inf_le_left (b := l)))
    (hp'.mono_left inf_le_right)
  refine ⟨a,he,?_⟩
  intro U hU
  let D := (p ⁻¹' {x}) \ {a}
  have hD : IsClosed D := (hx.diff (t := {a})).isClosed
  have hM : a ∈ Dᶜ := fun h => h.2 rfl
  obtain ⟨K,hK,hak,hsub⟩ := exists_compact_subset (isOpen_interior.inter hD.isOpen_compl)
    (show a ∈ interior U ∩ Dᶜ from ⟨mem_interior_iff_mem_nhds.mpr hU,hM⟩)
  have hk := (hK.inter_right (isOpen_interior (s := K)).isClosed_compl).image hp
  have hxo : x ∈ (p '' (K \ interior K))ᶜ := by
    rintro ⟨y,⟨hy,hy'⟩,he'⟩
    exact (hsub hy).2 ⟨he',fun h => hy' ((show y = a from h).symm ▸ hak)⟩
  obtain ⟨r,hr,hh,hn⟩ := basis_ring (inter_mem hs (hf (hk.isClosed.isOpen_compl.mem_nhds hxo)))
  have hc := (ring_connected le_rfl hr).isPreconnected.image s
    (fun z hz => (show ContinuousAt s z from (hh hz).1).continuousWithinAt)
  have hss : s '' ringDomain 0 r ⊆ interior K ∪ Kᶜ := by
    rintro _ ⟨z,hz,rfl⟩
    by_cases h : s z ∈ K
    · exact Or.inl (Classical.byContradiction fun h' => (hh hz).2 ⟨s z,⟨h,h'⟩,rfl⟩)
    exact Or.inr h
  have him : s '' ringDomain 0 r ∈ l := image_mem_map hn
  obtain ⟨_,⟨w,hw,rfl⟩,hw'⟩ := Filter.nonempty_of_mem
    (show (s '' ringDomain 0 r ∩ interior K) ∈ 𝓝 a ⊓ l from
      inter_mem (mem_inf_of_right him) (mem_inf_of_left (isOpen_interior.mem_nhds hak)))
  apply mem_of_superset hn
  intro z hz
  have hkz : s z ∈ K := by
    by_contra h
    obtain ⟨_,_,h1,h2⟩ := hc _ _ isOpen_interior hK.isClosed.isOpen_compl hss
      ⟨s w,⟨w,hw,rfl⟩,hw'⟩ ⟨s z,⟨z,hz,rfl⟩,h⟩
    exact h2 (interior_subset h1)
  exact (show s z ∈ U from interior_subset (hsub hkz).1)

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
