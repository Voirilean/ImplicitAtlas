import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverMer

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.DM.Impl.Deformation
open ImplicitAtlas.Full.DM.Impl.Deformation.SchifferPoints
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ,ℂ) ω M] [CompactSpace M] [ConnectedSpace M]

omit [T2Space M] [IsManifold 𝓘(ℂ,ℂ) ω M] [CompactSpace M] [ConnectedSpace M] in
theorem order_regular {k : ℤ} {N : M →₀ ℤ} {f : M → ℂ}
    (h : HasDiv k f N) (x : M) (ha : AnalyticAt ℂ (coeff k f x) (chartAt ℂ x x)) :
    0 ≤ N x ∧ (N x ≠ 0 ↔ f x = 0) := by
  obtain ⟨u,hu,hu0,he⟩ := h x
  have hn : 0 ≤ N x := by
    refine order_le ha hu hu0 ?_
    simpa only [zpow_zero,one_mul] using he
  let c := chartAt ℂ x x
  have h1 : coeff k f x =ᶠ[𝓝[≠] c] fun z => (z-c)^(N x).toNat * u z := by
    filter_upwards [he] with z hz
    rw [hz,← zpow_natCast,Int.toNat_of_nonneg hn]
  have h2 := tendsto_nhds_unique_of_eventuallyEq
    (ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    ((((continuousAt_id.sub continuousAt_const).pow (N x).toNat).mul
      hu.continuousAt).tendsto.mono_left nhdsWithin_le_nhds) h1
  change coeff k f x c = (c-c)^(N x).toNat * u c at h2
  rw [show c = chartAt ℂ x x from rfl,coeff_cen,sub_self] at h2
  refine ⟨hn,?_⟩
  by_cases hx : N x = 0
  · simp [hx,h2,hu0]
  have hne : (N x).toNat ≠ 0 := by omega
  simp [hx,h2,zero_pow hne]

omit [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ,ℂ) ω M] [CompactSpace M] [ConnectedSpace M] in
theorem count_divisor (N : M →₀ ℤ) (p : M) (hn : ∀ x, x ≠ p → 0 ≤ N x) :
    ∃ S : Finset M, (∀ x, x ∈ S ↔ x ≠ p ∧ N x ≠ 0) ∧
      (S.card : ℤ) ≤ deg N - N p ∧ (S = ∅ → deg N = N p) := by
  classical
  let S := N.support.erase p
  have he : ∀ x, x ∈ S ↔ x ≠ p ∧ N x ≠ 0 := by simp [S,Finset.mem_erase]
  have hs : deg N = (∑ x ∈ S, N x) + N p := by
    change (∑ x ∈ N.support, N x) = _
    by_cases h : p ∈ N.support
    · exact (Finset.sum_erase_add _ _ h).symm
    have hp : N p = 0 := by simpa using h
    rw [show S = N.support from Finset.erase_eq_of_not_mem h,hp,add_zero]
  refine ⟨S,he,?_,by intro h;simpa [h] using hs⟩
  rw [hs,add_sub_cancel_right]
  have h1 : (S.card : ℤ) = ∑ _ ∈ S, (1:ℤ) := by simp
  rw [h1]
  apply Finset.sum_le_sum
  intro x hx
  obtain ⟨hx,h0⟩ := (he x).mp hx
  have h := hn x hx
  omega

variable {p : M} {f : M → ℂ} {d : ℕ}

theorem Pole.fibres (hf : Pole f p d) (t : ℂ) :
    ∃ S : Finset M, (∀ x, x ∈ S ↔ x ≠ p ∧ f x = t) ∧ S.card ≤ d ∧ S.Nonempty := by
  obtain ⟨N,hN,hp⟩ := (hf.translate t).divisor
  have hr : ∀ x, x ≠ p → 0 ≤ N x ∧ (N x ≠ 0 ↔ f x = t) := by
    intro x hx
    have ha : AnalyticAt ℂ (coeff 0 (fun y => f y - t) x) (chartAt ℂ x x) := by
      unfold coeff
      simpa using (hf.translate t).2.2 x hx
    simpa only [sub_eq_zero] using order_regular hN x ha
  obtain ⟨S,he,hc,hn⟩ := count_divisor N p (fun x hx => (hr x hx).1)
  have hd := hf.1
  have hz := degree_zero hN
  refine ⟨S,fun x => ?_,by omega,Finset.nonempty_iff_ne_empty.mpr (fun h => ?_)⟩
  · rw [he]
    exact and_congr_right fun hx => (hr x hx).2
  have := hn h
  omega

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
