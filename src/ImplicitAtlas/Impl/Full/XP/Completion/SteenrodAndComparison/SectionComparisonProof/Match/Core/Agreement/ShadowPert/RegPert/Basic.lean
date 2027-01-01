import ImplicitAtlas.Specs.Full.XP.Completion.SectionMatchShadowPertParts
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.RegPert.Cutoff
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.RegPert.Collar
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.RegPert.Transversality

open Bundle
open scoped Manifold ContDiff

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.RegPert

private theorem smoothNull_zero
    {B : Type} [TopologicalSpace B] {n r : ℕ}
    [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)] :
    VFC.smoothNull (n := n) (r := r) (E := E) (fun _ => 0) := by
  intro b e K _ hKt hKb k
  let c := chartAt (VFC.Rn n) b
  let tr := trivializationAt (VFC.Rn r) E e
  have hopen : IsOpen (c.target ∩ c.symm ⁻¹' tr.baseSet) :=
    c.continuousOn_symm.isOpen_inter_preimage c.open_target tr.open_baseSet
  have hzero : ∀ u ∈ K, iteratedFDeriv ℝ k (fun v : VFC.Rn n =>
      (tr (TotalSpace.mk' (VFC.Rn r) (c.symm v) ((0 : VFC.Sec n r E) (c.symm v)))).2) u = 0 := by
    intro u hu
    have hmem : u ∈ c.target ∩ c.symm ⁻¹' tr.baseSet := ⟨hKt hu, hKb u hu⟩
    have heq : (fun v : VFC.Rn n =>
        (tr (TotalSpace.mk' (VFC.Rn r) (c.symm v) ((0 : VFC.Sec n r E) (c.symm v)))).2) =ᶠ[nhds u]
        (fun _ : VFC.Rn n => (0 : VFC.Rn r)) := by
      filter_upwards [hopen.mem_nhds hmem] with v hv
      exact (tr.linear ℝ hv.2).map_zero
    have hzero_ev : ∀ m : ℕ,
        iteratedFDeriv ℝ m (fun v : VFC.Rn n =>
          (tr (TotalSpace.mk' (VFC.Rn r) (c.symm v) ((0 : VFC.Sec n r E) (c.symm v)))).2)
          =ᶠ[nhds u] (fun _ => 0) := by
      intro m
      induction m with
      | zero =>
        filter_upwards [heq] with v hv
        apply ContinuousMultilinearMap.ext
        intro w
        rw [iteratedFDeriv_zero_apply]
        exact hv
      | succ m ih =>
        have hfd : fderiv ℝ (iteratedFDeriv ℝ m (fun v : VFC.Rn n =>
            (tr (TotalSpace.mk' (VFC.Rn r) (c.symm v) ((0 : VFC.Sec n r E) (c.symm v)))).2))
            =ᶠ[nhds u] (fun _ => 0) := by
          filter_upwards [ih.fderiv (𝕜 := ℝ)] with v hv
          rw [hv]
          exact fderiv_const_apply 0
        filter_upwards [hfd] with v hv
        apply ContinuousMultilinearMap.ext
        intro w
        rw [iteratedFDeriv_succ_apply_left, hv]
        rfl
    exact (hzero_ev k).eq_of_nhds
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards with _ u hu
  rw [hzero u hu, dist_self]
  exact hε

private theorem relative_cylinder_gen
    {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ}
    [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
    {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
    [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
    (s : VFC.Sec n r E) (hs : IsCompact (VFC.zeros s))
    (W : VFC.Windows (VFC.zeros s)) (p q : VFC.Sec n r E)
    (hp : VFC.localized s p W.val) (hq : VFC.localized s q W.val) :
    ∃ P : ℝ → VFC.Sec n r E, VFC.Collared s p q W.val P := by
  obtain ⟨Q, K, hK, hKW, hzK, hQK, hQp, hQq, hQsm⟩ :=
    smooth_collar_extension_gen s hs W p q hp hq
  have hD := transverse_off_cylinder_core_gen s W p q hp hq Q K hzK hQK hQp hQq
  obtain ⟨L, β, hL, hLsub, hβsm, hβnn, hβone, hβzero⟩ :=
    cylinder_core_cutoff_gen (n := n) K W.val hK W.property.1 hKW
  obtain ⟨N, G, hG⟩ := exists_spanning_on_compact (n := n) (r := r) (E := E) (Prod.snd '' L) (hL.image continuous_snd)
  obtain ⟨F, hFeq, hFjoint, hFslice, hFzero⟩ :=
    cylinder_affine_family_gen s Q hQsm β hβsm hβnn N G
  obtain ⟨a, ha⟩ :=
    cylinder_regular_parameter_gen s Q L β hL hβsm hβzero N G hG F ⟨hFeq, hFjoint⟩
  let P : ℝ → VFC.Sec n r E := F a
  have hPQ : ∀ (t : ℝ) (x : B), (t, x) ∉ L → P t x = Q t x := fun t x hnot =>
    (hFzero a t x (hβzero (t, x) hnot)).1
  refine ⟨P, ⟨1 / 8, by norm_num, by norm_num, ?_, ?_⟩, hFslice a,
    ⟨K ∪ Prod.snd '' L, ?_, ?_, ?_⟩, ?_⟩
  · intro t ht
    ext x
    have hnot : (t, x) ∉ L := fun h => by
      have := (hLsub h).1.1
      linarith [(show t ≤ 1 / 8 from ht)]
    show P t x = p x
    rw [hPQ t x hnot, hQp t (by linarith)]
  · intro t ht
    ext x
    have hnot : (t, x) ∉ L := fun h => by
      have := (hLsub h).1.2
      linarith [(show 1 - 1 / 8 ≤ t from ht)]
    show P t x = q x
    rw [hPQ t x hnot, hQq t (by linarith)]
  · exact hK.union (hL.image continuous_snd)
  · refine Set.union_subset hKW ?_
    rintro _ ⟨⟨t, x⟩, hxL, rfl⟩
    exact (hLsub hxL).2
  · intro t x hx
    have hxK : x ∉ K := fun h => hx (Or.inl h)
    have hnot : (t, x) ∉ L := fun h => hx (Or.inr ⟨(t, x), h, rfl⟩)
    show P t x = 0
    rw [hPQ t x hnot]
    exact hQK t x hxK
  · intro t ht x hx
    by_cases hpos : 0 < β (t, x)
    · exact ha t ht x hx hpos
    · have h0 : β (t, x) = 0 := le_antisymm (not_lt.mp hpos) (hβnn (t, x))
      have hout : (t, x) ∉ Set.Icc (1 / 4 : ℝ) (3 / 4) ×ˢ K := fun hmem => by
        have h1 := hβone (t, x) hmem
        linarith
      obtain ⟨hval, hder⟩ := hFzero a t x h0
      have hxQ : x ∈ VFC.zeros (s + Q t) := by
        change s x + Q t x = 0
        rw [← hval]
        exact hx
      rw [hder]
      exact hD t ht x hxQ hout

theorem proved :
    ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPertParts.RegularPerturbations := by
  intro B _ _ _ n r _ _ E _ _ _ _ _ _ _ s hs hreg
  refine ⟨?_, ?_⟩
  · intro W
    exact ⟨fun _ => 0, smoothNull_zero, fun _ => (VFC.localized_zero s W.val).2 hreg⟩
  · intro W p q hp hq
    exact relative_cylinder_gen s hs W p q hp hq

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SectionComparisonProof.Match.Core.Agreement.ShadowPert.RegPert
end
