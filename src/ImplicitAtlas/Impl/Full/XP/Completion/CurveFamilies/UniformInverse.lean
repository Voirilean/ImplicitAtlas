import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Triangular

/-! Fibrewise injectivity and coverage on a uniform parameter neighbourhood. -/
noncomputable section
open Set Metric Filter
open scoped Topology ContDiff
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Shrink
variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {G : E × V → E} {x : E}

variable {S K : Set E}

theorem injective (hc : IsCompact S) (ha : ∀ x ∈ S, AnalyticAt ℂ G (x,0))
    (he : ∀ x ∈ S, ∀ᶠ u in 𝓝 x, G (u,0) = u) :
    ∀ᶠ v in 𝓝 (0 : V), InjOn (fun u => G (u,v)) S := by
  have h : ∀ᶠ v in 𝓝 (0 : V), ∀ u ∈ S, ∀ w ∈ S, G (u,v) = G (w,v) → u = w := by
    refine uniform₂ hc hc (fun u w v => G (u,v) = G (w,v) → u = w) ?_
    intro u hu w hw
    have h₁ : ContinuousAt (fun p : (E × E) × V => (p.1.1,p.2)) ((u,w),0) :=
      (continuousAt_fst.comp continuousAt_fst).prod continuousAt_snd
    have h₂ : ContinuousAt (fun p : (E × E) × V => (p.1.2,p.2)) ((u,w),0) :=
      (continuousAt_snd.comp continuousAt_fst).prod continuousAt_snd
    by_cases h : u = w
    · subst w
      obtain ⟨H,hs,hH,_⟩ := local_inverse (ha u hu) (he u hu)
      filter_upwards [h₁ (H.open_source.mem_nhds hs),h₂ (H.open_source.mem_nhds hs)]
        with p hp hq heq
      exact congrArg Prod.fst (H.injOn hp hq (by rw [hH,hH];exact Prod.ext heq rfl))
    have hn : G (u,0) ≠ G (w,0) := by rw [(he u hu).self_of_nhds,(he w hw).self_of_nhds];exact h
    have h₃ := ((ha u hu).continuousAt.comp (f := fun p : (E × E) × V => (p.1.1,p.2)) h₁).prod ((ha w hw).continuousAt.comp (f := fun p : (E × E) × V => (p.1.2,p.2)) h₂)
    filter_upwards [h₃ (isClosed_diagonal.isOpen_compl.mem_nhds hn)] with p hp heq
    exact (hp heq).elim
  exact h.mono fun _ hv _ hu _ hw => hv _ hu _ hw

theorem covers (hc : IsCompact K) (ho : IsOpen S) (hk : K ⊆ S)
    (ha : ∀ x ∈ K, AnalyticAt ℂ G (x,0)) (he : ∀ x ∈ K, ∀ᶠ u in 𝓝 x, G (u,0) = u) :
    ∀ᶠ v in 𝓝 (0 : V), ∀ u ∈ K, ∃ w ∈ S, G (w,v) = u := by
  refine uniform hc (fun u v => ∃ w ∈ S, G (w,v) = u) ?_
  intro u hu
  obtain ⟨H,hs,hH,h0⟩ := local_inverse (ha u hu) (he u hu)
  have ht := H.map_source hs
  rw [h0] at ht
  have h₁ : H.symm (u,0) = (u,0) := by simpa only [h0] using H.left_inv hs
  have h₂ : (H.symm (u,0)).1 ∈ S := by rw [h₁];exact hk hu
  filter_upwards [H.open_target.mem_nhds ht,
    (continuousAt_fst.comp (H.symm.continuousAt ht)) (ho.mem_nhds h₂)] with p hp hmem
  have h := H.right_inv hp
  rw [hH] at h
  refine ⟨(H.symm p).1,hmem,?_⟩
  change G ((H.symm p).1,p.2) = p.1
  have he₂ : (H.symm p).2 = p.2 := (congrArg Prod.snd h : (G (H.symm p),(H.symm p).2).2 = p.2)
  rw [← he₂,Prod.mk.eta]
  exact congrArg Prod.fst h

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Shrink
