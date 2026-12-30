import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Uniform

/-! Uniform control of an incidence with the graph of a continuous map defined only on a closed locus. -/
noncomputable section
open Set Metric Filter
open scoped Topology ContDiff
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Shrink

variable {X Y B T : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace B] [TopologicalSpace T] [T2Space T]
    {f : X × B → T} {g : Y × B → T} {S : Set X} {K : Set Y} {L : Set (Y × B)} {c : B}

theorem graph (hs : IsCompact S) (hk : IsCompact K)
    (hf : ∀ x ∈ S, ContinuousAt f (x,c))
    (hl : ∀ y ∈ K, (y,c) ∉ L → ∀ᶠ p in 𝓝 (y,c), p ∉ L)
    (hg : ∀ y ∈ K, (y,c) ∈ L → ContinuousWithinAt g L (y,c))
    (P : X → B → Prop) (h : ∀ x ∈ S, ∀ y ∈ K, (y,c) ∈ L → f (x,c) = g (y,c) →
      ∀ᶠ p in 𝓝 (x,c), P p.1 p.2) :
    ∀ᶠ t in 𝓝 c, ∀ x ∈ S, ∀ y ∈ K, (y,t) ∈ L → f (x,t) = g (y,t) → P x t := by
  refine uniform₂ hs hk (fun x y t => (y,t) ∈ L → f (x,t) = g (y,t) → P x t) ?_
  intro x hx y hy
  let l := fun p : (X × Y) × B => (p.1.1,p.2)
  let r := fun p : (X × Y) × B => (p.1.2,p.2)
  have h₁ : Tendsto l (𝓝 ((x,y),c)) (𝓝 (x,c)) :=
    (continuousAt_fst.comp continuousAt_fst).tendsto.prod_mk_nhds continuousAt_snd.tendsto
  have h₂ : Tendsto r (𝓝 ((x,y),c)) (𝓝 (y,c)) :=
    (continuousAt_snd.comp continuousAt_fst).tendsto.prod_mk_nhds continuousAt_snd.tendsto
  by_cases hm : (y,c) ∈ L
  · by_cases he : f (x,c) = g (y,c)
    · exact (h₁.eventually (h x hx y hy hm he)).mono fun _ hp _ _ => hp
    obtain ⟨U,V,ho,ho',hu,hv,hd⟩ := t2_separation he
    have hf' := (hf x hx).preimage_mem_nhds (ho.mem_nhds hu)
    have hg' : ∀ᶠ p in 𝓝 (y,c), p ∈ L → g p ∈ V := eventually_nhdsWithin_iff.mp
      ((hg y hy hm).preimage_mem_nhdsWithin (ho'.mem_nhds hv))
    filter_upwards [h₁ hf',h₂.eventually hg'] with p hp hq hm' he'
    exact (Set.disjoint_left.mp hd hp (he'.symm ▸ hq hm')).elim
  exact (h₂.eventually (hl y hy hm)).mono fun _ hp hm' => (hp hm').elim

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Shrink
