import Mathlib

noncomputable section
open scoped Topology
open Set Filter TopologicalSpace

namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

namespace Covers

variable {E Y I : Type*} [TopologicalSpace E] [TopologicalSpace Y]
  [TopologicalSpace I] [DiscreteTopology I] [Nonempty I]

/-- Construct a trivialization from an enumeration of disjoint inverse branches. -/
theorem trivialize {p : E → Y} (hp : Continuous p) (s : I → Y → E)
    (U : Set Y) (ho : IsOpen U)
    (hs : ∀ z ∈ U, (∀ i, ContinuousAt (s i) z ∧ p (s i z) = z ∧
      ∀ᶠ w in 𝓝 (s i z), s i (p w) = w) ∧
      Function.Injective (fun i => s i z) ∧ ∀ x, p x = z → ∃ i, s i z = x) :
    ∃ T : Trivialization I p, T.baseSet = U := by
  classical
  have he : ∀ x, ∃ i, p x ∈ U → s i (p x) = x := by
    intro x
    by_cases h : p x ∈ U
    · obtain ⟨i,hi⟩ := (hs _ h).2.2 x rfl
      exact ⟨i,fun _ => hi⟩
    exact ⟨Classical.choice (inferInstance : Nonempty I),fun hx => False.elim (h hx)⟩
  choose k hk using he
  have hp' : ∀ y ∈ U, ∀ i, p (s i y) = y := fun y hy i => ((hs y hy).1 i).2.1
  have hki : ∀ y ∈ U, ∀ i, k (s i y) = i := by
    intro y hy i
    apply (hs y hy).2.1
    have hh := hk (s i y) (by rw [hp' y hy];exact hy)
    rw [hp' y hy] at hh
    exact hh
  have hc : ContinuousOn k (p ⁻¹' U) := by
    intro x hx
    have he' : ∀ᶠ w in 𝓝 x, s (k x) (p w) = w := by
      have h := ((hs _ hx).1 (k x)).2.2
      rwa [hk x hx] at h
    apply ContinuousAt.continuousWithinAt
    apply (continuousAt_const (y := k x)).congr
    filter_upwards [he',hp.continuousAt (ho.mem_nhds hx)] with w hw hw'
    exact ((hs (p w) hw').2.1 (show s (k w) (p w) = s (k x) (p w) from
      (hk w hw').trans hw.symm)).symm
  have hi : ContinuousOn (fun q : Y × I => s q.2 q.1) (U ×ˢ Set.univ) := by
    rintro ⟨y,i⟩ ⟨hy,_⟩
    let H := (show ContinuousAt (s i) y from ((hs y hy).1 i).1)
    apply ContinuousAt.continuousWithinAt
    apply (H.comp (continuous_fst.continuousAt (x := (y,i)))).congr
    filter_upwards [((isOpen_discrete ({i} : Set I)).preimage continuous_snd).mem_nhds
      (show (y,i) ∈ (Prod.snd : Y × I → I) ⁻¹' {i} from rfl)] with q hq
    exact congrArg (fun j => s j q.1) (show i = q.2 from Eq.symm hq)
  refine ⟨
    { toFun := fun x => (p x,k x)
      invFun := fun q => s q.2 q.1
      source := p ⁻¹' U
      target := U ×ˢ Set.univ
      map_source' := fun _ hx => ⟨hx,mem_univ _⟩
      map_target' := fun q hq => by
        change p (s q.2 q.1) ∈ U
        rw [hp' q.1 hq.1]
        exact hq.1
      left_inv' := fun x hx => hk x hx
      right_inv' := fun q hq => Prod.ext (hp' q.1 hq.1 q.2) (hki q.1 hq.1 q.2)
      open_source := ho.preimage hp
      open_target := ho.prod isOpen_univ
      continuousOn_toFun := hp.continuousOn.prod hc
      continuousOn_invFun := hi
      baseSet := U
      open_baseSet := ho
      source_eq := rfl
      target_eq := rfl
      proj_toFun := fun _ _ => rfl },rfl⟩

end Covers

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
