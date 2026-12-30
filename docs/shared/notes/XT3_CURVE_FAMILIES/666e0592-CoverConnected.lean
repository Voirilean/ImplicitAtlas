import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverTarget

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers


variable {M Y K : Type} [TopologicalSpace M] [TopologicalSpace Y]
  (A : Set M) (D : K → Set M) (f : M → Y) (H : K → Set Y)

/-- The whole correspondence above a point lies in the chosen set. -/
def inside (U : Set Y) := {x | (x ∈ A → f x ∈ U) ∧ ∀ k, x ∈ D k → H k ⊆ U}

theorem inside_open [Finite K] (hA : IsClosed A) (hD : ∀ k, IsClosed (D k))
    (hf : ContinuousOn f A) {U : Set Y} (ho : IsOpen U) :
    IsOpen (inside A D f H U) := by
  have hp : IsOpen {x | x ∈ A → f x ∈ U} := by
    have he : {x | x ∈ A → f x ∈ U} = (A ∩ f ⁻¹' Uᶜ)ᶜ := by
      ext x
      simp
    rw [he]
    exact (hf.preimage_isClosed_of_isClosed hA ho.isClosed_compl).isOpen_compl
  have hd : ∀ k, IsOpen {x | x ∈ D k → H k ⊆ U} := by
    intro k
    by_cases h : H k ⊆ U
    · simpa only [h,imp_true_iff,setOf_true] using (isOpen_univ : IsOpen (univ : Set M))
    simp only [h,imp_false]
    exact (hD k).isOpen_compl
  have he : inside A D f H U = {x | x ∈ A → f x ∈ U} ∩ ⋂ k, {x | x ∈ D k → H k ⊆ U} := by
    ext x
    simp only [inside,mem_setOf_eq,mem_inter_iff,mem_iInter]
  rw [he]
  exact hp.inter (isOpen_iInter_of_finite hd)

omit [TopologicalSpace M] [TopologicalSpace Y] in
theorem inside_cover
    (hAD : ∀ k x, x ∈ A → x ∈ D k → f x ∈ H k)
    (hDD : ∀ k l x, x ∈ D k → x ∈ D l → (H k ∩ H l).Nonempty)
    {U V : Set Y} (huv : univ ⊆ U ∪ V) (hd : Disjoint U V)
    (hs : ∀ k, H k ⊆ U ∨ H k ⊆ V) :
    univ ⊆ inside A D f H U ∪ inside A D f H V := by
  intro x _
  by_cases h : ∃ k, x ∈ D k ∧ H k ⊆ U
  · obtain ⟨k,hx,hk⟩ := h
    refine Or.inl ⟨fun ha => hk (hAD k x ha hx),?_⟩
    intro l hl
    obtain ⟨y,hy,hz⟩ := hDD k l x hx hl
    exact (hs l).resolve_right fun h' => disjoint_left.mp hd (hk hy) (h' hz)
  have hm : ∀ k, x ∈ D k → H k ⊆ V :=
    fun k hx => (hs k).resolve_left fun hk => h ⟨k,hx,hk⟩
  by_cases h' : x ∈ A → f x ∈ V
  · exact Or.inr ⟨h',hm⟩
  push_neg at h'
  exact Or.inl ⟨fun _ => (huv (mem_univ (f x))).resolve_right h'.2,
    fun k hx => False.elim (h'.2 (hm k hx (hAD k x h'.1 hx)))⟩

omit [TopologicalSpace M] [TopologicalSpace Y] in
theorem inside_all (hD : ∀ k, (D k).Nonempty)
    (hy : univ ⊆ f '' A ∪ ⋃ k, H k) {U : Set Y} (h : univ ⊆ inside A D f H U) :
    univ ⊆ U := by
  intro y h'
  rcases hy h' with ⟨x,hx,rfl⟩ | h'
  · exact (h (mem_univ _)).1 hx
  obtain ⟨k,hk⟩ := mem_iUnion.mp h'
  obtain ⟨x,hx⟩ := hD k
  exact (h (mem_univ x)).2 k hx hk

theorem connected_transport [ConnectedSpace M] [Nonempty Y] [Finite K]
    (hA : IsClosed A) (hD : ∀ k, IsClosed (D k)) (hf : ContinuousOn f A)
    (hK : ∀ k, (D k).Nonempty) (hH : ∀ k, IsConnected (H k))
    (hm : univ ⊆ A ∪ ⋃ k, D k) (hy : univ ⊆ f '' A ∪ ⋃ k, H k)
    (hAD : ∀ k x, x ∈ A → x ∈ D k → f x ∈ H k)
    (hDD : ∀ k l x, x ∈ D k → x ∈ D l → (H k ∩ H l).Nonempty) :
    ConnectedSpace Y := by
  have hp : IsPreconnected (univ : Set Y) := by
    apply isPreconnected_iff_subset_of_disjoint.mpr
    intro U V hU hV huv hd
    have hd' : Disjoint U V := disjoint_iff_inter_eq_empty.mpr (by simpa using hd)
    have hs : ∀ k, H k ⊆ U ∨ H k ⊆ V := by
      intro k
      refine isPreconnected_iff_subset_of_disjoint.mp (hH k).2 U V hU hV
        ((subset_univ _).trans huv) ?_
      rw [disjoint_iff_inter_eq_empty.mp hd',inter_empty]
    have hd'' : Disjoint (inside A D f H U) (inside A D f H V) := by
      apply disjoint_left.mpr
      intro x hx hx'
      rcases hm (mem_univ x) with ha|hl
      · exact disjoint_left.mp hd' (hx.1 ha) (hx'.1 ha)
      obtain ⟨k,hk⟩ := mem_iUnion.mp hl
      obtain ⟨y,hy⟩ := (hH k).1
      exact disjoint_left.mp hd' (hx.2 k hk hy) (hx'.2 k hk hy)
    have h := isPreconnected_iff_subset_of_disjoint.mp isPreconnected_univ _ _
      (inside_open A D f H hA hD hf hU) (inside_open A D f H hA hD hf hV)
      (inside_cover A D f H hAD hDD huv hd' hs)
      (by rw [disjoint_iff_inter_eq_empty.mp hd'',inter_empty])
    exact h.imp (inside_all A D f H hK hy) (inside_all A D f H hK hy)
  exact { toPreconnectedSpace := ⟨hp⟩, toNonempty := inferInstance }

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
