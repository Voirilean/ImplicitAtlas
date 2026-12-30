import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverSample

noncomputable section
open scoped Topology unitInterval
open Set Filter TopologicalSpace
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Transport
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}
  {F : Type*} [TopologicalSpace F] [DiscreteTopology F]

variable {Y J : Type*} [TopologicalSpace Y]

theorem finite_grid [T2Space Y] [ChartedSpace ℂ Y] {K U : Set Y}
    (hc : IsCompact K) (ho : IsOpen U) (hs : K ⊆ U) :
    ∃ (t : Finset Y) (V W : ↥t → Set Y) (s : Finset Y),
      K ⊆ ⋃ j, V j ∧ (∀ j, IsOpen (V j) ∧ V j ⊆ W j ∧ IsOpen (W j) ∧
        W j ⊆ U ∧ radial (W j)) ∧
      (∀ j k, samples (V j ∩ V k) (W j ∩ W k) s) := by
  classical
  haveI := ChartedSpace.locallyCompactSpace ℂ Y
  have h : ∀ a ∈ K, ∃ (L W : Set Y), a ∈ interior L ∧ IsCompact L ∧ L ⊆ W ∧
      IsOpen W ∧ W ⊆ U ∧ radial W := by
    intro a ha
    obtain ⟨W,hW,hw,hs,_,hr⟩ := radial_chart U (ho.mem_nhds (hs ha))
    obtain ⟨L,hL,haL,hl⟩ := exists_compact_subset hw (mem_of_mem_nhds hW)
    exact ⟨L,W,haL,hL,hl,hw,hs,hr⟩
  choose! L W ha hl hsub hw hwu hr using h
  obtain ⟨t,ht,hcov⟩ := hc.elim_nhds_subcover (fun a => interior (L a))
    fun a ha' => isOpen_interior.mem_nhds (ha a ha')
  have haux : ∀ q : ↥t × ↥t, ∃ s : Finset Y,
      samples (L q.1.val ∩ L q.2.val) (W q.1.val ∩ W q.2.val) s := by
    rintro ⟨j,k⟩
    have hj := ht j.val j.property
    have hk := ht k.val k.property
    exact finite_samples ((hl _ hj).inter_right (hl _ hk).isClosed) ((hw _ hj).inter (hw _ hk))
      (inter_subset_inter (hsub _ hj) (hsub _ hk))
  choose s hs using haux
  refine ⟨t,fun j => interior (L j.val),fun j => W j.val,Finset.univ.biUnion s,?_,?_,?_⟩
  · intro y hy
    obtain ⟨a,hat,hay⟩ := mem_iUnion₂.mp (hcov hy)
    exact mem_iUnion.mpr ⟨⟨a,hat⟩,hay⟩
  · intro j
    have hj := ht _ j.property
    exact ⟨isOpen_interior,interior_subset.trans (hsub _ hj),hw _ hj,hwu _ hj,hr _ hj⟩
  intro j k y hy
  obtain ⟨a,ha,h⟩ := hs (j,k) y ⟨interior_subset hy.1,interior_subset hy.2⟩
  exact ⟨a,Finset.mem_biUnion.mpr ⟨(j,k),Finset.mem_univ _,ha⟩,h⟩

def table {Z : Type*} (s : Finset Y) (u : J → F → Y → Z) :
    J → J → F → F → ↥s → Bool := by
  classical
  exact fun j k i l a => decide (u j i a.val = u k l a.val)

theorem grid_lifts (T : X → Trivialization F p) (hT : ∀ x, x ∈ (T x).baseSet)
    {U : Set Y} {W : J → Set Y} (hW : ∀ j, W j ⊆ U ∧ radial (W j))
    {f : Y → X} (hf : ContinuousOn f U) :
    ∃ u : J → F → Y → E,
      (∀ j i, ContinuousOn (u j i) (W j)) ∧
      (∀ j i y, y ∈ W j → p (u j i y) = f y) ∧
      (∀ j y, y ∈ W j → Function.Injective (fun i => u j i y)) ∧
      (∀ j y, y ∈ W j → ∀ z, p z = f y → ∃ i, u j i y = z) := by
  choose u hc he hi hs using fun j => radial_lifts T hT (hW j).2 (hf.mono (hW j).1)
  exact ⟨u,hc,he,hi,hs⟩

omit [TopologicalSpace F] [DiscreteTopology F] in
theorem equal_tables {E' X' : Type*} [TopologicalSpace E'] [TopologicalSpace X'] {p' : E' → X'}
    {V W : J → Set Y} {s : Finset Y} (hs : ∀ j k, samples (V j ∩ V k) (W j ∩ W k) s)
    (hp : IsCoveringMap p) (hp' : IsCoveringMap p')
    {u : J → F → Y → E} {u' : J → F → Y → E'} {f : Y → X} {f' : Y → X'}
    (hu : ∀ j i, ContinuousOn (u j i) (W j)) (hu' : ∀ j i, ContinuousOn (u' j i) (W j))
    (he : ∀ j i y, y ∈ W j → p (u j i y) = f y)
    (he' : ∀ j i y, y ∈ W j → p' (u' j i y) = f' y)
    (ht : table s u = table s u') :
    ∀ j k i l y, y ∈ V j ∩ V k → (u j i y = u k l y ↔ u' j i y = u' k l y) := by
  intro j k i l
  refine sampled_lifts (f := f) (f' := f') (hs j k) hp hp'
    ((hu j i).mono inter_subset_left) ((hu k l).mono inter_subset_right)
    (fun a ha => he j i a ha.1) (fun a ha => he k l a ha.2)
    ((hu' j i).mono inter_subset_left) ((hu' k l).mono inter_subset_right)
    (fun a ha => he' j i a ha.1) (fun a ha => he' k l a ha.2) ?_
  intro a ha
  have h := congrFun (congrFun (congrFun (congrFun (congrFun ht j) k) i) l) ⟨a,ha⟩
  simpa [table] using h

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
