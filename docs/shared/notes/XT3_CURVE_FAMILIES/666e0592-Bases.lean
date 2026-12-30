import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Pointed

/-! Local countable bases of finite-dimensional charts descend to the
compact coarse space. No countability axiom on a whole patch is needed. -/
noncomputable section
open scoped Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.DM.Impl.TerminalAnalysis
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

theorem second_of_models {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (h : ∀ x : X, ∃ (M : Type) (t : TopologicalSpace M), letI := t; ∃ (_ : SecondCountableTopology M)
      (f : M → X), Continuous f ∧ IsOpenMap f ∧ x ∈ Set.range f) :
    SecondCountableTopology X := by
  classical
  choose M t sc f hc ho hm using h
  letI := t
  letI := sc
  choose B hB hb using fun x => exists_countable_basis (M x)
  obtain ⟨s, hs⟩ := (isCompact_univ (X := X)).elim_finite_subcover
    (fun x => Set.range (f x)) (fun x => (ho x).isOpen_range)
    (fun x _ => mem_iUnion.mpr ⟨x, hm x⟩)
  let W := ⋃ x ∈ s, (Set.image (f x)) '' B x
  have hw : W.Countable := s.countable_toSet.biUnion (fun x _ => (hB x).image _)
  refine IsTopologicalBasis.secondCountableTopology ?_ hw
  apply isTopologicalBasis_of_isOpen_of_nhds
  · intro U hu
    obtain ⟨x, _, V, hv, rfl⟩ := mem_iUnion₂.mp hu
    exact ho x _ ((hb x).2.isOpen hv)
  intro x U hx hu
  obtain ⟨i, hi, y, rfl⟩ := mem_iUnion₂.mp (hs (mem_univ x))
  obtain ⟨V, hv, hy, hsub⟩ := (hb i).2.exists_subset_of_mem_open
    (show y ∈ f i ⁻¹' U from hx) (hu.preimage (hc i))
  exact ⟨_, mem_iUnion₂.mpr ⟨i, hi, V, hv, rfl⟩, ⟨y, hy, rfl⟩, image_subset_iff.mpr hsub⟩

theorem coarse_second {g n : ℕ} (hk : @CompactSpace _ (WT.dmTopology g n))
    (hc : ∀ x : StableClasses g n, ∃ P : CurvePatch g n, VersalPatch P ∧ x ∈ range P.base) :
    @SecondCountableTopology _ (WT.dmTopology g n) := by
  letI := WT.dmTopology g n
  apply second_of_models
  intro x
  obtain ⟨P, hp, b, rfl⟩ := hc x
  let e := chartAt (BaseModel g n) b
  refine ⟨e.source, inferInstance, e.secondCountableTopology_source,
    P.base ∘ Subtype.val, (continuous_dmTopology_base g n P hp.1).comp continuous_subtype_val,
    (versalBase_isOpenMap g n P hp).comp e.open_source.isOpenMap_subtype_val,
    ⟨b, mem_chart_source (BaseModel g n) b⟩, rfl⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
