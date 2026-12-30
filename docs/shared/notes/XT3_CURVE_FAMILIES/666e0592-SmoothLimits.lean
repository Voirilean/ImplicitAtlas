import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Density
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Separated

/-! Compactness from stable limits of smooth curves. No countability
or metric on the coarse space is assumed. A finite union of compact
neighbourhoods covering the dense smooth locus covers the entire space. -/
noncomputable section
open scoped Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.DM.Impl.TerminalAnalysis
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
variable {g n : ℕ}

def smoothClasses (g n : ℕ) : Set (StableClasses g n) :=
  {x | ∃ B : StableMarked g n, B.val.curve.nodes = ∅ ∧ DMcoarsePoint _ B = x}

theorem dense_classes (hg : stableRange g n)
    (hc : ∀ x : StableClasses g n, ∃ P : CurvePatch g n, VersalPatch P ∧ x ∈ range P.base) :
    letI := WT.dmTopology g n
    Dense (smoothClasses g n) := by
  letI := WT.dmTopology g n
  refine dense_iff_inter_open.mpr ?_
  rintro U hu ⟨x,hx⟩
  obtain ⟨P,hp,b,rfl⟩ := hc x
  have ho := hu.preimage (continuous_dmTopology_base g n P hp.1)
  obtain ⟨a,ha,h⟩ := dense_iff_inter_open.mp (dense_smooth (P.toData hp.1) hg) _ ho ⟨b,hx⟩
  exact ⟨P.base a, ha, P.obj a, h, rfl⟩

theorem coarse_local
    (hc : ∀ x : StableClasses g n, ∃ P : CurvePatch g n, VersalPatch P ∧ x ∈ range P.base) :
    letI := WT.dmTopology g n
    ∀ x : StableClasses g n, ∃ K, IsCompact K ∧ K ∈ 𝓝 x := by
  letI := WT.dmTopology g n
  intro x
  obtain ⟨P,hp,b,rfl⟩ := hc x
  haveI := P.geom.base_hausdorff
  haveI := ChartedSpace.locallyCompactSpace (BaseModel g n) P.B
  obtain ⟨W,hw,hb⟩ := exists_compact_mem_nhds b
  exact ⟨P.base '' W, hw.image (continuous_dmTopology_base g n P hp.1),
    (versalBase_isOpenMap g n P hp).image_mem_nhds hb⟩

theorem compact_of_dense_limits {X : Type*} [TopologicalSpace X] [T2Space X]
    (hk : ∀ x : X, ∃ K, IsCompact K ∧ K ∈ 𝓝 x) {S : Set X} (hd : Dense S)
    (hl : ∀ l : Filter X, l.NeBot → S ∈ l → ∃ x, ClusterPt x l) : CompactSpace X := by
  classical
  choose K hc hn using hk
  have hf : ∃ t : Finset X, S ⊆ ⋃ x ∈ t, K x := by
    by_contra h
    have ha : ∀ t : Finset X, ∃ y ∈ S, y ∉ ⋃ x ∈ t, K x :=
      fun t => Set.not_subset.mp (fun h' => h ⟨t,h'⟩)
    choose p hp hp' using ha
    obtain ⟨x,hx⟩ := hl (map p atTop) inferInstance (show ∀ᶠ t in atTop, p t ∈ S from Eventually.of_forall hp)
    haveI : (𝓝 x ⊓ map p atTop).NeBot := hx
    have ho : (K x)ᶜ ∈ map p atTop := by
      change ∀ᶠ t in (atTop : Filter (Finset X)), p t ∉ K x
      filter_upwards [eventually_ge_atTop ({x} : Finset X)] with t ht ht'
      exact hp' t (mem_iUnion₂.mpr ⟨x,ht (Finset.mem_singleton_self x),ht'⟩)
    exact (Filter.nonempty_of_mem (inter_mem (mem_inf_of_left (hn x)) (mem_inf_of_right ho))).elim
      fun _ h => h.2 h.1
  obtain ⟨t,ht⟩ := hf
  have hc' := t.finite_toSet.isCompact_biUnion (fun x _ => hc x)
  have he : (⋃ x ∈ t, K x) = univ := univ_subset_iff.mp
    (fun x _ => closure_minimal ht hc'.isClosed (hd x))
  refine ⟨?_⟩
  rw [← he]
  exact hc'

theorem compact_of_smooth_limits (hg : stableRange g n)
    (hc : ∀ x : StableClasses g n, ∃ P : CurvePatch g n, VersalPatch P ∧ x ∈ range P.base)
    (hl : letI := WT.dmTopology g n
      ∀ l : Filter (StableClasses g n), l.NeBot → smoothClasses g n ∈ l → ∃ x, ClusterPt x l) :
    @CompactSpace _ (WT.dmTopology g n) := by
  letI := WT.dmTopology g n
  haveI := Separation.coarse_t2 hg hc
  exact compact_of_dense_limits (coarse_local hc) (dense_classes hg hc) hl

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
