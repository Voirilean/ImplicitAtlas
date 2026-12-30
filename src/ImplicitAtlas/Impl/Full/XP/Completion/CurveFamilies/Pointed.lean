import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Orbits

/-! The coarse universal curve inherits Hausdorffness and compactness from
the base. Pardon §9.1 and §9.2, using properness of the actual chart families. -/
noncomputable section
open scoped Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.DM.Impl.TerminalAnalysis
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

variable {g n : ℕ}

theorem paired_lift (P : CurvePatch g n) (b : P.B) {z : PointedClasses g n}
    (h : P.base b = UniversalCurve.coarseProjQuot (markedRelation g n) z) :
    ∃ w, P.F.proj w = b ∧ P.total w = z := by
  obtain ⟨⟨a, x⟩, rfl⟩ := Quotient.exists_rep z
  obtain ⟨e, he, hm⟩ := (DMcoarsePoint_eq (markedRelation g n) a (P.obj b)).mp h.symm
  refine ⟨(P.realise b (e x)).val, (P.realise b (e x)).property, ?_⟩
  rw [total_realise]
  exact (Quotient.sound (s := UniversalCurve.setoid (markedRelation g n))
    (a := ⟨a, x⟩) (b := ⟨P.obj b, e x⟩) ⟨e, he, hm, rfl⟩).symm

theorem orbit_closed (P : CurvePatch g n) :
    IsClosed {z : P.T × P.T | P.total z.1 = P.total z.2} := by
  letI := P.geom.total_hausdorff
  have he : {z : P.T × P.T | P.total z.1 = P.total z.2} =
      ⋃ γ : P.G, {z : P.T × P.T | γ • z.1 = z.2} := by
    ext z
    rw [mem_setOf, total_orbits, mem_iUnion]
    rfl
  rw [he]
  exact isClosed_iUnion_of_finite (fun γ =>
    isClosed_eq ((P.actT γ).continuous.comp continuous_fst) continuous_snd)

theorem pointed_t2 (ht : @T2Space _ (WT.dmTopology g n))
    (hc : ∀ x : StableClasses g n, ∃ P : CurvePatch g n, VersalPatch P ∧ x ∈ range P.base) :
    @T2Space _ (pointedTopology g n) := by
  letI := WT.dmTopology g n
  letI := pointedTopology g n
  let π := UniversalCurve.coarseProjQuot (markedRelation g n)
  have hπ : Continuous π := proj_cont g n
  refine ⟨fun z w hne => ?_⟩
  by_cases h : π z = π w
  · obtain ⟨P, hp, ⟨b, hb⟩⟩ := hc (π z)
    obtain ⟨u, _, rfl⟩ := paired_lift P b (z := z) hb
    obtain ⟨v, _, rfl⟩ := paired_lift P b (z := w) (hb.trans h)
    have hn := (orbit_closed P).isOpen_compl.mem_nhds
      (show (u,v) ∈ {z : P.T × P.T | P.total z.1 = P.total z.2}ᶜ from hne)
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hn
    obtain ⟨S, hS, hoS, hu⟩ := mem_nhds_iff.mp hU
    obtain ⟨T, hT, hoT, hv⟩ := mem_nhds_iff.mp hV
    refine ⟨P.total '' S, P.total '' T, total_open P hp _ hoS, total_open P hp _ hoT,
      ⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩, ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨u', hu', rfl⟩ ⟨v', hv', he⟩
    exact hUV (show (u', v') ∈ U ×ˢ V from ⟨hS hu', hT hv'⟩) he.symm
  · obtain ⟨U, V, hU, hV, hu, hv, hd⟩ := t2_separation h
    exact ⟨π ⁻¹' U, π ⁻¹' V, hU.preimage hπ, hV.preimage hπ, hu, hv, hd.preimage π⟩

theorem pointed_compact (hk : @CompactSpace _ (WT.dmTopology g n))
    (hc : ∀ x : StableClasses g n, ∃ P : CurvePatch g n, VersalPatch P ∧ x ∈ range P.base) :
    @CompactSpace _ (pointedTopology g n) := by
  letI := WT.dmTopology g n
  letI := pointedTopology g n
  let π := UniversalCurve.coarseProjQuot (markedRelation g n)
  have hneigh : ∀ x : StableClasses g n, ∃ V ∈ 𝓝 x,
      ∃ K : Set (PointedClasses g n), IsCompact K ∧ π ⁻¹' V ⊆ K := by
    intro x
    obtain ⟨P, hp, ⟨b, rfl⟩⟩ := hc x
    letI := P.geom.base_hausdorff
    haveI := ChartedSpace.locallyCompactSpace (BaseModel g n) P.B
    obtain ⟨W, hkW, hW⟩ := exists_compact_mem_nhds b
    refine ⟨P.base '' W, (versalBase_isOpenMap g n P hp).image_mem_nhds hW,
      P.total '' (P.F.proj ⁻¹' W), (P.proper W hkW).image (total_cont P hp.1), ?_⟩
    rintro z ⟨c, hcw, he⟩
    obtain ⟨w, hw, rfl⟩ := paired_lift P c (z := z) he
    exact ⟨w, show P.F.proj w ∈ W by rwa [hw], rfl⟩
  choose V hV K hK hs using hneigh
  obtain ⟨t, _, hcov⟩ := (isCompact_univ (X := StableClasses g n)).elim_nhds_subcover V
    (fun x _ => hV x)
  refine ⟨?_⟩
  have he : (univ : Set (PointedClasses g n)) = ⋃ x ∈ t, K x := by
    refine univ_subset_iff.mp ?_ |>.symm
    intro z _
    obtain ⟨x, hx, he⟩ := mem_iUnion₂.mp (hcov (mem_univ (π z)))
    exact mem_iUnion₂.mpr ⟨x, hx, hs x he⟩
  rw [he]
  exact t.finite_toSet.isCompact_biUnion (fun x _ => hK x)

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
