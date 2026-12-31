import ImplicitAtlas.Specs.Full.AN.GWModuli

/-!
# Convergence of solutions in the graph topology

Pardon, arXiv:1309.2370v6, Appendix B.1: the topology of `M̄(X)` is given by the
Hausdorff distance between graphs.  For continuous maps on compact fibres this
implies convergence of values along convergent points of the total space.
-/

noncomputable section
open scoped Manifold ContDiff Topology ENNReal
open Filter Set Metric

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceTrivialAut.Graph

open ImplicitAtlas.Full ImplicitAtlas.Full.AN

/-- Points of sets converging in the Hausdorff distance to a compact graph converge
along an ultrafilter. -/
theorem limit_mem {Z K F : Type} [MetricSpace Z] (U : Ultrafilter K) [TopologicalSpace F]
    [CompactSpace F] [Nonempty F] (G : K → Set Z) (g : F → Z) (hg : Continuous g) (a : K → Z)
    (ha : ∀ k, a k ∈ G k)
    (hG : ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ k in (U : Filter K), EMetric.hausdorffEdist (G k) (range g) < ε) :
    ∃ q : F, Tendsto a U (𝓝 (g q)) := by
  have hmin : ∀ k, ∃ y : F, ∀ y' : F, dist (a k) (g y) ≤ dist (a k) (g y') := by
    intro k
    obtain ⟨y, -, hy⟩ := (isCompact_univ (X := F)).exists_isMinOn univ_nonempty
      (continuous_const.dist hg).continuousOn (f := fun y => dist (a k) (g y))
    exact ⟨y, fun y' => hy (mem_univ y')⟩
  choose y hy using hmin
  have hd : Tendsto (fun k => dist (g (y k)) (a k)) U (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [hG (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)] with k hk
    obtain ⟨z, ⟨y', rfl⟩, hz⟩ := EMetric.exists_edist_lt_of_hausdorffEdist_lt (ha k) hk
    rw [edist_lt_ofReal] at hz
    rw [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg, dist_comm]
    exact (hy k y').trans_lt hz
  obtain ⟨q, -, hq⟩ := (isCompact_univ (X := F)).ultrafilter_le_nhds (U.map y) (by simp)
  have hq' : Tendsto y U (𝓝 q) := hq
  exact ⟨q, ((hg.tendsto q).comp hq').congr_dist hd⟩

/-- Every point of the limit graph is a limit of points of the approximating graphs. -/
theorem mem_limit {Z K : Type} [MetricSpace Z] (U : Ultrafilter K) (G : K → Set Z) (L : Set Z)
    (hGc : ∀ k, IsCompact (G k)) (hGn : ∀ k, (G k).Nonempty) {z : Z} (hz : z ∈ L)
    (hG : ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ k in (U : Filter K), EMetric.hausdorffEdist (G k) L < ε) :
    ∃ a : K → Z, (∀ k, a k ∈ G k) ∧ Tendsto a U (𝓝 z) := by
  have hmin : ∀ k, ∃ y ∈ G k, ∀ y' ∈ G k, dist z y ≤ dist z y' := by
    intro k
    obtain ⟨y, hy, h⟩ := (hGc k).exists_isMinOn (hGn k)
      (continuous_const.dist continuous_id).continuousOn (f := fun y => dist z y)
    exact ⟨y, hy, fun y' hy' => h hy'⟩
  choose a ha hmin using hmin
  refine ⟨a, ha, Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  filter_upwards [hG (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)] with k hk
  rw [EMetric.hausdorffEdist_comm] at hk
  obtain ⟨y, hy, hzy⟩ := EMetric.exists_edist_lt_of_hausdorffEdist_lt hz hk
  rw [edist_lt_ofReal] at hzy
  rw [dist_comm]
  exact (hmin k y hy).trans_lt hzy

variable {EX HX EM HM EC HC : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
  [TopologicalSpace HX] [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  [NormedAddCommGroup EC] [NormedSpace ℝ EC] [TopologicalSpace HC]
  {IX : ModelWithCorners ℝ EX HX} {X : Type} [TopologicalSpace X] [ChartedSpace HX X]
  {IM : ModelWithCorners ℝ EM HM} {Mbar : Type} [TopologicalSpace Mbar] [ChartedSpace HM Mbar]
  {IC : ModelWithCorners ℝ EC HC} {C : Type} [TopologicalSpace C] [ChartedSpace HC C]
  {n ℓ r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : GWLocalInput IX X IM Mbar IC C n ℓ r E}

theorem compact_fibre (s : Mbar) : CompactSpace (I.family.fibre s) :=
  ⟨(I.geometry.norm s).onto.range_eq ▸ isCompact_range (I.geometry.norm s).continuous⟩

theorem nonempty_fibre (s : Mbar) : Nonempty (I.family.fibre s) :=
  (I.geometry.norm s).surface.nonempty.map (I.geometry.norm s).ν

/-- A map which is smooth on the normalization is continuous on the nodal fibre. -/
theorem continuous_map (t : GWTuple I) (h : (I.geometry.norm t.base).IsSmooth IX t.map) :
    Continuous t.map := by
  haveI := I.geometry.total_hausdorff
  have hq : Topology.IsQuotientMap (I.geometry.norm t.base).ν :=
    ((I.geometry.norm t.base).continuous.isClosedMap).isQuotientMap
      (I.geometry.norm t.base).continuous (I.geometry.norm t.base).onto
  exact hq.continuous_iff.2 (ContMDiff.continuous h)

theorem continuous_graphMap (t : GWTuple I) (h : Continuous t.map) :
    Continuous (fun q : I.family.fibre t.base => ((q.1 : C), t.map q)) :=
  continuous_subtype_val.prod_mk h

theorem eventually_graph {K : Type} (U : Ultrafilter K) (t : K → GWTuple I) (c : GWTuple I)
    (ht : Tendsto t U (𝓝 c)) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∀ᶠ k in (U : Filter K), I.graphMetric.hausdorffEdist (t k).graph c.graph < ε := by
  have h := (@Continuous.tendsto _ _ _ I.graphMetric.hausdorffTopology _
    (GWTuple.continuous_graph I) c).comp ht
  letI := I.graphMetric.setPseudoEMetric
  exact (EMetric.tendsto_nhds.1 h) ε hε

/-- Values converge along convergent points of the total space. -/
theorem tendsto_map [T2Space X] {K : Type} (U : Ultrafilter K) (t : K → GWTuple I)
    (c : GWTuple I) (hc : Continuous c.map) (ht : Tendsto t U (𝓝 c))
    (x : ∀ k, I.family.fibre (t k).base) {p : C} (hx : Tendsto (fun k => (x k).1) U (𝓝 p)) :
    ∃ hp : p ∈ I.family.fibre c.base,
      Tendsto (fun k => (t k).map (x k)) U (𝓝 (c.map ⟨p, hp⟩)) := by
  haveI := I.geometry.total_hausdorff
  haveI := I.geometry.base_hausdorff
  haveI := compact_fibre (I := I) c.base
  haveI := nonempty_fibre (I := I) c.base
  have hg : @Continuous _ _ _
      I.graphMetric.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      (fun q : I.family.fibre c.base => ((q.1 : C), c.map q)) := by
    rw [I.graphMetric.compatible]
    exact continuous_graphMap c hc
  obtain ⟨q, hq⟩ := @limit_mem (C × X) K _ I.graphMetric.metric U _ _ _
    (fun k => (t k).graph) _ hg (fun k => ((x k).1, (t k).map (x k)))
    (fun k => ⟨x k, rfl⟩) (fun ε hε => eventually_graph U t c ht ε hε)
  rw [I.graphMetric.compatible] at hq
  have h1 : Tendsto (fun k => (x k).1) U (𝓝 q.1) := (continuous_fst.tendsto _).comp hq
  have h2 : Tendsto (fun k => (t k).map (x k)) U (𝓝 (c.map q)) :=
    (continuous_snd.tendsto _).comp hq
  have he : q.1 = p := tendsto_nhds_unique h1 hx
  subst he
  exact ⟨q.2, h2⟩

/-- Every point of the central fibre is a limit of points of the nearby fibres. -/
theorem exists_tendsto {K : Type} (U : Ultrafilter K) (t : K → GWTuple I)
    (c : GWTuple I) (ht : Tendsto t U (𝓝 c)) (hm : ∀ k, Continuous (t k).map)
    (q : I.family.fibre c.base) :
    ∃ x : ∀ k, I.family.fibre (t k).base, Tendsto (fun k => (x k).1) U (𝓝 q.1) := by
  have hgr : ∀ k, @IsCompact _
      I.graphMetric.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      (t k).graph := by
    intro k
    haveI := compact_fibre (I := I) (t k).base
    rw [I.graphMetric.compatible]
    exact isCompact_range (continuous_graphMap (t k) (hm k))
  have hgn : ∀ k, ((t k).graph).Nonempty := fun k => by
    haveI := nonempty_fibre (I := I) (t k).base
    exact range_nonempty _
  obtain ⟨a, ha, hlim⟩ := @mem_limit (C × X) K I.graphMetric.metric U (fun k => (t k).graph)
    c.graph hgr hgn (q.1, c.map q) ⟨q, rfl⟩ (fun ε hε => eventually_graph U t c ht ε hε)
  rw [I.graphMetric.compatible] at hlim
  have h1 : Tendsto (fun k => (a k).1) U (𝓝 q.1) := (continuous_fst.tendsto _).comp hlim
  choose x hx using ha
  refine ⟨x, h1.congr fun k => ?_⟩
  rw [← hx k]

/-- In continuous fibre coordinates, convergence in the graph topology is uniform. -/
theorem uniform_coordinates [T2Space X] {Y : Type} [PseudoMetricSpace Y] (e : X → Y)
    (he : Continuous e) {K : Type} (U : Ultrafilter K) (t : K → GWTuple I) (c : GWTuple I)
    (hc : Continuous c.map) (ht : Tendsto t U (𝓝 c)) (ψ : ℂ → Mbar → C) {r : ℝ}
    {V : Set Mbar} (hV : IsOpen V) (hcV : c.base ∈ V)
    (hψ : ContinuousOn (fun p : ℂ × Mbar => ψ p.1 p.2) (ball 0 r ×ˢ V))
    (u : K → ℂ → X) (v : ℂ → X)
    (hu : ∀ k w, w ∈ ball (0 : ℂ) r → (t k).base ∈ V →
      ∃ h : ψ w (t k).base ∈ I.family.fibre (t k).base, u k w = (t k).map ⟨_, h⟩)
    (hv : ∀ w ∈ ball (0 : ℂ) r,
      ∃ h : ψ w c.base ∈ I.family.fibre c.base, v w = c.map ⟨_, h⟩)
    {s : ℝ} (hs : s < r) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ k in (U : Filter K), ∀ w ∈ closedBall (0 : ℂ) s, dist (e (u k w)) (e (v w)) < a := by
  classical
  by_contra h
  rw [← Ultrafilter.eventually_not] at h
  have hch : ∀ k, ∃ w : ℂ, (∃ w' ∈ closedBall (0 : ℂ) s, a ≤ dist (e (u k w')) (e (v w'))) →
      w ∈ closedBall (0 : ℂ) s ∧ a ≤ dist (e (u k w)) (e (v w)) := by
    intro k
    by_cases hk : ∃ w' ∈ closedBall (0 : ℂ) s, a ≤ dist (e (u k w')) (e (v w'))
    · obtain ⟨w', hw'⟩ := hk
      exact ⟨w', fun _ => hw'⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose w hw using hch
  have hbad : ∀ᶠ k in (U : Filter K),
      w k ∈ closedBall (0 : ℂ) s ∧ a ≤ dist (e (u k (w k))) (e (v (w k))) := by
    filter_upwards [h] with k hk
    refine hw k ?_
    push_neg at hk
    exact hk
  obtain ⟨w0, hw0, hlim⟩ := (isCompact_closedBall (0 : ℂ) s).ultrafilter_le_nhds (U.map w)
    (le_principal_iff.2 (hbad.mono fun k hk => hk.1))
  have hwt : Tendsto w U (𝓝 w0) := hlim
  have hsr : closedBall (0 : ℂ) s ⊆ ball 0 r := closedBall_subset_ball hs
  have hbase : Tendsto (fun k => (t k).base) U (𝓝 c.base) :=
    ((GWTuple.continuous_base I).tendsto c).comp ht
  have hbV : ∀ᶠ k in (U : Filter K), (t k).base ∈ V := hbase (hV.mem_nhds hcV)
  have hψat : ContinuousAt (fun p : ℂ × Mbar => ψ p.1 p.2) (w0, c.base) :=
    hψ.continuousAt ((isOpen_ball.prod hV).mem_nhds ⟨hsr hw0, hcV⟩)
  have hψt : Tendsto (fun k => ψ (w k) (t k).base) U (𝓝 (ψ w0 c.base)) :=
    hψat.tendsto.comp (hwt.prod_mk_nhds hbase)
  have hψc : Tendsto (fun k => ψ (w k) c.base) U (𝓝 (ψ w0 c.base)) :=
    hψat.tendsto.comp (hwt.prod_mk_nhds tendsto_const_nhds)
  have hxch : ∀ k, ∃ x : I.family.fibre (t k).base,
      ψ (w k) (t k).base ∈ I.family.fibre (t k).base → x.1 = ψ (w k) (t k).base := by
    intro k
    by_cases hk : ψ (w k) (t k).base ∈ I.family.fibre (t k).base
    · exact ⟨⟨_, hk⟩, fun _ => rfl⟩
    · exact ⟨Classical.choice (nonempty_fibre (I := I) _), fun h => absurd h hk⟩
  choose x hx using hxch
  have hxu : ∀ᶠ k in (U : Filter K),
      (x k).1 = ψ (w k) (t k).base ∧ u k (w k) = (t k).map (x k) := by
    filter_upwards [hbV, hbad] with k hkV hk
    obtain ⟨hm, hu'⟩ := hu k (w k) (hsr hk.1) hkV
    have h1 := hx k hm
    refine ⟨h1, hu'.trans (congrArg _ (Subtype.ext h1.symm))⟩
  obtain ⟨hp, hmap⟩ := tendsto_map U t c hc ht x
    (hψt.congr' (hxu.mono fun k hk => hk.1.symm))
  obtain ⟨hv0, hv0'⟩ := hv w0 (hsr hw0)
  have h1 : Tendsto (fun k => u k (w k)) U (𝓝 (v w0)) := by
    rw [hv0']
    exact hmap.congr' (hxu.mono fun k hk => hk.2.symm)
  have h2 : Tendsto (fun k => v (w k)) U (𝓝 (v w0)) := by
    have hzch : ∀ k, ∃ z : I.family.fibre c.base,
        ψ (w k) c.base ∈ I.family.fibre c.base → z.1 = ψ (w k) c.base := by
      intro k
      by_cases hk : ψ (w k) c.base ∈ I.family.fibre c.base
      · exact ⟨⟨_, hk⟩, fun _ => rfl⟩
      · exact ⟨Classical.choice (nonempty_fibre (I := I) _), fun h => absurd h hk⟩
    choose z hz using hzch
    have hzv : ∀ᶠ k in (U : Filter K), (z k).1 = ψ (w k) c.base ∧ v (w k) = c.map (z k) := by
      filter_upwards [hbad] with k hk
      obtain ⟨hm, hv'⟩ := hv (w k) (hsr hk.1)
      have h1 := hz k hm
      exact ⟨h1, hv'.trans (congrArg _ (Subtype.ext h1.symm))⟩
    have hzt : Tendsto z U (𝓝 ⟨ψ w0 c.base, hv0⟩) :=
      tendsto_subtype_rng.2 (hψc.congr' (hzv.mono fun k hk => hk.1.symm))
    rw [hv0']
    exact ((hc.tendsto _).comp hzt).congr' (hzv.mono fun k hk => hk.2.symm)
  have h3 := ((he.tendsto _).comp h1).dist ((he.tendsto _).comp h2)
  rw [dist_self] at h3
  obtain ⟨k, hk1, hk2⟩ := ((h3.eventually (gt_mem_nhds ha)).and hbad).exists
  exact (not_lt.2 hk2.2) hk1

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceTrivialAut.Graph
