import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Hausdorff.Collapse
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Hausdorff.Forget

/-! If two trajectories with auxiliary marks are both approximated by one sequence of marked
graphs, then their presented curves are isomorphic and the collapsed observations agree. -/

noncomputable section

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1000000

open scoped Manifold ContDiff Topology Classical
open Set Filter

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Hausdorff

open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.HF ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.HF.TrajectoriesSplit (Genus0DMData)
open ImplicitAtlas.Impl.Full.GW.GromovSeparated
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactCapHomology.CurveTopology
  (continuous_curveMk isQuotientMap_curveMk continuous_pointCurve)

/-! ### Sequences in nearby closed sets -/

theorem exists_seq_of_close {X : Type*} [MetricSpace X] {z : X} {S : ℕ → Set X} {G : Set X}
    (hz : z ∈ G) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (h : ∀ i, ∀ z ∈ G, ∃ y ∈ closure (S i), dist z y < ε i) :
    ∃ w : ℕ → X, (∀ i, w i ∈ S i) ∧ Tendsto w atTop (𝓝 z) := by
  have h' : ∀ i : ℕ, ∃ w ∈ S i, dist z w < ε i + 1 / ((i:ℝ) + 1) := by
    intro i
    obtain ⟨y, hy, hd⟩ := h i z hz
    obtain ⟨w, hw, hd'⟩ := Metric.mem_closure_iff.1 hy (1 / ((i:ℝ) + 1)) (by positivity)
    exact ⟨w, hw, (dist_triangle z y w).trans_lt (add_lt_add hd hd')⟩
  choose w hw hd using h'
  refine ⟨w, hw, tendsto_iff_dist_tendsto_zero.2 ?_⟩
  have h0 : Tendsto (fun i : ℕ => ε i + 1 / ((i:ℝ) + 1)) atTop (𝓝 0) := by
    have h1 := hε.add (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 1)) atTop (𝓝 0))
    rw [add_zero] at h1
    exact h1
  refine squeeze_zero (fun i => dist_nonneg) (fun i => ?_) h0
  rw [dist_comm]
  exact (hd i).le

theorem exists_subseq_of_close {X : Type*} [MetricSpace X] [CompactSpace X] {G : Set X}
    (hG : IsClosed G) {z : ℕ → X} {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (h : ∀ i, ∃ y ∈ G, dist (z i) y < ε i) :
    ∃ y ∈ G, ∃ θ : ℕ → ℕ, StrictMono θ ∧ Tendsto (fun i => z (θ i)) atTop (𝓝 y) := by
  choose y hy hd using h
  obtain ⟨a, ha, θ, hθ, hlim⟩ := hG.isCompact.tendsto_subseq hy
  refine ⟨a, ha, θ, hθ, tendsto_iff_dist_tendsto_zero.2 ?_⟩
  have h0 : Tendsto (fun i => ε (θ i) + dist (y (θ i)) a) atTop (𝓝 0) := by
    have h1 := (hε.comp hθ.tendsto_atTop).add (tendsto_iff_dist_tendsto_zero.1 hlim)
    rw [add_zero] at h1
    exact h1
  refine squeeze_zero (fun i => dist_nonneg) (fun i => ?_) h0
  exact (dist_triangle _ (y (θ i)) _).trans (add_le_add_right (hd (θ i)).le _)

theorem tendsto_of_metric {α : Type*} {Y : Type} [TopologicalSpace Y] (D : GraphMetric Y)
    {l : Filter α} {f : α → Y} {y : Y}
    (h : Tendsto f l (@nhds Y D.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace y)) :
    Tendsto f l (𝓝 y) := by
  rwa [D.compatible] at h

theorem stable_of_pos {r : ℕ} (h : 0 < r) : DM.stableRange 0 (2+r) := by
  unfold DM.stableRange
  omega

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {B : Type} [TopologicalSpace B] {I : ModelWithCorners ℝ E B}
  {M : Type} [TopologicalSpace M] [ChartedSpace B M] {symp : SymplecticStructure I M}
  {n k : ℕ} {σ : FloerHamiltonianSimplex symp n} {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}

/-! ### The marked graph -/

theorem closure_prod_congr {Y Z : Type*} {t1 t2 : TopologicalSpace Y} [TopologicalSpace Z]
    (h : t1 = t2) (S : Set (Y × Z)) :
    @closure _ (@instTopologicalSpaceProd Y Z t1 _) S =
      @closure _ (@instTopologicalSpaceProd Y Z t2 _) S := by
  subst h
  rfl

theorem wholeGraph_closure (D : GraphMetric (GraphSpace M n)) (t : FloerTrajectory σ γm γp k)
    {r : ℕ} (L : FloerAuxMarks t.tree r) :
    letI := D.curves.points 0 (2+r)
    t.toData.wholeGraph D L = closure {z | ∃ q, Dom t q ∧ z = (obs t q, L.point q)} := by
  letI := D.curves.points 0 (2+r)
  exact closure_prod_congr D.compatible _

theorem productMetric_top (D : GraphMetric (GraphSpace M n)) (r : ℕ) :
    letI := D.curves.points 0 (2+r)
    (FloerAuxMarks.productMetric D.metric D.curves r).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (GraphSpace M n × DM.PointedClasses 0 (2+r))) := by
  letI := D.curves.points 0 (2+r)
  change @instTopologicalSpaceProd (GraphSpace M n) (DM.PointedClasses 0 (2+r))
    D.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace inferInstance = _
  congr 1
  exact D.compatible

theorem compactSpace_product (D : GraphMetric (GraphSpace M n)) {A : DM.CurveCharts}
    (hData : Genus0DMData D.curves A) {r : ℕ} (hr : 0 < r)
    [CompactSpace (GraphSpace M n)] :
    letI := FloerAuxMarks.productMetric D.metric D.curves r
    CompactSpace (GraphSpace M n × DM.PointedClasses 0 (2+r)) := by
  letI := D.curves.curves 0 (2+r)
  letI := D.curves.points 0 (2+r)
  haveI : CompactSpace (DM.PointedClasses 0 (2+r)) := (hData.atlas r (stable_of_pos hr)).2.2.1
  rw [productMetric_top D r]
  infer_instance

theorem dense_compl_finite {F : Set RiemannSphere} (hF : F.Finite) : Dense Fᶜ := by
  refine dense_iff_inter_open.2 fun U hU hne => ?_
  obtain ⟨x, hx⟩ := ((infinite_of_isOpen hU hne).diff hF).nonempty
  exact ⟨x, hx.1, hx.2⟩

theorem isOpen_cylDom (t : FloerTrajectory σ γm γp k) (c : t.tree.Branch) :
    IsOpen (cylinderDomain t.tree.main t.tree.negEnd t.tree.posEnd (t.tree.pieceOf c) c) := by
  by_cases hc : c = t.tree.main (t.tree.pieceOf c)
  · have h : IsOpen ({t.tree.negEnd (t.tree.pieceOf c), t.tree.posEnd (t.tree.pieceOf c)}ᶜ :
        Set RiemannSphere) := by
      rw [Set.insert_eq]
      exact (isClosed_singleton.union isClosed_singleton).isOpen_compl
    rw [cylinderDomain, if_pos hc]
    exact h
  · rw [cylinderDomain, if_neg hc]
    exact isOpen_univ

theorem isOpen_dom (t : FloerTrajectory σ γm γp k) : IsOpen {q : t.tree.Preimage | Dom t q} := by
  change IsOpen {q : t.tree.Branch × RiemannSphere | Dom t q}
  refine isOpen_iff_mem_nhds.2 fun q hq => ?_
  obtain ⟨c, x⟩ := q
  have hopen : IsOpen (({c} : Set t.tree.Branch) ×ˢ
      cylinderDomain t.tree.main t.tree.negEnd t.tree.posEnd (t.tree.pieceOf c) c) :=
    (isOpen_discrete _).prod (isOpen_cylDom t c)
  refine Filter.mem_of_superset (hopen.mem_nhds ⟨rfl, hq⟩) ?_
  rintro ⟨c', y⟩ ⟨h, hy⟩
  have h' : c' = c := h
  subst h'
  exact hy

theorem continuousAt_obs (t : FloerTrajectory σ γm γp k) {q : t.tree.Preimage} (hq : Dom t q) :
    ContinuousAt (obs t) q := by
  obtain ⟨c, x⟩ := q
  have hopen : IsOpen (({c} : Set t.tree.Branch) ×ˢ
      cylinderDomain t.tree.main t.tree.negEnd t.tree.posEnd (t.tree.pieceOf c) c) :=
    (isOpen_discrete _).prod (isOpen_cylDom t c)
  have h : ContinuousOn (fun q : t.tree.Branch × RiemannSphere =>
      obsAt t (t.tree.pieceOf c) c q.2) (({c} : Set t.tree.Branch) ×ˢ
        cylinderDomain t.tree.main t.tree.negEnd t.tree.posEnd (t.tree.pieceOf c) c) :=
    (continuousOn_obsAt t c).comp continuous_snd.continuousOn fun p hp => hp.2
  have hm : ((c, x) : t.tree.Branch × RiemannSphere) ∈ ({c} : Set t.tree.Branch) ×ˢ
      cylinderDomain t.tree.main t.tree.negEnd t.tree.posEnd (t.tree.pieceOf c) c :=
    ⟨rfl, hq⟩
  have h2 : ContinuousAt (fun q : t.tree.Branch × RiemannSphere => obs t q) (c, x) :=
    (h.continuousAt (hopen.mem_nhds hm)).congr (by
      filter_upwards [hopen.mem_nhds hm] with p hp
      obtain ⟨c', y⟩ := p
      have h' : c' = c := hp.1
      subst h'
      rfl)
  exact h2

theorem nodePre_of_curveMk_eq (T : FloerCylinderTree k) {x y : T.Preimage}
    (h : T.curveMk x = T.curveMk y) : x = y ∨ NodePre T x ∧ NodePre T y := by
  have h0 : (Quotient.mk T.glueSetoid x) = Quotient.mk T.glueSetoid y := h
  have h' : Relation.EqvGen T.GlueRel x y := Quotient.exact h0
  clear h h0
  induction h' with
  | rel a b h => exact Or.inr (nodePre_of_glueRel T h)
  | refl _ => exact Or.inl rfl
  | symm _ _ _ ih =>
    rcases ih with h | ⟨h1, h2⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨h2, h1⟩
  | trans _ _ _ _ _ ih ih' =>
    rcases ih with h | ⟨h1, h2⟩
    · rw [h]
      exact ih'
    rcases ih' with h' | ⟨h3, h4⟩
    · rw [← h']
      exact Or.inr ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h4⟩

theorem nodePre_finite (T : FloerCylinderTree k) : {y : T.Preimage | NodePre T y}.Finite := by
  refine (finite_iUnion fun c : T.Branch =>
    (specialOn_finite T c).image (fun x => ((c, x) : T.Preimage))).subset ?_
  rintro ⟨c, x⟩ h
  exact mem_iUnion.2 ⟨c, x, h, rfl⟩

theorem dense_dom (t : FloerTrajectory σ γm γp k) (c : t.tree.Branch) :
    Dense {x | Dom t (c, x)} := by
  have h : ∃ F : Set RiemannSphere, F.Finite ∧ Fᶜ ⊆ {x | Dom t (c, x)} := by
    by_cases hc : c = t.tree.main (t.tree.pieceOf c)
    · refine ⟨{t.tree.negEnd (t.tree.pieceOf c), t.tree.posEnd (t.tree.pieceOf c)},
        (Set.finite_singleton _).insert _, fun x hx => ?_⟩
      change x ∈ cylinderDomain t.tree.main t.tree.negEnd t.tree.posEnd (t.tree.pieceOf c) c
      unfold cylinderDomain
      rw [if_pos hc]
      exact hx
    · refine ⟨∅, finite_empty, fun x _ => ?_⟩
      change x ∈ cylinderDomain t.tree.main t.tree.negEnd t.tree.posEnd (t.tree.pieceOf c) c
      unfold cylinderDomain
      rw [if_neg hc]
      trivial
  obtain ⟨F, hF, hsub⟩ := h
  exact Dense.mono hsub (dense_compl_finite hF)

theorem t2Space_test (Λ : Set (GraphSpace M n)) : T2Space (Test Λ → ℝ) :=
  @Pi.t2Space (Test Λ) (fun _ => ℝ) (fun _ => inferInstance)
    (fun _ => OrderClosedTopology.to_t2Space)

variable [T2Space M] [CompactSpace (GraphSpace M n)] [T2Space (GraphSpace M n)]

/-- A point of the marked graph is read at a point of the domain. -/
theorem mem_graph_flat (D : GraphMetric (GraphSpace M n)) {A : DM.CurveCharts}
    (hData : Genus0DMData D.curves A) (hcf : GW.ContinuousFibres D.curves)
    (Λ : Set (GraphSpace M n)) (t : FloerTrajectory σ γm γp k) (hloop : loopSet t ⊆ Λ)
    {r : ℕ} (L : FloerAuxMarks t.tree r) {z : GraphSpace M n × DM.PointedClasses 0 (2+r)}
    (hz : z ∈ t.toData.wholeGraph D L) :
    ∃ q, z.2 = L.point q ∧ collapse Λ z.1 = flat Λ t q := by
  letI := D.curves.curves 0 (2+r)
  letI := D.curves.points 0 (2+r)
  haveI : T2Space (DM.PointedClasses 0 (2+r)) :=
    (hData.atlas r (stable_of_pos L.positive)).2.2.2.1
  haveI := t2Space_test Λ
  have hpt : Continuous L.point :=
    (continuous_pointCurve D.curves hcf L).comp (continuous_curveMk t.tree)
  let K : Set (t.tree.Preimage × (GraphSpace M n × DM.PointedClasses 0 (2+r))) :=
    {p | p.2.2 = L.point p.1 ∧ collapse Λ p.2.1 = flat Λ t p.1}
  have hK : IsClosed K :=
    (isClosed_eq (continuous_snd.comp continuous_snd) (hpt.comp continuous_fst)).inter
      (isClosed_eq ((continuous_collapse Λ).comp (continuous_fst.comp continuous_snd))
        ((continuous_flat Λ t hloop).comp continuous_fst))
  have hK' : IsClosed (Prod.snd '' K) := isClosedMap_snd_of_compactSpace K hK
  have hsub : {z | ∃ q, Dom t q ∧ z = (obs t q, L.point q)} ⊆ Prod.snd '' K := by
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨(q, (obs t q, L.point q)), ⟨rfl, (if_pos hq).symm⟩, rfl⟩
  rw [wholeGraph_closure] at hz
  obtain ⟨⟨q, z'⟩, ⟨h1, h2⟩, rfl⟩ := closure_minimal hsub hK' hz
  exact ⟨q, h1, h2⟩

/-- Every point of the domain occurs in the marked graph. -/
theorem exists_flat_mem_graph (D : GraphMetric (GraphSpace M n)) {A : DM.CurveCharts}
    (hData : Genus0DMData D.curves A) (hcf : GW.ContinuousFibres D.curves)
    (Λ : Set (GraphSpace M n)) (t : FloerTrajectory σ γm γp k) (hloop : loopSet t ⊆ Λ)
    {r : ℕ} (L : FloerAuxMarks t.tree r) (q : t.tree.Preimage) :
    ∃ y, (y, L.point q) ∈ t.toData.wholeGraph D L ∧ collapse Λ y = flat Λ t q := by
  letI := D.curves.curves 0 (2+r)
  letI := D.curves.points 0 (2+r)
  haveI : T2Space (DM.PointedClasses 0 (2+r)) :=
    (hData.atlas r (stable_of_pos L.positive)).2.2.2.1
  have hpt : Continuous L.point :=
    (continuous_pointCurve D.curves hcf L).comp (continuous_curveMk t.tree)
  haveI := t2Space_test Λ
  have hG : IsClosed (t.toData.wholeGraph D L) := by
    rw [wholeGraph_closure]
    exact isClosed_closure
  let K : Set (t.tree.Preimage × GraphSpace M n) :=
    {p | (p.2, L.point p.1) ∈ t.toData.wholeGraph D L ∧ collapse Λ p.2 = flat Λ t p.1}
  have hK : IsClosed K :=
    (hG.preimage (continuous_snd.prod_mk (hpt.comp continuous_fst))).inter
      (isClosed_eq ((continuous_collapse Λ).comp continuous_snd)
        ((continuous_flat Λ t hloop).comp continuous_fst))
  have hK' : IsClosed (Prod.fst '' K) := isClosedMap_fst_of_compactSpace K hK
  have hsub : {q | Dom t q} ⊆ Prod.fst '' K := by
    intro q hq
    refine ⟨(q, obs t q), ⟨?_, (if_pos hq).symm⟩, rfl⟩
    rw [wholeGraph_closure]
    exact subset_closure ⟨q, hq, rfl⟩
  have hq : q ∈ closure {q | Dom t q} := by
    obtain ⟨c, x⟩ := q
    have hc : Continuous fun x : RiemannSphere => ((c, x) : t.tree.Preimage) :=
      Continuous.prod_mk continuous_const continuous_id
    exact map_mem_closure hc (dense_dom t c x) fun x hx => hx
  obtain ⟨⟨q', y⟩, hy, rfl⟩ := closure_minimal hsub hK' hq
  exact ⟨y, hy⟩

omit [T2Space M] [T2Space (GraphSpace M n)] [CompactSpace (GraphSpace M n)] in
/-- Points of the limit graph are limits of raw points of the nearby graphs. -/
theorem exists_seq_raw (D : GraphMetric (GraphSpace M n)) {kc : ℕ → ℕ}
    (c : ∀ i, FloerTrajectory σ γm γp (kc i)) {r : ℕ} (K : ∀ i, FloerAuxMarks (c i).tree r)
    (a : FloerTrajectory σ γm γp k) (La : FloerAuxMarks a.tree r) (ε : ℕ → ℝ)
    (hε : Tendsto ε atTop (𝓝 0))
    (h : ∀ i, metricGraphClose (FloerAuxMarks.productMetric D.metric D.curves r)
      ((c i).toData.wholeGraph D (K i)) (a.toData.wholeGraph D La) (ε i))
    {z : GraphSpace M n × DM.PointedClasses 0 (2+r)} (hz : z ∈ a.toData.wholeGraph D La) :
    letI := D.curves.points 0 (2+r)
    ∃ q : ∀ i, (c i).tree.Preimage, (∀ i, Dom (c i) (q i)) ∧
      Tendsto (fun i => obs (c i) (q i)) atTop (𝓝 z.1) ∧
      Tendsto (fun i => (K i).point (q i)) atTop (𝓝 z.2) := by
  letI := D.curves.points 0 (2+r)
  letI := FloerAuxMarks.productMetric D.metric D.curves r
  obtain ⟨w, hw, hlim⟩ := exists_seq_of_close
    (S := fun i => {z | ∃ q, Dom (c i) q ∧ z = (obs (c i) q, (K i).point q)}) hz hε
    (fun i z hz => (h i).2 z hz)
  choose q hq hwq using hw
  have hd := tendsto_iff_dist_tendsto_zero.1 hlim
  have h1 : @Tendsto ℕ (GraphSpace M n) (fun i => (w i).1) atTop
      (@nhds _ D.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace z.1) := by
    letI := D.metric
    exact tendsto_iff_dist_tendsto_zero.2
      (squeeze_zero (fun _ => dist_nonneg) (fun i => le_max_left _ _) hd)
  have h2 : Tendsto (fun i => (w i).2) atTop (𝓝 z.2) :=
    tendsto_iff_dist_tendsto_zero.2
      (squeeze_zero (fun _ => dist_nonneg) (fun i => le_max_right _ _) hd)
  refine ⟨q, hq, ?_, ?_⟩
  · exact (tendsto_of_metric D h1).congr fun i => by rw [hwq i]
  · exact h2.congr fun i => by rw [hwq i]

omit [T2Space M] [T2Space (GraphSpace M n)] in
/-- Raw points of the nearby graphs subconverge to points of the limit graph. -/
theorem exists_subseq_graph (D : GraphMetric (GraphSpace M n)) {A : DM.CurveCharts}
    (hData : Genus0DMData D.curves A) {kc : ℕ → ℕ}
    (c : ∀ i, FloerTrajectory σ γm γp (kc i)) {r : ℕ} (K : ∀ i, FloerAuxMarks (c i).tree r)
    (a : FloerTrajectory σ γm γp k) (La : FloerAuxMarks a.tree r) (ε : ℕ → ℝ)
    (hε : Tendsto ε atTop (𝓝 0))
    (h : ∀ i, metricGraphClose (FloerAuxMarks.productMetric D.metric D.curves r)
      ((c i).toData.wholeGraph D (K i)) (a.toData.wholeGraph D La) (ε i))
    (q : ∀ i, (c i).tree.Preimage) (hq : ∀ i, Dom (c i) (q i)) :
    letI := D.curves.points 0 (2+r)
    ∃ z ∈ a.toData.wholeGraph D La, ∃ χ : ℕ → ℕ, StrictMono χ ∧
      Tendsto (fun i => obs (c (χ i)) (q (χ i))) atTop (𝓝 z.1) ∧
      Tendsto (fun i => (K (χ i)).point (q (χ i))) atTop (𝓝 z.2) := by
  letI := D.curves.points 0 (2+r)
  letI := FloerAuxMarks.productMetric D.metric D.curves r
  haveI := compactSpace_product D hData La.positive
  have hG : @IsClosed _
      (FloerAuxMarks.productMetric D.metric D.curves r).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      (a.toData.wholeGraph D La) := by
    rw [productMetric_top D r, wholeGraph_closure]
    exact isClosed_closure
  obtain ⟨z, hz, χ, hχ, hlim⟩ := exists_subseq_of_close hG
    (z := fun i => (obs (c i) (q i), (K i).point (q i))) hε
    (fun i => (h i).1 _ (by
      rw [wholeGraph_closure]
      exact subset_closure ⟨q i, hq i, rfl⟩))
  have hd := tendsto_iff_dist_tendsto_zero.1 hlim
  have h1 : @Tendsto ℕ (GraphSpace M n) (fun i => obs (c (χ i)) (q (χ i))) atTop
      (@nhds _ D.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace z.1) := by
    letI := D.metric
    exact tendsto_iff_dist_tendsto_zero.2
      (squeeze_zero (fun _ => dist_nonneg) (fun i => le_max_left _ _) hd)
  have h2 : Tendsto (fun i => (K (χ i)).point (q (χ i))) atTop (𝓝 z.2) :=
    tendsto_iff_dist_tendsto_zero.2
      (squeeze_zero (fun _ => dist_nonneg) (fun i => le_max_right _ _) hd)
  exact ⟨z, hz, χ, hχ, tendsto_of_metric D h1, h2⟩

/-! ### Values of the marked graph -/

/-- For a rigid marking the marked graph determines the observation at a point of the domain
lying over no node. -/
theorem graph_value (D : GraphMetric (GraphSpace M n)) {A : DM.CurveCharts}
    (hData : Genus0DMData D.curves A) (hcf : GW.ContinuousFibres D.curves)
    (t : FloerTrajectory σ γm γp k) {r : ℕ} (L : FloerAuxMarks t.tree r) (hL : L.Rigid)
    {q : t.tree.Preimage} (hq : Dom t q)
    (huniq : ∀ q', t.tree.curveMk q' = t.tree.curveMk q → q' = q)
    {y : GraphSpace M n} (hy : (y, L.point q) ∈ t.toData.wholeGraph D L) : y = obs t q := by
  letI := D.curves.curves 0 (2+r)
  letI := D.curves.points 0 (2+r)
  haveI : T2Space (DM.PointedClasses 0 (2+r)) :=
    (hData.atlas r (stable_of_pos L.positive)).2.2.2.1
  have hpt : Continuous L.point :=
    (continuous_pointCurve D.curves hcf L).comp (continuous_curveMk t.tree)
  by_contra hne
  obtain ⟨U, V, hU, hV, hyU, hoV, hUV⟩ := t2_separation hne
  let N : Set t.tree.Preimage := {q' | Dom t q' ∧ obs t q' ∈ V}
  have hN : IsOpen N := by
    refine isOpen_iff_mem_nhds.2 fun q' hq' => ?_
    exact Filter.inter_mem ((isOpen_dom t).mem_nhds hq'.1)
      ((continuousAt_obs t hq'.1).preimage_mem_nhds (hV.mem_nhds hq'.2))
  have hK : IsClosed (L.point '' Nᶜ) := (hN.isClosed_compl.isCompact.image hpt).isClosed
  have hqK : L.point q ∉ L.point '' Nᶜ := by
    rintro ⟨q', hq', h⟩
    have h1 : L.presentation.curve.symm (t.tree.curveMk q') =
        L.presentation.curve.symm (t.tree.curveMk q) :=
      intoUniversal_injective L.markedCurve hL h
    have h2 := huniq q' (L.presentation.curve.symm.injective h1)
    rw [h2] at hq'
    exact hq' ⟨hq, hoV⟩
  rw [wholeGraph_closure] at hy
  obtain ⟨z, ⟨hzU, hzK⟩, q', -, rfl⟩ := mem_closure_iff.1 hy (U ×ˢ (L.point '' Nᶜ)ᶜ)
    (hU.prod hK.isOpen_compl) ⟨hyU, hqK⟩
  have h3 : q' ∈ N := by
    by_contra h
    exact hzK ⟨q', h, rfl⟩
  exact Set.disjoint_left.1 hUV hzU h3.2

/-- The map of normalizations induced by an isomorphism of presented curves. -/
def domMap {ka kb : ℕ} {T : FloerCylinderTree ka} {T' : FloerCylinderTree kb}
    (P : FloerCurvePresentation T) (Q : FloerCurvePresentation T')
    (e : MarkedCurve.Iso P.marked Q.marked) : T.Preimage ≃ₜ T'.Preimage :=
  (P.normal.symm.trans e.lift.toHomeomorph).trans Q.normal

theorem curveMk_domMap {ka kb : ℕ} {T : FloerCylinderTree ka} {T' : FloerCylinderTree kb}
    (P : FloerCurvePresentation T) (Q : FloerCurvePresentation T')
    (e : MarkedCurve.Iso P.marked Q.marked) (q : T.Preimage) :
    T'.curveMk (domMap P Q e q) = Q.curve (e.hom (P.curve.symm (T.curveMk q))) := by
  have h : P.marked.curve.ν (P.normal.symm q) = P.curve.symm (T.curveMk q) := by
    apply P.curve.injective
    rw [P.commute, P.normal.apply_symm_apply, P.curve.apply_symm_apply]
  change T'.curveMk (Q.normal (e.lift (P.normal.symm q))) = _
  rw [← Q.commute, ← e.hom_ν, h]

/-- Agreement of the observations at generic points extends to the common domain. -/
theorem obs_eq_of_generic {ka kb : ℕ} (a : FloerTrajectory σ γm γp ka)
    (b : FloerTrajectory σ γm γp kb) (Φ : a.tree.Preimage ≃ₜ b.tree.Preimage)
    (h : ∀ q, Dom a q → Dom b (Φ q) →
      (∀ q', b.tree.curveMk q' = b.tree.curveMk (Φ q) → q' = Φ q) → obs a q = obs b (Φ q))
    {q : a.tree.Preimage} (ha : Dom a q) (hb : Dom b (Φ q)) : obs a q = obs b (Φ q) := by
  let G : Set a.tree.Preimage := {q | Dom a q ∧ Dom b (Φ q)}
  have hG : IsOpen G := (isOpen_dom a).inter ((isOpen_dom b).preimage Φ.continuous)
  let S : Set a.tree.Preimage := {q | q ∈ G ∧ ¬ NodePre b.tree (Φ q)}
  have hcl : q ∈ closure S := by
    obtain ⟨c, x⟩ := q
    have hc : Continuous fun y : RiemannSphere => ((c, y) : a.tree.Preimage) :=
      Continuous.prod_mk continuous_const continuous_id
    have hF : {y : RiemannSphere | NodePre b.tree (Φ (c, y))}.Finite :=
      (nodePre_finite b.tree).preimage (f := fun y : RiemannSphere => Φ (c, y))
        fun y _ y' _ e => congrArg Prod.snd (Φ.injective e)
    have hx : x ∈ closure ({y : RiemannSphere | ((c, y) : a.tree.Preimage) ∈ G} ∩
        {y : RiemannSphere | NodePre b.tree (Φ (c, y))}ᶜ) :=
      (dense_compl_finite hF).open_subset_closure_inter (hG.preimage hc) ⟨ha, hb⟩
    exact map_mem_closure hc hx fun y hy => ⟨hy.1, hy.2⟩
  haveI : (𝓝[S] q).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have h1 : Tendsto (obs a) (𝓝[S] q) (𝓝 (obs a q)) :=
    (continuousAt_obs a ha).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun q' => obs b (Φ q')) (𝓝[S] q) (𝓝 (obs b (Φ q))) :=
    ((continuousAt_obs b hb).comp Φ.continuous.continuousAt).mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique (h1.congr' ?_) h2
  filter_upwards [self_mem_nhdsWithin] with q' hq'
  refine h q' hq'.1.1 hq'.1.2 fun q'' h'' => ?_
  rcases nodePre_of_curveMk_eq b.tree h'' with e | ⟨-, e⟩
  · exact e
  · exact absurd e hq'.2

/-! ### The limit curve -/

theorem iso_of_approx (D : GraphMetric (GraphSpace M n)) {A : DM.CurveCharts}
    (hData : Genus0DMData D.curves A) (hcf : GW.ContinuousFibres D.curves)
    {ka kb : ℕ} (a : FloerTrajectory σ γm γp ka) (b : FloerTrajectory σ γm γp kb)
    (hsa : Finite (FloerTrajectory.Aut a)) (hsb : Finite (FloerTrajectory.Aut b))
    {ra rb l : ℕ} (La : FloerAuxMarks a.tree ra) (Lb : FloerAuxMarks b.tree rb) (hLb : Lb.Rigid)
    (hl : 0 < l) (κ : Fin l ↪ Fin ra)
    (hrig : Subsingleton (DM.automorphismGroup (DM.markedRelation 0 (2+l))
      (restrictMarks La.markedCurve.val (sumEmb 2 κ))))
    {kc : ℕ → ℕ} (c : ∀ i, FloerTrajectory σ γm γp (kc i))
    (K : ∀ i, FloerAuxMarks (c i).tree ra)
    (yM : ∀ i, Fin rb → (K i).presentation.marked.curve.C)
    (hMl : ∀ i, GW.legalMarks (K i).presentation.marked.curve.ν
      (Sum.elim (K i).presentation.marked.mark (yM i) ∘ finSumFinEquiv.symm))
    (hMs : ∀ i, DM.IsStable (DM.markedRelation 0 (2+rb))
      (DM.addMarks (K i).presentation.marked rb (yM i) (hMl i)))
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hK : ∀ i, metricGraphClose (FloerAuxMarks.productMetric D.metric D.curves ra)
      ((c i).toData.wholeGraph D (K i)) (a.toData.wholeGraph D La) (ε i))
    (hM : ∀ i, metricGraphClose (FloerAuxMarks.productMetric D.metric D.curves rb)
      ((c i).toData.wholeGraph D ⟨Lb.positive, (K i).presentation, yM i, hMl i, hMs i⟩)
      (b.toData.wholeGraph D Lb) (ε i))
    (hdis : ∀ i (j : Fin l) (m : Fin rb), (K i).y (κ j) ≠ yM i m) :
    ∃ e : MarkedCurve.Iso La.presentation.marked Lb.presentation.marked, (∀ x,
      flatCurve (loopSet a ∪ loopSet b) a (La.presentation.curve x) =
        flatCurve (loopSet a ∪ loopSet b) b (Lb.presentation.curve (e.hom x))) ∧
      ∀ q, Dom a q → Dom b (domMap La.presentation Lb.presentation e q) →
        obs a q = obs b (domMap La.presentation Lb.presentation e q) := by
  set Λ := loopSet a ∪ loopSet b with hΛdef
  have hΛ : LoopLike Λ := (loopLike_loopSet a).union (loopLike_loopSet b)
  haveI := t2Space_test Λ
  have ha : loopSet a ⊆ Λ := subset_union_left
  have hb : loopSet b ⊆ Λ := subset_union_right
  let Mk : ∀ i, FloerAuxMarks (c i).tree rb := fun i =>
    ⟨Lb.positive, (K i).presentation, yM i, hMl i, hMs i⟩
  change ∀ i, metricGraphClose (FloerAuxMarks.productMetric D.metric D.curves rb)
    ((c i).toData.wholeGraph D (Mk i)) (b.toData.wholeGraph D Lb) (ε i) at hM
  -- the curves carrying both sets of auxiliary points
  let y : ∀ i, Fin (l+rb) → (K i).presentation.marked.curve.C := fun i =>
    Sum.elim (fun j => (K i).y (κ j)) (yM i) ∘ finSumFinEquiv.symm
  have hy : ∀ i, GW.legalMarks (K i).presentation.marked.curve.ν
      (Sum.elim (K i).presentation.marked.mark (y i) ∘ finSumFinEquiv.symm) := by
    intro i
    obtain ⟨hLi, hLm, hLn⟩ := marks_legal (K i).legal
    obtain ⟨hMi, hMm, hMn⟩ := marks_legal (hMl i)
    have hyi : Function.Injective (y i) :=
      ((hLi.comp κ.injective).sum_elim hMi fun j m => hdis i j m).comp
        finSumFinEquiv.symm.injective
    have hym : ∀ m j, (K i).presentation.marked.mark m ≠ y i j := by
      intro m j
      obtain ⟨z, rfl⟩ := finSumFinEquiv.surjective j
      rcases z with j | j
      · simpa [y] using hLm m (κ j)
      · simpa [y] using hMm m j
    refine ⟨((K i).presentation.marked.legal.1.sum_elim hyi hym).comp
      finSumFinEquiv.symm.injective, fun m => ?_⟩
    obtain ⟨z, rfl⟩ := finSumFinEquiv.surjective m
    rcases z with m | j
    · simpa using (K i).presentation.marked.legal.2 m
    · obtain ⟨z, rfl⟩ := finSumFinEquiv.surjective j
      rcases z with j | j
      · simpa [y] using hLn (κ j)
      · simpa [y] using hMn j
  let Cpre : ∀ i, MarkedCurve 0 (2+(l+rb)) := fun i =>
    DM.addMarks (K i).presentation.marked (l+rb) (y i) (hy i)
  have hyM : ∀ i, (fun j => y i (Fin.natAddEmb l j)) = yM i := by
    intro i
    funext j
    show Sum.elim (fun j => (K i).y (κ j)) (yM i) (finSumFinEquiv.symm (Fin.natAdd l j)) = _
    rw [finSumFinEquiv_symm_apply_natAdd, Sum.elim_inr]
  have hyL : ∀ i, (fun j => y i (Fin.castAddEmb rb j)) = fun j => (K i).y (κ j) := by
    intro i
    funext j
    show Sum.elim (fun j => (K i).y (κ j)) (yM i) (finSumFinEquiv.symm (Fin.castAdd rb j)) = _
    rw [finSumFinEquiv_symm_apply_castAdd, Sum.elim_inl]
  have hMmarks : ∀ i m, (restrictMarks (Cpre i) (sumEmb 2 (Fin.natAddEmb l))).mark m =
      (Mk i).markedCurve.val.mark m := by
    intro i m
    change (Sum.elim (K i).presentation.marked.mark (y i) ∘ finSumFinEquiv.symm)
        (sumEmb 2 (Fin.natAddEmb l) m) =
      (Sum.elim (K i).presentation.marked.mark (yM i) ∘ finSumFinEquiv.symm) m
    rw [mark_sumEmb, hyM]
  let hMiso : ∀ i, MarkedCurve.Iso (restrictMarks (Cpre i) (sumEmb 2 (Fin.natAddEmb l)))
      (Mk i).markedCurve.val := fun i =>
    identIso (X := restrictMarks (Cpre i) (sumEmb 2 (Fin.natAddEmb l)))
      (Mk i).markedCurve.val.legal (hMmarks i)
  have hCst : ∀ i, DM.IsStable (DM.markedRelation 0 (2+(l+rb))) (Cpre i) := fun i =>
    isStable_of_restrict (Cpre i) (sumEmb 2 (Fin.natAddEmb l))
      (DM.IsStable.congr _ (DM.markedIso_iff_nonemptyIso.mpr ⟨(hMiso i).symm⟩) (Mk i).stable)
  let Cst : ℕ → DM.StableMarked 0 (2+(l+rb)) := fun i => ⟨Cpre i, hCst i⟩
  have hmC : DM.stableRange 0 (2+(l+rb)) := stable_of_pos (by omega)
  obtain ⟨FM, hFM⟩ := exists_forgetful_aux hData Lb.positive
    (Fin.natAddEmb l : Fin rb ↪ Fin (l+rb))
  obtain ⟨FI, hFI⟩ := exists_forgetful_aux hData hl (Fin.castAddEmb rb : Fin l ↪ Fin (l+rb))
  obtain ⟨Fρ, hFρ⟩ := exists_forgetful_aux hData hl κ
  haveI := hrig
  let AI : DM.StableMarked 0 (2+l) := ⟨restrictMarks La.markedCurve.val (sumEmb 2 κ),
    show Finite (DM.automorphismGroup (DM.markedRelation 0 (2+l))
      (restrictMarks La.markedCurve.val (sumEmb 2 κ))) from inferInstance⟩
  have E1 : ∀ i (z : (Cst i).val.curve.C),
      FM (intoUniversal (Cst i) z) = intoUniversal (Mk i).markedCurve z := fun i z =>
    realizes_of_iso hFM (Cst i) (Mk i).markedCurve (hMiso i) z
  have E2 : ∀ i (z : (Cst i).val.curve.C),
      FI (intoUniversal (Cst i) z) = Fρ (intoUniversal (K i).markedCurve z) := by
    intro i z
    have hm : ∀ m, (restrictMarks (Cpre i) (sumEmb 2 (Fin.castAddEmb rb))).mark m =
        (restrictMarks (K i).markedCurve.val (sumEmb 2 κ)).mark m := by
      intro m
      change (Sum.elim (K i).presentation.marked.mark (y i) ∘ finSumFinEquiv.symm)
          (sumEmb 2 (Fin.castAddEmb rb) m) =
        (Sum.elim (K i).presentation.marked.mark (K i).y ∘ finSumFinEquiv.symm) (sumEmb 2 κ m)
      rw [mark_sumEmb, mark_sumEmb, hyL]
    exact realizes_agree hFI hFρ (Cst i) (K i).markedCurve
      (identIso (X := restrictMarks (Cpre i) (sumEmb 2 (Fin.castAddEmb rb)))
        (restrictMarks (K i).markedCurve.val (sumEmb 2 κ)).legal hm) z
  have E3 : ∀ v : La.presentation.marked.curve.C,
      Fρ (intoUniversal La.markedCurve v) = intoUniversal AI v := fun v =>
    realizes_of_iso hFρ La.markedCurve AI (MarkedCurve.Iso.refl AI.val) v
  let wp : ∀ i, (c i).tree.Preimage → (Cst i).val.curve.C := fun i q =>
    (K i).presentation.curve.symm ((c i).tree.curveMk q)
  have E1' : ∀ i q, FM (intoUniversal (Cst i) (wp i q)) = (Mk i).point q := fun i q =>
    E1 i (wp i q)
  have E2' : ∀ i q, FI (intoUniversal (Cst i) (wp i q)) = Fρ ((K i).point q) := fun i q =>
    E2 i (wp i q)
  -- compactness
  letI := D.curves.curves 0 (2+(l+rb))
  letI := D.curves.points 0 (2+(l+rb))
  obtain ⟨hcS, htS, hcP, htP, hco, -⟩ := hData.atlas (l+rb) hmC
  haveI := hcS
  haveI := htS
  haveI := hcP
  haveI := htP
  obtain ⟨γ0, -, ψ, hψ, hγ⟩ := isCompact_univ.tendsto_subseq
    (fun i => mem_univ (DM.DMcoarsePoint (DM.markedRelation 0 (2+(l+rb))) (Cst i)))
  obtain ⟨Cs, rfl⟩ := Quotient.exists_rep γ0
  have hlift : ∀ w : ∀ i, (Cst (ψ i)).val.curve.C, ∃ θ : ℕ → ℕ, StrictMono θ ∧
      ∃ z : Cs.val.curve.C, Tendsto (fun i => intoUniversal (Cst (ψ (θ i))) (w (θ i))) atTop
        (𝓝 (intoUniversal Cs z)) := by
    intro w
    obtain ⟨r, -, θ, hθ, hr⟩ := isCompact_univ.tendsto_subseq
      (fun i => mem_univ (intoUniversal (Cst (ψ i)) (w i)))
    have h1 : DM.UniversalCurve.coarseProjQuot (DM.markedRelation 0 (2+(l+rb))) r =
        DM.DMcoarsePoint (DM.markedRelation 0 (2+(l+rb))) Cs :=
      tendsto_nhds_unique ((hco.tendsto r).comp hr) (hγ.comp hθ.tendsto_atTop)
    obtain ⟨z, hz⟩ := (DM.coarseFibre_orbits _ Cs).1 ⟨r, h1⟩
    have hz' : intoUniversal Cs z = r := congrArg Subtype.val hz
    exact ⟨θ, hθ, z, hz' ▸ hr⟩
  letI := D.curves.points 0 (2+rb)
  letI := D.curves.points 0 (2+l)
  letI := D.curves.points 0 (2+ra)
  haveI : T2Space (DM.PointedClasses 0 (2+rb)) := by
    letI := D.curves.curves 0 (2+rb)
    exact (hData.atlas rb (stable_of_pos Lb.positive)).2.2.2.1
  haveI : T2Space (DM.PointedClasses 0 (2+l)) := by
    letI := D.curves.curves 0 (2+l)
    exact (hData.atlas l (stable_of_pos hl)).2.2.2.1
  haveI : T2Space (DM.PointedClasses 0 (2+ra)) := by
    letI := D.curves.curves 0 (2+ra)
    exact (hData.atlas ra (stable_of_pos La.positive)).2.2.2.1
  have hident : ∀ {m' : ℕ} (ι : Fin m' ↪ Fin (2+(l+rb)))
      (F : DM.PointedClasses 0 (2+(l+rb)) → DM.PointedClasses 0 m')
      (_ : Realizes D.curves ι F)
      (_ : letI := D.curves.points 0 m'; T2Space (DM.PointedClasses 0 m'))
      (S : DM.StableMarked 0 m') (v : S.val.curve.C) (w : ∀ i, (Cst (ψ i)).val.curve.C),
      (letI := D.curves.points 0 m';
        Tendsto (fun i => F (intoUniversal (Cst (ψ i)) (w i))) atTop (𝓝 (intoUniversal S v))) →
      ∃ p : Cs.val.curve.C → S.val.curve.C, Contraction (restrictMarks Cs.val ι) S.val p ∧
        ∀ z, F (intoUniversal Cs z) = intoUniversal S (p z) := by
    intro m' ι F hF hT2 S v w hw
    letI := D.curves.points 0 m'
    haveI := hT2
    obtain ⟨θ, hθ, z0, hz0⟩ := hlift w
    have h1 : F (intoUniversal Cs z0) = intoUniversal S v :=
      tendsto_nhds_unique ((hF.1.tendsto _).comp hz0) (hw.comp hθ.tendsto_atTop)
    obtain ⟨T, t, ht, hFt⟩ := hF.2 Cs
    rw [hFt] at h1
    have h2 : DM.DMcoarsePoint (DM.markedRelation 0 m') T =
        DM.DMcoarsePoint (DM.markedRelation 0 m') S :=
      congrArg (DM.UniversalCurve.coarseProjQuot (DM.markedRelation 0 m')) h1
    obtain ⟨e⟩ := DM.markedIso_iff_nonemptyIso.mp ((DM.DMcoarsePoint_eq _ T S).mp h2)
    refine ⟨fun z => e.hom (t z), contraction_trans ht (Contraction.iso e), fun z => ?_⟩
    rw [hFt, intoUniversal_iso T S e]
  have hεψ : Tendsto (fun i => ε (ψ i)) atTop (𝓝 0) := hε.comp hψ.tendsto_atTop
  -- reading the graphs on the presented curves
  have hseqa : ∀ v : La.presentation.marked.curve.C, ∃ y0,
      (y0, intoUniversal La.markedCurve v) ∈ a.toData.wholeGraph D La ∧
      collapse Λ y0 = flatCurve Λ a (La.presentation.curve v) := by
    intro v
    obtain ⟨q, hq⟩ := (isQuotientMap_curveMk a.tree).surjective (La.presentation.curve v)
    obtain ⟨y0, h1, h2⟩ := exists_flat_mem_graph D hData hcf Λ a ha La q
    have hpq : La.point q = intoUniversal La.markedCurve v := by
      show intoUniversal La.markedCurve (La.presentation.curve.symm (a.tree.curveMk q)) = _
      rw [hq, Homeomorph.symm_apply_apply]
    refine ⟨y0, hpq ▸ h1, h2.trans ?_⟩
    rw [← hq, flatCurve_mk]
  have hseqb : ∀ v : Lb.presentation.marked.curve.C, ∃ y0,
      (y0, intoUniversal Lb.markedCurve v) ∈ b.toData.wholeGraph D Lb ∧
      collapse Λ y0 = flatCurve Λ b (Lb.presentation.curve v) := by
    intro v
    obtain ⟨q, hq⟩ := (isQuotientMap_curveMk b.tree).surjective (Lb.presentation.curve v)
    obtain ⟨y0, h1, h2⟩ := exists_flat_mem_graph D hData hcf Λ b hb Lb q
    have hpq : Lb.point q = intoUniversal Lb.markedCurve v := by
      show intoUniversal Lb.markedCurve (Lb.presentation.curve.symm (b.tree.curveMk q)) = _
      rw [hq, Homeomorph.symm_apply_apply]
    refine ⟨y0, hpq ▸ h1, h2.trans ?_⟩
    rw [← hq, flatCurve_mk]
  have hgraa : ∀ z ∈ a.toData.wholeGraph D La, ∃ v, z.2 = intoUniversal La.markedCurve v ∧
      collapse Λ z.1 = flatCurve Λ a (La.presentation.curve v) := by
    intro z hz
    obtain ⟨q, h1, h2⟩ := mem_graph_flat D hData hcf Λ a ha La hz
    refine ⟨La.presentation.curve.symm (a.tree.curveMk q), h1, ?_⟩
    rw [Homeomorph.apply_symm_apply, flatCurve_mk]
    exact h2
  have hgrab : ∀ z ∈ b.toData.wholeGraph D Lb, ∃ v, z.2 = intoUniversal Lb.markedCurve v ∧
      collapse Λ z.1 = flatCurve Λ b (Lb.presentation.curve v) := by
    intro z hz
    obtain ⟨q, h1, h2⟩ := mem_graph_flat D hData hcf Λ b hb Lb hz
    refine ⟨Lb.presentation.curve.symm (b.tree.curveMk q), h1, ?_⟩
    rw [Homeomorph.apply_symm_apply, flatCurve_mk]
    exact h2
  have hIlim : ∀ (v : La.presentation.marked.curve.C) (q : ∀ i, (c (ψ i)).tree.Preimage),
      Tendsto (fun i => (K (ψ i)).point (q i)) atTop (𝓝 (intoUniversal La.markedCurve v)) →
      Tendsto (fun i => FI (intoUniversal (Cst (ψ i)) (wp (ψ i) (q i)))) atTop
        (𝓝 (intoUniversal AI v)) := by
    intro v q hq
    rw [← E3 v]
    exact Tendsto.congr (fun i => (E2' (ψ i) (q i)).symm) ((hFρ.1.tendsto _).comp hq)
  -- the two contractions of the limit curve
  have hpa0 : ∃ p : Cs.val.curve.C → AI.val.curve.C,
      Contraction (restrictMarks Cs.val (sumEmb 2 (Fin.castAddEmb rb))) AI.val p ∧
      ∀ z, FI (intoUniversal Cs z) = intoUniversal AI (p z) := by
    obtain ⟨va⟩ : Nonempty La.presentation.marked.curve.C := by
      haveI := infinite_curve La.presentation.marked.curve
      infer_instance
    obtain ⟨y0, hy0, -⟩ := hseqa va
    obtain ⟨q, -, -, hq2⟩ := exists_seq_raw D (fun i => c (ψ i)) (fun i => K (ψ i)) a La
      (fun i => ε (ψ i)) hεψ (fun i => hK (ψ i)) hy0
    exact hident _ FI hFI inferInstance AI va _ (hIlim va q hq2)
  have hpb0 : ∃ p : Cs.val.curve.C → Lb.markedCurve.val.curve.C,
      Contraction (restrictMarks Cs.val (sumEmb 2 (Fin.natAddEmb l))) Lb.markedCurve.val p ∧
      ∀ z, FM (intoUniversal Cs z) = intoUniversal Lb.markedCurve (p z) := by
    obtain ⟨vb⟩ : Nonempty Lb.presentation.marked.curve.C := by
      haveI := infinite_curve Lb.presentation.marked.curve
      infer_instance
    obtain ⟨y0, hy0, -⟩ := hseqb vb
    obtain ⟨q, -, -, hq2⟩ := exists_seq_raw D (fun i => c (ψ i)) (fun i => Mk (ψ i)) b Lb
      (fun i => ε (ψ i)) hεψ (fun i => hM (ψ i)) hy0
    exact hident _ FM hFM inferInstance Lb.markedCurve vb (fun i => wp (ψ i) (q i))
      (Tendsto.congr (fun i => (E1' (ψ i) (q i)).symm) hq2)
  obtain ⟨pa, hpa, hpa'⟩ := hpa0
  obtain ⟨pb, hpb, hpb'⟩ := hpb0
  have hga : ∀ z, (∀ z', pa z' = pa z → z' = z) →
      flatCurve Λ a (La.presentation.curve (pa z)) =
        flatCurve Λ b (Lb.presentation.curve (pb z)) := by
    intro z hz
    obtain ⟨y0, hy0, hyf⟩ := hseqa (pa z)
    obtain ⟨q, hq, hq1, hq2⟩ := exists_seq_raw D (fun i => c (ψ i)) (fun i => K (ψ i)) a La
      (fun i => ε (ψ i)) hεψ (fun i => hK (ψ i)) hy0
    have h1 := hIlim (pa z) q hq2
    obtain ⟨θ, hθ, z', hz'⟩ := hlift (fun i => wp (ψ i) (q i))
    have h2 : FI (intoUniversal Cs z') = intoUniversal AI (pa z) :=
      tendsto_nhds_unique ((hFI.1.tendsto _).comp hz') (h1.comp hθ.tendsto_atTop)
    rw [hpa' z'] at h2
    have h3 : z' = z := hz z' (intoUniversal_injective AI hrig h2)
    rw [h3] at hz'
    have h4 : Tendsto (fun i => (Mk (ψ (θ i))).point (q (θ i))) atTop
        (𝓝 (intoUniversal Lb.markedCurve (pb z))) := by
      rw [← hpb' z]
      exact Tendsto.congr (fun i => E1' (ψ (θ i)) (q (θ i))) ((hFM.1.tendsto _).comp hz')
    obtain ⟨zb, hzb, χ, hχ, hb1, hb2⟩ := exists_subseq_graph D hData (fun i => c (ψ (θ i)))
      (fun i => Mk (ψ (θ i))) b Lb (fun i => ε (ψ (θ i))) (hεψ.comp hθ.tendsto_atTop)
      (fun i => hM (ψ (θ i))) (fun i => q (θ i)) (fun i => hq (θ i))
    have h5 : zb.1 = y0 := tendsto_nhds_unique hb1 (hq1.comp ((hθ.comp hχ).tendsto_atTop))
    have h6 : zb.2 = intoUniversal Lb.markedCurve (pb z) :=
      tendsto_nhds_unique hb2 (h4.comp hχ.tendsto_atTop)
    obtain ⟨v, hv1, hv2⟩ := hgrab zb hzb
    have h7 : v = pb z := intoUniversal_injective Lb.markedCurve hLb (hv1.symm.trans h6)
    rw [← hyf, ← h5, hv2, h7]
  have hgb : ∀ z, (∀ z', pb z' = pb z → z' = z) →
      flatCurve Λ a (La.presentation.curve (pa z)) =
        flatCurve Λ b (Lb.presentation.curve (pb z)) := by
    intro z hz
    obtain ⟨y0, hy0, hyf⟩ := hseqb (pb z)
    obtain ⟨q, hq, hq1, hq2⟩ := exists_seq_raw D (fun i => c (ψ i)) (fun i => Mk (ψ i)) b Lb
      (fun i => ε (ψ i)) hεψ (fun i => hM (ψ i)) hy0
    have h1 : Tendsto (fun i => FM (intoUniversal (Cst (ψ i)) (wp (ψ i) (q i)))) atTop
        (𝓝 (intoUniversal Lb.markedCurve (pb z))) :=
      Tendsto.congr (fun i => (E1' (ψ i) (q i)).symm) hq2
    obtain ⟨θ, hθ, z', hz'⟩ := hlift (fun i => wp (ψ i) (q i))
    have h2 : FM (intoUniversal Cs z') = intoUniversal Lb.markedCurve (pb z) :=
      tendsto_nhds_unique ((hFM.1.tendsto _).comp hz') (h1.comp hθ.tendsto_atTop)
    rw [hpb' z'] at h2
    have h3 : z' = z := hz z' (intoUniversal_injective Lb.markedCurve hLb h2)
    rw [h3] at hz'
    have h4 : Tendsto (fun i => Fρ ((K (ψ (θ i))).point (q (θ i)))) atTop
        (𝓝 (intoUniversal AI (pa z))) := by
      rw [← hpa' z]
      exact Tendsto.congr (fun i => E2' (ψ (θ i)) (q (θ i))) ((hFI.1.tendsto _).comp hz')
    obtain ⟨za, hza, χ, hχ, ha1, ha2⟩ := exists_subseq_graph D hData (fun i => c (ψ (θ i)))
      (fun i => K (ψ (θ i))) a La (fun i => ε (ψ (θ i))) (hεψ.comp hθ.tendsto_atTop)
      (fun i => hK (ψ (θ i))) (fun i => q (θ i)) (fun i => hq (θ i))
    have h5 : za.1 = y0 := tendsto_nhds_unique ha1 (hq1.comp ((hθ.comp hχ).tendsto_atTop))
    have h6 : Fρ za.2 = intoUniversal AI (pa z) :=
      tendsto_nhds_unique ((hFρ.1.tendsto _).comp ha2) (h4.comp hχ.tendsto_atTop)
    obtain ⟨v, hv1, hv2⟩ := hgraa za hza
    rw [hv1, E3] at h6
    have h7 : v = pa z := intoUniversal_injective AI hrig h6
    rw [← hyf, ← h5, hv2, h7]
  have hagree : ∀ z : Cs.val.curve.C,
      flatCurve Λ a (La.presentation.curve (pa z)) =
        flatCurve Λ b (Lb.presentation.curve (pb z)) :=
    eq_of_generic Cs.val (B₁ := La.presentation.marked.curve)
      (B₂ := Lb.presentation.marked.curve)
      (contr_of_contraction hpa) (contr_of_contraction hpb)
      (fun x => flatCurve Λ a (La.presentation.curve x))
      (fun x => flatCurve Λ b (Lb.presentation.curve x))
      ((continuous_flatCurve Λ a ha).comp La.presentation.curve.continuous)
      ((continuous_flatCurve Λ b hb).comp Lb.presentation.curve.continuous) hga hgb
  -- restrict to the original marks
  have e1 : ∀ m, (restrictMarks Cs.val (Fin.castAddEmb (l+rb))).mark m =
      (restrictMarks (restrictMarks Cs.val (sumEmb 2 (Fin.castAddEmb rb)))
        (Fin.castAddEmb l)).mark m := by
    intro m
    change Cs.val.mark (Fin.castAdd (l+rb) m) =
      Cs.val.mark (sumEmb 2 (Fin.castAddEmb rb) (Fin.castAdd l m))
    rw [sumEmb_castAdd]
  have e1' : ∀ m, (restrictMarks Cs.val (Fin.castAddEmb (l+rb))).mark m =
      (restrictMarks (restrictMarks Cs.val (sumEmb 2 (Fin.natAddEmb l)))
        (Fin.castAddEmb rb)).mark m := by
    intro m
    change Cs.val.mark (Fin.castAdd (l+rb) m) =
      Cs.val.mark (sumEmb 2 (Fin.natAddEmb l) (Fin.castAdd rb m))
    rw [sumEmb_castAdd]
  have e2 : ∀ m, (restrictMarks AI.val (Fin.castAddEmb l)).mark m =
      La.presentation.marked.mark m := by
    intro m
    change (Sum.elim La.presentation.marked.mark La.y ∘ finSumFinEquiv.symm)
      (sumEmb 2 κ (Fin.castAdd l m)) = _
    rw [sumEmb_castAdd]
    simp
  have e2' : ∀ m, (restrictMarks Lb.markedCurve.val (Fin.castAddEmb rb)).mark m =
      Lb.presentation.marked.mark m := by
    intro m
    change (Sum.elim Lb.presentation.marked.mark Lb.y ∘ finSumFinEquiv.symm) (Fin.castAdd rb m) = _
    simp
  have pa' : Contraction (restrictMarks Cs.val (Fin.castAddEmb (l+rb))) La.presentation.marked
      pa :=
    contraction_trans (Contraction.iso (identIso
        (X := restrictMarks Cs.val (Fin.castAddEmb (l+rb)))
        (restrictMarks (restrictMarks Cs.val (sumEmb 2 (Fin.castAddEmb rb)))
          (Fin.castAddEmb l)).legal e1))
      (contraction_trans (contraction_restrict hpa (Fin.castAddEmb l))
        (Contraction.iso (identIso (X := restrictMarks AI.val (Fin.castAddEmb l))
          La.presentation.marked.legal e2)))
  have pb' : Contraction (restrictMarks Cs.val (Fin.castAddEmb (l+rb))) Lb.presentation.marked
      pb :=
    contraction_trans (Contraction.iso (identIso
        (X := restrictMarks Cs.val (Fin.castAddEmb (l+rb)))
        (restrictMarks (restrictMarks Cs.val (sumEmb 2 (Fin.natAddEmb l)))
          (Fin.castAddEmb rb)).legal e1'))
      (contraction_trans (contraction_restrict hpb (Fin.castAddEmb rb))
        (Contraction.iso (identIso (X := restrictMarks Lb.markedCurve.val (Fin.castAddEmb rb))
          Lb.presentation.marked.legal e2')))
  obtain ⟨e, he⟩ := iso_of_contractions pa' pb'
    (fun x => flatCurve Λ a (La.presentation.curve x))
    (fun x => flatCurve Λ b (Lb.presentation.curve x))
    (noConst_flat hΛ a hsa La.presentation) (noConst_flat hΛ b hsb Lb.presentation) hagree
  refine ⟨e, fun x => ?_, fun q0 ha0 hb0 => ?_⟩
  · obtain ⟨z, rfl⟩ := pa'.onto x
    rw [he z]
    exact hagree z
  refine obs_eq_of_generic a b (domMap La.presentation Lb.presentation e)
    (fun q hq hq' huniq => ?_) ha0 hb0
  have hy0 : (obs a q, intoUniversal La.markedCurve
      (La.presentation.curve.symm (a.tree.curveMk q))) ∈ a.toData.wholeGraph D La := by
    change (obs a q, La.point q) ∈ a.toData.wholeGraph D La
    rw [wholeGraph_closure]
    exact subset_closure ⟨q, hq, rfl⟩
  obtain ⟨qq, hqq, hq1, hq2⟩ := exists_seq_raw D (fun i => c (ψ i)) (fun i => K (ψ i)) a La
    (fun i => ε (ψ i)) hεψ (fun i => hK (ψ i)) hy0
  have h1 := hIlim (La.presentation.curve.symm (a.tree.curveMk q)) qq hq2
  obtain ⟨θ, hθ, z', hz'⟩ := hlift (fun i => wp (ψ i) (qq i))
  have h2 : FI (intoUniversal Cs z') =
      intoUniversal AI (La.presentation.curve.symm (a.tree.curveMk q)) :=
    tendsto_nhds_unique ((hFI.1.tendsto _).comp hz') (h1.comp hθ.tendsto_atTop)
  rw [hpa' z'] at h2
  have h3 : pa z' = La.presentation.curve.symm (a.tree.curveMk q) :=
    intoUniversal_injective AI hrig h2
  have h4 : Tendsto (fun i => (Mk (ψ (θ i))).point (qq (θ i))) atTop
      (𝓝 (intoUniversal Lb.markedCurve (pb z'))) := by
    rw [← hpb' z']
    exact Tendsto.congr (fun i => E1' (ψ (θ i)) (qq (θ i))) ((hFM.1.tendsto _).comp hz')
  obtain ⟨zb, hzb, χ, hχ, hb1, hb2⟩ := exists_subseq_graph D hData (fun i => c (ψ (θ i)))
    (fun i => Mk (ψ (θ i))) b Lb (fun i => ε (ψ (θ i))) (hεψ.comp hθ.tendsto_atTop)
    (fun i => hM (ψ (θ i))) (fun i => qq (θ i)) (fun i => hqq (θ i))
  have h5 : zb.1 = obs a q := tendsto_nhds_unique hb1 (hq1.comp ((hθ.comp hχ).tendsto_atTop))
  have h6 : zb.2 = intoUniversal Lb.markedCurve (pb z') :=
    tendsto_nhds_unique hb2 (h4.comp hχ.tendsto_atTop)
  have h8 : Lb.point (domMap La.presentation Lb.presentation e q) =
      intoUniversal Lb.markedCurve (pb z') := by
    change intoUniversal Lb.markedCurve (Lb.presentation.curve.symm
      (b.tree.curveMk (domMap La.presentation Lb.presentation e q))) = _
    rw [curveMk_domMap, Homeomorph.symm_apply_apply, ← he z', h3]
  have h9 : zb = (obs a q, Lb.point (domMap La.presentation Lb.presentation e q)) :=
    Prod.ext h5 (h6.trans h8.symm)
  exact graph_value D hData hcf b Lb hLb hq' huniq (h9 ▸ hzb)

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Hausdorff
