import ImplicitAtlas.Specs.Full.HF.TrajBasisT2Split
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Present.Graph
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Present.Marks
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Present.Forget

/-!
# Domination between auxiliary marks of one centre

`Dom D c L L'` says that every stable trajectory close to `c` with respect to the marks `L` can be
marked so that it is close to `c` with respect to `L'`. Marks related by a continuous map of the
universal curves dominate each other in one direction, and adding a smooth unmarked point to rigid
marks is dominated by the original marks.
-/

set_option linter.all false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

noncomputable section

open scoped Classical Manifold ContDiff Topology
open Filter Set
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM ImplicitAtlas.Full.HF
open ImplicitAtlas.Full.HF.TrajectoriesSplit
open ImplicitAtlas.Full.DM.Impl.UniversalProjection.SmoothPoint
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactCapHomology.CurveTopology

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Present.Dom

open Graph Marks

/-- A point of a presented domain which is neither a node nor an end has a unique preimage in the
normalization, and that preimage lies on the punctured normalization. -/
theorem preimage_of_smooth {l : ℕ} {T : AN.FloerCylinderTree l} (P : FloerCurvePresentation T)
    (z : P.marked.curve.C) (hz : z ∉ P.marked.curve.nodes)
    (hzm : ∀ i : Fin 2, z ≠ P.marked.mark i) :
    ∃ q : T.Preimage, T.curveMk q = P.curve z ∧
      q.2 ∈ AN.cylinderDomain T.main T.negEnd T.posEnd (T.pieceOf q.1) q.1 ∧
      ∀ v : T.Preimage, T.curveMk v = T.curveMk q → v = q := by
  obtain ⟨q, hq⟩ : ∃ q : T.Preimage, T.curveMk q = P.curve z := Quotient.exists_rep (P.curve z)
  have hν : ∀ v : T.Preimage, T.curveMk v = P.curve z →
      P.marked.curve.ν (P.normal.symm v) = z := by
    intro v hv
    apply P.curve.injective
    rw [P.commute, P.normal.apply_symm_apply, hv]
  have huniq : ∀ v : T.Preimage, T.curveMk v = P.curve z → v = q := by
    intro v hv
    by_contra hne
    exact hz ⟨P.normal.symm v, P.normal.symm q, fun h => hne (P.normal.symm.injective h),
      hν v hv, hν q hq⟩
  refine ⟨q, hq, ?_, fun v hv => huniq v (hv.trans hq)⟩
  rw [mem_cylinderDomain_iff_not_range]
  rintro ⟨i, hi⟩
  have hi' : T.markPoint i = P.curve z := hi.trans hq
  by_cases h0 : i = 0
  · subst h0
    exact hzm 0 (P.curve.injective (hi'.symm.trans P.minus.symm))
  by_cases hl : i = Fin.last l
  · subst hl
    exact hzm 1 (P.curve.injective (hi'.symm.trans P.plus.symm))
  have h1 : 0 < i.val := Nat.pos_of_ne_zero fun h => h0 (Fin.ext h)
  have h2 : i.val < l := lt_of_le_of_ne (Nat.lt_succ_iff.1 i.isLt) fun h => hl (Fin.ext h)
  have e1 : T.curveMk (T.negPoint ⟨i.val, h2⟩) = P.curve z := by
    rw [← hi']
    simp [AN.FloerCylinderTree.markPoint, h2]
  have h3 : i.val - 1 < l := by omega
  have h4 : i.val - 1 + 1 < l := by omega
  have e2 : T.curveMk (T.posPoint ⟨i.val - 1, h3⟩) = P.curve z := by
    have h5 : (⟨i.val - 1 + 1, h4⟩ : Fin l) = ⟨i.val, h2⟩ := Fin.ext (by simp; omega)
    rw [T.curveMk_posPoint_eq_negPoint ⟨i.val - 1, h3⟩ h4, h5]
    exact e1
  have h6 := (huniq _ e2).trans (huniq _ e1).symm
  have h7 : T.main ⟨i.val - 1, h3⟩ = T.main ⟨i.val, h2⟩ := congrArg Prod.fst h6
  have h8 := congrArg T.pieceOf h7
  rw [T.main_piece, T.main_piece] at h8
  have h9 : i.val - 1 = i.val := congrArg Fin.val h8
  omega

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}
  {σ : AN.FloerHamiltonianSimplex M.symp n} {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}

/-- Closeness of the whole graphs of `b` with marks `N` and of `c` with marks `L`. -/
def Close (D : GraphMetric (GraphSpace X n)) {k l r : ℕ} (b : FloerTrajectory σ γm γp k)
    (N : FloerAuxMarks b.tree r) (c : FloerTrajectory σ γm γp l) (L : FloerAuxMarks c.tree r)
    (ε : ℝ) : Prop :=
  metricGraphClose (FloerAuxMarks.productMetric D.metric D.curves r)
    (b.toData.wholeGraph D N) (c.toData.wholeGraph D L) ε

theorem Close.mono {D : GraphMetric (GraphSpace X n)} {k l r : ℕ}
    {b : FloerTrajectory σ γm γp k} {N : FloerAuxMarks b.tree r}
    {c : FloerTrajectory σ γm γp l} {L : FloerAuxMarks c.tree r} {θ ε : ℝ}
    (h : Close D b N c L θ) (hle : θ ≤ ε) : Close D b N c L ε := by
  unfold Close metricGraphClose at h ⊢
  refine ⟨fun y hy => ?_, fun z hz => ?_⟩
  · obtain ⟨z, hz, h'⟩ := h.1 y hy
    exact ⟨z, hz, lt_of_lt_of_le h' hle⟩
  · obtain ⟨y, hy, h'⟩ := h.2 z hz
    exact ⟨y, hy, lt_of_lt_of_le h' hle⟩

def Dom (D : GraphMetric (GraphSpace X n)) {l r s : ℕ} (c : FloerTrajectory σ γm γp l)
    (L : FloerAuxMarks c.tree r) (L' : FloerAuxMarks c.tree s) : Prop :=
  ∀ η > 0, ∃ θ > 0, ∀ (b : StableTrajectory σ γm γp) (N : FloerAuxMarks b.1.2.tree r),
    Close D b.1.2 N c L θ → ∃ N' : FloerAuxMarks b.1.2.tree s, Close D b.1.2 N' c L' η

theorem Dom.refl (D : GraphMetric (GraphSpace X n)) {l r : ℕ} (c : FloerTrajectory σ γm γp l)
    (L : FloerAuxMarks c.tree r) : Dom D c L L :=
  fun η hη => ⟨η, hη, fun _ N h => ⟨N, h⟩⟩

theorem Dom.trans {D : GraphMetric (GraphSpace X n)} {l r s t : ℕ}
    {c : FloerTrajectory σ γm γp l} {L : FloerAuxMarks c.tree r} {L' : FloerAuxMarks c.tree s}
    {L'' : FloerAuxMarks c.tree t} (h1 : Dom D c L L') (h2 : Dom D c L' L'') : Dom D c L L'' := by
  intro η hη
  obtain ⟨θ2, hθ2, h2'⟩ := h2 η hη
  obtain ⟨θ1, hθ1, h1'⟩ := h1 θ2 hθ2
  refine ⟨θ1, hθ1, fun b N h => ?_⟩
  obtain ⟨N', h'⟩ := h1' b N h
  exact h2' b N' h'

theorem dom_of_seq (D : GraphMetric (GraphSpace X n)) {l r s : ℕ}
    (c : FloerTrajectory σ γm γp l) (L : FloerAuxMarks c.tree r) (L' : FloerAuxMarks c.tree s)
    (h : ∀ (b : ℕ → StableTrajectory σ γm γp) (N : ∀ m, FloerAuxMarks (b m).1.2.tree r),
      (∀ θ > 0, ∀ᶠ m in atTop, Close D (b m).1.2 (N m) c L θ) →
      ∀ η > 0, ∃ m, ∃ N' : FloerAuxMarks (b m).1.2.tree s, Close D (b m).1.2 N' c L' η) :
    Dom D c L L' := by
  intro η hη
  refine Classical.byContradiction fun hcon => ?_
  have hc : ∀ m : ℕ, ∃ (b : StableTrajectory σ γm γp) (N : FloerAuxMarks b.1.2.tree r),
      Close D b.1.2 N c L (1/((m:ℝ)+1)) ∧
        ∀ N' : FloerAuxMarks b.1.2.tree s, ¬ Close D b.1.2 N' c L' η := by
    intro m
    refine Classical.byContradiction fun hm => ?_
    refine hcon ⟨1/((m:ℝ)+1), by positivity, fun b N hbN => ?_⟩
    exact Classical.byContradiction fun hb => hm ⟨b, N, hbN, fun N' hN' => hb ⟨N', hN'⟩⟩
  choose b N hN hbad using hc
  have hconv : ∀ θ > 0, ∀ᶠ m in atTop, Close D (b m).1.2 (N m) c L θ := by
    intro θ hθ
    have h1 : ∀ᶠ m : ℕ in atTop, 1/((m:ℝ)+1) < θ :=
      tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hθ)
    filter_upwards [h1] with m hm
    exact Close.mono (hN m) hm.le
  obtain ⟨m, N', hN'⟩ := h b N hconv η hη
  exact hbad m N' hN'

/-! ### Marks related by a map of the universal curves -/

theorem dist_product (D : GraphMetric (GraphSpace X n)) (r : ℕ)
    (x y : GraphSpace X n × DM.PointedClasses 0 (2+r)) :
    @dist _ (FloerAuxMarks.productMetric D.metric D.curves r).toPseudoMetricSpace.toDist x y =
      max (@dist _ D.metric.toPseudoMetricSpace.toDist x.1 y.1)
        (@dist _ (D.curves.points 0 (2+r)).toPseudoMetricSpace.toDist x.2 y.2) := rfl

theorem wholeGraph_map (D : GraphMetric (GraphSpace X n)) (hfib : GW.ContinuousFibres D.curves)
    {k r s : ℕ} (b : FloerTrajectory σ γm γp k) (N : FloerAuxMarks b.tree r)
    (N' : FloerAuxMarks b.tree s)
    (f : DM.PointedClasses 0 (2+r) → DM.PointedClasses 0 (2+s))
    (h : ∀ q, N'.point q = f (N.point q)) :
    b.toData.wholeGraph D N' = Prod.map id f '' b.toData.wholeGraph D N := by
  rw [wholeGraph_eq_image D hfib b N', wholeGraph_eq_image D hfib b N, Set.image_image]
  refine Set.image_congr' fun z => ?_
  simp only [Prod.map, id_eq, h]

theorem close_of_map (D : GraphMetric (GraphSpace X n)) (hfib : GW.ContinuousFibres D.curves)
    {r s : ℕ}
    (hK : letI := D.curves.points 0 (2+r); CompactSpace (DM.PointedClasses 0 (2+r)))
    (f : DM.PointedClasses 0 (2+r) → DM.PointedClasses 0 (2+s))
    (hf : letI := D.curves.points 0 (2+r); letI := D.curves.points 0 (2+s); Continuous f)
    {η : ℝ} (hη : 0 < η) :
    ∃ θ > 0, ∀ {k l : ℕ} (b : FloerTrajectory σ γm γp k) (N : FloerAuxMarks b.tree r)
      (N' : FloerAuxMarks b.tree s) (c : FloerTrajectory σ γm γp l) (L : FloerAuxMarks c.tree r)
      (L' : FloerAuxMarks c.tree s), (∀ q, N'.point q = f (N.point q)) →
      (∀ q, L'.point q = f (L.point q)) → Close D b N c L θ → Close D b N' c L' η := by
  letI := D.curves.points 0 (2+r)
  letI := D.curves.points 0 (2+s)
  haveI := hK
  obtain ⟨δ, hδ, hfδ⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hf) η hη
  refine ⟨min δ η, lt_min hδ hη, ?_⟩
  intro k l b N N' c L L' hN hL h
  have key : ∀ x y : GraphSpace X n × DM.PointedClasses 0 (2+r),
      @dist _ (FloerAuxMarks.productMetric D.metric D.curves r).toPseudoMetricSpace.toDist x y
        < min δ η →
      @dist _ (FloerAuxMarks.productMetric D.metric D.curves s).toPseudoMetricSpace.toDist
        (Prod.map id f x) (Prod.map id f y) < η := by
    intro x y hxy
    rw [dist_product] at hxy ⊢
    rw [max_lt_iff] at hxy ⊢
    exact ⟨lt_of_lt_of_le hxy.1 (min_le_right _ _), hfδ (lt_of_lt_of_le hxy.2 (min_le_left _ _))⟩
  unfold Close metricGraphClose at h ⊢
  rw [wholeGraph_map D hfib b N N' f hN, wholeGraph_map D hfib c L L' f hL]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, hyz⟩ := h.1 y hy
    exact ⟨_, ⟨z, hz, rfl⟩, key _ _ hyz⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨y, hy, hzy⟩ := h.2 z hz
    exact ⟨_, ⟨y, hy, rfl⟩, key _ _ hzy⟩

/-! ### Adding one mark -/

/-- The product metric, with its topology identified with the ambient one. -/
def prodM (D : GraphMetric (GraphSpace X n)) (r : ℕ) :
    MetricSpace (GraphSpace X n × DM.PointedClasses 0 (2+r)) :=
  letI : MetricSpace (GraphSpace X n) := D.metric.replaceTopology D.compatible.symm
  letI := D.curves.points 0 (2+r)
  inferInstance

theorem close_iff (D : GraphMetric (GraphSpace X n)) {k l r : ℕ} (b : FloerTrajectory σ γm γp k)
    (N : FloerAuxMarks b.tree r) (c : FloerTrajectory σ γm γp l) (L : FloerAuxMarks c.tree r)
    (ε : ℝ) :
    Close D b N c L ε ↔ metricGraphClose (prodM D r)
      (@closure _ (prodM D r).toUniformSpace.toTopologicalSpace
        ((fun q => (val b q, N.point q)) '' dom b))
      (c.toData.wholeGraph D L) ε := by
  unfold Close
  rw [wholeGraph_eq_closure D b N]
  exact Iff.rfl

theorem point_addOne {l r : ℕ} {T : AN.FloerCylinderTree l} (K : FloerAuxMarks T r)
    (y : K.presentation.marked.curve.C) (hy : y ∉ K.presentation.marked.curve.nodes)
    (hym : y ∉ Set.range K.markedCurve.val.mark) (q : T.Preimage) :
    (addOne K y hy hym).point q =
      intoUniversal (g := 0) (n := 2+r+1)
        ⟨addMark K.markedCurve y hy hym, stable_addMark K.markedCurve y hy hym⟩
        (K.presentation.curve.symm (T.curveMk q)) :=
  intoUniversal_congr (addOne_markedCurve K y hy hym) _ _ HEq.rfl

theorem seqDom_add (D : GraphMetric (GraphSpace X n)) (A : DM.CurveCharts)
    (h : Genus0DMData D.curves A) (hfib : GW.ContinuousFibres D.curves) {l r : ℕ}
    (c : FloerTrajectory σ γm γp l) (L : FloerAuxMarks c.tree r) (hL : L.Rigid)
    (z : L.presentation.marked.curve.C) (hz : z ∉ L.presentation.marked.curve.nodes)
    (hzm : z ∉ Set.range L.markedCurve.val.mark)
    (b : ℕ → StableTrajectory σ γm γp) (N : ∀ m, FloerAuxMarks (b m).1.2.tree r)
    (hN : ∀ θ > 0, ∀ᶠ m in atTop, Close D (b m).1.2 (N m) c L θ) {η : ℝ} (hη : 0 < η) :
    ∃ m, ∃ N' : FloerAuxMarks (b m).1.2.tree (r+1),
      Close D (b m).1.2 N' c (addOne L z hz hzm) η := by
  have hm : stableRange 0 (2+r) := by
    unfold stableRange
    have := L.positive
    omega
  have hm1 : stableRange 0 (2+(r+1)) := by
    unfold stableRange
    omega
  have hzm0 : ∀ i : Fin 2, z ≠ L.presentation.marked.mark i := by
    intro i hi
    have he : L.markedCurve.val.mark (finSumFinEquiv (Sum.inl i)) =
        L.presentation.marked.mark i := addMarks_old _ _ _ _ i
    exact hzm ⟨finSumFinEquiv (Sum.inl i), he.trans hi.symm⟩
  obtain ⟨qz, hqz, hqzd, -⟩ := preimage_of_smooth L.presentation z hz hzm0
  have hzq : L.presentation.curve.symm (c.tree.curveMk qz) = z := by
    rw [hqz, Homeomorph.symm_apply_apply]
  have hat := h.atlas r hm
  have hat1 := h.atlas (r+1) hm1
  have hls := h.lastSection r hm
  have hls1 := h.lastSection (r+1) hm1
  have hswap := h.reorder r 2 (Equiv.swap (0 : Fin 2) 1) (by unfold stableRange; omega)
  have base := AddMark.addMark_tendsto D.curves 0 (2+r) hm (A 0 (2+r) hm) hat hls
    (A 0 (2+(r+1)) hm1) hat1 hls1 hfib hswap L.markedCurve hL
  letI := D.curves.points 0 (2+r)
  letI := D.curves.points 0 (2+(r+1))
  have hKcl : @IsClosed _ (prodM D r).toUniformSpace.toTopologicalSpace
      (c.toData.wholeGraph D L) := by
    rw [wholeGraph_eq_closure D c L]
    exact isClosed_closure
  have hsh : ∀ θ > 0, ∀ᶠ m in atTop, metricGraphClose (prodM D r)
      (@closure _ (prodM D r).toUniformSpace.toTopologicalSpace
        ((fun q => (val (b m).1.2 q, (N m).point q)) '' dom (b m).1.2))
      (c.toData.wholeGraph D L) θ :=
    fun θ hθ => (hN θ hθ).mono fun m hm => (close_iff D _ _ _ _ _).1 hm
  have hgraph : ∀ q ∈ dom c, (val c q, L.point q) ∈ c.toData.wholeGraph D L := by
    intro q hq
    rw [wholeGraph_eq_image D hfib c L]
    exact ⟨(q, val c q), subset_closure ⟨q, hq, rfl⟩, rfl⟩
  have hLq : L.point qz = intoUniversal L.markedCurve z :=
    congrArg (intoUniversal L.markedCurve) hzq
  -- a sequence of points of the nearby domains converging to the new mark
  obtain ⟨p1, hp1, hp1lim⟩ :=
    @seq_of_graphClose _ (prodM D r) _ _ hsh _ (hgraph qz hqzd)
  have hp1lim' : Tendsto p1 atTop (𝓝 (val c qz, L.point qz)) := hp1lim
  obtain ⟨M0, hM0⟩ := eventually_atTop.1 hp1
  have hx1 : ∀ m, ∃ x : (b (m+M0)).1.2.tree.Preimage, x ∈ dom (b (m+M0)).1.2 ∧
      (val (b (m+M0)).1.2 x, (N (m+M0)).point x) = p1 (m+M0) :=
    fun m => hM0 (m+M0) (Nat.le_add_left _ _)
  choose xs hxd hxp using hx1
  let zs : ∀ m, (N (m+M0)).presentation.marked.curve.C := fun m =>
    (N (m+M0)).presentation.curve.symm ((b (m+M0)).1.2.tree.curveMk (xs m))
  have hpt : Tendsto (fun m => (N (m+M0)).point (xs m)) atTop (𝓝 (L.point qz)) := by
    refine ((hp1lim'.comp (tendsto_add_atTop_nat M0)).snd_nhds).congr fun m => ?_
    simp only [Function.comp_apply, ← hxp m]
  have hpt' : Tendsto (fun m => intoUniversal (N (m+M0)).markedCurve (zs m)) atTop
      (𝓝 (intoUniversal L.markedCurve z)) := by
    rw [← hLq]
    exact hpt
  have h1 := (base z z hz hzm (fun m => (N (m+M0)).markedCurve) zs zs hpt' hpt').1
  obtain ⟨M1, hM1⟩ := eventually_atTop.1 h1
  have h2 : ∀ m, zs (m+M1) ∉ (N (m+M1+M0)).presentation.marked.curve.nodes ∧
      zs (m+M1) ∉ Set.range (N (m+M1+M0)).markedCurve.val.mark :=
    fun m => hM1 (m+M1) (Nat.le_add_left _ _)
  let N' : ∀ m, FloerAuxMarks (b (m+M1+M0)).1.2.tree (r+1) := fun m =>
    addOne (N (m+M1+M0)) (zs (m+M1)) (h2 m).1 (h2 m).2
  -- the limit of the new points determined by the limit of the old ones
  have key : ∀ (φ : ℕ → ℕ), Tendsto φ atTop atTop →
      ∀ (w : ∀ i, (b (φ i+M1+M0)).1.2.tree.Preimage) (v : c.tree.Preimage),
      Tendsto (fun i => (N (φ i+M1+M0)).point (w i)) atTop (𝓝 (L.point v)) →
      Tendsto (fun i => (N' (φ i)).point (w i)) atTop (𝓝 ((addOne L z hz hzm).point v)) := by
    intro φ hφ w v hw
    have hzlim : Tendsto (fun i => intoUniversal (N (φ i+M1+M0)).markedCurve (zs (φ i+M1))) atTop
        (𝓝 (intoUniversal L.markedCurve z)) :=
      hpt'.comp ((tendsto_add_atTop_nat M1).comp hφ)
    have h3 := (base z (L.presentation.curve.symm (c.tree.curveMk v)) hz hzm
      (fun i => (N (φ i+M1+M0)).markedCurve) (fun i => zs (φ i+M1))
      (fun i => (N (φ i+M1+M0)).presentation.curve.symm
        ((b (φ i+M1+M0)).1.2.tree.curveMk (w i))) hzlim hw).2 (fun i => h2 (φ i))
    rw [point_addOne L z hz hzm v]
    refine h3.congr fun i => ?_
    exact (point_addOne (N (φ i+M1+M0)) (zs (φ i+M1)) (h2 (φ i)).1 (h2 (φ i)).2 (w i)).symm
  have hcomp : @CompactSpace _ (prodM D (r+1)).toUniformSpace.toTopologicalSpace :=
    @instCompactSpaceProd _ _ _ _ (compact_graph M n) hat1.2.2.1
  have hclose := @graphClose_of_seq _ (prodM D (r+1)) hcomp
    (fun m => (fun q => (val (b (m+M1+M0)).1.2 q, (N' m).point q)) '' dom (b (m+M1+M0)).1.2)
    (c.toData.wholeGraph D (addOne L z hz hzm))
    (by
      rw [wholeGraph_eq_closure D c (addOne L z hz hzm)]
      exact isClosed_closure)
    (by
      intro φ hφ p hp x' hx'
      have hx'' : @Tendsto ℕ (GraphSpace X n × DM.PointedClasses 0 (2+(r+1))) p atTop (𝓝 x') := hx'
      choose w hwd hwp using hp
      have hcpt : CompactSpace (DM.PointedClasses 0 (2+r)) := hat.2.2.1
      obtain ⟨u1, -, ψ, hψ, hu1⟩ := isCompact_univ.tendsto_subseq
        (x := fun i => (N (φ i+M1+M0)).point (w i)) (fun _ => Set.mem_univ _)
      have hφψ : Tendsto (fun i => φ (ψ i)) atTop atTop := (hφ.comp hψ).tendsto_atTop
      have hval : Tendsto (fun i => val (b (φ (ψ i)+M1+M0)).1.2 (w (ψ i))) atTop (𝓝 x'.1) := by
        refine (hx''.comp hψ.tendsto_atTop).fst_nhds.congr fun i => ?_
        simp only [Function.comp_apply, ← hwp (ψ i)]
      have hnew : Tendsto (fun i => (N' (φ (ψ i))).point (w (ψ i))) atTop (𝓝 x'.2) := by
        refine (hx''.comp hψ.tendsto_atTop).snd_nhds.congr fun i => ?_
        simp only [Function.comp_apply, ← hwp (ψ i)]
      have hmono : StrictMono (fun i => φ (ψ i)+M1+M0) := by
        intro i j hij
        have := hφ (hψ hij)
        dsimp only
        omega
      have hmem : (x'.1, u1) ∈ c.toData.wholeGraph D L :=
        @mem_of_graphClose_seq _ (prodM D r)
          (fun m => (fun q => (val (b m).1.2 q, (N m).point q)) '' dom (b m).1.2) _ hKcl hsh
          (fun i => φ (ψ i)+M1+M0) hmono
          (fun i => (val (b (φ (ψ i)+M1+M0)).1.2 (w (ψ i)), (N (φ (ψ i)+M1+M0)).point (w (ψ i))))
          (fun i => ⟨w (ψ i), hwd _, rfl⟩) (x'.1, u1) (hval.prod_mk_nhds hu1)
      rw [wholeGraph_eq_image D hfib c L] at hmem
      obtain ⟨⟨v, g⟩, hvg, he⟩ := hmem
      have he1 : g = x'.1 := congrArg Prod.fst he
      have he2 : L.point v = u1 := congrArg Prod.snd he
      have hlim := key (fun i => φ (ψ i)) hφψ (fun i => w (ψ i)) v (by rw [he2]; exact hu1)
      have he3 : x'.2 = (addOne L z hz hzm).point v := tendsto_nhds_unique hnew hlim
      rw [wholeGraph_eq_image D hfib c (addOne L z hz hzm)]
      exact ⟨(v, g), hvg, Prod.ext he1 he3.symm⟩)
    ((fun q => (val c q, (addOne L z hz hzm).point q)) '' dom c)
    (by
      rw [wholeGraph_eq_closure D c (addOne L z hz hzm)])
    (by
      rintro _ ⟨q, hq, rfl⟩
      obtain ⟨p2, hp2, hp2lim⟩ := @seq_of_graphClose _ (prodM D r) _ _ hsh _ (hgraph q hq)
      have hp2lim' : Tendsto p2 atTop (𝓝 (val c q, L.point q)) := hp2lim
      have hj : Tendsto (fun m : ℕ => m+M1+M0) atTop atTop :=
        (tendsto_add_atTop_nat M0).comp (tendsto_add_atTop_nat M1)
      have hw : ∀ m, ∃ w : (b (m+M1+M0)).1.2.tree.Preimage,
          p2 (m+M1+M0) ∈ (fun q => (val (b (m+M1+M0)).1.2 q, (N (m+M1+M0)).point q)) ''
            dom (b (m+M1+M0)).1.2 →
          w ∈ dom (b (m+M1+M0)).1.2 ∧
            (val (b (m+M1+M0)).1.2 w, (N (m+M1+M0)).point w) = p2 (m+M1+M0) := by
        intro m
        by_cases hmem : p2 (m+M1+M0) ∈
            (fun q => (val (b (m+M1+M0)).1.2 q, (N (m+M1+M0)).point q)) '' dom (b (m+M1+M0)).1.2
        · obtain ⟨w, hwd, hwp⟩ := hmem
          exact ⟨w, fun _ => ⟨hwd, hwp⟩⟩
        · exact ⟨xs (m+M1), fun h => absurd h hmem⟩
      choose w hw using hw
      have hev : ∀ᶠ m in atTop, p2 (m+M1+M0) ∈
          (fun q => (val (b (m+M1+M0)).1.2 q, (N (m+M1+M0)).point q)) '' dom (b (m+M1+M0)).1.2 :=
        hj.eventually hp2
      have hwval : Tendsto (fun m => val (b (m+M1+M0)).1.2 (w m)) atTop (𝓝 (val c q)) := by
        refine (hp2lim'.comp hj).fst_nhds.congr' ?_
        filter_upwards [hev] with m hm
        simp only [Function.comp_apply, ← (hw m hm).2]
      have hwpt : Tendsto (fun m => (N (m+M1+M0)).point (w m)) atTop (𝓝 (L.point q)) := by
        refine (hp2lim'.comp hj).snd_nhds.congr' ?_
        filter_upwards [hev] with m hm
        simp only [Function.comp_apply, ← (hw m hm).2]
      have hnew := key (fun m => m) tendsto_id w q hwpt
      refine ⟨fun m => (val (b (m+M1+M0)).1.2 (w m), (N' m).point (w m)), ?_,
        hwval.prod_mk_nhds hnew⟩
      filter_upwards [hev] with m hm
      exact ⟨w m, (hw m hm).1, rfl⟩)
    η hη
  obtain ⟨m, hm'⟩ := hclose.exists
  exact ⟨m+M1+M0, N' m, (close_iff D _ _ _ _ _).2 hm'⟩

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Present.Dom

end
