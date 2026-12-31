import ImplicitAtlas.Specs.Full.HF.TrajectoriesSplit
import ImplicitAtlas.Impl.Full.HF.StableTrajectories.Gromov
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajAction.MetricIndependence
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ProdIso
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.AuxMarksConcat
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ClutchingPointCont

set_option synthInstance.maxHeartbeats 200000

/-!
# Gromov continuity of the Floer trajectory product map (`GromovContinuity`)

Proves `continuous_prodMap_of_curves_eq`: `prodMap` is continuous for the Gromov topologies when
`D₀.curves = D₁.curves = D.curves = C`, via `wholeGraph_concat` and uniform continuity of
`faceGraph`, `clutchLeft`, `clutchRight`, and `UniversalCurve.coarseProjQuot` on compact spaces.
-/

noncomputable section

open scoped Classical Manifold ContDiff Topology
open Set
open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.HF.TrajectoriesSplit
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajAction.MetricIndependence
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ConcatTree
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ConcatLine
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ConcatTraj
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ProdMap
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ProdIso
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.CurveClutchingMap
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.AuxMarksConcat
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ClutchingPointCont

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.GromovContinuity

/-- Face inclusion on `GraphSpace X m → GraphSpace X n`. -/
def faceGraph {X : Type} [TopologicalSpace X] {m n : ℕ} (e : AN.FloerSimplex.Face m n) :
    GraphSpace X m → GraphSpace X n :=
  fun p => (p.1, p.2.1, AN.FloerSimplex.faceInclusion e p.2.2)

theorem continuous_faceGraph {X : Type} [TopologicalSpace X] {m n : ℕ}
    (e : AN.FloerSimplex.Face m n) : Continuous (faceGraph (X := X) e) :=
  continuous_fst.prod_mk
    ((continuous_fst.comp continuous_snd).prod_mk
      ((continuous_faceInclusion e).comp (continuous_snd.comp continuous_snd)))

private theorem closure_image_eq_of_compact_t2 {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [CompactSpace α] [T2Space β] {f : α → β} (hf : Continuous f) (S : Set α) :
    closure (f '' S) = f '' closure S :=
  Set.Subset.antisymm
    (closure_minimal (Set.image_mono subset_closure) (isClosed_closure.isCompact.image hf).isClosed)
    (image_closure_subset_closure_image hf)

private theorem t2Space_of_metric {α : Type*} {t : TopologicalSpace α} (m : MetricSpace α)
    (h : m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = t) : @T2Space α t := by
  rw [← h]; letI := m; infer_instance

private theorem compactSpace_of_eq {α : Type*} {t₁ t₂ : TopologicalSpace α}
    (h : t₁ = t₂) (hc : @CompactSpace α t₂) : @CompactSpace α t₁ := h ▸ hc

private theorem closure_eq_of_top_eq {α : Type*} {t₁ t₂ : TopologicalSpace α}
    (h : t₁ = t₂) (S : Set α) : @closure α t₁ S = @closure α t₂ S := h ▸ rfl

section Main

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}
  {C : DM.CurveMetrics} {A : DM.CurveCharts} (hData : Genus0DMData C A)
  {m₀ m₁ n : ℕ} {e₀ : AN.FloerSimplex.Face m₀ n} {e₁ : AN.FloerSimplex.Face m₁ n}
  {τ₀ : AN.FloerHamiltonianSimplex M.symp m₀} {τ₁ : AN.FloerHamiltonianSimplex M.symp m₁}
  {σ : AN.FloerHamiltonianSimplex M.symp n}
  (h₀ : IsFaceOf e₀ τ₀ σ) (h₁ : IsFaceOf e₁ τ₁ σ)
  (he₀ : e₀ 0 = 0) (he₁ : e₁ (Fin.last m₁) = Fin.last n) (hmid : e₀ (Fin.last m₀) = e₁ 0)
  {γm₀ : τ₀.Orbit 0} {r₀ : τ₀.Orbit (Fin.last m₀)}
  {r₁ : τ₁.Orbit 0} {γp₁ : τ₁.Orbit (Fin.last m₁)}
  {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
  (hr : HEq r₀ r₁) (hm : HEq γm₀ γm) (hp : HEq γp₁ γp)
  (D₀ : GraphMetric (GraphSpace X m₀)) (D₁ : GraphMetric (GraphSpace X m₁))
  (D : GraphMetric (GraphSpace X n))
  (hD₀ : D₀.curves = C) (hD₁ : D₁.curves = C) (hD : D.curves = C)

include hData hD₀ hD₁ hD in
/-- The whole graph of a concatenated trajectory splits as the union of the images of the two
factor graphs under `(faceGraph e₀, clutchLeft (·, L₁.markedBase))` and
`(faceGraph e₁, clutchRight (L₀.markedBase, ·))`. -/
theorem wholeGraph_concat {k₀ k₁ ra rb : ℕ}
    (a : FloerTrajectory τ₀ γm₀ r₀ k₀) (b : FloerTrajectory τ₁ r₁ γp₁ k₁)
    (L₀ : FloerAuxMarks a.tree ra) (L₁ : FloerAuxMarks b.tree rb) :
    (concatTraj h₀ h₁ he₀ he₁ hmid hr hm hp a b).toData.wholeGraph D (concatAuxMarks L₀ L₁) =
      ((fun z : GraphSpace X m₀ × DM.PointedClasses 0 (2 + ra) =>
          (faceGraph e₀ z.1, clutchLeft (z.2, L₁.markedBase))) '' a.toData.wholeGraph D₀ L₀) ∪
      ((fun z : GraphSpace X m₁ × DM.PointedClasses 0 (2 + rb) =>
          (faceGraph e₁ z.1, clutchRight (L₀.markedBase, z.2))) '' b.toData.wholeGraph D₁ L₁) := by
  letI tP₀ := (C.points 0 (2 + ra)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  letI tP₁ := (C.points 0 (2 + rb)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  letI tP := (C.points 0 (2 + (ra + rb))).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  letI tS₀ := (C.curves 0 (2 + ra)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  letI tS₁ := (C.curves 0 (2 + rb)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  haveI : CompactSpace (GraphSpace X m₀) := compactSpace_graphSpace M m₀
  haveI : CompactSpace (GraphSpace X m₁) := compactSpace_graphSpace M m₁
  haveI : CompactSpace (DM.PointedClasses 0 (2 + ra)) :=
    (hData.atlas ra (by unfold DM.stableRange; have := L₀.positive; omega)).2.2.1
  haveI : CompactSpace (DM.PointedClasses 0 (2 + rb)) :=
    (hData.atlas rb (by unfold DM.stableRange; have := L₁.positive; omega)).2.2.1
  haveI : T2Space (GraphSpace X n) := t2Space_of_metric D.metric D.compatible
  haveI : T2Space (DM.PointedClasses 0 (2 + (ra + rb))) :=
    t2Space_of_metric (C.points 0 (2 + (ra + rb))) rfl
  let ΦL : GraphSpace X m₀ × DM.PointedClasses 0 (2 + ra) →
      GraphSpace X n × DM.PointedClasses 0 (2 + (ra + rb)) :=
    fun z => (faceGraph e₀ z.1, clutchLeft (z.2, L₁.markedBase))
  let ΦR : GraphSpace X m₁ × DM.PointedClasses 0 (2 + rb) →
      GraphSpace X n × DM.PointedClasses 0 (2 + (ra + rb)) :=
    fun z => (faceGraph e₁ z.1, clutchRight (L₀.markedBase, z.2))
  have hΦL_cont : Continuous ΦL :=
    ((continuous_faceGraph e₀).comp continuous_fst).prod_mk
      (((continuous_clutchLeft C A hData L₀.positive L₁.positive).comp
        (continuous_id.prod_mk (continuous_const (y := L₁.markedBase)))).comp continuous_snd)
  have hΦR_cont : Continuous ΦR :=
    ((continuous_faceGraph e₁).comp continuous_fst).prod_mk
      (((continuous_clutchRight C A hData L₀.positive L₁.positive).comp
        ((continuous_const (y := L₀.markedBase)).prod_mk continuous_id)).comp continuous_snd)
  unfold FloerTrajectoryData.wholeGraph FloerAuxMarks.graph; rw [hD₀, hD₁, hD]
  have htop₀ : (FloerAuxMarks.productMetric D₀.metric C ra).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      @instTopologicalSpaceProd _ _ inferInstance tP₀ := by rw [FloerAuxMarks.productMetric_topology, D₀.compatible]
  have htop₁ : (FloerAuxMarks.productMetric D₁.metric C rb).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      @instTopologicalSpaceProd _ _ inferInstance tP₁ := by rw [FloerAuxMarks.productMetric_topology, D₁.compatible]
  have htop : (FloerAuxMarks.productMetric D.metric C (ra + rb)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      @instTopologicalSpaceProd _ _ inferInstance tP := by rw [FloerAuxMarks.productMetric_topology, D.compatible]
  rw [closure_eq_of_top_eq htop, closure_eq_of_top_eq htop₀, closure_eq_of_top_eq htop₁]
  change closure _ = ΦL '' closure _ ∪ ΦR '' closure _
  rw [← closure_image_eq_of_compact_t2 hΦL_cont, ← closure_image_eq_of_compact_t2 hΦR_cont, ← closure_union]
  apply congrArg closure; ext z; constructor
  · rintro ⟨⟨br, w⟩, hdom, rfl⟩
    rcases emb_covers a.tree b.tree br with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · left
      have hdom' : w ∈ AN.cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd (a.tree.pieceOf x) x := by
        simpa [FloerTrajectory.toData, concatTraj, concatTree, cylinderDomain_castAdd_embA] using hdom
      refine ⟨_, ⟨(x, w), hdom', rfl⟩, Prod.ext ?_ (concatAuxMarks_point_embA L₀ L₁ (x, w)).symm⟩
      simp only [ΦL, faceGraph, FloerTrajectory.toData, concatTraj, concatTree, concatBuilding,
        concatLine, AN.FloerSmoothBuilding.value, concatPieceOf_embA, concatCylinder_castAdd_embA,
        concatLineFun_castAdd, concatMap_castAdd_embA]
    · right
      have hdom' : w ∈ AN.cylinderDomain b.tree.main b.tree.negEnd b.tree.posEnd (b.tree.pieceOf y) y := by
        simpa [FloerTrajectory.toData, concatTraj, concatTree, cylinderDomain_natAdd_embB] using hdom
      refine ⟨_, ⟨(y, w), hdom', rfl⟩, Prod.ext ?_ (concatAuxMarks_point_embB L₀ L₁ (y, w)).symm⟩
      simp only [ΦR, faceGraph, FloerTrajectory.toData, concatTraj, concatTree, concatBuilding,
        concatLine, AN.FloerSmoothBuilding.value, concatPieceOf_embB, concatCylinder_natAdd_embB,
        concatLineFun_natAdd, concatMap_natAdd_embB]
  · rintro (⟨_, ⟨⟨x, w⟩, hdom, rfl⟩, rfl⟩ | ⟨_, ⟨⟨y, w⟩, hdom, rfl⟩, rfl⟩)
    · refine ⟨(embA a.tree b.tree x, w), ?_, Prod.ext ?_ (concatAuxMarks_point_embA L₀ L₁ (x, w)).symm⟩
      · simpa [FloerTrajectory.toData, concatTraj, concatTree, cylinderDomain_castAdd_embA] using hdom
      · simp only [ΦL, faceGraph, FloerTrajectory.toData, concatTraj, concatTree, concatBuilding,
          concatLine, AN.FloerSmoothBuilding.value, concatPieceOf_embA, concatCylinder_castAdd_embA,
          concatLineFun_castAdd, concatMap_castAdd_embA]
    · refine ⟨(embB a.tree b.tree y, w), ?_, Prod.ext ?_ (concatAuxMarks_point_embB L₀ L₁ (y, w)).symm⟩
      · simpa [FloerTrajectory.toData, concatTraj, concatTree, cylinderDomain_natAdd_embB] using hdom
      · simp only [ΦR, faceGraph, FloerTrajectory.toData, concatTraj, concatTree, concatBuilding,
          concatLine, AN.FloerSmoothBuilding.value, concatPieceOf_embB, concatCylinder_natAdd_embB,
          concatLineFun_natAdd, concatMap_natAdd_embB]

include hData hD₀ hD₁ hD in
/-- Ball inclusion for `prodMap` when `D₀, D₁, D` share the universal curve metric `C`. -/
theorem prodMap_ball_inclusion (hU₀ : D₀.HasUniversalTopology) (hU₁ : D₁.HasUniversalTopology)
    (a : StableTrajectory τ₀ γm₀ r₀) (b : StableTrajectory τ₁ r₁ γp₁)
    {ra rb : ℕ} (L₀ : FloerAuxMarks a.1.2.tree ra) (L₁ : FloerAuxMarks b.1.2.tree rb)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      floerBall D₀ a L₀ δ ×ˢ floerBall D₁ b L₁ δ ⊆
        prodMap h₀ h₁ he₀ he₁ hmid hr hm hp ⁻¹'
          floerBall D ⟨⟨a.1.1 + b.1.1, concatTraj h₀ h₁ he₀ he₁ hmid hr hm hp a.1.2 b.1.2⟩,
            concatTraj_isStable h₀ h₁ he₀ he₁ hmid hr hm hp a.2 b.2⟩
            (concatAuxMarks L₀ L₁) ε := by
  let ma := FloerAuxMarks.productMetric D₀.metric C ra
  let mb := FloerAuxMarks.productMetric D₁.metric C rb
  let mc := FloerAuxMarks.productMetric D.metric C (ra + rb)
  let mSa := C.curves 0 (2 + ra); let mSb := C.curves 0 (2 + rb)
  let mPa := C.points 0 (2 + ra); let mPb := C.points 0 (2 + rb)
  have hsr_a : DM.stableRange 0 (2 + ra) := by unfold DM.stableRange; have := L₀.positive; omega
  have hsr_b : DM.stableRange 0 (2 + rb) := by unfold DM.stableRange; have := L₁.positive; omega
  have hcompX₀ := compactSpace_of_eq D₀.compatible (compactSpace_graphSpace M m₀)
  have hcompX₁ := compactSpace_of_eq D₁.compatible (compactSpace_graphSpace M m₁)
  have hcompPa := (hData.atlas ra hsr_a).2.2.1; have hcompPb := (hData.atlas rb hsr_b).2.2.1
  have hcompSa := (hData.atlas ra hsr_a).1; have hcompSb := (hData.atlas rb hsr_b).1
  have hcompMa : @CompactSpace _ ma.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace :=
    compactSpace_of_eq (FloerAuxMarks.productMetric_topology D₀.metric C ra)
      (@instCompactSpaceProd _ _ D₀.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
        mPa.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace hcompX₀ hcompPa)
  have hcompMb : @CompactSpace _ mb.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace :=
    compactSpace_of_eq (FloerAuxMarks.productMetric_topology D₁.metric C rb)
      (@instCompactSpaceProd _ _ D₁.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
        mPb.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace hcompX₁ hcompPb)
  let ΨL : (GraphSpace X m₀ × DM.PointedClasses 0 (2 + ra)) × DM.StableClasses 0 (2 + rb) →
      GraphSpace X n × DM.PointedClasses 0 (2 + (ra + rb)) :=
    fun p => (faceGraph e₀ p.1.1, clutchLeft (p.1.2, p.2))
  let ΨR : DM.StableClasses 0 (2 + ra) × (GraphSpace X m₁ × DM.PointedClasses 0 (2 + rb)) →
      GraphSpace X n × DM.PointedClasses 0 (2 + (ra + rb)) :=
    fun p => (faceGraph e₁ p.2.1, clutchRight (p.1, p.2.2))
  have hΨL_cont : @Continuous _ _
      (@Prod.metricSpaceMax _ _ ma mSb).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      mc.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace ΨL := by
    change @Continuous _ _ (@instTopologicalSpaceProd _ _
      ma.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      mSb.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace)
      mc.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace ΨL
    dsimp only [ma, mc]
    rw [FloerAuxMarks.productMetric_topology, FloerAuxMarks.productMetric_topology,
      D₀.compatible, D.compatible]
    letI := mPa; letI := mSb; letI := C.points 0 (2 + (ra + rb))
    have hcl := continuous_clutchLeft C A hData L₀.positive L₁.positive
    exact ((continuous_faceGraph e₀).comp (continuous_fst.comp continuous_fst)).prod_mk
      (hcl.comp ((continuous_snd.comp continuous_fst).prod_mk continuous_snd))
  have hΨR_cont : @Continuous _ _
      (@Prod.metricSpaceMax _ _ mSa mb).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      mc.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace ΨR := by
    change @Continuous _ _ (@instTopologicalSpaceProd _ _
      mSa.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      mb.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace)
      mc.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace ΨR
    dsimp only [mb, mc]
    rw [FloerAuxMarks.productMetric_topology, FloerAuxMarks.productMetric_topology,
      D₁.compatible, D.compatible]
    letI := mSa; letI := mPb; letI := C.points 0 (2 + (ra + rb))
    have hcr := continuous_clutchRight C A hData L₀.positive L₁.positive
    exact ((continuous_faceGraph e₁).comp (continuous_fst.comp continuous_snd)).prod_mk
      (hcr.comp (continuous_fst.prod_mk (continuous_snd.comp continuous_snd)))
  have hΨL_uc : @UniformContinuous _ _
      (@Prod.metricSpaceMax _ _ ma mSb).toPseudoMetricSpace.toUniformSpace
      mc.toPseudoMetricSpace.toUniformSpace ΨL :=
    @CompactSpace.uniformContinuous_of_continuous _ _
      (@Prod.metricSpaceMax _ _ ma mSb).toPseudoMetricSpace.toUniformSpace
      mc.toPseudoMetricSpace.toUniformSpace
      (@instCompactSpaceProd _ _ ma.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
        mSb.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace hcompMa hcompSb)
      ΨL hΨL_cont
  have hΨR_uc : @UniformContinuous _ _
      (@Prod.metricSpaceMax _ _ mSa mb).toPseudoMetricSpace.toUniformSpace
      mc.toPseudoMetricSpace.toUniformSpace ΨR :=
    @CompactSpace.uniformContinuous_of_continuous _ _
      (@Prod.metricSpaceMax _ _ mSa mb).toPseudoMetricSpace.toUniformSpace
      mc.toPseudoMetricSpace.toUniformSpace
      (@instCompactSpaceProd _ _ mSa.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
        mb.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace hcompSa hcompMb)
      ΨR hΨR_cont
  obtain ⟨η₁, hη₁, hL_dist⟩ := (@Metric.uniformContinuous_iff _ _
    (@Prod.metricSpaceMax _ _ ma mSb).toPseudoMetricSpace mc.toPseudoMetricSpace ΨL).mp hΨL_uc ε hε
  obtain ⟨η₂, hη₂, hR_dist⟩ := (@Metric.uniformContinuous_iff _ _
    (@Prod.metricSpaceMax _ _ mSa mb).toPseudoMetricSpace mc.toPseudoMetricSpace ΨR).mp hΨR_uc ε hε
  let η := min η₁ η₂; have hη : 0 < η := lt_min hη₁ hη₂
  have hpa_uc : @UniformContinuous _ _ mPa.toPseudoMetricSpace.toUniformSpace
      mSa.toPseudoMetricSpace.toUniformSpace
      (DM.UniversalCurve.coarseProjQuot (DM.markedRelation 0 (2 + ra))) := by
    letI := mPa; letI := mSa
    exact CompactSpace.uniformContinuous_of_continuous (hData.atlas ra hsr_a).2.2.2.2.1
  have hpb_uc : @UniformContinuous _ _ mPb.toPseudoMetricSpace.toUniformSpace
      mSb.toPseudoMetricSpace.toUniformSpace
      (DM.UniversalCurve.coarseProjQuot (DM.markedRelation 0 (2 + rb))) := by
    letI := mPb; letI := mSb
    exact CompactSpace.uniformContinuous_of_continuous (hData.atlas rb hsr_b).2.2.2.2.1
  obtain ⟨δa, hδa, hpa_dist⟩ := (@Metric.uniformContinuous_iff _ _
    mPa.toPseudoMetricSpace mSa.toPseudoMetricSpace _).mp hpa_uc η hη
  obtain ⟨δb, hδb, hpb_dist⟩ := (@Metric.uniformContinuous_iff _ _
    mPb.toPseudoMetricSpace mSb.toPseudoMetricSpace _).mp hpb_uc η hη
  let δ := min (min δa δb) η; have hδ : 0 < δ := lt_min (lt_min hδa hδb) hη
  refine ⟨δ, hδ, ?_⟩
  rintro ⟨x₀, x₁⟩ ⟨⟨b₀, hb₀, K₀, hcl₀⟩, ⟨b₁, hb₁, K₁, hcl₁⟩⟩
  dsimp only at hb₀ hb₁; rw [hD₀] at hcl₀; rw [hD₁] at hcl₁
  obtain ⟨z₀, hz₀⟩ := wholeGraph_nonempty D₀ b₀.1.2.toData K₀
  obtain ⟨w₀, hw₀, hdw₀⟩ := hcl₀.1 z₀ hz₀
  have hbase_a : @dist _ mSa.toDist K₀.markedBase L₀.markedBase < η₂ := by
    have h1 : @dist _ mPa.toDist z₀.2 w₀.2 < δa :=
      lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hdw₀ (le_trans (min_le_left _ _) (min_le_left _ _)))
    have h2 := hpa_dist h1
    rw [wholeGraph_base D₀ hU₀ b₀.1.2.toData K₀ z₀ hz₀,
      wholeGraph_base D₀ hU₀ a.1.2.toData L₀ w₀ hw₀] at h2
    exact lt_of_lt_of_le h2 (min_le_right _ _)
  obtain ⟨z₁, hz₁⟩ := wholeGraph_nonempty D₁ b₁.1.2.toData K₁
  obtain ⟨w₁, hw₁, hdw₁⟩ := hcl₁.1 z₁ hz₁
  have hbase_b : @dist _ mSb.toDist K₁.markedBase L₁.markedBase < η₁ := by
    have h1 : @dist _ mPb.toDist z₁.2 w₁.2 < δb :=
      lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hdw₁ (le_trans (min_le_left _ _) (min_le_right _ _)))
    have h2 := hpb_dist h1
    rw [wholeGraph_base D₁ hU₁ b₁.1.2.toData K₁ z₁ hz₁,
      wholeGraph_base D₁ hU₁ b.1.2.toData L₁ w₁ hw₁] at h2
    exact lt_of_lt_of_le h2 (min_le_left _ _)
  refine ⟨⟨⟨b₀.1.1 + b₁.1.1, concatTraj h₀ h₁ he₀ he₁ hmid hr hm hp b₀.1.2 b₁.1.2⟩,
    concatTraj_isStable h₀ h₁ he₀ he₁ hmid hr hm hp b₀.2 b₁.2⟩, ?_, concatAuxMarks K₀ K₁, ?_⟩
  · rw [← hb₀, ← hb₁]; rfl
  · rw [hD]
    have hG_b := wholeGraph_concat hData h₀ h₁ he₀ he₁ hmid hr hm hp D₀ D₁ D hD₀ hD₁ hD b₀.1.2 b₁.1.2 K₀ K₁
    have hG_a := wholeGraph_concat hData h₀ h₁ he₀ he₁ hmid hr hm hp D₀ D₁ D hD₀ hD₁ hD a.1.2 b.1.2 L₀ L₁
    change metricGraphClose mc _ _ ε; rw [hG_b, hG_a]; constructor
    · rintro y (⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩)
      · obtain ⟨u', hu', hdu⟩ := hcl₀.1 u hu
        refine ⟨ΨL (u', L₁.markedBase), Or.inl ⟨u', hu', rfl⟩,
          @hL_dist (u, K₁.markedBase) (u', L₁.markedBase) (max_lt
            (lt_of_lt_of_le hdu (le_trans (min_le_right _ _) (min_le_left _ _))) hbase_b)⟩
      · obtain ⟨v', hv', hdv⟩ := hcl₁.1 v hv
        refine ⟨ΨR (L₀.markedBase, v'), Or.inr ⟨v', hv', rfl⟩,
          @hR_dist (K₀.markedBase, v) (L₀.markedBase, v') (max_lt hbase_a
            (lt_of_lt_of_le hdv (le_trans (min_le_right _ _) (min_le_right _ _))))⟩
    · rintro y (⟨u', hu', rfl⟩ | ⟨v', hv', rfl⟩)
      · obtain ⟨u, hu, hdu⟩ := hcl₀.2 u' hu'
        refine ⟨ΨL (u, K₁.markedBase), Or.inl ⟨u, hu, rfl⟩,
          @hL_dist (u', L₁.markedBase) (u, K₁.markedBase) (max_lt
            (lt_of_lt_of_le hdu (le_trans (min_le_right _ _) (min_le_left _ _)))
            (by simpa [dist_comm] using hbase_b))⟩
      · obtain ⟨v, hv, hdv⟩ := hcl₁.2 v' hv'
        refine ⟨ΨR (K₀.markedBase, v), Or.inr ⟨v, hv, rfl⟩,
          @hR_dist (L₀.markedBase, v') (K₀.markedBase, v) (max_lt
            (by simpa [dist_comm] using hbase_a)
            (lt_of_lt_of_le hdv (le_trans (min_le_right _ _) (min_le_right _ _))))⟩

include hData hD₀ hD₁ hD in
/-- Continuity of `prodMap` when `D₀, D₁, D` share `C` and satisfy `BallsPresentGromov`. -/
theorem continuous_prodMap_of_curves_eq
    (hB₀ : BallsPresentGromov (σ := τ₀) (γm := γm₀) (γp := r₀) D₀)
    (hB₁ : BallsPresentGromov (σ := τ₁) (γm := r₁) (γp := γp₁) D₁)
    (hB : BallsPresentGromov (σ := σ) (γm := γm) (γp := γp) D) :
    @Continuous _ _
      (@instTopologicalSpaceProd _ _ (gromovTopology (σ := τ₀) (γm := γm₀) (γp := r₀) D₀)
        (gromovTopology (σ := τ₁) (γm := r₁) (γp := γp₁) D₁))
      (gromovTopology (σ := σ) (γm := γm) (γp := γp) D)
      (prodMap h₀ h₁ he₀ he₁ hmid hr hm hp) := by
  letI : TopologicalSpace (FloerModuli τ₀ γm₀ r₀) := gromovTopology D₀
  letI : TopologicalSpace (FloerModuli τ₁ r₁ γp₁) := gromovTopology D₁
  letI : TopologicalSpace (FloerModuli σ γm γp) := gromovTopology D
  rw [continuous_def]; intro V hV; rw [isOpen_iff_mem_nhds]
  rintro ⟨x₀, x₁⟩ hx
  obtain ⟨a, rfl⟩ := Quot.exists_rep x₀; obtain ⟨b, rfl⟩ := Quot.exists_rep x₁
  obtain ⟨ra, L₀, hL₀⟩ := hB₀.rigid a; obtain ⟨rb, L₁, hL₁⟩ := hB₁.rigid b
  let ab : StableTrajectory σ γm γp :=
    ⟨⟨a.1.1 + b.1.1, concatTraj h₀ h₁ he₀ he₁ hmid hr hm hp a.1.2 b.1.2⟩,
      concatTraj_isStable h₀ h₁ he₀ he₁ hmid hr hm hp a.2 b.2⟩
  have hab_mem : Quot.mk _ ab ∈ interior V := by rw [hV.interior_eq]; exact hx
  obtain ⟨ε, hε, hsubV⟩ := (hB.presents ab (ra + rb) (concatAuxMarks L₀ L₁)
    (concatAuxMarks_rigid L₀ L₁) V).mp hab_mem
  obtain ⟨δ, hδ, hsubB⟩ := prodMap_ball_inclusion hData h₀ h₁ he₀ he₁ hmid hr hm hp
    D₀ D₁ D hD₀ hD₁ hD hB₀.universal hB₁.universal a b L₀ L₁ hε
  let qa : FloerModuli τ₀ γm₀ r₀ := Quot.mk _ a
  let qb : FloerModuli τ₁ r₁ γp₁ := Quot.mk _ b
  have hnhds₀ : floerBall D₀ a L₀ δ ∈ 𝓝 qa :=
    mem_interior_iff_mem_nhds.mp ((hB₀.presents a ra L₀ hL₀ _).mpr ⟨δ, hδ, Subset.rfl⟩)
  have hnhds₁ : floerBall D₁ b L₁ δ ∈ 𝓝 qb :=
    mem_interior_iff_mem_nhds.mp ((hB₁.presents b rb L₁ hL₁ _).mpr ⟨δ, hδ, Subset.rfl⟩)
  rw [nhds_prod_eq]
  exact Filter.mem_of_superset (Filter.prod_mem_prod hnhds₀ hnhds₁) (hsubB.trans (Set.preimage_mono hsubV))

end Main

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.GromovContinuity
end
