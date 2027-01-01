import ImplicitAtlas.Specs.Full.GW.AtlasFamily

/-!
# Metrizability of the ambient set of (B.1.5)

Pardon's topology on `M̄(X)` is the product topology on the base point, the free points and the
parameter together with the Hausdorff distance between graphs. The base point is already
determined by the graph, so the topology is pulled back from a product of pseudometrizable spaces.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Topology Filter TopologicalSpace
open ImplicitAtlas.Full.AN

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Metrize

variable {EX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type} [TopologicalSpace HX]
  {EM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type} [TopologicalSpace HM]
  {EC : Type} [NormedAddCommGroup EC] [NormedSpace ℝ EC] {HC : Type} [TopologicalSpace HC]
  {IX : ModelWithCorners ℝ EX HX} {X : Type} [TopologicalSpace X] [ChartedSpace HX X]
  {IM : ModelWithCorners ℝ EM HM} {Mbar : Type} [TopologicalSpace Mbar] [ChartedSpace HM Mbar]
  {IC : ModelWithCorners ℝ EC HC} {C : Type} [TopologicalSpace C] [ChartedSpace HC C]
  {n ℓ r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (I : GWLocalInput IX X IM Mbar IC C n ℓ r E)

/-- The subsets meeting a given open set form an open set for the Hausdorff distance. -/
theorem isOpen_meets (gm : GraphMetric C X) {U : Set (C × X)} (hU : IsOpen U) :
    IsOpen[gm.hausdorffTopology] {A : Set (C × X) | (A ∩ U).Nonempty} := by
  have hU' : @IsOpen (C × X) gm.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace U := by
    rw [gm.compatible]; exact hU
  letI := gm.metric
  letI := gm.setPseudoEMetric
  change @IsOpen (Set (C × X)) gm.setPseudoEMetric.toUniformSpace.toTopologicalSpace
    {A : Set (C × X) | (A ∩ U).Nonempty}
  refine EMetric.isOpen_iff.2 ?_
  rintro A ⟨a, haA, haU⟩
  obtain ⟨ε, hε, hb⟩ := EMetric.isOpen_iff.1 hU' a haU
  refine ⟨ε, hε, fun B hB => ?_⟩
  have h1 : EMetric.hausdorffEdist A B < ε := by
    rw [EMetric.hausdorffEdist_comm]; exact hB
  obtain ⟨y, hy, hay⟩ := EMetric.exists_edist_lt_of_hausdorffEdist_lt haA h1
  exact ⟨y, hy, hb (by rw [EMetric.mem_ball, edist_comm]; exact hay)⟩

/-- The base point is continuous for the Hausdorff distance between graphs alone. -/
theorem continuous_base_graph (hproj : Continuous I.family.proj)
    (hne : ∀ s, (I.family.fibre s).Nonempty) :
    @Continuous (GWTuple I) Mbar (TopologicalSpace.induced GWTuple.graph
      I.graphMetric.hausdorffTopology) _ GWTuple.base := by
  letI := I.graphMetric.hausdorffTopology
  refine continuous_def.2 fun W hW => isOpen_induced_iff.2
    ⟨{A : Set (C × X) | (A ∩ ((I.family.proj ⁻¹' W) ×ˢ (univ : Set X))).Nonempty},
      isOpen_meets I.graphMetric ((hW.preimage hproj).prod isOpen_univ), ?_⟩
  ext t
  constructor
  · rintro ⟨y, ⟨c, rfl⟩, hy, -⟩
    have h : I.family.proj c.1 = t.base := c.2
    change I.family.proj c.1 ∈ W at hy
    rw [h] at hy
    exact hy
  · intro ht
    obtain ⟨c, hc⟩ := hne t.base
    refine ⟨(c, t.map ⟨c, hc⟩), ⟨⟨c, hc⟩, rfl⟩, ?_, mem_univ _⟩
    have h : I.family.proj c = t.base := hc
    change I.family.proj c ∈ W
    rw [h]
    exact ht

theorem topology_eq (hproj : Continuous I.family.proj)
    (hne : ∀ s, (I.family.fibre s).Nonempty) :
    (inferInstance : TopologicalSpace (GWTuple I)) =
      TopologicalSpace.induced (fun t : GWTuple I => (t.graph, (fun i => (t.pts i).1), t.param))
        (@instTopologicalSpaceProd (Set (C × X)) ((Fin r → C) × E)
          I.graphMetric.hausdorffTopology inferInstance) := by
  letI := I.graphMetric.hausdorffTopology
  have h : TopologicalSpace.induced (GWTuple.graph : GWTuple I → Set (C × X)) inferInstance ≤
      TopologicalSpace.induced (GWTuple.base : GWTuple I → Mbar) inferInstance :=
    continuous_iff_le_induced.1 (continuous_base_graph I hproj hne)
  change TopologicalSpace.induced GWTuple.base inferInstance ⊓
      TopologicalSpace.induced GWTuple.graph inferInstance ⊓
      TopologicalSpace.induced (fun t : GWTuple I => fun i => (t.pts i).1) inferInstance ⊓
      TopologicalSpace.induced GWTuple.param inferInstance = _
  rw [inf_of_le_right h]
  simp only [instTopologicalSpaceProd, induced_inf, induced_compose]
  rw [inf_assoc]
  rfl

theorem pseudoMetrizable [Nonempty X] (hproj : Continuous I.family.proj)
    (hne : ∀ s, (I.family.fibre s).Nonempty) : PseudoMetrizableSpace (GWTuple I) := by
  have hset : @PseudoMetrizableSpace (Set (C × X)) I.graphMetric.hausdorffTopology := by
    letI := I.graphMetric.setPseudoEMetric
    change @PseudoMetrizableSpace (Set (C × X))
      I.graphMetric.setPseudoEMetric.toUniformSpace.toTopologicalSpace
    infer_instance
  have hprod : PseudoMetrizableSpace (C × X) := by
    letI := I.graphMetric.metric
    have h : @PseudoMetrizableSpace (C × X)
        I.graphMetric.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace :=
      inferInstance
    rwa [I.graphMetric.compatible] at h
  have hC : PseudoMetrizableSpace C := by
    obtain ⟨x0⟩ := ‹Nonempty X›
    exact (isEmbedding_graph (continuous_const (y := x0))).isInducing.pseudoMetrizableSpace
  letI := I.graphMetric.hausdorffTopology
  haveI := hset
  have hi : IsInducing (fun t : GWTuple I => (t.graph, (fun i => (t.pts i).1), t.param)) :=
    ⟨topology_eq I hproj hne⟩
  exact hi.pseudoMetrizableSpace

/-- Any Hausdorff set of solutions is metrizable. -/
theorem metrizable_solutions [Nonempty X] (hproj : Continuous I.family.proj)
    (hne : ∀ s, (I.family.fibre s).Nonempty)
    (U : Set {t : GWTuple I // t.IsModuliPoint I}) [T2Space ↥U] : MetrizableSpace ↥U := by
  haveI := pseudoMetrizable I hproj hne
  haveI : PseudoMetrizableSpace ↥U :=
    (IsInducing.subtypeVal.comp IsInducing.subtypeVal).pseudoMetrizableSpace
  letI := TopologicalSpace.pseudoMetrizableSpacePseudoMetric ↥U
  letI := MetricSpace.ofT0PseudoMetricSpace ↥U
  infer_instance

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Metrize
