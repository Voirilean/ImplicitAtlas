import ImplicitAtlas.Impl.Full.HF.StableTrajectories.Isomorphism
noncomputable section
open scoped Classical Manifold ContDiff Topology
namespace ImplicitAtlas.Full.HF

/-- At a rigidified centre the coarse universal point remembers the
actual point of the nodal curve, unlike an unparameterized image. -/
theorem FloerAuxMarks.rigidPoint_injective {k r : ℕ} {T : AN.FloerCylinderTree k}
    (L : FloerAuxMarks T r) (hL : L.Rigid) :
    Function.Injective (GW.intoUniversal L.markedCurve) := by
  intro x y h
  obtain ⟨e,he,hm,hxy⟩ := Quotient.exact h
  let g : DM.automorphismGroup (DM.markedRelation 0 (2+r)) L.markedCurve.val := ⟨e,he,hm⟩
  have hg : g = 1 := hL.elim _ _
  have hx := congrArg (fun f => (f : DM.automorphismGroup
    (DM.markedRelation 0 (2+r)) L.markedCurve.val).val x) hg
  exact (show e x = x from hx).symm.trans hxy

theorem FloerAuxMarks.point_eq_iff {k r : ℕ} {T : AN.FloerCylinderTree k}
    (L : FloerAuxMarks T r) (hL : L.Rigid) (x y : T.Preimage) :
    L.point x = L.point y ↔ T.curveMk x = T.curveMk y := by
  constructor
  · intro h
    exact L.presentation.curve.symm.injective (L.rigidPoint_injective hL h)
  · intro h
    simp [FloerAuxMarks.point,h]

/-- The actual base of the marked universal point. -/
def FloerAuxMarks.markedBase {k r : ℕ} {T : AN.FloerCylinderTree k}
    (L : FloerAuxMarks T r) : DM.StableClasses 0 (2+r) :=
  DM.DMcoarsePoint (DM.markedRelation 0 (2+r)) L.markedCurve

@[simp] theorem FloerAuxMarks.point_base {k r : ℕ} {T : AN.FloerCylinderTree k}
    (L : FloerAuxMarks T r) (q : T.Preimage) :
    DM.UniversalCurve.coarseProjQuot (DM.markedRelation 0 (2+r)) (L.point q) = L.markedBase := rfl

/-- A connected sphere maps constantly to a finite discrete branch set. -/
theorem sphere_fin_constant {m : ℕ} (f : AN.RiemannSphere → Fin m) (hf : Continuous f)
    (x y : AN.RiemannSphere) : f x = f y := by
  have hs := isPreconnected_univ.image f hf.continuousOn
  exact hs.subsingleton ⟨x,Set.mem_univ _,rfl⟩ ⟨y,Set.mem_univ _,rfl⟩

/-- The number of connected normalization spheres is detected by a
homeomorphism of the actual normalized domains. This is a consequence of
the domain geometry, not a discrete coordinate of the topology. -/
theorem normalization_branch_count {a b : ℕ}
    (h : (Fin a × AN.RiemannSphere) ≃ₜ (Fin b × AN.RiemannSphere)) : a = b := by
  let f : Fin a → Fin b := fun i => (h (i,default)).1
  let g : Fin b → Fin a := fun j => (h.symm (j,default)).1
  have hf (i : Fin a) (x : AN.RiemannSphere) : (h (i,x)).1 = f i :=
    sphere_fin_constant _ (continuous_fst.comp (h.continuous.comp (continuous_const.prod_mk continuous_id))) _ _
  have hg (j : Fin b) (y : AN.RiemannSphere) : (h.symm (j,y)).1 = g j :=
    sphere_fin_constant _ (continuous_fst.comp (h.symm.continuous.comp (continuous_const.prod_mk continuous_id))) _ _
  have hl : Function.LeftInverse g f := by
    intro i
    have hh := hg (h (i,default)).1 (h (i,default)).2
    simpa [f] using hh.symm
  have hr : Function.RightInverse g f := by
    intro j
    have hh := hf (h.symm (j,default)).1 (h.symm (j,default)).2
    simpa [g] using hh.symm
  simpa using Nat.card_congr (Equiv.mk f g hl hr)

/-- Equal actual marked coarse classes give an isomorphism of the entire
nodal curves and therefore a homeomorphism of their normalizations. -/
theorem FloerAuxMarks.branch_count_of_base_eq {k l r : ℕ}
    {T : AN.FloerCylinderTree k} {T' : AN.FloerCylinderTree l}
    (L : FloerAuxMarks T r) (K : FloerAuxMarks T' r) (h : L.markedBase = K.markedBase) :
    T.nBranch = T'.nBranch := by
  have h' : DM.MarkedIso (DM.markedRelation 0 (2+r)) L.markedCurve.val K.markedCurve.val :=
    (DM.DMcoarsePoint_eq _ _ _).mp h
  obtain ⟨e⟩ := DM.markedIso_iff_nonemptyIso.mp h'
  exact normalization_branch_count (L.presentation.normal.symm.trans
    (e.lift.toHomeomorph.trans K.presentation.normal))

/-- The actual universal point is invariant under transport of the
auxiliary marked domains by a marked biholomorphism. -/
theorem FloerAuxMarks.point_eq_of_markedIso {k l r : ℕ}
    {T : AN.FloerCylinderTree k} {T' : AN.FloerCylinderTree l}
    (L : FloerAuxMarks T r) (K : FloerAuxMarks T' r)
    (e : GW.MarkedCurve.Iso L.markedCurve.val K.markedCurve.val)
    (q : T.Preimage) (p : T'.Preimage)
    (h : e.hom (L.presentation.curve.symm (T.curveMk q)) =
      K.presentation.curve.symm (T'.curveMk p)) : L.point q = K.point p := by
  exact Quotient.sound (s := DM.UniversalCurve.setoid (DM.markedRelation 0 (2+r)))
    ⟨e.hom,⟨e,rfl⟩,e.hom_mark,h⟩

/-- Transport a whole joint graph through a genuine pointwise equality
of every readout coordinate, including the auxiliary universal point. -/
theorem FloerAuxMarks.graph_eq_of_transport {k l r : ℕ} {Y : Type}
    {T : AN.FloerCylinderTree k} {T' : AN.FloerCylinderTree l}
    (L : FloerAuxMarks T r) (K : FloerAuxMarks T' r) (D : MetricSpace Y) (C : DM.CurveMetrics)
    (f : T.Preimage → Y) (g : T'.Preimage → Y) (P : T.Preimage → Prop) (Q : T'.Preimage → Prop)
    (φ : T.Preimage → T'.Preimage) (hs : Function.Surjective φ)
    (hP : ∀ q, P q ↔ Q (φ q)) (hf : ∀ q, P q → f q = g (φ q))
    (hpoint : ∀ q, L.point q = K.point (φ q)) : L.graph D C f P = K.graph D C g Q := by
  unfold FloerAuxMarks.graph
  let t := @instTopologicalSpaceProd Y (DM.PointedClasses 0 (2+r))
    D.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    (C.points 0 (2+r)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  apply congrArg (@closure _ t)
  ext z
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact ⟨φ q,(hP q).mp hq,Prod.ext (hf q hq) (hpoint q)⟩
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨q,rfl⟩ := hs p
    have hq := (hP q).mpr hp
    exact ⟨q,hq,(Prod.ext (hf q hq) (hpoint q)).symm⟩

/-- The product used in Hausdorff comparisons induces precisely the
product of the two actual metric topologies used in the closure. -/
theorem FloerAuxMarks.productMetric_topology {Y : Type} (D : MetricSpace Y) (C : DM.CurveMetrics)
    (r : ℕ) : (FloerAuxMarks.productMetric D C r).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
    @instTopologicalSpaceProd Y (DM.PointedClasses 0 (2+r))
      D.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      (C.points 0 (2+r)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := rfl

theorem FloerAuxMarks.graph_isClosed {k r : ℕ} {Y : Type} {T : AN.FloerCylinderTree k}
    (D : MetricSpace Y) (C : DM.CurveMetrics) (L : FloerAuxMarks T r)
    (f : T.Preimage → Y) (P : T.Preimage → Prop) :
    @IsClosed _ (FloerAuxMarks.productMetric D C r).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      (L.graph D C f P) := by
  letI : TopologicalSpace Y := D.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  letI : TopologicalSpace (DM.PointedClasses 0 (2+r)) :=
    (C.points 0 (2+r)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  rw [FloerAuxMarks.productMetric_topology]
  unfold FloerAuxMarks.graph
  exact isClosed_closure

/-- Closed subsets with strictly close graphs at every positive radius
are equal in an actual metric space. -/
theorem metricGraphClose_eq_of_all_pos {Y : Type*} (D : MetricSpace Y) {K L : Set Y}
    (hK : @IsClosed _ D.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace K)
    (hL : @IsClosed _ D.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace L)
    (h : ∀ ε : ℝ, 0 < ε → metricGraphClose D K L ε) : K = L := by
  letI := D
  apply Set.Subset.antisymm
  · intro x hx
    rw [← hL.closure_eq]
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨y,hy,hd⟩ := (h ε hε).1 x hx
    exact ⟨y,hy,by simpa [dist_comm] using hd⟩
  · intro x hx
    rw [← hK.closure_eq]
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨y,hy,hd⟩ := (h ε hε).2 x hx
    exact ⟨y,hy,by simpa [dist_comm] using hd⟩

section Trajectories
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {B : Type} [TopologicalSpace B] {I : ModelWithCorners ℝ E B}
  {M : Type} [TopologicalSpace M] [ChartedSpace B M]
  {symp : AN.SymplecticStructure I M} {n : ℕ} {σ : AN.FloerHamiltonianSimplex symp n}
  {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}

/-- Each point of the actual compactified whole graph lies over its
marked coarse base, including limits along a puncture. -/
theorem wholeGraph_base {k r : ℕ} (D : GraphMetric (GraphSpace M n)) (hD : D.HasUniversalTopology)
    (a : FloerTrajectoryData σ γm γp k) (L : FloerAuxMarks a.tree r)
    (z : GraphSpace M n × DM.PointedClasses 0 (2+r)) (hz : z ∈ a.wholeGraph D L) :
    DM.UniversalCurve.coarseProjQuot (DM.markedRelation 0 (2+r)) z.2 = L.markedBase := by
  have hrs : DM.stableRange 0 (2+r) := by
    unfold DM.stableRange
    have := L.positive
    omega
  obtain ⟨A,hA,_⟩ := hD
  let Y := GraphSpace M n
  let P := DM.PointedClasses 0 (2+r)
  let Z := DM.StableClasses 0 (2+r)
  let C := D.curves
  let d := D.metric
  let tY := d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let tP := (C.points 0 (2+r)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let tZ := (C.curves 0 (2+r)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let tProd := @instTopologicalSpaceProd Y P tY tP
  let proj := DM.UniversalCurve.coarseProjQuot (DM.markedRelation 0 (2+r))
  have hp : @Continuous P Z tP tZ proj := (hA r hrs).2.2.2.2.1
  have hT2 : @T2Space Z tZ := (hA r hrs).2.1
  have hs : @Continuous (Y × P) P tProd tP Prod.snd := @continuous_snd Y P tY tP
  have hc : @Continuous (Y × P) Z tProd tZ (proj ∘ Prod.snd) :=
    @Continuous.comp (Y × P) P Z tProd tP tZ _ _ hp hs
  have hclosed : @IsClosed (Y × P) tProd {z | proj z.2 = L.markedBase} :=
    @isClosed_eq Z (Y × P) tZ tProd hT2 _ _ hc
      (@continuous_const (Y × P) Z tProd tZ L.markedBase)
  unfold FloerTrajectoryData.wholeGraph FloerAuxMarks.graph at hz
  apply @closure_minimal (Y × P) _ _ tProd _ hclosed z hz
  rintro _ ⟨q,hq,rfl⟩
  exact L.point_base q

/-- The actual main cylinder contains a point in the graph. -/
theorem wholeGraph_nonempty {k r : ℕ} (D : GraphMetric (GraphSpace M n))
    (a : FloerTrajectoryData σ γm γp k) (L : FloerAuxMarks a.tree r) :
    (a.wholeGraph D L).Nonempty := by
  let i : Fin k := ⟨0, by have := a.tree.one_le; omega⟩
  obtain ⟨x,hx⟩ := (a.tree.cylinder_main_bijective i).surjective (default : AN.Cylinder)
  let q : a.tree.Preimage := (a.tree.main i,x.val)
  have hq : q.2 ∈ AN.cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd
      (a.tree.pieceOf q.1) q.1 := by
    dsimp [q]
    rw [a.tree.main_piece]
    simpa [AN.cylinderDomain] using x.property
  let C := D.curves
  let d := D.metric
  let tY := d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let tP := (C.points 0 (2+r)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let tProd := @instTopologicalSpaceProd (GraphSpace M n) (DM.PointedClasses 0 (2+r)) tY tP
  unfold FloerTrajectoryData.wholeGraph FloerAuxMarks.graph
  exact ⟨_,@subset_closure _ _ tProd _ ⟨q,hq,rfl⟩⟩

/-- Regression: two genuinely different bubble-tree branch counts cannot
have identical whole lifted graphs, even when the old closed images
coincide. The argument uses the actual coarse curve base and normalization. -/
theorem wholeGraph_branch_collision_impossible {k l r : ℕ}
    (D : GraphMetric (GraphSpace M n)) (hD : D.HasUniversalTopology)
    (a : FloerTrajectoryData σ γm γp k) (b : FloerTrajectoryData σ γm γp l)
    (L : FloerAuxMarks a.tree r) (K : FloerAuxMarks b.tree r)
    (hne : a.tree.nBranch ≠ b.tree.nBranch) : a.wholeGraph D L ≠ b.wholeGraph D K := by
  intro he
  obtain ⟨z,hz⟩ := wholeGraph_nonempty D a L
  have hz' : z ∈ b.wholeGraph D K := he ▸ hz
  exact hne (L.branch_count_of_base_eq K ((wholeGraph_base D hD a L z hz).symm.trans
    (wholeGraph_base D hD b K z hz')))

/-- For each pair of actual auxiliary lifts of the two differently
branched curves, there is a positive metric radius detecting their
unequal graph. Uniform separation over all nearby auxiliary lifts is a
separate geometric assertion and is not inferred from this lemma. -/
theorem wholeGraph_branch_collision_radius {k l r : ℕ}
    (D : GraphMetric (GraphSpace M n)) (hD : D.HasUniversalTopology)
    (a : FloerTrajectoryData σ γm γp k) (b : FloerTrajectoryData σ γm γp l)
    (L : FloerAuxMarks a.tree r) (K : FloerAuxMarks b.tree r)
    (hne : a.tree.nBranch ≠ b.tree.nBranch) : ∃ ε : ℝ, 0 < ε ∧
    ¬ metricGraphClose (FloerAuxMarks.productMetric D.metric D.curves r)
      (a.wholeGraph D L) (b.wholeGraph D K) ε := by
  by_contra h
  apply wholeGraph_branch_collision_impossible D hD a b L K hne
  apply metricGraphClose_eq_of_all_pos (FloerAuxMarks.productMetric D.metric D.curves r)
  · exact L.graph_isClosed D.metric D.curves _ _
  · exact K.graph_isClosed D.metric D.curves _ _
  · intro ε hε
    by_contra hbad
    exact h ⟨ε,hε,hbad⟩

/-- Reproduce the old error on the actual trajectory quotient: equal raw
images are indistinguishable even at every open of the old topology. -/
def oldFloerImageTopology (D : GraphMetric (GraphSpace M n)) : TopologicalSpace (FloerModuli σ γm γp) :=
  TopologicalSpace.generateFrom {V | ∃ (a : StableTrajectory σ γm γp) (ε : ℝ), 0 < ε ∧
    V = floerObservationBall D a ε}

/-- Raw graph equality descends through the actual trajectory relation. -/
theorem stableClass_graph_eq (a b : StableTrajectory σ γm γp)
    (h : (Quot.mk _ a : FloerModuli σ γm γp) = Quot.mk _ b) : a.1.2.graph = b.1.2.graph := by
  have hr := Quot.exact h
  clear h
  induction hr with
  | rel a b hab =>
    obtain ⟨⟨k,a⟩,ha⟩ := a
    obtain ⟨⟨l,b⟩,hb⟩ := b
    obtain ⟨h,⟨e⟩⟩ := hab
    dsimp at h
    subst l
    exact e.graph_eq
  | refl a => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem oldFloerImage_inseparable (D : GraphMetric (GraphSpace M n))
    (a b : StableTrajectory σ γm γp) (h : a.1.2.graph = b.1.2.graph) :
    @Inseparable (FloerModuli σ γm γp) (oldFloerImageTopology (σ := σ) (γm := γm) (γp := γp) D)
      (Quot.mk _ a) (Quot.mk _ b) := by
  letI := oldFloerImageTopology (σ := σ) (γm := γm) (γp := γp) D
  apply inseparable_iff_forall_open.mpr
  intro V hV
  change TopologicalSpace.GenerateOpen _ V at hV
  induction hV with
  | basic V hv =>
    obtain ⟨c,ε,_,rfl⟩ := hv
    constructor
    · rintro ⟨x,hx,hclose⟩
      have he := (stableClass_graph_eq x a hx).trans h
      exact ⟨b,rfl,he ▸ hclose⟩
    · rintro ⟨x,hx,hclose⟩
      have he := (stableClass_graph_eq x b hx).trans h.symm
      exact ⟨a,rfl,he ▸ hclose⟩
  | univ => simp
  | inter U V _ _ hu hv => simp only [Set.mem_inter_iff,hu,hv]
  | sUnion U _ ih =>
    simp only [Set.mem_sUnion]
    exact ⟨fun ⟨V,hV,ha⟩ => ⟨V,hV,(ih V hV).mp ha⟩,
      fun ⟨V,hV,hb⟩ => ⟨V,hV,(ih V hV).mpr hb⟩⟩

/-- The old compact Hausdorff claim was refuted whenever two distinct
stable classes had the same raw image. -/
theorem oldFloerImage_notT0 (D : GraphMetric (GraphSpace M n))
    (a b : StableTrajectory σ γm γp) (h : a.1.2.graph = b.1.2.graph)
    (hne : (Quot.mk _ a : FloerModuli σ γm γp) ≠ Quot.mk _ b) :
    ¬ @T0Space _ (oldFloerImageTopology (σ := σ) (γm := γm) (γp := γp) D) := by
  intro ht
  letI := oldFloerImageTopology (σ := σ) (γm := γm) (γp := γp) D
  letI : T0Space (FloerModuli σ γm γp) := ht
  exact hne (oldFloerImage_inseparable D a b h).eq

/-- The actual Floer equivalence relation preserves the number of
irreducible branches. In particular unequal counts mean unequal classes. -/
theorem stableClass_branch_count_eq (a b : StableTrajectory σ γm γp)
    (h : (Quot.mk _ a : FloerModuli σ γm γp) = Quot.mk _ b) : a.1.2.tree.nBranch = b.1.2.tree.nBranch := by
  have hr := Quot.exact h
  clear h
  induction hr with
  | rel a b hab =>
    obtain ⟨⟨k,a⟩,ha⟩ := a
    obtain ⟨⟨l,b⟩,hb⟩ := b
    obtain ⟨h,⟨e⟩⟩ := hab
    dsimp at h
    subst l
    simpa using Nat.card_congr e.branch
  | refl a => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem oldFloerImage_branchCollision_notT0 (D : GraphMetric (GraphSpace M n))
    (a b : StableTrajectory σ γm γp) (h : a.1.2.graph = b.1.2.graph)
    (hne : a.1.2.tree.nBranch ≠ b.1.2.tree.nBranch) :
    ¬ @T0Space _ (oldFloerImageTopology (σ := σ) (γm := γm) (γp := γp) D) :=
  oldFloerImage_notT0 D a b h (fun he => hne (stableClass_branch_count_eq a b he))

/-- No discrete branch-count condition occurs in the membership test.
Actual differently branched nearby lifts with arbitrarily close graphs
therefore qualify; whether a particular geometric degenerating family
has this convergence is the analytic problem. -/
theorem floerBall_of_wholeGraph_close (D : GraphMetric (GraphSpace M n))
    (a b : StableTrajectory σ γm γp) {r : ℕ} (L : FloerAuxMarks a.1.2.tree r)
    (K : FloerAuxMarks b.1.2.tree r) (ε : ℝ)
    (h : metricGraphClose (FloerAuxMarks.productMetric D.metric D.curves r)
      (b.1.2.toData.wholeGraph D K) (a.1.2.toData.wholeGraph D L) ε) :
    Quot.mk _ b ∈ floerBall D a L ε := ⟨b,rfl,K,h⟩

/-- The same local filter for every actual rigidification is part of the
presentation theorem. In particular the cofinality statement compares
possibly different numbers of auxiliary labels on the same class. -/
theorem floerChoiceIndependent (D : GraphMetric (GraphSpace M n))
    (H : BallsPresentGromov (σ := σ) (γm := γm) (γp := γp) D)
    (a b : StableTrajectory σ γm γp) (h : (Quot.mk _ a : FloerModuli σ γm γp) = Quot.mk _ b)
    {r s : ℕ} (L : FloerAuxMarks a.1.2.tree r) (K : FloerAuxMarks b.1.2.tree s)
    (hL : L.Rigid) (hK : K.Rigid) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ floerBall D b K δ ⊆ floerBall D a L ε := by
  have ha := (H.presents a r L hL (floerBall D a L ε)).mpr ⟨ε,hε,Set.Subset.rfl⟩
  rw [h] at ha
  exact (H.presents b s K hK _).mp ha

/-- Increasing a radius increases the actual forgotten neighbourhood. -/
theorem floerBall_mono (D : GraphMetric (GraphSpace M n)) (a : StableTrajectory σ γm γp)
    {r : ℕ} (L : FloerAuxMarks a.1.2.tree r) {ε δ : ℝ} (h : ε ≤ δ) :
    floerBall D a L ε ⊆ floerBall D a L δ := by
  rintro x ⟨b,hb,K,hl,hr⟩
  refine ⟨b,hb,K,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,hxy⟩ := hl x hx
    exact ⟨y,hy,lt_of_lt_of_le hxy h⟩
  · intro y hy
    obtain ⟨x,hx,hyx⟩ := hr y hy
    exact ⟨x,hx,lt_of_lt_of_le hyx h⟩

/-- The local predicate itself is closed under the topology operations.
Thus adding its sets as generators neither makes arbitrary forgotten
balls open nor changes the local-open criterion. -/
theorem floerGromovOpen_iff (D : GraphMetric (GraphSpace M n))
    (V : Set (FloerModuli σ γm γp)) : @IsOpen _ (gromovTopology D) V ↔ FloerGromovOpen D V := by
  unfold gromovTopology
  constructor
  · intro hV
    change TopologicalSpace.GenerateOpen _ V at hV
    induction hV with
    | basic V h => exact h
    | univ =>
      intro a ha r L hL
      exact ⟨1,one_pos,Set.subset_univ _⟩
    | inter U V _ _ hU hV =>
      intro a ha r L hL
      obtain ⟨ε,hε,he⟩ := hU a ha.1 r L hL
      obtain ⟨δ,hδ,hd⟩ := hV a ha.2 r L hL
      exact ⟨min ε δ,lt_min hε hδ,Set.subset_inter
        ((floerBall_mono D a L (min_le_left _ _)).trans he)
        ((floerBall_mono D a L (min_le_right _ _)).trans hd)⟩
    | sUnion U _ ih =>
      intro a ha r L hL
      obtain ⟨W,hW,haW⟩ := Set.mem_sUnion.mp ha
      obtain ⟨ε,hε,hsub⟩ := ih W hW a haW r L hL
      exact ⟨ε,hε,hsub.trans (Set.subset_sUnion_of_mem hW)⟩
  · intro hV
    exact TopologicalSpace.GenerateOpen.basic _ hV

end Trajectories
end ImplicitAtlas.Full.HF
end


