import ImplicitAtlas.Impl.Full.HF.JointGromov.Invariance
import ImplicitAtlas.Impl.Full.HF.StableTrajectories.Gromov
noncomputable section
open scoped Classical Manifold Topology
namespace ImplicitAtlas.Full.HF
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {B : Type} [TopologicalSpace B] {I : ModelWithCorners ℝ E B}
  {M : Type} [TopologicalSpace M] [ChartedSpace B M]
  {Bm Cm : ℕ → Type} [∀ r, TopologicalSpace (Bm r)] [∀ r, TopologicalSpace (Cm r)]
  {EBm : ℕ → Type} [∀ r, NormedAddCommGroup (EBm r)] [∀ r, NormedSpace ℝ (EBm r)]
  {HBm : ℕ → Type} [∀ r, TopologicalSpace (HBm r)]
  {ECm : ℕ → Type} [∀ r, NormedAddCommGroup (ECm r)] [∀ r, NormedSpace ℝ (ECm r)]
  {HCm : ℕ → Type} [∀ r, TopologicalSpace (HCm r)]
  {IBm : ∀ r, ModelWithCorners ℝ (EBm r) (HBm r)} {ICm : ∀ r, ModelWithCorners ℝ (ECm r) (HCm r)}
  [∀ r, ChartedSpace (HBm r) (Bm r)] [∀ r, ChartedSpace (HCm r) (Cm r)]
  {U : ∀ r, 1 ≤ r → AN.FloerUniversalCurve r (Bm r) (Cm r) (IBm r) (ICm r)}
  {symp : AN.SymplecticStructure I M} {n : ℕ} {σ : AN.FloerHamiltonianSimplex symp n}
  {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
  {J : Finset (FloerThickeningIndex U σ γm γp)}

/-- The genuine old/uncontracted comparison of actual raw trajectories
identifies the marked graph, not merely the base of the fibre. -/
theorem RevisedThickenedData.ExtendsOld.markedGraph_eq {k : ℕ}
    {a : ThickenedData J k} {b : RevisedThickenedData J k}
    (h : b.ExtendsOld a) (α : J) :
    b.markedGraph α = a.markedGraph α := by
  rcases a with ⟨ta,fa,pa,ia,ca,haa,har,hai,has,hat,hav⟩
  rcases b with ⟨tb,fb,pb,ib,cb,hba,hbr,hbi,hbs,hbt,hbv,hbu⟩
  rcases h with ⟨ht,h⟩
  dsimp at ht h
  subst tb
  have hf : fb = fa := funext fun α => eq_of_heq (h α).1
  subst fb
  have hp : pb = pa := funext fun α => eq_of_heq (h α).2.1
  subst pb
  have he : (ib α).point = (ia α).point := eq_of_heq (h α).2.2.2.2.2
  change graphOfBlock ta (blockBranches (fa α) α.1.block ta.tree) (ib α).point =
    graphOfBlock ta (blockBranches (fa α) α.1.block ta.tree) (ia α).point
  rw [he]

/-- The same actual compatibility identifies the simultaneous graph
over all labels, including overlap and absent coordinates. -/
theorem RevisedThickenedData.ExtendsOld.jointMarkedGraph_eq {k : ℕ}
    {a : ThickenedData J k} {b : RevisedThickenedData J k}
    (h : b.ExtendsOld a) :
    b.jointMarkedGraph = a.jointMarkedGraph := by
  rcases a with ⟨ta,fa,pa,ia,ca,haa,har,hai,has,hat,hav⟩
  rcases b with ⟨tb,fb,pb,ib,cb,hba,hbr,hbi,hbs,hbt,hbv,hbu⟩
  rcases h with ⟨ht,h⟩
  dsimp at ht h
  subst tb
  have hf : fb = fa := funext fun α => eq_of_heq (h α).1
  subst fb
  have hp : pb = pa := funext fun α => eq_of_heq (h α).2.1
  subst pb
  have he : (fun α => (ib α).point) = (fun α => (ia α).point) :=
    funext fun α => eq_of_heq (h α).2.2.2.2.2
  change graphOfAll ta (fun α => blockBranches (fa α) α.1.block ta.tree) (fun α => (ib α).point) =
    graphOfAll ta (fun α => blockBranches (fa α) α.1.block ta.tree) (fun α => (ia α).point)
  rw [he]

/-- The same radii in the shared metric compare exactly the same data
on any two true uncontracted representatives related by ExtendsOld.
The construction of the geometric open embedding still requires
existence, quotient and openness results. -/
theorem old_revised_ball_iff {k l : ℕ}
    (md : RevisedMetricData J) (ε : ℝ)
    (a : ThickenedTrajectory J k) (a' : ThickenedTrajectory J l)
    (b : RevisedThickenedTrajectory J k) (b' : RevisedThickenedTrajectory J l)
    (ha : a.IsStable) (ha' : a'.IsStable) (hb : b.IsStable) (hb' : b'.IsStable)
    (h : b.toRevisedThickenedData.ExtendsOld a.toThickenedData)
    (h' : b'.toRevisedThickenedData.ExtendsOld a'.toThickenedData) :
    (⟨⟨l,b'⟩,hb'⟩ : StableRevisedThickened J) ∈
      revisedThickenedBall md ⟨⟨k,b⟩,hb⟩ ε ↔
    (⟨⟨l,a'⟩,ha'⟩ : StableThickened J) ∈
      thickenedBall md.old ⟨⟨k,a⟩,ha⟩ ε := by
  have hg := congrArg FloerTrajectoryData.graph h.1
  have hg' := congrArg FloerTrajectoryData.graph h'.1
  have hbase (α : J) : (b.ident α).base = (a.ident α).base := (h.2 α).2.2.2.2.1
  have hbase' (α : J) : (b'.ident α).base = (a'.ident α).base := (h'.2 α).2.2.2.2.1
  have hcoeff (α : J) : b.coeff α = a.coeff α := (h.2 α).2.2.1
  have hcoeff' (α : J) : b'.coeff α = a'.coeff α := (h'.2 α).2.2.1
  simp only [revisedThickenedBall, thickenedBall, Set.mem_setOf_eq,
    RevisedMetricData.joint, RevisedMetricData.jointAll,
    hg, hg', h.jointMarkedGraph_eq, h'.jointMarkedGraph_eq,
    h.markedGraph_eq, h'.markedGraph_eq, hbase, hbase', hcoeff, hcoeff']

open Classical in
/-- The true pointwise joint readout expressed over the raw trajectory.
This checks correspondence before taking a closure, so the correlation
with a whole-curve auxiliary coordinate is not lost. -/
def jointReadoutOfAll {k : ℕ} (a : FloerTrajectoryData σ γm γp k)
    (S : J → Set a.tree.Branch)
    (φ : ∀ α : J, {q : a.tree.Preimage // q.1 ∈ S α} → Cm α.1.datum.core.r) :
    a.tree.Preimage → JointMarkedSpace J := fun q =>
  (rawGraphValue a q, fun i => let α := jointLabel J i
      if h : q.1 ∈ S α then Sum.inr (φ α ⟨q,h⟩) else Sum.inl ())

theorem RevisedThickenedData.ExtendsOld.jointReadout_heq {k : ℕ}
    {a : ThickenedData J k} {b : RevisedThickenedData J k} (h : b.ExtendsOld a) :
    HEq b.jointReadout a.jointReadout := by
  rcases a with ⟨ta,fa,pa,ia,ca,haa,har,hai,has,hat,hav⟩
  rcases b with ⟨tb,fb,pb,ib,cb,hba,hbr,hbi,hbs,hbt,hbv,hbu⟩
  rcases h with ⟨ht,h⟩
  dsimp at ht h
  subst tb
  have hf : fb = fa := funext fun α => eq_of_heq (h α).1
  subst fb
  have hp : pb = pa := funext fun α => eq_of_heq (h α).2.1
  subst pb
  have he : (fun α => (ib α).point) = (fun α => (ia α).point) :=
    funext fun α => eq_of_heq (h α).2.2.2.2.2
  change HEq (jointReadoutOfAll ta (fun α => blockBranches (fa α) α.1.block ta.tree) (fun α => (ib α).point))
    (jointReadoutOfAll ta (fun α => blockBranches (fa α) α.1.block ta.tree) (fun α => (ia α).point))
  rw [he]

theorem RevisedThickenedData.ExtendsOld.wholeJointGraph_eq {k r : ℕ}
    (md : RevisedMetricData J) {a : ThickenedData J k} {b : RevisedThickenedData J k}
    (h : b.ExtendsOld a) (L : FloerAuxMarks a.traj.tree r) (K : FloerAuxMarks b.traj.tree r)
    (hLK : HEq L K) : b.wholeJointGraph md K = a.wholeJointGraph md.old L := by
  have hr := h.jointReadout_heq
  rcases a with ⟨ta,fa,pa,ia,ca,haa,har,hai,has,hat,hav⟩
  rcases b with ⟨tb,fb,pb,ib,cb,hba,hbr,hbi,hbs,hbt,hbv,hbu⟩
  rcases h with ⟨ht,h⟩
  dsimp at ht
  subst tb
  have hL : L = K := eq_of_heq hLK
  subst K
  unfold RevisedThickenedData.wholeJointGraph ThickenedData.wholeJointGraph
  rw [eq_of_heq hr]

/-- Transport legal whole-curve labels through literal equality of the
actual uncontracted trees. No labels or branch numbers are fixed on a
nearby representative. -/
def transferAuxMarks {k r : ℕ} {T T' : AN.FloerCylinderTree k} (h : T = T')
    (L : FloerAuxMarks T r) : FloerAuxMarks T' r := h ▸ L

theorem transferAuxMarks_heq {k r : ℕ} {T T' : AN.FloerCylinderTree k} (h : T = T')
    (L : FloerAuxMarks T r) : HEq L (transferAuxMarks h L) := by
  subst T'
  rfl

theorem wholeGraph_eq_of_heq {k r : ℕ} (D : GraphMetric (GraphSpace M n))
    {a b : FloerTrajectoryData σ γm γp k} (h : a = b)
    (L : FloerAuxMarks a.tree r) (K : FloerAuxMarks b.tree r) (hL : HEq L K) :
    a.wholeGraph D L = b.wholeGraph D K := by
  subst b
  rw [eq_of_heq hL]

/-- Every whole-curve auxiliary ball is the same on A and B for actual
uncontracted representatives with the same centre labels. This is the
pointwise comparison that was unavailable for image-only graphs. -/
theorem old_revised_auxBall_iff {k l r : ℕ}
    (md : RevisedMetricData J) (ε : ℝ)
    (a : ThickenedTrajectory J k) (a' : ThickenedTrajectory J l)
    (b : RevisedThickenedTrajectory J k) (b' : RevisedThickenedTrajectory J l)
    (ha : a.IsStable) (ha' : a'.IsStable) (hb : b.IsStable) (hb' : b'.IsStable)
    (h : b.toRevisedThickenedData.ExtendsOld a.toThickenedData)
    (h' : b'.toRevisedThickenedData.ExtendsOld a'.toThickenedData)
    (L : FloerAuxMarks a.traj.tree r) (K : FloerAuxMarks b.traj.tree r) (he : HEq L K) :
    (⟨⟨l,b'⟩,hb'⟩ : StableRevisedThickened J) ∈
      revisedThickenedAuxBall md ⟨⟨k,b⟩,hb⟩ K ε ↔
    (⟨⟨l,a'⟩,ha'⟩ : StableThickened J) ∈
      thickenedAuxBall md.old ⟨⟨k,a⟩,ha⟩ L ε := by
  have ht : b'.traj.tree = a'.traj.tree := congrArg FloerTrajectoryData.tree h'.1
  have hc := wholeGraph_eq_of_heq md.old.graph h.1 K L he.symm
  have hj := h.wholeJointGraph_eq md L K he
  have hball := old_revised_ball_iff md ε a a' b b' ha ha' hb hb' h h'
  constructor
  · rintro ⟨K',hraw,hJ⟩
    let L' := transferAuxMarks ht K'
    have he' : HEq L' K' := (transferAuxMarks_heq ht K').symm
    have hc' := wholeGraph_eq_of_heq md.old.graph h'.1 K' L' he'.symm
    have hj' := h'.wholeJointGraph_eq md L' K' he'
    refine ⟨L',?_,?_⟩
    · rw [← hc',← hc]
      exact hraw
    · intro hne
      obtain ⟨hobs,hclose⟩ := hJ hne
      refine ⟨hball.mp hobs,?_⟩
      rw [← hj',← hj]
      exact hclose
  · rintro ⟨L',hraw,hJ⟩
    let K' := transferAuxMarks ht.symm L'
    have he' : HEq L' K' := transferAuxMarks_heq ht.symm L'
    have hc' := wholeGraph_eq_of_heq md.old.graph h'.1 K' L' he'.symm
    have hj' := h'.wholeJointGraph_eq md L' K' he'
    refine ⟨K',?_,?_⟩
    · rw [hc',hc]
      exact hraw
    · intro hne
      obtain ⟨hobs,hclose⟩ := hJ hne
      refine ⟨hball.mpr hobs,?_⟩
      rw [hj',hj]
      exact hclose

/-- At the empty index the auxiliary neighbourhood has precisely the
ordinary raw whole-curve comparison; joint-label and coefficient tests
vanish, and the solved trajectory has literally the same raw data. -/
theorem revisedEmpty_auxBall_iff
    (md : RevisedMetricData (∅ : Finset (FloerThickeningIndex U σ γm γp)))
    (a b : StableRevisedThickened (∅ : Finset (FloerThickeningIndex U σ γm γp)))
    {r : ℕ} (L : FloerAuxMarks a.1.2.traj.tree r) (ε : ℝ) :
    b ∈ revisedThickenedAuxBall md a L ε ↔
      ∃ K : FloerAuxMarks b.1.2.traj.tree r,
        metricGraphClose (FloerAuxMarks.productMetric md.old.graph.metric md.old.graph.curves r)
          (b.1.2.emptyUnthickened.toData.wholeGraph md.old.graph K)
          (a.1.2.emptyUnthickened.toData.wholeGraph md.old.graph L) ε := by
  simp [revisedThickenedAuxBall, RevisedThickenedTrajectory.emptyUnthickened, FloerTrajectoryData.solve,
    FloerTrajectory.toData]

/-- The actual marked isomorphism and the raw trajectory isomorphism
must induce the same point map on the whole nodal domain. -/
theorem FloerTrajectoryData.Iso.wholeGraph_eq {k r : ℕ}
    (D : GraphMetric (GraphSpace M n)) {a b : FloerTrajectoryData σ γm γp k}
    (g : FloerTrajectoryData.Iso a b) (L : FloerAuxMarks a.tree r) (K : FloerAuxMarks b.tree r)
    (e : GW.MarkedCurve.Iso L.markedCurve.val K.markedCurve.val)
    (he : ∀ q : a.tree.Preimage, e.hom (L.presentation.curve.symm (a.tree.curveMk q)) =
      K.presentation.curve.symm (b.tree.curveMk (preimageMap g.branch g.mob q))) :
    a.wholeGraph D L = b.wholeGraph D K := by
  unfold FloerTrajectoryData.wholeGraph
  refine L.graph_eq_of_transport K _ _ _ _ _ _ (preimageMap g.branch g.mob)
    (rawIso_preimage_surj g) (rawIso_cylinder_iff g) ?_ ?_
  · intro q hq
    exact (rawIso_graphValue g q hq).symm
  · intro q
    exact L.point_eq_of_markedIso K e _ _ (he q)

theorem jointReadoutOfAll_iso {k : ℕ} {a b : FloerTrajectoryData σ γm γp k}
    (g : FloerTrajectoryData.Iso a b)
    (S : J → Set a.tree.Branch) (T : J → Set b.tree.Branch)
    (φ : ∀ α : J, {q : a.tree.Preimage // q.1 ∈ S α} → Cm α.1.datum.core.r)
    (ψ : ∀ α : J, {q : b.tree.Preimage // q.1 ∈ T α} → Cm α.1.datum.core.r)
    (hd : ∀ α c, c ∈ S α ↔ g.branch c ∈ T α)
    (hφ : ∀ (α : J) (q : a.tree.Preimage) (hq : q.1 ∈ S α),
      ψ α ⟨preimageMap g.branch g.mob q, (hd α q.1).mp hq⟩ = φ α ⟨q,hq⟩)
    (q : a.tree.Preimage) (hq : onCylinder a q) :
    jointReadoutOfAll a S φ q = jointReadoutOfAll b T ψ (preimageMap g.branch g.mob q) := by
  classical
  apply Prod.ext (rawIso_graphValue g q hq).symm
  funext i
  dsimp [jointReadoutOfAll]
  by_cases hq : q.1 ∈ S (jointLabel J i)
  · have hq' : (preimageMap g.branch g.mob q).1 ∈ T (jointLabel J i) := (hd _ _).mp hq
    rw [dif_pos hq',dif_pos hq,hφ]
  · have hq' : (preimageMap g.branch g.mob q).1 ∉ T (jointLabel J i) := fun hh => hq ((hd _ _).mpr hh)
    rw [dif_neg hq',dif_neg hq]

/-- A-isomorphisms transport every joint fibre coordinate simultaneously
with the actual whole-curve marked point. -/
theorem ThickenedTrajectory.Iso.wholeJointGraph_eq {k r : ℕ} (md : ThickenedMetricData J)
    {a b : ThickenedTrajectory J k} (g : ThickenedTrajectory.Iso a b)
    (L : FloerAuxMarks a.traj.tree r) (K : FloerAuxMarks b.traj.tree r)
    (e : GW.MarkedCurve.Iso L.markedCurve.val K.markedCurve.val)
    (he : ∀ q : a.traj.tree.Preimage, e.hom (L.presentation.curve.symm (a.traj.tree.curveMk q)) =
      K.presentation.curve.symm (b.traj.tree.curveMk (preimageMap g.curve.branch g.curve.mob q))) :
    a.toThickenedData.wholeJointGraph md L = b.toThickenedData.wholeJointGraph md K := by
  unfold ThickenedData.wholeJointGraph
  refine L.graph_eq_of_transport K _ _ _ _ _ _ (preimageMap g.curve.branch g.curve.mob)
    (rawIso_preimage_surj g.curve) (rawIso_cylinder_iff g.curve) ?_ ?_
  · intro q hq
    exact jointReadoutOfAll_iso g.curve _ _ (fun α => (a.ident α).point) (fun α => (b.ident α).point)
      g.block_iff (fun α q h => g.point_eq α q h _) q hq
  · intro q
    exact L.point_eq_of_markedIso K e _ _ (he q)

/-- B-isomorphisms use the same universal marked curve graph, including
constant fibre values on contracted branches; no raw branch is erased. -/
theorem RevisedThickenedTrajectory.Iso.wholeJointGraph_eq {k r : ℕ} (md : RevisedMetricData J)
    {a b : RevisedThickenedTrajectory J k} (g : RevisedThickenedTrajectory.Iso a b)
    (L : FloerAuxMarks a.traj.tree r) (K : FloerAuxMarks b.traj.tree r)
    (e : GW.MarkedCurve.Iso L.markedCurve.val K.markedCurve.val)
    (he : ∀ q : a.traj.tree.Preimage, e.hom (L.presentation.curve.symm (a.traj.tree.curveMk q)) =
      K.presentation.curve.symm (b.traj.tree.curveMk (preimageMap g.curve.branch g.curve.mob q))) :
    a.toRevisedThickenedData.wholeJointGraph md L = b.toRevisedThickenedData.wholeJointGraph md K := by
  unfold RevisedThickenedData.wholeJointGraph
  refine L.graph_eq_of_transport K _ _ _ _ _ _ (preimageMap g.curve.branch g.curve.mob)
    (rawIso_preimage_surj g.curve) (rawIso_cylinder_iff g.curve) ?_ ?_
  · intro q hq
    exact jointReadoutOfAll_iso g.curve _ _ (fun α => (a.ident α).point) (fun α => (b.ident α).point)
      g.block_iff (fun α q h => g.point_eq α q h _) q hq
  · intro q
    exact L.point_eq_of_markedIso K e _ _ (he q)

end ImplicitAtlas.Full.HF
end

