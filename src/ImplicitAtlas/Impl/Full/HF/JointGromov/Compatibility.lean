import ImplicitAtlas.Impl.Full.HF.JointGromov.Invariance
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

end ImplicitAtlas.Full.HF
end

