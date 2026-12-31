import ImplicitAtlas.Impl.Full.HF.JointGromov.Regression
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

theorem rawGraph_eq_form {k : ℕ} (a : FloerTrajectoryData σ γm γp k) :
    a.graph = closure {y | ∃ q : a.tree.Preimage, onCylinder a q ∧ y = rawGraphValue a q} := by
  unfold FloerTrajectoryData.graph
  apply congrArg closure
  ext y
  constructor
  · rintro ⟨i,c,hpc,x,hx,rfl⟩
    subst i
    exact ⟨(c,x),hx,rfl⟩
  · rintro ⟨⟨c,x⟩,hx,rfl⟩
    exact ⟨a.tree.pieceOf c,c,rfl,x,hx,rfl⟩

theorem rawIso_graph_eq {k : ℕ} {a b : FloerTrajectoryData σ γm γp k}
    (g : FloerTrajectoryData.Iso a b) : a.graph = b.graph := by
  rw [rawGraph_eq_form a, rawGraph_eq_form b]
  apply congrArg closure
  ext y
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact ⟨preimageMap g.branch g.mob q,(rawIso_cylinder_iff g q).mp hq,
      (rawIso_graphValue g q hq).symm⟩
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨p,hp⟩ := rawIso_preimage_surj g q
    have hcp : onCylinder a p := (rawIso_cylinder_iff g p).mpr (by rwa [hp])
    have he := rawIso_graphValue g p hcp
    rw [hp] at he
    exact ⟨p,hcp,he⟩

/-- Only actual pointwise observations enter the new A balls. -/
def SameGraphReadout (a b : StableThickened J) : Prop :=
  a.1.2.traj.graph = b.1.2.traj.graph ∧
  a.1.2.toThickenedData.jointMarkedGraph = b.1.2.toThickenedData.jointMarkedGraph ∧
  ∀ α : J, a.1.2.toThickenedData.markedGraph α = b.1.2.toThickenedData.markedGraph α ∧
    (a.1.2.ident α).base = (b.1.2.ident α).base ∧ a.1.2.coeff α = b.1.2.coeff α

theorem sameGraphReadout_equiv : Equivalence (SameGraphReadout (J := J)) := by
  refine ⟨fun a => ⟨rfl,rfl,fun _ => ⟨rfl,rfl,rfl⟩⟩,?_,?_⟩
  · intro a b h
    exact ⟨h.1.symm,h.2.1.symm,fun α => ⟨(h.2.2 α).1.symm,(h.2.2 α).2.1.symm,(h.2.2 α).2.2.symm⟩⟩
  · intro a b c h g
    exact ⟨h.1.trans g.1,h.2.1.trans g.2.1,fun α =>
      ⟨(h.2.2 α).1.trans (g.2.2 α).1,(h.2.2 α).2.1.trans (g.2.2 α).2.1,
        (h.2.2 α).2.2.trans (g.2.2 α).2.2⟩⟩

theorem sameGraphReadout_of_iso (a b : StableThickened J)
    (h : ThickenedIso J a.1 b.1) : SameGraphReadout a b := by
  rcases a with ⟨⟨k,a⟩,ha⟩
  rcases b with ⟨⟨l,b⟩,hb⟩
  rcases h with ⟨hk,⟨g⟩⟩
  dsimp at hk
  subst l
  exact ⟨rawIso_graph_eq g.curve,g.jointMarkedGraph_eq,fun α =>
    ⟨g.markedGraph_eq α,g.base_eq α,g.coeff_eq α⟩⟩

/-- Even before proving that the actual isomorphism relation is an
equivalence, all graph observations descend through its generated
equivalence. This is the precise condition for saturated balls. -/
theorem sameGraphReadout_of_class_eq (a b : StableThickened J)
    (h : (Quot.mk _ a : ThickenedModuli J) = Quot.mk _ b) :
    SameGraphReadout a b := by
  have hr := Quot.exact h
  clear h
  induction hr with
  | rel a b hab => exact sameGraphReadout_of_iso a b hab
  | refl a => exact sameGraphReadout_equiv.refl a
  | symm _ _ _ ih => exact sameGraphReadout_equiv.symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact sameGraphReadout_equiv.trans ih₁ ih₂

theorem ball_mem_class_eq (md : ThickenedMetricData J) (a b c : StableThickened J)
    (ε : ℝ) (h : (Quot.mk _ b : ThickenedModuli J) = Quot.mk _ c) :
    b ∈ thickenedBall md a ε ↔ c ∈ thickenedBall md a ε := by
  have h := sameGraphReadout_of_class_eq b c h
  simp only [thickenedBall, Set.mem_setOf_eq, h.1, h.2.1,
    fun α => (h.2.2 α).1, fun α => (h.2.2 α).2.1, fun α => (h.2.2 α).2.2]

theorem open_ballImage (md : ThickenedMetricData J) (a : StableThickened J)
    (ε : ℝ) (hε : 0 < ε) :
    @IsOpen _ (thickenedModuliTopology md) ((Quot.mk _ : StableThickened J → ThickenedModuli J) ''
      thickenedBall md a ε) := by
  let f : StableThickened J → ThickenedModuli J := Quot.mk _
  change @IsOpen _ (thickenedTopology md) (f ⁻¹' (f '' thickenedBall md a ε))
  have hpre : f ⁻¹' (f '' thickenedBall md a ε) = thickenedBall md a ε := by
    ext q
    constructor
    · rintro ⟨b,hb,hbq⟩
      exact (ball_mem_class_eq md a b q ε hbq).mp hb
    · intro hq
      exact ⟨q,hq,rfl⟩
  rw [hpre]
  exact TopologicalSpace.GenerateOpen.basic _ (Or.inl ⟨a,ε,hε,rfl⟩)

theorem graphClose_self_of_pos {Y : Type} [TopologicalSpace Y] (D : GraphMetric Y)
    (K : Set Y) {ε : ℝ} (hε : 0 < ε) : GraphClose D K K ε := by
  letI := D.metric
  exact ⟨fun y hy => ⟨y,hy,by simpa using hε⟩,fun y hy => ⟨y,hy,by simpa using hε⟩⟩

theorem self_mem_thickenedBall (md : ThickenedMetricData J)
    (hf : RevisedMetricFaithful J ⟨md⟩) (a : StableThickened J)
    (ε : ℝ) (hε : 0 < ε) : a ∈ thickenedBall md a ε := by
  refine ⟨graphClose_self_of_pos md.graph _ hε, graphClose_self_of_pos md.jointAll _ hε, ?_⟩
  intro α
  refine ⟨graphClose_self_of_pos (md.joint α) _ hε, ?_,?_⟩
  · obtain ⟨D,hD⟩ := hf.1 α.1.datum.core.r α.1.datum.core.one_le_r
    letI := D.metric
    rw [hD,dist_self]
    exact hε
  · rw [sub_self]
    have hz : md.coeffNorm α 0 = 0 := ((hf.2 α).2.1 0).mpr rfl
    rw [hz]
    exact hε

/-- Actual quotient classes with different simultaneous marked graphs
are separated by one open ball image for a faithful metric. This is
not a claim that every distinct geometric class necessarily yields
different graphs (the latter is the remaining reconstruction result). -/
theorem jointGraph_diff_not_inseparable (md : ThickenedMetricData J)
    (hf : RevisedMetricFaithful J ⟨md⟩) (a b : StableThickened J)
    (hne : a.1.2.toThickenedData.jointMarkedGraph ≠ b.1.2.toThickenedData.jointMarkedGraph) :
    ¬ @Inseparable (ThickenedModuli J) (thickenedModuliTopology md) (Quot.mk _ a) (Quot.mk _ b) := by
  intro hi
  letI := thickenedModuliTopology md
  obtain ⟨ε,hε,hb⟩ := newBall_separates_simultaneous md a b hne
  let S := (Quot.mk _ : StableThickened J → ThickenedModuli J) '' thickenedBall md a ε
  have haS : Quot.mk _ a ∈ S := ⟨a,self_mem_thickenedBall md hf a ε hε,rfl⟩
  have hbS : Quot.mk _ b ∈ S :=
    ((inseparable_iff_forall_open.mp hi) S (open_ballImage md a ε hε)).mp haS
  obtain ⟨c,hc,hcb⟩ := hbS
  exact hb ((ball_mem_class_eq md a c b ε hcb).mp hc)

/-- Every finite label is present in the simultaneous ambient type:
the small universe enumeration loses no geometric label. -/
theorem jointLabel_surjective : Function.Surjective (jointLabel J) :=
  (Fintype.equivFin (↥J)).symm.surjective

theorem markedGraph_diff_not_inseparable (md : ThickenedMetricData J)
    (hf : RevisedMetricFaithful J ⟨md⟩) (a b : StableThickened J) (α : J)
    (hne : a.1.2.toThickenedData.markedGraph α ≠ b.1.2.toThickenedData.markedGraph α) :
    ¬ @Inseparable (ThickenedModuli J) (thickenedModuliTopology md) (Quot.mk _ a) (Quot.mk _ b) := by
  intro hi
  letI := thickenedModuliTopology md
  obtain ⟨ε,hε,hb⟩ := newBall_separates_marked md a b α hne
  let S := (Quot.mk _ : StableThickened J → ThickenedModuli J) '' thickenedBall md a ε
  have haS : Quot.mk _ a ∈ S := ⟨a,self_mem_thickenedBall md hf a ε hε,rfl⟩
  have hbS : Quot.mk _ b ∈ S :=
    ((inseparable_iff_forall_open.mp hi) S (open_ballImage md a ε hε)).mp haS
  obtain ⟨c,hc,hcb⟩ := hbS
  exact hb ((ball_mem_class_eq md a c b ε hcb).mp hc)

end ImplicitAtlas.Full.HF
end

