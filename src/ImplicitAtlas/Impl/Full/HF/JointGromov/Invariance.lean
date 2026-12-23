import ImplicitAtlas.Specs.Full.HF.MorseRevisedThickening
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

/-- The point in the actual unmarked graph associated to a normalized
trajectory point, with its cylinder parameter composed with the line. -/
def rawGraphValue {k : ℕ} (a : FloerTrajectoryData σ γm γp k)
    (q : a.tree.Preimage) : GraphSpace M n :=
  (a.building.value q,
    (a.tree.cylinder (a.tree.pieceOf q.1) q.1 q.2).1,
    a.line.line (a.tree.pieceOf q.1)
      (a.tree.cylinder (a.tree.pieceOf q.1) q.1 q.2).2)

def onCylinder {k : ℕ} (a : FloerTrajectoryData σ γm γp k) (q : a.tree.Preimage) : Prop :=
  q.2 ∈ AN.cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd (a.tree.pieceOf q.1) q.1

theorem rawIso_preimage_surj {k : ℕ} {a b : FloerTrajectoryData σ γm γp k}
    (g : FloerTrajectoryData.Iso a b) :
    Function.Surjective (preimageMap g.branch g.mob) := by
  rintro ⟨c,x⟩
  refine ⟨(g.branch.symm c, (g.mob (g.branch.symm c)).symm x), ?_⟩
  simp [preimageMap]

theorem rawIso_cylinder_iff {k : ℕ} {a b : FloerTrajectoryData σ γm γp k}
    (g : FloerTrajectoryData.Iso a b) (q : a.tree.Preimage) :
    onCylinder a q ↔ onCylinder b (preimageMap g.branch g.mob q) := by
  obtain ⟨c,x⟩ := q
  let i := a.tree.pieceOf c
  have hp := g.piece_eq c
  change x ∈ AN.cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd i c ↔
    g.mob c x ∈ AN.cylinderDomain b.tree.main b.tree.negEnd b.tree.posEnd (b.tree.pieceOf (g.branch c)) (g.branch c)
  rw [hp]
  change x ∈ AN.cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd i c ↔
    g.mob c x ∈ AN.cylinderDomain b.tree.main b.tree.negEnd b.tree.posEnd i (g.branch c)
  by_cases hc : c = a.tree.main i
  · have hc' : g.branch c = b.tree.main i := by rw [hc, g.main_eq]
    have hn : g.mob c (a.tree.negEnd i) = b.tree.negEnd i := by rw [hc,g.negEnd_eq]
    have hpos : g.mob c (a.tree.posEnd i) = b.tree.posEnd i := by rw [hc,g.posEnd_eq]
    simp only [AN.cylinderDomain, if_pos hc, if_pos hc', Set.mem_compl_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, ← hn, ← hpos, (g.mob c).injective.eq_iff]
  · have hc' : g.branch c ≠ b.tree.main i := by
      intro h
      apply hc
      apply g.branch.injective
      rwa [g.main_eq]
    simp only [AN.cylinderDomain, if_neg hc, if_neg hc', Set.mem_univ]

theorem rawIso_graphValue {k : ℕ} {a b : FloerTrajectoryData σ γm γp k}
    (g : FloerTrajectoryData.Iso a b) (q : a.tree.Preimage) (hq : onCylinder a q) :
    rawGraphValue b (preimageMap g.branch g.mob q) = rawGraphValue a q := by
  obtain ⟨c,x⟩ := q
  have hc := g.cylinder_eq (a.tree.pieceOf c) c rfl x hq
  have hm := g.map_eq (a.tree.pieceOf c) c rfl x hq
  have hl := g.line_rel (a.tree.pieceOf c) (a.tree.cylinder (a.tree.pieceOf c) c x).2
  change a.line.line _ _ = _ at hl
  unfold rawGraphValue preimageMap AN.FloerSmoothBuilding.value
  dsimp
  rw [g.piece_eq, hc, hm, ← hl]

/-- A generic graph of a marked block of a genuine raw trajectory.
Both the old and the revised marked graph reduce to this expression. -/
def graphOfBlock {k : ℕ} (a : FloerTrajectoryData σ γm γp k)
    {Y : Type} [TopologicalSpace Y] (S : Set a.tree.Branch)
    (φ : {q : a.tree.Preimage // q.1 ∈ S} → Y) :
    Set (GraphSpace M n × Y) :=
  closure {y | ∃ q : {q : a.tree.Preimage // q.1 ∈ S},
    onCylinder a q.val ∧ y = (rawGraphValue a q.val, φ q)}

theorem graphOfBlock_iso {k : ℕ} {a b : FloerTrajectoryData σ γm γp k}
    {Y : Type} [TopologicalSpace Y] (g : FloerTrajectoryData.Iso a b)
    (S : Set a.tree.Branch) (T : Set b.tree.Branch)
    (φ : {q : a.tree.Preimage // q.1 ∈ S} → Y)
    (ψ : {q : b.tree.Preimage // q.1 ∈ T} → Y)
    (hd : ∀ c, c ∈ S ↔ g.branch c ∈ T)
    (hφ : ∀ (q : a.tree.Preimage) (hq : q.1 ∈ S),
      ψ ⟨preimageMap g.branch g.mob q, (hd q.1).mp hq⟩ = φ ⟨q,hq⟩) :
    graphOfBlock a S φ = graphOfBlock b T ψ := by
  unfold graphOfBlock
  apply congrArg closure
  ext y
  constructor
  · rintro ⟨q,hq,rfl⟩
    refine ⟨⟨preimageMap g.branch g.mob q.val,(hd q.val.1).mp q.property⟩,
      (rawIso_cylinder_iff g q.val).mp hq,?_⟩
    rw [rawIso_graphValue g q.val hq, hφ q.val q.property]
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨p,hp⟩ := rawIso_preimage_surj g q.val
    have hpS : p.1 ∈ S := (hd p.1).mpr (by have hmem := q.property; rw [← hp] at hmem; exact hmem)
    have hcp : onCylinder a p := (rawIso_cylinder_iff g p).mpr (by rwa [hp])
    refine ⟨⟨p,hpS⟩,hcp,?_⟩
    have he := rawIso_graphValue g p hcp
    have hpe := hφ p hpS
    rw [hp] at he
    have he' : (⟨preimageMap g.branch g.mob p,(hd p.1).mp hpS⟩ : {q : b.tree.Preimage // q.1 ∈ T}) = q :=
      Subtype.ext hp
    rw [he'] at hpe
    rw [he,hpe]

/-- The actual domain-preserving isomorphisms of A preserve the
compactified graph of each marked fibre. -/
theorem ThickenedTrajectory.Iso.markedGraph_eq {k : ℕ}
    {a b : ThickenedTrajectory J k} (g : ThickenedTrajectory.Iso a b) (α : J) :
    a.toThickenedData.markedGraph α = b.toThickenedData.markedGraph α :=
  graphOfBlock_iso g.curve _ _ (a.ident α).point (b.ident α).point
    (g.block_iff α) (fun q h => g.point_eq α q h _)

/-- The revised isomorphisms preserve the actual marked graph too;
the evaluated map includes every contracted branch with its image. -/
theorem RevisedThickenedTrajectory.Iso.markedGraph_eq {k : ℕ}
    {a b : RevisedThickenedTrajectory J k} (g : RevisedThickenedTrajectory.Iso a b) (α : J) :
    a.toRevisedThickenedData.markedGraph α = b.toRevisedThickenedData.markedGraph α :=
  graphOfBlock_iso g.curve _ _ (a.ident α).point (b.ident α).point
    (g.block_iff α) (fun q h => g.point_eq α q h _)

open Classical in
/-- The simultaneous marked graph of the raw trajectory and actual
partial fibre maps; all coordinates are evaluated at the same point. -/
def graphOfAll {k : ℕ} (a : FloerTrajectoryData σ γm γp k)
    (S : J → Set a.tree.Branch)
    (φ : ∀ α : J, {q : a.tree.Preimage // q.1 ∈ S α} → Cm α.1.datum.core.r) :
    Set (JointMarkedSpace J) :=
  closure {y | ∃ q : a.tree.Preimage, onCylinder a q ∧
    y = (rawGraphValue a q, fun i => let α := jointLabel J i
      if h : q.1 ∈ S α then Sum.inr (φ α ⟨q,h⟩) else Sum.inl ())}

theorem graphOfAll_iso {k : ℕ} {a b : FloerTrajectoryData σ γm γp k}
    (g : FloerTrajectoryData.Iso a b)
    (S : J → Set a.tree.Branch) (T : J → Set b.tree.Branch)
    (φ : ∀ α : J, {q : a.tree.Preimage // q.1 ∈ S α} → Cm α.1.datum.core.r)
    (ψ : ∀ α : J, {q : b.tree.Preimage // q.1 ∈ T α} → Cm α.1.datum.core.r)
    (hd : ∀ α c, c ∈ S α ↔ g.branch c ∈ T α)
    (hφ : ∀ (α : J) (q : a.tree.Preimage) (hq : q.1 ∈ S α),
      ψ α ⟨preimageMap g.branch g.mob q, (hd α q.1).mp hq⟩ = φ α ⟨q,hq⟩) :
    graphOfAll a S φ = graphOfAll b T ψ := by
  classical
  have heq (q : a.tree.Preimage) : (fun i : Fin (Fintype.card (↥J)) =>
      let α := jointLabel J i
      if h : (preimageMap g.branch g.mob q).1 ∈ T α then
        Sum.inr (ψ α ⟨preimageMap g.branch g.mob q,h⟩) else Sum.inl ()) =
    (fun i => let α := jointLabel J i
      if h : q.1 ∈ S α then Sum.inr (φ α ⟨q,h⟩) else Sum.inl ()) := by
    funext i
    dsimp only
    by_cases hq : q.1 ∈ S (jointLabel J i)
    · have hq' : (preimageMap g.branch g.mob q).1 ∈ T (jointLabel J i) :=
        (hd _ _).mp hq
      rw [dif_pos hq',dif_pos hq,hφ]
    · have hq' : (preimageMap g.branch g.mob q).1 ∉ T (jointLabel J i) :=
        fun hh => hq ((hd _ _).mpr hh)
      rw [dif_neg hq',dif_neg hq]
  unfold graphOfAll
  apply congrArg closure
  ext y
  constructor
  · rintro ⟨q,hq,rfl⟩
    refine ⟨preimageMap g.branch g.mob q, (rawIso_cylinder_iff g q).mp hq,?_⟩
    rw [rawIso_graphValue g q hq, heq]
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨p,hp⟩ := rawIso_preimage_surj g q
    have hcp : onCylinder a p := (rawIso_cylinder_iff g p).mpr (by rwa [hp])
    refine ⟨p,hcp,?_⟩
    have h1 := rawIso_graphValue g p hcp
    have h2 := heq p
    rw [hp] at h1 h2
    rw [h1,h2]

theorem ThickenedTrajectory.Iso.jointMarkedGraph_eq {k : ℕ}
    {a b : ThickenedTrajectory J k} (g : ThickenedTrajectory.Iso a b) :
    a.toThickenedData.jointMarkedGraph = b.toThickenedData.jointMarkedGraph :=
  graphOfAll_iso g.curve _ _ (fun α => (a.ident α).point) (fun α => (b.ident α).point)
    g.block_iff (fun α q h => g.point_eq α q h _)

theorem RevisedThickenedTrajectory.Iso.jointMarkedGraph_eq {k : ℕ}
    {a b : RevisedThickenedTrajectory J k} (g : RevisedThickenedTrajectory.Iso a b) :
    a.toRevisedThickenedData.jointMarkedGraph = b.toRevisedThickenedData.jointMarkedGraph :=
  graphOfAll_iso g.curve _ _ (fun α => (a.ident α).point) (fun α => (b.ident α).point)
    g.block_iff (fun α q h => g.point_eq α q h _)

end ImplicitAtlas.Full.HF
end

