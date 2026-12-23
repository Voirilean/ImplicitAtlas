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

/-- GraphClose at every positive radius identifies closed sets in a
genuine ambient metric compatible with the original topology. -/
theorem graphClose_eq_of_all_pos {Y : Type} [t : TopologicalSpace Y]
    (D : GraphMetric Y) {K L : Set Y}
    (hK : IsClosed K) (hL : IsClosed L)
    (h : ∀ ε : ℝ, 0 < ε → GraphClose D K L ε) : K = L := by
  letI := D.metric
  have hK' : @IsClosed Y D.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace K := by
    rw [D.compatible]
    exact hK
  have hL' : @IsClosed Y D.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace L := by
    rw [D.compatible]
    exact hL
  letI : TopologicalSpace Y := D.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  apply Set.Subset.antisymm
  · intro x hx
    rw [← hL'.closure_eq]
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨y,hy,hd⟩ := (h ε hε).1 x hx
    exact ⟨y,hy,by simpa [dist_comm] using hd⟩
  · intro x hx
    rw [← hK'.closure_eq]
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨y,hy,hd⟩ := (h ε hε).2 x hx
    exact ⟨y,hy,by simpa [dist_comm] using hd⟩

/-- Reconstruct the defective pre-maintenance observations, solely for
regression: they omitted both kinds of joint graph. -/
def oldObservationBall (md : ThickenedMetricData J) (a : StableThickened J)
    (ε : ℝ) : Set (StableThickened J) :=
  {b | GraphClose md.graph a.1.2.traj.graph b.1.2.traj.graph ε ∧ ∀ α : J,
    md.baseDist α.1.datum.core.r ((a.1.2.ident α).base) ((b.1.2.ident α).base) < ε ∧
    md.coeffNorm α (a.1.2.coeff α - b.1.2.coeff α) < ε}

def oldObservationTopology (md : ThickenedMetricData J) : TopologicalSpace (StableThickened J) :=
  TopologicalSpace.generateFrom {S | ∃ a ε, 0 < ε ∧ S = oldObservationBall md a ε}

def oldObservationQuotientTopology (md : ThickenedMetricData J) : TopologicalSpace (ThickenedModuli J) :=
  @TopologicalSpace.coinduced _ _ (Quot.mk _) (oldObservationTopology md)

theorem old_same_obs (md : ThickenedMetricData J) (a b : StableThickened J)
    (hg : a.1.2.traj.graph = b.1.2.traj.graph)
    (hb : ∀ α : J, (a.1.2.ident α).base = (b.1.2.ident α).base)
    (hc : ∀ α : J, a.1.2.coeff α = b.1.2.coeff α)
    (S : Set (StableThickened J)) (hS : @IsOpen _ (oldObservationTopology md) S) :
    a ∈ S ↔ b ∈ S := by
  change TopologicalSpace.GenerateOpen _ S at hS
  induction hS with
  | basic S hS =>
    obtain ⟨c,ε,_,rfl⟩ := hS
    simp only [oldObservationBall, Set.mem_setOf_eq, hg, hb, hc]
  | univ => simp
  | inter S T _ _ ihS ihT =>
    simp only [Set.mem_inter_iff, ihS, ihT]
  | sUnion U h ih =>
    simp only [Set.mem_sUnion]
    exact ⟨fun ⟨s,hs,ha⟩ => ⟨s,hs,(ih s hs).mp ha⟩,
      fun ⟨s,hs,hb⟩ => ⟨s,hs,(ih s hs).mpr hb⟩⟩

theorem old_quot_same_obs (md : ThickenedMetricData J) (a b : StableThickened J)
    (hg : a.1.2.traj.graph = b.1.2.traj.graph)
    (hb : ∀ α : J, (a.1.2.ident α).base = (b.1.2.ident α).base)
    (hc : ∀ α : J, a.1.2.coeff α = b.1.2.coeff α) :
    @Inseparable (ThickenedModuli J) (oldObservationQuotientTopology md) (Quot.mk _ a) (Quot.mk _ b) := by
  letI := oldObservationQuotientTopology md
  apply inseparable_iff_forall_open.mpr
  intro S hS
  exact old_same_obs md a b hg hb hc ((Quot.mk _) ⁻¹' S) hS

theorem old_notT0 (md : ThickenedMetricData J) (a b : StableThickened J)
    (hg : a.1.2.traj.graph = b.1.2.traj.graph)
    (hb : ∀ α : J, (a.1.2.ident α).base = (b.1.2.ident α).base)
    (hc : ∀ α : J, a.1.2.coeff α = b.1.2.coeff α)
    (he : Quot.mk (fun a b : StableThickened J => ThickenedIso J a.1 b.1) a ≠ Quot.mk _ b) :
    ¬ @T0Space (ThickenedModuli J) (oldObservationQuotientTopology md) := by
  intro hT
  letI := oldObservationQuotientTopology md
  letI : T0Space (ThickenedModuli J) := hT
  exact he (old_quot_same_obs md a b hg hb hc).eq


/-- Differing actual marked graphs are detected by a positive radius,
even when every old observation agrees. -/
theorem newBall_separates_marked (md : ThickenedMetricData J)
    (a b : StableThickened J) (α : J)
    (hne : a.1.2.toThickenedData.markedGraph α ≠ b.1.2.toThickenedData.markedGraph α) :
    ∃ ε : ℝ, 0 < ε ∧ b ∉ thickenedBall md a ε := by
  by_contra h
  apply hne
  apply graphClose_eq_of_all_pos (md.joint α) isClosed_closure isClosed_closure
  intro ε he
  by_contra hc
  exact h ⟨ε,he,fun hm => hc (hm.2.2 α).1⟩

/-- In particular, correlations among overlapping blocks are detected
even if every separate marked graph were equal. -/
theorem newBall_separates_simultaneous (md : ThickenedMetricData J)
    (a b : StableThickened J)
    (hne : a.1.2.toThickenedData.jointMarkedGraph ≠ b.1.2.toThickenedData.jointMarkedGraph) :
    ∃ ε : ℝ, 0 < ε ∧ b ∉ thickenedBall md a ε := by
  by_contra h
  apply hne
  apply graphClose_eq_of_all_pos md.jointAll isClosed_closure isClosed_closure
  intro ε he
  by_contra hc
  exact h ⟨ε,he,fun hm => hc hm.2.1⟩

/-- A concrete two-label graph counterexample: the opposite pairings
have exactly the same separate coordinate images, but the simultaneous
pairings differ. This is why per-label metrics alone do not suffice. -/
example :
    let K : Set (Bool × Bool) := {(false,false),(true,true)}
    let L : Set (Bool × Bool) := {(false,true),(true,false)}
    Prod.fst '' K = Prod.fst '' L ∧ Prod.snd '' K = Prod.snd '' L ∧ K ≠ L := by
  dsimp
  refine ⟨?_,?_,?_⟩
  · simp [Set.image_insert_eq, Set.image_singleton]
  · ext x
    simp [Set.image_insert_eq, Set.image_singleton, or_comm]
  · intro h
    have hmem : (false,false) ∈ ({(false,false),(true,true)} : Set (Bool × Bool)) := by simp
    have hmem' := (Set.ext_iff.mp h (false,false)).mp hmem
    have hnot : (false,false) ∉ ({(false,true),(true,false)} : Set (Bool × Bool)) := by simp
    exact hnot hmem'

/-- The new graph metric of B and A is literally shared. -/
example (md : RevisedMetricData J) (α : J) :
    md.joint α = md.old.joint α ∧ md.jointAll = md.old.jointAll := ⟨rfl,rfl⟩

end ImplicitAtlas.Full.HF
end

