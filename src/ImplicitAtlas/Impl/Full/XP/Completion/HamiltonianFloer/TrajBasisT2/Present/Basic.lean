import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Present.Rig
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Present.Move

/-!
# The Gromov neighbourhood balls of rigid marks present the Floer Gromov topology

Over a canonical genus-zero universal curve the balls of any set of rigid auxiliary marks form a
neighbourhood basis of the quotient topology (Pardon, Definition 10.2.3 (iv)).
-/

set_option linter.all false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

noncomputable section

open scoped Classical Manifold ContDiff Topology
open Filter Set
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM ImplicitAtlas.Full.HF
open ImplicitAtlas.Full.HF.HamiltonianFloerSplit ImplicitAtlas.Full.HF.TrajectoriesSplit

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Present.Basic

open Dom

/-- Two graphs close within `ε` and `η` are close within `ε + η`. -/
theorem metricGraphClose_trans {Y : Type*} (D : MetricSpace Y) {K L N : Set Y} {ε η : ℝ}
    (h1 : metricGraphClose D K L ε) (h2 : metricGraphClose D L N η) :
    metricGraphClose D K N (ε+η) := by
  unfold metricGraphClose at h1 h2 ⊢
  letI := D
  refine ⟨fun y hy => ?_, fun z hz => ?_⟩
  · obtain ⟨u, hu, h⟩ := h1.1 y hy
    obtain ⟨v, hv, h'⟩ := h2.1 u hu
    exact ⟨v, hv, lt_of_le_of_lt (dist_triangle y u v) (add_lt_add h h')⟩
  · obtain ⟨u, hu, h⟩ := h2.2 z hz
    obtain ⟨v, hv, h'⟩ := h1.2 u hu
    refine ⟨v, hv, lt_of_le_of_lt (dist_triangle z u v) ?_⟩
    rw [add_comm ε]
    exact add_lt_add h h'

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}
  {σ : AN.FloerHamiltonianSimplex M.symp n} {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}

/-- Two representatives of one point of the quotient are isomorphic. -/
theorem iso_of_mk_eq (b c : StableTrajectory σ γm γp)
    (h : (Quot.mk _ b : FloerModuli σ γm γp) = Quot.mk _ c) :
    TrajectoryIso σ γm γp b.1 c.1 := by
  have h1 : Quot.lift (fun d : StableTrajectory σ γm γp => TrajectoryIso σ γm γp b.1 d.1)
      (fun d e hde => propext
        ⟨fun x => (trajectoryIsoEquivalence σ γm γp).trans x hde,
          fun x => (trajectoryIsoEquivalence σ γm γp).trans x
            ((trajectoryIsoEquivalence σ γm γp).symm hde)⟩)
      (Quot.mk _ b : FloerModuli σ γm γp) := (trajectoryIsoEquivalence σ γm γp).refl b.1
  rw [h] at h1
  exact h1

/-- Marks move along an isomorphism of representatives, keeping the whole graph. -/
theorem move_marks (D : GraphMetric (GraphSpace X n)) {r : ℕ} (a b : StableTrajectory σ γm γp)
    (hab : TrajectoryIso σ γm γp a.1 b.1) (L : FloerAuxMarks a.1.2.tree r) :
    ∃ L' : FloerAuxMarks b.1.2.tree r, (L.Rigid → L'.Rigid) ∧
      b.1.2.toData.wholeGraph D L' = a.1.2.toData.wholeGraph D L := by
  obtain ⟨⟨k, a⟩, ha⟩ := a
  obtain ⟨⟨l, b⟩, hb⟩ := b
  obtain ⟨h, ⟨e⟩⟩ := hab
  change k = l at h
  subst h
  change FloerTrajectory.Iso a b at e
  have g : FloerTrajectoryData.Iso a.toData b.toData :=
    (FloerTrajectory.Match.rawEquiv _ _ _ a b) e
  exact ⟨Move.move g L, Move.move_rigid g L, (Move.move_wholeGraph D g L).symm⟩

theorem close_refl (D : GraphMetric (GraphSpace X n)) {k r : ℕ}
    (b : FloerTrajectory σ γm γp k) (N : FloerAuxMarks b.tree r) {δ : ℝ} (hδ : 0 < δ) :
    Close D b N b N δ := by
  unfold Close metricGraphClose
  letI := FloerAuxMarks.productMetric D.metric D.curves r
  refine ⟨fun y hy => ⟨y, hy, ?_⟩, fun z hz => ⟨z, hz, ?_⟩⟩
  · rw [dist_self]
    exact hδ
  · rw [dist_self]
    exact hδ

/-- The points all of whose rigid neighbourhood tests lie in `U`. -/
def good (D : GraphMetric (GraphSpace X n)) (U : Set (FloerModuli σ γm γp)) :
    Set (FloerModuli σ γm γp) :=
  {x | ∀ b : StableTrajectory σ γm γp, Quot.mk _ b = x →
    ∀ (s : ℕ) (K : FloerAuxMarks b.1.2.tree s), K.Rigid →
      ∃ δ : ℝ, 0 < δ ∧ floerBall D b K δ ⊆ U}

theorem good_subset (D : GraphMetric (GraphSpace X n)) (hT : TreePresentationAll)
    (U : Set (FloerModuli σ γm γp)) : good D U ⊆ U := by
  intro x hx
  obtain ⟨b, rfl⟩ := Quot.exists_rep x
  obtain ⟨s, K, hK⟩ := (hT b.1.1 b.1.2.tree).2
  obtain ⟨δ, hδ, hsub⟩ := hx b rfl s K hK
  exact hsub ⟨b, rfl, K, close_refl D b.1.2 K hδ⟩

theorem mem_good (D : GraphMetric (GraphSpace X n)) (A : DM.CurveCharts)
    (h : Genus0DMData D.curves A) (hfib : GW.ContinuousFibres D.curves)
    (a : StableTrajectory σ γm γp) {r : ℕ} (L : FloerAuxMarks a.1.2.tree r) (hL : L.Rigid)
    (U : Set (FloerModuli σ γm γp)) {ε : ℝ} (hε : 0 < ε) (hsub : floerBall D a L ε ⊆ U) :
    (Quot.mk _ a : FloerModuli σ γm γp) ∈ good D U := by
  intro b hb s K hK
  have hab : TrajectoryIso σ γm γp a.1 b.1 := iso_of_mk_eq a b hb.symm
  obtain ⟨L', hL', hgr⟩ := move_marks D a b hab L
  have hball : floerBall D b L' ε = floerBall D a L ε := by
    unfold floerBall
    rw [hgr]
  obtain ⟨θ, hθ, hdom⟩ := Ext.dom_any D A h hfib b.1.2 K hK L' (hL' hL) ε hε
  refine ⟨θ, hθ, ?_⟩
  rintro x ⟨d, hd, N, hN⟩
  obtain ⟨N', hN'⟩ := hdom d N hN
  apply hsub
  rw [← hball]
  exact ⟨d, hd, N', hN'⟩

theorem good_open (D : GraphMetric (GraphSpace X n)) (A : DM.CurveCharts)
    (h : Genus0DMData D.curves A) (hfib : GW.ContinuousFibres D.curves)
    (U : Set (FloerModuli σ γm γp)) : FloerGromovOpen D (good D U) := by
  intro c hc r M' hM'
  obtain ⟨δ, hδ, hsubc⟩ := hc c rfl r M' hM'
  obtain ⟨θ, hθ, hrig⟩ := Rig.rigid_near D A h hfib c.1.2 M' hM'
  refine ⟨min (δ/2) θ, lt_min (half_pos hδ) hθ, ?_⟩
  rintro w ⟨d, hd, N, hN⟩
  subst hd
  intro e he s K hK
  have hde : TrajectoryIso σ γm γp d.1 e.1 := iso_of_mk_eq d e he.symm
  obtain ⟨Ne, hNerig, hgr⟩ := move_marks D d e hde N
  have hNrig : N.Rigid := hrig d.1.2 N (Close.mono (D := D) hN (min_le_right _ _))
  have hNe : Ne.Rigid := hNerig hNrig
  have hsubball : floerBall D e Ne (δ/2) ⊆ U := by
    rintro y ⟨f, hf, P, hP⟩
    apply hsubc
    refine ⟨f, hf, P, ?_⟩
    rw [hgr] at hP
    have h1 := metricGraphClose_trans (FloerAuxMarks.productMetric D.metric D.curves r) hP
      (Close.mono (D := D) hN (min_le_left _ _))
    rw [add_halves] at h1
    exact h1
  obtain ⟨θ', hθ', hdom⟩ := Ext.dom_any D A h hfib e.1.2 K hK Ne hNe (δ/2) (half_pos hδ)
  refine ⟨θ', hθ', ?_⟩
  rintro y ⟨f, hf, P, hP⟩
  obtain ⟨P', hP'⟩ := hdom f P hP
  exact hsubball ⟨f, hf, P', hP'⟩

/-- Rigid balls present the Floer Gromov topology over canonical genus-zero data. -/
theorem proved : ImplicitAtlas.Full.HF.TrajBasisT2Split.GromovBasisPresentStep := by
  intro _ _ _ hT C A h hfib E _ _ _ X _ _ M n σ γm γp D hD
  subst hD
  refine
    { universal := ⟨A, h.atlas, hfib⟩
      rigid := fun a => (hT a.1.1 a.1.2.tree).2
      presents := ?_ }
  letI := gromovTopology (σ := σ) (γm := γm) (γp := γp) D
  intro a r L hL U
  constructor
  · intro ha
    have hop : FloerGromovOpen D (interior U) := (floerGromovOpen_iff D _).mp isOpen_interior
    obtain ⟨ε, hε, hsub⟩ := hop a ha r L hL
    exact ⟨ε, hε, hsub.trans interior_subset⟩
  · rintro ⟨ε, hε, hsub⟩
    have hVo : IsOpen (good D U) :=
      (floerGromovOpen_iff D _).mpr (good_open D A h hfib U)
    exact interior_maximal (good_subset D hT U) hVo (mem_good D A h hfib a L hL U hε hsub)

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Present.Basic

end
