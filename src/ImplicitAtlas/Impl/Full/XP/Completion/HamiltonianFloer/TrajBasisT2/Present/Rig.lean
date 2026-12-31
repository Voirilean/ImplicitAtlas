import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Present.Ext
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.Limit.Chart
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.Neck.Basic

/-!
# Rigidity of auxiliary marks is stable under small perturbations

A marked curve without automorphisms has a neighbourhood of such curves in the coarse space, so
marks close to rigid marks in the universal curve are again rigid.
-/

set_option linter.all false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

noncomputable section

open scoped Classical Manifold ContDiff Topology
open Filter Set Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM ImplicitAtlas.Full.HF
open ImplicitAtlas.Full.HF.TrajectoriesSplit

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Present.Rig

open Dom

/-- The classes all of whose representatives have no automorphisms. -/
def rigidClasses (m : ℕ) : Set (DM.StableClasses 0 m) :=
  {x | ∀ B : DM.StableMarked 0 m, DM.DMcoarsePoint (DM.markedRelation 0 m) B = x →
    Subsingleton (DM.automorphismGroup (DM.markedRelation 0 m) B.val)}

theorem subsingleton_of_iso {m : ℕ} {A B : GW.MarkedCurve 0 m} (e : GW.MarkedCurve.Iso A B)
    (h : Subsingleton (DM.automorphismGroup (DM.markedRelation 0 m) A)) :
    Subsingleton (DM.automorphismGroup (DM.markedRelation 0 m) B) := by
  haveI := h
  have hiso : DM.MarkedIso (DM.markedRelation 0 m) A B := DM.markedIso_iff_nonemptyIso.mpr ⟨e⟩
  exact (DM.conjugate_surjective _ hiso).subsingleton

theorem subsingleton_of_point_eq {m : ℕ} {A B : DM.StableMarked 0 m}
    (h : DM.DMcoarsePoint (DM.markedRelation 0 m) A = DM.DMcoarsePoint (DM.markedRelation 0 m) B)
    (hA : Subsingleton (DM.automorphismGroup (DM.markedRelation 0 m) A.val)) :
    Subsingleton (DM.automorphismGroup (DM.markedRelation 0 m) B.val) := by
  obtain ⟨f, hf, -⟩ := (DM.DMcoarsePoint_eq _ _ _).mp h
  obtain ⟨e, -⟩ := DM.iso_mem_iff.mp hf
  exact subsingleton_of_iso e hA

/-- Having no automorphisms is an open condition on the coarse space. -/
theorem isOpen_rigidClasses (C : DM.CurveMetrics) (A : DM.CurveCharts) (r : ℕ)
    (hm : DM.stableRange 0 (2+r)) (hat : DM.atlasComparison C (A 0 (2+r) hm)) :
    letI := C.curves 0 (2+r)
    IsOpen (rigidClasses (2+r)) := by
  letI := C.curves 0 (2+r)
  letI := C.points 0 (2+r)
  obtain ⟨-, -, -, -, -, hch, -, -⟩ := hat
  rw [isOpen_iff_forall_mem_open]
  intro x0 hx0
  obtain ⟨P, hP⟩ : ∃ P : DM.CurvePatch 0 (2+r), P = A 0 (2+r) hm x0 := ⟨_, rfl⟩
  have hc := hch x0
  rw [← hP] at hc
  obtain ⟨⟨b0, hb0⟩, htop⟩ := hc
  have hr0 : Subsingleton (DM.automorphismGroup (DM.markedRelation 0 (2+r)) (P.obj b0).val) :=
    hx0 (P.obj b0) hb0
  obtain ⟨V0, hV0, hb0V, hfree⟩ :=
    ImplicitAtlas.Impl.Full.GW.GromovBubbling.Limit.exists_rigid_nhds P b0 hr0
  refine ⟨P.base '' V0, ?_, htop.2.1 V0 hV0, ⟨b0, hb0V, hb0⟩⟩
  rintro x ⟨b, hb, rfl⟩ B hB
  have htriv : ∀ γ : P.G, γ • b = b → γ = 1 := fun γ hγ => hfree b hb γ (by rw [hγ]; exact hb)
  have hsub : Subsingleton (DM.automorphismGroup (DM.markedRelation 0 (2+r)) (P.obj b).val) := by
    refine ⟨fun σ τ => ?_⟩
    have key : ∀ ρ : DM.automorphismGroup (DM.markedRelation 0 (2+r)) (P.obj b).val, ρ = 1 := by
      intro ρ
      obtain ⟨e, he⟩ := DM.iso_mem_iff.mp ρ.property.1
      apply Subtype.ext
      refine Equiv.ext fun y => ?_
      show ρ.1 y = y
      rw [← he]
      exact ImplicitAtlas.Impl.Full.GW.GromovBubbling.Neck.Basic.automorphism_trivial P b htriv e y
    rw [key σ, key τ]
  exact subsingleton_of_point_eq (A := P.obj b) (B := B) hB.symm hsub

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {n : ℕ}
  {σ : AN.FloerHamiltonianSimplex M.symp n} {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}

/-- Marks close to rigid marks are rigid. -/
theorem rigid_near (D : GraphMetric (GraphSpace X n)) (A : DM.CurveCharts)
    (h : Genus0DMData D.curves A) (hfib : GW.ContinuousFibres D.curves) {l r : ℕ}
    (c : FloerTrajectory σ γm γp l) (L : FloerAuxMarks c.tree r) (hL : L.Rigid) :
    ∃ θ > 0, ∀ {k : ℕ} (b : FloerTrajectory σ γm γp k) (N : FloerAuxMarks b.tree r),
      Close D b N c L θ → N.Rigid := by
  have hm : DM.stableRange 0 (2+r) := by
    have := L.positive
    unfold DM.stableRange
    omega
  have hD : D.HasUniversalTopology := ⟨A, h.atlas, hfib⟩
  letI := D.curves.curves 0 (2+r)
  letI := D.curves.points 0 (2+r)
  have hat := h.atlas r hm
  have hRo := isOpen_rigidClasses D.curves A r hm hat
  obtain ⟨-, hT2, hcp, -, hcont, -, -, -⟩ := hat
  haveI := hT2
  haveI := hcp
  have hbase : L.markedBase ∈ rigidClasses (2+r) := by
    intro B hB
    exact subsingleton_of_point_eq (A := L.markedCurve) (B := B) hB.symm hL
  have hK0 : IsCompact (DM.UniversalCurve.coarseProjQuot (DM.markedRelation 0 (2+r)) ⁻¹'
      {L.markedBase}) := (isClosed_singleton.preimage hcont).isCompact
  have hW := hRo.preimage hcont
  obtain ⟨δ, hδ, hsub⟩ := hK0.exists_thickening_subset_open hW (fun z hz => by
    have hz' : DM.UniversalCurve.coarseProjQuot (DM.markedRelation 0 (2+r)) z = L.markedBase := hz
    show DM.UniversalCurve.coarseProjQuot (DM.markedRelation 0 (2+r)) z ∈ rigidClasses (2+r)
    rw [hz']
    exact hbase)
  refine ⟨δ, hδ, fun {k} b N hN => ?_⟩
  obtain ⟨p, hp⟩ := wholeGraph_nonempty D b.toData N
  obtain ⟨q, hq, hpq⟩ := hN.1 p hp
  letI := D.metric
  have h2 : dist p.2 q.2 < δ := lt_of_le_of_lt (le_max_right (dist p.1 q.1) (dist p.2 q.2)) hpq
  have hq2 : q.2 ∈ DM.UniversalCurve.coarseProjQuot (DM.markedRelation 0 (2+r)) ⁻¹'
      {L.markedBase} := wholeGraph_base D hD c.toData L q hq
  have hmem : DM.UniversalCurve.coarseProjQuot (DM.markedRelation 0 (2+r)) p.2 ∈
      rigidClasses (2+r) := hsub (mem_thickening_iff.mpr ⟨q.2, hq2, h2⟩)
  rw [wholeGraph_base D hD b.toData N p hp] at hmem
  exact hmem N.markedCurve rfl

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Present.Rig

end
