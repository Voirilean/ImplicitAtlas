import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers.Witness
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 100000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers

open Set Filter Topology MeasureTheory
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
open scoped Manifold

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap

attribute [local instance] FloerDataFamily.normedWs FloerDataFamily.spaceWs
  FloerDataFamily.normedYs FloerDataFamily.spaceYs
variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
  {m n : FloerModelledDatum T p q k δ} {t : FloerTransport m n}

open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleLinear
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Correction
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index

open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3
open ImplicitAtlas.Full.EL.FloerGluingAssoc
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Neck
  (floerMetric_nonneg' floerMetric_add_sq_le)
variable {r : FloerEnd T}
variable {m₁ m₁' : FloerModelledDatum T p q k δ}
  {m₂ m₂' : FloerModelledDatum T q r k δ}
  (g : FloerPathDeformGeom m₁ m₁' m₂ m₂')
  (U₁ : UniformCompactStab g.t₁ g.F₁)
  (U₂ : UniformCompactStab g.t₂ g.F₂)

open scoped ContDiff
open ImplicitAtlas.Full.EL.FloerGluingAssoc


/-- The threshold is chosen *after* both stabilizations. The original
geometry, weights, auxiliary dimensions, and every admissible choice of
glued stabilization are retained. -/
theorem uniform_detection (hpre : FloerGluingPreglue)
    (hs : letI := T.σ.manifold; ContMDiff 𝓘(ℝ, PlaneCoord) T.I ∞ (m₁.stage.map.outward true))
    (hs' : letI := T.σ.manifold; ContMDiff 𝓘(ℝ, PlaneCoord) T.I ∞ (m₂.stage.map.outward true))
    (h₁ : ∃ S : ℝ, ∀ y : PlaneCoord, S ≤ |y 1| → m₁.stage.map.outward true y =
      if 0 ≤ y 1 then p.loop (y 0 : FloerTime) else q.loop (y 0 : FloerTime))
    (h₂ : ∃ S : ℝ, ∀ y : PlaneCoord, S ≤ |y 1| → m₂.stage.map.outward true y =
      if 0 ≤ y 1 then q.loop (y 0 : FloerTime) else r.loop (y 0 : FloerTime))
    :
    ∃ N : ℝ, g.L_geom ≤ N ∧ ∀ L, N ≤ L → ∀ s, DetectedAt g U₁ U₂ s L := by
  choose N hN h using local_detection g U₁ U₂ hpre hs hs' h₁ h₂
  have hl (a : unitInterval) : ∃ O : Set unitInterval, IsOpen O ∧ a ∈ O ∧
      ∀ s ∈ O, ∀ L, N a ≤ L → DetectedAt g U₁ U₂ s L := by
    obtain ⟨O,hsub,hopen,ha⟩ := mem_nhds_iff.mp (h a)
    exact ⟨O,hopen,ha,fun _ hs => hsub hs⟩
  choose O hopen ha hO using hl
  obtain ⟨J,hJ⟩ := isCompact_univ.elim_finite_subcover O hopen
    (fun a _ => Set.mem_iUnion.mpr ⟨a,ha a⟩)
  obtain ⟨M,hM⟩ := (J.finite_toSet.image N).bddAbove
  refine ⟨max g.L_geom M,le_max_left _ _,fun L hL s => ?_⟩
  obtain ⟨a,ha,hs⟩ := Set.mem_iUnion₂.mp (hJ (mem_univ s))
  exact hO a s hs L ((hM (Set.mem_image_of_mem N ha)).trans ((le_max_right _ _).trans hL))

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers
end
