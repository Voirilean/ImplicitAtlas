import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers.Scale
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

theorem transfer_zero {d : ℝ}
    (D : FloerModelledDatum T p q k δ) (G : FloerModelledDatum T p q k d)
    {x : D.W} {ξ : PlaneCoord → T.E} (hξ : D.src.rel x ξ) (hξ' : G.src.rel 0 ξ) :
    x = 0 := by
  have h0 : G.src.rel 0 0 := by simpa using G.src.isRealization.rel_smul 0 _ _ hξ'
  have hx := sourceModel_rel_of_ae D.src hξ (sourceModel_rel_ae_eq G.src hξ' h0)
  exact D.src.rel_injective hx (by simpa using D.src.isRealization.rel_smul 0 _ _ hξ)

theorem energy_polar (D : FloerModelledDatum T p q k δ) (x y : D.W) :
    energy D x - energy D (x-y) ≤ 2 * l2InnerVal D x y := by
  let a : (⊤ : Submodule ℝ D.W) := ⟨x,Submodule.mem_top⟩
  let b : (⊤ : Submodule ℝ D.W) := ⟨y,Submodule.mem_top⟩
  change l2Inner D a a - l2Inner D (a-b) (a-b) ≤ 2 * l2Inner D a b
  simp only [map_sub,LinearMap.sub_apply,l2Inner_symm D b a]
  linarith [l2Inner_nonneg D b]

variable {F : FloerDataFamily m n t.W t.Y t.entry t.exit t.entry' t.exit' (fun s => (t.path s).1)}
  (U : UniformCompactStab t F) (γ : unitInterval → unitInterval) (d : ℝ)

open ImplicitAtlas.Full.EL.FloerGluingAssoc

variable {U γ d} (V : LocalFrame U γ d)

open scoped ContDiff
variable {r : FloerEnd T} {m' n' : FloerModelledDatum T q r k δ}
  {t' : FloerTransport m' n'}
  {F' : FloerDataFamily m' n' t'.W t'.Y t'.entry t'.exit t'.entry' t'.exit' (fun s => (t'.path s).1)}
  {U' : UniformCompactStab t' F'} (Z : LocalFrame U' γ d)

theorem actual_positive {δ' : ℝ} (G : FloerModelledDatum T p r k δ') (c L M : ℝ)
    (hc : 2 ≤ c) (hM : 1 ≤ M)
    (h : ComparableOn V.D G true c L M) (h' : ComparableOn Z.D G false c L M)
    (x x' : Aux U.n × V.D.W) (z z' : Aux U'.n × Z.D.W)
    {u v : G.W} {ξ ζ α β : PlaneCoord → T.E}
    (hx : V.D.src.rel x.2 ξ) (hz : Z.D.src.rel z.2 ζ)
    (hx' : V.D.src.rel x'.2 α) (hz' : Z.D.src.rel z'.2 β)
    (hu : G.src.rel u (narrow true L ξ + narrow false L ζ))
    (hv : G.src.rel v (wide true c L α + wide false c L β))
    (hpos : 0 < lowerBound V Z M c L (x,z) (x',z')) :
    0 < (ImplicitAtlas.Full.EL.stdAuxInnerProduct (U.n+U'.n)).inner (Fin.append x.1 z.1)
      (Fin.append x'.1 z'.1) + l2InnerVal G u v := by
  have h1 := double_budget V.D Z.D G c L M hc hM h h' hx hz hx' hz' hu hv
  have h2 := mul_le_mul_of_nonneg_left (energy_polar G u v) (zero_le_one.trans hM)
  change 0 < 2*M*(ImplicitAtlas.Full.EL.stdAuxInnerProduct (U.n+U'.n)).inner (Fin.append x.1 z.1)
      (Fin.append x'.1 z'.1) + (budget V.D L M x.2 x'.2 + budget Z.D L M z.2 z'.2) at hpos
  apply pos_of_mul_pos_right _ (show 0 ≤ 2*M by linarith)
  linarith

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers
end
