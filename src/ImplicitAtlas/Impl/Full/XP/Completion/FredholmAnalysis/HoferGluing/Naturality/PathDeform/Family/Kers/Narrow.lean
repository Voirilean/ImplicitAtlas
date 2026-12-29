import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers.Certify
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

theorem narrow_exists {r : FloerEnd T} {d d' : ℝ}
    (D : FloerModelledDatum T p q k δ) (Z : FloerModelledDatum T q r k d)
    (G : FloerModelledDatum T p r k d') (hd : d' = δ) (hd' : d' = d)
    (R : ℕ) (hs : IsSmoothEndConstantAt D R) (hs' : IsSmoothEndConstantAt Z R)
    (c L : ℝ) (hc : 2 ≤ c) (hL : 0 ≤ L)
    (hm : ShiftMap D.stage.map G.stage.map true c L)
    (hm' : ShiftMap Z.stage.map G.stage.map false c L)
    {u : D.W} {w : Z.W} {ξ ζ : PlaneCoord → T.E} (hu : D.src.rel u ξ) (hw : Z.src.rel w ζ) :
    ∃ v, G.src.rel v (narrow true L ξ + narrow false L ζ) := by
  subst δ d
  obtain ⟨A,_,hA,_,_⟩ := mkEndConstNormChoice D R hs
    (G.src.choice.tube true) (D.src.choice.tube false)
  obtain ⟨B,_,_,hB,_⟩ := mkEndConstNormChoice Z R hs'
    (Z.src.choice.tube true) (G.src.choice.tube false)
  obtain ⟨x,hx⟩ := narrow_shift D G true c L hc hL rfl A (heq_of_eq hA) hm hu
  obtain ⟨z,hz⟩ := narrow_shift Z G false c L hc hL rfl B (heq_of_eq hB) hm' hw
  exact ⟨x+z,G.src.isRealization.rel_add _ _ _ _ hx hz⟩

variable {F : FloerDataFamily m n t.W t.Y t.entry t.exit t.entry' t.exit' (fun s => (t.path s).1)}

def Dominates (M : ℝ) : Prop :=
  ∀ (a b : unitInterval) (s : ℝ) (x : T.M) (v : T.E),
      (F.stage a).includeData.1.raw.floerMetric s x v v ≤
      M * (F.stage b).includeData.1.raw.floerMetric s x v v

theorem dominates_mono {M N : ℝ} (h : Dominates (F := F) M) (hle : M ≤ N) :
    Dominates (F := F) N := fun a b s x v =>
  (h a b s x v).trans (mul_le_mul_of_nonneg_right hle (floerMetric_nonneg' _ _ _ _))

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers
end
