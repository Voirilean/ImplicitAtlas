import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers.Integrate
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
private theorem floerCut_zero_of_le_one {x : ℝ} (hx : x ≤ 1) : floerCut x = 0 := by
  unfold floerCut
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

variable {r : FloerEnd T} {δ' : ℝ}
    (D : FloerModelledDatum T p q k δ) (Z : FloerModelledDatum T q r k δ)
    (G : FloerModelledDatum T p r k δ') (c L M : ℝ)

theorem double_gain (hc : 2 ≤ c) (hM : 1 ≤ M)
    (h : ComparableOn D G true c L M) (h' : ComparableOn Z G false c L M)
    (ξ ζ α β : PlaneCoord → T.E) (y : PlaneCoord) :
    gain D L M ξ α (y - axial true L) + gain Z L M ζ β (y - axial false L) ≤
      M * (density G (narrow true L ξ + narrow false L ζ) y -
        density G ((narrow true L ξ + narrow false L ζ) -
          (wide true c L α + wide false c L β)) y) := by
  have h1 := gain_bound D G true c L M hc hM h ξ α y
  have h2 := gain_bound Z G false c L M hc hM h' ζ β y
  have hn : sq G y (narrow true L ξ y + narrow false L ζ y) =
      sq G y (narrow true L ξ y) + sq G y (narrow false L ζ y) := by
    by_cases ht : y 1 ≤ 1
    · have ha : narrow true L ξ y = 0 := by
        unfold narrow
        rw [floerCut_zero_of_le_one (show orient true (y 1) ≤ 1 from ht),zero_smul]
      rw [ha,zero_add,sq_zero,zero_add]
    · have ha : narrow false L ζ y = 0 := by
        unfold narrow
        rw [floerCut_zero_of_le_one (show orient false (y 1) ≤ 1 by change -y 1 ≤ 1; linarith),
          zero_smul]
      rw [ha,add_zero,sq_zero,add_zero]
  have hd := sq_add G y (narrow true L ξ y - wide true c L α y)
    (narrow false L ζ y - wide false c L β y)
  change _ ≤ M * (sq G y (narrow true L ξ y + narrow false L ζ y) -
    sq G y (narrow true L ξ y + narrow false L ζ y - (wide true c L α y + wide false c L β y)))
  rw [hn,add_sub_add_comm]
  linarith [mul_le_mul_of_nonneg_left hd (zero_le_one.trans hM)]

theorem double_budget (hc : 2 ≤ c) (hM : 1 ≤ M)
    (h : ComparableOn D G true c L M) (h' : ComparableOn Z G false c L M)
    {x x' : D.W} {z z' : Z.W} {u v : G.W} {ξ ζ α β : PlaneCoord → T.E}
    (hx : D.src.rel x ξ) (hz : Z.src.rel z ζ) (hx' : D.src.rel x' α) (hz' : Z.src.rel z' β)
    (hu : G.src.rel u (narrow true L ξ + narrow false L ζ))
    (hv : G.src.rel v (wide true c L α + wide false c L β)) :
    budget D L M x x' + budget Z L M z z' ≤ M * (energy G u - energy G (u-v)) := by
  obtain ⟨hi,he⟩ := gain_integral D true L M hx hx'
  obtain ⟨hi',he'⟩ := gain_integral Z false L M hz hz'
  have hd := rel_diff G hu hv
  have hiG {w : G.W} {γ : PlaneCoord → T.E} (hw : G.src.rel w γ) :
      Integrable (density G γ) (volume.restrict fundStrip) := floerMetric_integrableOn _ _ _ _ _ hw hw
  have heG {w : G.W} {γ : PlaneCoord → T.E} (hw : G.src.rel w γ) :
      energy G w = ∫ y in fundStrip, density G γ y := l2InnerVal_eq _ _ _ _ _ hw hw
  rw [← he,← he',← integral_add hi hi',heG hu,heG hd,← integral_sub (hiG hu) (hiG hd),
    ← integral_mul_left]
  exact integral_mono (hi.add hi') (((hiG hu).sub (hiG hd)).const_mul M)
    (double_gain D Z G c L M hc hM h h' ξ ζ α β)

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers
end
