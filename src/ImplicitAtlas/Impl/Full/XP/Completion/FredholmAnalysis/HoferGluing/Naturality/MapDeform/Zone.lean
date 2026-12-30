import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Band

/-!
# Shared norm choices on a uniform neighborhood of the reference map

The compact-cover argument is adapted from FloerConnectionSection.Norm.
The cut and the end tubes are prescribed, and the chart condition is
uniform for every cylinder in the given neighborhood.
-/

noncomputable section
set_option maxHeartbeats 1000000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform

open Set Filter Topology
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection
open scoped Manifold ContDiff Topology

variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R : ℕ}

/-- Pointwise conditions for the two fiber transports. -/
def UnitPair (P : FloerRealTransport T) (a : FloerCylinderPath T p q)
    (u v : FloerCylinderMap T p q) : Prop :=
  ∀ y : PlaneCoord, (u.outward true y,v.outward true y) ∈ P.diagNbhd ∧
    IsUnit (P.map (u.outward true y) (v.outward true y)) ∧
    IsUnit (P.complexMap (a.J (y 1)) (a.J (y 1)) (u.outward true y) (v.outward true y))

def Charts (B : Band T) : Prop :=
  ∀ x : T.M, ∃ b : T.M, ∀ᶠ y in 𝓝 x,
    ∀ z, (y,z) ∈ B.dom → z ∈ (extChartAt T.I b).source

def Near (B : Band T) (u v : FloerCylinderMap T p q) : Prop :=
  ∀ y : PlaneCoord, (u.outward true y,v.outward true y) ∈ B.dom

theorem normChoice_common (P : FloerRealTransport T) (B : Band T) (hB : Charts B)
    (a : FloerStage T p q k δ R)
    (A : ∀ b, FloerTube (floerOrbitAt p q b)) (N : ℝ) (hN : 0 ≤ N)
    (hin : ∀ b, a.map.inTube b (A b) N) :
    ∃ c : FloerNormChoice a.includeData.1.raw, ∀ {R' : ℕ} (v : FloerStage T p q k δ R'),
      v.path = a.path → Near B a.map v.map → UnitPair P a.path a.map v.map →
      (∀ b, v.map.inTube b (A b) N) →
      v.includeData ∈ floerTrivializationDomain a.includeData P c := by
  classical
  let X := a.includeData.1.raw
  choose b hb using hB
  have hr : ∀ y : PlaneCoord, ∃ r > 0, ∀ z ∈ Metric.closedBall y r,
      ∀ m, (X.liftMap z,m) ∈ B.dom → m ∈ (extChartAt T.I (b (X.liftMap y))).source := by
    intro y
    exact Metric.nhds_basis_closedBall.mem_iff.mp
      ((Norm.continuous_liftMap X).continuousAt (hb (X.liftMap y)))
  choose r hr0 hrs using hr
  obtain ⟨t, -, ht⟩ := (Norm.isCompact_core N hN).elim_nhds_subcover
    (fun y => Metric.ball y (r y)) (fun y _ => Metric.ball_mem_nhds y (hr0 y))
  letI : FiniteDimensional ℝ T.E := T.σ.finite
  let e : T.E ≃L[ℝ] (Fin (Module.finrank ℝ T.E) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm
  let patch : PlaneCoord → FloerPatch X := fun y =>
    { base := b (X.liftMap y)
      dim := Module.finrank ℝ T.E
      frame := e
      region := Metric.ball y (r y)
      isOpen_region := Metric.isOpen_ball
      isCompact_closure := (isCompact_closedBall y (r y)).of_isClosed_subset isClosed_closure
        Metric.closure_ball_subset_closedBall
      inPatch := fun z hz => hrs y z (Metric.closure_ball_subset_closedBall hz) _ (B.diag _) }
  refine ⟨{ cut := N
            zero_le_cut := hN
            tube := A
            inTube := hin
            m := t.card
            patch := fun j => patch (t.equivFin.symm j).1
            covers := ?_ }, ?_⟩
  · intro y hy
    obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (ht hy)
    refine mem_iUnion.2 ⟨t.equivFin ⟨z, hz⟩, ?_⟩
    change y ∈ Metric.ball (t.equivFin.symm (t.equivFin ⟨z, hz⟩)).1
      (r (t.equivFin.symm (t.equivFin ⟨z, hz⟩)).1)
    rw [Equiv.symm_apply_apply]
    exact hyz
  · intro R' v hp hv hu hi
    refine ⟨fun y => ?_, fun j y hy =>
      hrs (t.equivFin.symm j).1 y (Metric.closure_ball_subset_closedBall hy) _ (hv y), hi⟩
    change (a.map.outward true y,v.map.outward true y) ∈ P.diagNbhd ∧
      IsUnit (P.map (a.map.outward true y) (v.map.outward true y)) ∧
      IsUnit (P.complexMap (a.path.J (y 1)) (v.path.J (y 1))
        (a.map.outward true y) (v.map.outward true y))
    rw [hp]
    exact hu y

def AtEnds (u : FloerCylinderMap T p q) (D : ℝ) : Prop :=
  ∀ y : PlaneCoord, D ≤ |y 1| → u.outward true y =
    if 0 ≤ y 1 then p.loop (y 0 : FloerTime) else q.loop (y 0 : FloerTime)

theorem exists_center (hT : Nontrivial T.E) (P : FloerRealTransport T) (W : Band T)
    (s : FloerStage T p q k δ R) :
    ∃ (a : FloerStage T p q k δ R) (D : ℝ) (c : FloerNormChoice a.includeData.1.raw),
      a.path = s.path ∧ AtEnds a.map D ∧ Near W a.map s.map ∧
      s.includeData ∈ floerTrivializationDomain a.includeData P c := by
  obtain ⟨B,hB⟩ := exists_chart_band T
  obtain ⟨U,hU⟩ := exists_unit_band s P
  let V := W.meet (B.meet U)
  obtain ⟨u,hw,-,⟨D,hD⟩,hu⟩ := FloerOperatorFredholm.Approximation.SmoothMap.proved
    s.includeData.1 hT (Prod.swap ⁻¹' V.dom) (V.isOpen.preimage continuous_swap) V.diag
  let a : FloerStage T p q k δ R := ⟨s.path,s.small,u,hw,s.left,s.right⟩
  choose A N₀ hN₀ hA using s.weighted.2
  obtain ⟨N,ha,hs,hN⟩ := ((eventually_all.2 fun b =>
    FloerEndMap.eventually_inTube a.map b (A b)).and
    ((eventually_all.2 fun b => FloerEndMap.eventually_inTube s.map b (A b)).and
      (eventually_ge_atTop (0 : ℝ)))).exists
  obtain ⟨c,hc⟩ := normChoice_common P B hB a A N hN ha
  have h : Near V a.map s.map := fun y => hu y
  refine ⟨a,D,c,rfl,hD,fun y => (h y).1,hc s rfl (fun y => (h y).2.1) ?_ hs⟩
  intro y
  have hh := hU _ _ (h y).2.2
  exact ⟨hh.1,hh.2.1,hh.2.2 _⟩

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform
end
