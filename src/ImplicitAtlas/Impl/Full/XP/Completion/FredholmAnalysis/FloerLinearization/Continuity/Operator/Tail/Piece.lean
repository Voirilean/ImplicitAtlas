import Mathlib
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail.PieceRef
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail.PieceRes
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail.PieceSub

/-! The estimate of the pulled-back difference on one window, with constants depending only on a
compact set of values of the reference data and on a bound of its norm. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail

open MeasureTheory Set Filter Metric ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.CoreEst
  (inpt)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtTail
  (Dlog)
open scoped Manifold ContDiff Topology ENNReal

set_option maxRecDepth 8000 in
/-- **The estimate on one window.** -/
theorem piece_est {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R R₀ : ℕ}
    (x0 : FloerStage T p q k δ R₀) {U : Set (FloerParameterFiber T p q k δ)}
    (g : FloerGeometricTrivialization x0.includeData U) (a : FloerStage T p q k δ R)
    (ha : a.includeData ∈ U)
    (hda : ∀ y, IsUnit (g.transport.map (a.map.outward true y) (a.map.outward true y)) ∧
      IsUnit (g.transport.complexMap (a.path.J (y 1)) (a.path.J (y 1))
        (a.map.outward true y) (a.map.outward true y)))
    {o : FloerEnd T} (A : FloerTube o) (aa b : T.M) {d m' : ℕ} (e : T.E ≃L[ℝ] (Fin d → ℝ))
    (M0 : ℝ × (Fin A.n → ℝ) → (Fin m' → ℝ) →L[ℝ] T.E) (ΩM : Set (ℝ × (Fin A.n → ℝ)))
    (hΩ : IsOpen ΩM) (hM : ContDiffOn ℝ ∞ M0 ΩM) (dd : Fin 2)
    (σ : PlaneCoord → ℝ) (hσ : ContDiff ℝ ∞ σ) (zt : PlaneCoord) (r : ℝ) (hr : 0 < r)
    (K3 : Set (ℝ × ℝ × (Fin A.n → ℝ) × (Fin A.n → ℝ))) (hK3 : IsCompact K3)
    (hK3W : ∀ w ∈ K3, packB ![w.1, w.2.1] ![w.2.2.1, w.2.2.2, w.2.2.2, 0, 0, 0, 0, 0, 0] ∈
      WT g.transport x0.path a.path a.map a.small aa b e A ΩM)
    (R1 : ℝ≥0∞) (hR1 : R1 ≠ ⊤) (ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∃ S : Finset (Set (FloerPair T p q)),
      (∀ t ∈ S, FloerBasic k δ (fun _ => Set.univ) 0 t ∧ (a.path, a.map) ∈ t) ∧
      ∀ (c : FloerStage T p q k δ R) (hc : c.includeData ∈ U), (∀ t ∈ S, (c.path, c.map) ∈ t) →
        (∀ y, (a.map.outward true y, c.map.outward true y) ∈ g.transport.diagNbhd ∧
          IsUnit (g.transport.map (a.map.outward true y) (c.map.outward true y)) ∧
          IsUnit (g.transport.complexMap (a.path.J (y 1)) (c.path.J (y 1))
            (a.map.outward true y) (c.map.outward true y))) →
      ∀ h : PlaneCoord, h 0 = 0 →
        (∀ y ∈ ball zt r, x0.map.outward true (y + h) ∈ A.image (y 0 : FloerTime) ∧
          x0.map.outward true (y + h) ∈ (extChartAt T.I b).source ∧
          a.map.outward true (y + h) ∈ A.image (y 0 : FloerTime) ∧
          a.map.outward true (y + h) ∈ (extChartAt T.I aa).source ∧
          c.map.outward true (y + h) ∈ A.image (y 0 : FloerTime) ∧
          c.map.outward true (y + h) ∈ (extChartAt T.I aa).source) →
        (∀ y ∈ ball zt r, x0.path.J (σ y) = x0.path.J (y 1 + h 1) ∧
          a.path.J (σ y) = a.path.J (y 1 + h 1) ∧ a.path.H (σ y) = a.path.H (y 1 + h 1) ∧
          c.path.J (σ y) = c.path.J (y 1 + h 1) ∧ c.path.H (σ y) = c.path.H (y 1 + h 1)) →
      ∀ v0 v1 v : PlaneCoord → Fin A.n → ℝ,
        (∀ y ∈ ball zt r, v0 y = A.log (y 0 : FloerTime) (x0.map.outward true (y + h)) ∧
          v1 y = A.log (y 0 : FloerTime) (a.map.outward true (y + h)) ∧
          v y = A.log (y 0 : FloerTime) (c.map.outward true (y + h))) →
        ContinuousOn v0 (ball zt r) → ContinuousOn v1 (ball zt r) → ContinuousOn v (ball zt r) →
        (∀ i, IsChartSobolev (ball zt r) k 2 (fun y => v0 y i)) →
        (∀ i, IsChartSobolev (ball zt r) k 2 (fun y => v1 y i)) →
        (∑ i, chartSobolevENorm (ball zt r) k 2 (fun y => v0 y i)) ≤ R1 →
        (∑ i, chartSobolevENorm (ball zt r) k 2 (fun y => v1 y i)) ≤ R1 →
        (∀ i, IsChartSobolev (ball zt r) k 2 (fun y => v y i - v1 y i)) →
        (∑ i, chartSobolevENorm (ball zt r) k 2 (fun y => v y i - v1 y i)) ≤ ENNReal.ofReal η →
        (∀ y ∈ closure (ball zt (r/2)), (y 0, σ y, v0 y, v1 y) ∈ K3) →
        (∀ y ∈ ball zt r, (y 0, v0 y) ∈ ΩM) →
      ∀ g0 : PlaneCoord → Fin m' → ℝ, ContinuousOn g0 (ball zt (r/4)) →
        (∀ i, IsChartSobolev (ball zt (r/4)) k 2 (fun y => g0 y i)) →
      ∀ (ξ : PlaneCoord → T.E) (η0 η1 : PlaneCoord → (PlaneCoord →L[ℝ] T.E)),
        (∀ y ∈ ball zt (r/4), ξ (y + h) =
          T.fromCoords b (x0.map.outward true (y + h)) (M0 (y 0, v0 y) (g0 y))) →
      ∀ (C : FloerConnectionData (inpt c.path c.map c.small))
        (C1 : FloerConnectionData (inpt a.path a.map a.small)),
        FloerWeakEquation C .trajectory
          (floerTransportSection (g.toTrivialization.srcTransport ⟨c.includeData, hc⟩) ξ)
          (floerTransportForm (g.toTrivialization.tgtTransport ⟨c.includeData, hc⟩) η0) →
        FloerWeakEquation C1 .trajectory
          (floerTransportSection (g.toTrivialization.srcTransport ⟨a.includeData, ha⟩) ξ)
          (floerTransportForm (g.toTrivialization.tgtTransport ⟨a.includeData, ha⟩) η1) →
        (∀ i, IsChartSobolev (ball zt (r/8)) (k-1) 2 (fun y =>
          Dlog A (y 0) (x0.map.outward true (y + h))
            ((η0 (y + h) - η1 (y + h)) (planeDir dd)) i)) ∧
        (∑ i, chartSobolevENorm (ball zt (r/8)) (k-1) 2 (fun y =>
          Dlog A (y 0) (x0.map.outward true (y + h))
            ((η0 (y + h) - η1 (y + h)) (planeDir dd)) i)) ≤
          ENNReal.ofReal ε * ∑ i, chartSobolevENorm (ball zt (r/4)) k 2 (fun y => g0 y i) := by
  have hk6 : 6 ≤ k := a.small.1
  have hk4 : 4 ≤ k := by omega
  obtain ⟨m, hm⟩ : ∃ m, m = k - 1 := ⟨_, rfl⟩
  have hm4 : 4 ≤ m := by omega
  have hmk : m + 1 = k := by omega
  rw [← hm]
  have h4r : ball zt (r/4) ⊆ ball zt r := ball_subset_ball (by linarith)
  obtain ⟨η, hη, S, hS, hest⟩ := piece_res x0 g a A aa b e M0 ΩM hΩ hM dd σ hσ zt r hr K3 hK3
    hK3W R1 hR1 ε hε hm4 hmk
  refine ⟨η, hη, S, hS, fun c hc hcS hd h h0 hpt hJ v0 v1 v hv c0 c1 cv s0 s1 n0
    n1 sd nd hK3y hvM g0 cg sg ξ η0 η1 hξ C C1 hwc hwa => ?_⟩
  have sv : ∀ i, IsChartSobolev (ball zt r) k 2 (fun y => v y i) := by
    intro i
    have h1 := ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtPatch.sob_add
      isOpen_ball (s1 i) (sd i)
    have e1 : (fun y => v1 y i + (v y i - v1 y i)) = fun y => v y i := by
      funext y
      ring
    rwa [e1] at h1
  have C0 : ContDiffOn ℝ 2 v0 (ball zt r) := sob_contDiffOn hk4 isOpen_ball c0 s0
  have C1v : ContDiffOn ℝ 2 v1 (ball zt r) := sob_contDiffOn hk4 isOpen_ball c1 s1
  have Cv : ContDiffOn ℝ 2 v (ball zt r) := sob_contDiffOn hk4 isOpen_ball cv sv
  have Cg : ContDiffOn ℝ 2 g0 (ball zt (r/4)) := sob_contDiffOn hk4 isOpen_ball cg sg
  have hres := hest c hcS v0 v1 v c0 c1 cv s0 s1 n0 n1 sd nd hK3y g0 cg sg
  have hdaa : ∀ y, (a.map.outward true y, a.map.outward true y) ∈ g.transport.diagNbhd ∧
      IsUnit (g.transport.map (a.map.outward true y) (a.map.outward true y)) ∧
      IsUnit (g.transport.complexMap (a.path.J (y 1)) (a.path.J (y 1))
        (a.map.outward true y) (a.map.outward true y)) := fun y =>
    ⟨g.transport.diag_mem _, (hda y).1, (hda y).2⟩
  have hc1 := stage_eq x0 g a A aa b e M0 ΩM hΩ hM dd σ zt r hr c hc hd h h0
    (fun y hy => hpt y hy)
    (fun y hy => ⟨(hJ y hy).1, (hJ y hy).2.1, (hJ y hy).2.2.2.1, (hJ y hy).2.2.2.2⟩)
    v0 v1 v hv C0 C1v Cv s0 s1 sv hvM g0 Cg sg ξ η0 hξ C hwc
  have ha1 := stage_eq x0 g a A aa b e M0 ΩM hΩ hM dd σ zt r hr a ha hdaa h h0
    (fun y hy => ⟨(hpt y hy).1, (hpt y hy).2.1, (hpt y hy).2.2.1, (hpt y hy).2.2.2.1,
      (hpt y hy).2.2.1, (hpt y hy).2.2.2.1⟩)
    (fun y hy => ⟨(hJ y hy).1, (hJ y hy).2.1, (hJ y hy).2.1, (hJ y hy).2.2.1⟩)
    v0 v1 v1 (fun y hy => ⟨(hv y hy).1, (hv y hy).2.1, (hv y hy).2.1⟩) C0 C1v C1v s0 s1 s1 hvM
    g0 Cg sg ξ η1 hξ C1 hwa
  have esub : ∀ y, (η0 (y + h) - η1 (y + h)) (planeDir dd) =
      η0 (y + h) (planeDir dd) - η1 (y + h) (planeDir dd) := fun y =>
    ContinuousLinearMap.sub_apply _ _ _
  simp only [esub]
  exact transfer_sub isOpen_ball _ _ (fun y => Dlog A (y 0) (x0.map.outward true (y + h)))
    (fun y => (η0 (y + h)) (planeDir dd)) (fun y => (η1 (y + h)) (planeDir dd)) hc1 ha1
    hres.1 hres.2

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail
end
