import Mathlib
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail.DiffP
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail.StageEq

/-! Smallness of the difference of two data in terms of the difference of the logarithms. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail

open MeasureTheory Set Filter Metric ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtTail
  (sob_smooth)
open scoped Manifold ContDiff Topology ENNReal

/-- **Smallness of the difference of the data.** -/
theorem diff_data {n k m : ℕ} (hm : 3 ≤ m) (hmk : m + 1 = k) (σ : PlaneCoord → ℝ)
    (zt : PlaneCoord) (r : ℝ) (η : ℝ) (hη : 0 ≤ η)
    (v0 v1 v : PlaneCoord → Fin n → ℝ) (c1 : ContinuousOn v1 (ball zt r))
    (cv : ContinuousOn v (ball zt r)) (C1v : ContDiffOn ℝ 2 v1 (ball zt r))
    (Cv : ContDiffOn ℝ 2 v (ball zt r))
    (sd : ∀ i, IsChartSobolev (ball zt r) k 2 (fun y => v y i - v1 y i))
    (nd : (∑ i, chartSobolevENorm (ball zt r) k 2 (fun y => v y i - v1 y i)) ≤
      ENNReal.ofReal (η/3)) :
    (∀ i, IsChartSobolev (ball zt r) m 2
      (fun y => dataB σ v0 v1 v y i - dataB σ v0 v1 v1 y i)) ∧
    (∑ i, chartSobolevENorm (ball zt r) m 2
      (fun y => dataB σ v0 v1 v y i - dataB σ v0 v1 v1 y i)) ≤ ENNReal.ofReal η := by
  obtain ⟨w, hwdef⟩ : ∃ w : PlaneCoord → Fin n → ℝ, w = fun y => v y - v1 y := ⟨_, rfl⟩
  have cw : ContinuousOn w (ball zt r) := hwdef ▸ cv.sub c1
  have sw : ∀ i, IsChartSobolev (ball zt r) k 2 (fun y => w y i) := by
    intro i
    rw [hwdef]
    exact sd i
  have nw : (∑ i, chartSobolevENorm (ball zt r) k 2 (fun y => w y i)) ≤
      ENNReal.ofReal (η / 3) := by
    rw [hwdef]
    exact nd
  obtain ⟨aw, dw, -⟩ := vblk hm hmk isOpen_ball cw sw
  have hgap := gap_bound (m := m) zt r η hη w (fun y => fderiv ℝ w y (planeDir 0))
    (fun y => fderiv ℝ w y (planeDir 1)) (fun i => (aw i).1) (fun i => (dw 0 i).1)
    (fun i => (dw 1 i).1) ((Finset.sum_le_sum fun i _ => (aw i).2).trans nw)
    ((Finset.sum_le_sum fun i _ => (dw 0 i).2).trans nw)
    ((Finset.sum_le_sum fun i _ => (dw 1 i).2).trans nw)
  have hfG : ∀ y ∈ ball zt r, ∀ i,
      gapB w (fun y => fderiv ℝ w y (planeDir 0)) (fun y => fderiv ℝ w y (planeDir 1)) y i =
        dataB σ v0 v1 v y i - dataB σ v0 v1 v1 y i := by
    intro y hy i
    have hd1 : DifferentiableAt ℝ v y :=
      (Cv.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by norm_num)
    have hd2 : DifferentiableAt ℝ v1 y :=
      (C1v.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by norm_num)
    have h1 : fderiv ℝ w y = fderiv ℝ v y - fderiv ℝ v1 y := by
      rw [hwdef]
      exact fderiv_sub hd1 hd2
    refine gap_eq σ v0 v1 v w y _ _ (by rw [hwdef]) ?_ ?_ i
    · show fderiv ℝ w y (planeDir 0) = _
      rw [h1]
      rfl
    · show fderiv ℝ w y (planeDir 1) = _
      rw [h1]
      rfl
  refine ⟨fun i => sob_congr isOpen_ball (fun y hy => hfG y hy i) (hgap.1 i), ?_⟩
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) hgap.2
  refine ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Topo.enorm_congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_ball (x := zt) (ε := r))] with y hy
  exact (hfG y hy i).symm

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail
end
