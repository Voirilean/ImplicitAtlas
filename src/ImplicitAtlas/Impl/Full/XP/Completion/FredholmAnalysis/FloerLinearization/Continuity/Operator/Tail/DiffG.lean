import Mathlib
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail.Data

/-! The norm of the data built from one logarithm difference and its two derivatives. -/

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

/-- The data with vanishing time components, carrying a difference `w` and two derivative
blocks. -/
def gapB {n : ℕ} (w D0 D1 : PlaneCoord → Fin n → ℝ) (y : PlaneCoord) : Fin (bDim n) → ℝ :=
  packB ![0, 0] ![0, 0, w y, 0, 0, 0, 0, D0 y, D1 y]

theorem gap_bound {n m : ℕ} (zt : PlaneCoord) (r η : ℝ) (hη : 0 ≤ η)
    (w D0 D1 : PlaneCoord → Fin n → ℝ)
    (sw : ∀ i, IsChartSobolev (ball zt r) m 2 (fun y => w y i))
    (s0 : ∀ i, IsChartSobolev (ball zt r) m 2 (fun y => D0 y i))
    (s1 : ∀ i, IsChartSobolev (ball zt r) m 2 (fun y => D1 y i))
    (nw : (∑ i, chartSobolevENorm (ball zt r) m 2 (fun y => w y i)) ≤ ENNReal.ofReal (η/3))
    (n0 : (∑ i, chartSobolevENorm (ball zt r) m 2 (fun y => D0 y i)) ≤ ENNReal.ofReal (η/3))
    (n1 : (∑ i, chartSobolevENorm (ball zt r) m 2 (fun y => D1 y i)) ≤ ENNReal.ofReal (η/3)) :
    (∀ i, IsChartSobolev (ball zt r) m 2 (fun y => gapB w D0 D1 y i)) ∧
    (∑ i, chartSobolevENorm (ball zt r) m 2 (fun y => gapB w D0 D1 y i)) ≤ ENNReal.ofReal η := by
  have hbd : Bornology.IsBounded (ball zt r) := isBounded_ball
  have hzS : IsChartSobolev (ball zt r) m 2 (fun _ => (0 : ℝ)) :=
    sob_smooth isOpen_ball hbd contDiff_const
  have hz0 : chartSobolevENorm (ball zt r) m 2 (fun _ => (0 : ℝ)) = 0 :=
    ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Topo.enorm_zero _
  have hb : ∀ (j : Fin 9) (q : Fin n), IsChartSobolev (ball zt r) m 2
      (fun y => (![0, 0, w y, 0, 0, 0, 0, D0 y, D1 y] : Fin 9 → Fin n → ℝ) j q) := by
    intro j q
    fin_cases j
    exacts [hzS, hzS, sw q, hzS, hzS, hzS, hzS, s0 q, s1 q]
  have ht : ∀ j : Fin 2, IsChartSobolev (ball zt r) m 2
      (fun _ : PlaneCoord => (![0, 0] : Fin 2 → ℝ) j) := by
    intro j
    fin_cases j
    exacts [hzS, hzS]
  refine ⟨fun i => sob_packB (ball zt r) (fun _ => ![0, 0])
    (fun y => ![0, 0, w y, 0, 0, 0, 0, D0 y, D1 y]) ht hb i, ?_⟩
  have e := sum_packB (n := n) (m := m) (ball zt r) (fun _ => ![0, 0])
    (fun y => ![0, 0, w y, 0, 0, 0, 0, D0 y, D1 y])
  refine le_trans (le_of_eq e) ?_
  have B1 : (∑ j : Fin 2, chartSobolevENorm (ball zt r) m 2
      (fun _ : PlaneCoord => (![0, 0] : Fin 2 → ℝ) j)) = 0 := by
    have h0 : chartSobolevENorm (ball zt r) m 2
        (fun _ : PlaneCoord => (![0, 0] : Fin 2 → ℝ) 0) = 0 := hz0
    have h1 : chartSobolevENorm (ball zt r) m 2
        (fun _ : PlaneCoord => (![0, 0] : Fin 2 → ℝ) 1) = 0 := hz0
    rw [Fin.sum_univ_two, h0, h1, add_zero]
  have hz : (∑ i : Fin n, chartSobolevENorm (ball zt r) m 2
      (fun _ : PlaneCoord => (0 : Fin n → ℝ) i)) = 0 :=
    Finset.sum_eq_zero fun _ _ => hz0
  have B2 : (∑ j : Fin 9, ∑ i, chartSobolevENorm (ball zt r) m 2 (fun y =>
        (![0, 0, w y, 0, 0, 0, 0, D0 y, D1 y] : Fin 9 → Fin n → ℝ) j i)) =
      (∑ i, chartSobolevENorm (ball zt r) m 2 (fun y => w y i)) +
      (∑ i, chartSobolevENorm (ball zt r) m 2 (fun y => D0 y i)) +
      (∑ i, chartSobolevENorm (ball zt r) m 2 (fun y => D1 y i)) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
      Matrix.cons_val_succ, hz, zero_add, add_zero, add_assoc]
  rw [B1, B2, zero_add]
  refine (add_le_add (add_le_add nw n0) n1).trans (le_of_eq ?_)
  have h3 : 0 ≤ η / 3 := by linarith
  rw [← ENNReal.ofReal_add h3 h3, ← ENNReal.ofReal_add (by linarith) h3]
  congr 1
  ring

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail
end
