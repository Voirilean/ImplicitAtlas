import Mathlib
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail.DiffG

/-! Pointwise identity of the difference of two data. -/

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

theorem gap_eq {n : ℕ} (σ : PlaneCoord → ℝ) (v0 v1 v w : PlaneCoord → Fin n → ℝ) (y : PlaneCoord)
    (D0 D1 : PlaneCoord → Fin n → ℝ) (hw : w y = v y - v1 y)
    (h0 : D0 y = fderiv ℝ v y (planeDir 0) - fderiv ℝ v1 y (planeDir 0))
    (h1 : D1 y = fderiv ℝ v y (planeDir 1) - fderiv ℝ v1 y (planeDir 1)) (i : Fin (bDim n)) :
    gapB w D0 D1 y i = dataB σ v0 v1 v y i - dataB σ v0 v1 v1 y i := by
  have key : ∀ j : Fin 9, (![0, 0, w y, 0, 0, 0, 0, D0 y, D1 y] : Fin 9 → Fin n → ℝ) j =
      blkB v0 v1 v y j - blkB v0 v1 v1 y j := by
    intro j
    unfold blkB
    fin_cases j
    · exact (sub_self (v0 y)).symm
    · exact (sub_self (v1 y)).symm
    · exact hw
    · exact (sub_self (fderiv ℝ v0 y (planeDir 0))).symm
    · exact (sub_self (fderiv ℝ v0 y (planeDir 1))).symm
    · exact (sub_self (fderiv ℝ v1 y (planeDir 0))).symm
    · exact (sub_self (fderiv ℝ v1 y (planeDir 1))).symm
    · exact h0
    · exact h1
  obtain ⟨s, rfl⟩ := (bIx n).surjective i
  unfold gapB dataB packB
  simp only [Equiv.symm_apply_apply]
  rcases s with j | ⟨j, q⟩
  · simp only [Sum.elim_inl]
    have h00 : ∀ j : Fin 2, (![0, 0] : Fin 2 → ℝ) j = 0 := by
      intro j
      fin_cases j <;> rfl
    rw [h00, sub_self]
  · simp only [Sum.elim_inr]
    exact congrFun (key j) q

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail
end
