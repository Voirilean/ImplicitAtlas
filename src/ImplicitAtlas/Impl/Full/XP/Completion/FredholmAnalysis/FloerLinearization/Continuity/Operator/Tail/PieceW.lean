import Mathlib
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail.PieceRef

/-! The reference values of one window lie in the domain of the composite coefficient. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000
set_option profiler true
set_option profiler.threshold 2000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail

open MeasureTheory Set Filter Metric ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.CoreEst
  (inpt)
open scoped Manifold ContDiff Topology ENNReal

theorem mem_of_blocks {n : ℕ} (S : Set (Fin (bDim n) → ℝ))
    (hS : ∀ F F' : Fin (bDim n) → ℝ, (∀ j, bT j F = bT j F') → bV 0 F = bV 0 F' →
      bV 1 F = bV 1 F' → bV 2 F = bV 2 F' → F' ∈ S → F ∈ S)
    (w : ℝ × ℝ × (Fin n → ℝ) × (Fin n → ℝ)) (D : Fin 4 → Fin n → ℝ)
    (h : packB ![w.1, w.2.1] ![w.2.2.1, w.2.2.2, w.2.2.2, 0, 0, 0, 0, 0, 0] ∈ S) :
    refB w D ∈ S := by
  refine hS _ _ (fun j => ?_) ?_ ?_ ?_ h
  · unfold refB
    rw [bT_packB, bT_packB]
  · unfold refB
    rw [bV_packB, bV_packB]
    simp only [Matrix.cons_val_zero]
  · unfold refB
    rw [bV_packB, bV_packB]
    simp only [Matrix.cons_val_one, Matrix.head_cons]
  · unfold refB
    rw [bV_packB, bV_packB]
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]

theorem refB_mem_WT {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    (R : FloerRealTransport T) (P₀ P₁ : FloerCylinderPath T p q) (u₁ : FloerCylinderMap T p q)
    (h₁ : P₁.admissible k δ) (aa b : T.M) {d : ℕ} (e : T.E ≃L[ℝ] (Fin d → ℝ))
    {o : FloerEnd T} (A : FloerTube o) (ΩM : Set (ℝ × (Fin A.n → ℝ)))
    (K3 : Set (ℝ × ℝ × (Fin A.n → ℝ) × (Fin A.n → ℝ)))
    (hK3W : ∀ w ∈ K3, packB ![w.1, w.2.1] ![w.2.2.1, w.2.2.2, w.2.2.2, 0, 0, 0, 0, 0, 0] ∈
      WT R P₀ P₁ u₁ h₁ aa b e A ΩM) :
    ∀ w ∈ K3, ∀ D : Fin 4 → Fin A.n → ℝ, refB w D ∈ WT R P₀ P₁ u₁ h₁ aa b e A ΩM :=
  fun w hw D => mem_of_blocks _
    (fun F F' hT h0 h1 h2 h => (WT_congr R P₀ P₁ u₁ h₁ aa b e A ΩM F F' hT h0 h1 h2).2 h)
    w D (hK3W w hw)

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail
end
