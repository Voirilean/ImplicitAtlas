import Mathlib
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail.StageEq

/-! The compact set of values of the reference data of one window, and the smallness of the
difference of two data in terms of the difference of the logarithms. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail

open MeasureTheory Set Filter Metric ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtTail
  (sob_smooth)
open scoped Manifold ContDiff Topology ENNReal

theorem relC_ball (zt : PlaneCoord) {c c' : ℝ} (h : c < c') :
    IsChartRelCompact (ball zt c) (ball zt c') := by
  have h1 : closure (ball zt c) ⊆ closedBall zt c := closure_ball_subset_closedBall
  exact ⟨(isCompact_closedBall _ _).of_isClosed_subset isClosed_closure h1,
    h1.trans (closedBall_subset_ball h)⟩

/-- A data point built from a base point and four derivative blocks. -/
def refB {n : ℕ} (w : ℝ × ℝ × (Fin n → ℝ) × (Fin n → ℝ)) (D : Fin 4 → Fin n → ℝ) :
    Fin (bDim n) → ℝ :=
  packB ![w.1, w.2.1] ![w.2.2.1, w.2.2.2, w.2.2.2, D 0, D 1, D 2, D 3, D 2, D 3]

theorem continuous_refB {n : ℕ} : Continuous fun z :
    (ℝ × ℝ × (Fin n → ℝ) × (Fin n → ℝ)) × (Fin 4 → Fin n → ℝ) => refB z.1 z.2 := by
  have c1 : ContinuousOn (fun z : (ℝ × ℝ × (Fin n → ℝ) × (Fin n → ℝ)) ×
      (Fin 4 → Fin n → ℝ) => z.1.1) univ := (continuous_fst.comp continuous_fst).continuousOn
  have c2 : ContinuousOn (fun z : (ℝ × ℝ × (Fin n → ℝ) × (Fin n → ℝ)) ×
      (Fin 4 → Fin n → ℝ) => z.1.2.1) univ :=
    (continuous_fst.comp (continuous_snd.comp continuous_fst)).continuousOn
  have c3 : ContinuousOn (fun z : (ℝ × ℝ × (Fin n → ℝ) × (Fin n → ℝ)) ×
      (Fin 4 → Fin n → ℝ) => z.1.2.2.1) univ :=
    (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))).continuousOn
  have c4 : ContinuousOn (fun z : (ℝ × ℝ × (Fin n → ℝ) × (Fin n → ℝ)) ×
      (Fin 4 → Fin n → ℝ) => z.1.2.2.2) univ :=
    (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))).continuousOn
  have cD : ∀ j : Fin 4, ContinuousOn (fun z : (ℝ × ℝ × (Fin n → ℝ) × (Fin n → ℝ)) ×
      (Fin 4 → Fin n → ℝ) => z.2 j) univ := fun j =>
    ((continuous_apply j).comp continuous_snd).continuousOn
  unfold refB
  refine continuous_iff_continuousOn_univ.2 (contOn_packB ?_ ?_)
  · exact contOn_cons c1 (contOn_cons c2 continuousOn_const)
  · exact contOn_cons c3 (contOn_cons c4 (contOn_cons c4 (contOn_cons (cD 0) (contOn_cons (cD 1)
      (contOn_cons (cD 2) (contOn_cons (cD 3) (contOn_cons (cD 2) (contOn_cons (cD 3)
        continuousOn_const))))))))

/-- **The compact set of values of the reference data.** -/
theorem ref_compact {n k m : ℕ} (hm : 4 ≤ m) (hmk : m + 1 = k) (σ : PlaneCoord → ℝ)
    (zt : PlaneCoord) (r : ℝ) (hr : 0 < r)
    (K3 : Set (ℝ × ℝ × (Fin n → ℝ) × (Fin n → ℝ))) (hK3 : IsCompact K3)
    (W : Set (Fin (bDim n) → ℝ)) (hW : ∀ w ∈ K3, ∀ D : Fin 4 → Fin n → ℝ, refB w D ∈ W)
    (R1 : ℝ≥0∞) (hR1 : R1 ≠ ⊤) :
    ∃ KF0 : Set (Fin (bDim n) → ℝ), IsCompact KF0 ∧ KF0 ⊆ W ∧
      ∀ v0 v1 : PlaneCoord → Fin n → ℝ, ContinuousOn v0 (ball zt r) →
        ContinuousOn v1 (ball zt r) →
        (∀ i, IsChartSobolev (ball zt r) k 2 (fun y => v0 y i)) →
        (∀ i, IsChartSobolev (ball zt r) k 2 (fun y => v1 y i)) →
        (∑ i, chartSobolevENorm (ball zt r) k 2 (fun y => v0 y i)) ≤ R1 →
        (∑ i, chartSobolevENorm (ball zt r) k 2 (fun y => v1 y i)) ≤ R1 →
        (∀ y ∈ closure (ball zt (r/2)), (y 0, σ y, v0 y, v1 y) ∈ K3) →
        ∀ y ∈ closure (ball zt (r/2)), dataB σ v0 v1 v1 y ∈ KF0 := by
  obtain ⟨Ce, hCe, hemb⟩ :=
    ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Topo.embed
      (U := ball zt r) (V := ball zt (3*r/4)) isOpen_ball isOpen_ball
      (relC_ball zt (by linarith)) hm
  obtain ⟨Mv, hMv⟩ : ∃ Mv : ℝ, Mv = Ce * R1.toReal := ⟨_, rfl⟩
  have hMv0 : 0 ≤ Mv := hMv ▸ mul_nonneg hCe.le ENNReal.toReal_nonneg
  refine ⟨(fun z => refB z.1 z.2) '' (K3 ×ˢ closedBall 0 Mv),
    (hK3.prod (isCompact_closedBall _ _)).image continuous_refB, ?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact hW w.1 hw.1 w.2
  · intro v0 v1 c0 c1 s0 s1 n0 n1 hK y hy
    have hy34 : y ∈ ball zt (3*r/4) :=
      closedBall_subset_ball (by linarith) (closure_ball_subset_closedBall hy)
    have hbound : ∀ (u : PlaneCoord → Fin n → ℝ), ContinuousOn u (ball zt r) →
        (∀ i, IsChartSobolev (ball zt r) k 2 (fun y => u y i)) →
        (∑ i, chartSobolevENorm (ball zt r) k 2 (fun y => u y i)) ≤ R1 →
        ∀ (j : Fin 2) (i : Fin n), ‖fderiv ℝ u y (planeDir j) i‖ ≤ Mv := by
      intro u cu su nu j i
      obtain ⟨-, du, eu⟩ := vblk (by omega : 3 ≤ m) hmk isOpen_ball cu su
      have h1 := hemb (fun y => fderiv ℝ u y (planeDir j) i)
        (continuousOn_pi.1 (eu j) i) R1.toReal ENNReal.toReal_nonneg (by
          rw [ENNReal.ofReal_toReal hR1]
          exact (du j i).2.trans ((Finset.single_le_sum
            (f := fun i => chartSobolevENorm (ball zt r) k 2 (fun y => u y i))
            (fun _ _ => zero_le _) (Finset.mem_univ i)).trans nu)) y hy34
      rw [Real.norm_eq_abs, hMv]
      exact h1
    obtain ⟨D, hD⟩ : ∃ D : Fin 4 → Fin n → ℝ, D = ![fderiv ℝ v0 y (planeDir 0),
      fderiv ℝ v0 y (planeDir 1), fderiv ℝ v1 y (planeDir 0), fderiv ℝ v1 y (planeDir 1)] :=
      ⟨_, rfl⟩
    refine ⟨((y 0, σ y, v0 y, v1 y), D), ⟨hK y hy, ?_⟩, ?_⟩
    · rw [mem_closedBall, dist_zero_right]
      refine (pi_norm_le_iff_of_nonneg hMv0).2 fun j => (pi_norm_le_iff_of_nonneg hMv0).2 fun i => ?_
      rw [hD]
      fin_cases j
      · exact hbound v0 c0 s0 n0 0 i
      · exact hbound v0 c0 s0 n0 1 i
      · exact hbound v1 c1 s1 n1 0 i
      · exact hbound v1 c1 s1 n1 1 i
    · unfold refB dataB
      refine congrArg₂ packB rfl (funext fun j => ?_)
      subst hD
      fin_cases j <;> rfl

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail
end
