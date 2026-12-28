import Mathlib
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail.NearPiece

/-! Invariance of the chart norm under translating a window along the end and reflecting it. -/

noncomputable section

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail

open MeasureTheory Set Filter Metric ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtTail
  (refl_iso refl_sob jet_shift)
open scoped ENNReal

theorem enorm_shift {O : Set PlaneCoord} (hO : IsOpen O) (h : PlaneCoord) (m : ℕ)
    (f : PlaneCoord → ℝ) :
    chartSobolevENorm ((fun y => y + h) ⁻¹' O) m 2 (fun y => f (y + h)) ≤
      chartSobolevENorm O m 2 f := by
  have hV : IsOpen ((fun y : PlaneCoord => y + h) ⁻¹' O) :=
    hO.preimage (continuous_id.add continuous_const)
  unfold chartSobolevENorm chartSobolevNormPow
  refine ENNReal.rpow_le_rpow (le_iInf₂ fun G hG => ?_) (by positivity)
  have hj := jet_shift (c := h) hO hV Subset.rfl (p := f) (J := G) (m := m)
    (fun ab hab => (hG ab hab).1)
  have hmp : MeasurePreserving (fun y : PlaneCoord => y + h)
      (volume.restrict ((fun y => y + h) ⁻¹' O)) (volume.restrict O) :=
    (measurePreserving_add_right volume h).restrict_preimage hO.measurableSet
  refine iInf₂_le_of_le (fun ab y => G ab (y + h))
    (fun ab hab => ⟨hj ab hab, (hG ab hab).2.comp_measurePreserving hmp⟩) (le_of_eq ?_)
  unfold chartJetNormPow
  refine Finset.sum_congr rfl fun ab _ => ?_
  exact hmp.lintegral_comp_emb (MeasurableEquiv.addRight h).measurableEmbedding
    (fun x => (‖G ab x‖₊ : ℝ≥0∞) ^ (2 : ℝ≥0∞).toReal)

theorem refl_add (b : Bool) (x y : PlaneCoord) :
    reflectAt b (x + y) = reflectAt b x + reflectAt b y := by
  obtain ⟨E, hE⟩ := refl_iso b
  rw [hE, hE, hE, map_add]

theorem preimage_add_ball (c e : PlaneCoord) (s : ℝ) :
    (fun y : PlaneCoord => y + e) ⁻¹' ball (c + e) s = ball c s := by
  ext y
  simp [mem_ball, dist_add_right]

/-- From a window on the end to the reflected window at the base position. -/
theorem win_fwd (b : Bool) (c e : PlaneCoord) (s : ℝ) {m : ℕ} {f : PlaneCoord → ℝ}
    (hf : IsChartSobolev (ball (c + e) s) m 2 f) :
    IsChartSobolev (ball (reflectAt b c) s) m 2 (fun y => f (reflectAt b y + e)) ∧
      chartSobolevENorm (ball (reflectAt b c) s) m 2 (fun y => f (reflectAt b y + e)) ≤
        chartSobolevENorm (ball (c + e) s) m 2 f := by
  have h1 := sob_shift isOpen_ball e hf
  have h2 := enorm_shift (isOpen_ball (x := c + e) (ε := s)) e m f
  rw [preimage_add_ball] at h1 h2
  have h3 := refl_sob b (V := ball c s) (W := ball (reflectAt b c) s) isOpen_ball isOpen_ball
    (fun y hy => refl_mem_ball b hy) h1
  exact ⟨h3.1, h3.2.trans h2⟩

/-- From the reflected window at the base position back to the window on the end. -/
theorem win_bwd (b : Bool) (c e : PlaneCoord) (s : ℝ) {m : ℕ} {f : PlaneCoord → ℝ}
    (hf : IsChartSobolev (ball (reflectAt b c) s) m 2 (fun y => f (reflectAt b y + e))) :
    IsChartSobolev (ball (c + e) s) m 2 f ∧
      chartSobolevENorm (ball (c + e) s) m 2 f ≤
        chartSobolevENorm (ball (reflectAt b c) s) m 2 (fun y => f (reflectAt b y + e)) := by
  have h1 := refl_sob b (V := ball (reflectAt b c) s) (W := ball c s) isOpen_ball isOpen_ball
    (fun y hy => refl_mem_ball' b hy) hf
  simp only [refl_refl] at h1
  have h2 := sob_shift isOpen_ball (-e) h1.1
  have h3 := enorm_shift (isOpen_ball (x := c) (ε := s)) (-e) m (fun y => f (y + e))
  have e1 : (fun y : PlaneCoord => y + -e) ⁻¹' ball c s = ball (c + e) s := by
    have h := preimage_add_ball (c + e) (-e) s
    rwa [add_neg_cancel_right] at h
  have e2 : (fun y : PlaneCoord => f (y + -e + e)) = f := by
    funext y
    rw [neg_add_cancel_right]
  beta_reduce at h2 h3
  rw [e1, e2] at h2 h3
  exact ⟨h2, h3.trans h1.2⟩

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail
end
