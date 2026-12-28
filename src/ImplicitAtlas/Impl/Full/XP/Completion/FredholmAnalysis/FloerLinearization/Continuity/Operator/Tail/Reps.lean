import Mathlib
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail.Local
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtTail.Jets

/-! Classical derivatives of continuous Sobolev functions, translation of Sobolev membership,
and composition with a smooth function. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxSynthPendingDepth 3

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail

open MeasureTheory Set Filter Metric ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Bridge (weak_congr)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization
  (extClassical_weak)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Representative
  (representativeEmbedding)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtTail
  (jet_shift)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.CoreEst
  (deriv_le)
open scoped ContDiff Topology ENNReal

theorem two_exp2 : IsSobolevExponent (2 : ℝ≥0∞) := ⟨by norm_num, by norm_num⟩

/-- A continuous function of class `W^{k,2}`, `k ≥ 4`, is `C^2`. -/
theorem sob_contDiffOn {n k : ℕ} (hk : 4 ≤ k) {O : Set PlaneCoord} (hO : IsOpen O)
    {v : PlaneCoord → Fin n → ℝ} (hc : ContinuousOn v O)
    (hv : ∀ i, IsChartSobolev O k 2 (fun y => v y i)) : ContDiffOn ℝ 2 v O := by
  refine contDiffOn_pi.2 fun i => ?_
  have hpc : ChartSobolevPointwiseCondition k 2 (2 : ℝ≥0∞) := by
    unfold ChartSobolevPointwiseCondition
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    have : (4 : ℝ) ≤ k := by exact_mod_cast hk
    rw [h2]
    push_cast
    linarith
  obtain ⟨R, hR, hRae⟩ := representativeEmbedding O hO k 2 2 two_exp2 hpc _ (hv i)
  exact hR.congr (Measure.eqOn_open_of_ae_eq hRae hO
    ((continuous_apply i).comp_continuousOn hc) hR.continuousOn)

/-- The classical derivative of a `C^1` function is its weak derivative. -/
theorem weak_fderiv {n : ℕ} {O : Set PlaneCoord} (hO : IsOpen O) {v : PlaneCoord → Fin n → ℝ}
    (hv : ContDiffOn ℝ 1 v O) (d : Fin 2) (i : Fin n) :
    chartWeakDeriv O (planeDir d) (fun y => v y i) (fun y => fderiv ℝ v y (planeDir d) i) := by
  have hvi : ContDiffOn ℝ 1 (fun y => v y i) O := contDiffOn_pi.1 hv i
  have h := extClassical_weak (v := planeDir d) hO hvi
  refine weak_congr hO h (Filter.EventuallyEq.refl _ _) ?_
  filter_upwards [ae_restrict_mem hO.measurableSet] with y hy
  have hd : DifferentiableAt ℝ v y := (hv.contDiffAt (hO.mem_nhds hy)).differentiableAt le_rfl
  have hp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt.comp y
    hd.hasFDerivAt
  show fderiv ℝ (fun y => v y i) y (planeDir d) = fderiv ℝ v y (planeDir d) i
  have e : (fun y => v y i) =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) ∘ v := rfl
  rw [e, hp.fderiv]
  rfl

/-- The classical derivative of a `W^{m+1}` function lies in `W^m`. -/
theorem sob_fderiv {n m : ℕ} (hm : 3 ≤ m) {O : Set PlaneCoord} (hO : IsOpen O)
    {v : PlaneCoord → Fin n → ℝ} (hc : ContinuousOn v O)
    (hv : ∀ i, IsChartSobolev O (m + 1) 2 (fun y => v y i)) (d : Fin 2) (i : Fin n) :
    IsChartSobolev O m 2 (fun y => fderiv ℝ v y (planeDir d) i) ∧
      chartSobolevENorm O m 2 (fun y => fderiv ℝ v y (planeDir d) i) ≤
        chartSobolevENorm O (m + 1) 2 (fun y => v y i) :=
  deriv_le hO (hv i) d (weak_fderiv hO ((sob_contDiffOn (by omega) hO hc hv).of_le
    (by norm_num)) d i)

/-- Sobolev membership is invariant under translations. -/
theorem sob_shift {O : Set PlaneCoord} (hO : IsOpen O) (h : PlaneCoord) {m : ℕ}
    {f : PlaneCoord → ℝ} (hf : IsChartSobolev O m 2 f) :
    IsChartSobolev ((fun y => y + h) ⁻¹' O) m 2 (fun y => f (y + h)) := by
  obtain ⟨G, hG⟩ := hf
  have hV : IsOpen ((fun y : PlaneCoord => y + h) ⁻¹' O) :=
    hO.preimage (continuous_id.add continuous_const)
  have hj := jet_shift (c := h) hO hV Subset.rfl (p := f) (J := G) (m := m)
    (fun ab hab => (hG ab hab).1)
  refine ⟨fun ab y => G ab (y + h), fun ab hab => ⟨hj ab hab, ?_⟩⟩
  have hmp : MeasurePreserving (fun y : PlaneCoord => y + h)
      (volume.restrict ((fun y => y + h) ⁻¹' O)) (volume.restrict O) :=
    (measurePreserving_add_right volume h).restrict_preimage hO.measurableSet
  exact (hG ab hab).2.comp_measurePreserving hmp

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail
end
