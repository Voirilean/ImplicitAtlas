import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Compact.Setup
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Topology.Basic

/-!
The bookkeeping of the assembly: jets of nearly minimal weighted norm, their differences, the
linearity and periodicity of the tube coordinates of a section, and the passage from the estimate
of the tail with a remainder to the convergence of its norm.
-/

noncomputable section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Compact

open MeasureTheory Set Filter Metric ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
  (WeightedL2 isOpen_endStrip)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Topo (word_sub)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.RegularityTail
  (ae_reflect)
open scoped ContDiff Topology Manifold ENNReal

theorem weighted_of_jet {n k : ℕ} {δ N : ℝ} {f : PlaneCoord → Fin n → ℝ}
    {G : Fin n → ℕ × ℕ → PlaneCoord → ℝ} (hG : FloerTailJet k N f G)
    (hfin : floerTailJetPow k δ N G ≠ ⊤) :
    ∀ i, ∀ ab ∈ chartMultiIndices k,
      chartWeakDerivMulti (endStrip N) ab (fun y => f y i) (G i ab) ∧ WeightedL2 δ N (G i ab) := by
  intro i ab hab
  refine ⟨(hG i ab hab).1, (hG i ab hab).2.1, (hG i ab hab).2.2,
    lt_of_le_of_lt ?_ hfin.lt_top⟩
  unfold floerTailJetPow
  refine le_trans ?_ (Finset.single_le_sum (fun j _ => zero_le _) (Finset.mem_univ i))
  exact Finset.single_le_sum (f := fun ab => ∫⁻ y in endPeriod N,
    ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1))) (fun _ _ => zero_le _) hab

/-- A jet whose weighted square norm is close to the infimum. -/
theorem exists_jet_of_norm {n k : ℕ} {δ N R : ℝ} {f : PlaneCoord → Fin n → ℝ}
    (h : IsFloerTail k δ N f) (hR : floerTailNorm k δ N f ≤ R) :
    ∃ G, FloerTailJet k N f G ∧ floerTailJetPow k δ N G ≤ ENNReal.ofReal (R ^ 2) + 1 := by
  have hR0 : 0 ≤ R := le_trans ENNReal.toReal_nonneg hR
  obtain ⟨G0, hG0, hfin0⟩ := h
  obtain ⟨I, hI⟩ : ∃ I : ℝ≥0∞, (⨅ (G : Fin n → ℕ × ℕ → PlaneCoord → ℝ)
      (_ : FloerTailJet k N f G), floerTailJetPow k δ N G) = I := ⟨_, rfl⟩
  have hIfin : I ≠ ⊤ := by
    rw [← hI]
    exact (lt_of_le_of_lt (iInf₂_le G0 hG0) hfin0).ne
  have h1 : (I ^ (1 / 2 : ℝ)).toReal ≤ R := by
    rw [← hI]
    exact hR
  have h2 : I ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal R := by
    rw [← ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hIfin)]
    exact ENNReal.ofReal_le_ofReal h1
  have h3 : I ≤ ENNReal.ofReal (R ^ 2) := by
    have h4 := pow_le_pow_left' h2 2
    rw [← ENNReal.ofReal_pow hR0, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul] at h4
    norm_num at h4
    exact h4
  have h5 : (⨅ (G : Fin n → ℕ × ℕ → PlaneCoord → ℝ)
      (_ : FloerTailJet k N f G), floerTailJetPow k δ N G) < I + 1 := by
    rw [hI]
    exact ENNReal.lt_add_right hIfin one_ne_zero
  obtain ⟨G, hG⟩ := iInf_lt_iff.1 h5
  obtain ⟨hj, hlt⟩ := iInf_lt_iff.1 hG
  exact ⟨G, hj, hlt.le.trans (add_le_add_right h3 1)⟩

theorem floerTailNorm_le_jet {n k : ℕ} {δ N : ℝ} {f : PlaneCoord → Fin n → ℝ}
    {G : Fin n → ℕ × ℕ → PlaneCoord → ℝ} (hG : FloerTailJet k N f G) {B : ℝ} (hB : 0 ≤ B)
    (hle : floerTailJetPow k δ N G ≤ ENNReal.ofReal B) :
    floerTailNorm k δ N f ^ 2 ≤ B := by
  have h1 : (⨅ (G : Fin n → ℕ × ℕ → PlaneCoord → ℝ) (_ : FloerTailJet k N f G),
      floerTailJetPow k δ N G) ≤ ENNReal.ofReal B := (iInf₂_le G hG).trans hle
  have h2 := ENNReal.rpow_le_rpow h1 (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  have h3 := ENNReal.toReal_mono
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top) h2
  rw [← ENNReal.toReal_rpow (ENNReal.ofReal B), ENNReal.toReal_ofReal hB,
    ← Real.sqrt_eq_rpow] at h3
  have h4 : floerTailNorm k δ N f ≤ Real.sqrt B := h3
  calc floerTailNorm k δ N f ^ 2 ≤ Real.sqrt B ^ 2 :=
        pow_le_pow_left₀ ENNReal.toReal_nonneg h4 2
    _ = B := Real.sq_sqrt hB

theorem floerTailNorm_nonneg' {n k : ℕ} {δ N : ℝ} (f : PlaneCoord → Fin n → ℝ) :
    0 ≤ floerTailNorm k δ N f := ENNReal.toReal_nonneg

/-- The jets of a difference. -/
theorem jet_diff {n k : ℕ} {δ N : ℝ} {f g : PlaneCoord → Fin n → ℝ}
    {F G : Fin n → ℕ × ℕ → PlaneCoord → ℝ}
    (hF : ∀ i, ∀ ab ∈ chartMultiIndices k,
      chartWeakDerivMulti (endStrip N) ab (fun y => f y i) (F i ab) ∧ WeightedL2 δ N (F i ab))
    (hG : ∀ i, ∀ ab ∈ chartMultiIndices k,
      chartWeakDerivMulti (endStrip N) ab (fun y => g y i) (G i ab) ∧ WeightedL2 δ N (G i ab)) :
    (∀ i, ∀ ab ∈ chartMultiIndices k,
      chartWeakDerivMulti (endStrip N) ab (fun y => (f y - g y) i)
          (fun y => F i ab y - G i ab y) ∧
        WeightedL2 δ N (fun y => F i ab y - G i ab y)) ∧
      floerTailJetPow k δ N (fun i ab y => F i ab y - G i ab y) ≤
        2 * floerTailJetPow k δ N F + 2 * floerTailJetPow k δ N G := by
  have hm : ∀ (i : Fin n) (ab : ℕ × ℕ), ab ∈ chartMultiIndices k →
      ∫⁻ y in endPeriod N, ENNReal.ofReal ((F i ab y - G i ab y) ^ 2 * Real.exp (2 * δ * y 1)) ≤
        2 * (∫⁻ y in endPeriod N, ENNReal.ofReal ((F i ab y) ^ 2 * Real.exp (2 * δ * y 1))) +
          2 * ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1)) := by
    intro i ab hab
    have hsub : endPeriod N ⊆ endStrip N ∪ {y : PlaneCoord | y 1 = N} := by
      intro y hy
      rcases hy.2.2.eq_or_lt with h | h
      · exact Or.inr h.symm
      · exact Or.inl h
    have hres : volume.restrict (endPeriod N) ≪ volume.restrict (endStrip N) := by
      refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
      rw [Measure.restrict_apply hs] at h0 ⊢
      refine measure_mono_null (show s ∩ endPeriod N ⊆
        (s ∩ endStrip N) ∪ {y : PlaneCoord | y 1 = N} from fun y hy => ?_)
        (measure_union_null h0
          (ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.level_null N))
      rcases hsub hy.2 with h | h
      · exact Or.inl ⟨hy.1, h⟩
      · exact Or.inr h
    have hw : AEMeasurable (fun y : PlaneCoord => Real.exp (2 * δ * y 1))
        (volume.restrict (endPeriod N)) := by
      have h1 : Continuous fun y : PlaneCoord => y 1 :=
        (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
      exact (Real.continuous_exp.comp (continuous_const.mul h1)).aemeasurable
    have hFm : AEMeasurable (fun y => ENNReal.ofReal ((F i ab y) ^ 2 * Real.exp (2 * δ * y 1)))
        (volume.restrict (endPeriod N)) :=
      ((((hF i ab hab).2.2.1.mono_ac hres).aemeasurable.pow_const 2).mul hw).ennreal_ofReal
    rw [← lintegral_const_mul' _ _ (by norm_num), ← lintegral_const_mul' _ _ (by norm_num),
      ← lintegral_add_left' (hFm.const_mul 2)]
    refine lintegral_mono fun y => ?_
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    rw [h2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : (F i ab y - G i ab y) ^ 2 ≤ 2 * (F i ab y) ^ 2 + 2 * (G i ab y) ^ 2 := by
      nlinarith [sq_nonneg (F i ab y + G i ab y)]
    have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (2 * δ * y 1)).le
    linarith
  have hpow : floerTailJetPow k δ N (fun i ab y => F i ab y - G i ab y) ≤
      2 * floerTailJetPow k δ N F + 2 * floerTailJetPow k δ N G := by
    unfold floerTailJetPow
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun ab hab => hm i ab hab
  refine ⟨fun i ab hab => ⟨?_, ?_, ?_, ?_⟩, hpow⟩
  · have h := word_sub (isOpen_endStrip N) (chartDirectionWord ab) _ _ _ _ (hF i ab hab).1
      (hG i ab hab).1
    exact h
  · intro y
    show F i ab (y + planeDir 0) - G i ab (y + planeDir 0) = F i ab y - G i ab y
    rw [(hF i ab hab).2.1 y, (hG i ab hab).2.1 y]
  · exact (hF i ab hab).2.2.1.sub (hG i ab hab).2.2.1
  · refine (hm i ab hab).trans_lt (ENNReal.add_lt_top.2 ⟨?_, ?_⟩)
    · exact ENNReal.mul_lt_top (by norm_num) (hF i ab hab).2.2.2
    · exact ENNReal.mul_lt_top (by norm_num) (hG i ab hab).2.2.2

theorem tubeExpr_sub (X : FloerCylinderInput) (b : Bool)
    (A : FloerTube (floerOrbitAt X.p X.q b)) (f g : FloerAlong X) (y : PlaneCoord) :
    X.tubeExpr b A (fun z => f z - g z) y = X.tubeExpr b A f y - X.tubeExpr b A g y :=
  _root_.map_sub _ _ _

theorem periodic_tubeExpr (X : FloerCylinderInput) (b : Bool)
    (A : FloerTube (floerOrbitAt X.p X.q b)) {f : FloerAlong X} (hf : IsPeriodicAE f) :
    IsPeriodicAE (X.tubeExpr b A f) := by
  filter_upwards [ae_reflect b hf] with y hy
  have e00 : (planeDir 0 : PlaneCoord) 0 = 1 := by simp [planeDir]
  have e01 : (planeDir 0 : PlaneCoord) 1 = 0 := by simp [planeDir]
  have e0 : (y + planeDir 0) 0 = y 0 + 1 := by rw [PiLp.add_apply, e00]
  have e1 : (y + planeDir 0) 1 = y 1 := by rw [PiLp.add_apply, e01, add_zero]
  have et : (((y 0 + 1 : ℝ)) : FloerTime) = ((y 0 : ℝ) : FloerTime) :=
    AddCircle.coe_add_period 1 (y 0)
  have er : reflectAt b (y + planeDir 0) = reflectAt b y + planeDir 0 := by
    cases b
    · show y + planeDir 0 - (2 * (y + planeDir 0) 1) • planeDir 1 =
        y - (2 * y 1) • planeDir 1 + planeDir 0
      rw [e1]
      abel
    · rfl
  have eo : X.map.outward b (y + planeDir 0) = X.map.outward b y := by
    show X.map.u ((((y + planeDir 0) 0 : ℝ) : FloerTime), _) = X.map.u (((y 0 : ℝ) : FloerTime), _)
    rw [e0, e1, et]
  unfold FloerCylinderInput.tubeExpr
  rw [e0, et, er, hy, eo]

/-- A nonnegative sequence whose square is bounded by finitely many terms tending to zero and a
remainder which tends to zero with the number of terms. -/
theorem tendsto_of_remainder {a : ℕ × ℕ → ℝ} (ha : ∀ p, 0 ≤ a p) (N : ℕ → ℕ × ℕ → ℝ)
    (hN : ∀ j, Tendsto (N j) atTop (𝓝 0)) (K B : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ J : ℕ, ∀ p, a p ^ 2 ≤
      (∑ j ∈ Finset.range J, K * (N j p) ^ 2) + K * B * Real.exp (-(2 * δ * J))) :
    Tendsto a atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro β hβ
  have hβ2 : 0 < β ^ 2 / 2 := by positivity
  have hrem : Tendsto (fun J : ℕ => K * B * Real.exp (-(2 * δ * J))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun J : ℕ => 2 * δ * (J : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
    have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul (K * B)
    rwa [mul_zero] at h2
  obtain ⟨J, hJ⟩ := (hrem.eventually_lt_const hβ2).exists
  have hfin : Tendsto (fun p => ∑ j ∈ Finset.range J, K * (N j p) ^ 2) atTop (𝓝 0) := by
    have h1 := tendsto_finset_sum (Finset.range J)
      (fun j (_ : j ∈ Finset.range J) => ((hN j).pow 2).const_mul K)
    simpa using h1
  filter_upwards [hfin.eventually_lt_const hβ2] with p hp
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha p)]
  have h2 : a p ^ 2 < β ^ 2 := by
    have := h J p
    linarith
  exact lt_of_pow_lt_pow_left₀ 2 hβ.le h2

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Compact
