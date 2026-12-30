import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal.ConstOrbitStage
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Models.Local
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.Smooth.Gluing
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp.General

/-!
# Tail cutoff stages `tail1Stage` and `tail2Stage` converging to `sq`

For a matching pair `(m₁, m₂)` and tube `A₁ : FloerTube q`, constructs:
- `tail1Stage`: equals `m₁` on `s ≤ -R - 2`, equals `q.loop` on `s ≥ -R - 1`, interpolated in `A₁`.
- `tail2Stage`: equals `m₂` on `s ≥ R + 2`, equals `q.loop` on `s ≤ R + 1`, interpolated in `A₁`.
Proves both converge to `constOrbitStage m₁ A₁` in `FloerStage.standard T q q k δ 0` as `R → ∞`.
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal

open Filter Topology Set MeasureTheory Metric
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Geom
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Neck
  (measurableSet_endPeriod')
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.Smooth
  (isChartSobolev_of_tail)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Models
  (isChartSobolev_of_compact_local)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp
  (compositionGeneralBound)
open scoped Manifold ContDiff ENNReal

section TailBoundAdd

private theorem chartWeakDeriv_add_tail {U : Set PlaneCoord} (hU : IsOpen U) {v : PlaneCoord}
    {f₁ g₁ f₂ g₂ : PlaneCoord → ℝ}
    (h1 : chartWeakDeriv U v f₁ g₁) (h2 : chartWeakDeriv U v f₂ g₂) :
    chartWeakDeriv U v (fun y => f₁ y + f₂ y) (fun y => g₁ y + g₂ y) := by
  refine ⟨h1.1.add h2.1, h1.2.1.add h2.2.1, fun φ hφ => ?_⟩
  have hφ1 : ContDiff ℝ 1 φ := hφ.1 1
  have hdφc : Continuous (fun y => fderiv ℝ φ y v) :=
    (hφ1.continuous_fderiv le_rfl).clm_apply continuous_const
  have h0 : ∀ y, y ∉ tsupport φ → φ y = 0 := fun y hy => image_eq_zero_of_nmem_tsupport hy
  have hd0 : ∀ y, y ∉ tsupport φ → fderiv ℝ φ y v = 0 := fun y hy => by
    have : fderiv ℝ φ y = 0 := by by_contra hne; exact hy (support_fderiv_subset ℝ hne)
    rw [this]; rfl
  have i1 := ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Seminorm.integrableOn_mul_test
    hU h1.1 hdφc hφ.2.1 hφ.2.2 hd0
  have i2 := ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Seminorm.integrableOn_mul_test
    hU h2.1 hdφc hφ.2.1 hφ.2.2 hd0
  have j1 := ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Seminorm.integrableOn_mul_test
    hU h1.2.1 hφ1.continuous hφ.2.1 hφ.2.2 h0
  have j2 := ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Seminorm.integrableOn_mul_test
    hU h2.2.1 hφ1.continuous hφ.2.1 hφ.2.2 h0
  have e1 : (∫ y in U, (f₁ y + f₂ y) * fderiv ℝ φ y v) =
      (∫ y in U, f₁ y * fderiv ℝ φ y v) + ∫ y in U, f₂ y * fderiv ℝ φ y v := by
    rw [← integral_add i1 i2]
    exact setIntegral_congr_fun hU.measurableSet fun _ _ => by ring
  have e2 : (∫ y in U, (g₁ y + g₂ y) * φ y) =
      (∫ y in U, g₁ y * φ y) + ∫ y in U, g₂ y * φ y := by
    rw [← integral_add j1 j2]
    exact setIntegral_congr_fun hU.measurableSet fun _ _ => by ring
  rw [e1, e2, h1.2.2 φ hφ, h2.2.2 φ hφ]; ring

private theorem word_add_tail {U : Set PlaneCoord} (hU : IsOpen U) :
    ∀ (w : List PlaneCoord) {f₁ g₁ f₂ g₂ : PlaneCoord → ℝ},
      chartWeakDerivWord U w f₁ g₁ → chartWeakDerivWord U w f₂ g₂ →
      chartWeakDerivWord U w (fun y => f₁ y + f₂ y) (fun y => g₁ y + g₂ y)
  | [], _, _, _, _, h1, h2 => by
    filter_upwards [h1, h2] with y hy1 hy2; exact congrArg₂ (· + ·) hy1 hy2
  | _ :: w, _, _, _, _, ⟨m₁, hw₁, hd₁⟩, ⟨m₂, hw₂, hd₂⟩ =>
    ⟨fun y => m₁ y + m₂ y, word_add_tail hU w hw₁ hw₂, chartWeakDeriv_add_tail hU hd₁ hd₂⟩

/-- Triangle inequality for `FloerTailBound`: if `f₁` has bound `r₁^2` and `f₂` has bound `r₂^2`
(`r₁, r₂ > 0`), then `f₁ + f₂` has bound `(r₁ + r₂)^2`. -/
theorem floerTailBound_add_sq {n k : ℕ} {δ N r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    {f₁ f₂ : PlaneCoord → Fin n → ℝ}
    (h1 : FloerTailBound k δ N f₁ (ENNReal.ofReal (r₁ ^ 2)))
    (h2 : FloerTailBound k δ N f₂ (ENNReal.ofReal (r₂ ^ 2))) :
    FloerTailBound k δ N (fun y => f₁ y + f₂ y) (ENNReal.ofReal ((r₁ + r₂) ^ 2)) := by
  obtain ⟨G₁, hG₁, hlt₁⟩ := h1
  obtain ⟨G₂, hG₂, hlt₂⟩ := h2
  refine ⟨fun i ab y => G₁ i ab y + G₂ i ab y, fun i ab hab => ?_, ?_⟩
  · refine ⟨word_add_tail (isOpen_endStrip' N) _ (hG₁ i ab hab).1 (hG₂ i ab hab).1,
      fun y => by dsimp only; rw [(hG₁ i ab hab).2.1 y, (hG₂ i ab hab).2.1 y],
      (hG₁ i ab hab).2.2.add (hG₂ i ab hab).2.2⟩
  · let a₁ : ℝ := (r₁ + r₂) / r₁
    let a₂ : ℝ := (r₁ + r₂) / r₂
    have ha₁ : 0 < a₁ := div_pos (by linarith) hr₁
    have ha₂ : 0 < a₂ := div_pos (by linarith) hr₂
    have hpt : ∀ (x y : ℝ), (x + y) ^ 2 ≤ a₁ * x ^ 2 + a₂ * y ^ 2 := fun x y => by
      have hsq : 0 ≤ (r₂ * x - r₁ * y) ^ 2 := sq_nonneg _
      have halg : r₁ * r₂ * (a₁ * x ^ 2 + a₂ * y ^ 2 - (x + y) ^ 2) = (r₂ * x - r₁ * y) ^ 2 := by
        dsimp only [a₁, a₂]
        field_simp [hr₁.ne', hr₂.ne']
        ring
      have hpos : 0 < r₁ * r₂ := mul_pos hr₁ hr₂
      nlinarith
    have hsum_le :
        (∑ i, ∑ ab ∈ chartMultiIndices k, ∫⁻ y in endPeriod N,
          ENNReal.ofReal ((G₁ i ab y + G₂ i ab y) ^ 2 * Real.exp (2 * δ * y 1))) ≤
        ENNReal.ofReal a₁ * (∑ i, ∑ ab ∈ chartMultiIndices k, ∫⁻ y in endPeriod N,
          ENNReal.ofReal ((G₁ i ab y) ^ 2 * Real.exp (2 * δ * y 1))) +
        ENNReal.ofReal a₂ * (∑ i, ∑ ab ∈ chartMultiIndices k, ∫⁻ y in endPeriod N,
          ENNReal.ofReal ((G₂ i ab y) ^ 2 * Real.exp (2 * δ * y 1))) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ab hab => ?_
      calc ∫⁻ y in endPeriod N, ENNReal.ofReal ((G₁ i ab y + G₂ i ab y) ^ 2 * Real.exp (2 * δ * y 1))
          ≤ ∫⁻ y in endPeriod N,
              (ENNReal.ofReal (a₁ * ((G₁ i ab y) ^ 2 * Real.exp (2 * δ * y 1))) +
               ENNReal.ofReal (a₂ * ((G₂ i ab y) ^ 2 * Real.exp (2 * δ * y 1)))) := by
            refine lintegral_mono fun y => ?_
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have := mul_le_mul_of_nonneg_right (hpt (G₁ i ab y) (G₂ i ab y)) (Real.exp_pos (2 * δ * y 1)).le
            linarith
        _ = (ENNReal.ofReal a₁ * ∫⁻ y in endPeriod N,
              ENNReal.ofReal ((G₁ i ab y) ^ 2 * Real.exp (2 * δ * y 1))) +
            (ENNReal.ofReal a₂ * ∫⁻ y in endPeriod N,
              ENNReal.ofReal ((G₂ i ab y) ^ 2 * Real.exp (2 * δ * y 1))) := by
            have hsub_m : volume.restrict (endPeriod N) ≤ volume.restrict (endStrip N) := by
              have hnull : volume {y : PlaneCoord | y 1 = N} = 0 := by
                let S : Submodule ℝ PlaneCoord :=
                  LinearMap.ker (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).toLinearMap
                have hSne : S ≠ ⊤ := by
                  intro htop
                  have hmem : (planeDir 1 : PlaneCoord) ∈ S := by rw [htop]; trivial
                  have h1 : (planeDir 1 : PlaneCoord) 1 = 0 := hmem
                  simp [planeDir] at h1
                have heq : {y : PlaneCoord | y 1 = N} = (fun y => y + -(N • planeDir 1)) ⁻¹' (S : Set PlaneCoord) := by
                  ext y; change y 1 = N ↔ (y + -(N • planeDir 1)) 1 = 0
                  have : (y + -(N • planeDir 1) : PlaneCoord) 1 = y 1 - N := by simp [planeDir, sub_eq_add_neg]
                  rw [this, sub_eq_zero]
                rw [heq, measure_preimage_add_right]
                exact Measure.addHaar_submodule volume S hSne
              refine Measure.le_iff.2 fun s _ => ?_
              rw [Measure.restrict_apply' (measurableSet_endPeriod' N),
                Measure.restrict_apply' (isOpen_endStrip' N).measurableSet]
              calc volume (s ∩ endPeriod N)
                  ≤ volume ((s ∩ endStrip N) ∪ {y : PlaneCoord | y 1 = N}) := measure_mono fun y ⟨hys, hyp⟩ => by
                    rcases lt_or_eq_of_le hyp.2.2 with hlt | heq
                    · exact Or.inl ⟨hys, hlt⟩
                    · exact Or.inr heq.symm
                _ ≤ volume (s ∩ endStrip N) + volume {y : PlaneCoord | y 1 = N} := measure_union_le _ _
                _ = volume (s ∩ endStrip N) := by rw [hnull, add_zero]
            have hexp_m : Measurable (fun y : PlaneCoord => Real.exp (2 * δ * y 1)) :=
              Real.continuous_exp.measurable.comp
                (measurable_const.mul (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.measurable)
            have ha1_m : AEMeasurable
                (fun y => ENNReal.ofReal (a₁ * ((G₁ i ab y) ^ 2 * Real.exp (2 * δ * y 1))))
                (volume.restrict (endPeriod N)) :=
              (((((hG₁ i ab hab).2.2.mono_measure hsub_m).aemeasurable.pow_const 2).mul
                hexp_m.aemeasurable).const_mul a₁).ennreal_ofReal
            rw [lintegral_add_left' ha1_m]
            have hc1 : (fun y => ENNReal.ofReal (a₁ * ((G₁ i ab y) ^ 2 * Real.exp (2 * δ * y 1)))) =
                fun y => ENNReal.ofReal a₁ * ENNReal.ofReal ((G₁ i ab y) ^ 2 * Real.exp (2 * δ * y 1)) :=
              funext fun y => ENNReal.ofReal_mul ha₁.le
            have hc2 : (fun y => ENNReal.ofReal (a₂ * ((G₂ i ab y) ^ 2 * Real.exp (2 * δ * y 1)))) =
                fun y => ENNReal.ofReal a₂ * ENNReal.ofReal ((G₂ i ab y) ^ 2 * Real.exp (2 * δ * y 1)) :=
              funext fun y => ENNReal.ofReal_mul ha₂.le
            rw [hc1, hc2, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hlt_prod1 : ENNReal.ofReal a₁ * (∑ i, ∑ ab ∈ chartMultiIndices k, ∫⁻ y in endPeriod N,
        ENNReal.ofReal ((G₁ i ab y) ^ 2 * Real.exp (2 * δ * y 1))) <
        ENNReal.ofReal a₁ * ENNReal.ofReal (r₁ ^ 2) :=
      ENNReal.mul_lt_mul_left (ENNReal.ofReal_pos.2 ha₁).ne' ENNReal.ofReal_ne_top |>.2 hlt₁
    have hlt_prod2 : ENNReal.ofReal a₂ * (∑ i, ∑ ab ∈ chartMultiIndices k, ∫⁻ y in endPeriod N,
        ENNReal.ofReal ((G₂ i ab y) ^ 2 * Real.exp (2 * δ * y 1))) <
        ENNReal.ofReal a₂ * ENNReal.ofReal (r₂ ^ 2) :=
      ENNReal.mul_lt_mul_left (ENNReal.ofReal_pos.2 ha₂).ne' ENNReal.ofReal_ne_top |>.2 hlt₂
    have hsum_lt := ENNReal.add_lt_add hlt_prod1 hlt_prod2
    have hrhs : ENNReal.ofReal a₁ * ENNReal.ofReal (r₁ ^ 2) +
        ENNReal.ofReal a₂ * ENNReal.ofReal (r₂ ^ 2) = ENNReal.ofReal ((r₁ + r₂) ^ 2) := by
      rw [← ENNReal.ofReal_mul ha₁.le, ← ENNReal.ofReal_mul ha₂.le,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      dsimp only [a₁, a₂]
      field_simp [hr₁.ne', hr₂.ne']
      ring
    exact lt_of_le_of_lt hsum_le (hrhs ▸ hsum_lt)

/-- If `IsFloerTail k δ N f` and `floerTailNorm k δ N f < r` (`0 < r`), then
`FloerTailBound k δ N f (ENNReal.ofReal (r ^ 2))`. -/
theorem floerTailBound_of_norm_lt {n k : ℕ} {δ N r : ℝ} (hr : 0 < r)
    {f : PlaneCoord → Fin n → ℝ} (hf : IsFloerTail k δ N f)
    (hlt : floerTailNorm k δ N f < r) :
    FloerTailBound k δ N f (ENNReal.ofReal (r ^ 2)) := by
  have hε : 0 < (r - floerTailNorm k δ N f) / 2 := by linarith
  obtain ⟨G, hG, hpow⟩ := exists_jet_close_floerTailNorm hf hε
  refine ⟨G, hG, lt_of_le_of_lt hpow ?_⟩
  refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
  have hnn : 0 ≤ floerTailNorm k δ N f := floerTailNorm_nonneg
  nlinarith

end TailBoundAdd

/-! ### 1. Tail threshold and one-ended cutoff map `tailMap` -/

section TailCut

variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}

/-- Threshold data for cutting off the `q`-end of a `FloerModelledDatum` in tube `A₁`. -/
structure EndTailThreshold (m : FloerModelledDatum T p q k δ) (A₁ : FloerTube q) where
  ρ : ℝ
  hρ_pos : 0 < ρ
  hρ_dom : ∀ (t : FloerTime) (v : Fin A₁.n → ℝ), ‖v‖ ≤ ρ → v ∈ A₁.dom t
  N : ℝ
  hN_nonneg : 0 ≤ N
  h_small : ∀ (t : FloerTime) (r : ℝ), N ≤ r →
    m.stage.map.u (t, -r) ∈ A₁.image t ∧ ‖A₁.log t (m.stage.map.u (t, -r))‖ ≤ ρ / 2
  h_onEnd : m.stage.map.onEnd false A₁ k δ N

/-- Threshold data for cutting off the positive `q`-end of `m₂ : FloerModelledDatum T q r k δ`. -/
structure PosEndTailThreshold (m : FloerModelledDatum T q r k δ) (A₁ : FloerTube q) where
  ρ : ℝ
  hρ_pos : 0 < ρ
  hρ_dom : ∀ (t : FloerTime) (v : Fin A₁.n → ℝ), ‖v‖ ≤ ρ → v ∈ A₁.dom t
  N : ℝ
  hN_nonneg : 0 ≤ N
  h_small : ∀ (t : FloerTime) (r : ℝ), N ≤ r →
    m.stage.map.u (t, r) ∈ A₁.image t ∧ ‖A₁.log t (m.stage.map.u (t, r))‖ ≤ ρ / 2
  h_onEnd : m.stage.map.onEnd true A₁ k δ N

theorem exists_endTailThreshold (m : FloerModelledDatum T p q k δ) (A₁ : FloerTube q) :
    Nonempty (EndTailThreshold m A₁) := by
  obtain ⟨ρ, hρ_pos, hρ_dom⟩ := exists_tube_ball A₁
  obtain ⟨N₁, hN₁_nn, hsmall⟩ := exists_end_log_small m.stage.map false A₁ hρ_pos
  have hwf := (m.stage.includeData.1.raw.weighted_iff floerMapAnalysis
    (fun b => match b with | true => m.src.choice.tube true | false => A₁)).1 m.stage.weighted
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (hwf.2 false)
  let N : ℝ := max (max N₁ N₂) 1
  have hN_nn : 0 ≤ N := le_trans (by norm_num) (le_max_right _ _)
  have hN₁ : N₁ ≤ N := (le_max_left _ _).trans (le_max_left _ _)
  have hN₂' : N₂ ≤ N := (le_max_right _ _).trans (le_max_left _ _)
  exact ⟨⟨ρ, hρ_pos, hρ_dom, N, hN_nn, fun t r hr => hsmall t r (hN₁.trans hr), hN₂ N hN₂'⟩⟩

theorem exists_posEndTailThreshold (m : FloerModelledDatum T q r k δ) (A₁ : FloerTube q) :
    Nonempty (PosEndTailThreshold m A₁) := by
  obtain ⟨ρ, hρ_pos, hρ_dom⟩ := exists_tube_ball A₁
  obtain ⟨N₁, hN₁_nn, hsmall⟩ := exists_end_log_small m.stage.map true A₁ hρ_pos
  have hwf := (m.stage.includeData.1.raw.weighted_iff floerMapAnalysis
    (fun b => match b with | true => A₁ | false => m.src.choice.tube false)).1 m.stage.weighted
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (hwf.2 true)
  let N : ℝ := max (max N₁ N₂) 1
  have hN_nn : 0 ≤ N := le_trans (by norm_num) (le_max_right _ _)
  have hN₁ : N₁ ≤ N := (le_max_left _ _).trans (le_max_left _ _)
  have hN₂' : N₂ ≤ N := (le_max_right _ _).trans (le_max_left _ _)
  exact ⟨⟨ρ, hρ_pos, hρ_dom, N, hN_nn, fun t r hr => hsmall t r (hN₁.trans hr), hN₂ N hN₂'⟩⟩

/-- Pointwise formula for the negative-end tail cutoff map `tail1MapFun`:
equals `q.loop t` for `s ≥ -R - 1` and `m₁.u (t, s)` for `s ≤ -R - 2`. -/
def tail1MapFun (m₁ : FloerModelledDatum T p q k δ) (A₁ : FloerTube q) (R : ℝ)
    (z : FloerTime × ℝ) : T.M :=
  if z.2 ≤ -R then A₁.exp z.1 (floerCut (-z.2 - R) • A₁.log z.1 (m₁.stage.map.u z))
  else q.loop z.1

theorem tail1MapFun_eq_loop (m₁ : FloerModelledDatum T p q k δ) (A₁ : FloerTube q) (R : ℝ)
    (t : FloerTime) {s : ℝ} (hs : -R - 1 ≤ s) :
    tail1MapFun m₁ A₁ R (t, s) = q.loop t := by
  unfold tail1MapFun
  split_ifs with h
  · have hc0 : floerCut (-s - R) = 0 := by
      unfold floerCut; exact Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [hc0, zero_smul, A₁.center]
  · rfl

theorem tail1MapFun_eq_m₁ {m₁ : FloerModelledDatum T p q k δ} {A₁ : FloerTube q}
    (Q : EndTailThreshold m₁ A₁) {R : ℝ} (hR : Q.N ≤ R) (t : FloerTime) {s : ℝ}
    (hs : s ≤ -R - 2) :
    tail1MapFun m₁ A₁ R (t, s) = m₁.stage.map.u (t, s) := by
  unfold tail1MapFun
  rw [if_pos (by linarith)]
  have hc1 : floerCut (-s - R) = 1 := by
    unfold floerCut; exact Real.smoothTransition.one_of_one_le (by linarith)
  rw [hc1, one_smul]
  have hmem := (Q.h_small t (-s) (by linarith)).1
  rw [neg_neg] at hmem
  exact (A₁.exp_log t _ hmem).2

private theorem continuous_tail1MapFun {m₁ : FloerModelledDatum T p q k δ} {A₁ : FloerTube q}
    (Q : EndTailThreshold m₁ A₁) {R : ℝ} (hR : Q.N ≤ R) :
    Continuous (tail1MapFun m₁ A₁ R) := by
  have hid_oq : IsOpenQuotientMap (id : ℝ → ℝ) := ⟨Function.surjective_id, continuous_id, IsOpenMap.id⟩
  have hquot : Topology.IsQuotientMap (fun z : ℝ × ℝ => ((z.1 : FloerTime), z.2)) :=
    (QuotientAddGroup.isOpenQuotientMap_mk.prodMap hid_oq).isQuotientMap
  rw [hquot.continuous_iff]
  rw [continuous_iff_continuousAt]
  rintro ⟨r₀, s₀⟩
  by_cases h1 : -R - 1 < s₀
  · have hopen : IsOpen {z : ℝ × ℝ | -R - 1 < z.2} := isOpen_lt continuous_const continuous_snd
    have hev : (fun z : ℝ × ℝ => tail1MapFun m₁ A₁ R ((z.1 : FloerTime), z.2)) =ᶠ[𝓝 (r₀, s₀)]
        fun z => q.loop (z.1 : FloerTime) := by
      filter_upwards [hopen.mem_nhds h1] with z hz
      exact tail1MapFun_eq_loop m₁ A₁ R (z.1 : FloerTime) hz.le
    change ContinuousAt (fun z : ℝ × ℝ => tail1MapFun m₁ A₁ R ((z.1 : FloerTime), z.2)) (r₀, s₀)
    rw [continuousAt_congr hev]
    letI := T.σ.manifold
    exact (q.smooth.continuous.comp continuous_fst).continuousAt
  · have hlt : s₀ < -R := by linarith
    have hopen : IsOpen {z : ℝ × ℝ | z.2 < -R} := isOpen_lt continuous_snd continuous_const
    let g : ℝ × ℝ → Fin A₁.n → ℝ := fun z =>
      floerCut (-z.2 - R) • A₁.log (z.1 : FloerTime) (m₁.stage.map.u ((z.1 : FloerTime), z.2))
    have hev : (fun z : ℝ × ℝ => tail1MapFun m₁ A₁ R ((z.1 : FloerTime), z.2)) =ᶠ[𝓝 (r₀, s₀)]
        fun z => A₁.exp (z.1 : FloerTime) (g z) := by
      filter_upwards [hopen.mem_nhds hlt] with z hz
      simp only [tail1MapFun, if_pos (le_of_lt hz), g]
    change ContinuousAt (fun z : ℝ × ℝ => tail1MapFun m₁ A₁ R ((z.1 : FloerTime), z.2)) (r₀, s₀)
    rw [continuousAt_congr hev]
    have hlog : ContinuousOn (fun z : ℝ × ℝ =>
        A₁.log (z.1 : FloerTime) (m₁.stage.map.u ((z.1 : FloerTime), z.2))) {z : ℝ × ℝ | z.2 < -R} :=
      A₁.smoothLog.continuousOn.comp
        (continuous_fst.prod_mk (m₁.stage.map.u.continuous.comp
          ((QuotientAddGroup.continuous_mk.comp continuous_fst).prod_mk continuous_snd))).continuousOn
        fun z hz => by
          have hmem := (Q.h_small (z.1 : FloerTime) (-z.2) (by linarith [show z.2 < -R from hz])).1
          rwa [neg_neg] at hmem
    have hcut_c : Continuous (fun z : ℝ × ℝ => floerCut (-z.2 - R)) :=
      (Real.smoothTransition.contDiff (n := 1) |>.comp (contDiff_id.sub contDiff_const)).continuous.comp
        (continuous_snd.neg.sub continuous_const)
    have hg_c : ContinuousOn g {z : ℝ × ℝ | z.2 < -R} := hcut_c.continuousOn.smul hlog
    have hdom : ∀ z ∈ {z : ℝ × ℝ | z.2 < -R}, g z ∈ A₁.dom (z.1 : FloerTime) := fun z hz => by
      have hsm := (Q.h_small (z.1 : FloerTime) (-z.2) (by linarith [show z.2 < -R from hz])).2
      rw [neg_neg] at hsm
      have hc0 : 0 ≤ floerCut (-z.2 - R) := Real.smoothTransition.nonneg _
      have hc1 : floerCut (-z.2 - R) ≤ 1 := Real.smoothTransition.le_one _
      refine Q.hρ_dom _ _ ?_
      change ‖floerCut (-z.2 - R) • A₁.log (z.1 : FloerTime) (m₁.stage.map.u ((z.1 : FloerTime), z.2))‖ ≤ Q.ρ
      rw [norm_smul, Real.norm_of_nonneg hc0]
      nlinarith [Q.hρ_pos]
    exact (A₁.smoothExp.continuousOn.comp (continuousOn_fst.prod hg_c) hdom).continuousAt
      (hopen.mem_nhds hlt)

/-- Negative-end tail cutoff `FloerCylinderMap T q q`. -/
def tail1Map {m₁ : FloerModelledDatum T p q k δ} {A₁ : FloerTube q}
    (Q : EndTailThreshold m₁ A₁) (R : ℝ) (hR : Q.N ≤ R) : FloerCylinderMap T q q where
  u := ⟨tail1MapFun m₁ A₁ R, continuous_tail1MapFun Q hR⟩
  negative := by
    intro W hW hWdiag
    filter_upwards [m₁.stage.map.negative W hW hWdiag, eventually_le_atBot (-R - 2)] with s hs hs2 t
    simpa only [ContinuousMap.coe_mk, tail1MapFun_eq_m₁ Q hR (unitCircleToAngle.symm t) hs2] using hs t
  positive := by
    intro W _ hWdiag
    refine eventually_atTop.2 ⟨-R - 1, fun s hs t => ?_⟩
    simpa only [ContinuousMap.coe_mk, tail1MapFun_eq_loop m₁ A₁ R (unitCircleToAngle.symm t) hs] using
      hWdiag t

theorem tail1Map_weighted {m₁ : FloerModelledDatum T p q k δ} {A₁ : FloerTube q}
    (Q : EndTailThreshold m₁ A₁) {R : ℝ} (hR : max Q.N 1 ≤ R) :
    (tail1Map Q R ((le_max_left _ _).trans hR)).weighted k δ := by
  letI := T.σ.manifold
  letI := T.σ.finite
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  have hRQ : Q.N ≤ R := (le_max_left _ _).trans hR
  have hR1 : 1 ≤ R := (le_max_right _ _).trans hR
  have hδ0 : 0 ≤ δ := m₁.stage.small.2.1.le
  let u := tail1Map Q R hRQ
  have hloc : u.localW k := by
    intro x V hV hVc hpatch n e j
    refine isChartSobolev_of_compact_local hV hVc fun y₀ hy₀ => ?_
    by_cases hy_hi : -R - 1 < y₀ 1
    · obtain ⟨r₀, hr₀, hball_hi⟩ := Metric.isOpen_iff.1
        (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous) y₀ hy_hi
      have hsrc : u.outward true y₀ ∈ (extChartAt T.I x).source := hpatch hy₀
      obtain ⟨r₁, hr₁, hball_src⟩ := Metric.isOpen_iff.1
        ((isOpen_extChartAt_source x).preimage (Tube.outward_cont u true)) y₀ hsrc
      let r : ℝ := min r₀ r₁ / 2
      have hr : 0 < r := by positivity
      have hB_hi : ∀ y ∈ closure (ball y₀ r), -R - 1 < y 1 := fun y hy => by
        rw [closure_ball y₀ hr.ne'] at hy
        exact hball_hi (Metric.mem_ball.2 ((Metric.mem_closedBall.1 hy).trans_lt (by
          dsimp [r]; linarith [min_le_left r₀ r₁])))
      have hB_src : closure (ball y₀ r) ⊆ u.outward true ⁻¹' (extChartAt T.I x).source := fun y hy => by
        rw [closure_ball y₀ hr.ne'] at hy
        exact hball_src (Metric.mem_ball.2 ((Metric.mem_closedBall.1 hy).trans_lt (by
          dsimp [r]; linarith [min_le_right r₀ r₁])))
      have heq_const : ∀ y ∈ closure (ball y₀ r), u.outward true y = (constOrbitMap q).outward true y :=
        fun y hy => tail1MapFun_eq_loop m₁ A₁ R (y 0 : FloerTime) (hB_hi y hy).le
      have hsob_c : IsChartSobolev (ball y₀ r) k 2 (fun y => (constOrbitMap q).coord x e y j) :=
        (constOrbitMap_weighted q A₁ k δ).1 x (ball y₀ r) isOpen_ball
          (isCompact_closedBall y₀ r |>.of_isClosed_subset isClosed_closure (by rw [closure_ball y₀ hr.ne']))
          (fun y hy => by rw [← heq_const y hy]; exact hB_src hy) n e j
      obtain ⟨G, hG⟩ := hsob_c
      refine ⟨ball y₀ r, isOpen_ball, mem_ball_self hr, G, fun ab hab => ?_⟩
      refine ⟨(chartWeakDerivWord_congr _ _ ?_ _).2 (hG ab hab).1, (hG ab hab).2⟩
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
      simp only [FloerCylinderMap.coord, heq_const y (subset_closure hy)]
    · have hy_lo : y₀ 1 < -R - 1 / 2 := by linarith
      obtain ⟨r₀, hr₀, hball_lo⟩ := Metric.isOpen_iff.1
        (isOpen_lt (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous continuous_const) y₀ hy_lo
      have hsrc : u.outward true y₀ ∈ (extChartAt T.I x).source := hpatch hy₀
      obtain ⟨r₁, hr₁, hball_src⟩ := Metric.isOpen_iff.1
        ((isOpen_extChartAt_source x).preimage (Tube.outward_cont u true)) y₀ hsrc
      let r : ℝ := min r₀ r₁ / 2
      have hr : 0 < r := by positivity
      let U₀ : Set PlaneCoord := ball y₀ (3 * r / 2)
      let B₀ : Set PlaneCoord := ball y₀ r
      have hU₀_lo : ∀ y ∈ closure U₀, y 1 < -R - 1 / 2 := fun y hy => by
        rw [closure_ball y₀ (by positivity)] at hy
        exact hball_lo (Metric.mem_ball.2 ((Metric.mem_closedBall.1 hy).trans_lt (by
          dsimp [r]; linarith [min_le_left r₀ r₁])))
      have hU₀_src : ∀ y ∈ closure U₀, u.outward true y ∈ (extChartAt T.I x).source := fun y hy => by
        rw [closure_ball y₀ (by positivity)] at hy
        exact hball_src (Metric.mem_ball.2 ((Metric.mem_closedBall.1 hy).trans_lt (by
          dsimp [r]; linarith [min_le_right r₀ r₁])))
      let v : PlaneCoord → Fin A₁.n → ℝ := fun y =>
        floerCut (-(y 1) - R) • m₁.stage.map.logAt false A₁ (reflectAt false y)
      have hv_eq : ∀ y ∈ closure U₀, u.outward true y = A₁.exp (y 0 : FloerTime) (v y) := fun y hy => by
        have hlt : y 1 < -R := by linarith [hU₀_lo y hy]
        change tail1MapFun m₁ A₁ R ((y 0 : FloerTime), y 1) = _
        simp only [tail1MapFun, if_pos hlt.le, v, FloerCylinderMap.logAt, FloerCylinderMap.outward,
          Bool.false_eq_true, ↓reduceIte]
        have h0 : (reflectAt false y) 0 = y 0 := by simp [reflectAt, planeDir]
        have h1 : (reflectAt false y) 1 = -(y 1) := by simp [reflectAt, planeDir]; ring
        rw [h0, h1, neg_neg]
      have hv_sob : IsChartSobolevVec U₀ k 2 v := by
        let refl := FloerBridge.reflIso false
        have hrefl_eq : ∀ y : PlaneCoord, refl y = reflectAt false y := fun y => by
          ext i; fin_cases i <;> simp [refl, FloerBridge.reflIso, Tube.refl1, reflectAt, planeDir]; ring
        let U₁ : Set PlaneCoord := refl '' U₀
        have hU₁_open : IsOpen U₁ := refl.toHomeomorph.isOpenMap _ isOpen_ball
        have hU₁_cl : closure U₁ = refl '' closure U₀ := (refl.toHomeomorph.image_closure U₀).symm
        have hU₁_cpt : IsCompact (closure U₁) := by
          rw [hU₁_cl]; exact (isCompact_closedBall _ _ |>.of_isClosed_subset isClosed_closure
            (by rw [closure_ball y₀ (by positivity)])).image refl.continuous
        have hU₁_sub : closure U₁ ⊆ endStrip Q.N := by
          rw [hU₁_cl]
          rintro _ ⟨y, hy, rfl⟩
          have h1 : (refl y) 1 = -(y 1) := by rw [hrefl_eq]; simp [reflectAt, planeDir]; ring
          change Q.N < (refl y) 1
          rw [h1]; linarith [hU₀_lo y hy]
        have hlog_sob : IsChartSobolevVec U₀ k 2 (fun y => m₁.stage.map.logAt false A₁ (reflectAt false y)) := by
          intro i
          have ht := isChartSobolev_of_tail hδ0 Q.hN_nonneg Q.h_onEnd.2 hU₁_open hU₁_cpt hU₁_sub i
          have hcomp := isChartSobolev_comp_reflect (U := U₀) isOpen_ball ht
          obtain ⟨G, hG⟩ := hcomp
          refine ⟨G, fun ab hab => ⟨(chartWeakDerivWord_congr _ _ ?_ _).2 (hG ab hab).1, (hG ab hab).2⟩⟩
          filter_upwards with y
          show m₁.stage.map.logAt false A₁ (reflectAt false y) i =
            m₁.stage.map.logAt false A₁ (refl y) i
          rw [hrefl_eq]
        have hcut_cd : ContDiff ℝ ∞ (fun y : PlaneCoord => floerCut (-(y 1) - R)) :=
          (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).comp
            (((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff.neg).sub contDiff_const)
        exact isChartSobolevVec_smul_smooth isOpen_ball
          (isCompact_closedBall _ _ |>.of_isClosed_subset isClosed_closure (by rw [closure_ball y₀ (by positivity)]))
          hcut_cd hlog_sob
      let W : Set (ℝ × (Fin A₁.n → ℝ)) :=
        {z | z.2 ∈ A₁.dom (z.1 : FloerTime) ∧ A₁.exp (z.1 : FloerTime) z.2 ∈ (extChartAt T.I x).source}
      have hW_open : IsOpen W :=
        A₁.smoothExp.continuousOn.isOpen_inter_preimage A₁.openDom (isOpen_extChartAt_source x)
      let Φ : ℝ × (Fin A₁.n → ℝ) → ℝ := fun z =>
        e (extChartAt T.I x (A₁.exp (z.1 : FloerTime) z.2)) j
      have hΦ_sm : ContDiffOn ℝ ∞ Φ W := by
        have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin A₁.n → ℝ)) 𝓘(ℝ, T.E) ∞
            (fun z : ℝ × (Fin A₁.n → ℝ) => extChartAt T.I x (A₁.exp (z.1 : FloerTime) z.2)) W :=
          contMDiffOn_extChartAt.comp (A₁.smoothExp.mono fun _ hz => hz.1)
            fun _ hz => by simpa [extChartAt_source] using hz.2
        have h2 : ContDiffOn ℝ ∞
            (fun z : ℝ × (Fin A₁.n → ℝ) => extChartAt T.I x (A₁.exp (z.1 : FloerTime) z.2)) W := by
          have h := (contMDiffOn_iff.1 h1).2 0 0
          simpa [extChartAt_model_space_eq_id] using h
        exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).comp
          e.toContinuousLinearMap).contDiff.comp_contDiffOn h2
      have hv_cont : ContinuousOn v (closure U₀) := by
        have hlog_c : ContinuousOn (fun y : PlaneCoord =>
            A₁.log (y 0 : FloerTime) (m₁.stage.map.u ((y 0 : FloerTime), y 1))) (closure U₀) :=
          A₁.smoothLog.continuousOn.comp
            ((EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.prod_mk
              (Tube.outward_cont m₁.stage.map true)).continuousOn
            fun y hy => by
              have hmem := (Q.h_small (y 0 : FloerTime) (-(y 1)) (by linarith [hU₀_lo y hy])).1
              rwa [neg_neg] at hmem
        have hcut_c : Continuous (fun y : PlaneCoord => floerCut (-(y 1) - R)) :=
          (Real.smoothTransition.contDiff (n := 1) |>.comp (contDiff_id.sub contDiff_const)).continuous.comp
            (((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.neg).sub continuous_const)
        refine (hcut_c.continuousOn.smul hlog_c).congr fun y _ => ?_
        simp only [v, FloerCylinderMap.logAt, FloerCylinderMap.outward, Bool.false_eq_true, ↓reduceIte]
        have h0 : (reflectAt false y) 0 = y 0 := by simp [reflectAt, planeDir]
        have h1 : (reflectAt false y) 1 = -(y 1) := by simp [reflectAt, planeDir]; ring
        rw [h0, h1, neg_neg]
      let K : Set (ℝ × (Fin A₁.n → ℝ)) := (fun y : PlaneCoord => (y 0, v y)) '' closure U₀
      have hK_cpt : IsCompact K :=
        (isCompact_closedBall _ _ |>.of_isClosed_subset isClosed_closure
          (by rw [closure_ball y₀ (by positivity)])).image_of_continuousOn
          ((EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.continuousOn.prod hv_cont)
      have hKW : K ⊆ W := by
        rintro _ ⟨y, hy, rfl⟩
        have hsm := (Q.h_small (y 0 : FloerTime) (-(y 1)) (by linarith [hU₀_lo y hy])).2
        rw [neg_neg] at hsm
        have hc0 : 0 ≤ floerCut (-(y 1) - R) := Real.smoothTransition.nonneg _
        have hc1 : floerCut (-(y 1) - R) ≤ 1 := Real.smoothTransition.le_one _
        have hv_dom : v y ∈ A₁.dom (y 0 : FloerTime) := by
          refine Q.hρ_dom _ _ ?_
          have hnorm : ‖v y‖ ≤ Q.ρ / 2 := by
            have hv' : v y = floerCut (-(y 1) - R) • A₁.log (y 0 : FloerTime) (m₁.stage.map.u ((y 0 : FloerTime), y 1)) := by
              simp only [v, FloerCylinderMap.logAt, FloerCylinderMap.outward, Bool.false_eq_true, ↓reduceIte]
              have h0 : (reflectAt false y) 0 = y 0 := by simp [reflectAt, planeDir]
              have h1 : (reflectAt false y) 1 = -(y 1) := by simp [reflectAt, planeDir]; ring
              rw [h0, h1, neg_neg]
            rw [hv', norm_smul, Real.norm_of_nonneg hc0]
            nlinarith [Q.hρ_pos]
          linarith [Q.hρ_pos]
        exact ⟨hv_dom, by rw [← hv_eq y hy]; exact hU₀_src y hy⟩
      have hBU : IsChartRelCompact B₀ U₀ :=
        ⟨isCompact_closedBall y₀ r |>.of_isClosed_subset isClosed_closure (by rw [closure_ball y₀ hr.ne']),
          fun y hy => by
            rw [closure_ball y₀ hr.ne'] at hy
            exact Metric.mem_ball.2 ((Metric.mem_closedBall.1 hy).trans_lt (by linarith))⟩
      let Φv : ℝ × (Fin A₁.n → ℝ) → Fin 1 → ℝ := fun z _ => Φ z
      have hΦv_sm : ContDiffOn ℝ ∞ Φv W :=
        contDiffOn_pi.2 fun _ => hΦ_sm
      have hRne : (∑ i : Fin A₁.n, chartSobolevENorm U₀ k 2 (fun y => v y i)) ≠ ⊤ :=
        ENNReal.sum_ne_top.2 fun i _ =>
          FloerLinearization.Continuity.Norms.TgtPatch.enorm_ne isOpen_ball (hv_sob i)
      obtain ⟨_, _, hcomp⟩ := compositionGeneralBound A₁.n 1 k (le_trans (by norm_num) m₁.stage.small.1)
        U₀ B₀ isOpen_ball isOpen_ball hBU W K
        hW_open hK_cpt hKW Φv hΦv_sm (∑ i : Fin A₁.n, chartSobolevENorm U₀ k 2 (fun y => v y i)) hRne
      have hres := (hcomp v (hv_cont.mono subset_closure) (fun y hy => ⟨y, subset_closure hy, rfl⟩) le_rfl).1
      obtain ⟨G, hG⟩ := hres 0
      refine ⟨B₀, isOpen_ball, mem_ball_self hr, G, fun ab hab => ?_⟩
      refine ⟨(chartWeakDerivWord_congr _ _ ?_ _).2 (hG ab hab).1, (hG ab hab).2⟩
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
      have hy_cl : y ∈ closure U₀ := subset_closure (hBU.2 (subset_closure hy))
      simp only [FloerCylinderMap.coord, Φv, Φ, hv_eq y hy_cl]
  refine ⟨hloc, fun b => ?_⟩
  cases b with
  | true =>
    refine ⟨A₁, 0, le_rfl, fun y hy => ?_, ?_⟩
    · have hloop : u.outward true y = q.loop (y 0 : FloerTime) :=
        tail1MapFun_eq_loop m₁ A₁ R (y 0 : FloerTime) (by simp only [↓reduceIte]; linarith [show (0 : ℝ) ≤ y 1 from hy])
      change u.outward true y ∈ A₁.image (y 0 : FloerTime)
      rw [hloop]
      simpa only [A₁.center] using (A₁.log_exp (y 0 : FloerTime) 0 (A₁.zero _)).1
    · refine ⟨fun _ _ _ => 0, fun i ab _ => ⟨?_, fun _ => rfl, aestronglyMeasurable_const⟩, ?_⟩
      · have h0 : (fun y : PlaneCoord => u.logAt true A₁ y i) =ᵐ[volume.restrict (endStrip 0)] fun _ => 0 := by
          filter_upwards [ae_restrict_mem (isOpen_endStrip' 0).measurableSet] with y hy
          have hloop : u.outward true y = q.loop (y 0 : FloerTime) :=
            tail1MapFun_eq_loop m₁ A₁ R (y 0 : FloerTime) (by simp only [↓reduceIte]; linarith [show (0 : ℝ) < y 1 from hy])
          change A₁.log (y 0 : FloerTime) (u.outward true y) i = 0
          rw [hloop, A₁.log_center]; rfl
        refine (chartWeakDerivWord_congr _ _ h0 _).2 ?_
        clear h0
        change chartWeakDerivWord (endStrip 0) (chartDirectionWord ab) (fun _ => 0) (fun _ => 0)
        induction (chartDirectionWord ab) with
        | nil => exact EventuallyEq.rfl
        | cons d w ih =>
          exact ⟨fun _ => 0, ih,
            fun _ _ => ⟨endStrip 0, self_mem_nhdsWithin, integrableOn_zero⟩,
            fun _ _ => ⟨endStrip 0, self_mem_nhdsWithin, integrableOn_zero⟩,
            fun _ _ => by simp⟩
      · simp only [zero_pow (by norm_num : 2 ≠ 0), zero_mul, ENNReal.ofReal_zero,
          lintegral_zero, Finset.sum_const_zero, ENNReal.zero_lt_top]
  | false =>
    refine ⟨A₁, 0, le_rfl, fun y hy => ?_, ?_⟩
    · by_cases hyR : R ≤ y 1
      · have hsm := (Q.h_small (y 0 : FloerTime) (y 1) (hRQ.trans hyR)).2
        have hc0 : 0 ≤ floerCut (y 1 - R) := Real.smoothTransition.nonneg _
        have hc1 : floerCut (y 1 - R) ≤ 1 := Real.smoothTransition.le_one _
        have hdom : floerCut (y 1 - R) • A₁.log (y 0 : FloerTime) (m₁.stage.map.u ((y 0 : FloerTime), -(y 1))) ∈
            A₁.dom (y 0 : FloerTime) := by
          refine Q.hρ_dom _ _ ?_
          rw [norm_smul, Real.norm_of_nonneg hc0]
          nlinarith [Q.hρ_pos]
        change tail1MapFun m₁ A₁ R ((y 0 : FloerTime), -(y 1)) ∈ A₁.image (y 0 : FloerTime)
        simp only [tail1MapFun, if_pos (by linarith : -(y 1) ≤ -R), neg_neg]
        exact (A₁.log_exp _ _ hdom).1
      · have hloop : u.outward false y = q.loop (y 0 : FloerTime) :=
          tail1MapFun_eq_loop m₁ A₁ R (y 0 : FloerTime) (by simp only [Bool.false_eq_true, ↓reduceIte]; linarith)
        change u.outward false y ∈ A₁.image (y 0 : FloerTime)
        rw [hloop]
        simpa only [A₁.center] using (A₁.log_exp (y 0 : FloerTime) 0 (A₁.zero _)).1
    · have hf_tail : IsFloerTail k δ Q.N (m₁.stage.map.logAt false A₁) :=
        (isFloerTail_iff_bound _ _ _ _).2 Q.h_onEnd.2
      obtain ⟨M, hM0, hM⟩ := exists_floerCut_deriv_bound k
      have hsm_cut : ContDiff ℝ ∞ (fun x : ℝ => floerCut (x - R)) :=
        (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).comp
          (contDiff_id.sub contDiff_const)
      have hmul := floerTailNorm_smul_axis_le hM0 hsm_cut (hM R) hf_tail
      have hext := floerTailNorm_extend_left (N := 0) (M := Q.N) (ε := 1) Q.hN_nonneg zero_lt_one hmul.1
        (fun y hy => by
          have hc0 : floerCut (y 1 - R) = 0 := by
            unfold floerCut; exact Real.smoothTransition.zero_of_nonpos (by linarith)
          rw [hc0, zero_smul])
      have hae_eq : ∀ i, (fun y => u.logAt false A₁ y i) =ᵐ[volume.restrict (endStrip 0)]
          (fun y => (floerCut (y 1 - R) • m₁.stage.map.logAt false A₁ y) i) := fun i => by
        filter_upwards [ae_restrict_mem (isOpen_endStrip' 0).measurableSet] with y _
        by_cases hyR : R ≤ y 1
        · have hsm := (Q.h_small (y 0 : FloerTime) (y 1) (hRQ.trans hyR)).2
          have hc0 : 0 ≤ floerCut (y 1 - R) := Real.smoothTransition.nonneg _
          have hc1 : floerCut (y 1 - R) ≤ 1 := Real.smoothTransition.le_one _
          have hdom : floerCut (y 1 - R) • A₁.log (y 0 : FloerTime) (m₁.stage.map.u ((y 0 : FloerTime), -(y 1))) ∈
              A₁.dom (y 0 : FloerTime) := by
            refine Q.hρ_dom _ _ ?_
            rw [norm_smul, Real.norm_of_nonneg hc0]
            nlinarith [Q.hρ_pos]
          change A₁.log (y 0 : FloerTime) (tail1MapFun m₁ A₁ R ((y 0 : FloerTime), -(y 1))) i = _
          simp only [tail1MapFun, if_pos (by linarith : -(y 1) ≤ -R), neg_neg, (A₁.log_exp _ _ hdom).2]
          rfl
        · have hloop : u.outward false y = q.loop (y 0 : FloerTime) :=
            tail1MapFun_eq_loop m₁ A₁ R (y 0 : FloerTime) (by simp only [Bool.false_eq_true, ↓reduceIte]; linarith)
          have hc0 : floerCut (y 1 - R) = 0 := by
            unfold floerCut; exact Real.smoothTransition.zero_of_nonpos (by linarith)
          change A₁.log (y 0 : FloerTime) (u.outward false y) i =
            (floerCut (y 1 - R) • m₁.stage.map.logAt false A₁ y) i
          rw [hloop, A₁.log_center, hc0, zero_smul]
      obtain ⟨G, hG, hlt⟩ := hext.1
      exact ⟨G, fun i ab hab => ⟨(chartWeakDerivWord_congr _ _ (hae_eq i) _).2 (hG i ab hab).1,
        (hG i ab hab).2⟩, hlt⟩

/-- Negative-end tail cutoff stage `tail1Stage Q R hR : FloerStage T q q k δ 0`. -/
def tail1Stage {m₁ : FloerModelledDatum T p q k δ} {A₁ : FloerTube q}
    (Q : EndTailThreshold m₁ A₁) (R : ℝ) (hR : max Q.N 1 ≤ R) : FloerStage T q q k δ 0 where
  path := (constOrbitStage m₁ A₁).path
  small := (constOrbitStage m₁ A₁).small
  map := tail1Map Q R ((le_max_left _ _).trans hR)
  weighted := tail1Map_weighted Q hR
  left := fun _ _ => ⟨rfl, rfl⟩
  right := fun _ _ => ⟨rfl, rfl⟩

/-- `tail1Stage Q R hR` converges to `constOrbitStage m₁ A₁` in `FloerStage.standard T q q k δ 0`
as `R → ∞`. -/
theorem tail1Stage_eventually_mem_nhds {m₁ : FloerModelledDatum T p q k δ} {A₁ : FloerTube q}
    (Q : EndTailThreshold m₁ A₁)
    {V : Set (FloerStage T q q k δ 0)}
    (hV : V ∈ @nhds _ (FloerStage.standard T q q k δ 0) (constOrbitStage m₁ A₁)) :
    ∃ R₀ : ℝ, max Q.N 1 ≤ R₀ ∧ ∀ (R : ℝ) (hR : max Q.N 1 ≤ R), R₀ ≤ R → tail1Stage Q R hR ∈ V := by
  let sq := constOrbitStage m₁ A₁
  let f : ℝ → FloerStage T q q k δ 0 := fun R =>
    if h : max Q.N 1 ≤ R then tail1Stage Q R h else sq
  have htend : Tendsto f atTop (@nhds _ (FloerStage.standard T q q k δ 0) sq) := by
    have htop_eq := (floerTopologyAnalysis T q q k δ).2 0 (fun b => match b with | true => A₁ | false => A₁) 0 le_rfl
    rw [← htop_eq]
    letI : TopologicalSpace (FloerPair T q q) := TopologicalSpace.generateFrom
      {s | FloerBasic k δ (fun b => {match b with | true => A₁ | false => A₁}) 0 s}
    change Tendsto f atTop (@nhds _ (TopologicalSpace.induced FloerStage.view inferInstance) sq)
    rw [nhds_induced, Filter.tendsto_comap_iff, TopologicalSpace.nhds_generateFrom, tendsto_iInf]
    intro s
    rw [tendsto_iInf]
    rintro ⟨hs_mem, hs_basic⟩
    rw [tendsto_principal]
    cases hs_basic with
    | h a x j K _ _ ε _ =>
      refine Filter.Eventually.of_forall fun R => ?_
      change ∀ y ∈ K, ‖iteratedFDeriv ℝ j ((f R).path.hCoord x) y - iteratedFDeriv ℝ j (a.hCoord x) y‖ < ε
      have hp : (f R).path = sq.path := by dsimp only [f]; split_ifs <;> rfl
      rw [hp]; exact hs_mem
    | j a x v j K _ _ ε _ =>
      refine Filter.Eventually.of_forall fun R => ?_
      change ∀ y ∈ K, ‖iteratedFDeriv ℝ j ((f R).path.jCoord x v) y - iteratedFDeriv ℝ j (a.jCoord x v) y‖ < ε
      have hp : (f R).path = sq.path := by dsimp only [f]; split_ifs <;> rfl
      rw [hp]; exact hs_mem
    | core a _ x U hU hUc _ n e ε _ =>
      obtain ⟨M, hM⟩ := hUc.exists_bound_of_continuousOn
        (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.continuousOn
      filter_upwards [eventually_ge_atTop (max (max Q.N 1) (M + 2))] with R hR
      have hR1 : max Q.N 1 ≤ R := (le_max_left _ _).trans hR
      have hRM : M + 2 ≤ R := (le_max_right _ _).trans hR
      have hfR : f R = tail1Stage Q R hR1 := dif_pos hR1
      dsimp only [Function.comp_def, FloerStage.view]
      rw [hfR]
      have heq_cl : ∀ y ∈ closure U, (tail1Stage Q R hR1).map.outward true y = sq.map.outward true y := by
        intro y hy
        have hy1 : |y 1| ≤ M := by simpa only [Real.norm_eq_abs] using hM y hy
        exact tail1MapFun_eq_loop m₁ A₁ R (y 0 : FloerTime) (by simp only [↓reduceIte]; linarith [(abs_le.1 hy1).1])
      refine ⟨fun y hy => by rw [heq_cl y hy]; exact hs_mem.1 hy, fun i => ?_⟩
      have hcoord_eq : (fun y => (tail1Stage Q R hR1).map.coord x e y i - a.coord x e y i) =ᵐ[volume.restrict U]
          (fun y => sq.map.coord x e y i - a.coord x e y i) := by
        filter_upwards [ae_restrict_mem hU.measurableSet] with y hy
        simp only [FloerCylinderMap.coord, heq_cl y (subset_closure hy)]
      have heq_enorm : chartSobolevENorm U k 2 (fun y => (tail1Stage Q R hR1).map.coord x e y i - a.coord x e y i) =
          chartSobolevENorm U k 2 (fun y => sq.map.coord x e y i - a.coord x e y i) := by
        unfold chartSobolevENorm chartSobolevNormPow
        congr 1
        exact le_antisymm
          (le_iInf₂ fun G hG => iInf₂_le G fun ab hab =>
            ⟨(chartWeakDerivWord_congr _ _ hcoord_eq _).2 (hG ab hab).1, (hG ab hab).2⟩)
          (le_iInf₂ fun G hG => iInf₂_le G fun ab hab =>
            ⟨(chartWeakDerivWord_congr _ _ hcoord_eq _).1 (hG ab hab).1, (hG ab hab).2⟩)
      rw [heq_enorm]
      exact hs_mem.2 i
    | tail a _ b B hB N hN _ ε hε =>
      cases b with
      | true =>
        have hBA : B = A₁ := Set.mem_singleton_iff.1 hB
        subst B
        filter_upwards [eventually_ge_atTop (max Q.N 1)] with R hR
        have hfR : f R = tail1Stage Q R hR := dif_pos hR
        dsimp only [Function.comp_def, FloerStage.view]
        rw [hfR]
        have heq_pos : ∀ y : PlaneCoord, N ≤ y 1 → (tail1Stage Q R hR).map.outward true y = sq.map.outward true y :=
          fun y hy => tail1MapFun_eq_loop m₁ A₁ R (y 0 : FloerTime) (by simp only [↓reduceIte]; linarith [le_max_right Q.N 1])
        refine ⟨fun y hy => by rw [heq_pos y hy]; exact hs_mem.1 y hy, ?_⟩
        obtain ⟨G, hG, hlt⟩ := hs_mem.2
        refine ⟨G, fun i ab hab => ?_, hlt⟩
        have hae : (fun y => ((tail1Stage Q R hR).map.logAt true A₁ y - a.logAt true A₁ y) i) =ᵐ[volume.restrict (endStrip N)]
            (fun y => (sq.map.logAt true A₁ y - a.logAt true A₁ y) i) := by
          filter_upwards [ae_restrict_mem (isOpen_endStrip' N).measurableSet] with y hy
          simp only [Pi.sub_apply, FloerCylinderMap.logAt, heq_pos y (show N < y 1 from hy).le]
        exact ⟨(chartWeakDerivWord_congr _ _ hae _).2 (hG i ab hab).1, (hG i ab hab).2⟩
      | false =>
        have hBA : B = A₁ := Set.mem_singleton_iff.1 hB
        subst B
        obtain ⟨G₀, hG₀, hlt₀⟩ := hs_mem.2
        -- `floerTailJetPow G₀ < ENNReal.ofReal (ε^2)`, so pick `r₁ < ε` with `floerTailJetPow G₀ < ofReal (r₁^2)`!
        have hlt_real : (floerTailJetPow k δ N G₀).toReal < ε ^ 2 := by
          have hne : floerTailJetPow k δ N G₀ ≠ ⊤ := (lt_trans hlt₀ ENNReal.ofReal_lt_top).ne
          have h1 := (ENNReal.toReal_lt_toReal hne ENNReal.ofReal_ne_top).2 hlt₀
          rwa [ENNReal.toReal_ofReal (sq_nonneg ε)] at h1
        let r₁ : ℝ := (Real.sqrt (floerTailJetPow k δ N G₀).toReal + ε) / 2
        have hr₁_pos : 0 < r₁ := by dsimp [r₁]; linarith [Real.sqrt_nonneg (floerTailJetPow k δ N G₀).toReal]
        have hr₁_lt : r₁ < ε := by
          have hsq : Real.sqrt (floerTailJetPow k δ N G₀).toReal < ε := by
            rw [← Real.sqrt_sq hε.le]
            exact Real.sqrt_lt_sqrt ENNReal.toReal_nonneg hlt_real
          dsimp [r₁]; linarith
        let r₂ : ℝ := ε - r₁
        have hr₂_pos : 0 < r₂ := by dsimp [r₂]; linarith
        have hbd₀ : FloerTailBound k δ N (fun y => sq.map.logAt false A₁ y - a.logAt false A₁ y)
            (ENNReal.ofReal (r₁ ^ 2)) := by
          refine ⟨G₀, hG₀, ?_⟩
          have hne : floerTailJetPow k δ N G₀ ≠ ⊤ := (lt_trans hlt₀ ENNReal.ofReal_lt_top).ne
          change floerTailJetPow k δ N G₀ < ENNReal.ofReal (r₁ ^ 2)
          rw [← ENNReal.ofReal_toReal hne]
          refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
          have hsq : Real.sqrt (floerTailJetPow k δ N G₀).toReal < r₁ := by
            have h1 : Real.sqrt (floerTailJetPow k δ N G₀).toReal < ε := by
              rw [← Real.sqrt_sq hε.le]; exact Real.sqrt_lt_sqrt ENNReal.toReal_nonneg hlt_real
            dsimp [r₁]; linarith
          have h2 := pow_lt_pow_left₀ hsq (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
          rwa [Real.sq_sqrt ENNReal.toReal_nonneg] at h2
        have hf_tail : IsFloerTail k δ Q.N (m₁.stage.map.logAt false A₁) :=
          (isFloerTail_iff_bound _ _ _ _).2 Q.h_onEnd.2
        have htend_cut := floerTailNorm_floerCut_tendsto_zero hf_tail
        have hev_cut := (Metric.tendsto_nhds.1 htend_cut) r₂ hr₂_pos
        filter_upwards [hev_cut, eventually_ge_atTop (max (max Q.N 1) N)] with R hR_cut hR_ge
        have hR1 : max Q.N 1 ≤ R := (le_max_left _ _).trans hR_ge
        have hRQ : Q.N ≤ R := (le_max_left _ _).trans hR1
        have hRN : N ≤ R := (le_max_right _ _).trans hR_ge
        have hfR : f R = tail1Stage Q R hR1 := dif_pos hR1
        dsimp only [Function.comp_def, FloerStage.view]
        rw [hfR]
        rw [Real.dist_eq, sub_zero, abs_of_nonneg floerTailNorm_nonneg] at hR_cut
        have hin : (tail1Stage Q R hR1).map.inTube false A₁ N := fun y hy => by
          by_cases hyR : R ≤ y 1
          · have hsm := (Q.h_small (y 0 : FloerTime) (y 1) (hRQ.trans hyR)).2
            have hc0 : 0 ≤ floerCut (y 1 - R) := Real.smoothTransition.nonneg _
            have hc1 : floerCut (y 1 - R) ≤ 1 := Real.smoothTransition.le_one _
            have hdom : floerCut (y 1 - R) • A₁.log (y 0 : FloerTime) (m₁.stage.map.u ((y 0 : FloerTime), -(y 1))) ∈
                A₁.dom (y 0 : FloerTime) := by
              refine Q.hρ_dom _ _ ?_; rw [norm_smul, Real.norm_of_nonneg hc0]; nlinarith [Q.hρ_pos]
            change tail1MapFun m₁ A₁ R ((y 0 : FloerTime), -(y 1)) ∈ A₁.image (y 0 : FloerTime)
            simp only [tail1MapFun, if_pos (by linarith : -(y 1) ≤ -R), neg_neg]
            exact (A₁.log_exp _ _ hdom).1
          · have hloop : (tail1Stage Q R hR1).map.outward false y = q.loop (y 0 : FloerTime) :=
              tail1MapFun_eq_loop m₁ A₁ R (y 0 : FloerTime) (by simp only [Bool.false_eq_true, ↓reduceIte]; linarith)
            change (tail1Stage Q R hR1).map.outward false y ∈ A₁.image (y 0 : FloerTime)
            rw [hloop]; simpa only [A₁.center] using (A₁.log_exp (y 0 : FloerTime) 0 (A₁.zero _)).1
        refine ⟨hin, ?_⟩
        -- Bound `(tail1.logAt - sq.logAt)` on `endStrip N` by `r₂`
        obtain ⟨M_c, hMc0, hMc⟩ := exists_floerCut_deriv_bound k
        have hsm_cut : ContDiff ℝ ∞ (fun x : ℝ => floerCut (x - R)) :=
          (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).comp
            (contDiff_id.sub contDiff_const)
        have hmul := floerTailNorm_smul_axis_le hMc0 hsm_cut (hMc R) hf_tail
        have hdiff_tail : IsFloerTail k δ N (fun y => (tail1Stage Q R hR1).map.logAt false A₁ y -
            sq.map.logAt false A₁ y) ∧
            floerTailNorm k δ N (fun y => (tail1Stage Q R hR1).map.logAt false A₁ y -
              sq.map.logAt false A₁ y) < r₂ := by
          have hcut_N : IsFloerTail k δ N (fun y => floerCut (y 1 - R) • m₁.stage.map.logAt false A₁ y) ∧
              floerTailNorm k δ N (fun y => floerCut (y 1 - R) • m₁.stage.map.logAt false A₁ y) ≤
                floerTailNorm k δ Q.N (fun y => floerCut (y 1 - R) • m₁.stage.map.logAt false A₁ y) := by
            by_cases hQN : Q.N ≤ N
            · obtain ⟨G₁, hG₁, hlt₁⟩ := hmul.1
              have hsub_s : endStrip N ⊆ endStrip Q.N := fun y hy => lt_of_le_of_lt hQN hy
              have hsub_p : endPeriod N ⊆ endPeriod Q.N := fun y hy => ⟨hy.1, hy.2.1, hQN.trans hy.2.2⟩
              have hres := floerTailNorm_le_of_forall_jet (C := 1) zero_le_one hmul.1 fun G hG _ =>
                ⟨G, fun i ab hab => ⟨ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap.word_restrict
                  (isOpen_endStrip' N) (isOpen_endStrip' Q.N) hsub_s _ _ _ (hG i ab hab).1,
                  (hG i ab hab).2.1, (hG i ab hab).2.2.mono_measure (Measure.restrict_mono hsub_s le_rfl)⟩,
                  by simp only [one_pow, ENNReal.ofReal_one, one_mul]
                     exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => lintegral_mono_set hsub_p⟩
              simpa only [one_mul] using hres
            · push_neg at hQN
              exact floerTailNorm_extend_left (ε := 1) hQN.le zero_lt_one hmul.1 (fun y hy => by
                have hc0 : floerCut (y 1 - R) = 0 := by
                  unfold floerCut; exact Real.smoothTransition.zero_of_nonpos (by linarith)
                rw [hc0, zero_smul])
          have hae : ∀ i, (fun y => ((tail1Stage Q R hR1).map.logAt false A₁ y - sq.map.logAt false A₁ y) i) =ᵐ[volume.restrict (endStrip N)]
              (fun y => (floerCut (y 1 - R) • m₁.stage.map.logAt false A₁ y) i) := fun i => by
            filter_upwards [ae_restrict_mem (isOpen_endStrip' N).measurableSet] with y _
            have hsq0 : sq.map.logAt false A₁ y = 0 := by
              change A₁.log (y 0 : FloerTime) (q.loop (y 0 : FloerTime)) = 0; exact A₁.log_center _
            simp only [Pi.sub_apply, hsq0, Pi.zero_apply, sub_zero]
            by_cases hyR : R ≤ y 1
            · have hsm := (Q.h_small (y 0 : FloerTime) (y 1) (hRQ.trans hyR)).2
              have hc0 : 0 ≤ floerCut (y 1 - R) := Real.smoothTransition.nonneg _
              have hc1 : floerCut (y 1 - R) ≤ 1 := Real.smoothTransition.le_one _
              have hdom : floerCut (y 1 - R) • A₁.log (y 0 : FloerTime) (m₁.stage.map.u ((y 0 : FloerTime), -(y 1))) ∈
                  A₁.dom (y 0 : FloerTime) := by
                refine Q.hρ_dom _ _ ?_; rw [norm_smul, Real.norm_of_nonneg hc0]; nlinarith [Q.hρ_pos]
              change A₁.log (y 0 : FloerTime) (tail1MapFun m₁ A₁ R ((y 0 : FloerTime), -(y 1))) i = _
              simp only [tail1MapFun, if_pos (by linarith : -(y 1) ≤ -R), neg_neg, (A₁.log_exp _ _ hdom).2]
              rfl
            · have hloop : (tail1Stage Q R hR1).map.outward false y = q.loop (y 0 : FloerTime) :=
                tail1MapFun_eq_loop m₁ A₁ R (y 0 : FloerTime) (by simp only [Bool.false_eq_true, ↓reduceIte]; linarith)
              have hc0 : floerCut (y 1 - R) = 0 := by
                unfold floerCut; exact Real.smoothTransition.zero_of_nonpos (by linarith)
              change A₁.log (y 0 : FloerTime) ((tail1Stage Q R hR1).map.outward false y) i =
                (floerCut (y 1 - R) • m₁.stage.map.logAt false A₁ y) i
              rw [hloop, A₁.log_center, hc0, zero_smul]
          have h1 := floerTailNorm_le_of_forall_jet (C := 1) zero_le_one hcut_N.1 fun G hG _ =>
            ⟨G, fun i ab hab => ⟨(chartWeakDerivWord_congr _ _ (hae i) _).2 (hG i ab hab).1, (hG i ab hab).2⟩,
              by simp only [one_pow, ENNReal.ofReal_one, one_mul, le_refl]⟩
          rw [one_mul] at h1
          exact ⟨h1.1, lt_of_le_of_lt (h1.2.trans hcut_N.2) hR_cut⟩
        have hbd1 := floerTailBound_of_norm_lt hr₂_pos hdiff_tail.1 hdiff_tail.2
        have hsum := floerTailBound_add_sq hr₁_pos hr₂_pos hbd₀ hbd1
        have hr12 : r₁ + r₂ = ε := by dsimp [r₂]; ring
        rw [hr12] at hsum
        have hfn : (fun y => (sq.map.logAt false A₁ y - a.logAt false A₁ y) +
            ((tail1Stage Q R hR1).map.logAt false A₁ y - sq.map.logAt false A₁ y)) =
            fun y => (tail1Stage Q R hR1).map.logAt false A₁ y - a.logAt false A₁ y := by
          ext y i; simp only [Pi.add_apply, Pi.sub_apply]; ring
        rwa [hfn] at hsum
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 (htend.eventually hV)
  refine ⟨max (max Q.N 1) R₀, le_max_left _ _, fun R hR hle => ?_⟩
  have hmem := hR₀ R ((le_max_right _ _).trans hle)
  simpa only [f, dif_pos hR] using hmem

/-! ### 2. Positive-end tail cutoff stage `tail2Stage` for `m₂` -/

/-- Pointwise formula for the positive-end tail cutoff map `tail2MapFun`:
equals `q.loop t` for `s ≤ R + 1` and `m₂.u (t, s)` for `s ≥ R + 2`. -/
def tail2MapFun (m₂ : FloerModelledDatum T q r k δ) (A₁ : FloerTube q) (R : ℝ)
    (z : FloerTime × ℝ) : T.M :=
  if R ≤ z.2 then A₁.exp z.1 (floerCut (z.2 - R) • A₁.log z.1 (m₂.stage.map.u z))
  else q.loop z.1

theorem tail2MapFun_eq_loop (m₂ : FloerModelledDatum T q r k δ) (A₁ : FloerTube q) (R : ℝ)
    (t : FloerTime) {s : ℝ} (hs : s ≤ R + 1) :
    tail2MapFun m₂ A₁ R (t, s) = q.loop t := by
  unfold tail2MapFun
  split_ifs with h
  · have hc0 : floerCut (s - R) = 0 := by
      unfold floerCut; exact Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [hc0, zero_smul, A₁.center]
  · rfl

theorem tail2MapFun_eq_m₂ {m₂ : FloerModelledDatum T q r k δ} {A₁ : FloerTube q}
    (Q : PosEndTailThreshold m₂ A₁) {R : ℝ} (hR : Q.N ≤ R) (t : FloerTime) {s : ℝ}
    (hs : R + 2 ≤ s) :
    tail2MapFun m₂ A₁ R (t, s) = m₂.stage.map.u (t, s) := by
  unfold tail2MapFun
  rw [if_pos (by linarith)]
  have hc1 : floerCut (s - R) = 1 := by
    unfold floerCut; exact Real.smoothTransition.one_of_one_le (by linarith)
  rw [hc1, one_smul]
  have hmem := (Q.h_small t s (by linarith)).1
  exact (A₁.exp_log t _ hmem).2

private theorem continuous_tail2MapFun {m₂ : FloerModelledDatum T q r k δ} {A₁ : FloerTube q}
    (Q : PosEndTailThreshold m₂ A₁) {R : ℝ} (hR : Q.N ≤ R) :
    Continuous (tail2MapFun m₂ A₁ R) := by
  have hid_oq : IsOpenQuotientMap (id : ℝ → ℝ) := ⟨Function.surjective_id, continuous_id, IsOpenMap.id⟩
  have hquot : Topology.IsQuotientMap (fun z : ℝ × ℝ => ((z.1 : FloerTime), z.2)) :=
    (QuotientAddGroup.isOpenQuotientMap_mk.prodMap hid_oq).isQuotientMap
  rw [hquot.continuous_iff]
  rw [continuous_iff_continuousAt]
  rintro ⟨r₀, s₀⟩
  by_cases h1 : s₀ < R + 1
  · have hopen : IsOpen {z : ℝ × ℝ | z.2 < R + 1} := isOpen_lt continuous_snd continuous_const
    have hev : (fun z : ℝ × ℝ => tail2MapFun m₂ A₁ R ((z.1 : FloerTime), z.2)) =ᶠ[𝓝 (r₀, s₀)]
        fun z => q.loop (z.1 : FloerTime) := by
      filter_upwards [hopen.mem_nhds h1] with z hz
      exact tail2MapFun_eq_loop m₂ A₁ R (z.1 : FloerTime) hz.le
    change ContinuousAt (fun z : ℝ × ℝ => tail2MapFun m₂ A₁ R ((z.1 : FloerTime), z.2)) (r₀, s₀)
    rw [continuousAt_congr hev]
    letI := T.σ.manifold
    exact (q.smooth.continuous.comp continuous_fst).continuousAt
  · have hgt : R < s₀ := by linarith
    have hopen : IsOpen {z : ℝ × ℝ | R < z.2} := isOpen_lt continuous_const continuous_snd
    let g : ℝ × ℝ → Fin A₁.n → ℝ := fun z =>
      floerCut (z.2 - R) • A₁.log (z.1 : FloerTime) (m₂.stage.map.u ((z.1 : FloerTime), z.2))
    have hev : (fun z : ℝ × ℝ => tail2MapFun m₂ A₁ R ((z.1 : FloerTime), z.2)) =ᶠ[𝓝 (r₀, s₀)]
        fun z => A₁.exp (z.1 : FloerTime) (g z) := by
      filter_upwards [hopen.mem_nhds hgt] with z hz
      simp only [tail2MapFun, if_pos (le_of_lt hz), g]
    change ContinuousAt (fun z : ℝ × ℝ => tail2MapFun m₂ A₁ R ((z.1 : FloerTime), z.2)) (r₀, s₀)
    rw [continuousAt_congr hev]
    have hlog : ContinuousOn (fun z : ℝ × ℝ =>
        A₁.log (z.1 : FloerTime) (m₂.stage.map.u ((z.1 : FloerTime), z.2))) {z : ℝ × ℝ | R < z.2} :=
      A₁.smoothLog.continuousOn.comp
        (continuous_fst.prod_mk (m₂.stage.map.u.continuous.comp
          ((QuotientAddGroup.continuous_mk.comp continuous_fst).prod_mk continuous_snd))).continuousOn
        fun z hz => (Q.h_small (z.1 : FloerTime) z.2 (by linarith [show R < z.2 from hz])).1
    have hcut_c : Continuous (fun z : ℝ × ℝ => floerCut (z.2 - R)) :=
      (Real.smoothTransition.contDiff (n := 1) |>.comp (contDiff_id.sub contDiff_const)).continuous.comp
        (continuous_snd.sub continuous_const)
    have hg_c : ContinuousOn g {z : ℝ × ℝ | R < z.2} := hcut_c.continuousOn.smul hlog
    have hdom : ∀ z ∈ {z : ℝ × ℝ | R < z.2}, g z ∈ A₁.dom (z.1 : FloerTime) := fun z hz => by
      have hsm := (Q.h_small (z.1 : FloerTime) z.2 (by linarith [show R < z.2 from hz])).2
      have hc0 : 0 ≤ floerCut (z.2 - R) := Real.smoothTransition.nonneg _
      have hc1 : floerCut (z.2 - R) ≤ 1 := Real.smoothTransition.le_one _
      refine Q.hρ_dom _ _ ?_
      change ‖floerCut (z.2 - R) • A₁.log (z.1 : FloerTime) (m₂.stage.map.u ((z.1 : FloerTime), z.2))‖ ≤ Q.ρ
      rw [norm_smul, Real.norm_of_nonneg hc0]
      nlinarith [Q.hρ_pos]
    exact (A₁.smoothExp.continuousOn.comp (continuousOn_fst.prod hg_c) hdom).continuousAt
      (hopen.mem_nhds hgt)

/-- Positive-end tail cutoff `FloerCylinderMap T q q`. -/
def tail2Map {m₂ : FloerModelledDatum T q r k δ} {A₁ : FloerTube q}
    (Q : PosEndTailThreshold m₂ A₁) (R : ℝ) (hR : Q.N ≤ R) : FloerCylinderMap T q q where
  u := ⟨tail2MapFun m₂ A₁ R, continuous_tail2MapFun Q hR⟩
  negative := by
    intro W _ hWdiag
    refine eventually_atBot.2 ⟨R + 1, fun s hs t => ?_⟩
    simpa only [ContinuousMap.coe_mk, tail2MapFun_eq_loop m₂ A₁ R (unitCircleToAngle.symm t) hs] using
      hWdiag t
  positive := by
    intro W hW hWdiag
    filter_upwards [m₂.stage.map.positive W hW hWdiag, eventually_ge_atTop (R + 2)] with s hs hs2 t
    simpa only [ContinuousMap.coe_mk, tail2MapFun_eq_m₂ Q hR (unitCircleToAngle.symm t) hs2] using hs t

theorem tail2Map_weighted {m₂ : FloerModelledDatum T q r k δ} {A₁ : FloerTube q}
    (Q : PosEndTailThreshold m₂ A₁) {R : ℝ} (hR : max Q.N 1 ≤ R) :
    (tail2Map Q R ((le_max_left _ _).trans hR)).weighted k δ := by
  letI := T.σ.manifold
  letI := T.σ.finite
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  have hRQ : Q.N ≤ R := (le_max_left _ _).trans hR
  have hR1 : 1 ≤ R := (le_max_right _ _).trans hR
  have hδ0 : 0 ≤ δ := m₂.stage.small.2.1.le
  let u := tail2Map Q R hRQ
  have hloc : u.localW k := by
    intro x V hV hVc hpatch n e j
    refine isChartSobolev_of_compact_local hV hVc fun y₀ hy₀ => ?_
    by_cases hy_lo : y₀ 1 < R + 1
    · obtain ⟨r₀, hr₀, hball_lo⟩ := Metric.isOpen_iff.1
        (isOpen_lt (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous continuous_const) y₀ hy_lo
      have hsrc : u.outward true y₀ ∈ (extChartAt T.I x).source := hpatch hy₀
      obtain ⟨r₁, hr₁, hball_src⟩ := Metric.isOpen_iff.1
        ((isOpen_extChartAt_source x).preimage (Tube.outward_cont u true)) y₀ hsrc
      let r : ℝ := min r₀ r₁ / 2
      have hr : 0 < r := by positivity
      have hB_lo : ∀ y ∈ closure (ball y₀ r), y 1 < R + 1 := fun y hy => by
        rw [closure_ball y₀ hr.ne'] at hy
        exact hball_lo (Metric.mem_ball.2 ((Metric.mem_closedBall.1 hy).trans_lt (by
          dsimp [r]; linarith [min_le_left r₀ r₁])))
      have hB_src : closure (ball y₀ r) ⊆ u.outward true ⁻¹' (extChartAt T.I x).source := fun y hy => by
        rw [closure_ball y₀ hr.ne'] at hy
        exact hball_src (Metric.mem_ball.2 ((Metric.mem_closedBall.1 hy).trans_lt (by
          dsimp [r]; linarith [min_le_right r₀ r₁])))
      have heq_const : ∀ y ∈ closure (ball y₀ r), u.outward true y = (constOrbitMap q).outward true y :=
        fun y hy => tail2MapFun_eq_loop m₂ A₁ R (y 0 : FloerTime) (hB_lo y hy).le
      have hsob_c : IsChartSobolev (ball y₀ r) k 2 (fun y => (constOrbitMap q).coord x e y j) :=
        (constOrbitMap_weighted q A₁ k δ).1 x (ball y₀ r) isOpen_ball
          (isCompact_closedBall y₀ r |>.of_isClosed_subset isClosed_closure (by rw [closure_ball y₀ hr.ne']))
          (fun y hy => by rw [← heq_const y hy]; exact hB_src hy) n e j
      obtain ⟨G, hG⟩ := hsob_c
      refine ⟨ball y₀ r, isOpen_ball, mem_ball_self hr, G, fun ab hab => ?_⟩
      refine ⟨(chartWeakDerivWord_congr _ _ ?_ _).2 (hG ab hab).1, (hG ab hab).2⟩
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
      simp only [FloerCylinderMap.coord, heq_const y (subset_closure hy)]
    · have hy_hi : R + 1 / 2 < y₀ 1 := by linarith
      obtain ⟨r₀, hr₀, hball_hi⟩ := Metric.isOpen_iff.1
        (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous) y₀ hy_hi
      have hsrc : u.outward true y₀ ∈ (extChartAt T.I x).source := hpatch hy₀
      obtain ⟨r₁, hr₁, hball_src⟩ := Metric.isOpen_iff.1
        ((isOpen_extChartAt_source x).preimage (Tube.outward_cont u true)) y₀ hsrc
      let r : ℝ := min r₀ r₁ / 2
      have hr : 0 < r := by positivity
      let U₀ : Set PlaneCoord := ball y₀ (3 * r / 2)
      let B₀ : Set PlaneCoord := ball y₀ r
      have hU₀_hi : ∀ y ∈ closure U₀, R + 1 / 2 < y 1 := fun y hy => by
        rw [closure_ball y₀ (by positivity)] at hy
        exact hball_hi (Metric.mem_ball.2 ((Metric.mem_closedBall.1 hy).trans_lt (by
          dsimp [r]; linarith [min_le_left r₀ r₁])))
      have hU₀_src : ∀ y ∈ closure U₀, u.outward true y ∈ (extChartAt T.I x).source := fun y hy => by
        rw [closure_ball y₀ (by positivity)] at hy
        exact hball_src (Metric.mem_ball.2 ((Metric.mem_closedBall.1 hy).trans_lt (by
          dsimp [r]; linarith [min_le_right r₀ r₁])))
      let v : PlaneCoord → Fin A₁.n → ℝ := fun y =>
        floerCut (y 1 - R) • m₂.stage.map.logAt true A₁ y
      have hv_eq : ∀ y ∈ closure U₀, u.outward true y = A₁.exp (y 0 : FloerTime) (v y) := fun y hy => by
        have hgt : R < y 1 := by linarith [hU₀_hi y hy]
        change tail2MapFun m₂ A₁ R ((y 0 : FloerTime), y 1) = _
        simp only [tail2MapFun, if_pos hgt.le, v, FloerCylinderMap.logAt, FloerCylinderMap.outward,
          ↓reduceIte]
      have hv_sob : IsChartSobolevVec U₀ k 2 v := by
        have hU₀_cpt : IsCompact (closure U₀) :=
          isCompact_closedBall _ _ |>.of_isClosed_subset isClosed_closure (by rw [closure_ball y₀ (by positivity)])
        have hU₀_sub : closure U₀ ⊆ endStrip Q.N := fun y hy => by
          change Q.N < y 1; linarith [hU₀_hi y hy]
        have hlog_sob : IsChartSobolevVec U₀ k 2 (m₂.stage.map.logAt true A₁) :=
          fun i => isChartSobolev_of_tail hδ0 Q.hN_nonneg Q.h_onEnd.2 isOpen_ball hU₀_cpt hU₀_sub i
        have hcut_cd : ContDiff ℝ ∞ (fun y : PlaneCoord => floerCut (y 1 - R)) :=
          (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).comp
            ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff.sub contDiff_const)
        exact isChartSobolevVec_smul_smooth isOpen_ball hU₀_cpt hcut_cd hlog_sob
      let W : Set (ℝ × (Fin A₁.n → ℝ)) :=
        {z | z.2 ∈ A₁.dom (z.1 : FloerTime) ∧ A₁.exp (z.1 : FloerTime) z.2 ∈ (extChartAt T.I x).source}
      have hW_open : IsOpen W :=
        A₁.smoothExp.continuousOn.isOpen_inter_preimage A₁.openDom (isOpen_extChartAt_source x)
      let Φ : ℝ × (Fin A₁.n → ℝ) → ℝ := fun z =>
        e (extChartAt T.I x (A₁.exp (z.1 : FloerTime) z.2)) j
      have hΦ_sm : ContDiffOn ℝ ∞ Φ W := by
        have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin A₁.n → ℝ)) 𝓘(ℝ, T.E) ∞
            (fun z : ℝ × (Fin A₁.n → ℝ) => extChartAt T.I x (A₁.exp (z.1 : FloerTime) z.2)) W :=
          contMDiffOn_extChartAt.comp (A₁.smoothExp.mono fun _ hz => hz.1)
            fun _ hz => by simpa [extChartAt_source] using hz.2
        have h2 : ContDiffOn ℝ ∞
            (fun z : ℝ × (Fin A₁.n → ℝ) => extChartAt T.I x (A₁.exp (z.1 : FloerTime) z.2)) W := by
          have h := (contMDiffOn_iff.1 h1).2 0 0
          simpa [extChartAt_model_space_eq_id] using h
        exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).comp
          e.toContinuousLinearMap).contDiff.comp_contDiffOn h2
      have hv_cont : ContinuousOn v (closure U₀) := by
        have hlog_c : ContinuousOn (fun y : PlaneCoord =>
            A₁.log (y 0 : FloerTime) (m₂.stage.map.u ((y 0 : FloerTime), y 1))) (closure U₀) :=
          A₁.smoothLog.continuousOn.comp
            ((EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.prod_mk
              (Tube.outward_cont m₂.stage.map true)).continuousOn
            fun y hy => (Q.h_small (y 0 : FloerTime) (y 1) (by linarith [hU₀_hi y hy])).1
        have hcut_c : Continuous (fun y : PlaneCoord => floerCut (y 1 - R)) :=
          (Real.smoothTransition.contDiff (n := 1) |>.comp (contDiff_id.sub contDiff_const)).continuous.comp
            ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.sub continuous_const)
        exact hcut_c.continuousOn.smul hlog_c
      let K : Set (ℝ × (Fin A₁.n → ℝ)) := (fun y : PlaneCoord => (y 0, v y)) '' closure U₀
      have hK_cpt : IsCompact K :=
        (isCompact_closedBall _ _ |>.of_isClosed_subset isClosed_closure
          (by rw [closure_ball y₀ (by positivity)])).image_of_continuousOn
          ((EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.continuousOn.prod hv_cont)
      have hKW : K ⊆ W := by
        rintro _ ⟨y, hy, rfl⟩
        have hsm := (Q.h_small (y 0 : FloerTime) (y 1) (by linarith [hU₀_hi y hy])).2
        have hc0 : 0 ≤ floerCut (y 1 - R) := Real.smoothTransition.nonneg _
        have hc1 : floerCut (y 1 - R) ≤ 1 := Real.smoothTransition.le_one _
        have hv_dom : v y ∈ A₁.dom (y 0 : FloerTime) := by
          refine Q.hρ_dom _ _ ?_
          change ‖floerCut (y 1 - R) • A₁.log (y 0 : FloerTime) (m₂.stage.map.u ((y 0 : FloerTime), y 1))‖ ≤ Q.ρ
          rw [norm_smul, Real.norm_of_nonneg hc0]
          nlinarith [Q.hρ_pos]
        exact ⟨hv_dom, by rw [← hv_eq y hy]; exact hU₀_src y hy⟩
      have hBU : IsChartRelCompact B₀ U₀ :=
        ⟨isCompact_closedBall y₀ r |>.of_isClosed_subset isClosed_closure (by rw [closure_ball y₀ hr.ne']),
          fun y hy => by
            rw [closure_ball y₀ hr.ne'] at hy
            exact Metric.mem_ball.2 ((Metric.mem_closedBall.1 hy).trans_lt (by linarith))⟩
      let Φv : ℝ × (Fin A₁.n → ℝ) → Fin 1 → ℝ := fun z _ => Φ z
      have hΦv_sm : ContDiffOn ℝ ∞ Φv W :=
        contDiffOn_pi.2 fun _ => hΦ_sm
      have hRne : (∑ i : Fin A₁.n, chartSobolevENorm U₀ k 2 (fun y => v y i)) ≠ ⊤ :=
        ENNReal.sum_ne_top.2 fun i _ =>
          FloerLinearization.Continuity.Norms.TgtPatch.enorm_ne isOpen_ball (hv_sob i)
      obtain ⟨_, _, hcomp⟩ := compositionGeneralBound A₁.n 1 k (le_trans (by norm_num) m₂.stage.small.1)
        U₀ B₀ isOpen_ball isOpen_ball hBU W K
        hW_open hK_cpt hKW Φv hΦv_sm (∑ i : Fin A₁.n, chartSobolevENorm U₀ k 2 (fun y => v y i)) hRne
      have hres := (hcomp v (hv_cont.mono subset_closure) (fun y hy => ⟨y, subset_closure hy, rfl⟩) le_rfl).1
      obtain ⟨G, hG⟩ := hres 0
      refine ⟨B₀, isOpen_ball, mem_ball_self hr, G, fun ab hab => ?_⟩
      refine ⟨(chartWeakDerivWord_congr _ _ ?_ _).2 (hG ab hab).1, (hG ab hab).2⟩
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
      have hy_cl : y ∈ closure U₀ := subset_closure (hBU.2 (subset_closure hy))
      simp only [FloerCylinderMap.coord, Φv, Φ, hv_eq y hy_cl]
  refine ⟨hloc, fun b => ?_⟩
  cases b with
  | false =>
    refine ⟨A₁, 0, le_rfl, fun y hy => ?_, ?_⟩
    · have hloop : u.outward false y = q.loop (y 0 : FloerTime) :=
        tail2MapFun_eq_loop m₂ A₁ R (y 0 : FloerTime) (by simp only [Bool.false_eq_true, ↓reduceIte]; linarith [show (0 : ℝ) ≤ y 1 from hy])
      change u.outward false y ∈ A₁.image (y 0 : FloerTime)
      rw [hloop]
      simpa only [A₁.center] using (A₁.log_exp (y 0 : FloerTime) 0 (A₁.zero _)).1
    · refine ⟨fun _ _ _ => 0, fun i ab _ => ⟨?_, fun _ => rfl, aestronglyMeasurable_const⟩, ?_⟩
      · have h0 : (fun y : PlaneCoord => u.logAt false A₁ y i) =ᵐ[volume.restrict (endStrip 0)] fun _ => 0 := by
          filter_upwards [ae_restrict_mem (isOpen_endStrip' 0).measurableSet] with y hy
          have hloop : u.outward false y = q.loop (y 0 : FloerTime) :=
            tail2MapFun_eq_loop m₂ A₁ R (y 0 : FloerTime) (by simp only [Bool.false_eq_true, ↓reduceIte]; linarith [show (0 : ℝ) < y 1 from hy])
          change A₁.log (y 0 : FloerTime) (u.outward false y) i = 0
          rw [hloop, A₁.log_center]; rfl
        refine (chartWeakDerivWord_congr _ _ h0 _).2 ?_
        clear h0
        change chartWeakDerivWord (endStrip 0) (chartDirectionWord ab) (fun _ => 0) (fun _ => 0)
        induction (chartDirectionWord ab) with
        | nil => exact EventuallyEq.rfl
        | cons d w ih =>
          exact ⟨fun _ => 0, ih,
            fun _ _ => ⟨endStrip 0, self_mem_nhdsWithin, integrableOn_zero⟩,
            fun _ _ => ⟨endStrip 0, self_mem_nhdsWithin, integrableOn_zero⟩,
            fun _ _ => by simp⟩
      · simp only [zero_pow (by norm_num : 2 ≠ 0), zero_mul, ENNReal.ofReal_zero,
          lintegral_zero, Finset.sum_const_zero, ENNReal.zero_lt_top]
  | true =>
    refine ⟨A₁, 0, le_rfl, fun y hy => ?_, ?_⟩
    · by_cases hyR : R ≤ y 1
      · have hsm := (Q.h_small (y 0 : FloerTime) (y 1) (hRQ.trans hyR)).2
        have hc0 : 0 ≤ floerCut (y 1 - R) := Real.smoothTransition.nonneg _
        have hc1 : floerCut (y 1 - R) ≤ 1 := Real.smoothTransition.le_one _
        have hdom : floerCut (y 1 - R) • A₁.log (y 0 : FloerTime) (m₂.stage.map.u ((y 0 : FloerTime), y 1)) ∈
            A₁.dom (y 0 : FloerTime) := by
          refine Q.hρ_dom _ _ ?_
          rw [norm_smul, Real.norm_of_nonneg hc0]
          nlinarith [Q.hρ_pos]
        change tail2MapFun m₂ A₁ R ((y 0 : FloerTime), y 1) ∈ A₁.image (y 0 : FloerTime)
        simp only [tail2MapFun, if_pos hyR]
        exact (A₁.log_exp _ _ hdom).1
      · have hloop : u.outward true y = q.loop (y 0 : FloerTime) :=
          tail2MapFun_eq_loop m₂ A₁ R (y 0 : FloerTime) (by simp only [↓reduceIte]; linarith)
        change u.outward true y ∈ A₁.image (y 0 : FloerTime)
        rw [hloop]
        simpa only [A₁.center] using (A₁.log_exp (y 0 : FloerTime) 0 (A₁.zero _)).1
    · have hf_tail : IsFloerTail k δ Q.N (m₂.stage.map.logAt true A₁) :=
        (isFloerTail_iff_bound _ _ _ _).2 Q.h_onEnd.2
      obtain ⟨M, hM0, hM⟩ := exists_floerCut_deriv_bound k
      have hsm_cut : ContDiff ℝ ∞ (fun x : ℝ => floerCut (x - R)) :=
        (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).comp
          (contDiff_id.sub contDiff_const)
      have hmul := floerTailNorm_smul_axis_le hM0 hsm_cut (hM R) hf_tail
      have hext := floerTailNorm_extend_left (N := 0) (M := Q.N) (ε := 1) Q.hN_nonneg zero_lt_one hmul.1
        (fun y hy => by
          have hc0 : floerCut (y 1 - R) = 0 := by
            unfold floerCut; exact Real.smoothTransition.zero_of_nonpos (by linarith)
          rw [hc0, zero_smul])
      have hae_eq : ∀ i, (fun y => u.logAt true A₁ y i) =ᵐ[volume.restrict (endStrip 0)]
          (fun y => (floerCut (y 1 - R) • m₂.stage.map.logAt true A₁ y) i) := fun i => by
        filter_upwards [ae_restrict_mem (isOpen_endStrip' 0).measurableSet] with y _
        by_cases hyR : R ≤ y 1
        · have hsm := (Q.h_small (y 0 : FloerTime) (y 1) (hRQ.trans hyR)).2
          have hc0 : 0 ≤ floerCut (y 1 - R) := Real.smoothTransition.nonneg _
          have hc1 : floerCut (y 1 - R) ≤ 1 := Real.smoothTransition.le_one _
          have hdom : floerCut (y 1 - R) • A₁.log (y 0 : FloerTime) (m₂.stage.map.u ((y 0 : FloerTime), y 1)) ∈
              A₁.dom (y 0 : FloerTime) := by
            refine Q.hρ_dom _ _ ?_
            rw [norm_smul, Real.norm_of_nonneg hc0]
            nlinarith [Q.hρ_pos]
          change A₁.log (y 0 : FloerTime) (tail2MapFun m₂ A₁ R ((y 0 : FloerTime), y 1)) i = _
          simp only [tail2MapFun, if_pos hyR, (A₁.log_exp _ _ hdom).2]
          rfl
        · have hloop : u.outward true y = q.loop (y 0 : FloerTime) :=
            tail2MapFun_eq_loop m₂ A₁ R (y 0 : FloerTime) (by simp only [↓reduceIte]; linarith)
          have hc0 : floerCut (y 1 - R) = 0 := by
            unfold floerCut; exact Real.smoothTransition.zero_of_nonpos (by linarith)
          change A₁.log (y 0 : FloerTime) (u.outward true y) i =
            (floerCut (y 1 - R) • m₂.stage.map.logAt true A₁ y) i
          rw [hloop, A₁.log_center, hc0, zero_smul]
      obtain ⟨G, hG, hlt⟩ := hext.1
      exact ⟨G, fun i ab hab => ⟨(chartWeakDerivWord_congr _ _ (hae_eq i) _).2 (hG i ab hab).1,
        (hG i ab hab).2⟩, hlt⟩

/-- Positive-end tail cutoff stage `tail2Stage m₁ Q R hR : FloerStage T q q k δ 0`. -/
def tail2Stage (m₁ : FloerModelledDatum T p q k δ) {m₂ : FloerModelledDatum T q r k δ}
    {A₁ : FloerTube q} (Q : PosEndTailThreshold m₂ A₁) (R : ℝ) (hR : max Q.N 1 ≤ R) :
    FloerStage T q q k δ 0 where
  path := (constOrbitStage m₁ A₁).path
  small := (constOrbitStage m₁ A₁).small
  map := tail2Map Q R ((le_max_left _ _).trans hR)
  weighted := tail2Map_weighted Q hR
  left := fun _ _ => ⟨rfl, rfl⟩
  right := fun _ _ => ⟨rfl, rfl⟩

/-- `tail2Stage m₁ Q R hR` converges to `constOrbitStage m₁ A₁` in `FloerStage.standard T q q k δ 0`
as `R → ∞`. -/
theorem tail2Stage_eventually_mem_nhds (m₁ : FloerModelledDatum T p q k δ)
    {m₂ : FloerModelledDatum T q r k δ} {A₁ : FloerTube q}
    (Q : PosEndTailThreshold m₂ A₁)
    {V : Set (FloerStage T q q k δ 0)}
    (hV : V ∈ @nhds _ (FloerStage.standard T q q k δ 0) (constOrbitStage m₁ A₁)) :
    ∃ R₀ : ℝ, max Q.N 1 ≤ R₀ ∧ ∀ (R : ℝ) (hR : max Q.N 1 ≤ R), R₀ ≤ R → tail2Stage m₁ Q R hR ∈ V := by
  let sq := constOrbitStage m₁ A₁
  let f : ℝ → FloerStage T q q k δ 0 := fun R =>
    if h : max Q.N 1 ≤ R then tail2Stage m₁ Q R h else sq
  have htend : Tendsto f atTop (@nhds _ (FloerStage.standard T q q k δ 0) sq) := by
    have htop_eq := (floerTopologyAnalysis T q q k δ).2 0 (fun b => match b with | true => A₁ | false => A₁) 0 le_rfl
    rw [← htop_eq]
    letI : TopologicalSpace (FloerPair T q q) := TopologicalSpace.generateFrom
      {s | FloerBasic k δ (fun b => {match b with | true => A₁ | false => A₁}) 0 s}
    change Tendsto f atTop (@nhds _ (TopologicalSpace.induced FloerStage.view inferInstance) sq)
    rw [nhds_induced, Filter.tendsto_comap_iff, TopologicalSpace.nhds_generateFrom, tendsto_iInf]
    intro s
    rw [tendsto_iInf]
    rintro ⟨hs_mem, hs_basic⟩
    rw [tendsto_principal]
    cases hs_basic with
    | h a x j K _ _ ε _ =>
      refine Filter.Eventually.of_forall fun R => ?_
      change ∀ y ∈ K, ‖iteratedFDeriv ℝ j ((f R).path.hCoord x) y - iteratedFDeriv ℝ j (a.hCoord x) y‖ < ε
      have hp : (f R).path = sq.path := by dsimp only [f]; split_ifs <;> rfl
      rw [hp]; exact hs_mem
    | j a x v j K _ _ ε _ =>
      refine Filter.Eventually.of_forall fun R => ?_
      change ∀ y ∈ K, ‖iteratedFDeriv ℝ j ((f R).path.jCoord x v) y - iteratedFDeriv ℝ j (a.jCoord x v) y‖ < ε
      have hp : (f R).path = sq.path := by dsimp only [f]; split_ifs <;> rfl
      rw [hp]; exact hs_mem
    | core a _ x U hU hUc _ n e ε _ =>
      obtain ⟨M, hM⟩ := hUc.exists_bound_of_continuousOn
        (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.continuousOn
      filter_upwards [eventually_ge_atTop (max (max Q.N 1) (M + 2))] with R hR
      have hR1 : max Q.N 1 ≤ R := (le_max_left _ _).trans hR
      have hRM : M + 2 ≤ R := (le_max_right _ _).trans hR
      have hfR : f R = tail2Stage m₁ Q R hR1 := dif_pos hR1
      dsimp only [Function.comp_def, FloerStage.view]
      rw [hfR]
      have heq_cl : ∀ y ∈ closure U, (tail2Stage m₁ Q R hR1).map.outward true y = sq.map.outward true y := by
        intro y hy
        have hy1 : |y 1| ≤ M := by simpa only [Real.norm_eq_abs] using hM y hy
        exact tail2MapFun_eq_loop m₂ A₁ R (y 0 : FloerTime) (by simp only [↓reduceIte]; linarith [(abs_le.1 hy1).2])
      refine ⟨fun y hy => by rw [heq_cl y hy]; exact hs_mem.1 hy, fun i => ?_⟩
      have hcoord_eq : (fun y => (tail2Stage m₁ Q R hR1).map.coord x e y i - a.coord x e y i) =ᵐ[volume.restrict U]
          (fun y => sq.map.coord x e y i - a.coord x e y i) := by
        filter_upwards [ae_restrict_mem hU.measurableSet] with y hy
        simp only [FloerCylinderMap.coord, heq_cl y (subset_closure hy)]
      have heq_enorm : chartSobolevENorm U k 2 (fun y => (tail2Stage m₁ Q R hR1).map.coord x e y i - a.coord x e y i) =
          chartSobolevENorm U k 2 (fun y => sq.map.coord x e y i - a.coord x e y i) := by
        unfold chartSobolevENorm chartSobolevNormPow
        congr 1
        exact le_antisymm
          (le_iInf₂ fun G hG => iInf₂_le G fun ab hab =>
            ⟨(chartWeakDerivWord_congr _ _ hcoord_eq _).2 (hG ab hab).1, (hG ab hab).2⟩)
          (le_iInf₂ fun G hG => iInf₂_le G fun ab hab =>
            ⟨(chartWeakDerivWord_congr _ _ hcoord_eq _).1 (hG ab hab).1, (hG ab hab).2⟩)
      rw [heq_enorm]
      exact hs_mem.2 i
    | tail a _ b B hB N hN _ ε hε =>
      cases b with
      | false =>
        have hBA : B = A₁ := Set.mem_singleton_iff.1 hB
        subst B
        filter_upwards [eventually_ge_atTop (max Q.N 1)] with R hR
        have hfR : f R = tail2Stage m₁ Q R hR := dif_pos hR
        dsimp only [Function.comp_def, FloerStage.view]
        rw [hfR]
        have heq_neg : ∀ y : PlaneCoord, N ≤ y 1 → (tail2Stage m₁ Q R hR).map.outward false y = sq.map.outward false y :=
          fun y hy => tail2MapFun_eq_loop m₂ A₁ R (y 0 : FloerTime) (by simp only [Bool.false_eq_true, ↓reduceIte]; linarith [le_max_right Q.N 1])
        refine ⟨fun y hy => by rw [heq_neg y hy]; exact hs_mem.1 y hy, ?_⟩
        obtain ⟨G, hG, hlt⟩ := hs_mem.2
        refine ⟨G, fun i ab hab => ?_, hlt⟩
        have hae : (fun y => ((tail2Stage m₁ Q R hR).map.logAt false A₁ y - a.logAt false A₁ y) i) =ᵐ[volume.restrict (endStrip N)]
            (fun y => (sq.map.logAt false A₁ y - a.logAt false A₁ y) i) := by
          filter_upwards [ae_restrict_mem (isOpen_endStrip' N).measurableSet] with y hy
          simp only [Pi.sub_apply, FloerCylinderMap.logAt, heq_neg y (show N < y 1 from hy).le]
        exact ⟨(chartWeakDerivWord_congr _ _ hae _).2 (hG i ab hab).1, (hG i ab hab).2⟩
      | true =>
        have hBA : B = A₁ := Set.mem_singleton_iff.1 hB
        subst B
        obtain ⟨G₀, hG₀, hlt₀⟩ := hs_mem.2
        have hlt_real : (floerTailJetPow k δ N G₀).toReal < ε ^ 2 := by
          have hne : floerTailJetPow k δ N G₀ ≠ ⊤ := (lt_trans hlt₀ ENNReal.ofReal_lt_top).ne
          have h1 := (ENNReal.toReal_lt_toReal hne ENNReal.ofReal_ne_top).2 hlt₀
          rwa [ENNReal.toReal_ofReal (sq_nonneg ε)] at h1
        let r₁ : ℝ := (Real.sqrt (floerTailJetPow k δ N G₀).toReal + ε) / 2
        have hr₁_pos : 0 < r₁ := by dsimp [r₁]; linarith [Real.sqrt_nonneg (floerTailJetPow k δ N G₀).toReal]
        have hr₁_lt : r₁ < ε := by
          have hsq : Real.sqrt (floerTailJetPow k δ N G₀).toReal < ε := by
            rw [← Real.sqrt_sq hε.le]; exact Real.sqrt_lt_sqrt ENNReal.toReal_nonneg hlt_real
          dsimp [r₁]; linarith
        let r₂ : ℝ := ε - r₁
        have hr₂_pos : 0 < r₂ := by dsimp [r₂]; linarith
        have hbd₀ : FloerTailBound k δ N (fun y => sq.map.logAt true A₁ y - a.logAt true A₁ y)
            (ENNReal.ofReal (r₁ ^ 2)) := by
          refine ⟨G₀, hG₀, ?_⟩
          have hne : floerTailJetPow k δ N G₀ ≠ ⊤ := (lt_trans hlt₀ ENNReal.ofReal_lt_top).ne
          change floerTailJetPow k δ N G₀ < ENNReal.ofReal (r₁ ^ 2)
          rw [← ENNReal.ofReal_toReal hne]
          refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
          have hsq : Real.sqrt (floerTailJetPow k δ N G₀).toReal < r₁ := by
            have h1 : Real.sqrt (floerTailJetPow k δ N G₀).toReal < ε := by
              rw [← Real.sqrt_sq hε.le]; exact Real.sqrt_lt_sqrt ENNReal.toReal_nonneg hlt_real
            dsimp [r₁]; linarith
          have h2 := pow_lt_pow_left₀ hsq (Real.sqrt_nonneg _) (by norm_num : 2 ≠ 0)
          rwa [Real.sq_sqrt ENNReal.toReal_nonneg] at h2
        have hf_tail : IsFloerTail k δ Q.N (m₂.stage.map.logAt true A₁) :=
          (isFloerTail_iff_bound _ _ _ _).2 Q.h_onEnd.2
        have htend_cut := floerTailNorm_floerCut_tendsto_zero hf_tail
        have hev_cut := (Metric.tendsto_nhds.1 htend_cut) r₂ hr₂_pos
        filter_upwards [hev_cut, eventually_ge_atTop (max (max Q.N 1) N)] with R hR_cut hR_ge
        have hR1 : max Q.N 1 ≤ R := (le_max_left _ _).trans hR_ge
        have hRQ : Q.N ≤ R := (le_max_left _ _).trans hR1
        have hfR : f R = tail2Stage m₁ Q R hR1 := dif_pos hR1
        dsimp only [Function.comp_def, FloerStage.view]
        rw [hfR]
        rw [Real.dist_eq, sub_zero, abs_of_nonneg floerTailNorm_nonneg] at hR_cut
        have hin : (tail2Stage m₁ Q R hR1).map.inTube true A₁ N := fun y _ => by
          by_cases hyR : R ≤ y 1
          · have hsm := (Q.h_small (y 0 : FloerTime) (y 1) (hRQ.trans hyR)).2
            have hc0 : 0 ≤ floerCut (y 1 - R) := Real.smoothTransition.nonneg _
            have hc1 : floerCut (y 1 - R) ≤ 1 := Real.smoothTransition.le_one _
            have hdom : floerCut (y 1 - R) • A₁.log (y 0 : FloerTime) (m₂.stage.map.u ((y 0 : FloerTime), y 1)) ∈
                A₁.dom (y 0 : FloerTime) := by
              refine Q.hρ_dom _ _ ?_; rw [norm_smul, Real.norm_of_nonneg hc0]; nlinarith [Q.hρ_pos]
            change tail2MapFun m₂ A₁ R ((y 0 : FloerTime), y 1) ∈ A₁.image (y 0 : FloerTime)
            simp only [tail2MapFun, if_pos hyR]
            exact (A₁.log_exp _ _ hdom).1
          · have hloop : (tail2Stage m₁ Q R hR1).map.outward true y = q.loop (y 0 : FloerTime) :=
              tail2MapFun_eq_loop m₂ A₁ R (y 0 : FloerTime) (by simp only [↓reduceIte]; linarith)
            change (tail2Stage m₁ Q R hR1).map.outward true y ∈ A₁.image (y 0 : FloerTime)
            rw [hloop]; simpa only [A₁.center] using (A₁.log_exp (y 0 : FloerTime) 0 (A₁.zero _)).1
        refine ⟨hin, ?_⟩
        obtain ⟨M_c, hMc0, hMc⟩ := exists_floerCut_deriv_bound k
        have hsm_cut : ContDiff ℝ ∞ (fun x : ℝ => floerCut (x - R)) :=
          (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).comp
            (contDiff_id.sub contDiff_const)
        have hmul := floerTailNorm_smul_axis_le hMc0 hsm_cut (hMc R) hf_tail
        have hdiff_tail : IsFloerTail k δ N (fun y => (tail2Stage m₁ Q R hR1).map.logAt true A₁ y -
            sq.map.logAt true A₁ y) ∧
            floerTailNorm k δ N (fun y => (tail2Stage m₁ Q R hR1).map.logAt true A₁ y -
              sq.map.logAt true A₁ y) < r₂ := by
          have hcut_N : IsFloerTail k δ N (fun y => floerCut (y 1 - R) • m₂.stage.map.logAt true A₁ y) ∧
              floerTailNorm k δ N (fun y => floerCut (y 1 - R) • m₂.stage.map.logAt true A₁ y) ≤
                floerTailNorm k δ Q.N (fun y => floerCut (y 1 - R) • m₂.stage.map.logAt true A₁ y) := by
            by_cases hQN : Q.N ≤ N
            · have hsub_s : endStrip N ⊆ endStrip Q.N := fun y hy => lt_of_le_of_lt hQN hy
              have hsub_p : endPeriod N ⊆ endPeriod Q.N := fun y hy => ⟨hy.1, hy.2.1, hQN.trans hy.2.2⟩
              have hres := floerTailNorm_le_of_forall_jet (C := 1) zero_le_one hmul.1 fun G hG _ =>
                ⟨G, fun i ab hab => ⟨ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap.word_restrict
                  (isOpen_endStrip' N) (isOpen_endStrip' Q.N) hsub_s _ _ _ (hG i ab hab).1,
                  (hG i ab hab).2.1, (hG i ab hab).2.2.mono_measure (Measure.restrict_mono hsub_s le_rfl)⟩,
                  by simp only [one_pow, ENNReal.ofReal_one, one_mul]
                     exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => lintegral_mono_set hsub_p⟩
              simpa only [one_mul] using hres
            · push_neg at hQN
              exact floerTailNorm_extend_left (ε := 1) hQN.le zero_lt_one hmul.1 (fun y hy => by
                have hc0 : floerCut (y 1 - R) = 0 := by
                  unfold floerCut; exact Real.smoothTransition.zero_of_nonpos (by linarith)
                rw [hc0, zero_smul])
          have hae : ∀ i, (fun y => ((tail2Stage m₁ Q R hR1).map.logAt true A₁ y - sq.map.logAt true A₁ y) i) =ᵐ[volume.restrict (endStrip N)]
              (fun y => (floerCut (y 1 - R) • m₂.stage.map.logAt true A₁ y) i) := fun i => by
            filter_upwards [ae_restrict_mem (isOpen_endStrip' N).measurableSet] with y _
            have hsq0 : sq.map.logAt true A₁ y = 0 := by
              change A₁.log (y 0 : FloerTime) (q.loop (y 0 : FloerTime)) = 0; exact A₁.log_center _
            simp only [Pi.sub_apply, hsq0, Pi.zero_apply, sub_zero]
            by_cases hyR : R ≤ y 1
            · have hsm := (Q.h_small (y 0 : FloerTime) (y 1) (hRQ.trans hyR)).2
              have hc0 : 0 ≤ floerCut (y 1 - R) := Real.smoothTransition.nonneg _
              have hc1 : floerCut (y 1 - R) ≤ 1 := Real.smoothTransition.le_one _
              have hdom : floerCut (y 1 - R) • A₁.log (y 0 : FloerTime) (m₂.stage.map.u ((y 0 : FloerTime), y 1)) ∈
                  A₁.dom (y 0 : FloerTime) := by
                refine Q.hρ_dom _ _ ?_; rw [norm_smul, Real.norm_of_nonneg hc0]; nlinarith [Q.hρ_pos]
              change A₁.log (y 0 : FloerTime) (tail2MapFun m₂ A₁ R ((y 0 : FloerTime), y 1)) i = _
              simp only [tail2MapFun, if_pos hyR, (A₁.log_exp _ _ hdom).2]
              rfl
            · have hloop : (tail2Stage m₁ Q R hR1).map.outward true y = q.loop (y 0 : FloerTime) :=
                tail2MapFun_eq_loop m₂ A₁ R (y 0 : FloerTime) (by simp only [↓reduceIte]; linarith)
              have hc0 : floerCut (y 1 - R) = 0 := by
                unfold floerCut; exact Real.smoothTransition.zero_of_nonpos (by linarith)
              change A₁.log (y 0 : FloerTime) ((tail2Stage m₁ Q R hR1).map.outward true y) i =
                (floerCut (y 1 - R) • m₂.stage.map.logAt true A₁ y) i
              rw [hloop, A₁.log_center, hc0, zero_smul]
          have h1 := floerTailNorm_le_of_forall_jet (C := 1) zero_le_one hcut_N.1 fun G hG _ =>
            ⟨G, fun i ab hab => ⟨(chartWeakDerivWord_congr _ _ (hae i) _).2 (hG i ab hab).1, (hG i ab hab).2⟩,
              by simp only [one_pow, ENNReal.ofReal_one, one_mul, le_refl]⟩
          rw [one_mul] at h1
          exact ⟨h1.1, lt_of_le_of_lt (h1.2.trans hcut_N.2) hR_cut⟩
        have hbd1 := floerTailBound_of_norm_lt hr₂_pos hdiff_tail.1 hdiff_tail.2
        have hsum := floerTailBound_add_sq hr₁_pos hr₂_pos hbd₀ hbd1
        have hr12 : r₁ + r₂ = ε := by dsimp [r₂]; ring
        rw [hr12] at hsum
        have hfn : (fun y => (sq.map.logAt true A₁ y - a.logAt true A₁ y) +
            ((tail2Stage m₁ Q R hR1).map.logAt true A₁ y - sq.map.logAt true A₁ y)) =
            fun y => (tail2Stage m₁ Q R hR1).map.logAt true A₁ y - a.logAt true A₁ y := by
          ext y i; simp only [Pi.add_apply, Pi.sub_apply]; ring
        rwa [hfn] at hsum
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 (htend.eventually hV)
  refine ⟨max (max Q.N 1) R₀, le_max_left _ _, fun R hR hle => ?_⟩
  have hmem := hR₀ R ((le_max_right _ _).trans hle)
  simpa only [f, dif_pos hR] using hmem

end TailCut

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal

end
