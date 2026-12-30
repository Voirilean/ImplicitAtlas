import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal.NeckStageCore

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
  (enorm_le_sum_cover comp_enorm_tendsto)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Models
  (isChartSobolev_of_compact_local)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp
  (compositionGeneralBound)
open scoped Manifold ContDiff ENNReal

section ConcreteNeckStages

variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}

/-- Minimum neck length for `neckDeformStage` so `neckBoxBig` (`|y 1| < 7/2`) stays inside both
`A₁` and `A₂` tail thresholds. -/
def neckDeformMinL {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {A₁ A₂ : FloerTube q} (P : TubeDeformThreshold m₁ m₂ A₁ A₂) : ℝ :=
  max (max P.L₀ (P.N₂' + 4)) (max (max P.P₁.N P.P₂.N + 4) 4)

theorem neckDeformMinL_ge_P {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {A₁ A₂ : FloerTube q} (P : TubeDeformThreshold m₁ m₂ A₁ A₂) {L : ℝ}
    (hL : neckDeformMinL P ≤ L) : P.L₀ ≤ L :=
  (le_max_left _ _).trans ((le_max_left _ _).trans hL)

def rawNeck1 {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    (A₁ : FloerTube q) (L : ℝ) (y : PlaneCoord) : Fin A₁.n → ℝ :=
  floerStep (y 1) • m₁.stage.map.logAt false A₁ !₂[y 0, L - y 1] +
    (1 - floerStep (y 1)) • m₂.stage.map.logAt true A₁ !₂[y 0, y 1 + L]

def rawNeck2A2 {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    (A₂ : FloerTube q) (L : ℝ) (y : PlaneCoord) : Fin A₂.n → ℝ :=
  floerStep (y 1) • m₁.stage.map.logAt false A₂ !₂[y 0, L - y 1] +
    (1 - floerStep (y 1)) • m₂.stage.map.logAt true A₂ !₂[y 0, y 1 + L]

def rawNeck2 {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    (A₁ A₂ : FloerTube q) (L : ℝ) (y : PlaneCoord) : Fin A₁.n → ℝ :=
  A₁.log (y 0 : FloerTime) (A₂.exp (y 0 : FloerTime) (rawNeck2A2 (m₁ := m₁) (m₂ := m₂) A₂ L y))

private theorem rawNeck2A2_norm_le {m₁ : FloerModelledDatum T p q k δ}
    {m₂ : FloerModelledDatum T q r k δ} {A₁ A₂ : FloerTube q}
    (P : TubeDeformThreshold m₁ m₂ A₁ A₂) {L : ℝ} (hL : neckDeformMinL P ≤ L)
    {y : PlaneCoord} (hy : |y 1| < 7 / 2) :
    ‖rawNeck2A2 (m₁ := m₁) (m₂ := m₂) A₂ L y‖ ≤ P.ρ₂' := by
  have hLN : P.N₂' + 4 ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans hL)
  have h1 : P.N₂' ≤ L - y 1 := by linarith [(abs_lt.1 hy).2]
  have h2 : P.N₂' ≤ y 1 + L := by linarith [(abs_lt.1 hy).1]
  have hm1 := (P.h₁_small₂ (y 0 : FloerTime) (L - y 1) h1).2
  have hm2 := (P.h₂_small₂ (y 0 : FloerTime) (y 1 + L) h2).2
  have hst := floerStep_mem_Icc (y 1)
  calc ‖rawNeck2A2 (m₁ := m₁) (m₂ := m₂) A₂ L y‖
      ≤ ‖floerStep (y 1) • m₁.stage.map.logAt false A₂ !₂[y 0, L - y 1]‖ +
        ‖(1 - floerStep (y 1)) • m₂.stage.map.logAt true A₂ !₂[y 0, y 1 + L]‖ := norm_add_le _ _
    _ = floerStep (y 1) * ‖A₂.log (y 0 : FloerTime) (m₁.stage.map.u ((y 0 : FloerTime), -(L - y 1)))‖ +
        (1 - floerStep (y 1)) * ‖A₂.log (y 0 : FloerTime) (m₂.stage.map.u ((y 0 : FloerTime), y 1 + L))‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hst.1, Real.norm_of_nonneg (by linarith [hst.2])]; rfl
    _ ≤ floerStep (y 1) * P.ρ₂' + (1 - floerStep (y 1)) * P.ρ₂' :=
        add_le_add (mul_le_mul_of_nonneg_left hm1 hst.1) (mul_le_mul_of_nonneg_left hm2 (by linarith [hst.2]))
    _ = P.ρ₂' := by ring

private theorem rawNeck1_norm_le {m₁ : FloerModelledDatum T p q k δ}
    {m₂ : FloerModelledDatum T q r k δ} {A₁ A₂ : FloerTube q}
    (P : TubeDeformThreshold m₁ m₂ A₁ A₂) {L : ℝ} (hL : neckDeformMinL P ≤ L)
    {y : PlaneCoord} (hy : |y 1| < 7 / 2) :
    ‖rawNeck1 (m₁ := m₁) (m₂ := m₂) A₁ L y‖ ≤ P.P₁.ρ / 2 := by
  have hLN : P.P₁.N + 4 ≤ L := by
    have h1 : max P.P₁.N P.P₂.N + 4 ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
    linarith [le_max_left P.P₁.N P.P₂.N]
  have h1 : P.P₁.N ≤ L - y 1 := by linarith [(abs_lt.1 hy).2]
  have h2 : P.P₁.N ≤ y 1 + L := by linarith [(abs_lt.1 hy).1]
  have hm1 := (P.P₁.h₁_small (y 0 : FloerTime) (L - y 1) h1).2
  have hm2 := (P.P₁.h₂_small (y 0 : FloerTime) (y 1 + L) h2).2
  have hst := floerStep_mem_Icc (y 1)
  calc ‖rawNeck1 (m₁ := m₁) (m₂ := m₂) A₁ L y‖
      ≤ ‖floerStep (y 1) • m₁.stage.map.logAt false A₁ !₂[y 0, L - y 1]‖ +
        ‖(1 - floerStep (y 1)) • m₂.stage.map.logAt true A₁ !₂[y 0, y 1 + L]‖ := norm_add_le _ _
    _ = floerStep (y 1) * ‖A₁.log (y 0 : FloerTime) (m₁.stage.map.u ((y 0 : FloerTime), -(L - y 1)))‖ +
        (1 - floerStep (y 1)) * ‖A₁.log (y 0 : FloerTime) (m₂.stage.map.u ((y 0 : FloerTime), y 1 + L))‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hst.1, Real.norm_of_nonneg (by linarith [hst.2])]; rfl
    _ ≤ floerStep (y 1) * (P.P₁.ρ / 2) + (1 - floerStep (y 1)) * (P.P₁.ρ / 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hm1 hst.1) (mul_le_mul_of_nonneg_left hm2 (by linarith [hst.2]))
    _ = P.P₁.ρ / 2 := by ring

private theorem rawNeck_cont_and_sob {m₁ : FloerModelledDatum T p q k δ}
    {m₂ : FloerModelledDatum T q r k δ} {A₁ A₂ : FloerTube q}
    (P : TubeDeformThreshold m₁ m₂ A₁ A₂) {L : ℝ} (hL : neckDeformMinL P ≤ L) :
    ContinuousOn (rawNeck1 (m₁ := m₁) (m₂ := m₂) A₁ L) {y | |y 1| < 7 / 2} ∧
    ContinuousOn (rawNeck2A2 (m₁ := m₁) (m₂ := m₂) A₂ L) {y | |y 1| < 7 / 2} ∧
    ContinuousOn (rawNeck2 (m₁ := m₁) (m₂ := m₂) A₁ A₂ L) {y | |y 1| < 7 / 2} ∧
    (∀ j : Fin A₁.n, IsChartSobolev neckBox k 2 (fun y => rawNeck1 (m₁ := m₁) (m₂ := m₂) A₁ L y j)) ∧
    (∀ j : Fin A₂.n, IsChartSobolev neckBoxBig k 2 (fun y => rawNeck2A2 (m₁ := m₁) (m₂ := m₂) A₂ L y j)) ∧
    (∀ j : Fin A₁.n, IsChartSobolev neckBox k 2 (fun y => rawNeck2 (m₁ := m₁) (m₂ := m₂) A₁ A₂ L y j)) := by
  letI := T.σ.manifold
  letI := T.σ.finite
  have hk4 : 4 ≤ k := le_trans (by norm_num) m₁.stage.small.1
  have hδ : 0 < δ := m₁.stage.small.2.1
  have hL_N1 : P.P₁.N + 4 ≤ L := by
    have h1 : max P.P₁.N P.P₂.N + 4 ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
    linarith [le_max_left P.P₁.N P.P₂.N]
  have hL_N2 : P.P₂.N + 4 ≤ L := by
    have h1 : max P.P₁.N P.P₂.N + 4 ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
    linarith [le_max_right P.P₁.N P.P₂.N]
  have hL_4 : (4 : ℝ) ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  have hst_sm : ContDiff ℝ ∞ floerStep := by
    unfold floerStep
    exact Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const 2)
  have hst_cont : Continuous (fun y : PlaneCoord => floerStep (y 1)) :=
    hst_sm.continuous.comp (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
  have hmk_cont : ∀ (B : FloerTube q) (NB : ℝ), NB + 4 ≤ L →
      (∀ (t : FloerTime) (s : ℝ), NB ≤ s → m₁.stage.map.u (t, -s) ∈ B.image t) →
      (∀ (t : FloerTime) (s : ℝ), NB ≤ s → m₂.stage.map.u (t, s) ∈ B.image t) →
      ContinuousOn (fun y : PlaneCoord =>
        floerStep (y 1) • m₁.stage.map.logAt false B !₂[y 0, L - y 1] +
          (1 - floerStep (y 1)) • m₂.stage.map.logAt true B !₂[y 0, y 1 + L]) {y | |y 1| < 7 / 2} := by
    intro B NB hLNB h1im h2im
    have hc1 : ContinuousOn (fun y : PlaneCoord => m₁.stage.map.logAt false B !₂[y 0, L - y 1]) {y | |y 1| < 7 / 2} := by
      have h1 : Continuous (fun y : PlaneCoord => (y 0, m₁.stage.map.u ((y 0 : FloerTime), -(L - y 1)))) :=
        (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.prod_mk
          (m₁.stage.map.u.continuous.comp
            ((QuotientAddGroup.continuous_mk.comp (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).prod_mk
              (continuous_const.sub (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).neg))
      exact B.smoothLog.continuousOn.comp h1.continuousOn fun y hy =>
        h1im (y 0 : FloerTime) (L - y 1) (by linarith [(abs_lt.1 (show |y 1| < 7 / 2 from hy)).2])
    have hc2 : ContinuousOn (fun y : PlaneCoord => m₂.stage.map.logAt true B !₂[y 0, y 1 + L]) {y | |y 1| < 7 / 2} := by
      have h2 : Continuous (fun y : PlaneCoord => (y 0, m₂.stage.map.u ((y 0 : FloerTime), y 1 + L))) :=
        (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.prod_mk
          (m₂.stage.map.u.continuous.comp
            ((QuotientAddGroup.continuous_mk.comp (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).prod_mk
              ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.add continuous_const)))
      exact B.smoothLog.continuousOn.comp h2.continuousOn fun y hy =>
        h2im (y 0 : FloerTime) (y 1 + L) (by linarith [(abs_lt.1 (show |y 1| < 7 / 2 from hy)).1])
    exact (hst_cont.continuousOn.smul hc1).add ((continuous_const.sub hst_cont).continuousOn.smul hc2)
  have hc_raw1 : ContinuousOn (rawNeck1 (m₁ := m₁) (m₂ := m₂) A₁ L) {y | |y 1| < 7 / 2} :=
    hmk_cont A₁ P.P₁.N hL_N1 (fun t s hs => (P.P₁.h₁_small t s hs).1) (fun t s hs => (P.P₁.h₂_small t s hs).1)
  have hc_raw2A2 : ContinuousOn (rawNeck2A2 (m₁ := m₁) (m₂ := m₂) A₂ L) {y | |y 1| < 7 / 2} :=
    hmk_cont A₂ P.P₂.N hL_N2 (fun t s hs => (P.P₂.h₁_small t s hs).1) (fun t s hs => (P.P₂.h₂_small t s hs).1)
  let W₁₂ : Set (ℝ × (Fin A₂.n → ℝ)) :=
    {z | z.2 ∈ A₂.dom (z.1 : FloerTime) ∧ A₂.exp (z.1 : FloerTime) z.2 ∈ A₁.image (z.1 : FloerTime)}
  have hW₁₂' : IsOpen W₁₂ :=
    (continuousOn_fst.prod A₂.smoothExp.continuousOn).isOpen_inter_preimage A₂.openDom A₁.openImage
  let Φ₁₂ : ℝ × (Fin A₂.n → ℝ) → Fin A₁.n → ℝ :=
    fun z => A₁.log (z.1 : FloerTime) (A₂.exp (z.1 : FloerTime) z.2)
  have hΦ₁₂ : ContDiffOn ℝ ∞ Φ₁₂ W₁₂ := by
    have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin A₂.n → ℝ)) (𝓘(ℝ, ℝ).prod T.I) ∞
        (fun z : ℝ × (Fin A₂.n → ℝ) => (z.1, A₂.exp (z.1 : FloerTime) z.2)) W₁₂ :=
      contMDiffOn_fst.prod_mk (A₂.smoothExp.mono fun _ hz => hz.1)
    have h2 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin A₂.n → ℝ)) 𝓘(ℝ, Fin A₁.n → ℝ) ∞ Φ₁₂ W₁₂ :=
      A₁.smoothLog.comp h1 fun _ hz => hz.2
    have h3 := (contMDiffOn_iff.1 h2).2 (0, 0) 0
    simpa [extChartAt_prod, extChartAt_model_space_eq_id] using h3
  have hc_raw2 : ContinuousOn (rawNeck2 (m₁ := m₁) (m₂ := m₂) A₁ A₂ L) {y | |y 1| < 7 / 2} :=
    hΦ₁₂.continuousOn.comp ((EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.continuousOn.prod hc_raw2A2)
      fun y hy => by
        have hov := P.hoverlap (y 0 : FloerTime) _ (rawNeck2A2_norm_le P hL hy)
        exact ⟨hov.1, hov.2.1⟩
  -- Sobolev on `neckBox` for `rawNeck1` and on `neckBoxBig` for `rawNeck2A2`:
  have hsob1 : ∀ j : Fin A₁.n, IsChartSobolev neckBox k 2 (fun y => rawNeck1 (m₁ := m₁) (m₂ := m₂) A₁ L y j) := by
    have hf1 : IsFloerTail k δ P.P₁.N (m₁.stage.map.logAt false A₁) :=
      (isFloerTail_iff_bound _ _ _ _).2 P.P₁.h₁_onEnd.2
    have hf2 : IsFloerTail k δ P.P₁.N (m₂.stage.map.logAt true A₁) :=
      (isFloerTail_iff_bound _ _ _ _).2 P.P₁.h₂_onEnd.2
    obtain ⟨_, _, hmul1⟩ := chartSobolev_smul_axis_bound isOpen_neckBox isCompact_closure_neckBox (k := k) hst_sm
    obtain ⟨_, _, hmul2⟩ := chartSobolev_smul_axis_bound isOpen_neckBox isCompact_closure_neckBox (k := k)
      (contDiff_const.sub hst_sm)
    intro j
    have s1 := (chartSobolev_reflect_le_floerTailNorm (m := 1) (N := P.P₁.N) (L := L) (c := 3) hδ (by linarith) (by linarith) hf1 j).1
    have s2 := (chartSobolev_shift_le_floerTailNorm (m := 1) (N := P.P₁.N) (L := L) (c := 3) hδ (by linarith) (by linarith) hf2 j).1
    have hbox_eq : rectBox (-(1 : ℕ) : ℝ) ((1 : ℕ) + 1 : ℝ) 3 = neckBox := by unfold neckBox; norm_num
    rw [hbox_eq] at s1 s2
    exact isChartSobolev_add_neck isOpen_neckBox (hmul1 s1).1 (hmul2 s2).1
  have hsob2A2 : ∀ j : Fin A₂.n, IsChartSobolev neckBoxBig k 2 (fun y => rawNeck2A2 (m₁ := m₁) (m₂ := m₂) A₂ L y j) := by
    have hf1 : IsFloerTail k δ P.P₂.N (m₁.stage.map.logAt false A₂) :=
      (isFloerTail_iff_bound _ _ _ _).2 P.P₂.h₁_onEnd.2
    have hf2 : IsFloerTail k δ P.P₂.N (m₂.stage.map.logAt true A₂) :=
      (isFloerTail_iff_bound _ _ _ _).2 P.P₂.h₂_onEnd.2
    obtain ⟨_, _, hmul1⟩ := chartSobolev_smul_axis_bound isOpen_neckBoxBig isCompact_closure_neckBoxBig (k := k) hst_sm
    obtain ⟨_, _, hmul2⟩ := chartSobolev_smul_axis_bound isOpen_neckBoxBig isCompact_closure_neckBoxBig (k := k)
      (contDiff_const.sub hst_sm)
    intro j
    have s1 := (chartSobolev_reflect_le_floerTailNorm (m := 2) (N := P.P₂.N) (L := L) (c := 7 / 2) hδ (by linarith) (by linarith) hf1 j).1
    have s2 := (chartSobolev_shift_le_floerTailNorm (m := 2) (N := P.P₂.N) (L := L) (c := 7 / 2) hδ (by linarith) (by linarith) hf2 j).1
    have hbox_eq : rectBox (-(2 : ℕ) : ℝ) ((2 : ℕ) + 1 : ℝ) (7 / 2) = neckBoxBig := by unfold neckBoxBig; norm_num
    rw [hbox_eq] at s1 s2
    exact isChartSobolev_add_neck isOpen_neckBoxBig (hmul1 s1).1 (hmul2 s2).1
  -- Sobolev on `neckBox` for `rawNeck2` via `compositionGeneralBound`:
  have hsob2 : ∀ j : Fin A₁.n, IsChartSobolev neckBox k 2 (fun y => rawNeck2 (m₁ := m₁) (m₂ := m₂) A₁ A₂ L y j) := by
    let K : Set (ℝ × (Fin A₂.n → ℝ)) := Set.Icc (-2 : ℝ) 3 ×ˢ closedBall (0 : Fin A₂.n → ℝ) P.ρ₂'
    have hK_comp : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
    have hKW : K ⊆ W₁₂ := fun z ⟨_, hz2⟩ => by
      have hnorm : ‖z.2‖ ≤ P.ρ₂' := by simpa only [mem_closedBall, dist_zero_right] using hz2
      have hov := P.hoverlap (z.1 : FloerTime) z.2 hnorm
      exact ⟨hov.1, hov.2.1⟩
    have hRne : (∑ j : Fin A₂.n, chartSobolevENorm neckBoxBig k 2 (fun y => rawNeck2A2 (m₁ := m₁) (m₂ := m₂) A₂ L y j)) ≠ ⊤ :=
      ENNReal.sum_ne_top.2 fun j _ =>
        FloerLinearization.Continuity.Norms.TgtPatch.enorm_ne isOpen_neckBoxBig (hsob2A2 j)
    obtain ⟨_, _, hcomp⟩ := compositionGeneralBound A₂.n A₁.n k hk4 neckBoxBig neckBox
      isOpen_neckBoxBig isOpen_neckBox neckBox_relCompact_neckBoxBig W₁₂ K hW₁₂' hK_comp hKW Φ₁₂ hΦ₁₂ _ hRne
    have hmemK : ∀ y ∈ neckBoxBig, (y 0, rawNeck2A2 (m₁ := m₁) (m₂ := m₂) A₂ L y) ∈ K := fun y hy =>
      ⟨⟨hy.1.le, hy.2.1.le⟩, mem_closedBall.2 (by rw [dist_zero_right]; exact rawNeck2A2_norm_le P hL hy.2.2)⟩
    have hres := (hcomp _ (hc_raw2A2.mono fun _ hy => hy.2.2) hmemK le_rfl).1
    exact hres
  exact ⟨hc_raw1, hc_raw2A2, hc_raw2, hsob1, hsob2A2, hsob2⟩

/-- Neck-cutoff log vector for `deformMap P L hL τ`: equals `deformLogVec P L hL τ` on `|y 1| ≤ 3/2`. -/
def neckDeformVec {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {A₁ A₂ : FloerTube q} (P : TubeDeformThreshold m₁ m₂ A₁ A₂)
    (L : ℝ) (hL : neckDeformMinL P ≤ L) (τ : unitInterval) :
    NeckLogVec A₁ k P.P₁.ρ where
  val := fun y => neckBump (y 1) •
    ((1 - (τ : ℝ)) • rawNeck1 (m₁ := m₁) (m₂ := m₂) A₁ L y +
      (τ : ℝ) • rawNeck2 (m₁ := m₁) (m₂ := m₂) A₁ A₂ L y)
  cont := by
    obtain ⟨hc1, _, hc2, _, _, _⟩ := rawNeck_cont_and_sob P hL
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hlt : |y 1| < 7 / 2
    · have hO : IsOpen {z : PlaneCoord | |z 1| < 7 / 2} :=
        isOpen_lt (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.abs continuous_const
      have hnb : Continuous (fun z : PlaneCoord => neckBump (z 1)) :=
        neckBump_contDiff.continuous.comp (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
      exact (hnb.continuousOn.smul (((continuousOn_const (c := 1 - (τ : ℝ))).smul hc1).add
        ((continuousOn_const (c := (τ : ℝ))).smul hc2))).continuousAt (hO.mem_nhds hlt)
    · have hgt : 2 < |y 1| := by linarith [not_lt.1 hlt]
      have hO : IsOpen {z : PlaneCoord | 2 < |z 1|} :=
        isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.abs
      refine (continuousAt_const (y := (0 : Fin A₁.n → ℝ))).congr ?_
      filter_upwards [hO.mem_nhds hgt] with z hz
      exact (smul_eq_zero.2 (Or.inl (neckBump_eq_zero (le_of_lt hz)))).symm
  periodic := fun y => by
    have hc0 : (y + planeDir 0) 0 = y 0 + 1 := by simp [planeDir]
    have hc1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir]
    have hq : ((y 0 + 1 : ℝ) : FloerTime) = (y 0 : FloerTime) := by
      rw [QuotientAddGroup.eq]
      exact ⟨-1, by simp⟩
    have hv0 : ∀ a b : ℝ, (!₂[a, b] : PlaneCoord) 0 = a := fun _ _ => rfl
    have hv1 : ∀ a b : ℝ, (!₂[a, b] : PlaneCoord) 1 = b := fun _ _ => rfl
    simp only [rawNeck1, rawNeck2, rawNeck2A2, hc0, hc1, FloerCylinderMap.logAt,
      FloerCylinderMap.outward, Bool.false_eq_true, ↓reduceIte, hv0, hv1, hq]
  supp := fun y hy => by dsimp only; rw [neckBump_eq_zero hy, zero_smul]
  norm_le := fun y => by
    change ‖neckBump (y 1) • ((1 - (τ : ℝ)) • rawNeck1 (m₁ := m₁) (m₂ := m₂) A₁ L y +
      (τ : ℝ) • rawNeck2 (m₁ := m₁) (m₂ := m₂) A₁ A₂ L y)‖ ≤ P.P₁.ρ / 2
    by_cases h2 : 2 ≤ |y 1|
    · rw [neckBump_eq_zero h2, zero_smul, norm_zero]; linarith [P.P₁.hρ_pos]
    · push_neg at h2
      have h7 : |y 1| < 7 / 2 := by linarith
      have hnb := neckBump_mem_Icc (y 1)
      have h1 := rawNeck1_norm_le P hL h7
      have h2' := (P.hoverlap (y 0 : FloerTime) _ (rawNeck2A2_norm_le P hL h7)).2.2
      have hτ0 : 0 ≤ (τ : ℝ) := τ.2.1
      have hτ1 : 0 ≤ 1 - (τ : ℝ) := sub_nonneg.2 τ.2.2
      have hcvx : ‖(1 - (τ : ℝ)) • rawNeck1 (m₁ := m₁) (m₂ := m₂) A₁ L y +
          (τ : ℝ) • rawNeck2 (m₁ := m₁) (m₂ := m₂) A₁ A₂ L y‖ ≤ P.P₁.ρ / 2 := by
        calc _ ≤ ‖(1 - (τ : ℝ)) • rawNeck1 (m₁ := m₁) (m₂ := m₂) A₁ L y‖ +
              ‖(τ : ℝ) • rawNeck2 (m₁ := m₁) (m₂ := m₂) A₁ A₂ L y‖ := norm_add_le _ _
          _ = (1 - (τ : ℝ)) * ‖rawNeck1 (m₁ := m₁) (m₂ := m₂) A₁ L y‖ +
              (τ : ℝ) * ‖rawNeck2 (m₁ := m₁) (m₂ := m₂) A₁ A₂ L y‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg hτ1, Real.norm_of_nonneg hτ0]
          _ ≤ (1 - (τ : ℝ)) * (P.P₁.ρ / 2) + (τ : ℝ) * (P.P₁.ρ / 2) :=
              add_le_add (mul_le_mul_of_nonneg_left h1 hτ1) (mul_le_mul_of_nonneg_left h2' hτ0)
          _ = P.P₁.ρ / 2 := by ring
      rw [norm_smul, Real.norm_of_nonneg hnb.1]
      nlinarith [P.P₁.hρ_pos, norm_nonneg ((1 - (τ : ℝ)) • rawNeck1 (m₁ := m₁) (m₂ := m₂) A₁ L y +
        (τ : ℝ) • rawNeck2 (m₁ := m₁) (m₂ := m₂) A₁ A₂ L y)]
  sobolev := fun j => by
    obtain ⟨_, _, _, hsob1, _, hsob2⟩ := rawNeck_cont_and_sob P hL
    obtain ⟨_, _, hmul_b⟩ := chartSobolev_smul_axis_bound isOpen_neckBox isCompact_closure_neckBox (k := k) neckBump_contDiff
    obtain ⟨_, _, hmul_1⟩ := chartSobolev_smul_axis_bound isOpen_neckBox isCompact_closure_neckBox (k := k)
      (contDiff_const (c := 1 - (τ : ℝ)))
    obtain ⟨_, _, hmul_2⟩ := chartSobolev_smul_axis_bound isOpen_neckBox isCompact_closure_neckBox (k := k)
      (contDiff_const (c := (τ : ℝ)))
    exact (hmul_b (isChartSobolev_add_neck isOpen_neckBox (hmul_1 (hsob1 j)).1 (hmul_2 (hsob2 j)).1)).1

/-- Neck-cutoff stage for `deformMap P L hL τ`. -/
def neckDeformStage {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {A₁ A₂ : FloerTube q} (P : TubeDeformThreshold m₁ m₂ A₁ A₂)
    (L : ℝ) (hL : neckDeformMinL P ≤ L) (τ : unitInterval) :
    FloerStage T q q k δ 0 :=
  mkNeckStage m₁ A₁ P.P₁.ρ P.P₁.hρ_pos P.P₁.hρ_dom (neckDeformVec P L hL τ)

/-- On `|s| ≤ 3/2`, `neckDeformStage P L hL τ` agrees identically with `deformMap P L _ τ`. -/
theorem neckDeformStage_eq_deformMap_on_neck {m₁ : FloerModelledDatum T p q k δ}
    {m₂ : FloerModelledDatum T q r k δ} {A₁ A₂ : FloerTube q}
    (P : TubeDeformThreshold m₁ m₂ A₁ A₂) (L : ℝ) (hL : neckDeformMinL P ≤ L)
    (τ : unitInterval) (t : FloerTime) {s : ℝ} (hs : |s| ≤ 3 / 2) :
    (neckDeformStage P L hL τ).map.u (t, s) =
      (deformMap P L (neckDeformMinL_ge_P P hL) τ).u (t, s) := by
  obtain ⟨r, rfl⟩ := Quotient.exists_rep t
  have hs2 : |s| < 2 := lt_of_le_of_lt hs (by norm_num)
  have hP := neckDeformMinL_ge_P P hL
  rw [show (deformMap P L hP τ).u ((r : FloerTime), s) =
      A₁.exp (r : FloerTime) (deformLogVec P L hP τ !₂[r, s]) from by
    change deformMapFun P L hP τ ((r : FloerTime), s) = _
    rw [deformMapFun_eq_neck P hP τ (r : FloerTime) hs2]; rfl]
  change A₁.exp (r : FloerTime) (neckBump s •
      ((1 - (τ : ℝ)) • rawNeck1 (m₁ := m₁) (m₂ := m₂) A₁ L !₂[r, s] +
        (τ : ℝ) • rawNeck2 (m₁ := m₁) (m₂ := m₂) A₁ A₂ L !₂[r, s])) = _
  rw [neckBump_eq_one hs, one_smul]
  congr 1
  have hr1 : rawNeck1 (m₁ := m₁) (m₂ := m₂) A₁ L !₂[r, s] =
      A₁.log (r : FloerTime) ((preglueMap P.P₁ L (P.le_P₁ hP)).u ((r : FloerTime), s)) := by
    have heq := preglueMapFun_eq_neck P.P₁ (P.le_P₁ hP) (r : FloerTime) hs2
    have hdom := P.P₁.hρ_dom (r : FloerTime) _ ((preglue_neck_log_mem P.P₁ (P.le_P₁ hP) (r : FloerTime) hs2).2.2.trans
      (by linarith [P.P₁.hρ_pos]))
    change floerStep s • A₁.log (r : FloerTime) (m₁.stage.map.u ((r : FloerTime), -(L - s))) +
        (1 - floerStep s) • A₁.log (r : FloerTime) (m₂.stage.map.u ((r : FloerTime), s + L)) =
      A₁.log (r : FloerTime) (preglueMapFun L ((r : FloerTime), s))
    rw [neg_sub, heq, (A₁.log_exp (r : FloerTime) _ hdom).2]
  have hr2 : rawNeck2 (m₁ := m₁) (m₂ := m₂) A₁ A₂ L !₂[r, s] =
      A₁.log (r : FloerTime) ((preglueMap P.P₂ L (P.le_P₂ hP)).u ((r : FloerTime), s)) := by
    have heq := preglueMapFun_eq_neck P.P₂ (P.le_P₂ hP) (r : FloerTime) hs2
    change A₁.log (r : FloerTime) (A₂.exp (r : FloerTime)
      (floerStep s • A₂.log (r : FloerTime) (m₁.stage.map.u ((r : FloerTime), -(L - s))) +
        (1 - floerStep s) • A₂.log (r : FloerTime) (m₂.stage.map.u ((r : FloerTime), s + L)))) =
      A₁.log (r : FloerTime) (preglueMapFun L ((r : FloerTime), s))
    rw [neg_sub, heq]
  rw [hr1, hr2]; rfl

/-- Uniform-in-`τ` convergence of `neckDeformStage P L hL τ` to `constOrbitStage m₁ A₁` as `L → ∞`. -/
theorem neckDeformStage_eventually_mem_nhds {m₁ : FloerModelledDatum T p q k δ}
    {m₂ : FloerModelledDatum T q r k δ} {A₁ A₂ : FloerTube q}
    (P : TubeDeformThreshold m₁ m₂ A₁ A₂) {V : Set (FloerStage T q q k δ 0)}
    (hV : V ∈ @nhds _ (FloerStage.standard T q q k δ 0) (constOrbitStage m₁ A₁)) :
    ∃ L₀ : ℝ, neckDeformMinL P ≤ L₀ ∧
      ∀ (L : ℝ) (hL : neckDeformMinL P ≤ L), L₀ ≤ L → ∀ τ : unitInterval,
        neckDeformStage P L hL τ ∈ V := by
  letI := T.σ.manifold
  letI := T.σ.finite
  have hk4 : 4 ≤ k := le_trans (by norm_num) m₁.stage.small.1
  have hδ : 0 < δ := m₁.stage.small.2.1
  obtain ⟨η, hη_pos, _, hη⟩ := mkNeckStage_mem_nhds m₁ A₁ P.P₁.ρ P.P₁.hρ_pos P.P₁.hρ_dom hV
  -- 1. C⁰ smallness of `rawNeck1` and `rawNeck2` on `|y 1| < 2`
  obtain ⟨N1a, _, hN1a⟩ := exists_end_log_small m₁.stage.map false A₁ (mul_pos two_pos hη_pos)
  obtain ⟨N2a, _, hN2a⟩ := exists_end_log_small m₂.stage.map true A₁ (mul_pos two_pos hη_pos)
  -- For `rawNeck2`, use `exists_tube_overlap_ball` with `2 * η`!
  obtain ⟨ρ_ov, hρ_ov_pos, hρ_ov_le, h_ov⟩ := exists_tube_overlap_ball A₁ A₂ (mul_pos two_pos hη_pos) (mul_pos two_pos P.hρ₂'_pos)
  obtain ⟨N1b, _, hN1b⟩ := exists_end_log_small m₁.stage.map false A₂ (mul_pos two_pos hρ_ov_pos)
  obtain ⟨N2b, _, hN2b⟩ := exists_end_log_small m₂.stage.map true A₂ (mul_pos two_pos hρ_ov_pos)
  -- 2. W^{k,2}(neckBox) smallness of `rawNeck1` and `rawNeck2`
  have hst_sm : ContDiff ℝ ∞ floerStep := by
    unfold floerStep
    exact Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const 2)
  obtain ⟨Cb, hCb0, hCb⟩ := chartSobolev_smul_axis_bound isOpen_neckBox isCompact_closure_neckBox (k := k) neckBump_contDiff
  obtain ⟨Cs1, hCs10, hCs1⟩ := chartSobolev_smul_axis_bound isOpen_neckBox isCompact_closure_neckBox (k := k) hst_sm
  obtain ⟨Cs2, hCs20, hCs2⟩ := chartSobolev_smul_axis_bound isOpen_neckBox isCompact_closure_neckBox (k := k)
    (contDiff_const.sub hst_sm)
  obtain ⟨Cb1, hCb10, hCb1⟩ := chartSobolev_smul_axis_bound isOpen_neckBoxBig isCompact_closure_neckBoxBig (k := k) hst_sm
  obtain ⟨Cb2, hCb20, hCb2⟩ := chartSobolev_smul_axis_bound isOpen_neckBoxBig isCompact_closure_neckBoxBig (k := k)
    (contDiff_const.sub hst_sm)
  let η_raw : ℝ := η / (2 * (Cb + 1))
  have hη_raw : 0 < η_raw := div_pos hη_pos (by linarith)
  -- `comp_enorm_tendsto` for `Φ₁₂(t, w) = A₁.log t (A₂.exp t w)` at `w₀ = 0` on `neckBox ⊂⊂ neckBoxBig`:
  let W₁₂ : Set (ℝ × (Fin A₂.n → ℝ)) :=
    {z | z.2 ∈ A₂.dom (z.1 : FloerTime) ∧ A₂.exp (z.1 : FloerTime) z.2 ∈ A₁.image (z.1 : FloerTime)}
  have hW₁₂ : IsOpen W₁₂ :=
    (continuousOn_fst.prod A₂.smoothExp.continuousOn).isOpen_inter_preimage A₂.openDom A₁.openImage
  let Φ₁₂ : ℝ × (Fin A₂.n → ℝ) → Fin A₁.n → ℝ :=
    fun z => A₁.log (z.1 : FloerTime) (A₂.exp (z.1 : FloerTime) z.2)
  have hΦ₁₂ : ContDiffOn ℝ ∞ Φ₁₂ W₁₂ := by
    have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin A₂.n → ℝ)) (𝓘(ℝ, ℝ).prod T.I) ∞
        (fun z : ℝ × (Fin A₂.n → ℝ) => (z.1, A₂.exp (z.1 : FloerTime) z.2)) W₁₂ :=
      contMDiffOn_fst.prod_mk (A₂.smoothExp.mono fun _ hz => hz.1)
    have h2 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin A₂.n → ℝ)) 𝓘(ℝ, Fin A₁.n → ℝ) ∞ Φ₁₂ W₁₂ :=
      A₁.smoothLog.comp h1 fun _ hz => hz.2
    have h3 := (contMDiffOn_iff.1 h2).2 (0, 0) 0
    simpa [extChartAt_prod, extChartAt_model_space_eq_id] using h3
  let K : Set (ℝ × (Fin A₂.n → ℝ)) := Set.Icc (-2 : ℝ) 3 ×ˢ closedBall (0 : Fin A₂.n → ℝ) P.ρ₂'
  have hK_comp : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hKW : K ⊆ W₁₂ := fun z ⟨_, hz2⟩ => by
    have hnorm : ‖z.2‖ ≤ P.ρ₂' := by simpa only [mem_closedBall, dist_zero_right] using hz2
    have hov := P.hoverlap (z.1 : FloerTime) z.2 hnorm
    exact ⟨hov.1, hov.2.1⟩
  have hv₀_sob : ∀ j : Fin A₂.n, IsChartSobolev neckBoxBig k 2 (fun _ => (0 : ℝ)) := fun _ =>
    ⟨fun _ _ => 0, fun ab _ => ⟨by
      change chartWeakDerivWord neckBoxBig (chartDirectionWord ab) (fun _ => 0) (fun _ => 0)
      induction (chartDirectionWord ab) with
      | nil => exact EventuallyEq.rfl
      | cons _ _ ih =>
        exact ⟨fun _ => 0, ih,
          fun _ _ => ⟨neckBoxBig, self_mem_nhdsWithin, integrableOn_zero⟩,
          fun _ _ => ⟨neckBoxBig, self_mem_nhdsWithin, integrableOn_zero⟩,
          fun _ _ => by simp⟩,
      Memℒp.zero⟩⟩
  obtain ⟨η₂, hη₂_pos, hcomp₁₂⟩ := comp_enorm_tendsto hk4 isOpen_neckBoxBig isCompact_closure_neckBoxBig
    isOpen_neckBox neckBox_relCompact_neckBoxBig hW₁₂ hK_comp hKW Φ₁₂ hΦ₁₂
    (fun _ => (0 : Fin A₂.n → ℝ)) continuousOn_const
    (fun y hy => ⟨⟨hy.1.le, hy.2.1.le⟩, mem_closedBall_self P.hρ₂'_pos.le⟩) hv₀_sob hη_raw
  -- Tail thresholds for `m₁, m₂` in `A₁` and `A₂`:
  have hf1_A1 : IsFloerTail k δ P.P₁.N (m₁.stage.map.logAt false A₁) :=
    (isFloerTail_iff_bound _ _ _ _).2 P.P₁.h₁_onEnd.2
  have hf2_A1 : IsFloerTail k δ P.P₁.N (m₂.stage.map.logAt true A₁) :=
    (isFloerTail_iff_bound _ _ _ _).2 P.P₁.h₂_onEnd.2
  have hf1_A2 : IsFloerTail k δ P.P₂.N (m₁.stage.map.logAt false A₂) :=
    (isFloerTail_iff_bound _ _ _ _).2 P.P₂.h₁_onEnd.2
  have hf2_A2 : IsFloerTail k δ P.P₂.N (m₂.stage.map.logAt true A₂) :=
    (isFloerTail_iff_bound _ _ _ _).2 P.P₂.h₂_onEnd.2
  let ε₁ : ℝ := η_raw / (2 * ((Cs1 + Cs2 + 1) * Real.sqrt 3))
  let ε₂ : ℝ := η₂ / (2 * ((A₂.n : ℝ) + 1) * ((Cb1 + Cb2 + 1) * Real.sqrt 5))
  have hε₁ : 0 < ε₁ := div_pos hη_raw (by positivity)
  have hε₂ : 0 < ε₂ := div_pos hη₂_pos (by positivity)
  obtain ⟨R1_A1, hR1_A1⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.1 (floerTailNorm_tendsto_zero hf1_A1)) ε₁ hε₁)
  obtain ⟨R2_A1, hR2_A1⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.1 (floerTailNorm_tendsto_zero hf2_A1)) ε₁ hε₁)
  obtain ⟨R1_A2, hR1_A2⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.1 (floerTailNorm_tendsto_zero hf1_A2)) ε₂ hε₂)
  obtain ⟨R2_A2, hR2_A2⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.1 (floerTailNorm_tendsto_zero hf2_A2)) ε₂ hε₂)
  let L₀ : ℝ := max (neckDeformMinL P)
    (max (max (max N1a N2a) (max N1b N2b) + 2)
      (max (max R1_A1 R2_A1 + 3) (max R1_A2 R2_A2 + 4)))
  refine ⟨L₀, le_max_left _ _, fun L hL hLL₀ τ => ?_⟩
  have hL_c0 : max (max N1a N2a) (max N1b N2b) + 2 ≤ L :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hLL₀)
  have hL_t1 : max R1_A1 R2_A1 + 3 ≤ L :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hLL₀))
  have hL_t2 : max R1_A2 R2_A2 + 4 ≤ L :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hLL₀))
  obtain ⟨_, hc2A2, _, hsob1, hsob2A2, hsob2⟩ := rawNeck_cont_and_sob P hL
  refine hη (neckDeformVec P L hL τ) (fun y => ?_) (fun j => ?_)
  · -- C⁰ bound uniform in `τ`
    by_cases h2 : 2 ≤ |y 1|
    · change ‖neckBump (y 1) • _‖ ≤ η; rw [neckBump_eq_zero h2, zero_smul, norm_zero]; exact hη_pos.le
    · push_neg at h2
      have hnb := neckBump_mem_Icc (y 1)
      have hst := floerStep_mem_Icc (y 1)
      have h1a : ‖rawNeck1 (m₁ := m₁) (m₂ := m₂) A₁ L y‖ ≤ η := by
        have hm1 := (hN1a (y 0 : FloerTime) (L - y 1) (by linarith [(abs_lt.1 h2).2, le_max_left N1a N2a, le_max_left (max N1a N2a) (max N1b N2b)])).2
        have hm2 := (hN2a (y 0 : FloerTime) (y 1 + L) (by linarith [(abs_lt.1 h2).1, le_max_right N1a N2a, le_max_left (max N1a N2a) (max N1b N2b)])).2
        have h2η : 2 * η / 2 = η := by ring
        rw [h2η] at hm1 hm2
        calc ‖rawNeck1 (m₁ := m₁) (m₂ := m₂) A₁ L y‖
            ≤ ‖floerStep (y 1) • m₁.stage.map.logAt false A₁ !₂[y 0, L - y 1]‖ +
              ‖(1 - floerStep (y 1)) • m₂.stage.map.logAt true A₁ !₂[y 0, y 1 + L]‖ := norm_add_le _ _
          _ = floerStep (y 1) * ‖A₁.log (y 0 : FloerTime) (m₁.stage.map.u ((y 0 : FloerTime), -(L - y 1)))‖ +
              (1 - floerStep (y 1)) * ‖A₁.log (y 0 : FloerTime) (m₂.stage.map.u ((y 0 : FloerTime), y 1 + L))‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg hst.1, Real.norm_of_nonneg (by linarith [hst.2])]; rfl
          _ ≤ floerStep (y 1) * η + (1 - floerStep (y 1)) * η :=
              add_le_add (mul_le_mul_of_nonneg_left hm1 hst.1) (mul_le_mul_of_nonneg_left hm2 (by linarith [hst.2]))
          _ = η := by ring
      have h2a : ‖rawNeck2 (m₁ := m₁) (m₂ := m₂) A₁ A₂ L y‖ ≤ η := by
        have hm1 := (hN1b (y 0 : FloerTime) (L - y 1) (by linarith [(abs_lt.1 h2).2, le_max_left N1b N2b, le_max_right (max N1a N2a) (max N1b N2b)])).2
        have hm2 := (hN2b (y 0 : FloerTime) (y 1 + L) (by linarith [(abs_lt.1 h2).1, le_max_right N1b N2b, le_max_right (max N1a N2a) (max N1b N2b)])).2
        have h2ρ : 2 * ρ_ov / 2 = ρ_ov := by ring
        rw [h2ρ] at hm1 hm2
        have hnorm2 : ‖rawNeck2A2 (m₁ := m₁) (m₂ := m₂) A₂ L y‖ ≤ ρ_ov := by
          calc _ ≤ ‖floerStep (y 1) • m₁.stage.map.logAt false A₂ !₂[y 0, L - y 1]‖ +
                ‖(1 - floerStep (y 1)) • m₂.stage.map.logAt true A₂ !₂[y 0, y 1 + L]‖ := norm_add_le _ _
            _ = floerStep (y 1) * ‖A₂.log (y 0 : FloerTime) (m₁.stage.map.u ((y 0 : FloerTime), -(L - y 1)))‖ +
                (1 - floerStep (y 1)) * ‖A₂.log (y 0 : FloerTime) (m₂.stage.map.u ((y 0 : FloerTime), y 1 + L))‖ := by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg hst.1, Real.norm_of_nonneg (by linarith [hst.2])]; rfl
            _ ≤ floerStep (y 1) * ρ_ov + (1 - floerStep (y 1)) * ρ_ov :=
                add_le_add (mul_le_mul_of_nonneg_left hm1 hst.1) (mul_le_mul_of_nonneg_left hm2 (by linarith [hst.2]))
            _ = ρ_ov := by ring
        have hov := (h_ov (y 0 : FloerTime) _ hnorm2).2.2
        have h2η : 2 * η / 2 = η := by ring
        rwa [h2η] at hov
      have hτ0 : 0 ≤ (τ : ℝ) := τ.2.1
      have hτ1 : 0 ≤ 1 - (τ : ℝ) := sub_nonneg.2 τ.2.2
      have hcvx : ‖(1 - (τ : ℝ)) • rawNeck1 (m₁ := m₁) (m₂ := m₂) A₁ L y +
          (τ : ℝ) • rawNeck2 (m₁ := m₁) (m₂ := m₂) A₁ A₂ L y‖ ≤ η := by
        calc _ ≤ ‖(1 - (τ : ℝ)) • rawNeck1 (m₁ := m₁) (m₂ := m₂) A₁ L y‖ +
              ‖(τ : ℝ) • rawNeck2 (m₁ := m₁) (m₂ := m₂) A₁ A₂ L y‖ := norm_add_le _ _
          _ = (1 - (τ : ℝ)) * ‖rawNeck1 (m₁ := m₁) (m₂ := m₂) A₁ L y‖ +
              (τ : ℝ) * ‖rawNeck2 (m₁ := m₁) (m₂ := m₂) A₁ A₂ L y‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg hτ1, Real.norm_of_nonneg hτ0]
          _ ≤ (1 - (τ : ℝ)) * η + (τ : ℝ) * η :=
              add_le_add (mul_le_mul_of_nonneg_left h1a hτ1) (mul_le_mul_of_nonneg_left h2a hτ0)
          _ = η := by ring
      change ‖neckBump (y 1) • _‖ ≤ η
      rw [norm_smul, Real.norm_of_nonneg hnb.1]
      nlinarith [norm_nonneg ((1 - (τ : ℝ)) • rawNeck1 (m₁ := m₁) (m₂ := m₂) A₁ L y +
        (τ : ℝ) • rawNeck2 (m₁ := m₁) (m₂ := m₂) A₁ A₂ L y)]
  · -- W^{k,2}(neckBox) bound uniform in `τ`
    have hL_N1 : P.P₁.N + 4 ≤ L := by
      have h1 : max P.P₁.N P.P₂.N + 4 ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
      linarith [le_max_left P.P₁.N P.P₂.N]
    have hL_N2 : P.P₂.N + 4 ≤ L := by
      have h1 : max P.P₁.N P.P₂.N + 4 ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
      linarith [le_max_right P.P₁.N P.P₂.N]
    have hL_4 : (4 : ℝ) ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
    -- Bound `rawNeck1` on `neckBox` by `η_raw`
    have hraw1_bd : chartSobolevENorm neckBox k 2 (fun y => rawNeck1 (m₁ := m₁) (m₂ := m₂) A₁ L y j) ≤
        ENNReal.ofReal η_raw := by
      have s1 := chartSobolev_reflect_le_floerTailNorm (m := 1) (N := P.P₁.N) (L := L) (c := 3) hδ (by linarith) (by linarith) hf1_A1 j
      have s2 := chartSobolev_shift_le_floerTailNorm (m := 1) (N := P.P₁.N) (L := L) (c := 3) hδ (by linarith) (by linarith) hf2_A1 j
      have hbox_eq : rectBox (-(1 : ℕ) : ℝ) ((1 : ℕ) + 1 : ℝ) 3 = neckBox := by unfold neckBox; norm_num
      rw [hbox_eq] at s1 s2
      have htri := enorm_add_le_neck isOpen_neckBox (hCs1 s1.1).1 (hCs2 s2.1).1
      have hr1 := hR1_A1 (L - 3) (by linarith [le_max_left R1_A1 R2_A1])
      have hr2 := hR2_A1 (L - 3) (by linarith [le_max_right R1_A1 R2_A1])
      rw [Real.dist_eq, sub_zero, abs_of_nonneg floerTailNorm_nonneg] at hr1 hr2
      calc chartSobolevENorm neckBox k 2 (fun y => rawNeck1 (m₁ := m₁) (m₂ := m₂) A₁ L y j)
          ≤ chartSobolevENorm neckBox k 2 (fun y => floerStep (y 1) * m₁.stage.map.logAt false A₁ !₂[y 0, L - y 1] j) +
            chartSobolevENorm neckBox k 2 (fun y => (1 - floerStep (y 1)) * m₂.stage.map.logAt true A₁ !₂[y 0, y 1 + L] j) := htri
        _ ≤ ENNReal.ofReal Cs1 * ENNReal.ofReal (Real.sqrt 3 * floerTailNorm k δ (L - 3) (m₁.stage.map.logAt false A₁)) +
            ENNReal.ofReal Cs2 * ENNReal.ofReal (Real.sqrt 3 * floerTailNorm k δ (L - 3) (m₂.stage.map.logAt true A₁)) :=
            add_le_add ((hCs1 s1.1).2.trans (mul_le_mul_left' (by simpa only [Nat.cast_one, mul_one, show (2 : ℝ) + 1 = 3 by norm_num] using s1.2) _))
              ((hCs2 s2.1).2.trans (mul_le_mul_left' (by simpa only [Nat.cast_one, mul_one, show (2 : ℝ) + 1 = 3 by norm_num] using s2.2) _))
        _ ≤ ENNReal.ofReal η_raw := by
            have hnn1 : 0 ≤ Real.sqrt 3 * floerTailNorm k δ (L - 3) (m₁.stage.map.logAt false A₁) :=
              mul_nonneg (Real.sqrt_nonneg _) floerTailNorm_nonneg
            have hnn2 : 0 ≤ Real.sqrt 3 * floerTailNorm k δ (L - 3) (m₂.stage.map.logAt true A₁) :=
              mul_nonneg (Real.sqrt_nonneg _) floerTailNorm_nonneg
            rw [← ENNReal.ofReal_mul hCs10, ← ENNReal.ofReal_mul hCs20,
              ← ENNReal.ofReal_add (mul_nonneg hCs10 hnn1) (mul_nonneg hCs20 hnn2)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hp : 0 < (Cs1 + Cs2 + 1) * Real.sqrt 3 := mul_pos (by linarith) (Real.sqrt_pos.2 (by norm_num))
            have hlt1 : (Cs1 + Cs2 + 1) * Real.sqrt 3 * floerTailNorm k δ (L - 3) (m₁.stage.map.logAt false A₁) < η_raw / 2 := by
              have := mul_lt_mul_of_pos_left hr1 hp
              have heq : (Cs1 + Cs2 + 1) * Real.sqrt 3 * ε₁ = η_raw / 2 := by
                dsimp [ε₁]; field_simp [hp.ne']; ring
              linarith
            have hlt2 : (Cs1 + Cs2 + 1) * Real.sqrt 3 * floerTailNorm k δ (L - 3) (m₂.stage.map.logAt true A₁) < η_raw / 2 := by
              have := mul_lt_mul_of_pos_left hr2 hp
              have heq : (Cs1 + Cs2 + 1) * Real.sqrt 3 * ε₁ = η_raw / 2 := by
                dsimp [ε₁]; field_simp [hp.ne']; ring
              linarith
            nlinarith
    -- Bound `rawNeck2` on `neckBox` by `η_raw` via `hcomp₁₂`:
    have hraw2_bd : chartSobolevENorm neckBox k 2 (fun y => rawNeck2 (m₁ := m₁) (m₂ := m₂) A₁ A₂ L y j) ≤
        ENNReal.ofReal η_raw := by
      have hsum_big : (∑ i : Fin A₂.n,
          chartSobolevENorm neckBoxBig k 2 (fun y => rawNeck2A2 (m₁ := m₁) (m₂ := m₂) A₂ L y i - 0)) ≤
          ENNReal.ofReal η₂ := by
        simp only [sub_zero]
        have heach_i : ∀ i : Fin A₂.n,
            chartSobolevENorm neckBoxBig k 2 (fun y => rawNeck2A2 (m₁ := m₁) (m₂ := m₂) A₂ L y i) ≤
              ENNReal.ofReal (η₂ / ((A₂.n : ℝ) + 1)) := fun i => by
          have s1 := chartSobolev_reflect_le_floerTailNorm (m := 2) (N := P.P₂.N) (L := L) (c := 7 / 2) hδ (by linarith) (by linarith) hf1_A2 i
          have s2 := chartSobolev_shift_le_floerTailNorm (m := 2) (N := P.P₂.N) (L := L) (c := 7 / 2) hδ (by linarith) (by linarith) hf2_A2 i
          have hbox_eq : rectBox (-(2 : ℕ) : ℝ) ((2 : ℕ) + 1 : ℝ) (7 / 2) = neckBoxBig := by unfold neckBoxBig; norm_num
          rw [hbox_eq] at s1 s2
          have htri := enorm_add_le_neck isOpen_neckBoxBig (hCb1 s1.1).1 (hCb2 s2.1).1
          have hr1 := hR1_A2 (L - 7 / 2) (by linarith [le_max_left R1_A2 R2_A2])
          have hr2 := hR2_A2 (L - 7 / 2) (by linarith [le_max_right R1_A2 R2_A2])
          rw [Real.dist_eq, sub_zero, abs_of_nonneg floerTailNorm_nonneg] at hr1 hr2
          calc chartSobolevENorm neckBoxBig k 2 (fun y => rawNeck2A2 (m₁ := m₁) (m₂ := m₂) A₂ L y i)
              ≤ ENNReal.ofReal Cb1 * ENNReal.ofReal (Real.sqrt 5 * floerTailNorm k δ (L - 7 / 2) (m₁.stage.map.logAt false A₂)) +
                ENNReal.ofReal Cb2 * ENNReal.ofReal (Real.sqrt 5 * floerTailNorm k δ (L - 7 / 2) (m₂.stage.map.logAt true A₂)) :=
                htri.trans (add_le_add
                  ((hCb1 s1.1).2.trans (mul_le_mul_left' (by simpa only [Nat.cast_ofNat, show (2 : ℝ) * 2 + 1 = 5 by norm_num] using s1.2) _))
                  ((hCb2 s2.1).2.trans (mul_le_mul_left' (by simpa only [Nat.cast_ofNat, show (2 : ℝ) * 2 + 1 = 5 by norm_num] using s2.2) _)))
            _ ≤ ENNReal.ofReal (η₂ / ((A₂.n : ℝ) + 1)) := by
                have hnn1 : 0 ≤ Real.sqrt 5 * floerTailNorm k δ (L - 7 / 2) (m₁.stage.map.logAt false A₂) :=
                  mul_nonneg (Real.sqrt_nonneg _) floerTailNorm_nonneg
                have hnn2 : 0 ≤ Real.sqrt 5 * floerTailNorm k δ (L - 7 / 2) (m₂.stage.map.logAt true A₂) :=
                  mul_nonneg (Real.sqrt_nonneg _) floerTailNorm_nonneg
                rw [← ENNReal.ofReal_mul hCb10, ← ENNReal.ofReal_mul hCb20,
                  ← ENNReal.ofReal_add (mul_nonneg hCb10 hnn1) (mul_nonneg hCb20 hnn2)]
                refine ENNReal.ofReal_le_ofReal ?_
                have hp : 0 < (Cb1 + Cb2 + 1) * Real.sqrt 5 := mul_pos (by linarith) (Real.sqrt_pos.2 (by norm_num))
                have hlt1 : (Cb1 + Cb2 + 1) * Real.sqrt 5 * floerTailNorm k δ (L - 7 / 2) (m₁.stage.map.logAt false A₂) <
                    η₂ / ((A₂.n : ℝ) + 1) / 2 := by
                  have := mul_lt_mul_of_pos_left hr1 hp
                  have heq : (Cb1 + Cb2 + 1) * Real.sqrt 5 * ε₂ = η₂ / ((A₂.n : ℝ) + 1) / 2 := by
                    dsimp [ε₂]; field_simp [hp.ne', show (A₂.n : ℝ) + 1 ≠ 0 by positivity]; ring
                  linarith
                have hlt2 : (Cb1 + Cb2 + 1) * Real.sqrt 5 * floerTailNorm k δ (L - 7 / 2) (m₂.stage.map.logAt true A₂) <
                    η₂ / ((A₂.n : ℝ) + 1) / 2 := by
                  have := mul_lt_mul_of_pos_left hr2 hp
                  have heq : (Cb1 + Cb2 + 1) * Real.sqrt 5 * ε₂ = η₂ / ((A₂.n : ℝ) + 1) / 2 := by
                    dsimp [ε₂]; field_simp [hp.ne', show (A₂.n : ℝ) + 1 ≠ 0 by positivity]; ring
                  linarith
                nlinarith
        calc (∑ i : Fin A₂.n, chartSobolevENorm neckBoxBig k 2 (fun y => rawNeck2A2 (m₁ := m₁) (m₂ := m₂) A₂ L y i))
            ≤ ∑ _i : Fin A₂.n, ENNReal.ofReal (η₂ / ((A₂.n : ℝ) + 1)) := Finset.sum_le_sum fun i _ => heach_i i
          _ = (A₂.n : ℝ≥0∞) * ENNReal.ofReal (η₂ / ((A₂.n : ℝ) + 1)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ ENNReal.ofReal η₂ := by
              rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
              refine ENNReal.ofReal_le_ofReal ?_
              rw [mul_div_assoc']
              exact div_le_of_le_mul₀ (by positivity) (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) A₂.n])
      have hmemK : ∀ y ∈ neckBoxBig, (y 0, rawNeck2A2 (m₁ := m₁) (m₂ := m₂) A₂ L y) ∈ K := fun y hy =>
        ⟨⟨hy.1.le, hy.2.1.le⟩, mem_closedBall.2 (by rw [dist_zero_right]; exact rawNeck2A2_norm_le P hL hy.2.2)⟩
      have hbd := (hcomp₁₂ _ (hc2A2.mono fun _ hy => hy.2.2) hmemK hsum_big).2
      have hzero : ∀ y : PlaneCoord, Φ₁₂ (y 0, 0) j = 0 := fun y => by
        change A₁.log (y 0 : FloerTime) (A₂.exp (y 0 : FloerTime) 0) j = 0
        rw [A₂.center, A₁.log_center]; rfl
      have hcongr : chartSobolevENorm neckBox k 2 (fun y => rawNeck2 (m₁ := m₁) (m₂ := m₂) A₁ A₂ L y j) =
          chartSobolevENorm neckBox k 2 (fun y => Φ₁₂ (y 0, rawNeck2A2 (m₁ := m₁) (m₂ := m₂) A₂ L y) j - Φ₁₂ (y 0, 0) j) := by
        congr 1; ext y; rw [hzero y, sub_zero]; rfl
      rw [hcongr]
      exact (Finset.single_le_sum (fun _ _ => zero_le _) (Finset.mem_univ j)).trans hbd.le
    -- Combine `(1 - τ) • rawNeck1 + τ • rawNeck2` and multiply by `neckBump`:
    have hτ0 : 0 ≤ (τ : ℝ) := τ.2.1
    have hτ1 : 0 ≤ 1 - (τ : ℝ) := sub_nonneg.2 τ.2.2
    obtain ⟨_, _, hmul_1⟩ := chartSobolev_smul_axis_bound isOpen_neckBox isCompact_closure_neckBox (k := k)
      (contDiff_const (c := 1 - (τ : ℝ)))
    obtain ⟨_, _, hmul_2⟩ := chartSobolev_smul_axis_bound isOpen_neckBox isCompact_closure_neckBox (k := k)
      (contDiff_const (c := (τ : ℝ)))
    have hcvx_sob : IsChartSobolev neckBox k 2 (fun y => (1 - (τ : ℝ)) * rawNeck1 (m₁ := m₁) (m₂ := m₂) A₁ L y j +
        (τ : ℝ) * rawNeck2 (m₁ := m₁) (m₂ := m₂) A₁ A₂ L y j) :=
      isChartSobolev_add_neck isOpen_neckBox (hmul_1 (hsob1 j)).1 (hmul_2 (hsob2 j)).1
    have hcvx_bd : chartSobolevENorm neckBox k 2 (fun y => (1 - (τ : ℝ)) * rawNeck1 (m₁ := m₁) (m₂ := m₂) A₁ L y j +
        (τ : ℝ) * rawNeck2 (m₁ := m₁) (m₂ := m₂) A₁ A₂ L y j) ≤ ENNReal.ofReal (2 * η_raw) := by
      have htri := enorm_add_le_neck isOpen_neckBox (hmul_1 (hsob1 j)).1 (hmul_2 (hsob2 j)).1
      have hs1 := enorm_smul_le_neck (1 - (τ : ℝ)) (hsob1 j)
      have hs2 := enorm_smul_le_neck (τ : ℝ) (hsob2 j)
      have habs1 : |1 - (τ : ℝ)| ≤ 1 := by rw [abs_of_nonneg hτ1]; linarith
      have habs2 : |(τ : ℝ)| ≤ 1 := by rw [abs_of_nonneg hτ0]; exact τ.2.2
      calc _ ≤ ENNReal.ofReal |1 - (τ : ℝ)| * ENNReal.ofReal η_raw + ENNReal.ofReal |(τ : ℝ)| * ENNReal.ofReal η_raw :=
            htri.trans (add_le_add (hs1.trans (mul_le_mul_left' hraw1_bd _)) (hs2.trans (mul_le_mul_left' hraw2_bd _)))
        _ ≤ ENNReal.ofReal 1 * ENNReal.ofReal η_raw + ENNReal.ofReal 1 * ENNReal.ofReal η_raw :=
            add_le_add (mul_le_mul_right' (ENNReal.ofReal_le_ofReal habs1) _)
              (mul_le_mul_right' (ENNReal.ofReal_le_ofReal habs2) _)
        _ = ENNReal.ofReal (2 * η_raw) := by
            simp only [ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_add hη_raw.le hη_raw.le]; congr 1; ring
    calc chartSobolevENorm neckBox k 2 (fun y => (neckDeformVec P L hL τ).val y j)
        ≤ ENNReal.ofReal Cb * chartSobolevENorm neckBox k 2 (fun y =>
            (1 - (τ : ℝ)) * rawNeck1 (m₁ := m₁) (m₂ := m₂) A₁ L y j +
              (τ : ℝ) * rawNeck2 (m₁ := m₁) (m₂ := m₂) A₁ A₂ L y j) := (hCb hcvx_sob).2
      _ ≤ ENNReal.ofReal Cb * ENNReal.ofReal (2 * η_raw) := mul_le_mul_left' hcvx_bd _
      _ ≤ ENNReal.ofReal η := by
          rw [← ENNReal.ofReal_mul hCb0]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : Cb * (2 * η_raw) ≤ (Cb + 1) * (2 * η_raw) := by nlinarith
          have h2 : (Cb + 1) * (2 * η_raw) = η := by
            dsimp [η_raw]; field_simp [show (Cb + 1) ≠ 0 by linarith]; ring
          linarith

/-- For fixed `L ≥ neckDeformMinL P`, `τ ↦ neckDeformStage P L hL τ` is continuous into
`(FloerStage T q q k δ 0, FloerStage.standard T q q k δ 0)`. -/
theorem continuous_neckDeformStage {m₁ : FloerModelledDatum T p q k δ}
    {m₂ : FloerModelledDatum T q r k δ} {A₁ A₂ : FloerTube q}
    (P : TubeDeformThreshold m₁ m₂ A₁ A₂) (L : ℝ) (hL : neckDeformMinL P ≤ L) :
    @Continuous unitInterval (FloerStage T q q k δ 0) inferInstance
      (FloerStage.standard T q q k δ 0) (neckDeformStage P L hL) := by
  letI := T.σ.manifold
  letI := T.σ.finite
  have hk4 : 4 ≤ k := le_trans (by norm_num) m₁.stage.small.1
  have htop_eq := (floerTopologyAnalysis T q q k δ).2 0 (fun b => match b with | true => A₁ | false => A₁) 2 (by norm_num)
  rw [← htop_eq, FloerStage.topology, continuous_induced_rng, continuous_generateFrom_iff]
  rintro _ hb
  cases hb with
  | h a x j K _ _ ε _ =>
    rcases Classical.em (∀ y ∈ K,
        ‖iteratedFDeriv ℝ j ((constOrbitStage m₁ A₁).path.hCoord x) y -
          iteratedFDeriv ℝ j (a.hCoord x) y‖ < ε) with hp | hp
    · convert isOpen_univ; ext _; exact iff_true_intro hp
    · convert isOpen_empty; ext _; exact iff_false_intro hp
  | j a x u j K _ _ ε _ =>
    rcases Classical.em (∀ y ∈ K,
        ‖iteratedFDeriv ℝ j ((constOrbitStage m₁ A₁).path.jCoord x u) y -
          iteratedFDeriv ℝ j (a.jCoord x u) y‖ < ε) with hp | hp
    · convert isOpen_univ; ext _; exact iff_true_intro hp
    · convert isOpen_empty; ext _; exact iff_false_intro hp
  | tail a _ b B hB N hN _ ε _ =>
    cases b with
    | true =>
      have hBA : B = A₁ := Set.mem_singleton_iff.1 hB
      subst B
      have heq_pred : ∀ τ : unitInterval,
          ((neckDeformStage P L hL τ).map.inTube true A₁ N ∧
            FloerTailBound k δ N (fun y => (neckDeformStage P L hL τ).map.logAt true A₁ y - a.logAt true A₁ y)
              (ENNReal.ofReal (ε ^ 2))) ↔
          ((constOrbitStage m₁ A₁).map.inTube true A₁ N ∧
            FloerTailBound k δ N (fun y => (constOrbitStage m₁ A₁).map.logAt true A₁ y - a.logAt true A₁ y)
              (ENNReal.ofReal (ε ^ 2))) := fun τ => by
        have heq_out : ∀ y : PlaneCoord, N ≤ y 1 →
            (neckDeformStage P L hL τ).map.outward true y = (constOrbitStage m₁ A₁).map.outward true y := fun y hy => by
          have h2 : 2 ≤ y 1 := hN.trans hy
          exact mkNeckMap_eq_loop A₁ P.P₁.ρ P.P₁.hρ_pos P.P₁.hρ_dom (neckDeformVec P L hL τ) (y 0 : FloerTime)
            (by simp only [↓reduceIte, abs_of_nonneg (by linarith : (0 : ℝ) ≤ y 1)]; exact h2)
        refine and_congr ⟨fun h y hy => by
          change (constOrbitStage m₁ A₁).map.outward true y ∈ A₁.image (y 0 : FloerTime)
          rw [← heq_out y hy]; exact h y hy,
          fun h y hy => by
          change (neckDeformStage P L hL τ).map.outward true y ∈ A₁.image (y 0 : FloerTime)
          rw [heq_out y hy]; exact h y hy⟩ ?_
        have hae : ∀ i, (fun y => ((neckDeformStage P L hL τ).map.logAt true A₁ y - a.logAt true A₁ y) i) =ᵐ[volume.restrict (endStrip N)]
            (fun y => ((constOrbitStage m₁ A₁).map.logAt true A₁ y - a.logAt true A₁ y) i) := fun i => by
          filter_upwards [ae_restrict_mem (isOpen_endStrip' N).measurableSet] with y hy
          simp only [Pi.sub_apply, FloerCylinderMap.logAt, heq_out y (show N < y 1 from hy).le]
        constructor <;> rintro ⟨G, hG, hlt⟩ <;> refine ⟨G, fun i ab hab => ?_, hlt⟩
        · exact ⟨(chartWeakDerivWord_congr _ _ (hae i) _).1 (hG i ab hab).1, (hG i ab hab).2⟩
        · exact ⟨(chartWeakDerivWord_congr _ _ (hae i) _).2 (hG i ab hab).1, (hG i ab hab).2⟩
      rcases Classical.em ((constOrbitStage m₁ A₁).map.inTube true A₁ N ∧
          FloerTailBound k δ N (fun y => (constOrbitStage m₁ A₁).map.logAt true A₁ y - a.logAt true A₁ y)
            (ENNReal.ofReal (ε ^ 2))) with hp | hp
      · convert isOpen_univ; ext τ; exact (heq_pred τ).trans (iff_true_intro hp)
      · convert isOpen_empty; ext τ; exact (heq_pred τ).trans (iff_false_intro hp)
    | false =>
      have hBA : B = A₁ := Set.mem_singleton_iff.1 hB
      subst B
      have heq_pred : ∀ τ : unitInterval,
          ((neckDeformStage P L hL τ).map.inTube false A₁ N ∧
            FloerTailBound k δ N (fun y => (neckDeformStage P L hL τ).map.logAt false A₁ y - a.logAt false A₁ y)
              (ENNReal.ofReal (ε ^ 2))) ↔
          ((constOrbitStage m₁ A₁).map.inTube false A₁ N ∧
            FloerTailBound k δ N (fun y => (constOrbitStage m₁ A₁).map.logAt false A₁ y - a.logAt false A₁ y)
              (ENNReal.ofReal (ε ^ 2))) := fun τ => by
        have heq_out : ∀ y : PlaneCoord, N ≤ y 1 →
            (neckDeformStage P L hL τ).map.outward false y = (constOrbitStage m₁ A₁).map.outward false y := fun y hy => by
          have h2 : 2 ≤ y 1 := hN.trans hy
          exact mkNeckMap_eq_loop A₁ P.P₁.ρ P.P₁.hρ_pos P.P₁.hρ_dom (neckDeformVec P L hL τ) (y 0 : FloerTime)
            (by simp only [Bool.false_eq_true, ↓reduceIte, abs_neg, abs_of_nonneg (by linarith : (0 : ℝ) ≤ y 1)]; exact h2)
        refine and_congr ⟨fun h y hy => by
          change (constOrbitStage m₁ A₁).map.outward false y ∈ A₁.image (y 0 : FloerTime)
          rw [← heq_out y hy]; exact h y hy,
          fun h y hy => by
          change (neckDeformStage P L hL τ).map.outward false y ∈ A₁.image (y 0 : FloerTime)
          rw [heq_out y hy]; exact h y hy⟩ ?_
        have hae : ∀ i, (fun y => ((neckDeformStage P L hL τ).map.logAt false A₁ y - a.logAt false A₁ y) i) =ᵐ[volume.restrict (endStrip N)]
            (fun y => ((constOrbitStage m₁ A₁).map.logAt false A₁ y - a.logAt false A₁ y) i) := fun i => by
          filter_upwards [ae_restrict_mem (isOpen_endStrip' N).measurableSet] with y hy
          simp only [Pi.sub_apply, FloerCylinderMap.logAt, heq_out y (show N < y 1 from hy).le]
        constructor <;> rintro ⟨G, hG, hlt⟩ <;> refine ⟨G, fun i ab hab => ?_, hlt⟩
        · exact ⟨(chartWeakDerivWord_congr _ _ (hae i) _).1 (hG i ab hab).1, (hG i ab hab).2⟩
        · exact ⟨(chartWeakDerivWord_congr _ _ (hae i) _).2 (hG i ab hab).1, (hG i ab hab).2⟩
      rcases Classical.em ((constOrbitStage m₁ A₁).map.inTube false A₁ N ∧
          FloerTailBound k δ N (fun y => (constOrbitStage m₁ A₁).map.logAt false A₁ y - a.logAt false A₁ y)
            (ENNReal.ofReal (ε ^ 2))) with hp | hp
      · convert isOpen_univ; ext τ; exact (heq_pred τ).trans (iff_true_intro hp)
      · convert isOpen_empty; ext τ; exact (heq_pred τ).trans (iff_false_intro hp)
  | core a ha x U hU hUc haU n e ε hε =>
    -- Joint continuity of `(τ, y) ↦ (neckDeformVec P L hL τ).val y`
    have hjoint_v : Continuous (fun p : unitInterval × PlaneCoord => (neckDeformVec P L hL p.1).val p.2) := by
      have hc0 : Continuous (fun y : PlaneCoord => (neckDeformVec P L hL 0).val y) := (neckDeformVec P L hL 0).cont
      have hc1 : Continuous (fun y : PlaneCoord => (neckDeformVec P L hL 1).val y) := (neckDeformVec P L hL 1).cont
      have heq : (fun p : unitInterval × PlaneCoord => (neckDeformVec P L hL p.1).val p.2) =
          fun p => (1 - (p.1 : ℝ)) • (neckDeformVec P L hL 0).val p.2 + (p.1 : ℝ) • (neckDeformVec P L hL 1).val p.2 := by
        ext ⟨τ, y⟩ j
        simp only [neckDeformVec, Set.Icc.coe_zero, Set.Icc.coe_one, sub_zero, sub_self, one_smul, zero_smul,
          add_zero, zero_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [heq]
      exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul (hc0.comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_fst).smul (hc1.comp continuous_snd))
    have hjoint_out : Continuous (fun p : unitInterval × PlaneCoord => (neckDeformStage P L hL p.1).map.outward true p.2) := by
      have heq : (fun p : unitInterval × PlaneCoord => (neckDeformStage P L hL p.1).map.outward true p.2) =
          fun p => A₁.exp (p.2 0 : FloerTime) ((neckDeformVec P L hL p.1).val p.2) := by
        ext p; exact mkNeckMap_outward_true A₁ P.P₁.ρ P.P₁.hρ_pos P.P₁.hρ_dom (neckDeformVec P L hL p.1) p.2
      rw [heq]
      exact A₁.smoothExp.continuousOn.comp_continuous
        (((EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.comp continuous_snd).prod_mk hjoint_v)
        fun p => P.P₁.hρ_dom _ _ (((neckDeformVec P L hL p.1).norm_le p.2).trans (by linarith [P.P₁.hρ_pos]))
    rw [isOpen_iff_mem_nhds]
    intro τ₀ ⟨hpatch₀, hnorm₀⟩
    have hev_patch : ∀ᶠ τ : unitInterval in 𝓝 τ₀, (neckDeformStage P L hL τ).map.inPatch x U :=
      hUc.eventually_forall_of_forall_eventually fun y hy =>
        ((isOpen_extChartAt_source x).preimage hjoint_out).mem_nhds (hpatch₀ hy)
    -- Local ball continuity at each `y₀ ∈ closure U` using `comp_enorm_tendsto`
    have hball_ex : ∀ y₀ ∈ closure U, ∃ rad : ℝ, 0 < rad ∧ ∀ i : Fin n,
        Tendsto (fun τ : unitInterval =>
          chartSobolevENorm (ball y₀ rad) k 2
            (fun y => (neckDeformStage P L hL τ).map.coord x e y i - (neckDeformStage P L hL τ₀).map.coord x e y i))
          (𝓝 τ₀) (𝓝 0) := by
      intro y₀ hy₀
      let W : Set (ℝ × (Fin A₁.n → ℝ)) :=
        {z | z.2 ∈ A₁.dom (z.1 : FloerTime) ∧ A₁.exp (z.1 : FloerTime) z.2 ∈ (extChartAt T.I x).source}
      have hW : IsOpen W :=
        A₁.smoothExp.continuousOn.isOpen_inter_preimage A₁.openDom (isOpen_extChartAt_source x)
      let Φ : ℝ × (Fin A₁.n → ℝ) → Fin n → ℝ :=
        fun z => e (extChartAt T.I x (A₁.exp (z.1 : FloerTime) z.2))
      have hΦ : ContDiffOn ℝ ∞ Φ W := by
        have h1' : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin A₁.n → ℝ)) T.I ∞
            (fun z : ℝ × (Fin A₁.n → ℝ) => A₁.exp (z.1 : FloerTime) z.2) W :=
          A₁.smoothExp.mono fun _ hz => hz.1
        have h2' : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin A₁.n → ℝ)) 𝓘(ℝ, T.E) ∞
            (fun z : ℝ × (Fin A₁.n → ℝ) => extChartAt T.I x (A₁.exp (z.1 : FloerTime) z.2)) W :=
          (contMDiffOn_extChartAt (I := T.I) (x := x)).comp h1'
            (fun _ hz => by simpa [extChartAt_source] using hz.2)
        exact e.contDiff.comp_contDiffOn (by
          have h3 := (contMDiffOn_iff.1 h2').2 (0, 0) 0
          simpa [extChartAt_prod, extChartAt_model_space_eq_id] using h3)
      let F_log : unitInterval × PlaneCoord → ℝ × (Fin A₁.n → ℝ) :=
        fun p => (p.2 0, (neckDeformVec P L hL p.1).val p.2)
      have hF_cont : Continuous F_log :=
        ((EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.comp continuous_snd).prod_mk hjoint_v
      have hmemW0 : F_log (τ₀, y₀) ∈ W := by
        refine ⟨P.P₁.hρ_dom _ _ (((neckDeformVec P L hL τ₀).norm_le y₀).trans (by linarith [P.P₁.hρ_pos])), ?_⟩
        rw [← mkNeckMap_outward_true A₁ P.P₁.ρ P.P₁.hρ_pos P.P₁.hρ_dom (neckDeformVec P L hL τ₀) y₀]
        exact hpatch₀ hy₀
      obtain ⟨r₁, hr₁, hball⟩ := Metric.isOpen_iff.1 (hW.preimage hF_cont) (τ₀, y₀) hmemW0
      let δτ : ℝ := r₁ / 2
      let U₀ : Set PlaneCoord := ball y₀ (r₁ / 2)
      let B₀ : Set PlaneCoord := ball y₀ (r₁ / 4)
      have hU₀c : IsCompact (closure U₀) := by rw [closure_ball y₀ (by positivity)]; exact isCompact_closedBall _ _
      have hBU : IsChartRelCompact B₀ U₀ :=
        ⟨by rw [closure_ball y₀ (by positivity)]; exact isCompact_closedBall _ _, fun y hy => by
          rw [closure_ball y₀ (by positivity)] at hy
          exact mem_ball.2 ((mem_closedBall.1 hy).trans_lt (by linarith))⟩
      let K : Set (ℝ × (Fin A₁.n → ℝ)) := F_log '' (closedBall τ₀ δτ ×ˢ closure U₀)
      have hK_comp : IsCompact K := ((isCompact_closedBall τ₀ δτ).prod hU₀c).image hF_cont
      have hKW : K ⊆ W := by
        rintro _ ⟨⟨τ, y⟩, ⟨hτ, hy⟩, rfl⟩
        rw [closure_ball y₀ (by positivity)] at hy
        refine hball (Metric.mem_ball.2 ?_)
        rw [Prod.dist_eq]
        exact max_lt ((mem_closedBall.1 hτ).trans_lt (by dsimp [δτ]; linarith))
          ((mem_closedBall.1 hy).trans_lt (by linarith))
      obtain ⟨_, _, hsob_U₀⟩ := NeckLogVec.sobolev_and_enorm_le (A₁ := A₁) (k := k) (ρ := P.P₁.ρ) isOpen_ball hU₀c
      have hdiff_sob : ∀ j : Fin A₁.n, IsChartSobolev U₀ k 2
          (fun y => (neckDeformVec P L hL 1).val y j - (neckDeformVec P L hL 0).val y j) := fun j =>
        isChartSobolev_sub_neck isOpen_ball (hsob_U₀ (neckDeformVec P L hL 1) j).1 (hsob_U₀ (neckDeformVec P L hL 0) j).1
      let Csum : ℝ≥0∞ := ∑ j : Fin A₁.n, chartSobolevENorm U₀ k 2
        (fun y => (neckDeformVec P L hL 1).val y j - (neckDeformVec P L hL 0).val y j)
      have hCsum_ne : Csum ≠ ⊤ :=
        ENNReal.sum_ne_top.2 fun j _ => FloerLinearization.Continuity.Norms.TgtPatch.enorm_ne isOpen_ball (hdiff_sob j)
      refine ⟨r₁ / 4, by positivity, fun i => ?_⟩
      rw [ENNReal.tendsto_nhds_zero]
      intro ε' hε'
      let εr : ℝ := if ε' = ⊤ then 1 else ε'.toReal
      have hεr_pos : 0 < εr := by dsimp [εr]; split_ifs with ht; exact zero_lt_one; exact ENNReal.toReal_pos hε'.ne' ht
      have hεr_le : ENNReal.ofReal εr ≤ ε' := by dsimp [εr]; split_ifs with ht; rw [ht]; exact le_top; rw [ENNReal.ofReal_toReal ht]
      obtain ⟨η, hη, hcomp⟩ := comp_enorm_tendsto hk4 isOpen_ball hU₀c isOpen_ball hBU
        hW hK_comp hKW Φ hΦ (neckDeformVec P L hL τ₀).val (neckDeformVec P L hL τ₀).cont.continuousOn
        (fun y hy => ⟨(τ₀, y), ⟨mem_closedBall_self (by positivity), subset_closure hy⟩, rfl⟩)
        (fun j => (hsob_U₀ (neckDeformVec P L hL τ₀) j).1) hεr_pos
      let rτ : ℝ := min δτ (η / (Csum.toReal + 1))
      have hrτ : 0 < rτ := lt_min (by positivity) (div_pos hη (by linarith [ENNReal.toReal_nonneg (a := Csum)]))
      filter_upwards [Metric.ball_mem_nhds τ₀ hrτ] with τ hτ
      have hdist_lt : |(τ : ℝ) - (τ₀ : ℝ)| < rτ := by
        simpa [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] using hτ
      have hτ_cb : τ ∈ closedBall τ₀ δτ := by
        rw [mem_closedBall, Subtype.dist_eq, Real.dist_eq]
        exact (hdist_lt.trans_le (min_le_left _ _)).le
      have hclose : (∑ j : Fin A₁.n, chartSobolevENorm U₀ k 2
          (fun y => (neckDeformVec P L hL τ).val y j - (neckDeformVec P L hL τ₀).val y j)) ≤ ENNReal.ofReal η := by
        have hterm : ∀ j : Fin A₁.n,
            chartSobolevENorm U₀ k 2 (fun y => (neckDeformVec P L hL τ).val y j - (neckDeformVec P L hL τ₀).val y j) ≤
              ENNReal.ofReal |(τ : ℝ) - (τ₀ : ℝ)| * chartSobolevENorm U₀ k 2
                (fun y => (neckDeformVec P L hL 1).val y j - (neckDeformVec P L hL 0).val y j) := fun j => by
          have heq : (fun y => (neckDeformVec P L hL τ).val y j - (neckDeformVec P L hL τ₀).val y j) =
              fun y => ((τ : ℝ) - (τ₀ : ℝ)) * ((neckDeformVec P L hL 1).val y j - (neckDeformVec P L hL 0).val y j) := by
            ext y
            simp only [neckDeformVec, Set.Icc.coe_zero, Set.Icc.coe_one, sub_zero, sub_self, one_smul, zero_smul,
              add_zero, zero_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            ring
          rw [heq]
          exact enorm_smul_le_neck _ (hdiff_sob j)
        calc _ ≤ ENNReal.ofReal |(τ : ℝ) - (τ₀ : ℝ)| * Csum := by
              rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => hterm j
          _ ≤ ENNReal.ofReal (η / (Csum.toReal + 1)) * ENNReal.ofReal (Csum.toReal + 1) := by
              refine mul_le_mul' (ENNReal.ofReal_le_ofReal (hdist_lt.trans_le (min_le_right _ _)).le) ?_
              exact (ENNReal.ofReal_toReal hCsum_ne).symm.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
          _ = ENNReal.ofReal η := by
              rw [← ENNReal.ofReal_mul (div_nonneg hη.le (by linarith [ENNReal.toReal_nonneg (a := Csum)])),
                div_mul_cancel₀ _ (by linarith [ENNReal.toReal_nonneg (a := Csum)])]
      have hbd := (hcomp (neckDeformVec P L hL τ).val (neckDeformVec P L hL τ).cont.continuousOn
        (fun y hy => ⟨(τ, y), ⟨hτ_cb, subset_closure hy⟩, rfl⟩) hclose).2
      have hcongr : chartSobolevENorm B₀ k 2
          (fun y => (neckDeformStage P L hL τ).map.coord x e y i - (neckDeformStage P L hL τ₀).map.coord x e y i) =
          chartSobolevENorm B₀ k 2 (fun y => Φ (y 0, (neckDeformVec P L hL τ).val y) i -
            Φ (y 0, (neckDeformVec P L hL τ₀).val y) i) := by
        have hfn : (fun y => (neckDeformStage P L hL τ).map.coord x e y i - (neckDeformStage P L hL τ₀).map.coord x e y i) =
            fun y => Φ (y 0, (neckDeformVec P L hL τ).val y) i - Φ (y 0, (neckDeformVec P L hL τ₀).val y) i := by
          ext y; simp only [FloerCylinderMap.coord, Φ, neckDeformStage, mkNeckStage, mkNeckMap_outward_true]
        rw [hfn]
      rw [hcongr]
      exact ((Finset.single_le_sum (fun _ _ => zero_le _) (Finset.mem_univ i)).trans hbd.le).trans hεr_le
    choose rad hrad hrad_tend using hball_ex
    have hcov : closure U ⊆ ⋃ y : closure U, ball y.1 (rad y.1 y.2) := fun y hy =>
      Set.mem_iUnion.2 ⟨⟨y, hy⟩, mem_ball_self (hrad y hy)⟩
    obtain ⟨s, hs⟩ := hUc.elim_finite_subcover (fun y : closure U => ball y.1 (rad y.1 y.2))
      (fun _ => isOpen_ball) hcov
    letI : Fintype s := Finset.fintypeCoeSort s
    have hU_cov : U ⊆ ⋃ j : s, ball j.1.1 (rad j.1.1 j.1.2) := fun y hy => by
      obtain ⟨j, hj, hmem⟩ := Set.mem_iUnion₂.1 (hs (subset_closure hy))
      exact Set.mem_iUnion.2 ⟨⟨j, hj⟩, hmem⟩
    have hdiff_tend : ∀ i : Fin n, Tendsto (fun τ : unitInterval =>
        chartSobolevENorm U k 2 (fun z => (neckDeformStage P L hL τ).map.coord x e z i -
          (neckDeformStage P L hL τ₀).map.coord x e z i)) (𝓝 τ₀) (𝓝 0) := fun i => by
      have hsum_tend : Tendsto (fun τ : unitInterval =>
          ((chartMultiIndices k).card : ℝ≥0∞) * ∑ j : s,
            chartSobolevENorm (ball j.1.1 (rad j.1.1 j.1.2)) k 2
              (fun z => (neckDeformStage P L hL τ).map.coord x e z i -
                (neckDeformStage P L hL τ₀).map.coord x e z i)) (𝓝 τ₀) (𝓝 0) := by
        have h1 : Tendsto (fun τ : unitInterval => ∑ j : s,
            chartSobolevENorm (ball j.1.1 (rad j.1.1 j.1.2)) k 2
              (fun z => (neckDeformStage P L hL τ).map.coord x e z i -
                (neckDeformStage P L hL τ₀).map.coord x e z i)) (𝓝 τ₀) (𝓝 0) := by
          simpa only [Finset.sum_const_zero] using
            tendsto_finset_sum Finset.univ fun (j : s) _ => hrad_tend j.1.1 j.1.2 i
        simpa only [mul_zero] using (ENNReal.Tendsto.const_mul h1 (Or.inr (ENNReal.natCast_ne_top _)))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_tend
        (Eventually.of_forall fun _ => zero_le _) ?_
      filter_upwards [hev_patch] with τ hτp
      exact enorm_le_sum_cover hU (fun _ : s => isOpen_ball) hU_cov
        (isChartSobolev_sub_neck hU ((neckDeformStage P L hL τ).weighted.1 x U hU hUc hτp n e i)
          ((neckDeformStage P L hL τ₀).weighted.1 x U hU hUc hpatch₀ n e i))
    have hev_all : ∀ᶠ τ : unitInterval in 𝓝 τ₀, ∀ i : Fin n,
        chartSobolevENorm U k 2 (fun z => (neckDeformStage P L hL τ).map.coord x e z i - a.coord x e z i) <
          ENNReal.ofReal ε := by
      rw [Filter.eventually_all]
      intro i
      have hgap_pos : 0 < ENNReal.ofReal ε - chartSobolevENorm U k 2
          (fun z => (neckDeformStage P L hL τ₀).map.coord x e z i - a.coord x e z i) :=
        tsub_pos_of_lt (hnorm₀ i)
      filter_upwards [hev_patch, (hdiff_tend i).eventually (isOpen_Iio.mem_nhds hgap_pos)] with τ hτp hτi
      have htri := enorm_add_le_neck hU
        (isChartSobolev_sub_neck hU ((neckDeformStage P L hL τ).weighted.1 x U hU hUc hτp n e i)
          ((neckDeformStage P L hL τ₀).weighted.1 x U hU hUc hpatch₀ n e i))
        (isChartSobolev_sub_neck hU ((neckDeformStage P L hL τ₀).weighted.1 x U hU hUc hpatch₀ n e i)
          (ha.1 x U hU hUc haU n e i))
      have heq_f : (fun z => ((neckDeformStage P L hL τ).map.coord x e z i - (neckDeformStage P L hL τ₀).map.coord x e z i) +
          ((neckDeformStage P L hL τ₀).map.coord x e z i - a.coord x e z i)) =
          fun z => (neckDeformStage P L hL τ).map.coord x e z i - a.coord x e z i := by ext z; ring
      rw [heq_f] at htri
      exact lt_of_le_of_lt htri (lt_tsub_iff_right.1 hτi)
    filter_upwards [hev_patch, hev_all] with τ hτp hτa
    exact ⟨hτp, hτa⟩

end ConcreteNeckStages

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal

end
