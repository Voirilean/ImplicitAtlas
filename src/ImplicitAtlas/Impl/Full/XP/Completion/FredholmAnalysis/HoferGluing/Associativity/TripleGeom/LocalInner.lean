import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleGeom.StageCont
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue.Inner
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue.ModelledDatum
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue.Map
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Homotopy.LocalTransport
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels.Basic

/-!
# Continuous `L²` inner product family inside a geometric trivialization

1. Proves that for every `FloerModelledDatum m`, the `L²` inner product `l2Inner m` is bounded
   with respect to the `W^{k,2,δ}` norm, giving `l2InnerCLM m : m.W →L[ℝ] m.W →L[ℝ] ℝ`.
2. Given a `FloerGeometricTrivialization g` covering a continuous segment `τ ↦ tripleStage (α τ)`,
   constructs `localInner : unitInterval → (g.W →L[ℝ] g.W →L[ℝ] ℝ)`, proves symmetry,
   positivity, the `L²` integral identity `localInner_l2`, and operator-norm continuity
   `continuous_localInner` (exploiting that the integrand difference is supported on `|y 1| ≤ R`).
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleGeom

open Filter Topology Set MeasureTheory Metric
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FloerGluingAssoc
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
  (sourceModel_rel_ae_eq sourceModel_rel_of_ae)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage
  (exists_largeCut_choice)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Homotopy
  (includeData_eq_of_path_map)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection
  (gAt gAt_apply chartForm_apply metricAt_eq fromCoords_toCoords)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open scoped Manifold ContDiff unitInterval ENNReal BigOperators

section L2Bounds

private lemma t2Space_of_normed {E : Type*} [NormedAddCommGroup E] : T2Space E :=
  inferInstance

private lemma continuousAt_of_norm_lt {α E : Type*} [TopologicalSpace α]
    [NormedAddCommGroup E] {f : α → E} {a : α}
    (h : ∀ ε > 0, ∀ᶠ x in 𝓝 a, ‖f x - f a‖ < ε) : ContinuousAt f a := by
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h ε hε] with x hx
  rwa [dist_eq_norm]

private lemma memℒp_two_integrable_mul {μ : Measure PlaneCoord} {f g : PlaneCoord → ℝ}
    (hf : Memℒp f 2 μ) (hg : Memℒp g 2 μ) : Integrable (fun y => f y * g y) μ := by
  have hdom : Integrable (fun y => (f y ^ 2 + g y ^ 2) / 2) μ :=
    (hf.integrable_sq.add hg.integrable_sq).div_const 2
  refine hdom.mono' (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  nlinarith [sq_nonneg (|f y| - |g y|), sq_abs (f y), sq_abs (g y)]

private lemma setIntegral_union_le_nonneg {f : PlaneCoord → ℝ} {s t : Set PlaneCoord}
    (hf_nn : ∀ y, 0 ≤ f y) (hs : IntegrableOn f s volume) (ht : IntegrableOn f t volume) :
    ∫ y in s ∪ t, f y ≤ (∫ y in s, f y) + ∫ y in t, f y := by
  have hu : IntegrableOn f (s ∪ t) volume := hs.union ht
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf_nn) hu.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf_nn) hs.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf_nn) ht.aestronglyMeasurable]
  have hfin_s : (∫⁻ y in s, ENNReal.ofReal (f y)) ≠ ⊤ :=
    ((hasFiniteIntegral_iff_ofReal (Eventually.of_forall hf_nn)).1 hs.hasFiniteIntegral).ne
  have hfin_t : (∫⁻ y in t, ENNReal.ofReal (f y)) ≠ ⊤ :=
    ((hasFiniteIntegral_iff_ofReal (Eventually.of_forall hf_nn)).1 ht.hasFiniteIntegral).ne
  rw [← ENNReal.toReal_add hfin_s hfin_t]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin_s, hfin_t⟩) ?_
  calc ∫⁻ y in s ∪ t, ENNReal.ofReal (f y)
      ≤ ∫⁻ y, ENNReal.ofReal (f y) ∂(volume.restrict s + volume.restrict t) :=
        lintegral_mono' (Measure.restrict_union_le s t) le_rfl
    _ = (∫⁻ y in s, ENNReal.ofReal (f y)) + ∫⁻ y in t, ENNReal.ofReal (f y) :=
        lintegral_add_measure _ _ _

private theorem eLpNorm_le_chartSobolevNorm {U : Set PlaneCoord} (_hU : IsOpen U) {m : ℕ}
    {f : PlaneCoord → ℝ} (hf : IsChartSobolev U m 2 f) :
    (eLpNorm f 2 (volume.restrict U)).toReal ≤ chartSobolevNorm U m 2 f := by
  obtain ⟨G, hG⟩ := hf
  have h00 : (0, 0) ∈ chartMultiIndices m := by simp [chartMultiIndices]
  have hfin : chartJetNormPow U m 2 G ≠ ⊤ :=
    (ENNReal.sum_lt_top.2 fun ab hab =>
      (eLpNorm_lt_top_iff_lintegral_rpow_nnnorm_lt_top (by norm_num) (by norm_num)).1
        (hG ab hab).2.2).ne
  have hpow_le : ∫⁻ x in U, (‖f x‖₊ : ℝ≥0∞) ^ (2 : ℝ≥0∞).toReal ≤
      chartSobolevNormPow U m 2 f := by
    refine le_iInf fun H => le_iInf fun hH => ?_
    have hae : f =ᵐ[volume.restrict U] H (0, 0) := (hH (0, 0) h00).1
    have hl : ∫⁻ x in U, (‖f x‖₊ : ℝ≥0∞) ^ (2 : ℝ≥0∞).toReal =
        ∫⁻ x in U, (‖H (0, 0) x‖₊ : ℝ≥0∞) ^ (2 : ℝ≥0∞).toReal :=
      lintegral_congr_ae (hae.mono fun _ hy => by dsimp only; rw [hy])
    rw [hl]
    exact Finset.single_le_sum
      (f := fun ab => ∫⁻ x in U, (‖H ab x‖₊ : ℝ≥0∞) ^ (2 : ℝ≥0∞).toReal)
      (fun _ _ => zero_le _) h00
  have he_le : eLpNorm f 2 (volume.restrict U) ≤ chartSobolevENorm U m 2 f := by
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
    exact ENNReal.rpow_le_rpow hpow_le (by norm_num)
  have hsob_fin : chartSobolevENorm U m 2 f ≠ ⊤ := by
    have h1 : chartSobolevNormPow U m 2 f ≤ chartJetNormPow U m 2 G := iInf₂_le G hG
    exact ne_top_of_le_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfin)
      (ENNReal.rpow_le_rpow h1 (by norm_num))
  exact ENNReal.toReal_mono hsob_fin he_le

private lemma measurableSet_endPeriod_inner (N : ℝ) : MeasurableSet (endPeriod N) := by
  have heq : endPeriod N =
      {y : PlaneCoord | (0 : ℝ) ≤ y 0} ∩ ({y : PlaneCoord | y 0 < (1 : ℝ)} ∩
        {y : PlaneCoord | N ≤ y 1}) := by
    ext y; simp [endPeriod]
  rw [heq]
  exact (measurableSet_le measurable_const (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable).inter
    ((measurableSet_lt (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable measurable_const).inter
      (measurableSet_le measurable_const (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable))

private theorem eLpNorm_tail_le_floerTailNorm {n m : ℕ} {δ N M : ℝ}
    (hδ : 0 ≤ δ) (hN0 : 0 ≤ N) (hNM : N < M) {f : PlaneCoord → Fin n → ℝ}
    (hf : IsFloerTail m δ N f) (i : Fin n) :
    (eLpNorm (fun y => f y i) 2 (volume.restrict (endPeriod M))).toReal ≤
      floerTailNorm m δ N f := by
  obtain ⟨G, hG, hfin⟩ := hf
  have h00 : (0, 0) ∈ chartMultiIndices m := by
    simp [chartMultiIndices]
  have hsub : endPeriod M ⊆ endPeriod N := fun _ hy => ⟨hy.1, hy.2.1, hNM.le.trans hy.2.2⟩
  have hsub_strip : endPeriod M ⊆ endStrip N := fun _ hy => lt_of_lt_of_le hNM hy.2.2
  have hmeas_N : MeasurableSet (endPeriod N) := measurableSet_endPeriod_inner N
  have hae_strip : (fun y => f y i) =ᵐ[volume.restrict (endStrip N)] G i (0, 0) :=
    (hG i (0, 0) h00).1
  have hae : (fun y => f y i) =ᵐ[volume.restrict (endPeriod M)] G i (0, 0) :=
    ae_mono (Measure.restrict_mono hsub_strip le_rfl) hae_strip
  rw [eLpNorm_congr_ae hae]
  let tailInf : ℝ≥0∞ := ⨅ (G' : Fin n → ℕ × ℕ → PlaneCoord → ℝ) (_ : FloerTailJet m N f G'),
    floerTailJetPow m δ N G'
  have hinf : eLpNorm (G i (0, 0)) 2 (volume.restrict (endPeriod M)) ≤ tailInf ^ (1 / 2 : ℝ) := by
    have hpow : (∫⁻ y in endPeriod M, ‖G i (0, 0) y‖ₑ ^ (2 : ℝ)) ≤ tailInf := by
      refine le_iInf fun G' => le_iInf fun hG' => ?_
      have hae' : G i (0, 0) =ᵐ[volume.restrict (endPeriod M)] G' i (0, 0) :=
        hae.symm.trans (ae_mono (Measure.restrict_mono hsub_strip le_rfl) (hG' i (0, 0) h00).1)
      have hcongr : (∫⁻ y in endPeriod M, ‖G i (0, 0) y‖ₑ ^ (2 : ℝ)) =
          ∫⁻ y in endPeriod M, ‖G' i (0, 0) y‖ₑ ^ (2 : ℝ) :=
        lintegral_congr_ae (hae'.mono fun _ hy => by dsimp only; rw [hy])
      rw [hcongr]
      refine (lintegral_mono_set hsub).trans ?_
      refine (setLIntegral_mono'
        (g := fun y => ENNReal.ofReal ((G' i (0, 0) y) ^ 2 * Real.exp (2 * δ * y 1)))
        hmeas_N fun y hy => ?_).trans ?_
      · rw [ENNReal.rpow_two, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
        refine ENNReal.ofReal_le_ofReal ?_
        have hexp : 1 ≤ Real.exp (2 * δ * y 1) := Real.one_le_exp (by nlinarith [hy.2.2])
        nlinarith [sq_nonneg (G' i (0, 0) y)]
      · unfold floerTailJetPow
        exact le_trans
          (Finset.single_le_sum (f := fun ab' =>
            ∫⁻ y in endPeriod N, ENNReal.ofReal ((G' i ab' y) ^ 2 * Real.exp (2 * δ * y 1)))
            (fun _ _ => zero_le _) h00)
          (Finset.single_le_sum (f := fun j => ∑ ab' ∈ chartMultiIndices m,
            ∫⁻ y in endPeriod N, ENNReal.ofReal ((G' j ab' y) ^ 2 * Real.exp (2 * δ * y 1)))
            (fun _ _ => zero_le _) (Finset.mem_univ i))
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
    have h2r : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
    rw [h2r]
    exact ENNReal.rpow_le_rpow hpow (by norm_num)
  have hfin_enorm : tailInf ^ (1 / 2 : ℝ) ≠ ⊤ := by
    have hlt : tailInf < ⊤ := lt_of_le_of_lt (iInf₂_le G hG) hfin
    exact (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hlt.ne).ne
  exact ENNReal.toReal_mono hfin_enorm hinf

/-- Elementary `L²` Cauchy-Schwarz inequality on `PlaneCoord`. -/
private theorem integral_abs_mul_le_eLpNorm {μ : Measure PlaneCoord} {f g : PlaneCoord → ℝ}
    (hf : Memℒp f 2 μ) (hg : Memℒp g 2 μ) :
    ∫ y, |f y * g y| ∂μ ≤ (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
  have hsq : ∀ {h : PlaneCoord → ℝ}, Memℒp h 2 μ →
      ∫ y, h y ^ 2 ∂μ = (eLpNorm h 2 μ).toReal ^ 2 := by
    intro h hh
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
      hh.integrable_sq.aestronglyMeasurable]
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
    have h2r : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
    rw [h2r, ← ENNReal.toReal_rpow, ← Real.rpow_two, ← Real.rpow_mul ENNReal.toReal_nonneg]
    norm_num
    congr 1
    refine lintegral_congr fun y => ?_
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  set a : ℝ := (eLpNorm f 2 μ).toReal
  set c : ℝ := (eLpNorm g 2 μ).toReal
  set B : ℝ := ∫ y, |f y * g y| ∂μ
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
  have hB0 : 0 ≤ B := integral_nonneg fun _ => abs_nonneg _
  have hint_fg : Integrable (fun y => |f y * g y|) μ := (memℒp_two_integrable_mul hf hg).abs
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * a ^ 2 - 2 * t * B + c ^ 2 := by
    intro t
    have hnn : 0 ≤ ∫ y, (t ^ 2 * f y ^ 2 - 2 * t * |f y * g y| + g y ^ 2) ∂μ := by
      refine integral_nonneg fun y => ?_
      change (0 : ℝ) ≤ t ^ 2 * f y ^ 2 - 2 * t * |f y * g y| + g y ^ 2
      rw [abs_mul]
      nlinarith [sq_nonneg (t * |f y| - |g y|), sq_abs (f y), sq_abs (g y)]
    have hcalc : ∫ y, (t ^ 2 * f y ^ 2 - 2 * t * |f y * g y| + g y ^ 2) ∂μ =
        t ^ 2 * a ^ 2 - 2 * t * B + c ^ 2 := by
      have h1 : Integrable (fun y => t ^ 2 * f y ^ 2) μ := hf.integrable_sq.const_mul (t ^ 2)
      have h2 : Integrable (fun y => 2 * t * |f y * g y|) μ := hint_fg.const_mul (2 * t)
      rw [integral_add (f := fun y => t ^ 2 * f y ^ 2 - 2 * t * |f y * g y|) (g := fun y => g y ^ 2)
          (h1.sub h2) hg.integrable_sq,
        integral_sub (f := fun y => t ^ 2 * f y ^ 2) (g := fun y => 2 * t * |f y * g y|) h1 h2,
        integral_mul_left, integral_mul_left, hsq hf, hsq hg]
    linarith
  rcases eq_or_lt_of_le ha0 with ha_eq | ha_pos
  · by_contra hlt
    push_neg at hlt
    have hB_pos : 0 < B := by linarith [show a * c = 0 by rw [← ha_eq, zero_mul]]
    have hq := hquad ((c ^ 2 + 1) / (2 * B))
    rw [← ha_eq] at hq
    have hsimp : 2 * ((c ^ 2 + 1) / (2 * B)) * B = c ^ 2 + 1 := by
      have hne : B ≠ 0 := hB_pos.ne'
      field_simp [hne]; ring
    nlinarith
  · have hq := hquad (B / a ^ 2)
    have hmul : 0 ≤ (B / a ^ 2) ^ 2 * a ^ 2 * a ^ 2 - 2 * (B / a ^ 2) * B * a ^ 2 + c ^ 2 * a ^ 2 := by
      have hpos : 0 < a ^ 2 := sq_pos_of_pos ha_pos
      nlinarith
    have ha2_ne : a ^ 2 ≠ 0 := (sq_pos_of_pos ha_pos).ne'
    have h1 : (B / a ^ 2) ^ 2 * a ^ 2 * a ^ 2 = B ^ 2 := by field_simp [ha2_ne]; ring
    have h2 : 2 * (B / a ^ 2) * B * a ^ 2 = 2 * B ^ 2 := by field_simp [ha2_ne]; ring
    have hsq_le : B ^ 2 ≤ (a * c) ^ 2 := by nlinarith
    nlinarith [mul_nonneg ha0 hc0]

private theorem chartSobolevNorm_le_sourceNorm {X : FloerCylinderInput} (c : FloerNormChoice X)
    (j : Fin c.m) (a : Fin (c.patch j).dim) (ξ : FloerAlong X) :
    chartSobolevNorm (c.patch j).region X.k 2 (fun y => (c.patch j).expr ξ y a) ≤
      c.sourceNorm ξ := by
  unfold FloerNormChoice.sourceNorm FloerNormChoice.alongNorm
  have htail_nn : 0 ≤ ∑ b : Bool, floerTailNorm X.k X.δ c.cut (X.tubeExpr b (c.tube b) ξ) :=
    Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have h1 : chartSobolevNorm (c.patch j).region X.k 2 (fun y => (c.patch j).expr ξ y a) ≤
      chartSobolevNormVec (c.patch j).region X.k 2 ((c.patch j).expr ξ) :=
    Finset.single_le_sum
      (f := fun i => chartSobolevNorm (c.patch j).region X.k 2 (fun y => (c.patch j).expr ξ y i))
      (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ a)
  have h2 : chartSobolevNormVec (c.patch j).region X.k 2 ((c.patch j).expr ξ) ≤
      ∑ j' : Fin c.m, chartSobolevNormVec (c.patch j').region X.k 2 ((c.patch j').expr ξ) :=
    Finset.single_le_sum
      (f := fun j' => chartSobolevNormVec (c.patch j').region X.k 2 ((c.patch j').expr ξ))
      (fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ j)
  linarith

private theorem floerTailNorm_le_sourceNorm {X : FloerCylinderInput} (c : FloerNormChoice X)
    (b : Bool) (ξ : FloerAlong X) :
    floerTailNorm X.k X.δ c.cut (X.tubeExpr b (c.tube b) ξ) ≤ c.sourceNorm ξ := by
  unfold FloerNormChoice.sourceNorm FloerNormChoice.alongNorm
  have hpatch_nn : 0 ≤ ∑ j : Fin c.m, chartSobolevNormVec (c.patch j).region X.k 2 ((c.patch j).expr ξ) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have h1 : floerTailNorm X.k X.δ c.cut (X.tubeExpr b (c.tube b) ξ) ≤
      ∑ b' : Bool, floerTailNorm X.k X.δ c.cut (X.tubeExpr b' (c.tube b') ξ) :=
    Finset.single_le_sum
      (f := fun b' => floerTailNorm X.k X.δ c.cut (X.tubeExpr b' (c.tube b') ξ))
      (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ b)
  linarith

/-- Boundedness of the `L²` inner product `l2InnerVal m` with respect to the `W^{k,2,δ}` norm. -/
theorem exists_l2InnerVal_bound {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m : FloerModelledDatum T p q k δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x z : m.W, |l2InnerVal m x z| ≤ C * ‖x‖ * ‖z‖ := by
  let F := m.stage.includeData.1.raw
  obtain ⟨ρt, hρt_pos, hρt⟩ := exists_tube_ball (m.src.choice.tube true)
  obtain ⟨ρf, hρf_pos, hρf⟩ := exists_tube_ball (m.src.choice.tube false)
  obtain ⟨Nt, -, hNt⟩ := exists_end_log_small m.stage.map true (m.src.choice.tube true) hρt_pos
  obtain ⟨Nf, -, hNf⟩ := exists_end_log_small m.stage.map false (m.src.choice.tube false) hρf_pos
  let M₀ : ℝ := max (max (m.src.choice.cut + 1) (m.R : ℝ)) (max Nt Nf)
  obtain ⟨c', hc'⟩ := exists_largeCut_choice m.src.choice M₀
  let M : ℝ := c'.cut
  have hM_cut : m.src.choice.cut < M :=
    lt_of_lt_of_le (by linarith) (((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hc'))
  have hM_R : (m.R : ℝ) ≤ M :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hc')
  have hM_Nt : Nt ≤ M :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hc')
  have hM_Nf : Nf ≤ M :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hc')
  -- Norm equivalence between `m.src.choice` and `c'`.
  obtain ⟨W', _, _, _, m', hm'_choice⟩ := FloerModels.proved.1 m.stage.includeData.1 c'
  obtain ⟨eW, heW, _⟩ := FloerModels.proved.2.2.1 m.stage.includeData.1 m.W W' m.src m'
  have hc'_norm : ∀ (x : m.W) (ξ : PlaneCoord → T.E), m.src.rel x ξ →
      c'.sourceNorm ξ ≤ ‖(eW : m.W →L[ℝ] W')‖ * ‖x‖ := by
    intro x ξ hξ
    have hξ' : m'.rel (eW x) ξ := heW x ξ hξ
    rw [← hm'_choice, ← m'.isRealization.norm_rep (eW x) ξ hξ']
    exact eW.toContinuousLinearMap.le_opNorm x
  have hsource_nn : ∀ ξ : FloerAlong F, 0 ≤ c'.sourceNorm ξ := fun ξ =>
    add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
      (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
  -- Uniform metric bound on each patch `c'.patch j`.
  have hpatch_bd : ∀ j : Fin c'.m, ∃ B : ℝ, 0 ≤ B ∧
      ∀ (ξ ζ : FloerAlong F), ξ ∈ c'.sourceCarrier → ζ ∈ c'.sourceCarrier →
        IntegrableOn (fun y => |F.floerMetric (y 1) (F.liftMap y) (ξ y) (ζ y)|) (c'.patch j).region volume ∧
        ∫ y in (c'.patch j).region, |F.floerMetric (y 1) (F.liftMap y) (ξ y) (ζ y)| ≤
          B * c'.sourceNorm ξ * c'.sourceNorm ζ := by
    intro j
    let P := c'.patch j
    let u_coord : PlaneCoord → F.target.E := fun y => extChartAt F.target.I P.base (F.liftMap y)
    have hu_cont : ContinuousOn u_coord (closure P.region) :=
      (continuousOn_extChartAt P.base).comp
        (Tube.outward_cont F.map true).continuousOn
        fun y hy => P.inPatch hy
    have hM_cont : ∀ a b : Fin P.dim, ContinuousOn
        (fun y => gAt F (y 1) P.base (u_coord y)
          (P.frame.symm (Pi.single a 1)) (P.frame.symm (Pi.single b 1))) (closure P.region) :=
      fun a b => continuousOn_gAt_scalar F P.base
        (EuclideanSpace.proj (1 : Fin 2)).continuous.continuousOn hu_cont
        continuousOn_const continuousOn_const
        fun y hy => (extChartAt F.target.I P.base).map_source (P.inPatch hy)
    have hB : ∀ a b : Fin P.dim, ∃ Cab : ℝ, 0 ≤ Cab ∧ ∀ y ∈ closure P.region,
        |gAt F (y 1) P.base (u_coord y)
          (P.frame.symm (Pi.single a 1)) (P.frame.symm (Pi.single b 1))| ≤ Cab := fun a b => by
      obtain ⟨C, hC⟩ := P.isCompact_closure.exists_bound_of_continuousOn (hM_cont a b)
      exact ⟨max C 0, le_max_right _ _, fun y hy => (hC y hy).trans (le_max_left _ _)⟩
    choose Cab hCab0 hCab using hB
    let B : ℝ := ∑ a : Fin P.dim, ∑ b : Fin P.dim, Cab a b
    have hB0 : 0 ≤ B := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hCab0 a b
    refine ⟨B, hB0, fun ξ ζ hξ hζ => ?_⟩
    have hξP := hξ.2.1 P
    have hζP := hζ.2.1 P
    have hL2_ξ : ∀ a : Fin P.dim, Memℒp (fun y => P.expr ξ y a) 2 (volume.restrict P.region) := by
      intro a
      obtain ⟨G, hG⟩ := hξP a
      have h00 : (0, 0) ∈ chartMultiIndices F.k := by simp [chartMultiIndices]
      exact (hG (0, 0) h00).2.ae_eq (hG (0, 0) h00).1.symm
    have hL2_ζ : ∀ b : Fin P.dim, Memℒp (fun y => P.expr ζ y b) 2 (volume.restrict P.region) := by
      intro b
      obtain ⟨G, hG⟩ := hζP b
      have h00 : (0, 0) ∈ chartMultiIndices F.k := by simp [chartMultiIndices]
      exact (hG (0, 0) h00).2.ae_eq (hG (0, 0) h00).1.symm
    have heq_g : ∀ y ∈ P.region, F.floerMetric (y 1) (F.liftMap y) (ξ y) (ζ y) =
        ∑ a : Fin P.dim, ∑ b : Fin P.dim,
          gAt F (y 1) P.base (u_coord y) (P.frame.symm (Pi.single a 1)) (P.frame.symm (Pi.single b 1)) *
            (P.expr ξ y a * P.expr ζ y b) := by
      intro y hy
      have hsrc := P.inPatch (subset_closure hy)
      have htar : u_coord y ∈ (F.localChart P.base).target :=
        (extChartAt F.target.I P.base).map_source hsrc
      have hleft : (F.localChart P.base).symm (u_coord y) = F.liftMap y :=
        (extChartAt F.target.I P.base).left_inv hsrc
      have hfrom : ∀ f : FloerAlong F, F.fromCoords P.base (u_coord y) (P.frame.symm (P.expr f y)) = f y := by
        intro f
        change F.fromCoords P.base (u_coord y) (P.frame.symm (P.frame (F.toCoords P.base (F.liftMap y) (f y)))) = f y
        rw [P.frame.symm_apply_apply]
        exact fromCoords_toCoords F P.base (by simpa [extChartAt_source] using hsrc) (f y)
      have hv_exp : ∀ v : Fin P.dim → ℝ,
          P.frame.symm v = ∑ a : Fin P.dim, v a • P.frame.symm (Pi.single a 1) := fun v => by
        have h1 : v = ∑ a : Fin P.dim, v a • (Pi.single a (1 : ℝ) : Fin P.dim → ℝ) := by
          ext c; simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [h1]
        simp only [map_sum, _root_.map_smul]
      have hmg : F.floerMetric (y 1) (F.liftMap y) (ξ y) (ζ y) =
          gAt F (y 1) P.base (u_coord y) (P.frame.symm (P.expr ξ y)) (P.frame.symm (P.expr ζ y)) := by
        rw [← hleft, ← hfrom ξ, ← hfrom ζ]
        exact metricAt_eq F (y 1) P.base htar _ _
      rw [hmg, hv_exp (P.expr ξ y), hv_exp (P.expr ζ y)]
      simp only [map_sum, _root_.map_smul, ContinuousLinearMap.sum_apply,
        ContinuousLinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    have hpt : ∀ y ∈ P.region, |F.floerMetric (y 1) (F.liftMap y) (ξ y) (ζ y)| ≤
        ∑ a : Fin P.dim, ∑ b : Fin P.dim, Cab a b * |P.expr ξ y a * P.expr ζ y b| := by
      intro y hy
      rw [heq_g y hy]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hCab a b y (subset_closure hy)) (abs_nonneg _)
    have hint_rhs : IntegrableOn
        (fun y => ∑ a : Fin P.dim, ∑ b : Fin P.dim, Cab a b * |P.expr ξ y a * P.expr ζ y b|)
        P.region volume :=
      integrable_finset_sum _ fun a _ => integrable_finset_sum _ fun b _ =>
        (memℒp_two_integrable_mul (hL2_ξ a) (hL2_ζ b)).abs.const_mul _
    have hint_lhs : IntegrableOn (fun y => |F.floerMetric (y 1) (F.liftMap y) (ξ y) (ζ y)|)
        P.region volume := by
      have haesm_sum : AEStronglyMeasurable
          (fun y => ∑ a : Fin P.dim, ∑ b : Fin P.dim,
            gAt F (y 1) P.base (u_coord y) (P.frame.symm (Pi.single a 1)) (P.frame.symm (Pi.single b 1)) *
              (P.expr ξ y a * P.expr ζ y b)) (volume.restrict P.region) :=
        Finset.aestronglyMeasurable_sum _ fun a _ => Finset.aestronglyMeasurable_sum _ fun b _ =>
          (((hM_cont a b).mono subset_closure).aestronglyMeasurable P.isOpen_region.measurableSet).mul
            ((hL2_ξ a).aestronglyMeasurable.mul (hL2_ζ b).aestronglyMeasurable)
      have haesm : AEStronglyMeasurable (fun y => F.floerMetric (y 1) (F.liftMap y) (ξ y) (ζ y))
          (volume.restrict P.region) :=
        haesm_sum.congr (ae_restrict_of_forall_mem P.isOpen_region.measurableSet fun y hy => (heq_g y hy).symm)
      exact hint_rhs.mono' haesm.norm (ae_restrict_of_forall_mem P.isOpen_region.measurableSet fun y hy => by
        simpa [Real.norm_eq_abs] using hpt y hy)
    refine ⟨hint_lhs, ?_⟩
    have hint_le : ∫ y in P.region, |F.floerMetric (y 1) (F.liftMap y) (ξ y) (ζ y)| ≤
        ∑ a : Fin P.dim, ∑ b : Fin P.dim, Cab a b * ∫ y in P.region, |P.expr ξ y a * P.expr ζ y b| := by
      calc ∫ y in P.region, |F.floerMetric (y 1) (F.liftMap y) (ξ y) (ζ y)|
          ≤ ∫ y in P.region, ∑ a : Fin P.dim, ∑ b : Fin P.dim, Cab a b * |P.expr ξ y a * P.expr ζ y b| :=
            setIntegral_mono_on hint_lhs hint_rhs P.isOpen_region.measurableSet hpt
        _ = ∑ a : Fin P.dim, ∑ b : Fin P.dim, Cab a b * ∫ y in P.region, |P.expr ξ y a * P.expr ζ y b| := by
            rw [integral_finset_sum _ fun a _ => integrable_finset_sum _ fun b _ =>
              (memℒp_two_integrable_mul (hL2_ξ a) (hL2_ζ b)).abs.const_mul _]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [integral_finset_sum _ fun b _ => (memℒp_two_integrable_mul (hL2_ξ a) (hL2_ζ b)).abs.const_mul _]
            exact Finset.sum_congr rfl fun b _ => integral_mul_left _ _
    refine hint_le.trans ?_
    have hsum_bd : (∑ a : Fin P.dim, ∑ b : Fin P.dim, Cab a b *
        ∫ y in P.region, |P.expr ξ y a * P.expr ζ y b|) ≤
        ∑ a : Fin P.dim, ∑ b : Fin P.dim, Cab a b * (c'.sourceNorm ξ * c'.sourceNorm ζ) := by
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
      refine mul_le_mul_of_nonneg_left ?_ (hCab0 a b)
      have hcs := integral_abs_mul_le_eLpNorm (hL2_ξ a) (hL2_ζ b)
      have h1 := (eLpNorm_le_chartSobolevNorm P.isOpen_region (hξP a)).trans
        (chartSobolevNorm_le_sourceNorm c' j a ξ)
      have h2 := (eLpNorm_le_chartSobolevNorm P.isOpen_region (hζP b)).trans
        (chartSobolevNorm_le_sourceNorm c' j b ζ)
      exact hcs.trans (mul_le_mul h1 h2 ENNReal.toReal_nonneg (hsource_nn ξ))
    refine hsum_bd.trans (le_of_eq ?_)
    simp only [B, Finset.sum_mul, mul_assoc]
  choose B_patch hB_patch0 hB_patch using hpatch_bd
  -- Uniform metric bound on both ends `b = true` and `b = false`.
  have hend_bd : ∀ b : Bool, ∃ B : ℝ, 0 ≤ B ∧
      ∀ (ξ ζ : FloerAlong F), ξ ∈ m.src.choice.sourceCarrier → ζ ∈ m.src.choice.sourceCarrier →
        ∫ y in (if b then endPeriod M else {y ∈ fundStrip | y 1 ≤ -M}),
          |F.floerMetric (y 1) (F.liftMap y) (ξ y) (ζ y)| ≤
          B * m.src.choice.sourceNorm ξ * m.src.choice.sourceNorm ζ := by
    intro b
    let A := m.src.choice.tube b
    let ρ : ℝ := if b then ρt else ρf
    have hρ_dom : ∀ t v, ‖v‖ ≤ ρ → v ∈ A.dom t := by
      cases b
      · exact hρf
      · exact hρt
    have hsmall : ∀ (t : FloerTime) (r : ℝ), M ≤ r →
        m.stage.map.u (t, if b then r else -r) ∈ A.image t ∧
        ‖A.log t (m.stage.map.u (t, if b then r else -r))‖ ≤ ρ / 2 := by
      cases b
      · exact fun t r hr => hNf t r (hM_Nf.trans hr)
      · exact fun t r hr => hNt t r (hM_Nt.trans hr)
    have hρ_pos : 0 < ρ := by cases b <;> assumption
    let s₀ : ℝ := if b then (m.R : ℝ) else -(m.R : ℝ)
    let Kset : Set (ℝ × (Fin A.n → ℝ)) := Set.Icc 0 1 ×ˢ closedBall 0 ρ
    have hK_comp : IsCompact Kset := isCompact_Icc.prod (isCompact_closedBall 0 ρ)
    have hK_sub : Kset ⊆ {z : ℝ × (Fin A.n → ℝ) | z.2 ∈ A.dom (z.1 : FloerTime)} := by
      rintro ⟨t, v⟩ ⟨_, hv⟩
      exact hρ_dom _ v (by simpa [mem_closedBall_zero_iff] using hv)
    have hB : ∀ i j : Fin A.n, ∃ Cij : ℝ, 0 ≤ Cij ∧ ∀ z ∈ Kset,
        |tubeMetricEntry F A s₀ i j z| ≤ Cij := fun i j => by
      obtain ⟨C, hC⟩ := hK_comp.exists_bound_of_continuousOn
        ((continuousOn_tubeMetricEntry F A s₀ i j).mono hK_sub)
      exact ⟨max C 0, le_max_right _ _, fun z hz => (hC z hz).trans (le_max_left _ _)⟩
    choose Cij hCij0 hCij using hB
    let B : ℝ := ∑ i : Fin A.n, ∑ j : Fin A.n, Cij i j
    have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hCij0 i j
    have hmeas_M : MeasurableSet (endPeriod M) := measurableSet_endPeriod_inner M
    have hδ0 : 0 ≤ δ := m.stage.small.2.1.le
    refine ⟨B, hB0, fun ξ ζ hξ hζ => ?_⟩
    have hL2_ξ : ∀ i : Fin A.n, Memℒp (fun y => F.tubeExpr b A ξ y i) 2 (volume.restrict (endPeriod M)) := by
      intro i
      obtain ⟨G, hG, hfin⟩ := hξ.2.2 b
      have h00 : (0, 0) ∈ chartMultiIndices F.k := by simp [chartMultiIndices]
      have hae : (fun y => F.tubeExpr b A ξ y i) =ᵐ[volume.restrict (endPeriod M)] G i (0, 0) :=
        ae_mono (Measure.restrict_mono (fun _ hy => lt_of_lt_of_le hM_cut hy.2.2) le_rfl)
          (hG i (0, 0) h00).1
      refine ⟨(hG i (0, 0) h00).2.2.mono_measure (Measure.restrict_mono
        (fun _ hy => lt_of_lt_of_le hM_cut hy.2.2) le_rfl) |>.congr hae.symm, ?_⟩
      rw [eLpNorm_congr_ae hae, eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
      have h2r : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
      rw [h2r]
      refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
      have hsub_end : endPeriod M ⊆ endPeriod m.src.choice.cut :=
        fun _ hy => ⟨hy.1, hy.2.1, hM_cut.le.trans hy.2.2⟩
      have hmeas_cut : MeasurableSet (endPeriod m.src.choice.cut) :=
        measurableSet_endPeriod_inner m.src.choice.cut
      have h1 : ∫⁻ y in endPeriod M, ‖G i (0, 0) y‖ₑ ^ (2 : ℝ) ≤
          ∫⁻ y in endPeriod m.src.choice.cut, ENNReal.ofReal ((G i (0, 0) y) ^ 2 * Real.exp (2 * δ * y 1)) := by
        refine (lintegral_mono_set hsub_end).trans ?_
        refine setLIntegral_mono' hmeas_cut fun y hy => ?_
        rw [ENNReal.rpow_two, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
        refine ENNReal.ofReal_le_ofReal ?_
        have hexp : 1 ≤ Real.exp (2 * δ * y 1) :=
          Real.one_le_exp (by nlinarith [hy.2.2, m.src.choice.zero_le_cut])
        nlinarith [sq_nonneg (G i (0, 0) y)]
      have h2 : ∫⁻ y in endPeriod m.src.choice.cut,
          ENNReal.ofReal ((G i (0, 0) y) ^ 2 * Real.exp (2 * δ * y 1)) < ⊤ := by
        unfold floerTailJetPow at hfin
        have h3 : (∑ ab ∈ chartMultiIndices F.k,
            ∫⁻ y in endPeriod m.src.choice.cut,
              ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1))) < ⊤ :=
          lt_of_le_of_lt
            (Finset.single_le_sum (f := fun j => ∑ ab ∈ chartMultiIndices F.k,
              ∫⁻ y in endPeriod m.src.choice.cut,
                ENNReal.ofReal ((G j ab y) ^ 2 * Real.exp (2 * δ * y 1)))
              (fun _ _ => zero_le _) (Finset.mem_univ i)) hfin
        exact lt_of_le_of_lt
          (Finset.single_le_sum (f := fun ab =>
            ∫⁻ y in endPeriod m.src.choice.cut,
              ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1)))
            (fun _ _ => zero_le _) h00) h3
      exact (lt_of_le_of_lt h1 h2).ne
    have hL2_ζ : ∀ j : Fin A.n, Memℒp (fun y => F.tubeExpr b A ζ y j) 2 (volume.restrict (endPeriod M)) := by
      intro j
      obtain ⟨G, hG, hfin⟩ := hζ.2.2 b
      have h00 : (0, 0) ∈ chartMultiIndices F.k := by simp [chartMultiIndices]
      have hae : (fun y => F.tubeExpr b A ζ y j) =ᵐ[volume.restrict (endPeriod M)] G j (0, 0) :=
        ae_mono (Measure.restrict_mono (fun _ hy => lt_of_lt_of_le hM_cut hy.2.2) le_rfl)
          (hG j (0, 0) h00).1
      refine ⟨(hG j (0, 0) h00).2.2.mono_measure (Measure.restrict_mono
        (fun _ hy => lt_of_lt_of_le hM_cut hy.2.2) le_rfl) |>.congr hae.symm, ?_⟩
      rw [eLpNorm_congr_ae hae, eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
      have h2r : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
      rw [h2r]
      refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
      have hsub_end : endPeriod M ⊆ endPeriod m.src.choice.cut :=
        fun _ hy => ⟨hy.1, hy.2.1, hM_cut.le.trans hy.2.2⟩
      have hmeas_cut : MeasurableSet (endPeriod m.src.choice.cut) :=
        measurableSet_endPeriod_inner m.src.choice.cut
      have h1 : ∫⁻ y in endPeriod M, ‖G j (0, 0) y‖ₑ ^ (2 : ℝ) ≤
          ∫⁻ y in endPeriod m.src.choice.cut, ENNReal.ofReal ((G j (0, 0) y) ^ 2 * Real.exp (2 * δ * y 1)) := by
        refine (lintegral_mono_set hsub_end).trans ?_
        refine setLIntegral_mono' hmeas_cut fun y hy => ?_
        rw [ENNReal.rpow_two, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
        refine ENNReal.ofReal_le_ofReal ?_
        have hexp : 1 ≤ Real.exp (2 * δ * y 1) :=
          Real.one_le_exp (by nlinarith [hy.2.2, m.src.choice.zero_le_cut])
        nlinarith [sq_nonneg (G j (0, 0) y)]
      have h2 : ∫⁻ y in endPeriod m.src.choice.cut,
          ENNReal.ofReal ((G j (0, 0) y) ^ 2 * Real.exp (2 * δ * y 1)) < ⊤ := by
        unfold floerTailJetPow at hfin
        have h3 : (∑ ab ∈ chartMultiIndices F.k,
            ∫⁻ y in endPeriod m.src.choice.cut,
              ENNReal.ofReal ((G j ab y) ^ 2 * Real.exp (2 * δ * y 1))) < ⊤ :=
          lt_of_le_of_lt
            (Finset.single_le_sum (f := fun i' => ∑ ab ∈ chartMultiIndices F.k,
              ∫⁻ y in endPeriod m.src.choice.cut,
                ENNReal.ofReal ((G i' ab y) ^ 2 * Real.exp (2 * δ * y 1)))
              (fun _ _ => zero_le _) (Finset.mem_univ j)) hfin
        exact lt_of_le_of_lt
          (Finset.single_le_sum (f := fun ab =>
            ∫⁻ y in endPeriod m.src.choice.cut,
              ENNReal.ofReal ((G j ab y) ^ 2 * Real.exp (2 * δ * y 1)))
            (fun _ _ => zero_le _) h00) h3
      exact (lt_of_le_of_lt h1 h2).ne
    have hJ_const : ∀ y ∈ endPeriod M, F.path.J ((reflectAt b y) 1) = F.path.J s₀ := by
      intro y hy
      cases b with
      | true =>
        have hy1 : (m.R : ℝ) ≤ y 1 := hM_R.trans hy.2.2
        change m.stage.path.J (y 1) = m.stage.path.J (m.R : ℝ)
        rw [(m.stage.right (y 1) hy1).2, (m.stage.right (m.R : ℝ) le_rfl).2]
      | false =>
        have hy1 : -(y 1) ≤ -(m.R : ℝ) := neg_le_neg (hM_R.trans hy.2.2)
        have hr : (reflectAt false y) 1 = -(y 1) := by simp [reflectAt, planeDir]; ring
        change m.stage.path.J ((reflectAt false y) 1) = m.stage.path.J (-(m.R : ℝ))
        rw [hr, (m.stage.left (-(y 1)) hy1).2, (m.stage.left (-(m.R : ℝ)) le_rfl).2]
    have hlog_cont : ContinuousOn (fun y : PlaneCoord => (y 0, F.map.logAt b A y)) (endPeriod M) := by
      have hout : Continuous (F.map.outward b) := Tube.outward_cont F.map b
      have hpair : Continuous (fun y : PlaneCoord => (y 0, F.map.outward b y)) :=
        (EuclideanSpace.proj (0 : Fin 2)).continuous.prod_mk hout
      have hlog : ContinuousOn (fun y : PlaneCoord => F.map.logAt b A y) (endPeriod M) :=
        A.smoothLog.continuousOn.comp hpair.continuousOn fun y hy => (hsmall _ _ hy.2.2).1
      exact (EuclideanSpace.proj (0 : Fin 2)).continuous.continuousOn.prod hlog
    have hlog_K : ∀ y ∈ endPeriod M, (y 0, F.map.logAt b A y) ∈ Kset := by
      intro y hy
      refine ⟨⟨hy.1, hy.2.1.le⟩, ?_⟩
      rw [mem_closedBall_zero_iff]
      exact ((hsmall (y 0 : FloerTime) (y 1) hy.2.2).2).trans (by linarith)
    have hexp_end : ∀ y ∈ endPeriod M,
        F.floerMetric ((reflectAt b y) 1) (F.liftMap (reflectAt b y)) (ξ (reflectAt b y)) (ζ (reflectAt b y)) =
        ∑ i : Fin A.n, ∑ j : Fin A.n,
          tubeMetricEntry F A s₀ i j (y 0, F.map.logAt b A y) *
            F.tubeExpr b A ξ y i * F.tubeExpr b A ζ y j := by
      intro y hy
      have hin : F.map.outward b y ∈ A.image (y 0 : FloerTime) := (hsmall _ _ hy.2.2).1
      have hpt_eq : F.liftMap (reflectAt b y) = A.exp (y 0 : FloerTime) (F.map.logAt b A y) := by
        have hout : F.liftMap (reflectAt b y) = F.map.outward b y := by
          cases b with
          | true => rfl
          | false =>
            have h0 : (reflectAt false y) 0 = y 0 := by simp [reflectAt, planeDir]
            have h1 : (reflectAt false y) 1 = -(y 1) := by simp [reflectAt, planeDir]; ring
            change F.map.u (((reflectAt false y) 0 : ℝ), (reflectAt false y) 1) =
              F.map.u ((y 0 : FloerTime), -(y 1))
            rw [h0, h1]
        rw [hout]
        exact ((A.exp_log _ _ hin).2).symm
      have hmf_eq : ∀ f : FloerAlong F,
          mfderiv 𝓘(ℝ, Fin A.n → ℝ) F.target.I (A.exp (y 0 : FloerTime)) (F.map.logAt b A y)
            (F.tubeExpr b A f y) = f (reflectAt b y) := fun f => by
        have hout : F.liftMap (reflectAt b y) = F.map.outward b y := by
          cases b with
          | true => rfl
          | false =>
            have h0 : (reflectAt false y) 0 = y 0 := by simp [reflectAt, planeDir]
            have h1 : (reflectAt false y) 1 = -(y 1) := by simp [reflectAt, planeDir]; ring
            change F.map.u (((reflectAt false y) 0 : ℝ), (reflectAt false y) 1) =
              F.map.u ((y 0 : FloerTime), -(y 1))
            rw [h0, h1]
        exact mfderiv_exp_comp_log A (y 0 : FloerTime) hin (f (reflectAt b y))
      have hJeq := hJ_const y hy
      have hmet_eq : F.floerMetric ((reflectAt b y) 1) (F.liftMap (reflectAt b y))
          (ξ (reflectAt b y)) (ζ (reflectAt b y)) =
          F.floerMetric s₀ (A.exp (y 0 : FloerTime) (F.map.logAt b A y))
            (mfderiv 𝓘(ℝ, Fin A.n → ℝ) F.target.I (A.exp (y 0 : FloerTime)) (F.map.logAt b A y)
              (F.tubeExpr b A ξ y))
            (mfderiv 𝓘(ℝ, Fin A.n → ℝ) F.target.I (A.exp (y 0 : FloerTime)) (F.map.logAt b A y)
              (F.tubeExpr b A ζ y)) := by
        unfold FloerCylinderInput.floerMetric
        rw [hJeq, hpt_eq, hmf_eq ξ, hmf_eq ζ]
      rw [hmet_eq]
      exact floerMetric_tube_expand F A s₀ (y 0, F.map.logAt b A y) (F.tubeExpr b A ξ y) (F.tubeExpr b A ζ y)
    -- Bound the integral on `endPeriod M` (for `reflectAt b`).
    have hbd_endPeriod : ∫ y in endPeriod M,
        |F.floerMetric ((reflectAt b y) 1) (F.liftMap (reflectAt b y)) (ξ (reflectAt b y)) (ζ (reflectAt b y))| ≤
        B * m.src.choice.sourceNorm ξ * m.src.choice.sourceNorm ζ := by
      have hpt : ∀ y ∈ endPeriod M,
          |F.floerMetric ((reflectAt b y) 1) (F.liftMap (reflectAt b y)) (ξ (reflectAt b y)) (ζ (reflectAt b y))| ≤
          ∑ i : Fin A.n, ∑ j : Fin A.n, Cij i j * |F.tubeExpr b A ξ y i * F.tubeExpr b A ζ y j| := by
        intro y hy
        rw [hexp_end y hy]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [mul_assoc, abs_mul]
        exact mul_le_mul_of_nonneg_right (hCij i j _ (hlog_K y hy)) (abs_nonneg _)
      have hint_rhs : IntegrableOn
          (fun y => ∑ i : Fin A.n, ∑ j : Fin A.n, Cij i j * |F.tubeExpr b A ξ y i * F.tubeExpr b A ζ y j|)
          (endPeriod M) volume :=
        integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ =>
          (memℒp_two_integrable_mul (hL2_ξ i) (hL2_ζ j)).abs.const_mul _
      have hint_lhs : IntegrableOn
          (fun y => |F.floerMetric ((reflectAt b y) 1) (F.liftMap (reflectAt b y))
            (ξ (reflectAt b y)) (ζ (reflectAt b y))|) (endPeriod M) volume := by
        have haesm_sum : AEStronglyMeasurable
            (fun y => ∑ i : Fin A.n, ∑ j : Fin A.n,
              tubeMetricEntry F A s₀ i j (y 0, F.map.logAt b A y) *
                F.tubeExpr b A ξ y i * F.tubeExpr b A ζ y j) (volume.restrict (endPeriod M)) :=
          Finset.aestronglyMeasurable_sum _ fun i _ => Finset.aestronglyMeasurable_sum _ fun j _ =>
            ((((continuousOn_tubeMetricEntry F A s₀ i j).mono hK_sub).comp hlog_cont hlog_K).aestronglyMeasurable
              hmeas_M).mul (hL2_ξ i).aestronglyMeasurable |>.mul (hL2_ζ j).aestronglyMeasurable
        have haesm := haesm_sum.congr (ae_restrict_of_forall_mem hmeas_M fun y hy => (hexp_end y hy).symm)
        exact hint_rhs.mono' haesm.norm (ae_restrict_of_forall_mem hmeas_M fun y hy => by
          simpa [Real.norm_eq_abs] using hpt y hy)
      have hint_le : ∫ y in endPeriod M,
          |F.floerMetric ((reflectAt b y) 1) (F.liftMap (reflectAt b y)) (ξ (reflectAt b y)) (ζ (reflectAt b y))| ≤
          ∑ i : Fin A.n, ∑ j : Fin A.n,
            Cij i j * ∫ y in endPeriod M, |F.tubeExpr b A ξ y i * F.tubeExpr b A ζ y j| := by
        calc _ ≤ ∫ y in endPeriod M, ∑ i : Fin A.n, ∑ j : Fin A.n,
              Cij i j * |F.tubeExpr b A ξ y i * F.tubeExpr b A ζ y j| :=
              setIntegral_mono_on hint_lhs hint_rhs hmeas_M hpt
          _ = _ := by
              rw [integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ =>
                (memℒp_two_integrable_mul (hL2_ξ i) (hL2_ζ j)).abs.const_mul _]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [integral_finset_sum _ fun j _ => (memℒp_two_integrable_mul (hL2_ξ i) (hL2_ζ j)).abs.const_mul _]
              exact Finset.sum_congr rfl fun j _ => integral_mul_left _ _
      refine hint_le.trans ?_
      have hmnn : 0 ≤ m.src.choice.sourceNorm ξ :=
        add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
          (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
      have hsum_bd : (∑ i : Fin A.n, ∑ j : Fin A.n,
          Cij i j * ∫ y in endPeriod M, |F.tubeExpr b A ξ y i * F.tubeExpr b A ζ y j|) ≤
          ∑ i : Fin A.n, ∑ j : Fin A.n, Cij i j * (m.src.choice.sourceNorm ξ * m.src.choice.sourceNorm ζ) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (hCij0 i j)
        have hcs := integral_abs_mul_le_eLpNorm (hL2_ξ i) (hL2_ζ j)
        have h1 := (eLpNorm_tail_le_floerTailNorm hδ0 m.src.choice.zero_le_cut hM_cut (hξ.2.2 b) i).trans
          (floerTailNorm_le_sourceNorm m.src.choice b ξ)
        have h2 := (eLpNorm_tail_le_floerTailNorm hδ0 m.src.choice.zero_le_cut hM_cut (hζ.2.2 b) j).trans
          (floerTailNorm_le_sourceNorm m.src.choice b ζ)
        exact hcs.trans (mul_le_mul h1 h2 ENNReal.toReal_nonneg hmnn)
      refine hsum_bd.trans (le_of_eq ?_)
      simp only [B, Finset.sum_mul, mul_assoc]
    cases b with
    | true => simpa only [↓reduceIte, reflectAt] using hbd_endPeriod
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hmp : MeasurePreserving reflectIso volume volume := reflectIso.measurePreserving
      have hrefl0 : ∀ y : PlaneCoord, reflectIso y 0 = y 0 := fun y => by
        simp [reflectIso, FloerBridge.reflIso]
      have hrefl1 : ∀ y : PlaneCoord, reflectIso y 1 = -(y 1) := fun y => by
        simp [reflectIso, FloerBridge.reflIso]
      have hpre : reflectIso ⁻¹' endPeriod M = {y ∈ fundStrip | y 1 ≤ -M} := by
        ext y
        simp only [mem_preimage, endPeriod, fundStrip, mem_setOf_eq, hrefl0, hrefl1]
        constructor
        · rintro ⟨h0, h1, h2⟩; exact ⟨⟨h0, h1⟩, by linarith⟩
        · rintro ⟨⟨h0, h1⟩, h2⟩; exact ⟨h0, h1, by linarith⟩
      have hrefl_eq : ∀ y, reflectAt false y = reflectIso y := fun y => by
        ext j; fin_cases j
        · simp [reflectAt, planeDir, hrefl0]
        · simp [reflectAt, planeDir, hrefl1]; ring
      have hinv : ∀ y, reflectIso (reflectIso y) = y := fun y => by
        ext j; fin_cases j
        · simp [hrefl0]
        · simp [hrefl1]
      have hchg : ∫ y in {y ∈ fundStrip | y 1 ≤ -M}, |F.floerMetric (y 1) (F.liftMap y) (ξ y) (ζ y)| =
          ∫ y in endPeriod M,
            |F.floerMetric ((reflectAt false y) 1) (F.liftMap (reflectAt false y))
              (ξ (reflectAt false y)) (ζ (reflectAt false y))| := by
        rw [← hpre]
        have h1 := hmp.setIntegral_preimage_emb reflectIso.toHomeomorph.measurableEmbedding
          (fun z => |F.floerMetric ((reflectAt false z) 1) (F.liftMap (reflectAt false z))
            (ξ (reflectAt false z)) (ζ (reflectAt false z))|) (endPeriod M)
        rw [← h1]
        refine setIntegral_congr_fun (hmp.measurable hmeas_M) fun y _ => ?_
        rw [hrefl_eq, hinv]
      rw [hchg]
      exact hbd_endPeriod
  choose B_end hB_end0 hB_end using hend_bd
  -- Combine all bounds over the cover of `fundStrip`.
  let C : ℝ := (∑ j : Fin c'.m, B_patch j) * ‖(eW : m.W →L[ℝ] W')‖ ^ 2 + B_end true + B_end false
  have hC0 : 0 ≤ C := by
    refine add_nonneg (add_nonneg (mul_nonneg (Finset.sum_nonneg fun j _ => hB_patch0 j) (sq_nonneg _))
      (hB_end0 true)) (hB_end0 false)
  refine ⟨C, hC0, fun x z => ?_⟩
  obtain ⟨ξ, hξ⟩ := m.src.isRealization.exists_rep x
  obtain ⟨ζ, hζ⟩ := m.src.isRealization.exists_rep z
  rw [l2InnerVal_eq m x z ξ ζ hξ hζ]
  have hξm := m.src.isRealization.rep_mem x ξ hξ
  have hζm := m.src.isRealization.rep_mem z ζ hζ
  have hξc' : ξ ∈ c'.sourceCarrier := SetLike.ext_iff.1 (sourceSpace_sub m.src.choice c') ξ |>.1 hξm
  have hζc' : ζ ∈ c'.sourceCarrier := SetLike.ext_iff.1 (sourceSpace_sub m.src.choice c') ζ |>.1 hζm
  have hint_full : IntegrableOn (fun y => |F.floerMetric (y 1) (F.liftMap y) (ξ y) (ζ y)|) fundStrip volume :=
    (floerMetric_integrableOn m x z ξ ζ hξ hζ).abs
  have hsub : fundStrip ⊆
      (⋃ j : Fin c'.m, (c'.patch j).region) ∪ endPeriod M ∪ {y ∈ fundStrip | y 1 ≤ -M} := by
    intro y hy
    by_cases h1 : M < y 1
    · exact Or.inl (Or.inr ⟨hy.1, hy.2, h1.le⟩)
    · by_cases h2 : y 1 ≤ -M
      · exact Or.inr ⟨hy, h2⟩
      · exact Or.inl (Or.inl (c'.covers ⟨hy.1, hy.2.le, abs_le.2 ⟨by linarith, by linarith⟩⟩))
  have hint_u : IntegrableOn (fun y => |F.floerMetric (y 1) (F.liftMap y) (ξ y) (ζ y)|)
      ((⋃ j : Fin c'.m, (c'.patch j).region) ∪ endPeriod M ∪ {y ∈ fundStrip | y 1 ≤ -M}) volume := by
    have hmid : IntegrableOn (fun y => |F.floerMetric (y 1) (F.liftMap y) (ξ y) (ζ y)|)
        (⋃ j : Fin c'.m, (c'.patch j).region) volume := by
      rw [show (⋃ j : Fin c'.m, (c'.patch j).region) = ⋃ j ∈ Finset.univ, (c'.patch j).region by ext; simp]
      exact integrableOn_finset_iUnion.2 fun j _ => (hB_patch j ξ ζ hξc' hζc').1
    have hpos : IntegrableOn (fun y => |F.floerMetric (y 1) (F.liftMap y) (ξ y) (ζ y)|)
        (endPeriod M) volume := hint_full.mono_set (fun _ hy => ⟨hy.1, hy.2.1⟩)
    have hneg : IntegrableOn (fun y => |F.floerMetric (y 1) (F.liftMap y) (ξ y) (ζ y)|)
        {y ∈ fundStrip | y 1 ≤ -M} volume := hint_full.mono_set (fun _ hy => hy.1)
    exact (hmid.union hpos).union hneg
  have h1 : |∫ y in fundStrip, F.floerMetric (y 1) (F.liftMap y) (ξ y) (ζ y)| ≤
      ∫ y in fundStrip, |F.floerMetric (y 1) (F.liftMap y) (ξ y) (ζ y)| :=
    abs_integral_le_integral_abs
  have h2 : ∫ y in fundStrip, |F.floerMetric (y 1) (F.liftMap y) (ξ y) (ζ y)| ≤
      (∑ j : Fin c'.m, ∫ y in (c'.patch j).region, |F.floerMetric (y 1) (F.liftMap y) (ξ y) (ζ y)|) +
      (∫ y in endPeriod M, |F.floerMetric (y 1) (F.liftMap y) (ξ y) (ζ y)|) +
      (∫ y in {y ∈ fundStrip | y 1 ≤ -M}, |F.floerMetric (y 1) (F.liftMap y) (ξ y) (ζ y)|) := by
    have hmono := setIntegral_mono_set hint_u (Eventually.of_forall fun _ => abs_nonneg _)
      (Eventually.of_forall hsub)
    refine hmono.trans ?_
    have hu1 : ∫ y in ((⋃ j : Fin c'.m, (c'.patch j).region) ∪ endPeriod M) ∪ {y ∈ fundStrip | y 1 ≤ -M},
        |F.floerMetric (y 1) (F.liftMap y) (ξ y) (ζ y)| ≤
        (∫ y in (⋃ j : Fin c'.m, (c'.patch j).region) ∪ endPeriod M,
          |F.floerMetric (y 1) (F.liftMap y) (ξ y) (ζ y)|) +
        ∫ y in {y ∈ fundStrip | y 1 ≤ -M}, |F.floerMetric (y 1) (F.liftMap y) (ξ y) (ζ y)| :=
      setIntegral_union_le_nonneg (fun _ => abs_nonneg _)
        (hint_u.mono_set subset_union_left) (hint_u.mono_set subset_union_right)
    have hu2 : ∫ y in (⋃ j : Fin c'.m, (c'.patch j).region) ∪ endPeriod M,
        |F.floerMetric (y 1) (F.liftMap y) (ξ y) (ζ y)| ≤
        (∫ y in ⋃ j : Fin c'.m, (c'.patch j).region, |F.floerMetric (y 1) (F.liftMap y) (ξ y) (ζ y)|) +
        ∫ y in endPeriod M, |F.floerMetric (y 1) (F.liftMap y) (ξ y) (ζ y)| :=
      setIntegral_union_le_nonneg (fun _ => abs_nonneg _)
        (hint_u.mono_set (subset_union_left.trans subset_union_left))
        (hint_u.mono_set (subset_union_right.trans subset_union_left))
    have hu3 : ∫ y in ⋃ j : Fin c'.m, (c'.patch j).region,
        |F.floerMetric (y 1) (F.liftMap y) (ξ y) (ζ y)| ≤
        ∑ j : Fin c'.m, ∫ y in (c'.patch j).region, |F.floerMetric (y 1) (F.liftMap y) (ξ y) (ζ y)| := by
      have hint_j : ∀ j : Fin c'.m, IntegrableOn (fun y => |F.floerMetric (y 1) (F.liftMap y) (ξ y) (ζ y)|)
          (c'.patch j).region volume := fun j => (hB_patch j ξ ζ hξc' hζc').1
      have hgen : ∀ S : Finset (Fin c'.m),
          ∫ y in ⋃ j ∈ S, (c'.patch j).region, |F.floerMetric (y 1) (F.liftMap y) (ξ y) (ζ y)| ≤
          ∑ j ∈ S, ∫ y in (c'.patch j).region, |F.floerMetric (y 1) (F.liftMap y) (ξ y) (ζ y)| := by
        intro S
        induction S using Finset.induction with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
          have hs_int : IntegrableOn (fun y => |F.floerMetric (y 1) (F.liftMap y) (ξ y) (ζ y)|)
              (⋃ j ∈ s, (c'.patch j).region) volume :=
            integrableOn_finset_iUnion.2 fun j _ => hint_j j
          have h1' := setIntegral_union_le_nonneg (fun _ => abs_nonneg _) (hint_j a) hs_int
          linarith
      simpa only [Finset.mem_univ, iUnion_true] using hgen Finset.univ
    linarith
  refine (h1.trans h2).trans ?_
  have hpatch_sum : (∑ j : Fin c'.m, ∫ y in (c'.patch j).region,
      |F.floerMetric (y 1) (F.liftMap y) (ξ y) (ζ y)|) ≤
      (∑ j : Fin c'.m, B_patch j) * (‖(eW : m.W →L[ℝ] W')‖ ^ 2 * (‖x‖ * ‖z‖)) := by
    have hsum1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => (hB_patch j ξ ζ hξc' hζc').2
    have he1 := hc'_norm x ξ hξ
    have he2 := hc'_norm z ζ hζ
    have hmul : c'.sourceNorm ξ * c'.sourceNorm ζ ≤ ‖(eW : m.W →L[ℝ] W')‖ ^ 2 * (‖x‖ * ‖z‖) := by
      have h := mul_le_mul he1 he2 (hsource_nn ζ) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      linarith [show ‖(eW : m.W →L[ℝ] W')‖ * ‖x‖ * (‖(eW : m.W →L[ℝ] W')‖ * ‖z‖) =
        ‖(eW : m.W →L[ℝ] W')‖ ^ 2 * (‖x‖ * ‖z‖) by ring]
    calc (∑ j : Fin c'.m, ∫ y in (c'.patch j).region, |F.floerMetric (y 1) (F.liftMap y) (ξ y) (ζ y)|)
        ≤ ∑ j : Fin c'.m, B_patch j * c'.sourceNorm ξ * c'.sourceNorm ζ := hsum1
      _ = (∑ j : Fin c'.m, B_patch j) * (c'.sourceNorm ξ * c'.sourceNorm ζ) := by
          simp only [Finset.sum_mul, mul_assoc]
      _ ≤ (∑ j : Fin c'.m, B_patch j) * (‖(eW : m.W →L[ℝ] W')‖ ^ 2 * (‖x‖ * ‖z‖)) :=
          mul_le_mul_of_nonneg_left hmul (Finset.sum_nonneg fun j _ => hB_patch0 j)
  have hpos_bd : ∫ y in endPeriod M, |F.floerMetric (y 1) (F.liftMap y) (ξ y) (ζ y)| ≤
      B_end true * ‖x‖ * ‖z‖ := by
    have h := hB_end true ξ ζ hξm hζm
    simp only [↓reduceIte] at h
    rwa [← m.src.isRealization.norm_rep x ξ hξ, ← m.src.isRealization.norm_rep z ζ hζ] at h
  have hneg_bd : ∫ y in {y ∈ fundStrip | y 1 ≤ -M}, |F.floerMetric (y 1) (F.liftMap y) (ξ y) (ζ y)| ≤
      B_end false * ‖x‖ * ‖z‖ := by
    have h := hB_end false ξ ζ hξm hζm
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rwa [← m.src.isRealization.norm_rep x ξ hξ, ← m.src.isRealization.norm_rep z ζ hζ] at h
  have hC_eq : C * ‖x‖ * ‖z‖ =
      (∑ j : Fin c'.m, B_patch j) * (‖(eW : m.W →L[ℝ] W')‖ ^ 2 * (‖x‖ * ‖z‖)) +
      B_end true * ‖x‖ * ‖z‖ + B_end false * ‖x‖ * ‖z‖ := by
    dsimp only [C]; ring
  linarith

/-- The bounded bilinear `L²` inner product `m.W →L[ℝ] m.W →L[ℝ] ℝ` on any `FloerModelledDatum`. -/
def l2InnerCLM {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m : FloerModelledDatum T p q k δ) : m.W →L[ℝ] m.W →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun x =>
        { toFun := fun z => l2Inner m ⟨x, trivial⟩ ⟨z, trivial⟩
          map_add' := fun z₁ z₂ => map_add (l2Inner m ⟨x, trivial⟩) ⟨z₁, trivial⟩ ⟨z₂, trivial⟩
          map_smul' := fun r z => map_smul (l2Inner m ⟨x, trivial⟩) r ⟨z, trivial⟩ }
      map_add' := fun x₁ x₂ => LinearMap.ext fun z => by
        exact LinearMap.congr_fun (map_add (l2Inner m) ⟨x₁, trivial⟩ ⟨x₂, trivial⟩) ⟨z, trivial⟩
      map_smul' := fun r x => LinearMap.ext fun z => by
        exact LinearMap.congr_fun (map_smul (l2Inner m) r ⟨x, trivial⟩) ⟨z, trivial⟩ }
    (Classical.choose (exists_l2InnerVal_bound m))
    (fun x z => by
      have hspec := Classical.choose_spec (exists_l2InnerVal_bound m)
      simpa [Real.norm_eq_abs] using hspec.2 x z)

theorem l2InnerCLM_apply {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m : FloerModelledDatum T p q k δ) (x z : m.W) :
    l2InnerCLM m x z = l2InnerVal m x z := rfl

end L2Bounds

section LocalInnerFamily

private lemma floerSourceModel_rel_cast_inner {W : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {X₁ X₂ : FloerOperatorDatum} (h : X₁ = X₂)
    (s : FloerSourceModel X₁ W) (w : W)
    (ξ₁ : FloerAlong X₁.raw) (ξ₂ : FloerAlong X₂.raw) (hξ : HEq ξ₁ ξ₂) :
    (h ▸ s).rel w ξ₂ ↔ s.rel w ξ₁ := by
  subst h; cases eq_of_heq hξ; exact Iff.rfl

variable {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}

/-- Construct the continuous `L²` inner product family `unitInterval → (g.W →L[ℝ] g.W →L[ℝ] ℝ)`
over a single `FloerGeometricTrivialization g` covering a continuous segment `τ ↦ tripleStage (α τ)`. -/
theorem exists_localInner (D : SmoothTripleData T p q r s k δ) {L₁ L₂ L'₂ L'₁ : ℝ}
    (hL₁ : (D.R₀ : ℝ) + 4 ≤ L₁) (hL₂ : L₁ + (D.R₀ : ℝ) + 4 ≤ L₂)
    (hL'₂ : (D.R₀ : ℝ) + 4 ≤ L'₂) (hL'₁ : L'₂ + (D.R₀ : ℝ) + 4 ≤ L'₁)
    (a : unitInterval) {V : Set (FloerParameterFiber T p s k δ)}
    (g : FloerGeometricTrivialization
      (tripleStage D (tripleCenter L₁ L₂ L'₂ L'₁ a.1)
        (validTripleCenter_path hL₁ hL₂ hL'₂ hL'₁ a.1)).includeData V)
    (α : unitInterval → unitInterval) (hα : Continuous α)
    (hγV : ∀ τ : unitInterval,
      (tripleStage D (tripleCenter L₁ L₂ L'₂ L'₁ (α τ).1)
        (validTripleCenter_path hL₁ hL₂ hL'₂ hL'₁ (α τ).1)).includeData ∈ V) :
    ∃ inner : unitInterval → (g.W →L[ℝ] g.W →L[ℝ] ℝ),
      Continuous inner ∧
      (∀ τ x z, inner τ x z = inner τ z x) ∧
      (∀ τ x, 0 ≤ inner τ x x) ∧
      (∀ τ x, inner τ x x = 0 ↔ x = 0) ∧
      (∀ (τ : unitInterval) (x z : g.W) (ξ ζ : PlaneCoord → T.E),
        let βτ : V := ⟨(tripleStage D (tripleCenter L₁ L₂ L'₂ L'₁ (α τ).1)
          (validTripleCenter_path hL₁ hL₂ hL'₂ hL'₁ (α τ).1)).includeData, hγV τ⟩
        letI := g.toTrivialization.normedWs βτ
        letI := g.toTrivialization.spaceWs βτ
        (g.toTrivialization.srcModel βτ).rel (g.toTrivialization.srcIso βτ x) ξ →
        (g.toTrivialization.srcModel βτ).rel (g.toTrivialization.srcIso βτ z) ζ →
        IntegrableOn (fun y : PlaneCoord =>
            (tripleStage D (tripleCenter L₁ L₂ L'₂ L'₁ (α τ).1)
              (validTripleCenter_path hL₁ hL₂ hL'₂ hL'₁ (α τ).1)).includeData.1.raw.floerMetric
              (y 1)
              (floerPoint (tripleStage D (tripleCenter L₁ L₂ L'₂ L'₁ (α τ).1)
                (validTripleCenter_path hL₁ hL₂ hL'₂ hL'₁ (α τ).1)).map y)
              (ξ y) (ζ y)) fundStrip volume ∧
          inner τ x z = ∫ y in fundStrip,
            (tripleStage D (tripleCenter L₁ L₂ L'₂ L'₁ (α τ).1)
              (validTripleCenter_path hL₁ hL₂ hL'₂ hL'₁ (α τ).1)).includeData.1.raw.floerMetric
              (y 1)
              (floerPoint (tripleStage D (tripleCenter L₁ L₂ L'₂ L'₁ (α τ).1)
                (validTripleCenter_path hL₁ hL₂ hL'₂ hL'₁ (α τ).1)).map y)
              (ξ y) (ζ y)) := by
  letI := T.σ.manifold
  letI := T.σ.finite
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  set R := tripleCutRadius D.R₀ L₁ L₂ L'₂ L'₁
  let c := tripleCenter L₁ L₂ L'₂ L'₁
  have hc := validTripleCenter_path hL₁ hL₂ hL'₂ hL'₁
  let γ : ℝ → FloerStage T p s k δ R := fun t => tripleStage D (c t) (hc t)
  let β : unitInterval → V := fun τ => ⟨(γ (α τ).1).includeData, hγV τ⟩
  -- For each `τ`, build a `FloerModelledDatum` at `γ (α τ)` and the rep-preserving `CLE` from `g.W`.
  have hm_ex : ∀ τ : unitInterval, ∃ m : FloerModelledDatum T p s k δ,
      m.stage.path = (γ (α τ).1).path ∧ m.stage.map = (γ (α τ).1).map := fun τ =>
    exists_modelledDatum (γ (α τ).1)
  choose mτ hmτ_path hmτ_map using hm_ex
  have hinc_eq : ∀ τ : unitInterval, (mτ τ).stage.includeData.1 = (γ (α τ).1).includeData.1 := fun τ =>
    congrArg Subtype.val (includeData_eq_of_path_map (mτ τ).stage (γ (α τ).1) (hmτ_path τ) (hmτ_map τ))
  have he_ex : ∀ τ : unitInterval, ∃ e : g.W ≃L[ℝ] (mτ τ).W,
      ∀ (x : g.W) (ξ : PlaneCoord → T.E),
        letI := g.toTrivialization.normedWs (β τ)
        letI := g.toTrivialization.spaceWs (β τ)
        (g.toTrivialization.srcModel (β τ)).rel (g.toTrivialization.srcIso (β τ) x) ξ ↔
          (mτ τ).src.rel (e x) ξ := by
    intro τ
    letI := g.toTrivialization.normedWs (β τ)
    letI := g.toTrivialization.spaceWs (β τ)
    let src_cast : FloerSourceModel (γ (α τ).1).includeData.1 (mτ τ).W :=
      (hinc_eq τ) ▸ (mτ τ).src
    obtain ⟨e1, he1, _⟩ := FloerModels.proved.2.2.1 (γ (α τ).1).includeData.1
      (g.toTrivialization.Ws (β τ)) (mτ τ).W (g.toTrivialization.srcModel (β τ)) src_cast
    let e : g.W ≃L[ℝ] (mτ τ).W := (g.toTrivialization.srcIso (β τ)).trans e1
    refine ⟨e, fun x ξ => ?_⟩
    have hcast_rel : ∀ (w : (mτ τ).W), src_cast.rel w ξ ↔ (mτ τ).src.rel w ξ := fun w =>
      floerSourceModel_rel_cast_inner (hinc_eq τ) (mτ τ).src w ξ ξ HEq.rfl
    constructor
    · intro hrel
      exact (hcast_rel (e x)).1 (he1 (g.toTrivialization.srcIso (β τ) x) ξ hrel)
    · intro hrel
      have hrel' : src_cast.rel (e1 (g.toTrivialization.srcIso (β τ) x)) ξ := (hcast_rel (e x)).2 hrel
      obtain ⟨ξ0, hξ0⟩ := (g.toTrivialization.srcModel (β τ)).isRealization.exists_rep
        (g.toTrivialization.srcIso (β τ) x)
      have hξ0' : src_cast.rel (e1 (g.toTrivialization.srcIso (β τ) x)) ξ0 := he1 _ _ hξ0
      have hae : AEEqOnPlane ξ0 ξ := sourceModel_rel_ae_eq src_cast hξ0' hrel'
      exact sourceModel_rel_of_ae (g.toTrivialization.srcModel (β τ)) hξ0 hae
  choose eτ heτ using he_ex
  -- Define `inner τ` as pullback of `l2InnerCLM (mτ τ)` along `eτ τ`.
  let inner : unitInterval → (g.W →L[ℝ] g.W →L[ℝ] ℝ) := fun τ =>
    ContinuousLinearMap.bilinearComp (l2InnerCLM (mτ τ))
      (eτ τ).toContinuousLinearMap (eτ τ).toContinuousLinearMap
  have hinner_l2 : ∀ (τ : unitInterval) (x z : g.W) (ξ ζ : PlaneCoord → T.E),
      letI := g.toTrivialization.normedWs (β τ)
      letI := g.toTrivialization.spaceWs (β τ)
      (g.toTrivialization.srcModel (β τ)).rel (g.toTrivialization.srcIso (β τ) x) ξ →
      (g.toTrivialization.srcModel (β τ)).rel (g.toTrivialization.srcIso (β τ) z) ζ →
      IntegrableOn (fun y : PlaneCoord =>
          (γ (α τ).1).includeData.1.raw.floerMetric (y 1) (floerPoint (γ (α τ).1).map y) (ξ y) (ζ y))
        fundStrip volume ∧
        inner τ x z = ∫ y in fundStrip,
          (γ (α τ).1).includeData.1.raw.floerMetric (y 1) (floerPoint (γ (α τ).1).map y) (ξ y) (ζ y) := by
    intro τ x z ξ ζ hξ hζ
    have hξm : (mτ τ).src.rel (eτ τ x) ξ := (heτ τ x ξ).1 hξ
    have hζm : (mτ τ).src.rel (eτ τ z) ζ := (heτ τ z ζ).1 hζ
    have hl2 := l2Inner_l2 (mτ τ) (eτ τ x) (eτ τ z) ξ ζ trivial trivial hξm hζm
    have hmet_eq : ∀ y : PlaneCoord,
        (mτ τ).stage.includeData.1.raw.floerMetric (y 1) (floerPoint (mτ τ).stage.map y) (ξ y) (ζ y) =
        (γ (α τ).1).includeData.1.raw.floerMetric (y 1) (floerPoint (γ (α τ).1).map y) (ξ y) (ζ y) := by
      intro y
      change T.σ.omega (floerPoint (mτ τ).stage.map y) (ξ y)
          (((mτ τ).stage.path.J (y 1)).endo (floerPoint (mτ τ).stage.map y) (ζ y)) =
        T.σ.omega (floerPoint (γ (α τ).1).map y) (ξ y)
          (((γ (α τ).1).path.J (y 1)).endo (floerPoint (γ (α τ).1).map y) (ζ y))
      rw [hmτ_path τ, hmτ_map τ]
    have hfn_eq : (fun y : PlaneCoord =>
        (mτ τ).stage.includeData.1.raw.floerMetric (y 1) (floerPoint (mτ τ).stage.map y) (ξ y) (ζ y)) =
        fun y : PlaneCoord =>
        (γ (α τ).1).includeData.1.raw.floerMetric (y 1) (floerPoint (γ (α τ).1).map y) (ξ y) (ζ y) :=
      funext hmet_eq
    rw [hfn_eq] at hl2
    exact hl2
  have hinner_symm : ∀ τ x z, inner τ x z = inner τ z x := fun τ x z =>
    l2Inner_symm (mτ τ) ⟨eτ τ x, trivial⟩ ⟨eτ τ z, trivial⟩
  have hinner_nonneg : ∀ τ x, 0 ≤ inner τ x x := fun τ x =>
    l2Inner_nonneg (mτ τ) ⟨eτ τ x, trivial⟩
  have hinner_pos : ∀ τ x, inner τ x x = 0 ↔ x = 0 := fun τ x => by
    constructor
    · intro h0
      have hsub : (⟨eτ τ x, trivial⟩ : (⊤ : Submodule ℝ (mτ τ).W)) = 0 :=
        (l2Inner_pos (mτ τ) ⟨eτ τ x, trivial⟩).1 h0
      have hx0 : eτ τ x = 0 := congrArg Subtype.val hsub
      exact (eτ τ).injective (hx0.trans (map_zero _).symm)
    · rintro rfl; simp
  -- Operator-norm continuity of `inner`.
  have hinner_cont : Continuous inner := by
    rw [continuous_iff_continuousAt]
    intro τ₀
    let X₀ := (γ a.1).includeData.1.raw
    obtain ⟨c_ref, hc_ref⟩ := exists_largeCut_choice g.toTrivialization.srcRef.choice (R : ℝ)
    have hR_le_cut : (R : ℝ) ≤ c_ref.cut := (le_max_right _ _).trans hc_ref
    obtain ⟨W_ref, _, _, _, m_ref, hm_ref_choice⟩ := FloerModels.proved.1 (γ a.1).includeData.1 c_ref
    obtain ⟨e_ref, he_ref, _⟩ := FloerModels.proved.2.2.1 (γ a.1).includeData.1 g.W W_ref
      g.toTrivialization.srcRef m_ref
    have hcref_norm : ∀ (x : g.W) (ξ : PlaneCoord → T.E),
        g.toTrivialization.srcRef.rel x ξ →
        c_ref.sourceNorm ξ ≤ ‖(e_ref : g.W →L[ℝ] W_ref)‖ * ‖x‖ := by
      intro x ξ hξ
      have hξ' : m_ref.rel (e_ref x) ξ := he_ref x ξ hξ
      rw [← hm_ref_choice, ← m_ref.isRealization.norm_rep (e_ref x) ξ hξ']
      exact e_ref.toContinuousLinearMap.le_opNorm x
    -- Define the pulled-back metric matrix on each patch `c_ref.patch j`.
    let σs : unitInterval → PlaneCoord → (T.E ≃L[ℝ] T.E) :=
      fun τ y => g.toTrivialization.srcTransport (β τ) y
    have hσs_eq : ∀ (τ : unitInterval) (y : PlaneCoord) (v : T.E),
        σs τ y v = g.transport.map (floerPoint (γ a.1).map y) (floerPoint (γ (α τ).1).map y) v :=
      fun τ y v => g.srcTransport_eq (β τ) y v
    let u₀Map : PlaneCoord → T.M := fun y => (tripleMap D (c a.1) (hc a.1)).outward true y
    let uFam : ℝ × PlaneCoord → T.M := fun w => (tripleMap D (c w.1) (hc w.1)).outward true w.2
    let mat : ∀ (j : Fin c_ref.m) (a' b' : Fin (c_ref.patch j).dim), unitInterval × PlaneCoord → ℝ :=
      fun j a' b' z =>
        let P := c_ref.patch j
        let baseP : T.M := P.base
        let u₀ : T.E := extChartAt T.I baseP (u₀Map z.2)
        let va : T.E := X₀.fromCoords baseP u₀ (P.frame.symm (Pi.single a' 1))
        let vb : T.E := X₀.fromCoords baseP u₀ (P.frame.symm (Pi.single b' 1))
        (γ (α z.1).1).includeData.1.raw.floerMetric (z.2 1) (uFam ((α z.1).1, z.2))
          (σs z.1 z.2 va) (σs z.1 z.2 vb)
    -- Joint continuity of `mat j a' b'` on `univ ×ˢ closure (c_ref.patch j).region`.
    have hu_fam_cont : Continuous uFam :=
      (tripleMap_joint_contMDiff D hL₁ hL₂ hL'₂ hL'₁).continuous
    have hu_joint_cont : Continuous (fun z : unitInterval × PlaneCoord => uFam ((α z.1).1, z.2)) :=
      hu_fam_cont.comp ((continuous_subtype_val.comp (hα.comp continuous_fst)).prod_mk continuous_snd)
    have hu0_cont : Continuous u₀Map := (tripleMap_contMDiff D (c a.1) (hc a.1)).continuous
    have hmat_cont : ∀ (j : Fin c_ref.m) (a' b' : Fin (c_ref.patch j).dim),
        ContinuousOn (mat j a' b') (Set.univ ×ˢ closure (c_ref.patch j).region) := by
      intro j a' b'
      let P := c_ref.patch j
      let baseP : T.M := P.base
      intro z₀ hz₀
      have hz₀_cl : z₀.2 ∈ closure P.region := hz₀.2
      let b0 : T.M := uFam ((α z₀.1).1, z₀.2)
      -- Near `z₀`, `uFam ((α z.1).1, z.2)` lies in `(extChartAt T.I b0).source`.
      have hO_b0 : IsOpen {z : unitInterval × PlaneCoord |
          uFam ((α z.1).1, z.2) ∈ (extChartAt T.I b0).source} :=
        (isOpen_extChartAt_source b0).preimage hu_joint_cont
      have hz₀_b0 : z₀ ∈ {z : unitInterval × PlaneCoord |
          uFam ((α z.1).1, z.2) ∈ (extChartAt T.I b0).source} :=
        mem_extChartAt_source b0
      -- Chart coordinates of `σs z.1 z.2 va` and `σs z.1 z.2 vb` in chart `b0`.
      have hdiag0 : (u₀Map z₀.2, b0) ∈ g.transport.diagNbhd :=
        g.inDiagNbhd (β z₀.1) z₀.2
      obtain ⟨V₁, V₂, hV₁, hV₂, hv1, hv2, htr_cd⟩ :=
        g.transport.smooth_in_charts (u₀Map z₀.2) b0 hdiag0 baseP b0
          (P.inPatch hz₀_cl) (mem_extChartAt_source b0)
      let u1c : unitInterval × PlaneCoord → T.E := fun z => extChartAt T.I baseP (u₀Map z.2)
      let u2c : unitInterval × PlaneCoord → T.E := fun z => extChartAt T.I b0 (uFam ((α z.1).1, z.2))
      have hsrc_base : u₀Map z₀.2 ∈ (extChartAt T.I baseP).source := P.inPatch hz₀_cl
      have hcont_chart1 : ContinuousAt (extChartAt T.I baseP) (u₀Map z₀.2) :=
        (continuousOn_extChartAt baseP).continuousAt ((isOpen_extChartAt_source baseP).mem_nhds hsrc_base)
      have hu1_at : ContinuousAt u1c z₀ :=
        ContinuousAt.comp (g := extChartAt T.I baseP) (f := fun z : unitInterval × PlaneCoord => u₀Map z.2)
          hcont_chart1 (hu0_cont.comp continuous_snd).continuousAt
      have hcont_chart2 : ContinuousAt (extChartAt T.I b0) (uFam ((α z₀.1).1, z₀.2)) :=
        (continuousOn_extChartAt b0).continuousAt ((isOpen_extChartAt_source b0).mem_nhds (mem_extChartAt_source b0))
      have hu2_at : ContinuousAt u2c z₀ :=
        ContinuousAt.comp (g := extChartAt T.I b0)
          (f := fun z : unitInterval × PlaneCoord => uFam ((α z.1).1, z.2))
          hcont_chart2 hu_joint_cont.continuousAt
      have htr_pt : ContinuousAt (fun q : T.E × T.E =>
          (T.toCoords b0 ((extChartAt T.I b0).symm q.2)).comp
            ((g.transport.map ((extChartAt T.I baseP).symm q.1)
              ((extChartAt T.I b0).symm q.2)).comp
              (T.fromCoords baseP ((extChartAt T.I baseP).symm q.1)))) (u1c z₀, u2c z₀) :=
        htr_cd.continuousOn.continuousAt ((hV₁.prod hV₂).mem_nhds ⟨hv1, hv2⟩)
      have htr_at : ContinuousAt (fun z : unitInterval × PlaneCoord =>
          (T.toCoords b0 ((extChartAt T.I b0).symm (u2c z))).comp
            ((g.transport.map ((extChartAt T.I baseP).symm (u1c z))
              ((extChartAt T.I b0).symm (u2c z))).comp
              (T.fromCoords baseP ((extChartAt T.I baseP).symm (u1c z))))) z₀ :=
        ContinuousAt.comp (f := fun z : unitInterval × PlaneCoord => (u1c z, u2c z))
          htr_pt (hu1_at.prod hu2_at)
      let vecA : unitInterval × PlaneCoord → T.E := fun z =>
        ((T.toCoords b0 ((extChartAt T.I b0).symm (u2c z))).comp
          ((g.transport.map ((extChartAt T.I baseP).symm (u1c z))
            ((extChartAt T.I b0).symm (u2c z))).comp
            (T.fromCoords baseP ((extChartAt T.I baseP).symm (u1c z)))))
          (P.frame.symm (Pi.single a' 1))
      let vecB : unitInterval × PlaneCoord → T.E := fun z =>
        ((T.toCoords b0 ((extChartAt T.I b0).symm (u2c z))).comp
          ((g.transport.map ((extChartAt T.I baseP).symm (u1c z))
            ((extChartAt T.I b0).symm (u2c z))).comp
            (T.fromCoords baseP ((extChartAt T.I baseP).symm (u1c z)))))
          (P.frame.symm (Pi.single b' 1))
      have hvecA_at : ContinuousAt vecA z₀ :=
        (ContinuousLinearMap.apply ℝ T.E (P.frame.symm (Pi.single a' 1))).continuous.continuousAt.comp htr_at
      have hvecB_at : ContinuousAt vecB z₀ :=
        (ContinuousLinearMap.apply ℝ T.E (P.frame.symm (Pi.single b' 1))).continuous.continuousAt.comp htr_at
      -- Chart coordinates of `J_{α z.1}(z.2 1)` applied to `vecB z` at `u2c z` in chart `b0`.
      let jVec : unitInterval × PlaneCoord → T.E := fun z =>
        mfderiv T.I 𝓘(ℝ, T.E) (extChartAt T.I b0) ((extChartAt T.I b0).symm (u2c z))
          (((γ (α z.1).1).path.J (z.2 1)).endo ((extChartAt T.I b0).symm (u2c z))
            (mfderiv 𝓘(ℝ, T.E) T.I (extChartAt T.I b0).symm (u2c z) (vecB z)))
      have hjVec_at : ContinuousAt jVec z₀ := by
        let O_j : Set (ℝ × (ℝ × (T.E × T.E))) :=
          {w | w.2.2.1 ∈ (extChartAt T.I b0).target}
        have hO_j : IsOpen O_j :=
          (isOpen_extChartAt_target b0).preimage (continuous_fst.comp (continuous_snd.comp continuous_snd))
        have hsymm : ContMDiff (𝓘(ℝ, T.E).prod 𝓘(ℝ, T.E)) 𝓘(ℝ, T.E).tangent ∞
            (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, T.E)).symm :=
          contMDiff_tangentBundleModelSpaceHomeomorph_symm
        have hpair : ContMDiff 𝓘(ℝ, ℝ × (ℝ × (T.E × T.E))) 𝓘(ℝ, T.E × T.E) ∞
            (fun w : ℝ × (ℝ × (T.E × T.E)) => w.2.2) :=
          (contDiff_snd.comp contDiff_snd).contMDiff
        rw [show 𝓘(ℝ, T.E × T.E) = 𝓘(ℝ, T.E).prod 𝓘(ℝ, T.E) from modelWithCornersSelf_prod] at hpair
        have hsec : ContMDiffOn 𝓘(ℝ, ℝ × (ℝ × (T.E × T.E))) 𝓘(ℝ, T.E).tangent ∞
            (fun w : ℝ × (ℝ × (T.E × T.E)) =>
              (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, T.E)).symm w.2.2) O_j :=
          (hsymm.comp hpair).contMDiffOn
        have hψ := ContMDiffOn.contMDiffOn_tangentMapWithin (m := ∞)
          (contMDiffOn_extChartAt_symm (n := ∞) b0 :
            ContMDiffOn 𝓘(ℝ, T.E) T.I ∞ (extChartAt T.I b0).symm (extChartAt T.I b0).target)
          (by exact_mod_cast (le_top : (⊤ : ℕ∞) + 1 ≤ ⊤))
          (isOpen_extChartAt_target b0).uniqueMDiffOn
        have hφ := ContMDiffOn.contMDiffOn_tangentMapWithin (m := ∞)
          (contMDiffOn_extChartAt (n := ∞) :
            ContMDiffOn T.I 𝓘(ℝ, T.E) ∞ (extChartAt T.I b0) (chartAt T.B b0).source)
          (by exact_mod_cast (le_top : (⊤ : ℕ∞) + 1 ≤ ⊤))
          (chartAt T.B b0).open_source.uniqueMDiffOn
        have h1 : ContMDiffOn 𝓘(ℝ, ℝ × (ℝ × (T.E × T.E))) T.I.tangent ∞
            (fun w : ℝ × (ℝ × (T.E × T.E)) =>
              tangentMapWithin 𝓘(ℝ, T.E) T.I (extChartAt T.I b0).symm (extChartAt T.I b0).target
                ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, T.E)).symm w.2.2)) O_j :=
          hψ.comp hsec fun _ hw => hw
        have hlift : ContMDiffOn 𝓘(ℝ, ℝ × (ℝ × (T.E × T.E)))
            (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod T.I.tangent)) ∞
            (fun w : ℝ × (ℝ × (T.E × T.E)) =>
              (w.1, (w.2.1, tangentMapWithin 𝓘(ℝ, T.E) T.I (extChartAt T.I b0).symm (extChartAt T.I b0).target
                ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, T.E)).symm w.2.2)))) O_j :=
          contDiff_fst.contMDiff.contMDiffOn.prod_mk
            ((contDiff_fst.comp contDiff_snd).contMDiff.contMDiffOn.prod_mk h1)
        have h2 := (tripleJ_joint_contMDiff D hL₁ hL₂ hL'₂ hL'₁).comp_contMDiffOn hlift
        have h3 := hφ.comp h2 fun _ hw => by
          have h := (extChartAt T.I b0).map_target hw
          rwa [extChartAt_source] at h
        have h4 := (contMDiff_snd_tangentBundle_modelSpace T.E 𝓘(ℝ, T.E) (n := (⊤ : ℕ∞))).comp_contMDiffOn h3
        have hJ_cont : ContinuousOn (fun w : ℝ × (ℝ × (T.E × T.E)) =>
            mfderiv T.I 𝓘(ℝ, T.E) (extChartAt T.I b0) ((extChartAt T.I b0).symm w.2.2.1)
              ((tripleJ D (c w.1) w.2.1).endo ((extChartAt T.I b0).symm w.2.2.1)
                (mfderiv 𝓘(ℝ, T.E) T.I (extChartAt T.I b0).symm w.2.2.1 w.2.2.2))) O_j := by
          refine h4.continuousOn.congr fun w hw => ?_
          have hsrc : (extChartAt T.I b0).symm w.2.2.1 ∈ (chartAt T.B b0).source := by
            have h := (extChartAt T.I b0).map_target hw
            rwa [extChartAt_source] at h
          change mfderiv T.I 𝓘(ℝ, T.E) (extChartAt T.I b0) ((extChartAt T.I b0).symm w.2.2.1)
              ((tripleJ D (c w.1) w.2.1).endo ((extChartAt T.I b0).symm w.2.2.1)
                (mfderiv 𝓘(ℝ, T.E) T.I (extChartAt T.I b0).symm w.2.2.1 w.2.2.2)) =
            mfderivWithin T.I 𝓘(ℝ, T.E) (extChartAt T.I b0) (chartAt T.B b0).source
              ((extChartAt T.I b0).symm w.2.2.1)
              ((tripleJ D (c w.1) w.2.1).endo ((extChartAt T.I b0).symm w.2.2.1)
                (mfderivWithin 𝓘(ℝ, T.E) T.I (extChartAt T.I b0).symm (extChartAt T.I b0).target w.2.2.1 w.2.2.2))
          rw [mfderivWithin_of_isOpen (isOpen_extChartAt_target b0) hw,
            mfderivWithin_of_isOpen (chartAt T.B b0).open_source hsrc]
        have harg_at : ContinuousAt (fun z : unitInterval × PlaneCoord =>
            ((α z.1).1, (z.2 1, (u2c z, vecB z)))) z₀ :=
          ((continuous_subtype_val.comp (hα.comp continuous_fst)).continuousAt).prod
            (((EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_snd).continuousAt.prod
              (hu2_at.prod hvecB_at))
        have hz₀_Oj : ((α z₀.1).1, (z₀.2 1, (u2c z₀, vecB z₀))) ∈ O_j :=
          (extChartAt T.I b0).map_source (mem_extChartAt_source b0)
        exact ContinuousAt.comp (f := fun z : unitInterval × PlaneCoord => ((α z.1).1, (z.2 1, (u2c z, vecB z))))
          (hJ_cont.continuousAt (hO_j.mem_nhds hz₀_Oj)) harg_at
      -- Combine with `chartTwoForm` of `T.σ.omega` in chart `b0`.
      let bE : Basis (Fin (Module.finrank ℝ T.E)) ℝ T.E := Module.finBasis ℝ T.E
      haveI : T2Space T.E := t2Space_of_normed
      let rhsFn : unitInterval × PlaneCoord → ℝ := fun z =>
        ∑ i₁ : Fin (Module.finrank ℝ T.E), ∑ i₂ : Fin (Module.finrank ℝ T.E),
          bE.repr (vecA z) i₁ * bE.repr (jVec z) i₂ *
            chartTwoForm T.I T.M T.σ.omega b0 (u2c z) (bE i₁) (bE i₂)
      have hrhs_at : ContinuousAt rhsFn z₀ := by
        refine tendsto_finset_sum _ fun i₁ _ => tendsto_finset_sum _ fun i₂ _ => ?_
        have hc1 : Continuous (fun v : T.E => bE.repr v i₁) :=
          LinearMap.continuous_of_finiteDimensional (bE.coord i₁)
        have hc2 : Continuous (fun v : T.E => bE.repr v i₂) :=
          LinearMap.continuous_of_finiteDimensional (bE.coord i₂)
        have hom : ContinuousAt (fun z => chartTwoForm T.I T.M T.σ.omega b0 (u2c z) (bE i₁) (bE i₂)) z₀ :=
          ContinuousAt.comp (f := u2c)
            ((T.σ.smooth b0 (bE i₁) (bE i₂)).continuousOn.continuousAt
              ((isOpen_extChartAt_target b0).mem_nhds
                ((extChartAt T.I b0).map_source (mem_extChartAt_source b0)))) hu2_at
        exact ((hc1.continuousAt.comp hvecA_at).mul (hc2.continuousAt.comp hjVec_at)).mul hom
      have hev : mat j a' b' =ᶠ[𝓝 z₀] rhsFn := by
        have hO1 : IsOpen {z : unitInterval × PlaneCoord |
            u₀Map z.2 ∈ (extChartAt T.I baseP).source} :=
          (isOpen_extChartAt_source baseP).preimage (hu0_cont.comp continuous_snd)
        filter_upwards [(hO1.inter hO_b0).mem_nhds ⟨P.inPatch hz₀_cl, hz₀_b0⟩] with z ⟨h1, h2⟩
        have hleft1 : (extChartAt T.I baseP).symm (u1c z) = u₀Map z.2 :=
          (extChartAt T.I baseP).left_inv h1
        have hleft2 : (extChartAt T.I b0).symm (u2c z) = uFam ((α z.1).1, z.2) :=
          (extChartAt T.I b0).left_inv h2
        have hvecA_eq : vecA z = T.toCoords b0 (uFam ((α z.1).1, z.2))
            (σs z.1 z.2 (X₀.fromCoords baseP (u1c z) (P.frame.symm (Pi.single a' 1)))) := by
          dsimp only [vecA]
          rw [hleft1, hleft2]
          simp only [ContinuousLinearMap.comp_apply, hσs_eq]
          rfl
        have hvecB_eq : vecB z = T.toCoords b0 (uFam ((α z.1).1, z.2))
            (σs z.1 z.2 (X₀.fromCoords baseP (u1c z) (P.frame.symm (Pi.single b' 1)))) := by
          dsimp only [vecB]
          rw [hleft1, hleft2]
          simp only [ContinuousLinearMap.comp_apply, hσs_eq]
          rfl
        have hfromB : mfderiv 𝓘(ℝ, T.E) T.I (extChartAt T.I b0).symm (u2c z) (vecB z) =
            σs z.1 z.2 (X₀.fromCoords baseP (u1c z) (P.frame.symm (Pi.single b' 1))) := by
          rw [hvecB_eq]
          exact fromCoords_toCoords (γ (α z.1).1).includeData.1.raw b0
            (by simpa [extChartAt_source] using h2) _
        have hjVec_eq : jVec z = T.toCoords b0 (uFam ((α z.1).1, z.2))
            (((γ (α z.1).1).path.J (z.2 1)).endo (uFam ((α z.1).1, z.2))
              (σs z.1 z.2 (X₀.fromCoords baseP (u1c z) (P.frame.symm (Pi.single b' 1))))) := by
          dsimp only [jVec]
          rw [hleft2]
          change T.toCoords b0 (uFam ((α z.1).1, z.2))
              (((γ (α z.1).1).path.J (z.2 1)).endo (uFam ((α z.1).1, z.2))
                (mfderiv 𝓘(ℝ, T.E) T.I (extChartAt T.I b0).symm (u2c z) (vecB z))) = _
          rw [hfromB]
        have hfromA : mfderiv 𝓘(ℝ, T.E) T.I (extChartAt T.I b0).symm (u2c z) (vecA z) =
            σs z.1 z.2 (X₀.fromCoords baseP (u1c z) (P.frame.symm (Pi.single a' 1))) := by
          rw [hvecA_eq]
          exact fromCoords_toCoords (γ (α z.1).1).includeData.1.raw b0
            (by simpa [extChartAt_source] using h2) _
        have hfromJ : mfderiv 𝓘(ℝ, T.E) T.I (extChartAt T.I b0).symm (u2c z) (jVec z) =
            ((γ (α z.1).1).path.J (z.2 1)).endo (uFam ((α z.1).1, z.2))
              (σs z.1 z.2 (X₀.fromCoords baseP (u1c z) (P.frame.symm (Pi.single b' 1)))) := by
          rw [hjVec_eq]
          exact fromCoords_toCoords (γ (α z.1).1).includeData.1.raw b0
            (by simpa [extChartAt_source] using h2) _
        have hdec : ∀ v : T.E, v = ∑ i : Fin (Module.finrank ℝ T.E), bE.repr v i • bE i :=
          fun v => (bE.sum_repr v).symm
        change T.σ.omega (uFam ((α z.1).1, z.2))
            (σs z.1 z.2 (X₀.fromCoords baseP (u1c z) (P.frame.symm (Pi.single a' 1))))
            (((γ (α z.1).1).path.J (z.2 1)).endo (uFam ((α z.1).1, z.2))
              (σs z.1 z.2 (X₀.fromCoords baseP (u1c z) (P.frame.symm (Pi.single b' 1))))) =
          ∑ i₁ : Fin (Module.finrank ℝ T.E), ∑ i₂ : Fin (Module.finrank ℝ T.E),
            bE.repr (vecA z) i₁ * bE.repr (jVec z) i₂ *
              chartTwoForm T.I T.M T.σ.omega b0 (u2c z) (bE i₁) (bE i₂)
        rw [← hfromA, ← hfromJ]
        conv_lhs => rw [hdec (vecA z), hdec (jVec z)]
        simp only [map_sum, _root_.map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
          ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ => ?_
        unfold chartTwoForm
        dsimp only
        have hmf : mfderivWithin 𝓘(ℝ, T.E) T.I (extChartAt T.I b0).symm
            (extChartAt T.I b0).target (u2c z) =
            mfderiv 𝓘(ℝ, T.E) T.I (extChartAt T.I b0).symm (u2c z) :=
          mfderivWithin_of_isOpen (isOpen_extChartAt_target b0) ((extChartAt T.I b0).map_source h2)
        rw [hleft2, hmf]
        ring
      exact (hrhs_at.congr hev.symm).continuousWithinAt
    -- Metric-space continuity at `τ₀` via compactness of `closure (c_ref.patch j).region`.
    refine continuousAt_of_norm_lt (E := g.W →L[ℝ] g.W →L[ℝ] ℝ) fun ε hε => ?_
    let Ntot : ℝ := (∑ j : Fin c_ref.m, ((c_ref.patch j).dim : ℝ) ^ 2) *
        ‖(e_ref : g.W →L[ℝ] W_ref)‖ ^ 2 + 1
    have hNtot_pos : 0 < Ntot := by
      have : 0 ≤ (∑ j : Fin c_ref.m, ((c_ref.patch j).dim : ℝ) ^ 2) *
          ‖(e_ref : g.W →L[ℝ] W_ref)‖ ^ 2 :=
        mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
      dsimp only [Ntot]
      linarith
    let η : ℝ := ε / (2 * Ntot)
    have hη_pos : 0 < η := div_pos hε (by positivity)
    have hnbhd : ∀ (j : Fin c_ref.m) (a' b' : Fin (c_ref.patch j).dim),
        ∃ U : Set unitInterval, IsOpen U ∧ τ₀ ∈ U ∧
          ∀ τ ∈ U, ∀ y ∈ closure (c_ref.patch j).region,
            |mat j a' b' (τ, y) - mat j a' b' (τ₀, y)| < η := by
      intro j a' b'
      let P := c_ref.patch j
      have hdiff_cont : ContinuousOn (fun z : unitInterval × PlaneCoord =>
          |mat j a' b' z - mat j a' b' (τ₀, z.2)|) (Set.univ ×ˢ closure P.region) :=
        ((hmat_cont j a' b').sub ((hmat_cont j a' b').comp
          (continuousOn_const.prod continuousOn_snd) fun _ hz => ⟨mem_univ _, hz.2⟩)).abs
      -- Extend to an open neighborhood in `unitInterval × PlaneCoord` via `P.isCompact_closure`.
      have hopen_sub : ∀ y₀ ∈ closure P.region,
          ∃ (U : Set unitInterval) (W : Set PlaneCoord), IsOpen U ∧ IsOpen W ∧
            τ₀ ∈ U ∧ y₀ ∈ W ∧ ∀ τ ∈ U, ∀ y ∈ W ∩ closure P.region,
              |mat j a' b' (τ, y) - mat j a' b' (τ₀, y)| < η := by
        intro y₀ hy₀
        have hcont_at : ContinuousWithinAt
            (fun z : unitInterval × PlaneCoord => |mat j a' b' z - mat j a' b' (τ₀, z.2)|)
            (Set.univ ×ˢ closure P.region) (τ₀, y₀) := hdiff_cont (τ₀, y₀) ⟨mem_univ _, hy₀⟩
        have hval0 : |mat j a' b' (τ₀, y₀) - mat j a' b' (τ₀, y₀)| < η := by
          simpa using hη_pos
        have hmem := hcont_at.preimage_mem_nhdsWithin (isOpen_Iio.mem_nhds hval0)
        rw [mem_nhdsWithin] at hmem
        obtain ⟨O, hOo, hτyO, hOsub⟩ := hmem
        rw [isOpen_prod_iff] at hOo
        obtain ⟨U, W, hUo, hWo, hτU, hyW, hUW⟩ := hOo τ₀ y₀ hτyO
        refine ⟨U, W, hUo, hWo, hτU, hyW, fun τ hτ y ⟨hyW', hycl⟩ => ?_⟩
        exact hOsub ⟨hUW (Set.mk_mem_prod hτ hyW'), ⟨mem_univ _, hycl⟩⟩
      choose U_y W_y hUo_y hWo_y hτ_y hy_y hbd_y using fun y : closure P.region => hopen_sub y.1 y.2
      obtain ⟨s_fin, hs_cov⟩ := P.isCompact_closure.elim_finite_subcover
        (fun y : closure P.region => W_y y) (fun y => hWo_y y)
        (fun y hy => Set.mem_iUnion.2 ⟨⟨y, hy⟩, hy_y ⟨y, hy⟩⟩)
      refine ⟨⋂ y ∈ s_fin, U_y y, isOpen_biInter_finset fun y _ => hUo_y y,
        Set.mem_iInter₂.2 fun y _ => hτ_y y, fun τ hτ y hy => ?_⟩
      obtain ⟨y', hy's, hyW⟩ := Set.mem_iUnion₂.1 (hs_cov hy)
      exact hbd_y y' τ (Set.mem_iInter₂.1 hτ y' hy's) y ⟨hyW, hy⟩
    choose U_j hUo_j hτ_j hbd_j using fun (j : Fin c_ref.m) (ab : Fin (c_ref.patch j).dim × Fin (c_ref.patch j).dim) =>
      hnbhd j ab.1 ab.2
    let U_all : Set unitInterval := ⋂ j : Fin c_ref.m, ⋂ ab : Fin (c_ref.patch j).dim × Fin (c_ref.patch j).dim, U_j j ab
    have hU_open : IsOpen U_all :=
      isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun ab => hUo_j j ab
    have hτ₀_U : τ₀ ∈ U_all :=
      Set.mem_iInter.2 fun j => Set.mem_iInter.2 fun ab => hτ_j j ab
    filter_upwards [hU_open.mem_nhds hτ₀_U] with τ hτ
    refine lt_of_le_of_lt ?_ (show ε / 2 < ε by linarith)
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by positivity) (norm_nonneg x)) fun z => ?_
    obtain ⟨ξ₀, hξ₀⟩ := g.toTrivialization.srcRef.isRealization.exists_rep x
    obtain ⟨ζ₀, hζ₀⟩ := g.toTrivialization.srcRef.isRealization.exists_rep z
    have hξτ := g.toTrivialization.src_rep (β τ) x ξ₀ hξ₀
    have hζτ := g.toTrivialization.src_rep (β τ) z ζ₀ hζ₀
    have hξτ₀ := g.toTrivialization.src_rep (β τ₀) x ξ₀ hξ₀
    have hζτ₀ := g.toTrivialization.src_rep (β τ₀) z ζ₀ hζ₀
    have hl2_τ := hinner_l2 τ x z _ _ hξτ hζτ
    have hl2_τ₀ := hinner_l2 τ₀ x z _ _ hξτ₀ hζτ₀
    change |inner τ x z - inner τ₀ x z| ≤ ε / 2 * ‖x‖ * ‖z‖
    rw [hl2_τ.2, hl2_τ₀.2, ← integral_sub hl2_τ.1 hl2_τ₀.1]
    -- The integrand difference vanishes identically for `|y 1| ≥ R`.
    let diffFn : PlaneCoord → ℝ := fun y =>
      (γ (α τ).1).includeData.1.raw.floerMetric (y 1) (floerPoint (γ (α τ).1).map y)
        (σs τ y (ξ₀ y)) (σs τ y (ζ₀ y)) -
      (γ (α τ₀).1).includeData.1.raw.floerMetric (y 1) (floerPoint (γ (α τ₀).1).map y)
        (σs τ₀ y (ξ₀ y)) (σs τ₀ y (ζ₀ y))
    have hdiff_zero_far : ∀ y : PlaneCoord, (R : ℝ) ≤ |y 1| → diffFn y = 0 := by
      intro y hy
      have hy_r1 : (R : ℝ) - 1 ≤ |y 1| := by linarith
      have hu_eq : ∀ τ' : unitInterval, floerPoint (γ (α τ').1).map y = floerPoint (γ a.1).map y := fun τ' => by
        change (tripleMap D (c (α τ').1) (hc (α τ').1)).outward true y =
          (tripleMap D (c a.1) (hc a.1)).outward true y
        rw [tripleMap_end_const D (c (α τ').1) (hc (α τ').1) y hy_r1,
          tripleMap_end_const D (c a.1) (hc a.1) y hy_r1]
      have hJ_eq : ∀ τ' : unitInterval, (γ (α τ').1).path.J (y 1) = (γ a.1).path.J (y 1) := fun τ' => by
        dsimp only [γ, tripleStage]
        rcases le_or_gt 0 (y 1) with h0 | h0
        · have hyR : (R : ℝ) ≤ y 1 := by rwa [abs_of_nonneg h0] at hy
          rw [(triplePath_right D (c (α τ').1) (hc (α τ').1) (y 1) hyR).2,
            (triplePath_right D (c a.1) (hc a.1) (y 1) hyR).2]
          rfl
        · have hyR : y 1 ≤ -(R : ℝ) := by rw [abs_of_neg h0] at hy; linarith
          rw [(triplePath_left D (c (α τ').1) (hc (α τ').1) (y 1) hyR).2,
            (triplePath_left D (c a.1) (hc a.1) (y 1) hyR).2]
          rfl
      have hσ_id : ∀ (τ' : unitInterval) (v : T.E), σs τ' y v = v := fun τ' v => by
        rw [hσs_eq τ' y v, hu_eq τ', g.transport.map_diag]; rfl
      dsimp only [diffFn, FloerCylinderInput.floerMetric, FloerStage.includeData]
      rw [hu_eq τ, hu_eq τ₀, hJ_eq τ, hJ_eq τ₀, hσ_id τ, hσ_id τ, hσ_id τ₀, hσ_id τ₀, sub_self]
    let coreSet : Set PlaneCoord := {y ∈ fundStrip | |y 1| ≤ (R : ℝ)}
    have hcore_meas : MeasurableSet coreSet :=
      measurableSet_fundStrip.inter
        (isClosed_le (EuclideanSpace.proj (1 : Fin 2)).continuous.abs continuous_const).measurableSet
    have hcore_sub : coreSet ⊆ ⋃ j : Fin c_ref.m, (c_ref.patch j).region := fun y hy =>
      c_ref.covers ⟨hy.1.1, hy.1.2.le, hy.2.trans hR_le_cut⟩
    have hint_diff : IntegrableOn diffFn fundStrip volume := hl2_τ.1.sub hl2_τ₀.1
    have hint_eq_core : ∫ y in fundStrip, diffFn y = ∫ y in coreSet, diffFn y := by
      have hsub_c : coreSet ⊆ fundStrip := fun _ h => h.1
      rw [← integral_indicator measurableSet_fundStrip, ← integral_indicator hcore_meas]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      by_cases hy : y ∈ coreSet
      · rw [indicator_of_mem hy, indicator_of_mem (hsub_c hy)]
      · rw [indicator_of_not_mem hy]
        by_cases hyf : y ∈ fundStrip
        · rw [indicator_of_mem hyf]
          have hgt : (R : ℝ) < |y 1| := not_le.1 fun hle => hy ⟨hyf, hle⟩
          exact hdiff_zero_far y hgt.le
        · rw [indicator_of_not_mem hyf]
    change |∫ y in fundStrip, diffFn y| ≤ ε / 2 * ‖x‖ * ‖z‖
    rw [hint_eq_core]
    have hξ₀_c' : ξ₀ ∈ c_ref.sourceCarrier :=
      SetLike.ext_iff.1 (sourceSpace_sub g.toTrivialization.srcRef.choice c_ref) ξ₀ |>.1
        (g.toTrivialization.srcRef.isRealization.rep_mem x ξ₀ hξ₀)
    have hζ₀_c' : ζ₀ ∈ c_ref.sourceCarrier :=
      SetLike.ext_iff.1 (sourceSpace_sub g.toTrivialization.srcRef.choice c_ref) ζ₀ |>.1
        (g.toTrivialization.srcRef.isRealization.rep_mem z ζ₀ hζ₀)
    -- Bound `|diffFn y|` on each patch `c_ref.patch j`.
    have hpatch_diff : ∀ j : Fin c_ref.m,
        IntegrableOn (fun y => |diffFn y|) (c_ref.patch j).region volume ∧
        ∫ y in (c_ref.patch j).region, |diffFn y| ≤
          η * ((c_ref.patch j).dim : ℝ) ^ 2 * c_ref.sourceNorm ξ₀ * c_ref.sourceNorm ζ₀ := by
      intro j
      let P := c_ref.patch j
      have hL2_ξ : ∀ a' : Fin P.dim, Memℒp (fun y => P.expr ξ₀ y a') 2 (volume.restrict P.region) := by
        intro a'; obtain ⟨G, hG⟩ := hξ₀_c'.2.1 P a'
        have h00 : (0, 0) ∈ chartMultiIndices X₀.k := by simp [chartMultiIndices]
        exact (hG (0, 0) h00).2.ae_eq (hG (0, 0) h00).1.symm
      have hL2_ζ : ∀ b' : Fin P.dim, Memℒp (fun y => P.expr ζ₀ y b') 2 (volume.restrict P.region) := by
        intro b'; obtain ⟨G, hG⟩ := hζ₀_c'.2.1 P b'
        have h00 : (0, 0) ∈ chartMultiIndices X₀.k := by simp [chartMultiIndices]
        exact (hG (0, 0) h00).2.ae_eq (hG (0, 0) h00).1.symm
      have hexp : ∀ y ∈ P.region, diffFn y =
          ∑ a' : Fin P.dim, ∑ b' : Fin P.dim,
            (mat j a' b' (τ, y) - mat j a' b' (τ₀, y)) * (P.expr ξ₀ y a' * P.expr ζ₀ y b') := by
        intro y hy
        let baseP : T.M := P.base
        have hsrc := P.inPatch (subset_closure hy)
        have hfrom : ∀ f : FloerAlong X₀,
            f y = ∑ a' : Fin P.dim, P.expr f y a' •
              X₀.fromCoords baseP (extChartAt T.I baseP (u₀Map y)) (P.frame.symm (Pi.single a' 1)) := by
          intro f
          have h1 : P.expr f y = ∑ a' : Fin P.dim, P.expr f y a' • (Pi.single a' (1 : ℝ) : Fin P.dim → ℝ) := by
            ext c'; simp [Finset.sum_apply, Pi.single_apply]
          have h2 : X₀.fromCoords baseP (extChartAt T.I baseP (u₀Map y)) (P.frame.symm (P.expr f y)) = f y := by
            change X₀.fromCoords baseP (extChartAt T.I baseP (u₀Map y))
              (P.frame.symm (P.frame (X₀.toCoords baseP (u₀Map y) (f y)))) = f y
            rw [P.frame.symm_apply_apply]
            exact fromCoords_toCoords X₀ baseP (by simpa [extChartAt_source] using hsrc) (f y)
          conv_lhs => rw [← h2, h1]
          simp only [map_sum, _root_.map_smul]
        have hterm : ∀ τ' : unitInterval,
            (γ (α τ').1).includeData.1.raw.floerMetric (y 1) (floerPoint (γ (α τ').1).map y)
              (σs τ' y (ξ₀ y)) (σs τ' y (ζ₀ y)) =
            ∑ a' : Fin P.dim, ∑ b' : Fin P.dim,
              mat j a' b' (τ', y) * (P.expr ξ₀ y a' * P.expr ζ₀ y b') := by
          intro τ'
          conv_lhs => rw [hfrom ξ₀, hfrom ζ₀]
          simp only [FloerCylinderInput.floerMetric, map_sum, _root_.map_smul,
            LinearMap.sum_apply, LinearMap.smul_apply,
            ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
          have hxy : ((γ (α τ').1).includeData.1.raw.floerMetric (y 1) (floerPoint (γ (α τ').1).map y)
              (σs τ' y (X₀.fromCoords baseP (extChartAt T.I baseP (u₀Map y)) (P.frame.symm (Pi.single a' 1))))
              (σs τ' y (X₀.fromCoords baseP (extChartAt T.I baseP (u₀Map y)) (P.frame.symm (Pi.single b' 1))))) =
              mat j a' b' (τ', y) := rfl
          dsimp only [FloerCylinderInput.floerMetric] at hxy
          rw [hxy]; ring
        dsimp only [diffFn]
        rw [hterm τ, hterm τ₀, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun b' _ => by ring
      have hpt : ∀ y ∈ P.region, |diffFn y| ≤
          ∑ a' : Fin P.dim, ∑ b' : Fin P.dim, η * |P.expr ξ₀ y a' * P.expr ζ₀ y b'| := by
        intro y hy
        rw [hexp y hy]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a' _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b' _ => ?_)
        rw [abs_mul]
        have hτ_mem : τ ∈ U_j j (a', b') := Set.mem_iInter.1 (Set.mem_iInter.1 hτ j) (a', b')
        exact mul_le_mul_of_nonneg_right (hbd_j j (a', b') τ hτ_mem y (subset_closure hy)).le (abs_nonneg _)
      have hint_rhs : IntegrableOn
          (fun y => ∑ a' : Fin P.dim, ∑ b' : Fin P.dim, η * |P.expr ξ₀ y a' * P.expr ζ₀ y b'|)
          P.region volume :=
        integrable_finset_sum _ fun a' _ => integrable_finset_sum _ fun b' _ =>
          (memℒp_two_integrable_mul (hL2_ξ a') (hL2_ζ b')).abs.const_mul _
      have hint_lhs : IntegrableOn (fun y => |diffFn y|) P.region volume := by
        have haesm_sum : AEStronglyMeasurable
            (fun y => ∑ a' : Fin P.dim, ∑ b' : Fin P.dim,
              (mat j a' b' (τ, y) - mat j a' b' (τ₀, y)) * (P.expr ξ₀ y a' * P.expr ζ₀ y b'))
            (volume.restrict P.region) :=
          Finset.aestronglyMeasurable_sum _ fun a' _ => Finset.aestronglyMeasurable_sum _ fun b' _ =>
            ((((hmat_cont j a' b').comp (continuousOn_const.prod continuousOn_id)
              fun _ hy => ⟨mem_univ _, subset_closure hy⟩).sub
              ((hmat_cont j a' b').comp (continuousOn_const.prod continuousOn_id)
                fun _ hy => ⟨mem_univ _, subset_closure hy⟩)).aestronglyMeasurable P.isOpen_region.measurableSet).mul
              ((hL2_ξ a').aestronglyMeasurable.mul (hL2_ζ b').aestronglyMeasurable)
        have haesm := haesm_sum.congr (ae_restrict_of_forall_mem P.isOpen_region.measurableSet fun y hy => (hexp y hy).symm)
        exact hint_rhs.mono' haesm.norm (ae_restrict_of_forall_mem P.isOpen_region.measurableSet fun y hy => by
          simpa [Real.norm_eq_abs] using hpt y hy)
      refine ⟨hint_lhs, ?_⟩
      have hint_le : ∫ y in P.region, |diffFn y| ≤
          ∑ a' : Fin P.dim, ∑ b' : Fin P.dim, η * ∫ y in P.region, |P.expr ξ₀ y a' * P.expr ζ₀ y b'| := by
        calc ∫ y in P.region, |diffFn y|
            ≤ ∫ y in P.region, ∑ a' : Fin P.dim, ∑ b' : Fin P.dim, η * |P.expr ξ₀ y a' * P.expr ζ₀ y b'| :=
              setIntegral_mono_on hint_lhs hint_rhs P.isOpen_region.measurableSet hpt
          _ = _ := by
              rw [integral_finset_sum _ fun a' _ => integrable_finset_sum _ fun b' _ =>
                (memℒp_two_integrable_mul (hL2_ξ a') (hL2_ζ b')).abs.const_mul _]
              refine Finset.sum_congr rfl fun a' _ => ?_
              rw [integral_finset_sum _ fun b' _ => (memℒp_two_integrable_mul (hL2_ξ a') (hL2_ζ b')).abs.const_mul _]
              exact Finset.sum_congr rfl fun b' _ => integral_mul_left _ _
      refine hint_le.trans ?_
      have hsnn : 0 ≤ c_ref.sourceNorm ξ₀ :=
        add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
          (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
      have hsum_bd : (∑ a' : Fin P.dim, ∑ b' : Fin P.dim,
          η * ∫ y in P.region, |P.expr ξ₀ y a' * P.expr ζ₀ y b'|) ≤
          ∑ _a' : Fin P.dim, ∑ _b' : Fin P.dim, η * (c_ref.sourceNorm ξ₀ * c_ref.sourceNorm ζ₀) := by
        refine Finset.sum_le_sum fun a' _ => Finset.sum_le_sum fun b' _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ hη_pos.le
        have hcs := integral_abs_mul_le_eLpNorm (hL2_ξ a') (hL2_ζ b')
        have h1 := (eLpNorm_le_chartSobolevNorm P.isOpen_region (hξ₀_c'.2.1 P a')).trans
          (chartSobolevNorm_le_sourceNorm c_ref j a' ξ₀)
        have h2 := (eLpNorm_le_chartSobolevNorm P.isOpen_region (hζ₀_c'.2.1 P b')).trans
          (chartSobolevNorm_le_sourceNorm c_ref j b' ζ₀)
        exact hcs.trans (mul_le_mul h1 h2 ENNReal.toReal_nonneg hsnn)
      refine hsum_bd.trans (le_of_eq ?_)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    -- Sum `hpatch_diff` over all patches `j`.
    have hint_j : ∀ j : Fin c_ref.m, IntegrableOn (fun y => |diffFn y|) (c_ref.patch j).region volume :=
      fun j => (hpatch_diff j).1
    have hint_union : IntegrableOn (fun y => |diffFn y|) (⋃ j : Fin c_ref.m, (c_ref.patch j).region) volume := by
      rw [show (⋃ j : Fin c_ref.m, (c_ref.patch j).region) = ⋃ j ∈ Finset.univ, (c_ref.patch j).region by ext; simp]
      exact integrableOn_finset_iUnion.2 fun j _ => hint_j j
    have hgen : ∀ S : Finset (Fin c_ref.m),
        ∫ y in ⋃ j ∈ S, (c_ref.patch j).region, |diffFn y| ≤
        ∑ j ∈ S, ∫ y in (c_ref.patch j).region, |diffFn y| := by
      intro S
      induction S using Finset.induction with
      | empty => simp
      | @insert j s hj ih =>
        rw [Finset.set_biUnion_insert, Finset.sum_insert hj]
        have hs_int : IntegrableOn (fun y => |diffFn y|) (⋃ j' ∈ s, (c_ref.patch j').region) volume :=
          integrableOn_finset_iUnion.2 fun j' _ => hint_j j'
        have h1' := setIntegral_union_le_nonneg (fun _ => abs_nonneg _) (hint_j j) hs_int
        linarith
    have hcore_le : |∫ y in coreSet, diffFn y| ≤
        ∑ j : Fin c_ref.m, ∫ y in (c_ref.patch j).region, |diffFn y| := by
      calc |∫ y in coreSet, diffFn y|
          ≤ ∫ y in coreSet, |diffFn y| := abs_integral_le_integral_abs
        _ ≤ ∫ y in ⋃ j : Fin c_ref.m, (c_ref.patch j).region, |diffFn y| :=
            setIntegral_mono_set hint_union (Eventually.of_forall fun _ => abs_nonneg _)
              (Eventually.of_forall hcore_sub)
        _ ≤ ∑ j : Fin c_ref.m, ∫ y in (c_ref.patch j).region, |diffFn y| := by
            simpa only [Finset.mem_univ, iUnion_true] using hgen Finset.univ
    have hsnn_z : 0 ≤ c_ref.sourceNorm ζ₀ :=
      add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
        (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
    have hmul_ref : c_ref.sourceNorm ξ₀ * c_ref.sourceNorm ζ₀ ≤
        ‖(e_ref : g.W →L[ℝ] W_ref)‖ ^ 2 * (‖x‖ * ‖z‖) := by
      have h := mul_le_mul (hcref_norm x ξ₀ hξ₀) (hcref_norm z ζ₀ hζ₀) hsnn_z
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      linarith [show ‖(e_ref : g.W →L[ℝ] W_ref)‖ * ‖x‖ * (‖(e_ref : g.W →L[ℝ] W_ref)‖ * ‖z‖) =
        ‖(e_ref : g.W →L[ℝ] W_ref)‖ ^ 2 * (‖x‖ * ‖z‖) by ring]
    calc |∫ y in coreSet, diffFn y|
        ≤ ∑ j : Fin c_ref.m, ∫ y in (c_ref.patch j).region, |diffFn y| := hcore_le
      _ ≤ ∑ j : Fin c_ref.m, η * ((c_ref.patch j).dim : ℝ) ^ 2 * c_ref.sourceNorm ξ₀ * c_ref.sourceNorm ζ₀ :=
          Finset.sum_le_sum fun j _ => (hpatch_diff j).2
      _ = η * (∑ j : Fin c_ref.m, ((c_ref.patch j).dim : ℝ) ^ 2) * (c_ref.sourceNorm ξ₀ * c_ref.sourceNorm ζ₀) := by
          simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      _ ≤ η * (∑ j : Fin c_ref.m, ((c_ref.patch j).dim : ℝ) ^ 2) *
            (‖(e_ref : g.W →L[ℝ] W_ref)‖ ^ 2 * (‖x‖ * ‖z‖)) :=
          mul_le_mul_of_nonneg_left hmul_ref (mul_nonneg hη_pos.le (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      _ ≤ η * Ntot * (‖x‖ * ‖z‖) := by
          have hle_N : (∑ j : Fin c_ref.m, ((c_ref.patch j).dim : ℝ) ^ 2) * ‖(e_ref : g.W →L[ℝ] W_ref)‖ ^ 2 ≤ Ntot := by
            dsimp only [Ntot]; linarith
          have h1 := mul_le_mul_of_nonneg_left hle_N hη_pos.le
          have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg (norm_nonneg x) (norm_nonneg z))
          linarith [show η * (∑ j : Fin c_ref.m, ((c_ref.patch j).dim : ℝ) ^ 2) *
            (‖(e_ref : g.W →L[ℝ] W_ref)‖ ^ 2 * (‖x‖ * ‖z‖)) =
            η * ((∑ j : Fin c_ref.m, ((c_ref.patch j).dim : ℝ) ^ 2) * ‖(e_ref : g.W →L[ℝ] W_ref)‖ ^ 2) *
            (‖x‖ * ‖z‖) by ring]
      _ = ε / 2 * ‖x‖ * ‖z‖ := by
          dsimp only [η]
          have hNne : Ntot ≠ 0 := hNtot_pos.ne'
          field_simp [hNne]; ring
  exact ⟨inner, hinner_cont, hinner_symm, hinner_nonneg, hinner_pos, hinner_l2⟩

end LocalInnerFamily

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleGeom

end
