import ImplicitAtlas.Specs.Full.EL.EllipticFredholm
import ImplicitAtlas.Impl.Full.EL.CylindricalElliptic.PuncturedCoreRegression

/-!
# Regression: target elements of norm zero vanish on the punctured domains

The finite dimensional terms (`IsFiniteTermImage`) are prescribed only on the punctured chart
targets and on the end strips.  Here we check that this is exactly what the weighted and ordinary
targets see: an element of `tgtSections` (resp. `ordinaryTgtSections`) of norm zero vanishes almost
everywhere on every `puncturedTarget a` and on the end domains.  The core part is transported from
the punctured cores to the punctured chart targets through the punctured overlaps; the values on
the excised discs are not constrained.
-/

noncomputable section
namespace ImplicitAtlas.Impl.Full.EL.PuncturedTargetRegression

open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.PuncturedCoreRegression MeasureTheory Filter
open scoped ENNReal NNReal Topology

/-! ### 1. A function of chart norm zero vanishes -/

theorem ae_zero_of_chartSobolevNorm_eq_zero {U : Set PlaneCoord} {k : ℕ} {f : PlaneCoord → ℝ}
    (hk : 1 ≤ k) (hf : IsChartSobolev U k 2 f) (h : chartSobolevNorm U k 2 f = 0) :
    f =ᵐ[volume.restrict U] 0 := by
  obtain ⟨G, hG⟩ := hf
  have h00 : ((0, 0) : ℕ × ℕ) ∈ chartMultiIndices k := by
    simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  have h10 : ((1, 0) : ℕ × ℕ) ∈ chartMultiIndices k := by
    simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  have hfm : AEStronglyMeasurable f (volume.restrict U) := by
    have h1 : chartWeakDerivWord U [planeDir 0] f (G (1, 0)) := (hG (1, 0) h10).1
    obtain ⟨g, h2, h3⟩ := h1
    exact h3.1.aestronglyMeasurable.congr (h2 : f =ᵐ[volume.restrict U] g).symm
  have hfin : chartJetNormPow U k 2 G ≠ ⊤ := by
    refine (ENNReal.sum_lt_top.2 fun ab hab => ?_).ne
    exact lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top two_ne_zero ENNReal.two_ne_top
      (hG ab hab).2.2
  have hpow : chartSobolevNormPow U k 2 f ≠ ⊤ :=
    (lt_of_le_of_lt (iInf₂_le G hG) hfin.lt_top).ne
  have hzero : chartSobolevNormPow U k 2 f = 0 := by
    have he : chartSobolevENorm U k 2 f ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by positivity) hpow
    have h0 : chartSobolevENorm U k 2 f = 0 :=
      ((ENNReal.toReal_eq_zero_iff _).1 h).resolve_right he
    rcases ENNReal.rpow_eq_zero_iff.1 h0 with ⟨h0, -⟩ | ⟨h0, -⟩
    · exact h0
    · exact absurd h0 hpow
  have hle : ∫⁻ x in U, (‖f x‖₊ : ℝ≥0∞) ^ (2 : ℝ≥0∞).toReal ≤ chartSobolevNormPow U k 2 f := by
    refine le_iInf₂ fun G' hG' => ?_
    have h1 : f =ᵐ[volume.restrict U] G' (0, 0) := (hG' _ h00).1
    calc ∫⁻ x in U, (‖f x‖₊ : ℝ≥0∞) ^ (2 : ℝ≥0∞).toReal
        = ∫⁻ x in U, (‖G' (0, 0) x‖₊ : ℝ≥0∞) ^ (2 : ℝ≥0∞).toReal :=
          lintegral_congr_ae (h1.mono fun x hx => by simp only [hx])
      _ ≤ chartJetNormPow U k 2 G' := Finset.single_le_sum
          (f := fun ab => ∫⁻ x in U, (‖G' ab x‖₊ : ℝ≥0∞) ^ (2 : ℝ≥0∞).toReal)
          (fun _ _ => zero_le _) h00
  rw [hzero, nonpos_iff_eq_zero] at hle
  have hm : AEMeasurable (fun x => (‖f x‖₊ : ℝ≥0∞) ^ (2 : ℝ≥0∞).toReal) (volume.restrict U) :=
    (hfm.aemeasurable.nnnorm.coe_nnreal_ennreal).pow_const _
  refine ((lintegral_eq_zero_iff' hm).1 hle).mono fun x hx => ?_
  simpa [ENNReal.rpow_eq_zero_iff] using hx

/-! ### 2. A periodic function of end norm zero vanishes -/

theorem strip_add_dir_zero (r : CylinderRegion) (y : PlaneCoord) (c : ℝ) :
    y + c • planeDir 0 ∈ r.strip ↔ y ∈ r.strip := by
  have h : (y + c • planeDir 0) 1 = y 1 := by simp [planeDir]
  cases r <;> simp only [CylinderRegion.strip, Set.mem_setOf_eq, h]

theorem ae_strip_translate {r : CylinderRegion} {P : PlaneCoord → Prop}
    (h : ∀ᵐ y ∂(volume.restrict r.strip), P y) (c : ℝ) :
    ∀ᵐ y ∂(volume.restrict r.strip), P (y + c • planeDir 0) := by
  have hmp := (measurePreserving_add_right volume (c • planeDir 0)).restrict_preimage
    r.isOpen_strip.measurableSet
  have hpre : (fun y : PlaneCoord => y + c • planeDir 0) ⁻¹' r.strip = r.strip := by
    ext y
    exact strip_add_dir_zero r y c
  rw [hpre] at hmp
  exact hmp.quasiMeasurePreserving.ae h

theorem ae_periodic_int {r : CylinderRegion} {f : PlaneCoord → ℝ} (hper : IsEndPeriodic r f)
    (n : ℤ) : ∀ᵐ y ∂(volume.restrict r.strip), f (y + (n : ℝ) • planeDir 0) = f y := by
  induction n using Int.induction_on with
  | hz => simp
  | hp n ih =>
    filter_upwards [ih, ae_strip_translate hper ((n : ℤ) : ℝ)] with y h1 h2
    have e : y + (((n : ℤ) + 1 : ℤ) : ℝ) • planeDir 0 =
        y + ((n : ℤ) : ℝ) • planeDir 0 + planeDir 0 := by
      rw [Int.cast_add, Int.cast_one, add_smul, one_smul, add_assoc]
    rw [e, h2, h1]
  | hn n ih =>
    filter_upwards [ih, ae_strip_translate hper ((-(n : ℤ) - 1 : ℤ) : ℝ)] with y h1 h2
    have e : y + ((-(n : ℤ) - 1 : ℤ) : ℝ) • planeDir 0 + planeDir 0 =
        y + ((-(n : ℤ) : ℤ) : ℝ) • planeDir 0 := by
      rw [Int.cast_sub, Int.cast_one, sub_smul, one_smul, add_assoc, sub_add_cancel]
    rw [e] at h2
    rw [← h2, h1]

theorem ae_strip_of_ae_period {r : CylinderRegion} {f : PlaneCoord → ℝ}
    (hper : IsEndPeriodic r f)
    (h : ∀ᵐ y ∂(volume.restrict (r.period ∩ r.strip)), f y = 0) :
    ∀ᵐ y ∂(volume.restrict r.strip), f y = 0 := by
  have h0 : ∀ᵐ z ∂(volume.restrict r.strip), 0 ≤ z 0 → z 0 < 1 → f z = 0 := by
    rw [ae_restrict_iff' r.isOpen_strip.measurableSet]
    refine (ae_imp_of_ae_restrict h).mono fun z hz hs hz0 hz1 => hz ⟨?_, hs⟩
    cases r with
    | positive a => exact ⟨hz0, hz1, le_of_lt hs⟩
    | negative b => exact ⟨hz0, hz1, le_of_lt hs⟩
    | finite a b => exact ⟨hz0, hz1, le_of_lt hs.1, le_of_lt hs.2⟩
  have hall : ∀ᵐ y ∂(volume.restrict r.strip), ∀ n : ℤ,
      f (y + (n : ℝ) • planeDir 0) = f y ∧
      (0 ≤ (y + (n : ℝ) • planeDir 0) 0 → (y + (n : ℝ) • planeDir 0) 0 < 1 →
        f (y + (n : ℝ) • planeDir 0) = 0) :=
    ae_all_iff.2 fun n => (ae_periodic_int hper n).and (ae_strip_translate h0 (n : ℝ))
  refine hall.mono fun y hy => ?_
  obtain ⟨h1, h2⟩ := hy (-⌊y 0⌋)
  have e : (y + ((-⌊y 0⌋ : ℤ) : ℝ) • planeDir 0) 0 = y 0 - ⌊y 0⌋ := by
    simp [planeDir, sub_eq_add_neg]
  rw [← h1]
  refine h2 ?_ ?_
  · rw [e]
    exact Int.fract_nonneg _
  · rw [e]
    exact Int.fract_lt_one _

theorem ae_zero_of_endSobolevNorm_eq_zero {r : CylinderRegion} {k : ℕ} {f : PlaneCoord → ℝ}
    (hk : 1 ≤ k) (hf : IsEndSobolev r k f) (h : endSobolevNorm r k f = 0) :
    f =ᵐ[volume.restrict r.strip] 0 := by
  obtain ⟨hper, G, hG⟩ := hf
  have h00 : ((0, 0) : ℕ × ℕ) ∈ chartMultiIndices k := by
    simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  have h10 : ((1, 0) : ℕ × ℕ) ∈ chartMultiIndices k := by
    simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  have hfm : AEStronglyMeasurable f (volume.restrict r.strip) := by
    have h1 : chartWeakDerivWord r.strip [planeDir 0] f (G (1, 0)) := (hG (1, 0) h10).1
    obtain ⟨g, h2, h3⟩ := h1
    exact h3.1.aestronglyMeasurable.congr (h2 : f =ᵐ[volume.restrict r.strip] g).symm
  have hfin : endJetNormPow r k G ≠ ⊤ := (ENNReal.sum_lt_top.2 fun ab hab => (hG ab hab).2).ne
  set N := ⨅ (G : ℕ × ℕ → PlaneCoord → ℝ) (_ : HasEndWeakJet r k f G), endJetNormPow r k G
    with hN
  have hNtop : N ≠ ⊤ := (lt_of_le_of_lt (iInf₂_le G hG) hfin.lt_top).ne
  have hN0 : N = 0 := by
    have he : N ^ (1 / 2 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hNtop
    have h0 : N ^ (1 / 2 : ℝ) = 0 := ((ENNReal.toReal_eq_zero_iff _).1 h).resolve_right he
    rcases ENNReal.rpow_eq_zero_iff.1 h0 with ⟨h0, -⟩ | ⟨h0, -⟩
    · exact h0
    · exact absurd h0 hNtop
  have hle : ∫⁻ x in r.period ∩ r.strip, (‖f x‖₊ : ℝ≥0∞) ^ (2 : ℝ) ≤ N := by
    refine le_iInf₂ fun G' hG' => ?_
    have h1 : f =ᵐ[volume.restrict r.strip] G' (0, 0) := (hG' _ h00).1
    have h2 : f =ᵐ[volume.restrict (r.period ∩ r.strip)] G' (0, 0) :=
      ae_restrict_of_ae_restrict_of_subset Set.inter_subset_right h1
    calc ∫⁻ x in r.period ∩ r.strip, (‖f x‖₊ : ℝ≥0∞) ^ (2 : ℝ)
        = ∫⁻ x in r.period ∩ r.strip, (‖G' (0, 0) x‖₊ : ℝ≥0∞) ^ (2 : ℝ) :=
          lintegral_congr_ae (h2.mono fun x hx => by simp only [hx])
      _ ≤ ∫⁻ x in r.period, (‖G' (0, 0) x‖₊ : ℝ≥0∞) ^ (2 : ℝ) :=
          lintegral_mono_set Set.inter_subset_left
      _ ≤ endJetNormPow r k G' := Finset.single_le_sum
          (f := fun ab => ∫⁻ x in r.period, (‖G' ab x‖₊ : ℝ≥0∞) ^ (2 : ℝ))
          (fun _ _ => zero_le _) h00
  rw [hN0, nonpos_iff_eq_zero] at hle
  have hfm' : AEStronglyMeasurable f (volume.restrict (r.period ∩ r.strip)) :=
    hfm.mono_measure (Measure.restrict_mono Set.inter_subset_right le_rfl)
  have hm : AEMeasurable (fun x => (‖f x‖₊ : ℝ≥0∞) ^ (2 : ℝ))
      (volume.restrict (r.period ∩ r.strip)) :=
    (hfm'.aemeasurable.nnnorm.coe_nnreal_ennreal).pow_const _
  have hper0 : ∀ᵐ y ∂(volume.restrict (r.period ∩ r.strip)), f y = 0 := by
    refine ((lintegral_eq_zero_iff' hm).1 hle).mono fun x hx => ?_
    simpa [ENNReal.rpow_eq_zero_iff] using hx
  exact ae_strip_of_ae_period hper hper0

/-! ### 3. Vector valued forms -/

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem ae_zero_of_chartSobolevNormVec_eq_zero {U : Set PlaneCoord} {k : ℕ}
    {f : PlaneCoord → ι → ℝ} (hk : 1 ≤ k) (hf : IsChartSobolevVec U k 2 f)
    (h : chartSobolevNormVec U k 2 f = 0) : f =ᵐ[volume.restrict U] 0 := by
  have hi : ∀ i, chartSobolevNorm U k 2 (fun x => f x i) = 0 := fun i =>
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => ENNReal.toReal_nonneg).1 h i (Finset.mem_univ i)
  have := ae_all_iff.2 fun i => ae_zero_of_chartSobolevNorm_eq_zero hk (hf i) (hi i)
  exact this.mono fun x hx => funext hx

theorem ae_zero_of_endSobolevNormVec_eq_zero {r : CylinderRegion} {k : ℕ}
    {f : PlaneCoord → ι → ℝ} (hk : 1 ≤ k) (hf : IsEndSobolevVec r k f)
    (h : endSobolevNormVec r k f = 0) : f =ᵐ[volume.restrict r.strip] 0 := by
  have hi : ∀ i, endSobolevNorm r k (fun x => f x i) = 0 := fun i =>
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => ENNReal.toReal_nonneg).1 h i (Finset.mem_univ i)
  have := ae_all_iff.2 fun i => ae_zero_of_endSobolevNorm_eq_zero hk (hf i) (hi i)
  exact this.mono fun x hx => funext hx

theorem chartSobolevNormVec_nonneg' (U : Set PlaneCoord) (k : ℕ) (f : PlaneCoord → ι → ℝ) :
    0 ≤ chartSobolevNormVec U k 2 f :=
  Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg

theorem endSobolevNormVec_nonneg' (r : CylinderRegion) (k : ℕ) (f : PlaneCoord → ι → ℝ) :
    0 ≤ endSobolevNormVec r k f :=
  Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg

theorem ae_zero_of_exp_smul {μ : Measure PlaneCoord} {w : PlaneCoord → ℝ}
    {g : PlaneCoord → ι → ℝ} (h : (fun y => Real.exp (w y) • g y) =ᵐ[μ] 0) : g =ᵐ[μ] 0 :=
  h.mono fun y hy => (smul_eq_zero.1 (show Real.exp (w y) • g y = 0 from hy)).resolve_left
    (Real.exp_ne_zero _)

/-! ### 4. Transport from the punctured cores to the punctured chart targets -/

variable {D : CylindricalEllipticData ι} {k : ℕ} {δb δm : ℝ}

theorem ae_zero_puncturedTarget (hD : D.Admissible k δb δm) (T : BundleCocycle D.S ι)
    {s : SectionFamily D.A ι} (hc : D.IsPuncturedCompatible T s)
    (h : ∀ b, s b =ᵐ[volume.restrict (D.puncturedCore b)] 0) (a : D.A) :
    s a =ᵐ[volume.restrict (D.puncturedTarget a)] 0 := by
  have hN : ∀ b, volume {z | z ∈ D.puncturedCore b ∩ D.puncturedOverlap b a ∧
      s a (D.S.change b a z) ≠ 0} = 0 := by
    intro b
    have hW : MeasurableSet (D.puncturedCore b ∩ D.puncturedOverlap b a) :=
      ((hD.isOpen_puncturedCore b).inter (hD.isOpen_puncturedOverlap b a)).measurableSet
    have h1 : ∀ᵐ z ∂(volume.restrict (D.puncturedCore b ∩ D.puncturedOverlap b a)),
        s a (D.S.change b a z) = 0 := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left (h b),
        ae_restrict_of_ae_restrict_of_subset Set.inter_subset_right (hc b a)] with z hz hz'
      change s a (D.S.chart a ((D.S.chart b).symm z)) = 0
      rw [hz', show s b z = 0 from hz, Matrix.mulVec_zero]
    rw [ae_restrict_iff' hW, ae_iff] at h1
    refine measure_mono_null (fun z hz => ?_) h1
    exact fun hh => hz.2 (hh hz.1)
  have himg : ∀ b, volume (D.S.change b a '' {z | z ∈ D.puncturedCore b ∩ D.puncturedOverlap b a ∧
      s a (D.S.change b a z) ≠ 0}) = 0 := by
    intro b
    refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume ?_ (hN b)
    exact ((hD.smoothAtlas 1 b a).differentiableOn (by norm_num)).mono fun z hz => hz.1.2.1
  rw [Filter.EventuallyEq, ae_restrict_iff' (hD.isOpen_puncturedTarget a).measurableSet, ae_iff]
  refine measure_mono_null (fun y hy => ?_) (measure_iUnion_null himg)
  rw [Set.mem_setOf_eq, Classical.not_imp] at hy
  obtain ⟨hy, hne⟩ := hy
  obtain ⟨b, hxb, hzb⟩ := D.puncturedCore_cover (x := (D.S.chart a).symm y) hy.2
  have hxa : (D.S.chart a).symm y ∈ (D.S.chart a).source := (D.S.chart a).map_target hy.1
  have hback : (D.S.chart b).symm (D.S.chart b ((D.S.chart a).symm y)) =
      (D.S.chart a).symm y := (D.S.chart b).left_inv hxb
  have hchange : D.S.change b a (D.S.chart b ((D.S.chart a).symm y)) = y := by
    change D.S.chart a ((D.S.chart b).symm (D.S.chart b ((D.S.chart a).symm y))) = y
    rw [hback, (D.S.chart a).right_inv hy.1]
  refine Set.mem_iUnion.2 ⟨b, D.S.chart b ((D.S.chart a).symm y), ⟨⟨hzb, ?_⟩, ?_⟩, hchange⟩
  · refine ⟨?_, hzb.2⟩
    rw [ChartSystem.overlap, PartialEquiv.trans_source]
    refine ⟨(D.S.chart b).map_source hxb, ?_⟩
    rw [Set.mem_preimage, hback]
    exact hxa
  · rw [hchange]
    exact hne

/-! ### 5. The weighted and ordinary targets -/

theorem one_le_pred_order (hD : D.Admissible k δb δm) : 1 ≤ k - 1 := by
  have h : 6 ≤ k := hD.order
  omega

theorem puncturedSobolevNorm_nonneg' (m : ℕ) (s : SectionFamily D.A ι) :
    0 ≤ D.puncturedSobolevNorm m 2 s :=
  Finset.sum_nonneg fun _ _ => chartSobolevNormVec_nonneg' _ _ _

theorem ae_zero_of_puncturedSobolevNorm_eq_zero (hD : D.Admissible k δb δm)
    (T : BundleCocycle D.S ι) {s : SectionFamily D.A ι}
    (hs : D.IsPuncturedSobolevSection T (k - 1) 2 s)
    (h : D.puncturedSobolevNorm (k - 1) 2 s = 0) (a : D.A) :
    s a =ᵐ[volume.restrict (D.puncturedTarget a)] 0 := by
  refine ae_zero_puncturedTarget hD T hs.1 (fun b => ?_) a
  refine ae_zero_of_chartSobolevNormVec_eq_zero (one_le_pred_order hD) (hs.2 b) ?_
  exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => chartSobolevNormVec_nonneg' _ _ _).1 h b
    (Finset.mem_univ b)

/-- A weighted target element of norm zero vanishes on every punctured chart target and on every
end strip. -/
theorem tgtSections_ae_zero_of_tgtNorm_eq_zero (hD : D.Admissible k δb δm) {η : TgtTuple D}
    (hη : η ∈ tgtSections D k δb δm) (h0 : tgtNorm D k δb δm η = 0) :
    (∀ a, η.1 a =ᵐ[volume.restrict (D.puncturedTarget a)] 0) ∧
      ∀ e, η.2 e =ᵐ[volume.restrict (D.endData e).region.strip] 0 := by
  have h := (add_eq_zero_iff_of_nonneg (puncturedSobolevNorm_nonneg' _ _)
    (Finset.sum_nonneg fun e _ => endSobolevNormVec_nonneg' _ _ _)).1 h0
  refine ⟨ae_zero_of_puncturedSobolevNorm_eq_zero hD D.tgt hη.1 h.1, fun e => ?_⟩
  refine ae_zero_of_exp_smul (w := fun y => D.endWeight δb δm e * (D.endData e).region.distance y)
    ?_
  refine ae_zero_of_endSobolevNormVec_eq_zero (one_le_pred_order hD) (hη.2.1 e) ?_
  exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => endSobolevNormVec_nonneg' _ _ _).1 h.2 e
    (Finset.mem_univ e)

/-- An ordinary target element of norm zero vanishes on every punctured chart target and on every
end domain (the disc filling a bubble end, the strip of a main end). -/
theorem ordinaryTgtSections_ae_zero_of_ordinaryTgtNorm_eq_zero (hD : D.Admissible k δb δm)
    {η : OrdinaryTuple D} (hη : η ∈ ordinaryTgtSections D k δb δm)
    (h0 : ordinaryTgtNorm D k δb δm η = 0) :
    (∀ a, η.1 a =ᵐ[volume.restrict (D.puncturedTarget a)] 0) ∧
      ∀ e, match ordinaryEndModel D δb δm e with
        | none => η.2 e =ᵐ[volume.restrict bubbleDisc] 0
        | some _ => η.2 e =ᵐ[volume.restrict (D.endData e).region.strip] 0 := by
  have hnn : ∀ e : D.E, 0 ≤ (match ordinaryEndModel D δb δm e with
      | none => chartSobolevNormVec bubbleDisc (k - 1) 2 (η.2 e)
      | some δ => endSobolevNormVec (D.endData e).region (k - 1)
          (fun y => Real.exp (δ * (D.endData e).region.distance y) • η.2 e y)) := by
    intro e
    cases ordinaryEndModel D δb δm e with
    | none => exact chartSobolevNormVec_nonneg' _ _ _
    | some δ => exact endSobolevNormVec_nonneg' _ _ _
  have h := (add_eq_zero_iff_of_nonneg (puncturedSobolevNorm_nonneg' _ _)
    (Finset.sum_nonneg fun e _ => hnn e)).1 h0
  refine ⟨ae_zero_of_puncturedSobolevNorm_eq_zero hD D.tgt hη.1 h.1, fun e => ?_⟩
  have ht := (Finset.sum_eq_zero_iff_of_nonneg fun e _ => hnn e).1 h.2 e (Finset.mem_univ e)
  have hs := hη.2.1 e
  revert ht hs
  cases ordinaryEndModel D δb δm e with
  | none =>
    intro ht hs
    exact ae_zero_of_chartSobolevNormVec_eq_zero (one_le_pred_order hD) hs ht
  | some δ =>
    intro ht hs
    refine ae_zero_of_exp_smul (w := fun y => δ * (D.endData e).region.distance y) ?_
    exact ae_zero_of_endSobolevNormVec_eq_zero (one_le_pred_order hD) hs ht

/-- Through the vertical map of a comparison realization, an ordinary target element of norm zero
also vanishes on the strips of the bubble ends. -/
theorem incTgtRep_ae_zero_of_ordinaryTgtNorm_eq_zero (hD : D.Admissible k δb δm)
    (R : ComparisonRealization D k δb δm) {η : OrdinaryTuple D}
    (hη : η ∈ ordinaryTgtSections D k δb δm) (h0 : ordinaryTgtNorm D k δb δm η = 0) :
    (∀ a, (incTgtRep D η).1 a =ᵐ[volume.restrict (D.puncturedTarget a)] 0) ∧
      ∀ e, (incTgtRep D η).2 e =ᵐ[volume.restrict (D.endData e).region.strip] 0 := by
  obtain ⟨x, hx⟩ := R.classTOrd.surj η hη
  have hx0 : x = 0 := by
    rw [← norm_eq_zero, R.classTOrd.norm_rep x η hx, h0]
  subst hx0
  have hW : R.relTW 0 (incTgtRep D η) := by
    simpa only [map_zero] using R.incT_rep 0 η hx
  refine tgtSections_ae_zero_of_tgtNorm_eq_zero hD (R.classTW.rep_mem _ _ hW) ?_
  rw [← R.classTW.norm_rep _ _ hW, norm_zero]

end ImplicitAtlas.Impl.Full.EL.PuncturedTargetRegression
end
