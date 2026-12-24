import Mathlib
import ImplicitAtlas.Specs.Full.EL.WeakDerivatives
import ImplicitAtlas.Impl.Full.EL.SobolevChartEmbedding.RieszKernel

/-!
# Mollification on two-dimensional charts

Friedrichs mollification of functions on a chart domain `U` (Evans, Appendix C.4–C.5;
Gilbarg–Trudinger §7.2–7.3): convergence in `L^p(U)`, commutation with weak derivatives, and
uniform approximation in `C^ℓ` on relatively compact subsets.

The function being mollified is first cut off to the compact set `goodSet U ε ⊆ U`.  Without
this cut-off the convolution of a function which is only locally integrable on `U` need not be
continuous near `∂U`; with it the mollification is smooth on the whole plane.
-/

noncomputable section
namespace ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.Mollifier

open MeasureTheory Filter Metric Set
open scoped ENNReal NNReal Topology Convolution Manifold
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel (chartWordDeriv)

/-! ### The kernel -/

theorem exists_planeMollifier : ∃ ρ : PlaneCoord → ℝ, (∀ m : ℕ, ContDiff ℝ m ρ) ∧
    HasCompactSupport ρ ∧ (∀ x, 0 ≤ ρ x) ∧ ∫ x, ρ x ∂volume = 1 := by
  let φ : ContDiffBump (0 : PlaneCoord) := ⟨1, 2, one_pos, one_lt_two⟩
  exact ⟨φ.normed volume, fun m => φ.contDiff_normed, φ.hasCompactSupport_normed,
    φ.nonneg_normed, φ.integral_normed⟩

/-- A fixed smooth, nonnegative, compactly supported function of integral one. -/
def planeMollifier : PlaneCoord → ℝ := Classical.choose exists_planeMollifier

theorem planeMollifier_contDiff (m : ℕ) : ContDiff ℝ m planeMollifier :=
  (Classical.choose_spec exists_planeMollifier).1 m

theorem planeMollifier_compactSupport : HasCompactSupport planeMollifier :=
  (Classical.choose_spec exists_planeMollifier).2.1

theorem planeMollifier_nonneg (x : PlaneCoord) : 0 ≤ planeMollifier x :=
  (Classical.choose_spec exists_planeMollifier).2.2.1 x

theorem planeMollifier_integral : ∫ x, planeMollifier x ∂volume = 1 :=
  (Classical.choose_spec exists_planeMollifier).2.2.2

theorem exists_molRadius : ∃ R : ℝ, 0 < R ∧ tsupport planeMollifier ⊆ closedBall 0 R := by
  obtain ⟨r, hr⟩ := planeMollifier_compactSupport.isCompact.isBounded.subset_closedBall 0
  exact ⟨max r 1, lt_of_lt_of_le one_pos (le_max_right _ _),
    hr.trans (closedBall_subset_closedBall (le_max_left _ _))⟩

/-- A radius containing the support of `planeMollifier`. -/
def molRadius : ℝ := Classical.choose exists_molRadius

theorem molRadius_pos : 0 < molRadius := (Classical.choose_spec exists_molRadius).1

/-- The rescaled kernel `ρ_ε`. -/
def mollKer (ε : ℝ) (x : PlaneCoord) : ℝ := ε⁻¹ ^ 2 * planeMollifier (ε⁻¹ • x)

theorem mollKer_nonneg (ε : ℝ) (x : PlaneCoord) : 0 ≤ mollKer ε x :=
  mul_nonneg (sq_nonneg _) (planeMollifier_nonneg _)

theorem mollKer_contDiff (ε : ℝ) (m : ℕ) : ContDiff ℝ m (mollKer ε) :=
  contDiff_const.mul ((planeMollifier_contDiff m).comp (contDiff_const_smul ε⁻¹))

theorem mollKer_continuous (ε : ℝ) : Continuous (mollKer ε) :=
  (mollKer_contDiff ε 0).continuous

theorem mollKer_eq_zero {ε : ℝ} (hε : 0 < ε) {z : PlaneCoord} (hz : ε * molRadius < ‖z‖) :
    z ∉ tsupport (mollKer ε) := by
  have h : tsupport (mollKer ε) ⊆ closedBall 0 (ε * molRadius) := by
    refine closure_minimal (fun x hx => ?_) isClosed_ball
    have h1 : ε⁻¹ • x ∈ tsupport planeMollifier :=
      subset_tsupport _ (fun h0 => hx (by simp [mollKer, h0]))
    have h2 := (Classical.choose_spec exists_molRadius).2 h1
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hε.le] at h2
    rw [mem_closedBall_zero_iff]
    rwa [inv_mul_le_iff₀ hε] at h2
  intro hc
  have := h hc
  rw [mem_closedBall_zero_iff] at this
  exact absurd this (not_le.2 hz)

theorem mollKer_compactSupport {ε : ℝ} (hε : 0 < ε) : HasCompactSupport (mollKer ε) :=
  (planeMollifier_compactSupport.comp_smul (inv_ne_zero hε.ne')).mul_left

theorem mollKer_integrable {ε : ℝ} (hε : 0 < ε) : Integrable (mollKer ε) volume :=
  (mollKer_continuous ε).integrable_of_hasCompactSupport (mollKer_compactSupport hε)

theorem mollKer_integral {ε : ℝ} (hε : 0 < ε) : ∫ x, mollKer ε x ∂volume = 1 := by
  have h := MeasureTheory.Measure.integral_comp_inv_smul_of_nonneg (volume : Measure PlaneCoord)
    planeMollifier hε.le
  rw [planeMollifier_integral, finrank_euclideanSpace_fin, smul_eq_mul, mul_one] at h
  simp only [mollKer]
  rw [integral_mul_left, h]
  field_simp

theorem mollKer_integral_sub {ε : ℝ} (hε : 0 < ε) (x : PlaneCoord) :
    ∫ t, mollKer ε (x - t) ∂volume = 1 := by
  rw [integral_sub_left_eq_self (mollKer ε) volume x, mollKer_integral hε]

theorem mollKer_lintegral_sub {ε : ℝ} (hε : 0 < ε) (x : PlaneCoord) :
    ∫⁻ t, ENNReal.ofReal (mollKer ε (x - t)) ∂volume = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal ((mollKer_integrable hε).comp_sub_left x)
    (Eventually.of_forall fun t => mollKer_nonneg _ _), mollKer_integral_sub hε,
    ENNReal.ofReal_one]

theorem mollKer_lintegral_sub' {ε : ℝ} (hε : 0 < ε) (t : PlaneCoord) :
    ∫⁻ x, ENNReal.ofReal (mollKer ε (x - t)) ∂volume = 1 := by
  rw [lintegral_sub_right_eq_self (fun x => ENNReal.ofReal (mollKer ε x)) t]
  rw [← ofReal_integral_eq_lintegral_ofReal (mollKer_integrable hε)
    (Eventually.of_forall fun x => mollKer_nonneg _ _), mollKer_integral hε, ENNReal.ofReal_one]

/-! ### The cut-off set and the mollification -/

/-- The compact part of `U` at distance at least `ε` from its complement and of norm at most
`ε⁻¹`. -/
def goodSet (U : Set PlaneCoord) (ε : ℝ) : Set PlaneCoord :=
  {y | ‖y‖ ≤ ε⁻¹ ∧ ∀ z ∉ U, ε ≤ dist y z}

theorem isClosed_goodSet (U : Set PlaneCoord) (ε : ℝ) : IsClosed (goodSet U ε) := by
  have h : goodSet U ε = {y | ‖y‖ ≤ ε⁻¹} ∩ ⋂ z ∈ Uᶜ, {y | ε ≤ dist y z} := by
    ext y
    simp [goodSet]
  rw [h]
  exact (isClosed_le continuous_norm continuous_const).inter
    (isClosed_biInter fun z _ => isClosed_le continuous_const (continuous_id.dist continuous_const))

theorem isCompact_goodSet (U : Set PlaneCoord) (ε : ℝ) : IsCompact (goodSet U ε) :=
  (isCompact_closedBall (0 : PlaneCoord) ε⁻¹).of_isClosed_subset (isClosed_goodSet U ε)
    fun y hy => by simpa using hy.1

theorem goodSet_subset {U : Set PlaneCoord} {ε : ℝ} (hε : 0 < ε) : goodSet U ε ⊆ U := by
  intro y hy
  by_contra h
  have := hy.2 y h
  rw [dist_self] at this
  exact absurd hε (not_lt.2 this)

/-- Mollification of `g`, cut off to `goodSet U ε`. -/
def mollify (U : Set PlaneCoord) (ε : ℝ) (g : PlaneCoord → ℝ) : PlaneCoord → ℝ :=
  fun x => ∫ y in goodSet U ε, g y * mollKer ε (x - y) ∂volume

theorem mollify_eq_conv (U : Set PlaneCoord) (ε : ℝ) (g : PlaneCoord → ℝ) :
    mollify U ε g = ((goodSet U ε).indicator g ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
      mollKer ε) := by
  funext x
  rw [convolution_def, mollify, ← integral_indicator (isClosed_goodSet U ε).measurableSet]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ goodSet U ε
  · simp [hy]
  · simp [hy]

theorem integrable_good {U : Set PlaneCoord} {ε : ℝ} (hε : 0 < ε) {g : PlaneCoord → ℝ}
    (hg : LocallyIntegrableOn g U volume) : Integrable ((goodSet U ε).indicator g) volume :=
  (hg.integrableOn_compact_subset (goodSet_subset hε)
    (isCompact_goodSet U ε)).integrable_indicator (isClosed_goodSet U ε).measurableSet

theorem mollify_contDiff (U : Set PlaneCoord) (_hU : IsOpen U) (ε : ℝ) (hε : 0 < ε)
    (g : PlaneCoord → ℝ) (hg : LocallyIntegrableOn g U volume) (m : ℕ) :
    ContDiff ℝ m (mollify U ε g) := by
  rw [mollify_eq_conv]
  exact (mollKer_compactSupport hε).contDiff_convolution_right (n := (m : ℕ∞)) _
    (integrable_good hε hg).locallyIntegrable (mollKer_contDiff ε m)

/-! ### The `L^p` contraction -/

/-- Jensen's inequality for the probability density `ρ_ε(x - ·)`. -/
theorem jensen_kernel {ε : ℝ} (hε : 0 < ε) (x : PlaneCoord) {h : PlaneCoord → ℝ}
    (hh : AEStronglyMeasurable h volume) {q : ℝ} (hq : 1 ≤ q) :
    (∫⁻ t, ‖h t‖ₑ * ENNReal.ofReal (mollKer ε (x - t)) ∂volume) ^ q ≤
      ∫⁻ t, ‖h t‖ₑ ^ q * ENNReal.ofReal (mollKer ε (x - t)) ∂volume := by
  set k : PlaneCoord → ℝ≥0∞ := fun t => ENNReal.ofReal (mollKer ε (x - t)) with hk
  have hkm : Measurable k :=
    ((mollKer_continuous ε).comp (continuous_const.sub continuous_id)).measurable.ennreal_ofReal
  set ν := (volume : Measure PlaneCoord).withDensity k with hν
  have : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    rw [hν, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    exact mollKer_lintegral_sub hε x
  have hhν : AEStronglyMeasurable h ν := hh.mono_ac (withDensity_absolutelyContinuous _ _)
  have key := eLpNorm'_le_eLpNorm'_of_exponent_le (μ := ν) one_pos hq hhν
  have e : ∀ (f : PlaneCoord → ℝ≥0∞), AEMeasurable f volume →
      ∫⁻ t, f t ∂ν = ∫⁻ t, f t * k t ∂volume := by
    intro f hf
    rw [hν, lintegral_withDensity_eq_lintegral_mul₀ hkm.aemeasurable hf]
    exact lintegral_congr fun t => mul_comm _ _
  have hn : AEMeasurable (fun t => ‖h t‖ₑ) volume := hh.ennnorm
  rw [eLpNorm', eLpNorm'] at key
  simp only [ENNReal.rpow_one, div_one] at key
  rw [e _ hn, e _ (hn.pow_const q)] at key
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  have := ENNReal.rpow_le_rpow key hq0.le
  rwa [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hq0.ne', ENNReal.rpow_one] at this

theorem nnnorm_conv_le {ε : ℝ} (x : PlaneCoord) (h : PlaneCoord → ℝ) :
    ‖(h ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] mollKer ε) x‖ₑ ≤
      ∫⁻ t, ‖h t‖ₑ * ENNReal.ofReal (mollKer ε (x - t)) ∂volume := by
  rw [convolution_def]
  refine (ennnorm_integral_le_lintegral_ennnorm _).trans (le_of_eq (lintegral_congr fun t => ?_))
  rw [ContinuousLinearMap.mul_apply']
  show ((‖h t * mollKer ε (x - t)‖₊ : ℝ≥0∞)) =
    (‖h t‖₊ : ℝ≥0∞) * ENNReal.ofReal (mollKer ε (x - t))
  rw [nnnorm_mul, ENNReal.coe_mul, Real.nnnorm_of_nonneg (mollKer_nonneg _ _),
    ENNReal.ofReal_eq_coe_nnreal (mollKer_nonneg _ _)]

theorem eLpNorm_conv_le {ε : ℝ} (hε : 0 < ε) {h : PlaneCoord → ℝ}
    (hh : AEStronglyMeasurable h volume) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (h ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] mollKer ε) p volume ≤
      eLpNorm h p volume := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le one_pos hp).ne'
  by_cases hpt : p = ∞
  · subst hpt
    rw [eLpNorm_exponent_top, eLpNorm_exponent_top]
    refine essSup_le_of_ae_le _ (Eventually.of_forall fun x => ?_)
    refine (nnnorm_conv_le x h).trans ?_
    calc ∫⁻ t, ‖h t‖ₑ * ENNReal.ofReal (mollKer ε (x - t)) ∂volume
        ≤ ∫⁻ t, eLpNormEssSup h volume * ENNReal.ofReal (mollKer ε (x - t)) ∂volume := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_le_eLpNormEssSup (f := h) (μ := volume)] with t ht
          exact mul_le_mul' ht le_rfl
      _ = eLpNormEssSup h volume := by
          rw [lintegral_const_mul _ (f := fun t => ENNReal.ofReal (mollKer ε (x - t)))
            ((mollKer_continuous ε).comp
              (continuous_const.sub continuous_id)).measurable.ennreal_ofReal,
            mollKer_lintegral_sub hε, mul_one]
  · have hq : 1 ≤ p.toReal := by
      have := ENNReal.toReal_mono hpt hp
      rwa [ENNReal.one_toReal] at this
    have hq0 : 0 < p.toReal := lt_of_lt_of_le one_pos hq
    rw [eLpNorm_eq_lintegral_rpow_nnnorm hp0 hpt, eLpNorm_eq_lintegral_rpow_nnnorm hp0 hpt]
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    have hm : AEMeasurable (Function.uncurry fun x t : PlaneCoord =>
        ‖h t‖ₑ ^ p.toReal * ENNReal.ofReal (mollKer ε (x - t)))
        (volume.prod volume) := by
      refine AEMeasurable.mul ?_ ?_
      · exact (hh.ennnorm.pow_const _).comp_quasiMeasurePreserving
          MeasureTheory.Measure.quasiMeasurePreserving_snd
      · exact ((mollKer_continuous ε).comp
          (continuous_fst.sub continuous_snd)).measurable.ennreal_ofReal.aemeasurable
    calc ∫⁻ x, ‖(h ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] mollKer ε) x‖ₑ ^ p.toReal
        ≤ ∫⁻ x, ∫⁻ t, ‖h t‖ₑ ^ p.toReal * ENNReal.ofReal (mollKer ε (x - t)) := by
          refine lintegral_mono fun x => ?_
          exact (ENNReal.rpow_le_rpow (nnnorm_conv_le x h) hq0.le).trans
            (jensen_kernel hε x hh hq)
      _ = ∫⁻ t, ∫⁻ x, ‖h t‖ₑ ^ p.toReal * ENNReal.ofReal (mollKer ε (x - t)) :=
          lintegral_lintegral_swap hm
      _ = ∫⁻ t, ‖h t‖ₑ ^ p.toReal := by
          refine lintegral_congr fun t => ?_
          rw [lintegral_const_mul _ (f := fun x => ENNReal.ofReal (mollKer ε (x - t)))
            ((mollKer_continuous ε).comp
              (continuous_id.sub continuous_const)).measurable.ennreal_ofReal,
            mollKer_lintegral_sub' hε, mul_one]

theorem mollify_eLpNorm_le (U : Set PlaneCoord) (hU : IsOpen U) (ε : ℝ) (hε : 0 < ε)
    (p : ℝ≥0∞) (hp : 1 ≤ p) (g : PlaneCoord → ℝ) (hg : Memℒp g p (volume.restrict U)) :
    eLpNorm (mollify U ε g) p volume ≤ eLpNorm g p (volume.restrict U) := by
  have hm := (isClosed_goodSet U ε).measurableSet
  have hg' : AEStronglyMeasurable ((goodSet U ε).indicator g) volume :=
    (aestronglyMeasurable_indicator_iff hm).2
      (hg.1.mono_measure (Measure.restrict_mono (goodSet_subset hε) le_rfl))
  rw [mollify_eq_conv]
  refine (eLpNorm_conv_le hε hg' hp).trans ?_
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hm]
  exact eLpNorm_mono_measure _ (Measure.restrict_mono (goodSet_subset hε) le_rfl)

/-! ### Uniform convergence for continuous compactly supported functions -/

theorem conv_uniform {φ : PlaneCoord → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ)
    {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x,
      |(φ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] mollKer ε) x - φ x| < δ := by
  obtain ⟨η, hη, huc⟩ := Metric.uniformContinuous_iff.1
    (hc.uniformContinuous_of_continuous hφ) (δ / 2) (half_pos hδ)
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < η / molRadius :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (div_pos hη molRadius_pos))
  filter_upwards [h1, self_mem_nhdsWithin] with ε hε1 hε0
  have hε : 0 < ε := hε0
  intro x
  have hR : ε * molRadius < η := (lt_div_iff₀ molRadius_pos).1 hε1
  have hi1 : Integrable (fun t => φ t * mollKer ε (x - t)) volume :=
    (hφ.mul ((mollKer_continuous ε).comp (continuous_const.sub continuous_id)))
      |>.integrable_of_hasCompactSupport hc.mul_right
  have hi2 : Integrable (fun t => φ x * mollKer ε (x - t)) volume :=
    ((mollKer_integrable hε).comp_sub_left x).const_mul _
  have e : (φ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] mollKer ε) x - φ x =
      ∫ t, (φ t * mollKer ε (x - t) - φ x * mollKer ε (x - t)) := by
    rw [integral_sub hi1 hi2, integral_mul_left, mollKer_integral_sub hε, mul_one, convolution_def]
    rfl
  have hb : ‖∫ t, (φ t * mollKer ε (x - t) - φ x * mollKer ε (x - t))‖ ≤
      ∫ t, δ / 2 * mollKer ε (x - t) := by
    refine norm_integral_le_of_norm_le (((mollKer_integrable hε).comp_sub_left x).const_mul _)
      (Eventually.of_forall fun t => ?_)
    rw [← sub_mul, norm_mul, Real.norm_of_nonneg (mollKer_nonneg _ _)]
    by_cases ht : ε * molRadius < ‖x - t‖
    · rw [image_eq_zero_of_nmem_tsupport (mollKer_eq_zero hε ht), mul_zero, mul_zero]
    · refine mul_le_mul_of_nonneg_right ?_ (mollKer_nonneg _ _)
      have hd : dist t x < η := by
        rw [dist_comm, dist_eq_norm]
        exact lt_of_le_of_lt (not_lt.1 ht) hR
      exact (huc hd).le
  rw [integral_mul_left, mollKer_integral_sub hε, mul_one, Real.norm_eq_abs] at hb
  rw [e]
  exact lt_of_le_of_lt hb (half_lt_self hδ)

/-! ### Convergence in `L^p` -/

theorem tendsto_cutoff {U : Set PlaneCoord} (hU : IsOpen U) {p : ℝ≥0∞} (hp0 : p ≠ 0)
    (hpt : p ≠ ∞) {G : PlaneCoord → ℝ} (hG : Memℒp G p volume) (hsupp : ∀ y ∉ U, G y = 0) :
    Tendsto (fun ε => eLpNorm (fun y => (goodSet U ε).indicator G y - G y) p volume)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  have hfin : ∫⁻ y, ‖G y‖ₑ ^ p.toReal < ∞ := by
    have h := hG.2
    rw [eLpNorm_eq_lintegral_rpow_nnnorm hp0 hpt] at h
    exact (ENNReal.rpow_lt_top_iff_of_pos (by positivity)).1 h
  have h : Tendsto (fun ε => ∫⁻ y, ‖(goodSet U ε).indicator G y - G y‖ₑ ^ p.toReal)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫⁻ _ : PlaneCoord, (0 : ℝ≥0∞))) := by
    refine tendsto_of_seq_tendsto fun u hu => ?_
    refine tendsto_lintegral_of_dominated_convergence'
      (fun y => ‖G y‖ₑ ^ p.toReal) (fun n => ?_)
      (fun n => Eventually.of_forall fun y => ?_) hfin.ne
      (Eventually.of_forall fun y => ?_)
    · exact ((hG.1.indicator (isClosed_goodSet U (u n)).measurableSet).sub
        hG.1).ennnorm.pow_const _
    · refine ENNReal.rpow_le_rpow ?_ hq.le
      by_cases hy : y ∈ goodSet U (u n)
      · rw [indicator_of_mem hy, sub_self]
        simp
      · rw [indicator_of_not_mem hy, zero_sub]
        exact le_of_eq (by simp)
    · refine Tendsto.comp (g := fun ε => ‖(goodSet U ε).indicator G y - G y‖ₑ ^ p.toReal)
        ?_ hu
      refine tendsto_const_nhds.congr' ?_
      by_cases hy : y ∈ U
      · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU y hy
        have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < min r (‖y‖ + 1)⁻¹ :=
          mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_min hr (by positivity)))
        filter_upwards [h1, self_mem_nhdsWithin] with ε hε1 hε0
        have hε : 0 < ε := hε0
        have hmem : y ∈ goodSet U ε := by
          refine ⟨?_, fun z hz => ?_⟩
          · have h2 : ε < (‖y‖ + 1)⁻¹ := lt_of_lt_of_le hε1 (min_le_right _ _)
            have h3 : ‖y‖ + 1 < ε⁻¹ := (lt_inv_comm₀ hε (by positivity)).1 h2
            linarith
          · by_contra hc
            refine hz (hball ?_)
            rw [mem_ball, dist_comm]
            exact lt_trans (not_le.1 hc) (lt_of_lt_of_le hε1 (min_le_left _ _))
        rw [indicator_of_mem hmem, sub_self]
        simp [ENNReal.zero_rpow_of_pos hq]
      · refine Eventually.of_forall fun ε => ?_
        have : (goodSet U ε).indicator G y = 0 := by
          by_cases hm : y ∈ goodSet U ε
          · rw [indicator_of_mem hm, hsupp y hy]
          · rw [indicator_of_not_mem hm]
        simp only [this, hsupp y hy, sub_self]
        simp [ENNReal.zero_rpow_of_pos hq]
  rw [lintegral_zero] at h
  have h2 := h.ennrpow_const (1 / p.toReal)
  rw [ENNReal.zero_rpow_of_pos (by positivity)] at h2
  exact h2.congr fun ε => (eLpNorm_eq_lintegral_rpow_nnnorm hp0 hpt).symm

theorem mollify_tendsto_eLpNorm (U : Set PlaneCoord) (hU : IsOpen U) (p : ℝ≥0∞)
    (hp : IsSobolevExponent p) (g : PlaneCoord → ℝ) (hg : Memℒp g p (volume.restrict U)) :
    Filter.Tendsto (fun ε => eLpNorm (fun x => mollify U ε g x - g x) p (volume.restrict U))
      (𝓝[>] 0) (𝓝 0) := by
  have hp1 : 1 ≤ p := hp.1.le
  have hpt : p ≠ ∞ := hp.2.ne
  have hp0 : p ≠ 0 := (lt_of_lt_of_le one_pos hp1).ne'
  have hUm := hU.measurableSet
  set G := U.indicator g with hGdef
  have hG : Memℒp G p volume := (memℒp_indicator_iff_restrict hUm).2 hg
  have hGs : ∀ y ∉ U, G y = 0 := fun y hy => indicator_of_not_mem hy g
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  have hη4 : η / 2 / 2 ≠ 0 :=
    (ENNReal.half_pos (ENNReal.half_pos hη.ne').ne').ne'
  obtain ⟨φ, hφc, hφG, hφ, hφL⟩ := hG.exists_hasCompactSupport_eLpNorm_sub_le hpt hη4
  set S := cthickening molRadius (tsupport φ) with hS
  have hSc : IsCompact S := hφc.isCompact.cthickening
  have hSm : MeasurableSet S := isClosed_cthickening.measurableSet
  set c : ℝ≥0∞ := (volume S) ^ (1 / p.toReal) with hc
  have hct : c ≠ ∞ :=
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) hSc.measure_lt_top.ne).ne
  obtain ⟨d, hd, hdc⟩ := ENNReal.exists_nnreal_pos_mul_lt hct hη4
  have e1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      eLpNorm (fun y => (goodSet U ε).indicator G y - G y) p volume ≤ η / 2 / 2 :=
    (ENNReal.tendsto_nhds_zero.1 (tendsto_cutoff hU hp0 hpt hG hGs)) _ (pos_iff_ne_zero.2 hη4)
  have e2 := conv_uniform hφ hφc (δ := (d : ℝ)) (by exact_mod_cast hd)
  have e3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < 1 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)
  filter_upwards [e1, e2, e3, self_mem_nhdsWithin] with ε h1 h2 h3 h4
  have hε : 0 < ε := h4
  set gε := (goodSet U ε).indicator g with hgε
  have hgG : gε = (goodSet U ε).indicator G := by
    funext y
    by_cases hy : y ∈ goodSet U ε
    · rw [hgε, indicator_of_mem hy, indicator_of_mem hy, hGdef,
        indicator_of_mem (goodSet_subset hε hy)]
    · rw [hgε, indicator_of_not_mem hy, indicator_of_not_mem hy]
  have hgεint : Integrable gε volume :=
    integrable_good hε (locallyIntegrableOn_of_locallyIntegrable_restrict
      (hg.locallyIntegrable hp1))
  have hφint : Integrable φ volume := hφ.integrable_of_hasCompactSupport hφc
  have hgεm : AEStronglyMeasurable gε volume := hgεint.1
  set K := mollKer ε with hK
  have hex : ∀ f : PlaneCoord → ℝ, Integrable f volume →
      ConvolutionExists f K (ContinuousLinearMap.mul ℝ ℝ) volume := by
    intro f hf
    exact (mollKer_compactSupport hε).convolutionExists_right _ hf.locallyIntegrable
      (mollKer_continuous ε)
  set T1 : PlaneCoord → ℝ := ((gε - φ) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] K) with hT1
  set T2 : PlaneCoord → ℝ :=
    fun x => (φ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] K) x - φ x with hT2
  set T3 : PlaneCoord → ℝ := fun x => φ x - G x with hT3
  have hsplit : (fun x => mollify U ε g x - g x) =ᵐ[volume.restrict U] T1 + T2 + T3 := by
    filter_upwards [ae_restrict_mem hUm] with x hx
    have hsub : T1 x = (gε ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] K) x -
        (φ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] K) x := by
      rw [hT1, convolution_def, convolution_def, convolution_def,
        ← integral_sub (hex gε hgεint x) (hex φ hφint x)]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp [ContinuousLinearMap.mul_apply', sub_mul]
    have hm : mollify U ε g x = (gε ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] K) x := by
      rw [mollify_eq_conv]
    have hGx : G x = g x := indicator_of_mem hx g
    simp only [Pi.add_apply, hsub, hT2, hT3, hm, hGx]
    ring
  have hT1m : AEStronglyMeasurable T1 volume := by
    have : Continuous T1 :=
      (mollKer_compactSupport hε).continuous_convolution_right _
        (hgεint.sub hφint).locallyIntegrable (mollKer_continuous ε)
    exact this.aestronglyMeasurable
  have hT2m : AEStronglyMeasurable T2 volume := by
    have : Continuous (φ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] K) :=
      (mollKer_compactSupport hε).continuous_convolution_right _ hφint.locallyIntegrable
        (mollKer_continuous ε)
    exact (this.sub hφ).aestronglyMeasurable
  have hT3m : AEStronglyMeasurable T3 volume := hφ.aestronglyMeasurable.sub hG.1
  have b1 : eLpNorm T1 p (volume.restrict U) ≤ η / 2 / 2 + η / 2 / 2 := by
    refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
    refine (eLpNorm_conv_le hε (hgεm.sub hφ.aestronglyMeasurable) hp1).trans ?_
    have e : gε - φ = (fun y => (goodSet U ε).indicator G y - G y) + (G - φ) := by
      funext y
      rw [hgG]
      simp
    rw [e]
    refine (eLpNorm_add_le ?_ (hG.1.sub hφ.aestronglyMeasurable) hp1).trans (add_le_add h1 hφG)
    exact (hG.1.indicator (isClosed_goodSet U ε).measurableSet).sub hG.1
  have b2 : eLpNorm T2 p (volume.restrict U) ≤ η / 2 / 2 := by
    refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
    have hle : ∀ x, ‖T2 x‖ ≤ ‖S.indicator (fun _ => (d : ℝ)) x‖ := by
      intro x
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx]
        show ‖T2 x‖ ≤ ‖(d : ℝ)‖
        rw [Real.norm_eq_abs, Real.norm_of_nonneg d.coe_nonneg]
        exact (h2 x).le
      · have hfar : ∀ t ∈ tsupport φ, molRadius < dist x t := by
          intro t ht
          by_contra hc'
          exact hx (mem_cthickening_of_dist_le x t _ _ ht (not_lt.1 hc'))
        have hφx : φ x = 0 := by
          refine image_eq_zero_of_nmem_tsupport fun h => ?_
          have := hfar x h
          rw [dist_self] at this
          exact absurd this (not_lt.2 molRadius_pos.le)
        have hcv : (φ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] K) x = 0 := by
          rw [convolution_def]
          refine integral_eq_zero_of_ae (Eventually.of_forall fun t => ?_)
          show (ContinuousLinearMap.mul ℝ ℝ) (φ t) (K (x - t)) = 0
          rw [ContinuousLinearMap.mul_apply']
          by_cases ht : t ∈ tsupport φ
          · have hbig : ε * molRadius < ‖x - t‖ := by
              have h5 := hfar t ht
              rw [dist_eq_norm] at h5
              refine lt_of_le_of_lt ?_ h5
              exact (mul_le_mul_of_nonneg_right h3.le molRadius_pos.le).trans_eq (one_mul _)
            rw [hK, image_eq_zero_of_nmem_tsupport (mollKer_eq_zero hε hbig), mul_zero]
          · rw [image_eq_zero_of_nmem_tsupport ht, zero_mul]
        simp [hT2, hcv, hφx]
    refine (eLpNorm_mono hle).trans ?_
    rw [eLpNorm_indicator_const hSm hp0 hpt]
    show ((‖(d : ℝ)‖₊ : ℝ≥0) : ℝ≥0∞) * c ≤ η / 2 / 2
    rw [NNReal.nnnorm_eq]
    exact hdc.le
  have b3 : eLpNorm T3 p (volume.restrict U) ≤ η / 2 / 2 := by
    refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
    have e : T3 = -(G - φ) := by
      funext y
      simp [hT3]
    rw [e, eLpNorm_neg]
    exact hφG
  calc eLpNorm (fun x => mollify U ε g x - g x) p (volume.restrict U)
      = eLpNorm (T1 + T2 + T3) p (volume.restrict U) := eLpNorm_congr_ae hsplit
    _ ≤ eLpNorm T1 p (volume.restrict U) + eLpNorm T2 p (volume.restrict U) +
          eLpNorm T3 p (volume.restrict U) := by
        refine (eLpNorm_add_le (hT1m.restrict.add hT2m.restrict) hT3m.restrict hp1).trans ?_
        exact add_le_add (eLpNorm_add_le hT1m.restrict hT2m.restrict hp1) le_rfl
    _ ≤ (η / 2 / 2 + η / 2 / 2) + η / 2 / 2 + η / 2 / 2 := add_le_add (add_le_add b1 b2) b3
    _ = η := by rw [add_assoc, ENNReal.add_halves (η / 2), ENNReal.add_halves]

/-! ### Commutation with weak derivatives -/

theorem exists_radius {U V : Set PlaneCoord} (hU : IsOpen U) (hVU : IsChartRelCompact V U) :
    ∃ δ : ℝ, 0 < δ ∧ cthickening δ (closure V) ⊆ U ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε ∈ Set.Ioo 0 ε₀, ∀ x ∈ thickening (δ / 4) (closure V),
        closedBall x (ε * molRadius) ⊆ goodSet U ε ∩ thickening (3 * δ / 4) (closure V) := by
  obtain ⟨δ, hδ, hsub⟩ := hVU.1.exists_cthickening_subset_open hU hVU.2
  obtain ⟨M, hM⟩ := hVU.1.isBounded.subset_closedBall 0
  have hM' : ∀ c ∈ closure V, ‖c‖ ≤ max M 0 := fun c hc =>
    le_trans (by simpa using hM hc) (le_max_left _ _)
  have hR := molRadius_pos
  have hden : 0 < max M 0 + δ := add_pos_of_nonneg_of_pos (le_max_right _ _) hδ
  refine ⟨δ, hδ, hsub, min (δ / (4 * molRadius)) (min (δ / 2) (max M 0 + δ)⁻¹),
    lt_min (by positivity) (lt_min (by positivity) (inv_pos.2 hden)), fun ε hε x hx y hy => ?_⟩
  have hε0 : 0 < ε := hε.1
  have h1 : ε < δ / (4 * molRadius) := lt_of_lt_of_le hε.2 (min_le_left _ _)
  have h2 : ε < δ / 2 := lt_of_lt_of_le hε.2 ((min_le_right _ _).trans (min_le_left _ _))
  have h3 : ε < (max M 0 + δ)⁻¹ :=
    lt_of_lt_of_le hε.2 ((min_le_right _ _).trans (min_le_right _ _))
  have h1' : ε * molRadius < δ / 4 := by
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * molRadius)] at h1
    linarith
  obtain ⟨c, hc, hxc⟩ := mem_thickening_iff.1 hx
  have hyc : dist y c < δ / 2 := by
    have := dist_triangle y x c
    rw [mem_closedBall] at hy
    linarith
  refine ⟨⟨?_, fun z hz => ?_⟩, mem_thickening_iff.2 ⟨c, hc, by linarith⟩⟩
  · have h4 : max M 0 + δ < ε⁻¹ := (lt_inv_comm₀ hε0 hden).1 h3
    have h5 : ‖y‖ ≤ ‖c‖ + dist y c := by
      rw [dist_eq_norm]
      exact norm_le_norm_add_norm_sub' y c
    have := hM' c hc
    linarith
  · have h4 : δ < dist z c := by
      by_contra hcon
      exact hz (hsub (mem_cthickening_of_dist_le z c _ _ hc (not_lt.1 hcon)))
    have := dist_triangle z y c
    rw [dist_comm z y] at this
    linarith

theorem mollify_deriv_step {U : Set PlaneCoord} (hU : IsOpen U) {ε : ℝ} (hε : 0 < ε)
    {v : PlaneCoord}
    {g g' : PlaneCoord → ℝ} (h : chartWeakDeriv U v g g') {x : PlaneCoord}
    (hx : closedBall x (ε * molRadius) ⊆ goodSet U ε) :
    fderiv ℝ (mollify U ε g) x v = mollify U ε g' x := by
  set gi := (goodSet U ε).indicator g with hgi
  have hgint : Integrable gi volume := integrable_good hε h.1
  have hK1 : ContDiff ℝ 1 (mollKer ε) := by
    have := mollKer_contDiff ε 1
    simpa using this
  have hd := (mollKer_compactSupport hε).hasFDerivAt_convolution_right
    (ContinuousLinearMap.mul ℝ ℝ) hgint.locallyIntegrable hK1 x
  rw [mollify_eq_conv, ← hgi, hd.fderiv, convolution_precompR_apply (ContinuousLinearMap.mul ℝ ℝ)
    hgint.locallyIntegrable ((mollKer_compactSupport hε).fderiv ℝ)
    (hK1.continuous_fderiv le_rfl)]
  set φ : PlaneCoord → ℝ := fun t => mollKer ε (x - t) with hφ
  have hfar : ∀ t ∉ goodSet U ε, x - t ∉ tsupport (mollKer ε) := by
    intro t ht
    refine mollKer_eq_zero hε (lt_of_not_le fun hle => ht (hx ?_))
    rw [mem_closedBall, dist_comm, dist_eq_norm]
    exact hle
  have hsupp : tsupport φ ⊆ closedBall x (ε * molRadius) := by
    refine closure_minimal (fun t ht => ?_) isClosed_ball
    rw [mem_closedBall, dist_comm, dist_eq_norm]
    by_contra hc
    exact ht (image_eq_zero_of_nmem_tsupport (f := mollKer ε)
      (mollKer_eq_zero hε (not_le.1 hc)))
  have htest : IsChartTestFunction U φ := by
    refine ⟨fun m => (mollKer_contDiff ε m).comp (contDiff_const.sub contDiff_id), ?_, ?_⟩
    · exact (mollKer_compactSupport hε).comp_homeomorph (Homeomorph.subLeft x)
    · exact hsupp.trans (hx.trans (goodSet_subset hε))
  have hdφ : ∀ t, fderiv ℝ φ t v = -(fderiv ℝ (mollKer ε) (x - t) v) := by
    intro t
    have h1 : HasFDerivAt φ ((fderiv ℝ (mollKer ε) (x - t)).comp
        (-ContinuousLinearMap.id ℝ PlaneCoord)) t :=
      HasFDerivAt.comp t (hK1.differentiable le_rfl (x - t)).hasFDerivAt
        ((hasFDerivAt_id t).const_sub x)
    rw [h1.fderiv]
    simp
  have hzero : ∀ t ∉ goodSet U ε, φ t = 0 ∧ fderiv ℝ (mollKer ε) (x - t) v = 0 := by
    intro t ht
    refine ⟨image_eq_zero_of_nmem_tsupport (f := mollKer ε) (hfar t ht), ?_⟩
    have : fderiv ℝ (mollKer ε) (x - t) = 0 := by
      by_contra hc
      exact hfar t ht (support_fderiv_subset ℝ hc)
    rw [this]
    rfl
  have hI := h.2.2 φ htest
  have e1 : (gi ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
      fun a => fderiv ℝ (mollKer ε) a v) x = -∫ t in U, g t * (fderiv ℝ φ t) v := by
    rw [convolution_def, ← integral_neg, ← integral_indicator hU.measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    show gi t * fderiv ℝ (mollKer ε) (x - t) v =
      U.indicator (fun a => -(g a * fderiv ℝ φ a v)) t
    by_cases ht : t ∈ goodSet U ε
    · rw [indicator_of_mem (goodSet_subset hε ht), hgi, indicator_of_mem ht, hdφ]
      ring
    · rw [hgi, indicator_of_not_mem ht, zero_mul]
      by_cases htU : t ∈ U
      · rw [indicator_of_mem htU, hdφ, (hzero t ht).2, neg_zero, mul_zero, neg_zero]
      · rw [indicator_of_not_mem htU]
  have e2 : mollify U ε g' x = ∫ t in U, g' t * φ t := by
    rw [mollify, ← integral_indicator (isClosed_goodSet U ε).measurableSet,
      ← integral_indicator hU.measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    by_cases ht : t ∈ goodSet U ε
    · rw [indicator_of_mem ht, indicator_of_mem (goodSet_subset hε ht)]
    · rw [indicator_of_not_mem ht]
      by_cases htU : t ∈ U
      · rw [indicator_of_mem htU, (hzero t ht).1, mul_zero]
      · rw [indicator_of_not_mem htU]
  rw [e1, e2, hI, neg_neg]

theorem mollify_word {U : Set PlaneCoord} (hU : IsOpen U) {ε : ℝ} (hε : 0 < ε)
    {W : Set PlaneCoord} (hW : IsOpen W)
    (hball : ∀ x ∈ W, closedBall x (ε * molRadius) ⊆ goodSet U ε) :
    ∀ (w : List PlaneCoord) (f h : PlaneCoord → ℝ), chartWeakDerivWord U w f h →
      ∀ x ∈ W, chartWordDeriv w (mollify U ε f) x = mollify U ε h x
  | [], f, h, hfh, x, _ => by
      show mollify U ε f x = mollify U ε h x
      refine integral_congr_ae ?_
      have := ae_mono (Measure.restrict_mono (goodSet_subset (U := U) hε) le_rfl) hfh
      filter_upwards [this] with y hy
      rw [hy]
  | v :: w, f, h, ⟨h0, h1, h2⟩, x, hx => by
      have e : chartWordDeriv w (mollify U ε f) =ᶠ[𝓝 x] mollify U ε h0 := by
        filter_upwards [hW.mem_nhds hx] with y hy
        exact mollify_word hU hε hW hball w f h0 h1 y hy
      show fderiv ℝ (chartWordDeriv w (mollify U ε f)) x v = _
      rw [e.fderiv_eq]
      exact mollify_deriv_step hU hε h2 (hball x hx)

theorem mollify_chartWeakJet (U : Set PlaneCoord) (hU : IsOpen U) (k : ℕ) (p : ℝ≥0∞)
    (_hp : IsSobolevExponent p) (f : PlaneCoord → ℝ) (G : ℕ × ℕ → PlaneCoord → ℝ)
    (hG : HasChartWeakJet U k p f G) (V : Set PlaneCoord) (_hV : IsOpen V)
    (hVU : IsChartRelCompact V U) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Set.Ioo 0 ε₀, ∀ ab ∈ chartMultiIndices k,
      ∀ x ∈ V, chartWordDeriv (chartDirectionWord ab) (mollify U ε f) x =
        mollify U ε (G ab) x := by
  obtain ⟨δ, hδ, _, ε₀, hε₀, hb⟩ := exists_radius hU hVU
  refine ⟨ε₀, hε₀, fun ε hε ab hab x hx => ?_⟩
  exact mollify_word hU hε.1 (W := thickening (δ / 4) (closure V)) isOpen_thickening
    (fun y hy => (hb ε hε y hy).trans inter_subset_left) _ _ _ (hG ab hab).1 x
    (self_subset_thickening (by positivity) _ (subset_closure hx))

/-! ### Approximation in `C^ℓ` -/

theorem wordDeriv_eqOn {W : Set PlaneCoord} (hW : IsOpen W) {f g : PlaneCoord → ℝ}
    (h : EqOn f g W) : ∀ w : List PlaneCoord, EqOn (chartWordDeriv w f) (chartWordDeriv w g) W
  | [] => h
  | v :: w => fun x hx => by
      show fderiv ℝ (chartWordDeriv w f) x v = fderiv ℝ (chartWordDeriv w g) x v
      have e : chartWordDeriv w f =ᶠ[𝓝 x] chartWordDeriv w g := by
        filter_upwards [hW.mem_nhds hx] with y hy
        exact wordDeriv_eqOn hW h w hy
      rw [e.fderiv_eq]

theorem wordDeriv_regular {ℓ : ℕ} {f : PlaneCoord → ℝ} (hf : ContDiff ℝ ℓ f)
    (hc : HasCompactSupport f) : ∀ w : List PlaneCoord, w.length ≤ ℓ →
      ContDiff ℝ ((ℓ - w.length : ℕ)) (chartWordDeriv w f) ∧
        HasCompactSupport (chartWordDeriv w f)
  | [], _ => ⟨by simpa [chartWordDeriv] using hf, hc⟩
  | v :: w, hw => by
      have hw' : w.length ≤ ℓ := le_trans (Nat.le_succ _) hw
      obtain ⟨h1, h2⟩ := wordDeriv_regular hf hc w hw'
      have hn : (ℓ - (v :: w).length : ℕ) + 1 = ℓ - w.length := by
        simp only [List.length_cons] at hw ⊢
        omega
      constructor
      · have h3 : ContDiff ℝ ((ℓ - (v :: w).length : ℕ))
            (fderiv ℝ (chartWordDeriv w f)) := by
          refine h1.fderiv_right ?_
          rw [← hn]
          push_cast
          exact le_rfl
        exact h3.clm_apply contDiff_const
      · exact (h2.fderiv ℝ).comp_left (g := fun L : PlaneCoord →L[ℝ] ℝ => L v) rfl

theorem wordDeriv_conv {ℓ : ℕ} {φ : PlaneCoord → ℝ} (hφ : ContDiff ℝ ℓ φ)
    (hc : HasCompactSupport φ) {ε : ℝ} (hε : 0 < ε) :
    ∀ w : List PlaneCoord, w.length ≤ ℓ →
      chartWordDeriv w (φ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] mollKer ε) =
        (chartWordDeriv w φ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] mollKer ε)
  | [], _ => rfl
  | v :: w, hw => by
      have hw' : w.length ≤ ℓ := le_trans (Nat.le_succ _) hw
      obtain ⟨h1, h2⟩ := wordDeriv_regular hφ hc w hw'
      have h11 : ContDiff ℝ 1 (chartWordDeriv w φ) := by
        refine h1.of_le ?_
        simp only [List.length_cons] at hw
        exact_mod_cast (show 1 ≤ ℓ - w.length by omega)
      funext x
      show fderiv ℝ (chartWordDeriv w (φ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] mollKer ε)) x v =
        _
      rw [wordDeriv_conv hφ hc hε w hw',
        ← convolution_flip (L := ContinuousLinearMap.mul ℝ ℝ)]
      have hK := (mollKer_integrable hε).locallyIntegrable
      have hd := h2.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ).flip hK h11 x
      rw [hd.fderiv, convolution_precompR_apply (ContinuousLinearMap.mul ℝ ℝ).flip hK
        (h2.fderiv ℝ) (h11.continuous_fderiv le_rfl), convolution_flip]
      rfl

theorem mollify_chartWordDeriv (U : Set PlaneCoord) (hU : IsOpen U) (ℓ : ℕ)
    (h : PlaneCoord → ℝ) (hh : ContDiffOn ℝ ℓ h U) (V : Set PlaneCoord) (_hV : IsOpen V)
    (hVU : IsChartRelCompact V U) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      (∀ ε ∈ Set.Ioo 0 ε₀, ∀ w : List PlaneCoord, w.length ≤ ℓ →
        ∀ x ∈ V, chartWordDeriv w (mollify U ε h) x = mollify U ε (chartWordDeriv w h) x) ∧
      (∀ w : List PlaneCoord, w.length ≤ ℓ → ∀ δ : ℝ, 0 < δ → ∀ᶠ ε in 𝓝[>] 0,
        ∀ x ∈ closure V, |chartWordDeriv w (mollify U ε h) x - chartWordDeriv w h x| < δ) := by
  obtain ⟨d, hd, hsub, ε₀, hε₀, hb⟩ := exists_radius hU hVU
  set Kc := closure V with hKc
  have hdisj : Disjoint (thickening (7 * d / 8) Kc)ᶜ (cthickening (3 * d / 4) Kc) := by
    rw [disjoint_compl_left_iff_subset]
    exact cthickening_subset_thickening' (by positivity) (by linarith) _
  obtain ⟨χ, hχ0, hχ1, _⟩ := exists_smooth_zero_one_of_isClosed 𝓘(ℝ, PlaneCoord)
    isOpen_thickening.isClosed_compl isClosed_cthickening hdisj
  have hχ : ContDiff ℝ ℓ (χ : PlaneCoord → ℝ) := by
    have := contMDiff_iff_contDiff.1 χ.contMDiff
    exact this.of_le (by exact_mod_cast le_top)
  set H : PlaneCoord → ℝ := fun y => χ y * U.indicator h y with hH
  have h78 : cthickening (7 * d / 8) Kc ⊆ U :=
    (cthickening_mono (by linarith) _).trans hsub
  have h78z : ∀ y ∉ cthickening (7 * d / 8) Kc, χ y = 0 := fun y hy =>
    hχ0 (fun h' => hy (thickening_subset_cthickening _ _ h'))
  have hHs : ContDiff ℝ ℓ H := by
    refine contDiff_iff_contDiffAt.2 fun y => ?_
    by_cases hy : y ∈ U
    · refine (hχ.contDiffAt.mul (hh.contDiffAt (hU.mem_nhds hy))).congr_of_eventuallyEq ?_
      filter_upwards [hU.mem_nhds hy] with z hz
      rw [hH]
      simp only [indicator_of_mem hz]
    · have hy' : y ∉ cthickening (7 * d / 8) Kc := fun h' => hy (h78 h')
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [isClosed_cthickening.isOpen_compl.mem_nhds hy'] with z hz
      rw [hH]
      simp only [h78z z hz, zero_mul]
  have hHc : HasCompactSupport H := by
    refine HasCompactSupport.of_support_subset_isCompact (hVU.1.cthickening (r := 7 * d / 8))
      fun y hy => ?_
    by_contra hc
    exact hy (by rw [hH]; simp only [h78z y hc, zero_mul])
  have hHh : EqOn h H (thickening (3 * d / 4) Kc) := by
    intro y hy
    have hy1 : y ∈ cthickening (3 * d / 4) Kc := thickening_subset_cthickening _ _ hy
    have hyU : y ∈ U := h78 (cthickening_mono (by linarith) _ hy1)
    rw [hH]
    simp only [indicator_of_mem hyU]
    rw [hχ1 hy1, Pi.one_apply, one_mul]
  have key : ∀ ε ∈ Set.Ioo 0 ε₀, ∀ F F' : PlaneCoord → ℝ,
      EqOn F F' (thickening (3 * d / 4) Kc) → ∀ x ∈ thickening (d / 4) Kc,
      mollify U ε F x = (F' ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] mollKer ε) x := by
    intro ε hε F F' hF x hx
    rw [mollify, convolution_def, ← integral_indicator (isClosed_goodSet U ε).measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    show (goodSet U ε).indicator (fun y => F y * mollKer ε (x - y)) t = F' t * mollKer ε (x - t)
    by_cases ht : t ∈ closedBall x (ε * molRadius)
    · obtain ⟨hg, h34⟩ := hb ε hε x hx ht
      rw [indicator_of_mem hg, hF h34]
    · have h0 : mollKer ε (x - t) = 0 := by
        refine image_eq_zero_of_nmem_tsupport (mollKer_eq_zero hε.1 ?_)
        rw [mem_closedBall, dist_comm, dist_eq_norm] at ht
        exact not_le.1 ht
      by_cases hg : t ∈ goodSet U ε
      · rw [indicator_of_mem hg, h0, mul_zero, mul_zero]
      · rw [indicator_of_not_mem hg, h0, mul_zero]
  have hVW : Kc ⊆ thickening (d / 4) Kc := self_subset_thickening (by positivity) _
  have h34 : thickening (d / 4) Kc ⊆ thickening (3 * d / 4) Kc := thickening_mono (by linarith) _
  have main : ∀ ε ∈ Set.Ioo 0 ε₀, ∀ w : List PlaneCoord, w.length ≤ ℓ →
      ∀ x ∈ thickening (d / 4) Kc, chartWordDeriv w (mollify U ε h) x =
        (chartWordDeriv w H ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] mollKer ε) x := by
    intro ε hε w hw x hx
    have e : EqOn (mollify U ε h) (H ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] mollKer ε)
        (thickening (d / 4) Kc) := fun y hy => key ε hε h H hHh y hy
    rw [wordDeriv_eqOn isOpen_thickening e w hx, wordDeriv_conv hHs hHc hε.1 w hw]
  refine ⟨ε₀, hε₀, fun ε hε w hw x hx => ?_, fun w hw δ hδ => ?_⟩
  · have hxW := hVW (subset_closure hx)
    rw [main ε hε w hw x hxW]
    exact (key ε hε _ _ (wordDeriv_eqOn isOpen_thickening hHh w) x hxW).symm
  · obtain ⟨h1, h2⟩ := wordDeriv_regular hHs hHc w hw
    have h3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < ε₀ := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hε₀)
    filter_upwards [conv_uniform h1.continuous h2 hδ, h3, self_mem_nhdsWithin]
      with ε hu hlt hpos x hx
    have hxW := hVW hx
    rw [main ε ⟨hpos, hlt⟩ w hw x hxW,
      wordDeriv_eqOn isOpen_thickening hHh w (h34 hxW)]
    exact hu x

end ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.Mollifier
end
