import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.Chart
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op.Ends
import ImplicitAtlas.Impl.Full.EL.PuncturedTargetRegression.Vanishing

/-!
# Periodic Sobolev spaces on half-infinite cylinders

The `W^{k,2}` norm over one period of periodic functions on an end is complete: the weak
derivatives converge in `L²` of one period, their periodic extensions converge in `L²` of every
compact subset of the strip, and weak derivatives pass to such limits.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded

open ImplicitAtlas.Full.EL MeasureTheory Filter Set
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op
open ImplicitAtlas.Impl.Full.EL.PuncturedTargetRegression (strip_add_dir_zero ae_periodic_int)
open scoped ENNReal NNReal Topology

/-! ### Reduction to the fundamental domain -/

/-- The representative of `y` modulo the period with first coordinate in `[0, 1)`. -/
def redPeriod (y : PlaneCoord) : PlaneCoord := y - (⌊y 0⌋ : ℝ) • planeDir 0

theorem redPeriod_eq_add (y : PlaneCoord) :
    redPeriod y = y + (-(⌊y 0⌋ : ℝ)) • planeDir 0 := by
  rw [redPeriod, neg_smul, sub_eq_add_neg]

theorem redPeriod_zero (y : PlaneCoord) : redPeriod y 0 = Int.fract (y 0) := by
  have h : (planeDir 0 : PlaneCoord) 0 = 1 := by simp [planeDir]
  rw [redPeriod, PiLp.sub_apply, PiLp.smul_apply, h, smul_eq_mul, mul_one, Int.self_sub_floor]

theorem redPeriod_one (y : PlaneCoord) : redPeriod y 1 = y 1 := by
  have h : (planeDir 0 : PlaneCoord) 1 = 0 := by simp [planeDir]
  rw [redPeriod, PiLp.sub_apply, PiLp.smul_apply, h, smul_zero, sub_zero]

theorem redPeriod_add (y : PlaneCoord) : redPeriod (y + planeDir 0) = redPeriod y := by
  have h : (y + planeDir 0) 0 = y 0 + 1 := by simp [planeDir]
  rw [redPeriod, redPeriod, h, Int.floor_add_one, Int.cast_add, Int.cast_one, add_smul, one_smul]
  abel

theorem redPeriod_of_mem {y : PlaneCoord} (h0 : 0 ≤ y 0) (h1 : y 0 < 1) : redPeriod y = y := by
  have h : ⌊y 0⌋ = 0 := Int.floor_eq_zero_iff.2 ⟨h0, h1⟩
  rw [redPeriod, h, Int.cast_zero, zero_smul, sub_zero]

theorem measurable_redPeriod : Measurable redPeriod := by
  have h0 : Measurable fun y : PlaneCoord => y 0 :=
    ((EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurable
  exact measurable_id.sub
    ((measurable_from_top.comp (Int.measurable_floor.comp h0)).smul_const _)

variable {dir : EndDirection} {N : ℝ} {k : ℕ}

theorem mem_strip_redPeriod {y : PlaneCoord} (hy : y ∈ (dir.region N).strip) :
    redPeriod y ∈ (dir.region N).strip := by
  rw [redPeriod_eq_add]
  exact (strip_add_dir_zero _ _ _).2 hy

theorem mem_period_of {y : PlaneCoord} (hy : y ∈ (dir.region N).strip) (h0 : 0 ≤ y 0)
    (h1 : y 0 < 1) : y ∈ (dir.region N).period := by
  cases dir
  · exact ⟨h0, h1, le_of_lt hy⟩
  · exact ⟨h0, h1, le_of_lt hy⟩

theorem redPeriod_mem_period {y : PlaneCoord} (hy : y ∈ (dir.region N).strip) :
    redPeriod y ∈ (dir.region N).period := by
  refine mem_period_of (mem_strip_redPeriod hy) ?_ ?_
  · rw [redPeriod_zero]
    exact Int.fract_nonneg _
  · rw [redPeriod_zero]
    exact Int.fract_lt_one _

/-- A property holding almost everywhere on one period holds almost everywhere after reduction. -/
theorem ae_strip_of_period {Q : PlaneCoord → Prop}
    (h : ∀ᵐ z ∂volume.restrict (dir.region N).period, Q z) :
    ∀ᵐ y ∂volume.restrict (dir.region N).strip, Q (redPeriod y) := by
  set bad := {z : PlaneCoord | z ∈ (dir.region N).strip ∧ 0 ≤ z 0 ∧ z 0 < 1 ∧ ¬Q z} with hbad
  have h0 : volume bad = 0 := by
    refine measure_mono_null (t := {z | ¬Q z} ∩ (dir.region N).period)
      (fun z hz => ⟨hz.2.2.2, mem_period_of hz.1 hz.2.1 hz.2.2.1⟩) ?_
    exact nonpos_iff_eq_zero.1 ((Measure.le_restrict_apply _ _).trans (ae_iff.1 h).le)
  rw [ae_restrict_iff' (dir.region N).isOpen_strip.measurableSet, ae_iff]
  refine measure_mono_null
    (t := ⋃ n : ℤ, (fun z : PlaneCoord => z + (-(n : ℝ)) • planeDir 0) ⁻¹' bad)
    (fun y hy => ?_) (measure_iUnion_null fun n => (measure_preimage_add_right _ _ _).trans h0)
  rw [Set.mem_setOf_eq, Classical.not_imp] at hy
  obtain ⟨hs, hq⟩ := hy
  refine Set.mem_iUnion.2 ⟨⌊y 0⌋, ?_⟩
  show y + (-(⌊y 0⌋ : ℝ)) • planeDir 0 ∈ bad
  rw [← redPeriod_eq_add]
  refine ⟨mem_strip_redPeriod hs, ?_, ?_, hq⟩
  · rw [redPeriod_zero]
    exact Int.fract_nonneg _
  · rw [redPeriod_zero]
    exact Int.fract_lt_one _

theorem ae_eq_redPeriod {f : PlaneCoord → ℝ} (hf : IsEndPeriodic (dir.region N) f) :
    ∀ᵐ y ∂volume.restrict (dir.region N).strip, f (redPeriod y) = f y := by
  filter_upwards [ae_all_iff.2 fun n : ℤ => ae_periodic_int hf n] with y h
  have e : redPeriod y = y + ((-⌊y 0⌋ : ℤ) : ℝ) • planeDir 0 := by
    rw [redPeriod_eq_add, Int.cast_neg]
  rw [e]
  exact h _

/-- Integrals over a compact subset of the strip are controlled by one period. -/
theorem exists_setLIntegral_le {K : Set PlaneCoord} (hK : IsCompact K)
    (hKs : K ⊆ (dir.region N).strip) :
    ∃ M : ℕ, ∀ h : PlaneCoord → ℝ≥0∞,
      ∫⁻ y in K, h (redPeriod y) ≤ M * ∫⁻ y in (dir.region N).period, h y := by
  have h0 : Continuous fun y : PlaneCoord => y 0 :=
    (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
  obtain ⟨R, hR⟩ := (hK.image h0.norm).bddAbove
  set I := Finset.Icc (-(⌈R⌉ + 1)) (⌈R⌉ + 1) with hI
  refine ⟨I.card, fun h => ?_⟩
  set A : I → Set PlaneCoord := fun n => K ∩ {y | ⌊y 0⌋ = (n : ℤ)} with hA
  have hAm : ∀ n, MeasurableSet (A n) := fun n =>
    hK.isClosed.measurableSet.inter
      ((Int.measurable_floor.comp h0.measurable) (measurableSet_singleton (n : ℤ)))
  have hcov : K ⊆ ⋃ n, A n := by
    intro y hy
    have hb : |y 0| ≤ R := hR ⟨y, hy, rfl⟩
    have hb' := abs_le.1 hb
    have hRc := Int.le_ceil R
    have h1 : -(⌈R⌉ + 1) ≤ ⌊y 0⌋ := by
      refine Int.le_floor.2 ?_
      push_cast
      linarith [hb'.1]
    have h2 : ⌊y 0⌋ ≤ ⌈R⌉ + 1 := by
      have : (⌊y 0⌋ : ℝ) ≤ (⌈R⌉ : ℝ) + 1 := (Int.floor_le _).trans (by linarith [hb'.2])
      exact_mod_cast this
    exact Set.mem_iUnion.2 ⟨⟨⌊y 0⌋, Finset.mem_Icc.2 ⟨h1, h2⟩⟩, hy, rfl⟩
  have hn : ∀ n, ∫⁻ y in A n, h (redPeriod y) ≤ ∫⁻ y in (dir.region N).period, h y := by
    intro n
    set c : PlaneCoord := (-((n : ℤ) : ℝ)) • planeDir 0 with hc
    have e : ∀ y ∈ A n, redPeriod y = y + c := by
      intro y hy
      have hy2 : ⌊y 0⌋ = (n : ℤ) := hy.2
      rw [redPeriod_eq_add, hc, hy2]
    have hsub : A n ⊆ (fun y => y + c) ⁻¹' (dir.region N).period := fun y hy => by
      show y + c ∈ (dir.region N).period
      rw [← e y hy]
      exact redPeriod_mem_period (hKs hy.1)
    calc ∫⁻ y in A n, h (redPeriod y) = ∫⁻ y in A n, h (y + c) :=
          setLIntegral_congr_fun (hAm n)
            (Eventually.of_forall fun y hy => by rw [e y hy])
      _ ≤ ∫⁻ y in (fun y => y + c) ⁻¹' (dir.region N).period, h (y + c) := lintegral_mono_set hsub
      _ = ∫⁻ y in (dir.region N).period, h y :=
          (measurePreserving_add_right volume c).setLIntegral_comp_preimage_emb
            (MeasurableEquiv.addRight c).measurableEmbedding h _
  calc ∫⁻ y in K, h (redPeriod y) ≤ ∫⁻ y in ⋃ n, A n, h (redPeriod y) := lintegral_mono_set hcov
    _ ≤ ∫⁻ y, h (redPeriod y) ∂Measure.sum (fun n => volume.restrict (A n)) :=
        lintegral_mono' Measure.restrict_iUnion_le le_rfl
    _ = ∑' n, ∫⁻ y in A n, h (redPeriod y) := lintegral_sum_measure _ _
    _ = ∑ n, ∫⁻ y in A n, h (redPeriod y) := tsum_fintype _
    _ ≤ ∑ _n : I, ∫⁻ y in (dir.region N).period, h y := Finset.sum_le_sum fun n _ => hn n
    _ = I.card * ∫⁻ y in (dir.region N).period, h y := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]

/-! ### Weak derivatives of limits -/

theorem tendsto_pairing {U : Set PlaneCoord} (hU : IsOpen U) {a : ℕ → PlaneCoord → ℝ}
    {A ψ : PlaneCoord → ℝ} (hψ : IsChartTestFunction U ψ)
    (ha : ∀ n, LocallyIntegrableOn (a n) U volume) (hA : LocallyIntegrableOn A U volume)
    (h : ∀ K, IsCompact K → K ⊆ U →
      Tendsto (fun n => eLpNorm (a n - A) 2 (volume.restrict K)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x in U, a n x * ψ x) atTop (𝓝 (∫ x in U, A x * ψ x)) := by
  set K := tsupport ψ with hKd
  have hK : IsCompact K := hψ.2.1
  have hKU : K ⊆ U := hψ.2.2
  obtain ⟨C, hC⟩ := hψ.2.1.exists_bound_of_continuous (hψ.1 0).continuous
  refine tendsto_integral_of_L1 _ (hψ.integrableOn_mul hU hA)
    (Eventually.of_forall fun n => hψ.integrableOn_mul hU (ha n)) ?_
  have hbound : ∀ n, ∫⁻ x in U, ‖a n x * ψ x - A x * ψ x‖₊ ≤
      ENNReal.ofReal C * (eLpNorm (a n - A) 2 (volume.restrict K) *
        volume.restrict K univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)) := by
    intro n
    have hm : AEStronglyMeasurable (a n - A) (volume.restrict K) :=
      ((ha n).aestronglyMeasurable.sub hA.aestronglyMeasurable).mono_measure
        (Measure.restrict_mono hKU le_rfl)
    have hpt : ∀ x, (‖a n x * ψ x - A x * ψ x‖₊ : ℝ≥0∞) ≤
        K.indicator (fun x => ENNReal.ofReal C * ‖(a n - A) x‖₊) x := by
      intro x
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx, ← sub_mul, nnnorm_mul, ENNReal.coe_mul, mul_comm]
        refine mul_le_mul' ?_ le_rfl
        rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm]
        exact ENNReal.ofReal_le_ofReal (hC x)
      · have h0 : ψ x = 0 := image_eq_zero_of_nmem_tsupport hx
        simp [indicator_of_not_mem hx, h0]
    calc ∫⁻ x in U, ‖a n x * ψ x - A x * ψ x‖₊
        ≤ ∫⁻ x in U, K.indicator (fun x => ENNReal.ofReal C * ‖(a n - A) x‖₊) x :=
          lintegral_mono hpt
      _ = ∫⁻ x in K, ENNReal.ofReal C * ‖(a n - A) x‖₊ := by
          rw [lintegral_indicator hK.isClosed.measurableSet,
            Measure.restrict_restrict hK.isClosed.measurableSet, inter_eq_left.2 hKU]
      _ = ENNReal.ofReal C * eLpNorm (a n - A) 1 (volume.restrict K) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            eLpNorm_one_eq_lintegral_enorm]
          rfl
      _ ≤ _ := mul_le_mul' le_rfl
          (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num) hm)
  have hfin : volume.restrict K univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) ≠ ⊤ := by
    refine ENNReal.rpow_ne_top_of_nonneg (by norm_num) ?_
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top.ne
  have h1 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C)
    (ENNReal.Tendsto.mul_const (h K hK hKU) (Or.inr hfin)) (Or.inr ENNReal.ofReal_ne_top)
  rw [zero_mul, mul_zero] at h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le _) hbound

theorem weakDeriv_of_tendsto {U : Set PlaneCoord} (hU : IsOpen U) {v : PlaneCoord}
    {f g : ℕ → PlaneCoord → ℝ} {F G : PlaneCoord → ℝ}
    (h : ∀ n, chartWeakDeriv U v (f n) (g n)) (hF : LocallyIntegrableOn F U volume)
    (hG : LocallyIntegrableOn G U volume)
    (hfl : ∀ K, IsCompact K → K ⊆ U →
      Tendsto (fun n => eLpNorm (f n - F) 2 (volume.restrict K)) atTop (𝓝 0))
    (hgl : ∀ K, IsCompact K → K ⊆ U →
      Tendsto (fun n => eLpNorm (g n - G) 2 (volume.restrict K)) atTop (𝓝 0)) :
    chartWeakDeriv U v F G := by
  refine ⟨hF, hG, fun φ hφ => ?_⟩
  have h1 := tendsto_pairing hU (test_fderiv hφ v) (fun n => (h n).1) hF hfl
  have h2 := (tendsto_pairing hU hφ (fun n => (h n).2.1) hG hgl).neg
  exact tendsto_nhds_unique h1 (h2.congr fun n => ((h n).2.2 φ hφ).symm)

theorem weakDeriv_congr {U : Set PlaneCoord} (hU : IsOpen U) {v : PlaneCoord}
    {f f' g : PlaneCoord → ℝ} (h : chartWeakDeriv U v f g)
    (hf : f =ᵐ[volume.restrict U] f') : chartWeakDeriv U v f' g := by
  refine ⟨?_, h.2.1, fun φ hφ => ?_⟩
  · rw [locallyIntegrableOn_iff hU.isLocallyClosed]
    intro K hKU hK
    exact ((locallyIntegrableOn_iff hU.isLocallyClosed).1 h.1 K hKU hK).congr_fun_ae
      (ae_restrict_of_ae_restrict_of_subset hKU hf)
  · rw [← h.2.2 φ hφ]
    exact integral_congr_ae (hf.symm.mono fun x hx => by simp only [hx])

/-! ### The end norm -/

theorem lintegral_sq_lt_top {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → ℝ}
    (hg : Memℒp g 2 μ) : ∫⁻ x, (‖g x‖₊ : ℝ≥0∞) ^ (2 : ℝ) ∂μ < ⊤ := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have h := lintegral_nnnorm_rpow_eq μ exponentTwo g
  rw [h2] at h
  rw [h]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hg.eLpNorm_ne_top

theorem memLp_of_lintegral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → ℝ}
    (hm : AEStronglyMeasurable g μ) (h : ∫⁻ x, (‖g x‖₊ : ℝ≥0∞) ^ (2 : ℝ) ∂μ < ⊤) :
    Memℒp g 2 μ := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  refine ⟨hm, ?_⟩
  have h' := lintegral_nnnorm_rpow_eq μ exponentTwo g
  rw [h2] at h'
  rw [h'] at h
  exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).1 h

theorem endJet_word {f : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ}
    (hG : HasEndWeakJet (dir.region N) k f G) : IsWordJet (dir.region N).strip k f G :=
  fun ab hab => (hG ab hab).1

theorem endJet_memLp (hk : 1 ≤ k) {f : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ}
    (hG : HasEndWeakJet (dir.region N) k f G) {ab : ℕ × ℕ} (hab : ab ∈ chartMultiIndices k) :
    Memℒp (G ab) 2 (volume.restrict (dir.region N).period) :=
  memLp_of_lintegral_sq
    ((jet_aesm (dir.region N).isOpen_strip (endJet_word hG) hk hab).mono_measure
      (period_le_strip dir N)) (hG ab hab).2

theorem endJet_add (hk : 1 ≤ k) {f g : PlaneCoord → ℝ} {F G : ℕ × ℕ → PlaneCoord → ℝ}
    (hF : HasEndWeakJet (dir.region N) k f F) (hG : HasEndWeakJet (dir.region N) k g G) :
    HasEndWeakJet (dir.region N) k (fun x => f x + g x) (fun ab x => F ab x + G ab x) :=
  fun ab hab => ⟨word_add (dir.region N).isOpen_strip _ (hF ab hab).1 (hG ab hab).1,
    lintegral_sq_lt_top ((endJet_memLp hk hF hab).add (endJet_memLp hk hG hab))⟩

theorem endJet_smul (hk : 1 ≤ k) (c : ℝ) {f : PlaneCoord → ℝ} {F : ℕ × ℕ → PlaneCoord → ℝ}
    (hF : HasEndWeakJet (dir.region N) k f F) :
    HasEndWeakJet (dir.region N) k (fun x => c * f x) (fun ab x => c * F ab x) :=
  fun ab hab => ⟨word_smul (dir.region N).isOpen_strip c _ (hF ab hab).1,
    lintegral_sq_lt_top ((endJet_memLp hk hF hab).const_mul c)⟩

theorem endSobolev_zero : IsEndSobolev (dir.region N) k (fun _ => 0) := by
  refine ⟨Eventually.of_forall fun _ => rfl, fun _ _ => 0, fun ab hab => ⟨?_, ?_⟩⟩
  · exact IsWordJet.zero (dir.region N).strip k ab hab
  · exact lintegral_sq_lt_top (Memℒp.zero' (p := 2))

theorem endSobolev_add (hk : 1 ≤ k) {f g : PlaneCoord → ℝ}
    (hf : IsEndSobolev (dir.region N) k f) (hg : IsEndSobolev (dir.region N) k g) :
    IsEndSobolev (dir.region N) k (fun x => f x + g x) := by
  obtain ⟨hfp, F, hF⟩ := hf
  obtain ⟨hgp, G, hG⟩ := hg
  refine ⟨?_, _, endJet_add hk hF hG⟩
  unfold IsEndPeriodic at *
  filter_upwards [hfp, hgp] with y h1 h2
  rw [h1, h2]

theorem endSobolev_smul (hk : 1 ≤ k) (c : ℝ) {f : PlaneCoord → ℝ}
    (hf : IsEndSobolev (dir.region N) k f) :
    IsEndSobolev (dir.region N) k (fun x => c * f x) := by
  obtain ⟨hfp, F, hF⟩ := hf
  refine ⟨?_, _, endJet_smul hk c hF⟩
  unfold IsEndPeriodic at *
  filter_upwards [hfp] with y h1
  rw [h1]

theorem endSobolev_sub (hk : 1 ≤ k) {f g : PlaneCoord → ℝ}
    (hf : IsEndSobolev (dir.region N) k f) (hg : IsEndSobolev (dir.region N) k g) :
    IsEndSobolev (dir.region N) k (fun x => f x - g x) := by
  have h := endSobolev_add hk hf (endSobolev_smul hk (-1) hg)
  simpa only [neg_one_mul, ← sub_eq_add_neg] using h

theorem endNorm_formula (hk : 1 ≤ k) {f : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ}
    (hG : HasEndWeakJet (dir.region N) k f G) :
    endSobolevNorm (dir.region N) k f =
      (∑ ab ∈ chartMultiIndices k,
        (eLpNorm (G ab) 2 (volume.restrict (dir.region N).period)).toReal ^ (2 : ℝ)) ^
        (1 / (2 : ℝ)) := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have h := jetNorm_eq (dir.region N).period k exponentTwo G
    fun ab hab => endJet_memLp hk hG hab
  rw [h2] at h
  rw [endNorm_eq hG]
  refine Eq.trans ?_ h
  simp only [endJetNormPow, chartJetNormPow, h2]

theorem endNorm_nonneg (r : CylinderRegion) (k : ℕ) (f : PlaneCoord → ℝ) :
    0 ≤ endSobolevNorm r k f := ENNReal.toReal_nonneg

theorem endNorm_zero (hk : 1 ≤ k) : endSobolevNorm (dir.region N) k (fun _ => 0) = 0 := by
  have hz : HasEndWeakJet (dir.region N) k (fun _ => 0) (fun _ _ => 0) := fun ab hab =>
    ⟨IsWordJet.zero (dir.region N).strip k ab hab, lintegral_sq_lt_top (Memℒp.zero' (p := 2))⟩
  rw [endNorm_formula hk hz]
  simp [Real.zero_rpow]

theorem endNorm_add_le (hk : 1 ≤ k) {f g : PlaneCoord → ℝ}
    (hf : IsEndSobolev (dir.region N) k f) (hg : IsEndSobolev (dir.region N) k g) :
    endSobolevNorm (dir.region N) k (fun x => f x + g x) ≤
      endSobolevNorm (dir.region N) k f + endSobolevNorm (dir.region N) k g := by
  obtain ⟨-, F, hF⟩ := hf
  obtain ⟨-, G, hG⟩ := hg
  rw [endNorm_formula hk (endJet_add hk hF hG), endNorm_formula hk hF, endNorm_formula hk hG]
  refine le_trans (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg
      ENNReal.toReal_nonneg _) (Finset.sum_le_sum fun ab hab => ?_) (by norm_num))
    (Real.Lp_add_le_of_nonneg (chartMultiIndices k) (by norm_num : (1 : ℝ) ≤ 2)
      (fun _ _ => ENNReal.toReal_nonneg) (fun _ _ => ENNReal.toReal_nonneg))
  refine Real.rpow_le_rpow ENNReal.toReal_nonneg ?_ (by norm_num)
  have h1 := endJet_memLp hk hF hab
  have h2 := endJet_memLp hk hG hab
  rw [← ENNReal.toReal_add h1.eLpNorm_ne_top h2.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h1.eLpNorm_ne_top, h2.eLpNorm_ne_top⟩)
    (eLpNorm_add_le h1.1 h2.1 (by norm_num))

theorem endNorm_smul (hk : 1 ≤ k) (c : ℝ) {f : PlaneCoord → ℝ}
    (hf : IsEndSobolev (dir.region N) k f) :
    endSobolevNorm (dir.region N) k (fun x => c * f x) =
      |c| * endSobolevNorm (dir.region N) k f := by
  obtain ⟨-, F, hF⟩ := hf
  rw [endNorm_formula hk (endJet_smul hk c hF), endNorm_formula hk hF]
  have e : ∀ ab ∈ chartMultiIndices k,
      (eLpNorm (fun x => c * F ab x) 2 (volume.restrict (dir.region N).period)).toReal ^ (2 : ℝ) =
      |c| ^ (2 : ℝ) *
        (eLpNorm (F ab) 2 (volume.restrict (dir.region N).period)).toReal ^ (2 : ℝ) := by
    intro ab _
    have e1 : (fun x => c * F ab x) = c • F ab := rfl
    rw [e1, eLpNorm_const_smul, ENNReal.toReal_mul, Real.mul_rpow ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg]
    simp
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum, Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _)
    (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg ENNReal.toReal_nonneg _),
    ← Real.rpow_mul (abs_nonneg _)]
  norm_num

theorem eLpNorm_le_endNorm (hk : 1 ≤ k) {f : PlaneCoord → ℝ}
    (hf : IsEndSobolev (dir.region N) k f) :
    eLpNorm f 2 (volume.restrict (dir.region N).period) ≤
      ENNReal.ofReal (endSobolevNorm (dir.region N) k f) := by
  obtain ⟨-, F, hF⟩ := hf
  have h00 := zero_mem_multiIndices k
  have h0 : f =ᵐ[volume.restrict (dir.region N).strip] F (0, 0) := (hF _ h00).1
  have h0' : f =ᵐ[volume.restrict (dir.region N).period] F (0, 0) :=
    h0.filter_mono (ae_mono (period_le_strip dir N))
  have hm := endJet_memLp hk hF h00
  have hb := (endNorm_jet hF fun ab hab => (endJet_memLp hk hF hab).1).1 (0, 0) h00
  rw [eLpNorm_congr_ae h0', ← ENNReal.ofReal_toReal hm.eLpNorm_ne_top]
  exact ENNReal.ofReal_le_ofReal hb

/-! ### Completeness -/

theorem end_complete (hk : 1 ≤ k) (f : ℕ → PlaneCoord → ℝ)
    (hf : ∀ n, IsEndSobolev (dir.region N) k (f n))
    (hc : ∀ ε : ℝ, 0 < ε → ∃ M, ∀ m n, M ≤ m → M ≤ n →
      endSobolevNorm (dir.region N) k (fun x => f m x - f n x) < ε) :
    ∃ g, IsEndSobolev (dir.region N) k g ∧
      Tendsto (fun n => endSobolevNorm (dir.region N) k (fun x => f n x - g x)) atTop (𝓝 0) := by
  set μ := volume.restrict (dir.region N).period with hμ
  set S := (dir.region N).strip with hS
  have hSo : IsOpen S := (dir.region N).isOpen_strip
  have hfp : ∀ n, IsEndPeriodic (dir.region N) (f n) := fun n => (hf n).1
  choose J hJ using fun n => (hf n).2
  have hL : ∀ n ab, ab ∈ chartMultiIndices k → Memℒp (J n ab) 2 μ := fun n ab hab =>
    endJet_memLp hk (hJ n) hab
  have hJper : ∀ n ab, ab ∈ chartMultiIndices k →
      ∀ᵐ y ∂volume.restrict S, J n ab (redPeriod y) = J n ab y := by
    intro n ab hab
    refine ae_eq_redPeriod (f := J n ab) ?_
    refine IsWordJet.periodic hSo (endJet_word (hJ n)) (planeDir 0) (fun x => ?_) (hfp n) hab
    have h := strip_add_dir_zero (dir.region N) x 1
    rwa [one_smul] at h
  haveI : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hlim : ∀ ab, ∃ B : PlaneCoord → ℝ, StronglyMeasurable B ∧ (ab ∈ chartMultiIndices k →
      Memℒp B 2 μ ∧ Tendsto (fun n => eLpNorm (J n ab - B) 2 μ) atTop (𝓝 0)) := by
    intro ab
    by_cases hab : ab ∈ chartMultiIndices k
    swap
    · exact ⟨0, stronglyMeasurable_zero, fun h => absurd h hab⟩
    let A : ℕ → Lp ℝ 2 μ := fun n => (hL n ab hab).toLp _
    have hA : CauchySeq A := by
      refine Metric.cauchySeq_iff.2 fun ε hε => ?_
      obtain ⟨M, hM⟩ := hc ε hε
      refine ⟨M, fun m hm n hn => lt_of_le_of_lt ?_ (hM m n hm hn)⟩
      have hd : HasEndWeakJet (dir.region N) k (fun x => f m x - f n x)
          (fun ab x => J m ab x - J n ab x) := by
        have h := endJet_add hk (hJ m) (endJet_smul hk (-1) (hJ n))
        simpa only [neg_one_mul, ← sub_eq_add_neg] using h
      have hb := (endNorm_jet hd fun ab hab => (endJet_memLp hk hd hab).1).1 ab hab
      refine le_trans (le_of_eq ?_) hb
      rw [Lp.dist_def]
      congr 1
      exact eLpNorm_congr_ae ((hL m ab hab).coeFn_toLp.sub (hL n ab hab).coeFn_toLp)
    obtain ⟨B, hB⟩ := cauchySeq_tendsto_of_complete hA
    refine ⟨B, Lp.stronglyMeasurable B, fun _ => ⟨Lp.memℒp B, ?_⟩⟩
    have h := (Lp.tendsto_Lp_iff_tendsto_ℒp' A B).1 hB
    refine h.congr fun n => ?_
    exact eLpNorm_congr_ae ((hL n ab hab).coeFn_toLp.sub (EventuallyEq.refl _ _))
  choose B hBm hB using hlim
  set F : ℕ × ℕ → PlaneCoord → ℝ := fun ab y => B ab (redPeriod y) with hF
  have hFm : ∀ ab, StronglyMeasurable (F ab) := fun ab =>
    (hBm ab).comp_measurable measurable_redPeriod
  have hFB : ∀ ab, F ab =ᵐ[μ] B ab := by
    intro ab
    refine (ae_restrict_iff' ?_).2 (Eventually.of_forall fun y hy => ?_)
    · have h0 : Measurable fun y : PlaneCoord => y 0 :=
        ((EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurable
      have h1 : Measurable fun y : PlaneCoord => y 1 :=
        ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurable
      cases dir
      · exact (measurableSet_le measurable_const h0).inter
          ((measurableSet_lt h0 measurable_const).inter (measurableSet_le measurable_const h1))
      · exact (measurableSet_le measurable_const h0).inter
          ((measurableSet_lt h0 measurable_const).inter (measurableSet_le h1 measurable_const))
    · have h : 0 ≤ y 0 ∧ y 0 < 1 := by
        cases dir
        · exact ⟨hy.1, hy.2.1⟩
        · exact ⟨hy.1, hy.2.1⟩
      simp only [hF, redPeriod_of_mem h.1 h.2]
  have hFL : ∀ ab ∈ chartMultiIndices k, Memℒp (F ab) 2 μ := fun ab hab =>
    (hB ab hab).1.ae_eq (hFB ab).symm
  have hconv : ∀ ab ∈ chartMultiIndices k,
      Tendsto (fun n => eLpNorm (J n ab - F ab) 2 μ) atTop (𝓝 0) := fun ab hab =>
    (hB ab hab).2.congr fun n =>
      eLpNorm_congr_ae ((EventuallyEq.refl _ _).sub (hFB ab).symm)
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hsq : ∀ (ν : Measure PlaneCoord) (g : PlaneCoord → ℝ),
      ∫⁻ x, (‖g x‖₊ : ℝ≥0∞) ^ (2 : ℝ) ∂ν = eLpNorm g 2 ν ^ (2 : ℝ) := by
    intro ν g
    have h := lintegral_nnnorm_rpow_eq ν exponentTwo g
    rwa [h2] at h
  have hK : ∀ ab ∈ chartMultiIndices k, ∀ K, IsCompact K → K ⊆ S →
      Memℒp (F ab) 2 (volume.restrict K) ∧
        Tendsto (fun n => eLpNorm (J n ab - F ab) 2 (volume.restrict K)) atTop (𝓝 0) := by
    intro ab hab K hKc hKS
    obtain ⟨M, hM⟩ := exists_setLIntegral_le hKc hKS
    refine ⟨?_, ?_⟩
    · refine memLp_of_lintegral_sq (hFm ab).aestronglyMeasurable ?_
      have e : ∀ y, (‖F ab y‖₊ : ℝ≥0∞) ^ (2 : ℝ) =
          (fun z => (‖F ab z‖₊ : ℝ≥0∞) ^ (2 : ℝ)) (redPeriod y) := by
        intro y
        have h : F ab (redPeriod y) = F ab y := by
          have h0 : 0 ≤ redPeriod y 0 := by
            rw [redPeriod_zero]
            exact Int.fract_nonneg _
          have h1 : redPeriod y 0 < 1 := by
            rw [redPeriod_zero]
            exact Int.fract_lt_one _
          simp only [hF, redPeriod_of_mem h0 h1]
        simp only [h]
      rw [lintegral_congr e]
      exact (hM _).trans_lt (ENNReal.mul_lt_top (ENNReal.natCast_lt_top M)
        (lintegral_sq_lt_top (hFL ab hab)))
    · have hle : ∀ n, eLpNorm (J n ab - F ab) 2 (volume.restrict K) ^ (2 : ℝ) ≤
          M * eLpNorm (J n ab - F ab) 2 μ ^ (2 : ℝ) := by
        intro n
        rw [← hsq, ← hsq]
        have e : (fun y => (‖(J n ab - F ab) y‖₊ : ℝ≥0∞) ^ (2 : ℝ)) =ᵐ[volume.restrict K]
            fun y => (fun z => (‖(J n ab - F ab) z‖₊ : ℝ≥0∞) ^ (2 : ℝ)) (redPeriod y) := by
          refine ae_restrict_of_ae_restrict_of_subset hKS ((hJper n ab hab).mono fun y hy => ?_)
          have h0 : 0 ≤ redPeriod y 0 := by
            rw [redPeriod_zero]
            exact Int.fract_nonneg _
          have h1 : redPeriod y 0 < 1 := by
            rw [redPeriod_zero]
            exact Int.fract_lt_one _
          have hFr : F ab (redPeriod y) = F ab y := by simp only [hF, redPeriod_of_mem h0 h1]
          simp only [Pi.sub_apply, hy, hFr]
        rw [lintegral_congr_ae e]
        exact hM _
      have h0 : Tendsto (fun n => (M : ℝ≥0∞) * eLpNorm (J n ab - F ab) 2 μ ^ (2 : ℝ))
          atTop (𝓝 0) := by
        have h := ENNReal.Tendsto.const_mul (a := (M : ℝ≥0∞))
          ((hconv ab hab).ennrpow_const 2) (Or.inr (ENNReal.natCast_ne_top M))
        rwa [ENNReal.zero_rpow_of_pos (by norm_num), mul_zero] at h
      have h1 : Tendsto (fun n => eLpNorm (J n ab - F ab) 2 (volume.restrict K) ^ (2 : ℝ))
          atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le _) hle
      have h3 := h1.ennrpow_const (1 / 2 : ℝ)
      rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h3
      refine h3.congr fun n => ?_
      rw [← ENNReal.rpow_mul]
      norm_num
  have hFloc : ∀ ab ∈ chartMultiIndices k, LocallyIntegrableOn (F ab) S volume := by
    intro ab hab
    rw [locallyIntegrableOn_iff hSo.isLocallyClosed]
    intro K hKS hKc
    haveI : IsFiniteMeasure (volume.restrict K) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact hKc.measure_lt_top⟩
    exact (hK ab hab K hKc hKS).1.integrable (by norm_num)
  have edge : ∀ ab ∈ chartMultiIndices k, ∀ cd ∈ chartMultiIndices k, ∀ v,
      chartDirectionWord cd = v :: chartDirectionWord ab →
      chartWeakDeriv S v (F ab) (F cd) := by
    intro ab hab cd hcd v hw
    refine weakDeriv_of_tendsto hSo (f := fun n => J n ab) (g := fun n => J n cd) (fun n => ?_)
      (hFloc ab hab) (hFloc cd hcd) (fun K hKc hKS => (hK ab hab K hKc hKS).2)
      (fun K hKc hKS => (hK cd hcd K hKc hKS).2)
    have hd := endJet_word (hJ n) cd hcd
    rw [hw] at hd
    obtain ⟨h, hh, hder⟩ := hd
    exact weakDeriv_congr hSo hder
      (weakWordUnique_ae S hSo _ _ _ _ _ EventuallyEq.rfl hh (endJet_word (hJ n) ab hab))
  have index_mem : ∀ ab : ℕ × ℕ, ab ∈ chartMultiIndices k ↔ ab.1 + ab.2 ≤ k := by
    intro ab
    simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  have words : ∀ a b : ℕ, a + b ≤ k → chartWeakDerivMulti S (a, b) (F (0, 0)) (F (a, b)) := by
    intro a
    induction a with
    | zero =>
      intro b
      induction b with
      | zero => exact fun _ => EventuallyEq.rfl
      | succ b ih =>
        intro h
        have hb : 0 + b ≤ k := by omega
        have hw : chartDirectionWord (0, b + 1) = planeDir 1 :: chartDirectionWord (0, b) := by
          simp [chartDirectionWord, List.replicate_succ]
        unfold chartWeakDerivMulti
        rw [hw]
        exact ⟨F (0, b), ih hb, edge _ ((index_mem _).2 hb) _ ((index_mem _).2 h) _ hw⟩
    | succ a ih =>
      intro b h
      have ha : a + b ≤ k := by omega
      have hw : chartDirectionWord (a + 1, b) = planeDir 0 :: chartDirectionWord (a, b) := by
        simp [chartDirectionWord, List.replicate_succ]
      unfold chartWeakDerivMulti
      rw [hw]
      exact ⟨F (a, b), ih b ha, edge _ ((index_mem _).2 ha) _ ((index_mem _).2 h) _ hw⟩
  have hjet : HasEndWeakJet (dir.region N) k (F (0, 0)) F := fun ab hab =>
    ⟨words ab.1 ab.2 ((index_mem ab).1 hab), lintegral_sq_lt_top (hFL ab hab)⟩
  have hper : IsEndPeriodic (dir.region N) (F (0, 0)) :=
    Eventually.of_forall fun y => by simp only [hF, redPeriod_add]
  refine ⟨F (0, 0), ⟨hper, F, hjet⟩, ?_⟩
  have hd : ∀ n, HasEndWeakJet (dir.region N) k (fun x => f n x - F (0, 0) x)
      (fun ab x => J n ab x - F ab x) := by
    intro n
    have h := endJet_add hk (hJ n) (endJet_smul hk (-1) hjet)
    simpa only [neg_one_mul, ← sub_eq_add_neg] using h
  have hsum : Tendsto (fun n => ∑ ab ∈ chartMultiIndices k,
      (eLpNorm (fun x => J n ab x - F ab x) 2 μ).toReal) atTop (𝓝 0) := by
    have h : ∀ ab ∈ chartMultiIndices k,
        Tendsto (fun n => (eLpNorm (fun x => J n ab x - F ab x) 2 μ).toReal) atTop (𝓝 0) := by
      intro ab hab
      have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hconv ab hab)
      exact h
    simpa only [Finset.sum_const_zero] using tendsto_finset_sum (chartMultiIndices k) h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => endNorm_nonneg _ _ _)
    fun n => (endNorm_jet (hd n) fun ab hab => (endJet_memLp hk (hd n) hab).1).2

theorem end_exists_ae_subseq (hk : 1 ≤ k) {f : ℕ → PlaneCoord → ℝ} {g : PlaneCoord → ℝ}
    (hf : ∀ n, IsEndSobolev (dir.region N) k (f n)) (hg : IsEndSobolev (dir.region N) k g)
    (h : Tendsto (fun n => endSobolevNorm (dir.region N) k (fun x => f n x - g x)) atTop (𝓝 0)) :
    ∃ ms : ℕ → ℕ, StrictMono ms ∧ ∀ᵐ y ∂volume.restrict (dir.region N).strip,
      Tendsto (fun m => f (ms m) y) atTop (𝓝 (g y)) := by
  set μ := volume.restrict (dir.region N).period with hμ
  have haesm : ∀ φ : PlaneCoord → ℝ, IsEndSobolev (dir.region N) k φ →
      AEStronglyMeasurable φ μ := by
    intro φ hφ
    obtain ⟨-, G, hG⟩ := hφ
    have h00 := zero_mem_multiIndices k
    have h0 : φ =ᵐ[volume.restrict (dir.region N).strip] G (0, 0) := (hG _ h00).1
    exact (endJet_memLp hk hG h00).1.congr (h0.filter_mono (ae_mono (period_le_strip dir N))).symm
  have h' := ENNReal.tendsto_ofReal h
  rw [ENNReal.ofReal_zero] at h'
  obtain ⟨ms, hms, hae⟩ := exists_ae_subseq_of_eLpNorm (μ := μ) (fun n => haesm _ (hf n))
    (haesm _ hg) (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h'
      (fun _ => zero_le _) fun n => eLpNorm_le_endNorm hk (endSobolev_sub hk (hf n) hg))
  refine ⟨ms, hms, ?_⟩
  filter_upwards [ae_strip_of_period hae,
    ae_all_iff.2 fun n => ae_eq_redPeriod (hf n).1, ae_eq_redPeriod hg.1] with y h1 h2 h3
  rw [← h3]
  exact h1.congr fun m => h2 (ms m)

end ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded
end
