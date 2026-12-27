import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.KernelRange.Symmetry
import ImplicitAtlas.Impl.Full.EL.SobolevChartEmbedding.Mollifier

/-!
# The estimate on the cylinder for weak solutions

Convolution with the plane mollifier preserves periodicity and commutes with weak derivatives, and
converges in `L²` of one period; hence the smooth estimate holds for weak `H¹` functions with
compact support in `s`.
-/

noncomputable section
namespace ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.KernelRange
open ImplicitAtlas.Full.EL MeasureTheory Filter Set Matrix Metric
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.Mollifier
open scoped ENNReal Topology ContDiff Convolution

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A periodic function on the cylinder, supported in `|s| < R`, square integrable on a period. -/
structure Cyl2 (R : ℝ) (h : PlaneCoord → ℝ) : Prop where
  meas : AEStronglyMeasurable h volume
  periodic : ∀ᵐ y : PlaneCoord, h (y + planeDir 0) = h y
  support : ∀ᵐ y : PlaneCoord, R ≤ |y 1| → h y = 0
  sq : IntegrableOn (fun y => h y ^ 2) strip01

theorem abs_coord_le (y : PlaneCoord) (i : Fin 2) : |y i| ≤ ‖y‖ := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  have := Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)
  simpa [Real.norm_eq_abs, sq_abs] using this

theorem ae_shift {p : PlaneCoord → Prop} (h : ∀ᵐ y : PlaneCoord, p y) (c : PlaneCoord) :
    ∀ᵐ y : PlaneCoord, p (y + c) :=
  (measurePreserving_add_right volume c).quasiMeasurePreserving.ae h

theorem Cyl2.periodic_int {R : ℝ} {h : PlaneCoord → ℝ} (hh : Cyl2 R h) (k : ℤ) :
    ∀ᵐ y : PlaneCoord, h (y + (k:ℝ) • planeDir 0) = h y := by
  induction k using Int.induction_on with
  | hz => exact Eventually.of_forall fun y => by simp
  | hp n ih =>
    filter_upwards [ih, ae_shift hh.periodic (((n:ℤ):ℝ) • planeDir 0)] with y a b
    have e : y + ((((n:ℤ) + 1 : ℤ)) : ℝ) • planeDir 0 = y + ((n:ℤ):ℝ) • planeDir 0 + planeDir 0 := by
      push_cast
      rw [add_smul, one_smul, add_assoc]
    rw [e, b, a]
  | hn n ih =>
    have h1 := ae_shift hh.periodic (((-(n:ℤ) - 1 : ℤ) : ℝ) • planeDir 0)
    filter_upwards [ih, h1] with y a b
    have e : y + ((-(n:ℤ) - 1 : ℤ) : ℝ) • planeDir 0 + planeDir 0 =
        y + ((-(n:ℤ) : ℤ) : ℝ) • planeDir 0 := by
      push_cast
      rw [sub_smul, one_smul]
      abel
    rw [e, a] at b
    exact b.symm

theorem Cyl2.sq_cell {R : ℝ} {h : PlaneCoord → ℝ} (hh : Cyl2 R h) (k : ℤ) :
    IntegrableOn (fun y => h y ^ 2) {y : PlaneCoord | y 0 ∈ Ico (k:ℝ) (k+1)} := by
  set c : PlaneCoord := (k:ℝ) • planeDir 0 with hc
  have e : (fun y : PlaneCoord => y + c) ⁻¹' {y : PlaneCoord | y 0 ∈ Ico (k:ℝ) (k+1)} =
      strip01 := by
    ext y
    have : (y + c) 0 = y 0 + k := by
      simp [hc, planeDir, EuclideanSpace.single_apply]
    simp only [mem_preimage, mem_setOf_eq, strip01, this, mem_Ico]
    constructor
    · rintro ⟨a, b⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨a, b⟩
      exact ⟨by linarith, by linarith⟩
  have m := measurePreserving_add_right (volume : Measure PlaneCoord) c
  refine (m.integrableOn_comp_preimage (MeasurableEquiv.addRight c).measurableEmbedding).1 ?_
  rw [e]
  refine hh.sq.congr ?_
  refine ae_restrict_of_ae ?_
  filter_upwards [hh.periodic_int k] with y hy
  simp only [Function.comp, hc, hy]

theorem Cyl2.sq_box {R : ℝ} {h : PlaneCoord → ℝ} (hh : Cyl2 R h) (n : ℕ) :
    IntegrableOn (fun y => h y ^ 2) {y : PlaneCoord | y 0 ∈ Ico (-(n:ℝ)) n} := by
  have hU : IntegrableOn (fun y => h y ^ 2)
      (⋃ k ∈ Finset.Ico (-(n:ℤ)) n, {y : PlaneCoord | y 0 ∈ Ico (k:ℝ) (k+1)}) := by
    rw [integrableOn_finset_iUnion]
    exact fun k _ => hh.sq_cell k
  refine hU.mono_set fun y hy => ?_
  simp only [mem_iUnion, mem_setOf_eq, exists_prop, Finset.mem_Ico]
  refine ⟨⌊y 0⌋, ⟨?_, ?_⟩, Int.floor_le _, Int.lt_floor_add_one _⟩
  · exact Int.le_floor.2 (by push_cast; exact hy.1)
  · exact Int.floor_lt.2 (by push_cast; exact hy.2)

theorem Cyl2.memℒp_on {R : ℝ} {h : PlaneCoord → ℝ} (hh : Cyl2 R h) {s : Set PlaneCoord} (n : ℕ)
    (hs : s ⊆ {y : PlaneCoord | y 0 ∈ Ico (-(n:ℝ)) n}) : Memℒp h 2 (volume.restrict s) :=
  (memℒp_two_iff_integrable_sq hh.meas.restrict).2 ((hh.sq_box n).mono_set hs)

theorem Cyl2.memℒp {R : ℝ} {h : PlaneCoord → ℝ} (hh : Cyl2 R h) :
    Memℒp h 2 (volume.restrict strip01) :=
  (memℒp_two_iff_integrable_sq hh.meas.restrict).2 hh.sq

theorem Cyl2.locInt {R : ℝ} {h : PlaneCoord → ℝ} (hh : Cyl2 R h) : LocallyIntegrable h volume := by
  refine locallyIntegrable_iff.2 fun K hK => ?_
  obtain ⟨M, hM⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨n, hn⟩ := exists_nat_gt M
  have hsub : K ⊆ {y : PlaneCoord | y 0 ∈ Ico (-(n:ℝ)) n} := by
    intro y hy
    have h1 : ‖y‖ ≤ M := by simpa using hM hy
    have h2 := abs_le.1 ((abs_coord_le y 0).trans h1)
    exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
  haveI : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  exact (hh.memℒp_on n hsub).integrable one_le_two

/-! ### Convolution with the mollifier -/

def conv (ε : ℝ) (h : PlaneCoord → ℝ) (x : PlaneCoord) : ℝ := ∫ y, h y * mollKer ε (x - y)

theorem conv_smooth {ε : ℝ} (hε : 0 < ε) {h : PlaneCoord → ℝ} (hl : LocallyIntegrable h volume) :
    ContDiff ℝ ∞ (conv ε h) :=
  contDiff_infty.2 fun n =>
    (mollKer_compactSupport hε).contDiff_convolution_right (n := (n : ℕ∞))
      (ContinuousLinearMap.mul ℝ ℝ) hl (mollKer_contDiff ε n)

theorem conv_deriv {ε : ℝ} (hε : 0 < ε) {v : PlaneCoord} {g g' : PlaneCoord → ℝ}
    (h : chartWeakDeriv univ v g g') (hgl : LocallyIntegrable g volume) (x : PlaneCoord) :
    fderiv ℝ (conv ε g) x v = conv ε g' x := by
  have hK1 : ContDiff ℝ 1 (mollKer ε) := by
    have := mollKer_contDiff ε 1
    simpa using this
  have hd := (mollKer_compactSupport hε).hasFDerivAt_convolution_right
    (ContinuousLinearMap.mul ℝ ℝ) hgl hK1 x
  have e : conv ε g = (g ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] mollKer ε) := rfl
  rw [e, hd.fderiv, convolution_precompR_apply (ContinuousLinearMap.mul ℝ ℝ)
    hgl ((mollKer_compactSupport hε).fderiv ℝ) (hK1.continuous_fderiv le_rfl)]
  set φ : PlaneCoord → ℝ := fun t => mollKer ε (x - t) with hφ
  have hsupp : HasCompactSupport φ :=
    (mollKer_compactSupport hε).comp_homeomorph (Homeomorph.subLeft x)
  have htest : IsChartTestFunction univ φ :=
    ⟨fun m => (mollKer_contDiff ε m).comp (contDiff_const.sub contDiff_id), hsupp,
      subset_univ _⟩
  have hdφ : ∀ t, fderiv ℝ φ t v = -(fderiv ℝ (mollKer ε) (x - t) v) := by
    intro t
    have h1 : HasFDerivAt φ ((fderiv ℝ (mollKer ε) (x - t)).comp
        (-ContinuousLinearMap.id ℝ PlaneCoord)) t :=
      HasFDerivAt.comp t (hK1.differentiable le_rfl (x - t)).hasFDerivAt
        ((hasFDerivAt_id t).const_sub x)
    rw [h1.fderiv]
    simp
  have hI := h.2.2 φ htest
  rw [Measure.restrict_univ] at hI
  have e1 : (g ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
      fun a => fderiv ℝ (mollKer ε) a v) x = -∫ t, g t * (fderiv ℝ φ t) v := by
    rw [convolution_def, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [ContinuousLinearMap.mul_apply', hdφ]
    ring
  rw [e1, hI, neg_neg]
  rfl

theorem conv_periodic {ε R : ℝ} {h : PlaneCoord → ℝ} (hh : Cyl2 R h) (x : PlaneCoord) :
    conv ε h (x + planeDir 0) = conv ε h x := by
  unfold conv
  rw [← integral_add_right_eq_self (fun y => h y * mollKer ε (x + planeDir 0 - y)) (planeDir 0)]
  refine integral_congr_ae ?_
  filter_upwards [hh.periodic] with y hy
  rw [hy, add_sub_add_right_eq_sub]

theorem conv_support {ε R : ℝ} (hε : 0 < ε) {h : PlaneCoord → ℝ} (hh : Cyl2 R h) (x : PlaneCoord)
    (hx : R + ε * molRadius < |x 1|) : conv ε h x = 0 := by
  unfold conv
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hh.support] with y hy
  show h y * mollKer ε (x - y) = 0
  by_cases hk : ε * molRadius < ‖x - y‖
  · rw [image_eq_zero_of_nmem_tsupport (mollKer_eq_zero hε hk), mul_zero]
  · have h1 : |x 1 - y 1| ≤ ‖x - y‖ := abs_coord_le (x - y) 1
    have h2 : |x 1| ≤ |y 1| + |x 1 - y 1| := by
      have := abs_add (y 1) (x 1 - y 1)
      simpa using this
    rw [hy (by linarith [not_lt.1 hk]), zero_mul]

def rect (a b c d : ℝ) : Set PlaneCoord := {y | y 0 ∈ Ioo a b ∧ y 1 ∈ Ioo c d}

theorem isOpen_rect (a b c d : ℝ) : IsOpen (rect a b c d) :=
  (isOpen_Ioo.preimage (continuous_coord 0)).inter (isOpen_Ioo.preimage (continuous_coord 1))

theorem relCompact_rect {a b c d a' b' c' d' : ℝ} (h1 : a' < a) (h2 : b < b') (h3 : c' < c)
    (h4 : d < d') : IsChartRelCompact (rect a b c d) (rect a' b' c' d') := by
  set C : Set PlaneCoord := {y | y 0 ∈ Icc a b ∧ y 1 ∈ Icc c d} with hC
  have hCc : IsClosed C :=
    (isClosed_Icc.preimage (continuous_coord 0)).inter (isClosed_Icc.preimage (continuous_coord 1))
  have hsub : closure (rect a b c d) ⊆ C :=
    closure_minimal (fun y hy => ⟨Ioo_subset_Icc_self hy.1, Ioo_subset_Icc_self hy.2⟩) hCc
  have hCk : IsCompact C := by
    refine (isCompact_closedBall (0 : PlaneCoord)
      ((|a| + |b|) + (|c| + |d|))).of_isClosed_subset hCc fun y hy => ?_
    rw [mem_closedBall_zero_iff]
    have e : y = y 0 • planeDir 0 + y 1 • planeDir 1 := by
      ext i
      fin_cases i <;> simp [planeDir, EuclideanSpace.single_apply]
    have n0 : ∀ i, ‖planeDir i‖ = 1 := fun i => by simp [planeDir]
    have b0 : |y 0| ≤ |a| + |b| := by
      rw [abs_le]
      constructor <;>
        linarith [hy.1.1, hy.1.2, neg_abs_le a, le_abs_self b, abs_nonneg a, abs_nonneg b]
    have b1 : |y 1| ≤ |c| + |d| := by
      rw [abs_le]
      constructor <;>
        linarith [hy.2.1, hy.2.2, neg_abs_le c, le_abs_self d, abs_nonneg c, abs_nonneg d]
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, n0, mul_one, Real.norm_eq_abs]
      exact b0
    · rw [norm_smul, n0, mul_one, Real.norm_eq_abs]
      exact b1
  refine ⟨hCk.of_isClosed_subset isClosed_closure hsub, hsub.trans fun y hy => ?_⟩
  exact ⟨⟨h1.trans_le hy.1.1, hy.1.2.trans_lt h2⟩, ⟨h3.trans_le hy.2.1, hy.2.2.trans_lt h4⟩⟩

theorem conv_tendsto {R : ℝ} (hR : 0 ≤ R) {h : PlaneCoord → ℝ} (hh : Cyl2 R h) :
    Tendsto (fun ε => eLpNorm (fun x => conv ε h x - h x) 2 (volume.restrict strip01))
      (𝓝[>] 0) (𝓝 0) := by
  set U : Set PlaneCoord := rect (-3) 4 (-(R+3)) (R+3) with hUdef
  set V : Set PlaneCoord := rect (-1) 2 (-(R+2)) (R+2) with hVdef
  have hU : IsOpen U := isOpen_rect _ _ _ _
  have hVU : IsChartRelCompact V U :=
    relCompact_rect (by norm_num) (by norm_num) (by linarith) (by linarith)
  have hmem : Memℒp h 2 (volume.restrict U) := by
    refine hh.memℒp_on 4 fun y hy => ?_
    have := hy.1
    exact ⟨by push_cast; linarith [this.1], by push_cast; linarith [this.2]⟩
  have lim := mollify_tendsto_eLpNorm U hU 2 ⟨by norm_num, by norm_num⟩ h hmem
  obtain ⟨δ, hδ, -, ε₀, hε₀, hball⟩ := exists_radius hU hVU
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (Eventually.of_forall fun _ => zero_le _) ?_
  have hm := molRadius_pos
  have hmin : 0 < min ε₀ (molRadius + 1)⁻¹ := lt_min hε₀ (inv_pos.2 (by linarith))
  filter_upwards [Ioo_mem_nhdsGT hmin] with ε hε
  have hε0 : 0 < ε := hε.1
  have hε1 : ε * molRadius < 1 := by
    have h1 : ε < (molRadius + 1)⁻¹ := lt_of_lt_of_le hε.2 (min_le_right _ _)
    have h2 := mul_lt_mul_of_pos_right h1 (show 0 < molRadius + 1 by linarith)
    rw [inv_mul_cancel₀ (by linarith : (molRadius + 1) ≠ 0)] at h2
    nlinarith
  set T : Set PlaneCoord := {y | |y 1| < R + 1} with hT
  have hTm : MeasurableSet T :=
    (isOpen_lt (continuous_coord 1).abs continuous_const).measurableSet
  have ae1 : (fun x => conv ε h x - h x) =ᵐ[volume.restrict strip01]
      T.indicator (fun x => mollify U ε h x - h x) := by
    filter_upwards [ae_restrict_of_ae hh.support, ae_restrict_mem measurableSet_strip01]
      with y hy hy1
    by_cases hyT : y ∈ T
    · rw [indicator_of_mem hyT]
      have hyV : y ∈ V := by
        have := abs_lt.1 (show |y 1| < R + 1 from hyT)
        exact ⟨⟨by linarith [hy1.1], by linarith [hy1.2]⟩,
          ⟨by linarith [this.1], by linarith [this.2]⟩⟩
      have hb := hball ε ⟨hε0, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩ y
        (self_subset_thickening (by positivity) _ (subset_closure hyV))
      have e : mollify U ε h y = conv ε h y := by
        unfold mollify conv
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
        rw [image_eq_zero_of_nmem_tsupport (f := mollKer ε) (mollKer_eq_zero hε0 ?_), mul_zero]
        refine lt_of_not_le fun hle => hz (hb ?_).1
        rw [mem_closedBall, dist_comm, dist_eq_norm]
        exact hle
      rw [e]
    · rw [indicator_of_not_mem hyT]
      have h1 : R + 1 ≤ |y 1| := not_lt.1 hyT
      rw [conv_support hε0 hh y (by linarith), hy (by linarith), sub_zero]
  rw [eLpNorm_congr_ae ae1, eLpNorm_indicator_eq_eLpNorm_restrict hTm,
    Measure.restrict_restrict hTm]
  refine eLpNorm_mono_measure _ (Measure.restrict_mono (fun y hy => ?_) le_rfl)
  have := abs_lt.1 (show |y 1| < R + 1 from hy.1)
  have hy2 := hy.2
  exact ⟨⟨by linarith [hy2.1], by linarith [hy2.2]⟩,
    ⟨by linarith [this.1], by linarith [this.2]⟩⟩

/-! ### The weak estimate -/

/-- `L²` norm over one period. -/
def l2 {E : Type*} [NormedAddCommGroup E] (h : PlaneCoord → E) : ℝ :=
  (eLpNorm h 2 (volume.restrict strip01)).toReal

theorem l2_nonneg {E : Type*} [NormedAddCommGroup E] (h : PlaneCoord → E) : 0 ≤ l2 h :=
  ENNReal.toReal_nonneg

theorem l2_sq {E : Type*} [NormedAddCommGroup E] {h : PlaneCoord → E}
    (hh : Memℒp h 2 (volume.restrict strip01)) : ∫ y in strip01, ‖h y‖ ^ 2 = l2 h ^ 2 := by
  unfold l2
  rw [hh.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  have h0 : 0 ≤ ∫ y in strip01, ‖h y‖ ^ (2 : ℝ≥0∞).toReal :=
    integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg h0 _)]
  have e : (2 : ℝ≥0∞).toReal = ((2:ℕ):ℝ) := by norm_num
  rw [e]
  simp only [Real.rpow_natCast]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ => sq_nonneg _)]
  norm_num

theorem l2_tendsto {E : Type*} [NormedAddCommGroup E] {F : ℝ → PlaneCoord → E}
    {G : PlaneCoord → E} {l : Filter ℝ}
    (hF : ∀ᶠ ε in l, Memℒp (F ε) 2 (volume.restrict strip01))
    (hG : Memℒp G 2 (volume.restrict strip01))
    (h : Tendsto (fun ε => eLpNorm (fun x => F ε x - G x) 2 (volume.restrict strip01)) l (𝓝 0)) :
    Tendsto (fun ε => l2 (F ε)) l (𝓝 (l2 G)) := by
  have h0 : Tendsto (fun ε => (eLpNorm (fun x => F ε x - G x) 2
      (volume.restrict strip01)).toReal) l (𝓝 0) := by
    simpa using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ =>
    norm_nonneg _) ?_ h0)
  filter_upwards [hF] with ε hε
  have d : Memℒp (fun x => F ε x - G x) 2 (volume.restrict strip01) := hε.sub hG
  have a : eLpNorm (F ε) 2 (volume.restrict strip01) ≤
      eLpNorm (fun x => F ε x - G x) 2 (volume.restrict strip01) +
        eLpNorm G 2 (volume.restrict strip01) := by
    have := eLpNorm_add_le d.1 hG.1 (p := 2) one_le_two
    refine le_trans (le_of_eq (eLpNorm_congr_ae (Eventually.of_forall fun x => ?_))) this
    simp
  have b : eLpNorm G 2 (volume.restrict strip01) ≤
      eLpNorm (fun x => F ε x - G x) 2 (volume.restrict strip01) +
        eLpNorm (F ε) 2 (volume.restrict strip01) := by
    have := eLpNorm_add_le d.neg.1 hε.1 (p := 2) one_le_two
    rw [eLpNorm_neg] at this
    refine le_trans (le_of_eq (eLpNorm_congr_ae (Eventually.of_forall fun x => ?_))) this
    simp
  have a' := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨d.2.ne, hG.2.ne⟩) a
  have b' := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨d.2.ne, hε.2.ne⟩) b
  rw [ENNReal.toReal_add d.2.ne hG.2.ne] at a'
  rw [ENNReal.toReal_add d.2.ne hε.2.ne] at b'
  rw [Real.norm_eq_abs, abs_le]
  unfold l2
  constructor <;> linarith

theorem aesm_pi {μ : Measure PlaneCoord} {f : ι → PlaneCoord → ℝ}
    (h : ∀ i, AEStronglyMeasurable (f i) μ) : AEStronglyMeasurable (fun y i => f i y) μ := by
  have e : (fun y i => f i y) = ∑ i, fun y => (Pi.single i (f i y) : ι → ℝ) := by
    funext y
    rw [Finset.sum_apply]
    exact (Finset.univ_sum_single (fun i => f i y)).symm
  rw [e]
  refine Finset.aestronglyMeasurable_sum' _ fun i _ => ?_
  have c : Continuous fun a : ℝ => (Pi.single i a : ι → ℝ) := by
    refine continuous_pi fun j => ?_
    by_cases hj : j = i
    · subst hj
      simp only [Pi.single_eq_same]
      exact continuous_id
    · simp only [Pi.single_eq_of_ne hj]
      exact continuous_const
  exact c.comp_aestronglyMeasurable (h i)

theorem memℒp_pi {f : ι → PlaneCoord → ℝ} (h : ∀ i, Memℒp (f i) 2 (volume.restrict strip01)) :
    Memℒp (fun y i => f i y) 2 (volume.restrict strip01) := by
  have hm : AEStronglyMeasurable (fun y i => f i y) (volume.restrict strip01) :=
    aesm_pi fun i => (h i).1
  refine Memℒp.of_le (g := fun y => ∑ i, ‖f i y‖)
    (memℒp_finset_sum _ fun i _ => (h i).norm) hm (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
  exact (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)).2 fun i =>
    Finset.single_le_sum (f := fun i => ‖f i y‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)

theorem eLpNorm_pi_le {f : ι → PlaneCoord → ℝ} (h : ∀ i, Memℒp (f i) 2 (volume.restrict strip01)) :
    eLpNorm (fun y i => f i y) 2 (volume.restrict strip01) ≤
      ∑ i, eLpNorm (f i) 2 (volume.restrict strip01) := by
  have h1 : eLpNorm (fun y i => f i y) 2 (volume.restrict strip01) ≤
      eLpNorm (∑ i, fun y => ‖f i y‖) 2 (volume.restrict strip01) := by
    refine eLpNorm_mono fun y => ?_
    rw [Finset.sum_apply, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
    exact (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)).2 fun i =>
      Finset.single_le_sum (f := fun i => ‖f i y‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  refine h1.trans ((eLpNorm_sum_le (fun i _ => (h i).1.norm) one_le_two).trans
    (Finset.sum_le_sum fun i _ => ?_))
  rw [eLpNorm_norm]

theorem l2_pi_le {f : ι → PlaneCoord → ℝ} (h : ∀ i, Memℒp (f i) 2 (volume.restrict strip01)) :
    l2 (fun y i => f i y) ≤ ∑ i, l2 (f i) := by
  unfold l2
  rw [← ENNReal.toReal_sum fun i _ => (h i).2.ne]
  exact ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun i _ => (h i).2.ne) (eLpNorm_pi_le h)

theorem l2_comp_le {f : ι → PlaneCoord → ℝ} (h : ∀ i, Memℒp (f i) 2 (volume.restrict strip01))
    (i : ι) : l2 (f i) ≤ l2 (fun y i => f i y) := by
  unfold l2
  refine ENNReal.toReal_mono (memℒp_pi h).2.ne (eLpNorm_mono fun y => ?_)
  exact norm_le_pi_norm (fun i => f i y) i

/-- `a₁⁻¹ a₀`, the coefficient of `∂_t`. -/
def M0 (L : EndLimit ι) (t : ℝ) : Matrix ι ι ℝ := (L.a₁ t)⁻¹ * L.a₀ t

/-- `a₁⁻¹ b - κ`, the zero order coefficient. -/
def N0 (L : EndLimit ι) (κ t : ℝ) : Matrix ι ι ℝ := (L.a₁ t)⁻¹ * L.b t - κ • 1

/-- The operator `∂_s + A - κ` on weak derivatives, componentwise. -/
def Pw (L : EndLimit ι) (κ : ℝ) (f g0 g1 : ι → PlaneCoord → ℝ) (j : ι) (y : PlaneCoord) : ℝ :=
  g1 j y + ∑ k, M0 L (y 0) j k * g0 k y + ∑ k, N0 L κ (y 0) j k * f k y

theorem Bop_eq (L : EndLimit ι) (κ : ℝ) (f : PlaneCoord → ι → ℝ) (y : PlaneCoord) :
    Bop L κ f y = M0 L (y 0) *ᵥ D0 f y + N0 L κ (y 0) *ᵥ f y := by
  simp only [Bop, M0, N0, mulVec_add, mulVec_mulVec, sub_mulVec, smul_mulVec_assoc, one_mulVec]
  abel

theorem continuous_M0 (L : EndLimit ι) (h₁ : ∀ t, (L.a₁ t).det ≠ 0) (j k : ι) :
    Continuous fun t => M0 L t j k := by
  have inv : ∀ a b, Continuous fun t => (L.a₁ t)⁻¹ a b := fun a b =>
    continuous_iff_continuousOn_univ.2 (contDiffOn_inv (m := L.a₁) (U := univ) (n := ∞)
      (fun a b => (L.smooth_a₁.2 a b).contDiffOn) (fun t _ => h₁ t) a b).continuousOn
  simp only [M0, Matrix.mul_apply]
  exact continuous_finset_sum _ fun l _ => (inv j l).mul (L.smooth_a₀.2 l k).continuous

theorem continuous_N0 (L : EndLimit ι) (κ : ℝ) (h₁ : ∀ t, (L.a₁ t).det ≠ 0) (j k : ι) :
    Continuous fun t => N0 L κ t j k := by
  have inv : ∀ a b, Continuous fun t => (L.a₁ t)⁻¹ a b := fun a b =>
    continuous_iff_continuousOn_univ.2 (contDiffOn_inv (m := L.a₁) (U := univ) (n := ∞)
      (fun a b => (L.smooth_a₁.2 a b).contDiffOn) (fun t _ => h₁ t) a b).continuousOn
  simp only [N0, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply]
  exact (continuous_finset_sum _ fun l _ => (inv j l).mul (L.smooth_b.2 l k).continuous).sub
    continuous_const

theorem periodic_M0 (L : EndLimit ι) : Function.Periodic (M0 L) 1 := fun t => by
  simp only [M0, L.smooth_a₁.1 t, L.smooth_a₀.1 t]

theorem periodic_N0 (L : EndLimit ι) (κ : ℝ) : Function.Periodic (N0 L κ) 1 := fun t => by
  simp only [N0, L.smooth_a₁.1 t, L.smooth_b.1 t]

/-- A uniform bound for a continuous periodic matrix, applied to `L²` functions. -/
theorem eLpNorm_mulVec {m : ℝ → Matrix ι ι ℝ} (hc : ∀ j k, Continuous fun t => m t j k)
    (hp : Function.Periodic m 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ v : PlaneCoord → ι → ℝ, ∀ y, ‖m (y 0) *ᵥ v y‖ ≤ B * ‖v y‖ := by
  obtain ⟨B, hB0, hB⟩ := exists_bound_periodic (continuous_mnorm hc)
    (fun t => congrArg mnorm (hp t))
  refine ⟨B, hB0, fun v y => (norm_mulVec_le _ _).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
  exact hB (y 0)

theorem memℒp_mulVec {m : ℝ → Matrix ι ι ℝ} (hc : ∀ j k, Continuous fun t => m t j k)
    (hp : Function.Periodic m 1) {v : PlaneCoord → ι → ℝ}
    (hv : Memℒp v 2 (volume.restrict strip01)) :
    Memℒp (fun y => m (y 0) *ᵥ v y) 2 (volume.restrict strip01) := by
  obtain ⟨B, -, hB⟩ := eLpNorm_mulVec hc hp
  have hm : AEStronglyMeasurable (fun y => m (y 0) *ᵥ v y) (volume.restrict strip01) := by
    refine aesm_pi (f := fun j y => (m (y 0) *ᵥ v y) j) fun j => ?_
    exact (Finset.aemeasurable_sum _ fun k _ =>
      (((hc j k).comp (continuous_coord 0)).aemeasurable).mul
        ((continuous_apply k).comp_aestronglyMeasurable hv.1).aemeasurable).aestronglyMeasurable
  exact hv.of_le_mul hm (Eventually.of_forall (hB v))

/-- The estimate on the cylinder for weak solutions. -/
theorem weak_cylinder (L : EndLimit ι) (κ : ℝ) (h₁ : ∀ t, (L.a₁ t).det ≠ 0) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ f : PlaneCoord → ι → ℝ, IsCyl f →
      (∫ y in strip01, ‖f y‖ ^ 2) ≤ K * (∫ y in strip01, ‖Pop L κ f y‖ ^ 2) ∧
      (∫ y in strip01, ‖D1 f y‖ ^ 2) ≤ K * (∫ y in strip01, ‖Pop L κ f y‖ ^ 2))
    {R : ℝ} (hR : 0 ≤ R) (f g0 g1 : ι → PlaneCoord → ℝ) (cf : ∀ i, Cyl2 R (f i))
    (c0 : ∀ i, Cyl2 R (g0 i)) (c1 : ∀ i, Cyl2 R (g1 i))
    (d0 : ∀ i, chartWeakDeriv univ (planeDir 0) (f i) (g0 i))
    (d1 : ∀ i, chartWeakDeriv univ (planeDir 1) (f i) (g1 i)) (i : ι) :
    l2 (f i) ≤ Real.sqrt K * ∑ j, l2 (Pw L κ f g0 g1 j) ∧
    l2 (g1 i) ≤ Real.sqrt K * ∑ j, l2 (Pw L κ f g0 g1 j) := by
  set fe : ℝ → PlaneCoord → ι → ℝ := fun ε y i => conv ε (f i) y with hfe
  set F : PlaneCoord → ι → ℝ := fun y i => f i y with hF
  set G0 : PlaneCoord → ι → ℝ := fun y i => g0 i y with hG0
  set G1 : PlaneCoord → ι → ℝ := fun y i => g1 i y with hG1
  set H : PlaneCoord → ι → ℝ := fun y => G1 y + (M0 L (y 0) *ᵥ G0 y + N0 L κ (y 0) *ᵥ F y)
    with hH
  have mF : Memℒp F 2 (volume.restrict strip01) := memℒp_pi fun i => (cf i).memℒp
  have mG0 : Memℒp G0 2 (volume.restrict strip01) := memℒp_pi fun i => (c0 i).memℒp
  have mG1 : Memℒp G1 2 (volume.restrict strip01) := memℒp_pi fun i => (c1 i).memℒp
  have mH : Memℒp H 2 (volume.restrict strip01) :=
    mG1.add ((memℒp_mulVec (continuous_M0 L h₁) (periodic_M0 L) mG0).add
      (memℒp_mulVec (continuous_N0 L κ h₁) (periodic_N0 L κ) mF))
  have hm := molRadius_pos
  have hmin : 0 < (molRadius + 1)⁻¹ := inv_pos.2 (by linarith)
  -- the mollified functions
  have cyl : ∀ ε ∈ Ioo 0 (molRadius + 1)⁻¹, IsCyl (fe ε) ∧
      (∀ y, D0 (fe ε) y = fun i => conv ε (g0 i) y) ∧
      (∀ y, D1 (fe ε) y = fun i => conv ε (g1 i) y) := by
    intro ε hε
    have hε0 : 0 < ε := hε.1
    have hε1 : ε * molRadius < 1 := by
      have h2 := mul_lt_mul_of_pos_right hε.2 (show 0 < molRadius + 1 by linarith)
      rw [inv_mul_cancel₀ (by linarith : (molRadius + 1) ≠ 0)] at h2
      nlinarith
    have sm : ContDiff ℝ ∞ (fe ε) :=
      contDiff_pi.2 fun i => conv_smooth hε0 (cf i).locInt
    have der : ∀ (v : PlaneCoord) (g : ι → PlaneCoord → ℝ),
        (∀ i, chartWeakDeriv univ v (f i) (g i)) →
        ∀ y, fderiv ℝ (fe ε) y v = fun i => conv ε (g i) y := by
      intro v g hg y
      funext i
      have hd : HasFDerivAt (fe ε) (fderiv ℝ (fe ε) y) y :=
        ((sm.differentiable (by simp)) y).hasFDerivAt
      have hi := (hasFDerivAt_pi'.1 hd i).fderiv
      have := conv_deriv hε0 (hg i) (cf i).locInt y
      rw [show (fun x => fe ε x i) = conv ε (f i) from rfl] at hi
      rw [hi] at this
      simpa using this
    refine ⟨⟨sm, fun y => funext fun i => conv_periodic (cf i) y, R + 1, fun y hy => ?_⟩,
      der _ _ d0, der _ _ d1⟩
    funext i
    exact conv_support hε0 (cf i) y (by linarith)
  have ev0 : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ Ioo 0 (molRadius + 1)⁻¹ := Ioo_mem_nhdsGT hmin
  -- convergence
  have tend : ∀ g : ι → PlaneCoord → ℝ, (∀ i, Cyl2 R (g i)) →
      Tendsto (fun ε => eLpNorm (fun x => (fun i => conv ε (g i) x) - (fun i => g i x)) 2
        (volume.restrict strip01)) (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ ε in 𝓝[>] (0:ℝ), Memℒp (fun x i => conv ε (g i) x) 2 (volume.restrict strip01) := by
    intro g hg
    have mem : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i,
        Memℒp (fun x => conv ε (g i) x - g i x) 2 (volume.restrict strip01) := by
      refine eventually_all.2 fun i => ?_
      filter_upwards [(conv_tendsto hR (hg i)).eventually (eventually_lt_nhds zero_lt_one),
        ev0] with ε h1 h2
      refine ⟨?_, h1.trans ENNReal.one_lt_top⟩
      exact (conv_smooth h2.1 (hg i).locInt).continuous.aestronglyMeasurable.sub
        (hg i).memℒp.1
    constructor
    · have s : Tendsto (fun ε => ∑ i, eLpNorm (fun x => conv ε (g i) x - g i x) 2
          (volume.restrict strip01)) (𝓝[>] 0) (𝓝 0) := by
        have := tendsto_finset_sum Finset.univ fun i _ => conv_tendsto hR (hg i)
        simpa using this
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds s
        (Eventually.of_forall fun _ => zero_le _) ?_
      filter_upwards [mem] with ε h
      exact eLpNorm_pi_le h
    · filter_upwards [mem] with ε h
      refine memℒp_pi fun i => ?_
      refine ((h i).add (hg i).memℒp).ae_eq (Eventually.of_forall fun x => ?_)
      simp
  obtain ⟨tF, meF⟩ := tend f cf
  obtain ⟨t0, me0⟩ := tend g0 c0
  obtain ⟨t1, me1⟩ := tend g1 c1
  have lF := l2_tendsto meF mF tF
  have l1 := l2_tendsto me1 mG1 t1
  obtain ⟨B0, hB0, b0⟩ := eLpNorm_mulVec (continuous_M0 L h₁) (periodic_M0 L)
  obtain ⟨B1, hB1, b1⟩ := eLpNorm_mulVec (continuous_N0 L κ h₁) (periodic_N0 L κ)
  have Pe : ∀ ε ∈ Ioo 0 (molRadius + 1)⁻¹, ∀ y, Pop L κ (fe ε) y =
      (fun i => conv ε (g1 i) y) + (M0 L (y 0) *ᵥ (fun i => conv ε (g0 i) y) +
        N0 L κ (y 0) *ᵥ fe ε y) := by
    intro ε hε y
    obtain ⟨-, e0, e1⟩ := cyl ε hε
    rw [Pop, Bop_eq, e0, e1]
  have meH : ∀ᶠ ε in 𝓝[>] (0:ℝ), Memℒp (Pop L κ (fe ε)) 2 (volume.restrict strip01) := by
    filter_upwards [meF, me0, me1, ev0] with ε a b c d
    have := c.add ((memℒp_mulVec (continuous_M0 L h₁) (periodic_M0 L) b).add
      (memℒp_mulVec (continuous_N0 L κ h₁) (periodic_N0 L κ) a))
    exact this.ae_eq (Eventually.of_forall fun y => (Pe ε d y).symm)
  have tH : Tendsto (fun ε => eLpNorm (fun x => Pop L κ (fe ε) x - H x) 2
      (volume.restrict strip01)) (𝓝[>] 0) (𝓝 0) := by
    have s : Tendsto (fun ε =>
        eLpNorm (fun x => (fun i => conv ε (g1 i) x) - (fun i => g1 i x)) 2
          (volume.restrict strip01) +
        (ENNReal.ofReal B0 *
          eLpNorm (fun x => (fun i => conv ε (g0 i) x) - (fun i => g0 i x)) 2
            (volume.restrict strip01) +
        ENNReal.ofReal B1 *
          eLpNorm (fun x => (fun i => conv ε (f i) x) - (fun i => f i x)) 2
            (volume.restrict strip01))) (𝓝[>] 0) (𝓝 0) := by
      have a := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal B0) t0 (Or.inr ENNReal.ofReal_ne_top)
      have b := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal B1) tF (Or.inr ENNReal.ofReal_ne_top)
      have := t1.add (a.add b)
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds s
      (Eventually.of_forall fun _ => zero_le _) ?_
    filter_upwards [meF, me0, me1, ev0] with ε a b c d
    have dF := a.sub mF
    have d0' := b.sub mG0
    have d1' := c.sub mG1
    have m0 := memℒp_mulVec (continuous_M0 L h₁) (periodic_M0 L) d0'
    have m1 := memℒp_mulVec (continuous_N0 L κ h₁) (periodic_N0 L κ) dF
    have e : (fun x => Pop L κ (fe ε) x - H x) = fun x =>
        ((fun i => conv ε (g1 i) x) - (fun i => g1 i x)) +
        (M0 L (x 0) *ᵥ ((fun i => conv ε (g0 i) x) - (fun i => g0 i x)) +
          N0 L κ (x 0) *ᵥ ((fun i => conv ε (f i) x) - (fun i => f i x))) := by
      funext x
      rw [Pe ε d x, mulVec_sub, mulVec_sub]
      show _ = _
      simp only [hH, hG0, hG1, hF, hfe]
      abel
    rw [e]
    refine (eLpNorm_add_le d1'.1 (m0.add m1).1 one_le_two).trans (add_le_add le_rfl
      ((eLpNorm_add_le m0.1 m1.1 one_le_two).trans (add_le_add ?_ ?_)))
    · exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul
        (Eventually.of_forall (b0 fun x => (fun i => conv ε (g0 i) x) - (fun i => g0 i x))) 2
    · exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul
        (Eventually.of_forall (b1 fun x => (fun i => conv ε (f i) x) - (fun i => f i x))) 2
  have lH := l2_tendsto meH mH tH
  have main : l2 F ^ 2 ≤ K * l2 H ^ 2 ∧ l2 G1 ^ 2 ≤ K * l2 H ^ 2 := by
    constructor
    · refine le_of_tendsto_of_tendsto (lF.pow 2) ((lH.pow 2).const_mul K) ?_
      filter_upwards [meF, meH, ev0] with ε a b c
      have := (hK _ (cyl ε c).1).1
      rwa [l2_sq a, l2_sq b] at this
    · refine le_of_tendsto_of_tendsto (l1.pow 2) ((lH.pow 2).const_mul K) ?_
      filter_upwards [me1, meH, ev0] with ε a b c
      have := (hK _ (cyl ε c).1).2
      have e : D1 (fe ε) = fun x i => conv ε (g1 i) x := funext (cyl ε c).2.2
      rw [e] at this
      rwa [l2_sq a, l2_sq b] at this
  have root : ∀ a : ℝ, 0 ≤ a → a ^ 2 ≤ K * l2 H ^ 2 → a ≤ Real.sqrt K * l2 H := by
    intro a ha h
    have := Real.sqrt_le_sqrt h
    rwa [Real.sqrt_sq ha, Real.sqrt_mul hK0, Real.sqrt_sq (l2_nonneg _)] at this
  have eP : ∀ j, Pw L κ f g0 g1 j = fun y => H y j := by
    intro j
    funext y
    simp only [Pw, hH, hG0, hG1, hF, Pi.add_apply, mulVec, dotProduct]
    ring
  have hH2 : l2 H ≤ ∑ j, l2 (Pw L κ f g0 g1 j) := by
    have m : ∀ j, Memℒp (fun y => H y j) 2 (volume.restrict strip01) := fun j =>
      mH.of_le ((continuous_apply j).comp_aestronglyMeasurable mH.1)
        (Eventually.of_forall fun y => norm_le_pi_norm (H y) j)
    simp only [eP]
    exact l2_pi_le m
  refine ⟨?_, ?_⟩
  · exact (l2_comp_le (fun i => (cf i).memℒp) i).trans ((root _ (l2_nonneg _) main.1).trans
      (mul_le_mul_of_nonneg_left hH2 (Real.sqrt_nonneg _)))
  · exact (l2_comp_le (fun i => (c1 i).memℒp) i).trans ((root _ (l2_nonneg _) main.2).trans
      (mul_le_mul_of_nonneg_left hH2 (Real.sqrt_nonneg _)))

end ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.KernelRange
end
