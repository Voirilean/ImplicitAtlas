import Mathlib
import ImplicitAtlas.Specs.Full.EL.WeakDerivatives

/-!
# Riesz representation formula and the two point Morrey inequality in the plane

Card PR_ANALYSIS_EL2-LC-R1.  This is the analytic core of Pardon (B.1.7) for
`(k - ℓ, p) = (1, p > 2)`; see Evans, *Partial Differential Equations*, §2.2.1 and §5.6.2.
Only compactly supported `C¹` functions occur, no weak derivatives.

The representation formula carries the sign `+ (2π)⁻¹`: with the kernel
`(x - z) / ‖x - z‖²` pointing from `z` towards `x`, a radially decreasing bump centred at `x`
makes the integral positive.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Riesz

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology
open ImplicitAtlas.Full.EL

/-! ### The kernel -/

/-- The plane Riesz kernel `w / ‖w‖²`. -/
def rieszK (w : PlaneCoord) : PlaneCoord := (‖w‖ ^ 2)⁻¹ • w

theorem norm_rieszK (w : PlaneCoord) : ‖rieszK w‖ = ‖w‖⁻¹ := by
  unfold rieszK
  rw [norm_smul, norm_inv, norm_pow, norm_norm]
  rcases eq_or_ne ‖w‖ 0 with h | h
  · simp [h]
  · rw [sq, mul_inv, mul_assoc, inv_mul_cancel₀ h, mul_one]

private theorem measurable_rieszK : Measurable rieszK :=
  ((measurable_norm.pow_const 2).inv).smul measurable_id

private theorem rieszK_smul {d : ℝ} (hd : 0 < d) (u : PlaneCoord) :
    rieszK (d • u) = d⁻¹ • rieszK u := by
  unfold rieszK
  rw [norm_smul, Real.norm_of_nonneg hd.le, mul_pow, smul_smul, smul_smul]
  congr 1
  have h : d ≠ 0 := hd.ne'
  rw [mul_inv, sq d, mul_inv]
  calc d⁻¹ * d⁻¹ * (‖u‖ ^ 2)⁻¹ * d = d⁻¹ * (d⁻¹ * d) * (‖u‖ ^ 2)⁻¹ := by ring
    _ = d⁻¹ * (‖u‖ ^ 2)⁻¹ := by rw [inv_mul_cancel₀ h, mul_one]

private theorem rieszK_sub_norm {a b : PlaneCoord} (ha : a ≠ 0) (hb : b ≠ 0) :
    ‖rieszK a - rieszK b‖ = ‖a - b‖ / (‖a‖ * ‖b‖) := by
  have h := dist_div_norm_sq_smul ha hb (1 : ℝ)
  rw [dist_eq_norm, dist_eq_norm, div_pow, div_pow, one_pow, one_div, one_div] at h
  unfold rieszK
  rw [h]
  ring

/-! ### Integrability of the singular powers -/

private theorem singular_lt_top {s R : ℝ} (hs0 : 0 < s) (hs2 : s < 2) :
    ∫⁻ w in closedBall (0 : PlaneCoord) R, ENNReal.ofReal (‖w‖ ^ (-s)) < ∞ := by
  rw [lintegral_eq_lintegral_meas_lt (volume.restrict (closedBall (0 : PlaneCoord) R))
    (Filter.Eventually.of_forall fun w => Real.rpow_nonneg (norm_nonneg w) _)
    (measurable_norm.pow_const (-s)).aemeasurable]
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
  refine lt_of_le_of_lt (lintegral_union_le _ _ _) (ENNReal.add_lt_top.2 ⟨?_, ?_⟩)
  · refine lt_of_le_of_lt (lintegral_mono fun t => show
      (volume.restrict (closedBall (0 : PlaneCoord) R)) {w | t < ‖w‖ ^ (-s)}
        ≤ volume (closedBall (0 : PlaneCoord) R) from ?_) ?_
    · exact le_trans (measure_mono (subset_univ _)) (by rw [Measure.restrict_apply_univ])
    · rw [setLIntegral_const]
      refine ENNReal.mul_lt_top measure_closedBall_lt_top ?_
      rw [Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top
  · have hb : ∀ t ∈ Ioi (1 : ℝ),
        (volume.restrict (closedBall (0 : PlaneCoord) R)) {w | t < ‖w‖ ^ (-s)}
          ≤ ENNReal.ofReal (t ^ (-(2 / s))) * volume (ball (0 : PlaneCoord) 1) := by
      intro t ht
      have ht0 : 0 < t := lt_trans one_pos ht
      have hsub : {w : PlaneCoord | t < ‖w‖ ^ (-s)} ⊆ closedBall 0 (t ^ (-(1 / s))) := by
        intro w hw
        rw [mem_closedBall_zero_iff]
        rcases eq_or_lt_of_le (norm_nonneg w) with h0 | h0
        · rw [← h0]
          exact Real.rpow_nonneg ht0.le _
        · have := Real.rpow_lt_rpow_of_neg ht0 hw
            (show -(1 / s) < 0 by rw [neg_lt_zero]; positivity)
          rw [← Real.rpow_mul (norm_nonneg w), show -s * -(1 / s) = 1 by field_simp,
            Real.rpow_one] at this
          exact this.le
      refine le_trans (Measure.restrict_apply_le _ _) (le_trans (measure_mono hsub) ?_)
      rw [Measure.addHaar_closedBall volume _ (Real.rpow_nonneg ht0.le _),
        finrank_euclideanSpace_fin, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
      apply le_of_eq
      congr 3
      push_cast
      ring
    refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioi hb) ?_
    rw [lintegral_mul_const' _ _ measure_ball_lt_top.ne]
    refine ENNReal.mul_lt_top ?_ measure_ball_lt_top
    have hint : IntegrableOn (fun t : ℝ => t ^ (-(2 / s))) (Ioi 1) := by
      refine integrableOn_Ioi_rpow_of_lt ?_ one_pos
      rw [neg_lt_neg_iff, one_lt_div hs0]
      exact hs2
    exact hint.setLIntegral_lt_top

private theorem far_lt_top {r : ℝ} (hr : 2 < r) :
    ∫⁻ w in (closedBall (0 : PlaneCoord) 2)ᶜ, ENNReal.ofReal (‖w‖ ^ (-r)) < ∞ := by
  have hi : Integrable (fun w : PlaneCoord => (1 + ‖w‖) ^ (-r)) volume :=
    integrable_one_add_norm (by rw [finrank_euclideanSpace_fin]; exact_mod_cast hr)
  have hle : ∀ w ∈ (closedBall (0 : PlaneCoord) 2)ᶜ, ENNReal.ofReal (‖w‖ ^ (-r)) ≤
      ENNReal.ofReal ((3 / 2 : ℝ) ^ r) * ENNReal.ofReal ((1 + ‖w‖) ^ (-r)) := by
    intro w hw
    rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hw
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h1 : (3 / 2 : ℝ) ^ r * (1 + ‖w‖) ^ (-r) = ((1 + ‖w‖) / (3 / 2)) ^ (-r) := by
      rw [Real.div_rpow (by positivity) (by norm_num : (0 : ℝ) ≤ 3 / 2),
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3 / 2), div_inv_eq_mul, mul_comm]
    rw [h1]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_closedBall.compl hle) ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  exact lt_of_le_of_lt (setLIntegral_le_lintegral _ _) hi.lintegral_lt_top

private theorem integrableOn_singular (R : ℝ) :
    IntegrableOn (fun w : PlaneCoord => ‖w‖ ^ (-(1 : ℝ))) (closedBall 0 R) volume :=
  ⟨(measurable_norm.pow_const _).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun w => Real.rpow_nonneg (norm_nonneg w) _)).2
      (singular_lt_top one_pos one_lt_two)⟩

private theorem integrable_norm_mul (g : PlaneCoord → ℝ) (hg : ContDiff ℝ 1 g)
    (hgcs : HasCompactSupport g) (x : PlaneCoord) :
    Integrable (fun z => ‖fderiv ℝ g z‖ * ‖x - z‖⁻¹) volume := by
  have hcont : Continuous (fderiv ℝ g) := hg.continuous_fderiv le_rfl
  have hcs : HasCompactSupport (fderiv ℝ g) := hgcs.fderiv ℝ
  obtain ⟨M, hM⟩ := hcs.exists_bound_of_continuous hcont
  obtain ⟨R, hR⟩ := hgcs.isCompact.isBounded.subset_closedBall (0 : PlaneCoord)
  have h0 : Integrable (fun w => ‖fderiv ℝ g (x - w)‖ * ‖w‖⁻¹) volume := by
    have hb : Integrable ((closedBall (0 : PlaneCoord) (R + ‖x‖)).indicator
        (fun w => M * ‖w‖ ^ (-(1 : ℝ)))) volume :=
      (integrable_indicator_iff measurableSet_closedBall).2
        ((integrableOn_singular _).const_mul M)
    have hm : Measurable fun w => ‖fderiv ℝ g (x - w)‖ * ‖w‖⁻¹ :=
      ((hcont.comp (continuous_const.sub continuous_id)).norm.measurable).mul
        measurable_norm.inv
    refine hb.mono' hm.aestronglyMeasurable (Eventually.of_forall fun w => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    by_cases hw : w ∈ closedBall (0 : PlaneCoord) (R + ‖x‖)
    · rw [indicator_of_mem hw, Real.rpow_neg_one]
      exact mul_le_mul_of_nonneg_right (hM _) (by positivity)
    · have hz : fderiv ℝ g (x - w) = 0 := by
        by_contra h
        have h1 : x - w ∈ tsupport g := support_fderiv_subset ℝ h
        have h2 := hR h1
        rw [mem_closedBall_zero_iff] at h2 hw
        apply hw
        calc ‖w‖ = ‖x - (x - w)‖ := by rw [sub_sub_cancel]
          _ ≤ ‖x‖ + ‖x - w‖ := norm_sub_le _ _
          _ ≤ R + ‖x‖ := by linarith
      rw [indicator_of_not_mem hw, hz, norm_zero, zero_mul]
  have h := h0.comp_sub_left x
  simpa only [sub_sub_cancel] using h

private theorem measurable_rep (g : PlaneCoord → ℝ) (hg : ContDiff ℝ 1 g)
    {v : PlaneCoord → PlaneCoord} (hv : Measurable v) :
    AEStronglyMeasurable (fun z => fderiv ℝ g z (v z)) volume :=
  (ContinuousLinearMap.id ℝ (PlaneCoord →L[ℝ] ℝ)).aestronglyMeasurable_comp₂
    (hg.continuous_fderiv le_rfl).aestronglyMeasurable hv.aestronglyMeasurable

private theorem integrable_rep (g : PlaneCoord → ℝ) (hg : ContDiff ℝ 1 g)
    (hgcs : HasCompactSupport g) (x : PlaneCoord) :
    Integrable (fun z => fderiv ℝ g z (rieszK (x - z))) volume := by
  refine (integrable_norm_mul g hg hgcs x).mono'
    (measurable_rep g hg (measurable_rieszK.comp (measurable_const.sub measurable_id)))
    (Eventually.of_forall fun z => ?_)
  refine ((fderiv ℝ g z).le_opNorm _).trans_eq ?_
  rw [norm_rieszK]

/-! ### The representation formula -/

private theorem integral_radial (g : PlaneCoord → ℝ) (hg : ContDiff ℝ 1 g)
    (hgcs : HasCompactSupport g) (x θ : PlaneCoord) (hθ : ‖θ‖ = 1) :
    ∫ r : Ioi (0 : ℝ), fderiv ℝ g (x - r.1 • θ) (rieszK (r.1 • θ))
      ∂(Measure.volumeIoiPow 1) = g x := by
  obtain ⟨R, hR⟩ := hgcs.isCompact.isBounded.subset_closedBall (0 : PlaneCoord)
  set φ : ℝ → ℝ := fun s => g (x - s • θ) with hφ
  have hC1 : ContDiff ℝ 1 φ :=
    hg.comp (contDiff_const.sub (contDiff_id.smul contDiff_const))
  have hCS : HasCompactSupport φ := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -(R + ‖x‖)) (b := R + ‖x‖))
      (fun s hs => ?_)
    show g (x - s • θ) = 0
    apply image_eq_zero_of_nmem_tsupport (f := g)
    intro h
    have h2 := hR h
    rw [mem_closedBall_zero_iff] at h2
    apply hs
    have h3 : |s| ≤ R + ‖x‖ := by
      have h4 : ‖s • θ‖ ≤ ‖x‖ + ‖x - s • θ‖ := by
        calc ‖s • θ‖ = ‖x - (x - s • θ)‖ := by rw [sub_sub_cancel]
          _ ≤ _ := norm_sub_le _ _
      rw [norm_smul, Real.norm_eq_abs, hθ, mul_one] at h4
      linarith
    exact abs_le.1 h3
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul
      (measurable_subtype_coe.pow_const 1).real_toNNReal,
    integral_subtype_comap measurableSet_Ioi fun a : ℝ =>
      Real.toNNReal (a ^ 1) • fderiv ℝ g (x - a • θ) (rieszK (a • θ))]
  have h5 : EqOn (fun a : ℝ => Real.toNNReal (a ^ 1) • fderiv ℝ g (x - a • θ) (rieszK (a • θ)))
      (fun a => -deriv φ a) (Ioi 0) := by
    intro r hr
    have hr0 : 0 < r := hr
    have h1 : HasDerivAt (fun s : ℝ => x - s • θ) (-θ) r := by
      simpa using ((hasDerivAt_id r).smul_const θ).const_sub x
    have hd : HasDerivAt φ (fderiv ℝ g (x - r • θ) (-θ)) r :=
      (hg.differentiable le_rfl _).hasFDerivAt.comp_hasDerivAt r h1
    have hK : rieszK (r • θ) = r⁻¹ • θ := by
      rw [rieszK_smul hr0]
      unfold rieszK
      rw [hθ, one_pow, inv_one, one_smul]
    show Real.toNNReal (r ^ 1) • fderiv ℝ g (x - r • θ) (rieszK (r • θ)) = -deriv φ r
    rw [hd.deriv, map_neg, neg_neg, hK, (fderiv ℝ g (x - r • θ)).map_smul, NNReal.smul_def,
      Real.coe_toNNReal _ (by positivity), pow_one, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hr0.ne', one_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi h5, integral_neg,
    hCS.integral_Ioi_deriv_eq hC1 0, neg_neg, hφ]
  simp

private theorem toSphere_univ :
    (volume : Measure PlaneCoord).toSphere univ = 2 * ENNReal.ofReal Real.pi := by
  rw [Measure.toSphere_apply_univ, EuclideanSpace.volume_ball, finrank_euclideanSpace_fin,
    Fintype.card_fin]
  have h : Real.Gamma ((2 : ℕ) / 2 + 1) = 1 := by norm_num [Real.Gamma_two]
  rw [h, Real.sq_sqrt Real.pi_pos.le, ENNReal.ofReal_one, one_pow, one_mul, div_one]
  norm_num

/-- **Representation formula** for compactly supported `C¹` functions on the plane. -/
theorem rieszRepresentation (g : PlaneCoord → ℝ) (hg : ContDiff ℝ 1 g)
    (hgcs : HasCompactSupport g) (x : PlaneCoord) :
    g x = (1 / (2 * Real.pi)) *
      ∫ z, fderiv ℝ g z ((‖x - z‖ ^ 2)⁻¹ • (x - z)) ∂volume := by
  set F : PlaneCoord → ℝ := fun w => fderiv ℝ g (x - w) (rieszK w) with hF
  have htr : ∫ z, fderiv ℝ g z (rieszK (x - z)) = ∫ w, F w := by
    rw [← integral_sub_left_eq_self F volume x]
    simp only [hF, sub_sub_cancel]
  have hint : Integrable F volume := by
    have h := (integrable_rep g hg hgcs x).comp_sub_left x
    simpa only [sub_sub_cancel] using h
  have hpolar : ∫ w, F w = 2 * Real.pi * g x := by
    have h1 : ∫ w, F w = ∫ w : ({0}ᶜ : Set PlaneCoord), F w.1
        ∂((volume : Measure PlaneCoord).comap Subtype.val) := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl F, restrict_compl_singleton]
    have mp := (volume : Measure PlaneCoord).measurePreserving_homeomorphUnitSphereProd
    set G : sphere (0 : PlaneCoord) 1 × Ioi (0 : ℝ) → ℝ := fun q => F (q.2.1 • q.1.1) with hG
    have hGF : ∀ w : ({0}ᶜ : Set PlaneCoord),
        G (homeomorphUnitSphereProd PlaneCoord w) = F w.1 := by
      intro w
      have hw : ‖w.1‖ ≠ 0 := norm_ne_zero_iff.2 w.2
      simp only [hG, homeomorphUnitSphereProd_apply_snd_coe,
        homeomorphUnitSphereProd_apply_fst_coe]
      rw [smul_inv_smul₀ hw]
    have h2 : ∫ w : ({0}ᶜ : Set PlaneCoord), F w.1
          ∂((volume : Measure PlaneCoord).comap Subtype.val) =
        ∫ q, G q ∂((volume : Measure PlaneCoord).toSphere.prod
          (Measure.volumeIoiPow (Module.finrank ℝ PlaneCoord - 1))) := by
      rw [← mp.integral_comp (Homeomorph.measurableEmbedding _) G]
      exact integral_congr_ae (Eventually.of_forall fun w => (hGF w).symm)
    have hGint : Integrable G ((volume : Measure PlaneCoord).toSphere.prod
        (Measure.volumeIoiPow (Module.finrank ℝ PlaneCoord - 1))) := by
      refine (mp.integrable_comp_emb (Homeomorph.measurableEmbedding _)).1 ?_
      have hs : MeasurableSet ({0}ᶜ : Set PlaneCoord) := (measurableSet_singleton _).compl
      have h : Integrable (F ∘ Subtype.val)
          ((volume : Measure PlaneCoord).comap (Subtype.val : ({0}ᶜ : Set PlaneCoord) → _)) := by
        refine (MeasurableEmbedding.subtype_coe hs).integrable_map_iff.1 ?_
        rw [map_comap_subtype_coe hs]
        exact hint.integrableOn
      refine h.congr (Eventually.of_forall fun w => ?_)
      exact (hGF w).symm
    have h4 : ∀ θ : sphere (0 : PlaneCoord) 1,
        ∫ r, G (θ, r) ∂(Measure.volumeIoiPow (Module.finrank ℝ PlaneCoord - 1)) = g x := by
      intro θ
      have hθ : ‖θ.1‖ = 1 := mem_sphere_zero_iff_norm.1 θ.2
      have hdim : Module.finrank ℝ PlaneCoord - 1 = 1 := by rw [finrank_euclideanSpace_fin]
      rw [hdim]
      exact integral_radial g hg hgcs x θ.1 hθ
    rw [h1, h2, integral_prod G hGint, integral_congr_ae (Eventually.of_forall h4),
      integral_const, toSphere_univ, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal Real.pi_pos.le]
    norm_num
  show g x = (1 / (2 * Real.pi)) * ∫ z, fderiv ℝ g z (rieszK (x - z))
  rw [htr, hpolar, ← mul_assoc, one_div, inv_mul_cancel₀ (by positivity), one_mul]

/-! ### The two point estimate -/

private theorem unit_kernel_bound {q : ℝ} (hq1 : 1 < q) (hq2 : q < 2) :
    ∃ M : ℝ≥0∞, M < ∞ ∧ ∀ e : PlaneCoord, ‖e‖ = 1 →
      ∫⁻ u, ENNReal.ofReal (‖rieszK u - rieszK (u - e)‖ ^ q) ≤ M := by
  have hq0 : 0 < q := by linarith
  set c := ENNReal.ofReal ((2 : ℝ) ^ q) with hc
  set I2 := ∫⁻ w in closedBall (0 : PlaneCoord) 2, ENNReal.ofReal (‖w‖ ^ (-q)) with hI2
  set I3 := ∫⁻ w in closedBall (0 : PlaneCoord) 3, ENNReal.ofReal (‖w‖ ^ (-q)) with hI3
  set J := ∫⁻ w in (closedBall (0 : PlaneCoord) 2)ᶜ, ENNReal.ofReal (‖w‖ ^ (-(2 * q))) with hJ
  refine ⟨c * (I2 + I3) + c * J, ?_, fun e he => ?_⟩
  · have h2 : I2 < ∞ := singular_lt_top hq0 hq2
    have h3 : I3 < ∞ := singular_lt_top hq0 hq2
    have h4 : J < ∞ := far_lt_top (by linarith)
    exact ENNReal.add_lt_top.2
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨h2, h3⟩),
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top h4⟩
  have hm : ∀ a : PlaneCoord, Measurable fun u : PlaneCoord => ENNReal.ofReal (‖u - a‖ ^ (-q)) :=
    fun a => (((measurable_id.sub_const a).norm).pow_const (-q)).ennreal_ofReal
  have hm0 : Measurable fun u : PlaneCoord => ENNReal.ofReal (‖u‖ ^ (-q)) :=
    (measurable_norm.pow_const (-q)).ennreal_ofReal
  rw [← lintegral_add_compl _ (measurableSet_closedBall (x := (0 : PlaneCoord)) (ε := 2))]
  refine add_le_add ?_ ?_
  · have hle : ∀ u : PlaneCoord, ENNReal.ofReal (‖rieszK u - rieszK (u - e)‖ ^ q) ≤
        c * (ENNReal.ofReal (‖u‖ ^ (-q)) + ENNReal.ofReal (‖u - e‖ ^ (-q))) := by
      intro u
      rw [hc, ← ENNReal.ofReal_add (Real.rpow_nonneg (norm_nonneg _) _)
        (Real.rpow_nonneg (norm_nonneg _) _), ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have key : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (a + b) ^ q ≤ 2 ^ q * (a ^ q + b ^ q) := by
        intro a b ha hb
        have h1 : a + b ≤ 2 * max a b := by
          have := le_max_left a b
          have := le_max_right a b
          linarith
        have h2 : (max a b) ^ q ≤ a ^ q + b ^ q := by
          rcases max_cases a b with ⟨h, -⟩ | ⟨h, -⟩
          · rw [h]
            exact le_add_of_nonneg_right (Real.rpow_nonneg hb _)
          · rw [h]
            exact le_add_of_nonneg_left (Real.rpow_nonneg ha _)
        calc (a + b) ^ q ≤ (2 * max a b) ^ q :=
              Real.rpow_le_rpow (by positivity) h1 hq0.le
          _ = 2 ^ q * (max a b) ^ q :=
              Real.mul_rpow (by norm_num) (le_trans ha (le_max_left _ _))
          _ ≤ 2 ^ q * (a ^ q + b ^ q) := mul_le_mul_of_nonneg_left h2 (by positivity)
      have h1 : ‖rieszK u - rieszK (u - e)‖ ≤ ‖u‖⁻¹ + ‖u - e‖⁻¹ := by
        refine (norm_sub_le _ _).trans_eq ?_
        rw [norm_rieszK, norm_rieszK]
      refine (Real.rpow_le_rpow (norm_nonneg _) h1 hq0.le).trans ?_
      refine (key _ _ (by positivity) (by positivity)).trans_eq ?_
      rw [Real.inv_rpow (norm_nonneg _), Real.inv_rpow (norm_nonneg _),
        Real.rpow_neg (norm_nonneg _), Real.rpow_neg (norm_nonneg _)]
    have hshift : ∫⁻ u in closedBall (0 : PlaneCoord) 2, ENNReal.ofReal (‖u - e‖ ^ (-q)) ≤ I3 := by
      set Φ := (closedBall (0 : PlaneCoord) 3).indicator
        (fun w => ENNReal.ofReal (‖w‖ ^ (-q))) with hΦ
      have h1 : ∫⁻ u in closedBall (0 : PlaneCoord) 2, ENNReal.ofReal (‖u - e‖ ^ (-q)) ≤
          ∫⁻ u, Φ (u - e) := by
        rw [← lintegral_indicator measurableSet_closedBall]
        refine lintegral_mono fun u => ?_
        by_cases hu : u ∈ closedBall (0 : PlaneCoord) 2
        · have hu' : u - e ∈ closedBall (0 : PlaneCoord) 3 := by
            rw [mem_closedBall_zero_iff] at hu ⊢
            exact (norm_sub_le _ _).trans (by rw [he]; linarith)
          rw [indicator_of_mem hu, hΦ, indicator_of_mem hu']
        · rw [indicator_of_not_mem hu]
          exact zero_le _
      refine h1.trans_eq ?_
      rw [lintegral_sub_right_eq_self Φ e, hΦ, lintegral_indicator measurableSet_closedBall]
    calc ∫⁻ u in closedBall (0 : PlaneCoord) 2,
          ENNReal.ofReal (‖rieszK u - rieszK (u - e)‖ ^ q)
        ≤ ∫⁻ u in closedBall (0 : PlaneCoord) 2,
          c * (ENNReal.ofReal (‖u‖ ^ (-q)) + ENNReal.ofReal (‖u - e‖ ^ (-q))) :=
          lintegral_mono hle
      _ = c * (I2 + ∫⁻ u in closedBall (0 : PlaneCoord) 2,
            ENNReal.ofReal (‖u - e‖ ^ (-q))) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hm0]
      _ ≤ c * (I2 + I3) := mul_le_mul_left' (add_le_add_left hshift _) _
  · have hle : ∀ u ∈ (closedBall (0 : PlaneCoord) 2)ᶜ,
        ENNReal.ofReal (‖rieszK u - rieszK (u - e)‖ ^ q) ≤
          c * ENNReal.ofReal (‖u‖ ^ (-(2 * q))) := by
      intro u hu
      rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hu
      rw [hc, ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hu0 : 0 < ‖u‖ := by linarith
      have hue : ‖u‖ / 2 ≤ ‖u - e‖ := by
        have h := norm_sub_norm_le u e
        rw [he] at h
        linarith
      have hue0 : 0 < ‖u - e‖ := by linarith
      have h1 : ‖rieszK u - rieszK (u - e)‖ ≤ 2 * (‖u‖ ^ 2)⁻¹ := by
        rw [rieszK_sub_norm (norm_pos_iff.1 hu0) (norm_pos_iff.1 hue0), sub_sub_cancel, he]
        rw [div_le_iff₀ (mul_pos hu0 hue0)]
        have h2 : 2 * (‖u‖ ^ 2)⁻¹ * (‖u‖ * ‖u - e‖) = 2 * ‖u - e‖ / ‖u‖ := by
          field_simp
          ring
        rw [h2, le_div_iff₀ hu0]
        linarith
      refine (Real.rpow_le_rpow (norm_nonneg _) h1 hq0.le).trans_eq ?_
      rw [Real.mul_rpow (by norm_num) (by positivity), Real.inv_rpow (by positivity),
        ← Real.rpow_natCast ‖u‖ 2, ← Real.rpow_mul hu0.le, ← Real.rpow_neg hu0.le]
      norm_num
    refine (setLIntegral_mono' measurableSet_closedBall.compl hle).trans_eq ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

private theorem kernel_scale {q : ℝ} (hq0 : 0 < q) (h : PlaneCoord) (hh : h ≠ 0) :
    ∫⁻ w, ENNReal.ofReal (‖rieszK w - rieszK (w - h)‖ ^ q) =
      ENNReal.ofReal (‖h‖ ^ (2 - q)) *
        ∫⁻ u, ENNReal.ofReal (‖rieszK u - rieszK (u - ‖h‖⁻¹ • h)‖ ^ q) := by
  set d := ‖h‖ with hdd
  have hd : 0 < d := norm_pos_iff.2 hh
  set e := d⁻¹ • h with he
  set Φ : PlaneCoord → ℝ≥0∞ := fun w => ENNReal.ofReal (‖rieszK w - rieszK (w - h)‖ ^ q) with hΦ
  have hΦm : Measurable Φ :=
    (((measurable_rieszK.sub (measurable_rieszK.comp
      (measurable_id.sub_const h))).norm).pow_const q).ennreal_ofReal
  have h1 : ∫⁻ u, Φ (d • u) = ENNReal.ofReal ((d ^ 2)⁻¹) * ∫⁻ w, Φ w := by
    have hmap := Measure.map_addHaar_smul (volume : Measure PlaneCoord) hd.ne'
    rw [← lintegral_map hΦm (measurable_const_smul d), hmap, lintegral_smul_measure,
      finrank_euclideanSpace_fin, abs_of_pos (by positivity)]
  have h2 : ∀ u, Φ (d • u) = ENNReal.ofReal (d ^ (-q)) *
      ENNReal.ofReal (‖rieszK u - rieszK (u - e)‖ ^ q) := by
    intro u
    have hs : d • u - h = d • (u - e) := by
      rw [smul_sub, he, smul_inv_smul₀ hd.ne']
    simp only [hΦ]
    rw [hs, rieszK_smul hd, rieszK_smul hd, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hd.le), Real.mul_rpow (inv_nonneg.2 hd.le)
        (norm_nonneg _), Real.inv_rpow hd.le, ← Real.rpow_neg hd.le,
      ENNReal.ofReal_mul (Real.rpow_nonneg hd.le _)]
  rw [lintegral_congr h2, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h1
  have h3 : ENNReal.ofReal (d ^ 2) * ENNReal.ofReal ((d ^ 2)⁻¹) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity),
      ENNReal.ofReal_one]
  have h4 : ENNReal.ofReal (d ^ 2) * ENNReal.ofReal (d ^ (-q)) =
      ENNReal.ofReal (d ^ (2 - q)) := by
    rw [← ENNReal.ofReal_mul (by positivity), sub_eq_add_neg, Real.rpow_add hd]
    norm_num
  calc ∫⁻ w, Φ w = ENNReal.ofReal (d ^ 2) * ENNReal.ofReal ((d ^ 2)⁻¹) * ∫⁻ w, Φ w := by
        rw [h3, one_mul]
    _ = ENNReal.ofReal (d ^ 2) * (ENNReal.ofReal (d ^ (-q)) *
          ∫⁻ u, ENNReal.ofReal (‖rieszK u - rieszK (u - e)‖ ^ q)) := by
        rw [mul_assoc, ← h1]
    _ = _ := by rw [← mul_assoc, h4]

/-- **Morrey's two point inequality** in the plane for `p > 2`. -/
theorem morreyTwoPoint (p : ℝ≥0∞) (hp : IsSobolevExponent p) (hp2 : 2 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : PlaneCoord → ℝ, ContDiff ℝ 1 g → HasCompactSupport g →
      ∀ x y : PlaneCoord,
        ‖g x - g y‖ ≤ C * ‖x - y‖ ^ (1 - 2 / p.toReal) *
          (eLpNorm (fun z => ‖fderiv ℝ g z‖) p volume).toReal := by
  have hP2 : 2 < p.toReal := by
    have := ENNReal.toReal_strict_mono hp.2.ne hp2
    simpa using this
  set P := p.toReal with hP
  set Q := P.conjExponent with hQ
  have hPQ : P.IsConjExponent Q := Real.IsConjExponent.conjExponent (by linarith)
  have hQ1 : 1 < Q := hPQ.symm.one_lt
  have hQ0 : 0 < Q := hPQ.symm.pos
  have hQ2 : Q < 2 := by
    rw [hQ, Real.conjExponent, div_lt_iff₀ (by linarith)]
    linarith
  obtain ⟨M, hM, hbound⟩ := unit_kernel_bound hQ1 hQ2
  refine ⟨(1 / (2 * Real.pi)) * M.toReal ^ (1 / Q) + 1, by positivity,
    fun g hg hgcs x y => ?_⟩
  set N := (eLpNorm (fun z => ‖fderiv ℝ g z‖) p volume).toReal with hN
  have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
  have hC0 : 0 ≤ (1 / (2 * Real.pi)) * M.toReal ^ (1 / Q) := by positivity
  rcases eq_or_ne x y with rfl | hxy
  · rw [sub_self, norm_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg _) _)) hN0
  set h := x - y with hh
  have hh0 : h ≠ 0 := sub_ne_zero.2 hxy
  have hd : 0 < ‖h‖ := norm_pos_iff.2 hh0
  set D : PlaneCoord → ℝ := fun z => ‖fderiv ℝ g z‖ with hD
  set k : PlaneCoord → ℝ := fun z => ‖rieszK (x - z) - rieszK (y - z)‖ with hk
  have hcont : Continuous (fderiv ℝ g) := hg.continuous_fderiv le_rfl
  have hDmem : Memℒp D p volume :=
    hcont.norm.memℒp_of_hasCompactSupport (hgcs.fderiv ℝ).norm
  have hkm : Measurable k :=
    ((measurable_rieszK.comp (measurable_const.sub measurable_id)).sub
      (measurable_rieszK.comp (measurable_const.sub measurable_id))).norm
  have hk0 : ∀ z, 0 ≤ k z := fun z => norm_nonneg _
  have hD0 : ∀ z, 0 ≤ D z := fun z => norm_nonneg _
  have hlin : ∫⁻ z, ENNReal.ofReal (k z ^ Q) ≤ ENNReal.ofReal (‖h‖ ^ (2 - Q)) * M := by
    have h1 : ∫⁻ z, ENNReal.ofReal (k z ^ Q) =
        ∫⁻ w, ENNReal.ofReal (‖rieszK w - rieszK (w - h)‖ ^ Q) := by
      have hΨ : Measurable fun w : PlaneCoord =>
          ENNReal.ofReal (‖rieszK w - rieszK (w - h)‖ ^ Q) :=
        (((measurable_rieszK.sub (measurable_rieszK.comp
          (measurable_id.sub_const h))).norm).pow_const Q).ennreal_ofReal
      rw [← (Measure.measurePreserving_sub_left (volume : Measure PlaneCoord) x).lintegral_comp hΨ]
      refine lintegral_congr fun z => ?_
      have e : x - z - h = y - z := by rw [hh]; abel
      simp only [hk, e]
    rw [h1, kernel_scale hQ0 h hh0]
    refine mul_le_mul_left' (hbound _ ?_) _
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hd.ne']
  have htop : ENNReal.ofReal (‖h‖ ^ (2 - Q)) * M ≠ ∞ :=
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hM).ne
  have hkint : Integrable (fun z => k z ^ Q) volume :=
    ⟨(hkm.pow_const Q).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal
        (Eventually.of_forall fun z => Real.rpow_nonneg (hk0 z) _)).2
        (lt_of_le_of_lt hlin htop.lt_top)⟩
  have hkQ : ∫ z, k z ^ Q ≤ ‖h‖ ^ (2 - Q) * M.toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun z => Real.rpow_nonneg (hk0 z) _)
      (hkm.pow_const Q).aestronglyMeasurable]
    refine (ENNReal.toReal_mono htop hlin).trans_eq ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)]
  have hkmem : Memℒp k (ENNReal.ofReal Q) volume := by
    refine (integrable_norm_rpow_iff hkm.aestronglyMeasurable
      (ENNReal.ofReal_pos.2 hQ0).ne' ENNReal.ofReal_ne_top).1 ?_
    rw [ENNReal.toReal_ofReal hQ0.le]
    refine hkint.congr (Eventually.of_forall fun z => ?_)
    simp only [Real.norm_of_nonneg (hk0 z)]
  have hDkint : Integrable (fun z => D z * k z) volume := by
    refine ((integrable_norm_mul g hg hgcs x).add (integrable_norm_mul g hg hgcs y)).mono'
      (hcont.norm.measurable.mul hkm).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hD0 z) (hk0 z))]
    simp only [Pi.add_apply]
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hD0 z)
    refine (norm_sub_le _ _).trans_eq ?_
    rw [norm_rieszK, norm_rieszK]
  have hdiff : g x - g y = (1 / (2 * Real.pi)) *
      ∫ z, fderiv ℝ g z (rieszK (x - z) - rieszK (y - z)) := by
    have hx : g x = (1 / (2 * Real.pi)) * ∫ z, fderiv ℝ g z (rieszK (x - z)) :=
      rieszRepresentation g hg hgcs x
    have hy : g y = (1 / (2 * Real.pi)) * ∫ z, fderiv ℝ g z (rieszK (y - z)) :=
      rieszRepresentation g hg hgcs y
    rw [hx, hy, ← mul_sub,
      ← integral_sub (integrable_rep g hg hgcs x) (integrable_rep g hg hgcs y)]
    simp only [map_sub]
  have h1 : ‖g x - g y‖ ≤ (1 / (2 * Real.pi)) * ∫ z, D z * k z := by
    rw [hdiff, norm_mul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi))]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact norm_integral_le_of_norm_le hDkint
      (Eventually.of_forall fun z => (fderiv ℝ g z).le_opNorm _)
  have hPp : ENNReal.ofReal P = p := ENNReal.ofReal_toReal hp.2.ne
  have h2 : ∫ z, D z * k z ≤ (∫ z, D z ^ P) ^ (1 / P) * (∫ z, k z ^ Q) ^ (1 / Q) := by
    have := integral_mul_norm_le_Lp_mul_Lq (μ := (volume : Measure PlaneCoord)) (f := D) (g := k)
      hPQ (by rw [hPp]; exact hDmem) hkmem
    simpa only [Real.norm_of_nonneg (hD0 _), Real.norm_of_nonneg (hk0 _)] using this
  have h3 : N = (∫ z, D z ^ P) ^ (1 / P) := by
    have hp0 : p ≠ 0 := (lt_trans two_pos hp2).ne'
    rw [hN, hDmem.eLpNorm_eq_integral_rpow_norm hp0 hp.2.ne,
      ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun z =>
        Real.rpow_nonneg (norm_nonneg _) _) _), ← hP, one_div]
    simp only [Real.norm_of_nonneg (hD0 _)]
  have h4 : (∫ z, k z ^ Q) ^ (1 / Q) ≤ ‖h‖ ^ (1 - 2 / P) * M.toReal ^ (1 / Q) := by
    have hexp : (2 - Q) * (1 / Q) = 1 - 2 / P := by
      have h5 : P⁻¹ + Q⁻¹ = 1 := hPQ.inv_add_inv_conj
      have h6 : (2 - Q) * (1 / Q) = 2 * Q⁻¹ - 1 := by
        rw [one_div, sub_mul, mul_inv_cancel₀ hQ0.ne']
      rw [h6, div_eq_mul_inv]
      linarith
    refine (Real.rpow_le_rpow (integral_nonneg fun z => Real.rpow_nonneg (hk0 z) _) hkQ
      (by positivity)).trans_eq ?_
    rw [Real.mul_rpow (Real.rpow_nonneg (norm_nonneg _) _) ENNReal.toReal_nonneg,
      ← Real.rpow_mul (norm_nonneg _), hexp]
  have hα : 0 ≤ ‖h‖ ^ (1 - 2 / P) := Real.rpow_nonneg (norm_nonneg _) _
  calc ‖g x - g y‖ ≤ (1 / (2 * Real.pi)) * ∫ z, D z * k z := h1
    _ ≤ (1 / (2 * Real.pi)) * (N * (‖h‖ ^ (1 - 2 / P) * M.toReal ^ (1 / Q))) := by
        refine mul_le_mul_of_nonneg_left (h2.trans ?_) (by positivity)
        rw [← h3]
        exact mul_le_mul_of_nonneg_left h4 hN0
    _ = ((1 / (2 * Real.pi)) * M.toReal ^ (1 / Q)) * ‖h‖ ^ (1 - 2 / P) * N := by ring
    _ ≤ ((1 / (2 * Real.pi)) * M.toReal ^ (1 / Q) + 1) * ‖h‖ ^ (1 - 2 / P) * N :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right zero_le_one) hα) hN0

/-! ### Summary -/

/-- The representation formula and the two point Morrey inequality. -/
def RieszMorreyAnalysis : Prop :=
  (∀ g : PlaneCoord → ℝ, ContDiff ℝ 1 g → HasCompactSupport g → ∀ x : PlaneCoord,
    g x = (1 / (2 * Real.pi)) *
      ∫ z, fderiv ℝ g z ((‖x - z‖ ^ 2)⁻¹ • (x - z)) ∂volume) ∧
  (∀ p : ℝ≥0∞, IsSobolevExponent p → 2 < p →
    ∃ C : ℝ, 0 < C ∧ ∀ g : PlaneCoord → ℝ, ContDiff ℝ 1 g → HasCompactSupport g →
      ∀ x y : PlaneCoord,
        ‖g x - g y‖ ≤ C * ‖x - y‖ ^ (1 - 2 / p.toReal) *
          (eLpNorm (fun z => ‖fderiv ℝ g z‖) p volume).toReal)

theorem rieszMorreyAnalysis : RieszMorreyAnalysis :=
  ⟨rieszRepresentation, morreyTwoPoint⟩

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Riesz

