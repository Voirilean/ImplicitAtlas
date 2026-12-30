import ImplicitAtlas.Specs.Full.HF.CappedOrbits
import ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Source

/-!
# Disk area integral and global primitive of `f^* ω` on a neighborhood of `D²`

For any `SmoothDisk M u f`, `f` is `C²` on an open ball `ball (0 : ℂ) R` with `R > 1`.
Cutting off the pullback density `z ↦ ω_{f(z)}(df_z(1), df_z(i))` smoothly outside
`ball (0 : ℂ) R'` (`1 < R' < R`) and applying the radial Poincaré primitive `Source.beta`,
we obtain a global `C¹` 1-form `β : ℂ → ℂ →L[ℝ] ℝ` whose exterior derivative agrees with
`f^* ω` on `ball (0 : ℂ) R'` and whose boundary integral along `t ↦ exp (2π i t)` equals
`diskArea M f`.
-/

set_option maxSynthPendingDepth 3

noncomputable section

open scoped Classical Manifold ContDiff Topology
open Set Metric Filter MeasureTheory intervalIntegral Complex
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.HF
open ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Forms
open ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Target
open ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Source

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.AreaAction.DiskIntegral

/-! ### Polar coordinate formula for `Source.beta` -/

def unitRay (t : ℝ) : ℂ := (Circle.exp (2 * Real.pi * t) : ℂ)

theorem unitRay_eq_exp (t : ℝ) :
    unitRay t = Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) := rfl

theorem unitRay_re (t : ℝ) : (unitRay t).re = Real.cos (2 * Real.pi * t) := by
  rw [unitRay_eq_exp, Complex.exp_ofReal_mul_I_re]

theorem unitRay_im (t : ℝ) : (unitRay t).im = Real.sin (2 * Real.pi * t) := by
  rw [unitRay_eq_exp, Complex.exp_ofReal_mul_I_im]

theorem unitRay_norm (t : ℝ) : ‖unitRay t‖ = 1 := by
  rw [unitRay_eq_exp, Complex.norm_eq_abs, Complex.abs_exp_ofReal_mul_I]

theorem unitRay_normSq (t : ℝ) : Complex.normSq (unitRay t) = 1 := by
  rw [Complex.normSq_eq_norm_sq, unitRay_norm, one_pow]

theorem hasDerivAt_unitRay (t : ℝ) :
    HasDerivAt unitRay ((2 * Real.pi * Complex.I) * unitRay t) t := by
  have h1 : HasDerivAt (fun s : ℝ => ((2 * Real.pi * s : ℝ) : ℂ) * Complex.I)
      (((2 * Real.pi : ℝ) : ℂ) * Complex.I) t := by
    have ha : HasDerivAt (fun s : ℝ => 2 * Real.pi * s) (2 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
    exact (ha.ofReal_comp).mul_const Complex.I
  have h2 := h1.cexp
  refine h2.congr_deriv ?_
  rw [unitRay_eq_exp]
  push_cast
  ring

private theorem beta_apply {h : ℂ → ℝ} (hh : ContDiff ℝ 1 h) (z v : ℂ) :
    beta h z v = ∫ r in (0 : ℝ)..1, r * h (r • z) * det2 z v := by
  have hcont : Continuous fun r : ℝ => r • wg h (0 + r • (z - 0)) (z - 0) := by
    refine continuous_id.smul ?_
    have hwc : Continuous (wg h) := continuous_iff_continuousOn_univ.mpr (wg_closed hh).cont
    have hw : Continuous fun r : ℝ => wg h (0 + r • (z - 0)) :=
      hwc.comp (continuous_const.add (continuous_id.smul continuous_const))
    exact hw.clm_apply continuous_const
  unfold beta prim
  rw [ContinuousLinearMap.intervalIntegral_apply (hcont.intervalIntegrable 0 1)]
  refine intervalIntegral.integral_congr fun r _ => ?_
  simp only [zero_add, sub_zero, ContinuousLinearMap.smul_apply, wg, det2L_apply, smul_eq_mul]
  ring

private theorem beta_on_unitRay {h : ℂ → ℝ} (hh : ContDiff ℝ 1 h) (t : ℝ) :
    beta h (unitRay t) ((2 * Real.pi * Complex.I) * unitRay t) =
      ∫ r in (0 : ℝ)..1, (2 * Real.pi * r) * h (r • unitRay t) := by
  rw [beta_apply hh]
  have hd : det2 (unitRay t) ((2 * Real.pi * Complex.I) * unitRay t) = 2 * Real.pi := by
    have hsm : (2 * Real.pi * Complex.I) * unitRay t =
        (2 * Real.pi : ℝ) • (unitRay t * Complex.I) := by
      rw [Complex.real_smul]
      push_cast
      ring
    rw [hsm]
    have hlin : det2 (unitRay t) ((2 * Real.pi : ℝ) • (unitRay t * Complex.I)) =
        (2 * Real.pi) * det2 (unitRay t) (unitRay t * Complex.I) := by
      rw [← det2L_apply, _root_.map_smul, smul_eq_mul, det2L_apply]
    rw [hlin, det2_self_I, unitRay_normSq, mul_one]
  refine intervalIntegral.integral_congr fun r _ => ?_
  rw [hd]
  ring

private def polarMap (p : ℝ × ℝ) : ℂ := p.1 • unitRay p.2

private def polarSquare : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1

private theorem polarMap_injOn : InjOn polarMap polarSquare := by
  rintro ⟨r1, t1⟩ ⟨hr1, ht1⟩ ⟨r2, t2⟩ ⟨hr2, ht2⟩ heq
  have hnorm : r1 = r2 := by
    have h1 := congrArg (fun z : ℂ => ‖z‖) heq
    simp only [polarMap, norm_smul, Real.norm_eq_abs, unitRay_norm, mul_one,
      abs_of_pos hr1.1, abs_of_pos hr2.1] at h1
    exact h1
  subst hnorm
  have hray : unitRay t1 = unitRay t2 := by
    have hne : (r1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr1.1.ne'
    simp only [polarMap, Complex.real_smul] at heq
    exact mul_left_cancel₀ hne heq
  rw [unitRay_eq_exp, unitRay_eq_exp, Complex.exp_eq_exp_iff_exists_int] at hray
  obtain ⟨k, hk⟩ := hray
  have hre : 2 * Real.pi * t1 = 2 * Real.pi * t2 + (k : ℝ) * (2 * Real.pi) := by
    have h := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.add_im, Complex.intCast_re, Complex.intCast_im,
      Complex.re_ofNat, Complex.im_ofNat, mul_one, mul_zero, add_zero, sub_zero,
      zero_mul, zero_add] at h
    linarith
  have hk_real : (k : ℝ) = t1 - t2 := by
    have hpi : 2 * Real.pi ≠ 0 := by positivity
    have h0 : 2 * Real.pi * ((k : ℝ) - (t1 - t2)) = 0 := by linarith
    rcases mul_eq_zero.mp h0 with hpi0 | hdiff
    · exact absurd hpi0 hpi
    · linarith
  have hk_lt : (k : ℝ) < 1 := by linarith [ht1.2, ht2.1]
  have hk_gt : (-1 : ℝ) < (k : ℝ) := by linarith [ht1.1, ht2.2]
  have hk0 : k = 0 := by
    have h1 : k < 1 := by exact_mod_cast hk_lt
    have h2 : -1 < k := by exact_mod_cast hk_gt
    omega
  subst hk0
  have ht : t1 = t2 := by simp at hk_real; linarith
  exact Prod.ext rfl ht

private theorem polarMap_image_subset : polarMap '' polarSquare ⊆ {z : ℂ | ‖z‖ ≤ 1} := by
  rintro _ ⟨⟨r, t⟩, ⟨hr, _⟩, rfl⟩
  simp only [mem_setOf_eq, polarMap, norm_smul, Real.norm_eq_abs, unitRay_norm, mul_one,
    abs_of_pos hr.1]
  exact hr.2.le

private theorem disk_diff_polarMap_subset :
    {z : ℂ | ‖z‖ ≤ 1} \ (polarMap '' polarSquare) ⊆
      Metric.sphere (0 : ℂ) 1 ∪ {z : ℂ | z.im = 0} := by
  intro z ⟨hz_le, hz_nmem⟩
  by_cases h1 : ‖z‖ = 1
  · left; simpa [Metric.mem_sphere] using h1
  · right
    by_contra him
    have hz_ne : z ≠ 0 := fun h0 => him (by simp [h0])
    have hr_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
    have hr_lt : ‖z‖ < 1 := lt_of_le_of_ne hz_le h1
    set θ := Complex.arg z with hθ
    have hθ_le : θ ≤ Real.pi := Complex.arg_le_pi z
    have hθ_gt : -Real.pi < θ := Complex.neg_pi_lt_arg z
    have hθ_ne0 : θ ≠ 0 := by
      intro h0
      have := Complex.arg_eq_zero_iff.mp h0
      exact him this.2
    have hθ_nepi : θ ≠ Real.pi := by
      intro hpi
      have := Complex.arg_eq_pi_iff.mp hpi
      exact him this.2
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    set t : ℝ := if 0 < θ then θ / (2 * Real.pi) else (θ + 2 * Real.pi) / (2 * Real.pi)
    have ht_mem : t ∈ Ioo (0 : ℝ) 1 := by
      by_cases hp : 0 < θ
      · simp only [t, if_pos hp]
        constructor
        · positivity
        · rw [div_lt_one (by positivity)]; linarith
      · simp only [t, if_neg hp]
        have hlt : θ < 0 := lt_of_le_of_ne (not_lt.mp hp) hθ_ne0
        constructor
        · rw [lt_div_iff₀ (by positivity)]; linarith
        · rw [div_lt_one (by positivity)]; linarith
    have hval : polarMap (‖z‖, t) = z := by
      have hexp : Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) = Complex.exp (θ * Complex.I) := by
        by_cases hp : 0 < θ
        · simp only [t, if_pos hp]
          have : 2 * Real.pi * (θ / (2 * Real.pi)) = θ := by field_simp
          rw [this]
        · simp only [t, if_neg hp]
          have : 2 * Real.pi * ((θ + 2 * Real.pi) / (2 * Real.pi)) = θ + 2 * Real.pi := by
            field_simp
          rw [this]
          push_cast
          rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      show ‖z‖ • unitRay t = z
      rw [unitRay_eq_exp, hexp, Complex.real_smul, Complex.norm_eq_abs]
      exact Complex.abs_mul_exp_arg_mul_I z
    exact hz_nmem ⟨(‖z‖, t), ⟨⟨hr_pos, hr_lt⟩, ht_mem⟩, hval⟩

private theorem volume_im_eq_zero : (volume : Measure ℂ) {z : ℂ | z.im = 0} = 0 := by
  have hsub : {z : ℂ | z.im = 0} = (LinearMap.range (Complex.ofRealLI : ℝ →ₗ[ℝ] ℂ) : Set ℂ) := by
    ext z
    simp only [mem_setOf_eq, SetLike.mem_coe, LinearMap.mem_range]
    constructor
    · intro h
      refine ⟨z.re, Complex.ext rfl ?_⟩
      change (z.re : ℂ).im = z.im
      rw [Complex.ofReal_im, h]
    · rintro ⟨x, rfl⟩
      change (x : ℂ).im = 0
      exact Complex.ofReal_im x
  rw [hsub]
  refine Measure.addHaar_submodule volume _ ?_
  intro htop
  have hI : Complex.I ∈ LinearMap.range (Complex.ofRealLI : ℝ →ₗ[ℝ] ℂ) := by
    rw [htop]; trivial
  obtain ⟨x, hx⟩ := hI
  have h1 : (x : ℂ) = Complex.I := hx
  have h2 := congrArg Complex.im h1
  simp at h2

theorem polarMap_image_ae_eq :
    (polarMap '' polarSquare : Set ℂ) =ᵐ[volume] {z : ℂ | ‖z‖ ≤ 1} := by
  rw [MeasureTheory.ae_eq_set]
  refine ⟨?_, ?_⟩
  · have hemp : (polarMap '' polarSquare) \ {z : ℂ | ‖z‖ ≤ 1} = ∅ :=
      Set.diff_eq_empty.mpr polarMap_image_subset
    rw [hemp, measure_empty]
  · refine measure_mono_null disk_diff_polarMap_subset ?_
    refine measure_union_null ?_ volume_im_eq_zero
    exact Measure.addHaar_sphere volume (0 : ℂ) 1

/-- Boundary integral of `Source.beta h` along `t ↦ exp (2π i t)` equals the area integral of `h`
over the closed unit disk `{z : ℂ | ‖z‖ ≤ 1}`. -/
theorem beta_circle_integral {h : ℂ → ℝ} (hh : ContDiff ℝ 1 h) :
    ∫ t in (0 : ℝ)..1,
      beta h (unitRay t) ((2 * Real.pi * Complex.I) * unitRay t) =
    ∫ z in {z : ℂ | ‖z‖ ≤ 1}, h z := by
  set e := Complex.measurableEquivRealProd with he
  set F : ℝ × ℝ → ℝ × ℝ := fun p => e (polarMap p) with hF
  have hF_eq : ∀ p : ℝ × ℝ, F p = (p.1 * Real.cos (2 * Real.pi * p.2),
      p.1 * Real.sin (2 * Real.pi * p.2)) := by
    intro p
    refine Prod.ext ?_ ?_
    · show (p.1 • unitRay p.2).re = _
      simp [Complex.real_smul, unitRay_re]
    · show (p.1 • unitRay p.2).im = _
      simp [Complex.real_smul, unitRay_im]
  set L : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ := fun p =>
    (Real.cos (2 * Real.pi * p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (-(2 * Real.pi * p.1 * Real.sin (2 * Real.pi * p.2))) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (Real.sin (2 * Real.pi * p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (2 * Real.pi * p.1 * Real.cos (2 * Real.pi * p.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hFd : ∀ p : ℝ × ℝ, HasFDerivAt F (L p) p := by
    intro p
    have hc1 : HasFDerivAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
      hasFDerivAt_fst
    have hc2 : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
      hasFDerivAt_snd
    have hθ : HasFDerivAt (fun q : ℝ × ℝ => 2 * Real.pi * q.2)
        ((2 * Real.pi) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
      simpa using hc2.const_mul (2 * Real.pi)
    have hcos : HasFDerivAt (fun q : ℝ × ℝ => Real.cos (2 * Real.pi * q.2))
        ((-Real.sin (2 * Real.pi * p.2)) • ((2 * Real.pi) • ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
      simpa [Function.comp_def] using (Real.hasDerivAt_cos (2 * Real.pi * p.2)).comp_hasFDerivAt p hθ
    have hsin : HasFDerivAt (fun q : ℝ × ℝ => Real.sin (2 * Real.pi * q.2))
        ((Real.cos (2 * Real.pi * p.2)) • ((2 * Real.pi) • ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
      simpa [Function.comp_def] using (Real.hasDerivAt_sin (2 * Real.pi * p.2)).comp_hasFDerivAt p hθ
    have h1 := hc1.mul hcos
    have h2 := hc1.mul hsin
    have hprod := h1.prod h2
    have hFeq : F = fun q : ℝ × ℝ => (q.1 * Real.cos (2 * Real.pi * q.2),
        q.1 * Real.sin (2 * Real.pi * q.2)) := funext hF_eq
    rw [hFeq]
    refine hprod.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => Prod.ext ?_ ?_
    · simp only [L, ContinuousLinearMap.prod_apply, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul]
      ring
    · simp only [L, ContinuousLinearMap.prod_apply, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul]
      ring
  have hdet : ∀ p : ℝ × ℝ, (L p).det = 2 * Real.pi * p.1 := by
    intro p
    show LinearMap.det (L p : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) = 2 * Real.pi * p.1
    rw [← LinearMap.det_toMatrix (Basis.finTwoProd ℝ), Matrix.det_fin_two]
    simp only [LinearMap.toMatrix_apply, Basis.finTwoProd_zero, Basis.finTwoProd_one,
      Basis.coe_finTwoProd_repr, L, ContinuousLinearMap.coe_coe, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_smul', ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, mul_one, mul_zero, add_zero, zero_add]
    have hsc := Real.cos_sq_add_sin_sq (2 * Real.pi * p.2)
    linear_combination 2 * Real.pi * p.1 * hsc
  have hinj : InjOn F polarSquare := fun p hp q hq hpq =>
    polarMap_injOn hp hq (e.injective hpq)
  have hmeas : MeasurableSet polarSquare := measurableSet_Ioo.prod measurableSet_Ioo
  have hcv := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure (ℝ × ℝ))
    hmeas (fun p _ => (hFd p).hasFDerivWithinAt) hinj (fun q => h (e.symm q))
  have hmp := Complex.volume_preserving_equiv_real_prod.setIntegral_image_emb
    e.measurableEmbedding (fun q => h (e.symm q)) (polarMap '' polarSquare)
  have himg : e '' (polarMap '' polarSquare) = F '' polarSquare := by
    rw [image_image]
  rw [← he] at hmp
  rw [himg] at hmp
  simp only [MeasurableEquiv.symm_apply_apply] at hmp
  have hae : ∫ z in {z : ℂ | ‖z‖ ≤ 1}, h z = ∫ z in polarMap '' polarSquare, h z :=
    (setIntegral_congr_set polarMap_image_ae_eq).symm
  rw [hae, ← hmp, hcv]
  have hintegrand :
      ∫ p in polarSquare, |(L p).det| • h (e.symm (F p)) =
        ∫ p in polarSquare, (2 * Real.pi * p.1) * h (polarMap p) := by
    refine setIntegral_congr_fun hmeas fun p hp => ?_
    simp only [hF, MeasurableEquiv.symm_apply_apply, hdet p, smul_eq_mul]
    rw [abs_of_pos (by have := hp.1.1; positivity)]
  rw [hintegrand]
  set G : ℝ × ℝ → ℝ := fun p => (2 * Real.pi * p.1) * h (polarMap p)
  have hcont : Continuous G := by
    have hp : Continuous polarMap := by
      refine continuous_fst.smul ?_
      exact continuous_subtype_val.comp (Circle.exp.continuous.comp
        (continuous_const.mul continuous_snd))
    exact (continuous_const.mul continuous_fst).mul (hh.continuous.comp hp)
  have hint : Integrable (polarSquare.indicator G) (volume.prod volume) := by
    have hsub : polarSquare ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
      Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
    have hi : IntegrableOn G polarSquare volume :=
      (hcont.continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set hsub
    rw [Measure.volume_eq_prod] at hi
    exact hi.integrable_indicator hmeas
  rw [← MeasureTheory.integral_indicator hmeas, Measure.volume_eq_prod,
    MeasureTheory.integral_prod_symm _ hint]
  have hslice : ∀ t : ℝ,
      ∫ r, polarSquare.indicator G (r, t) =
        (Ioo (0 : ℝ) 1).indicator (fun t => ∫ r in Ioo (0 : ℝ) 1, G (r, t)) t := by
    intro t
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem ht, ← MeasureTheory.integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (Eventually.of_forall fun r => ?_)
      by_cases hr : r ∈ Ioo (0 : ℝ) 1
      · simp [polarSquare, hr, ht]
      · simp [polarSquare, hr, ht]
    · rw [indicator_of_not_mem ht]
      have h0 : (fun r => polarSquare.indicator G (r, t)) = fun _ => 0 := by
        funext r
        exact indicator_of_not_mem (fun hc => ht hc.2) _
      rw [h0, MeasureTheory.integral_zero]
  simp_rw [hslice]
  rw [MeasureTheory.integral_indicator measurableSet_Ioo,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [beta_on_unitRay hh t, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]
  rfl

/-! ### Smoothness and global primitive of the pullback density of a `SmoothDisk` -/

section Pullback

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MetricSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- Pointwise symplectic area density `ω_{f(z)}(df_z(1), df_z(i))` of a map `f : ℂ → X`. -/
def diskDensity (M : GW.ClosedSymplectic E X) (f : ℂ → X) (z : ℂ) : ℝ :=
  M.symp.omega (f z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f z (1 : ℂ))
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f z Complex.I)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] in
theorem diskArea_eq_setIntegral (M : GW.ClosedSymplectic E X) (f : ℂ → X) :
    diskArea M f = ∫ z in {z : ℂ | ‖z‖ ≤ 1}, diskDensity M f z := rfl

theorem diskDensity_eq_form (M : GW.ClosedSymplectic E X) {f : ℂ → X} {x : X} {z : ℂ}
    (hf : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 2 f z) (hxs : f z ∈ (chartAt E x).source) :
    diskDensity M f z =
      form M x (chartAt E x (f z))
        (fderiv ℝ (fun w => chartAt E x (f w)) z 1)
        (fderiv ℝ (fun w => chartAt E x (f w)) z Complex.I) := by
  set U : ℂ → E := fun w => chartAt E x (f w) with hU
  have hU_sm : ContDiffAt ℝ 2 U z := by
    have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 2 (extChartAt 𝓘(ℝ, E) x) (f z) :=
      (contMDiffAt_extChartAt' hxs).of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
    exact (h1.comp z hf).contDiffAt
  have hU_diff : DifferentiableAt ℝ U z := hU_sm.differentiableAt (by norm_num)
  have htar : U z ∈ (chartAt E x).target := (chartAt E x).map_source hxs
  have hsym : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x).symm (U z) :=
    mdifferentiableAt_atlas_symm (chart_mem_atlas E x) htar
  have hev : f =ᶠ[𝓝 z] (chartAt E x).symm ∘ U := by
    filter_upwards [hf.continuousAt.preimage_mem_nhds ((chartAt E x).open_source.mem_nhds hxs)]
      with w hw
    exact ((chartAt E x).left_inv hw).symm
  have hD : ∀ v : ℂ, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f z v : E) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x).symm (U z) (fderiv ℝ U z v) := by
    intro v
    have hcomp : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ((chartAt E x).symm ∘ U) z =
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x).symm (U z)).comp
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z) :=
      mfderiv_comp z hsym hU_diff.mdifferentiableAt
    have h1 := hev.mfderiv_eq (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, E))
    rw [hcomp, mfderiv_eq_fderiv] at h1
    exact DFunLike.congr_fun h1 v
  have hpt : (chartAt E x).symm (U z) = f z := (chartAt E x).left_inv hxs
  have key : ∀ (a b : X), a = b → ∀ s t : E, M.symp.omega a s t = M.symp.omega b s t := by
    rintro a _ rfl s t; rfl
  rw [form_apply, chart_form M x htar]
  unfold diskDensity
  refine (key _ _ hpt.symm _ _).trans ?_
  exact congrArg₂ (fun s t : E => M.symp.omega ((chartAt E x).symm (U z)) s t) (hD 1) (hD Complex.I)

theorem contMDiffAt_two_eventually (_M : GW.ClosedSymplectic E X) {f : ℂ → X} {z : ℂ}
    (hf : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 2 f z) :
    ∀ᶠ w in 𝓝 z, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 2 f w := by
  set x := f z
  have hxs : x ∈ (chartAt E x).source := mem_chart_source E x
  set U : ℂ → E := fun w => chartAt E x (f w)
  have hU2 : ContDiffAt ℝ 2 U z := by
    have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 2 (extChartAt 𝓘(ℝ, E) x) (f z) :=
      (contMDiffAt_extChartAt' hxs).of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
    exact (h1.comp z hf).contDiffAt
  have hev_U : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ 2 U w := hU2.eventually (by simp)
  have hev_src : ∀ᶠ w in 𝓝 z, f w ∈ (chartAt E x).source :=
    hf.continuousAt.preimage_mem_nhds ((chartAt E x).open_source.mem_nhds hxs)
  filter_upwards [hev_U, eventually_eventually_nhds.mpr hev_src, hev_src] with w hwU hwsrc_ev hwsrc
  have htar : U w ∈ (extChartAt 𝓘(ℝ, E) x).target := by
    rw [ext_target]
    exact (chartAt E x).map_source hwsrc
  have hsym : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 2 (extChartAt 𝓘(ℝ, E) x).symm (U w) :=
    ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x).contMDiffAt
      ((isOpen_extChartAt_target x).mem_nhds htar)).of_le
      (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  have hcomp : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 2 ((chartAt E x).symm ∘ U) w :=
    hsym.comp w hwU.contMDiffAt
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [hwsrc_ev] with y hy
  exact ((chartAt E x).left_inv hy).symm

theorem diskDensity_contDiffAt (M : GW.ClosedSymplectic E X) {f : ℂ → X} {z : ℂ}
    (hf : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 2 f z) :
    ContDiffAt ℝ 1 (diskDensity M f) z := by
  set x := f z
  have hxs : x ∈ (chartAt E x).source := mem_chart_source E x
  set U : ℂ → E := fun w => chartAt E x (f w) with hU
  have hU2 : ContDiffAt ℝ 2 U z := by
    have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 2 (extChartAt 𝓘(ℝ, E) x) (f z) :=
      (contMDiffAt_extChartAt' hxs).of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
    exact (h1.comp z hf).contDiffAt
  have hDU : ContDiffAt ℝ 1 (fderiv ℝ U) z := hU2.fderiv_right (m := 1) (by norm_num)
  have hA : ContDiffAt ℝ 1 (fun w => form M x (U w)) z :=
    ContDiffAt.comp z (g := form M x)
      ((form_contDiffAt M x ((chartAt E x).map_source hxs)).of_le
        (WithTop.coe_le_coe.2 (le_top : (1 : ℕ∞) ≤ ⊤)))
      (hU2.of_le (by norm_num))
  have hsm : ContDiffAt ℝ 1
      (fun w => form M x (U w) (fderiv ℝ U w 1) (fderiv ℝ U w Complex.I)) z :=
    (hA.clm_apply (hDU.clm_apply contDiffAt_const)).clm_apply (hDU.clm_apply contDiffAt_const)
  refine hsm.congr_of_eventuallyEq ?_
  have hev_sm : ∀ᶠ w in 𝓝 z, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 2 f w :=
    contMDiffAt_two_eventually M hf
  have hev_src : ∀ᶠ w in 𝓝 z, f w ∈ (chartAt E x).source :=
    hf.continuousAt.preimage_mem_nhds ((chartAt E x).open_source.mem_nhds hxs)
  filter_upwards [hev_sm, hev_src] with w hw1 hw2
  exact diskDensity_eq_form M hw1 hw2

/-- Any `SmoothDisk M u f` is `C²` on an open ball `ball (0 : ℂ) R` for some `R > 1`. -/
theorem smoothDisk_ball (M : GW.ClosedSymplectic E X) {γ : LoopCircle → X}
    {u : Cap γ} {f : ℂ → X} (hf : SmoothDisk M u f) :
    ∃ R : ℝ, 1 < R ∧ ∀ z ∈ ball (0 : ℂ) R, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 2 f z := by
  have hopen : IsOpen {z : ℂ | ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 2 f z} := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    exact contMDiffAt_two_eventually M hz
  have hsub : closedBall (0 : ℂ) 1 ⊆ {z : ℂ | ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 2 f z} := by
    intro z hz
    exact (hf.2 ⟨z, by simpa [Metric.mem_closedBall] using hz⟩).of_le
      (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  have hcomp : IsCompact (closedBall (0 : ℂ) 1) := isCompact_closedBall 0 1
  obtain ⟨ε, hε, hthick⟩ := hcomp.exists_thickening_subset_open hopen hsub
  refine ⟨1 + ε, by linarith, fun z hz => hthick ?_⟩
  rw [Metric.mem_thickening_iff]
  by_cases h1 : ‖z‖ ≤ 1
  · exact ⟨z, by simpa [Metric.mem_closedBall] using h1, by rwa [dist_self]⟩
  · push_neg at h1
    have hzp : 0 < ‖z‖ := by linarith
    set w : ℂ := (‖z‖⁻¹ : ℝ) • z
    have hw_norm : ‖w‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hzp), inv_mul_cancel₀ hzp.ne']
    refine ⟨w, by simpa [Metric.mem_closedBall] using hw_norm.le, ?_⟩
    have hdiff : z - w = ((‖z‖ - 1) * ‖z‖⁻¹ : ℝ) • z := by
      dsimp only [w]
      rw [Complex.real_smul, Complex.real_smul]
      have hne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hzp.ne'
      push_cast
      rw [sub_mul, mul_inv_cancel₀ hne, one_mul, sub_mul, one_mul]
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs]
    have hpos : 0 < (‖z‖ - 1) * ‖z‖⁻¹ := mul_pos (by linarith) (inv_pos.mpr hzp)
    rw [abs_of_pos hpos, mul_assoc, inv_mul_cancel₀ hzp.ne', mul_one]
    have hz' : ‖z‖ < 1 + ε := by simpa [Metric.mem_ball] using hz
    linarith

/-- Global `C¹` primitive 1-form `β` on `ℂ` matching `f^* ω` on an open ball `ball 0 R'`
(`1 < R'`) and integrating around `S¹` to `diskArea M f`. -/
theorem exists_disk_primitive (M : GW.ClosedSymplectic E X) {γ : LoopCircle → X}
    {u : Cap γ} {f : ℂ → X} (hf : SmoothDisk M u f) :
    ∃ (R' : ℝ) (β : ℂ → ℂ →L[ℝ] ℝ),
      1 < R' ∧
      (∀ z ∈ ball (0 : ℂ) R', ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 2 f z) ∧
      ContDiff ℝ 1 β ∧
      (∀ z ∈ ball (0 : ℂ) R', ∀ a b : ℂ,
        fderiv ℝ β z a b - fderiv ℝ β z b a = diskDensity M f z * det2 a b) ∧
      (∫ t in (0 : ℝ)..1,
        β (unitRay t) ((2 * Real.pi * Complex.I) * unitRay t)) = diskArea M f := by
  obtain ⟨R, hR, hfsm⟩ := smoothDisk_ball M hf
  set R' : ℝ := (2 + R) / 3
  set R'' : ℝ := (1 + 2 * R) / 3
  have h1R' : 1 < R' := by dsimp only [R']; linarith
  have hR'R'' : R' < R'' := by dsimp only [R', R'']; linarith
  have hR''R : R'' < R := by dsimp only [R'']; linarith
  let χ : ContDiffBump (0 : ℂ) := ⟨R', R'', by linarith, hR'R''⟩
  set hcut : ℂ → ℝ := fun z => if z ∈ ball (0 : ℂ) R then χ z * diskDensity M f z else 0
  have hhcut_sm : ContDiff ℝ 1 hcut := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ ball (0 : ℂ) R
    · have h1 : ContDiffAt ℝ 1 (fun w => χ w * diskDensity M f w) z :=
        (χ.contDiff (n := 1)).contDiffAt.mul (diskDensity_contDiffAt M (hfsm z hz))
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      simp only [hcut, if_pos hw]
    · have hz_out : z ∉ closedBall (0 : ℂ) χ.rOut := by
        intro hc
        have hle : dist z 0 ≤ R'' := Metric.mem_closedBall.mp hc
        exact hz (Metric.mem_ball.mpr (by linarith))
      have h0 : ContDiffAt ℝ 1 (fun _ : ℂ => (0 : ℝ)) z := contDiffAt_const
      refine h0.congr_of_eventuallyEq ?_
      filter_upwards [(Metric.isClosed_ball : IsClosed (closedBall (0 : ℂ) χ.rOut)).isOpen_compl.mem_nhds hz_out] with w hw
      by_cases hwR : w ∈ ball (0 : ℂ) R
      · have hχ0 : χ w = 0 :=
          χ.zero_of_le_dist (not_le.mp (by simpa [Metric.mem_closedBall] using hw)).le
        simp only [hcut, if_pos hwR, hχ0, zero_mul]
      · simp only [hcut, if_neg hwR]
  have hhcut_eq : ∀ z ∈ ball (0 : ℂ) R', hcut z = diskDensity M f z := by
    intro z hz
    have hzR : z ∈ ball (0 : ℂ) R := ball_subset_ball (by linarith) hz
    have hχ1 : χ z = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall hz)
    simp only [hcut, if_pos hzR, hχ1, one_mul]
  refine ⟨R', beta hcut, h1R', fun z hz => hfsm z (ball_subset_ball (by linarith) hz),
    beta_smooth hhcut_sm, fun z hz a b => ?_, ?_⟩
  · rw [beta_d hhcut_sm z a b, hhcut_eq z hz]
  · rw [beta_circle_integral hhcut_sm, diskArea_eq_setIntegral]
    refine setIntegral_congr_fun (isClosed_le continuous_norm continuous_const).measurableSet
      fun z hz => hhcut_eq z ?_
    have hz' : ‖z‖ ≤ 1 := hz
    simpa [Metric.mem_ball] using lt_of_le_of_lt hz' h1R'

end Pullback

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.AreaAction.DiskIntegral
end
