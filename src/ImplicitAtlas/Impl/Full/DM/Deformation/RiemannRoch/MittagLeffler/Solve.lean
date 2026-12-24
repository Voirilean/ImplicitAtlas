import ImplicitAtlas.Impl.Full.DM.Deformation.RiemannRoch.MittagLeffler.Cutoff
import ImplicitAtlas.Impl.Full.DM.RiemannWeyl.Basic

/-!
# Solving `∂̄u = η` for the line bundle of a divisor

Knöppel, *Riemann surfaces*, Theorem 9.2.2; Forster, *Lectures on Riemann Surfaces*, §14 and §17.
A parametrix built from the Cauchy transform in finitely many coordinate discs reduces the equation
to `(1 + K) f = ψ` on `L²` with `K` an integral operator with continuous kernel.  A finite rank
approximation of the kernel and a Neumann series leave finitely many linear obstructions, and Weyl's
lemma identifies each linear form vanishing on exact forms with a holomorphic section of the dual
bundle.
-/

set_option maxHeartbeats 800000

noncomputable section
open scoped Manifold ContDiff Topology InnerProductSpace ENNReal Convolution
open Filter Set Metric MeasureTheory
open ImplicitAtlas.Full.DM ImplicitAtlas.Full.DM.Impl.Deformation.RiemannRoch.ResidueAux

namespace ImplicitAtlas.Full.DM.Impl.Deformation.RiemannRoch.MittagLeffler

namespace SolveAux

/-! ## The Cauchy transform -/

theorem locallyIntegrable_inv : LocallyIntegrable (fun u : ℂ => u⁻¹) := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  refine IntegrableOn.mono_set ?_ hR
  refine ⟨measurable_inv.aestronglyMeasurable, ?_⟩
  show ∫⁻ u in closedBall (0:ℂ) R, ‖u⁻¹‖ₑ < ⊤
  rw [← lintegral_indicator measurableSet_closedBall, ← Complex.lintegral_comp_polarCoord_symm]
  have hm : Measurable ((Ioc (0:ℝ) R ×ˢ Ioo (-Real.pi) Real.pi).indicator fun _ => (1:ℝ≥0∞)) :=
    measurable_const.indicator (measurableSet_Ioc.prod measurableSet_Ioo)
  refine lt_of_le_of_lt (setLIntegral_mono hm ?_)
    (lt_of_le_of_lt (setLIntegral_le_lintegral _ _) ?_)
  · rintro ⟨r, θ⟩ hp
    rw [polarCoord_target] at hp
    have hr : 0 < r := hp.1
    have hn : ‖Complex.polarCoord.symm (r, θ)‖ = r := by
      rw [Complex.norm_eq_abs, Complex.polarCoord_symm_abs, abs_of_pos hr]
    simp only [smul_eq_mul]
    by_cases hR' : r ≤ R
    · have h1 : (r, θ) ∈ Ioc (0:ℝ) R ×ˢ Ioo (-Real.pi) Real.pi := ⟨⟨hr, hR'⟩, hp.2⟩
      have h2 : Complex.polarCoord.symm (r, θ) ∈ closedBall (0:ℂ) R := by
        rw [mem_closedBall_zero_iff, hn]; exact hR'
      rw [indicator_of_mem h1, indicator_of_mem h2, ← ofReal_norm_eq_enorm, norm_inv, hn,
        ← ENNReal.ofReal_mul hr.le, mul_inv_cancel₀ hr.ne', ENNReal.ofReal_one]
    · have h2 : Complex.polarCoord.symm (r, θ) ∉ closedBall (0:ℂ) R := by
        rw [mem_closedBall_zero_iff, hn]; exact hR'
      rw [indicator_of_not_mem h2, mul_zero]; exact zero_le _
  · rw [lintegral_indicator (measurableSet_Ioc.prod measurableSet_Ioo), setLIntegral_one,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioo]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

def unit (θ : ℝ) : ℂ := Real.cos θ + Real.sin θ * Complex.I

theorem unit_re (θ : ℝ) : (unit θ).re = Real.cos θ := by
  simp [unit, Complex.cos_ofReal_re, Complex.sin_ofReal_im]

theorem unit_im (θ : ℝ) : (unit θ).im = Real.sin θ := by
  simp [unit, Complex.cos_ofReal_im, Complex.sin_ofReal_re]

theorem norm_unit (θ : ℝ) : ‖unit θ‖ = 1 := by
  rw [Complex.norm_eq_abs, unit, Complex.abs_add_mul_I, Real.cos_sq_add_sin_sq, Real.sqrt_one]

theorem polar_identity (L : ℂ →L[ℝ] ℂ) {r θ : ℝ} (hr : r ≠ 0) :
    (r : ℂ) * ((L 1 + Complex.I * L Complex.I) * ((r : ℂ) * unit θ)⁻¹)
      = L (unit θ) + Complex.I * L (Complex.I * unit θ) := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have hu : unit θ * ((Real.cos θ : ℂ) - Real.sin θ * Complex.I) = 1 := by
    have h : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq θ
    unfold unit
    linear_combination h - (Real.sin θ : ℂ) ^ 2 * Complex.I_sq
  have hinv : ((r : ℂ) * unit θ)⁻¹ = (r : ℂ)⁻¹ * ((Real.cos θ : ℂ) - Real.sin θ * Complex.I) := by
    rw [mul_inv, inv_eq_of_mul_eq_one_right hu]
  have h1 : (Complex.I * unit θ).re = -Real.sin θ := by
    rw [Complex.I_mul_re, unit_im]
  have h2 : (Complex.I * unit θ).im = Real.cos θ := by
    rw [Complex.I_mul_im, unit_re]
  rw [hinv, clm_decomp L (unit θ), clm_decomp L (Complex.I * unit θ), unit_re, unit_im, h1, h2]
  have hc : (r : ℂ) * (r : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hr'
  simp only [Complex.ofReal_neg]
  generalize (Real.cos θ : ℂ) = co
  generalize (Real.sin θ : ℂ) = si
  linear_combination ((L 1 + Complex.I * L Complex.I) * (co - si * Complex.I)) * hc
    - (si * L Complex.I) * Complex.I_sq

theorem pompeiu {ψ : ℂ → ℂ} (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) :
    ∫ w, dbar ψ w * w⁻¹ = -(2 * Real.pi : ℂ) * ψ 0 := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  have hfar : ∀ z : ℂ, R < ‖z‖ → ψ z = 0 ∧ fderiv ℝ ψ z = 0 := by
    intro z hz
    have h : z ∉ tsupport ψ := fun h => by
      have := mem_closedBall_zero_iff.1 (hR h); linarith
    refine ⟨image_eq_zero_of_nmem_tsupport h, ?_⟩
    exact Function.nmem_support.1 fun h' => h (support_fderiv_subset ℝ h')
  have hd : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv le_rfl
  have hunit : Continuous unit := by unfold unit; fun_prop
  set F1 : ℝ × ℝ → ℂ := fun p => fderiv ℝ ψ ((p.1 : ℂ) * unit p.2) (unit p.2) with hF1
  set F2 : ℝ × ℝ → ℂ := fun p =>
    Complex.I * fderiv ℝ ψ ((p.1 : ℂ) * unit p.2) (Complex.I * unit p.2) with hF2
  have hz : Continuous fun p : ℝ × ℝ => (p.1 : ℂ) * unit p.2 :=
    (Complex.continuous_ofReal.comp continuous_fst).mul (hunit.comp continuous_snd)
  have hF1c : Continuous F1 := (hd.comp hz).clm_apply (hunit.comp continuous_snd)
  have hF2c : Continuous F2 := continuous_const.mul
    ((hd.comp hz).clm_apply (continuous_const.mul (hunit.comp continuous_snd)))
  set S : Set (ℝ × ℝ) := Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi with hS
  have hint : ∀ F : ℝ × ℝ → ℂ, Continuous F → (∀ p : ℝ × ℝ, 0 < p.1 → R < p.1 → F p = 0) →
      IntegrableOn F S := by
    intro F hF h0
    have h1 : IntegrableOn F (Icc 0 R ×ˢ Icc (-Real.pi) Real.pi) :=
      hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    refine h1.of_forall_diff_eq_zero (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp => ?_
    have hp1 : 0 < p.1 := hp.1.1
    refine h0 p hp1 ?_
    by_contra h
    exact hp.2 ⟨⟨hp1.le, not_lt.1 h⟩, Ioo_subset_Icc_self hp.1.2⟩
  have hnorm : ∀ r θ : ℝ, 0 < r → ‖(r : ℂ) * unit θ‖ = r := fun r θ hr => by
    rw [norm_mul, norm_unit, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have h1i : IntegrableOn F1 S := hint F1 hF1c fun p hp hR' => by
    simp only [hF1]
    rw [(hfar _ (by rw [hnorm _ _ hp]; exact hR')).2]; rfl
  have h2i : IntegrableOn F2 S := hint F2 hF2c fun p hp hR' => by
    simp only [hF2]
    rw [(hfar _ (by rw [hnorm _ _ hp]; exact hR')).2]; simp
  rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target]
  have hpt : ∀ p ∈ S, p.1 • (dbar ψ (Complex.polarCoord.symm p) *
      (Complex.polarCoord.symm p)⁻¹) = F1 p + F2 p := by
    intro p hp
    have e : Complex.polarCoord.symm p = (p.1 : ℂ) * unit p.2 := by
      rw [Complex.polarCoord_symm_apply, unit]
    rw [e, Complex.real_smul]
    exact polar_identity (fderiv ℝ ψ ((p.1 : ℂ) * unit p.2)) (ne_of_gt hp.1)
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hpt, integral_add h1i h2i]
  have hres : (volume : Measure (ℝ × ℝ)).restrict S
      = ((volume : Measure ℝ).restrict (Ioi 0)).prod (volume.restrict (Ioo (-Real.pi) Real.pi)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have e1 : ∫ p in S, F1 p = -(2 * Real.pi : ℂ) * ψ 0 := by
    rw [hres, integral_prod_symm F1 (by rw [← hres]; exact h1i)]
    have inner : ∀ θ : ℝ, ∫ r in Ioi (0:ℝ), F1 (r, θ) = -ψ 0 := by
      intro θ
      have hder : ∀ r : ℝ, HasDerivAt (fun r : ℝ => ψ ((r : ℂ) * unit θ)) (F1 (r, θ)) r := by
        intro r
        have h1 : HasDerivAt (fun r : ℝ => (r : ℂ) * unit θ) (unit θ) r := by
          have := (Complex.ofRealCLM.hasDerivAt (x := r)).mul_const (unit θ)
          simpa using this
        exact ((hψ.differentiable le_rfl) _).hasFDerivAt.comp_hasDerivAt r h1
      have hlim : Tendsto (fun r : ℝ => ψ ((r : ℂ) * unit θ)) atTop (𝓝 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop (max R 0)] with r hr
        have h0 : 0 < r := lt_of_le_of_lt (le_max_right _ _) hr
        exact ((hfar _ (by rw [hnorm _ _ h0]; exact lt_of_le_of_lt (le_max_left _ _) hr)).1).symm
      have hi : IntegrableOn (fun r => F1 (r, θ)) (Ioi 0) := by
        have hFc : Continuous fun r => F1 (r, θ) := hF1c.comp (by fun_prop)
        have h1 : IntegrableOn (fun r => F1 (r, θ)) (Icc 0 (max R 0)) :=
          hFc.continuousOn.integrableOn_compact isCompact_Icc
        refine h1.of_forall_diff_eq_zero measurableSet_Ioi fun r hr => ?_
        have h0 : 0 < r := hr.1
        have h2 : max R 0 < r := by
          by_contra h
          exact hr.2 ⟨h0.le, not_lt.1 h⟩
        simp only [hF1]
        rw [(hfar _ (by rw [hnorm _ _ h0]; exact lt_of_le_of_lt (le_max_left _ _) h2)).2]; rfl
      rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun r _ => hder r) hi hlim]
      simp
    simp_rw [inner]
    rw [setIntegral_const, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [Real.pi_pos]),
      Complex.real_smul]
    push_cast
    ring
  have e2 : ∫ p in S, F2 p = 0 := by
    rw [hres, integral_prod F2 (by rw [← hres]; exact h2i)]
    refine setIntegral_eq_zero_of_forall_eq_zero fun r hr => ?_
    have hr0 : 0 < r := hr
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
    have hder : ∀ θ : ℝ, HasDerivAt (fun θ : ℝ => Complex.I * (r : ℂ)⁻¹ * ψ ((r : ℂ) * unit θ))
        (F2 (r, θ)) θ := by
      intro θ
      have h1 : HasDerivAt unit (Complex.I * unit θ) θ := by
        have hc := (Real.hasDerivAt_cos θ).ofReal_comp
        have hs := (Real.hasDerivAt_sin θ).ofReal_comp
        have := hc.add (hs.mul_const Complex.I)
        refine this.congr_deriv ?_
        unfold unit
        push_cast
        linear_combination -(Complex.sin θ) * Complex.I_sq
      have h2 := ((hψ.differentiable le_rfl) ((r : ℂ) * unit θ)).hasFDerivAt.comp_hasDerivAt θ
        (h1.const_mul (r : ℂ))
      refine (h2.const_mul (Complex.I * (r : ℂ)⁻¹)).congr_deriv ?_
      have h3 : (r : ℂ) * (Complex.I * unit θ) = r • (Complex.I * unit θ) := by
        rw [Complex.real_smul]
      rw [h3, ContinuousLinearMap.map_smul, Complex.real_smul]
      simp only [hF2]
      field_simp
      ring
    have hπ : (-Real.pi) ≤ Real.pi := by linarith [Real.pi_pos]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hπ,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hder θ)
        ((hF2c.comp (by fun_prop : Continuous fun θ : ℝ => (r, θ))).intervalIntegrable _ _)]
    have : unit Real.pi = unit (-Real.pi) := by
      simp [unit]
    rw [this, sub_self]
  rw [e1, e2, add_zero]

def cau (φ : ℂ → ℂ) (z : ℂ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ * ((fun u : ℂ => u⁻¹) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] φ) z

theorem cau_contDiff {φ : ℂ → ℂ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ContDiff ℝ ∞ (cau φ) :=
  contDiff_const.mul (hc.contDiff_convolution_right _ locallyIntegrable_inv hφ)

theorem cau_eq (φ : ℂ → ℂ) (z : ℂ) :
    cau φ z = (2 * Real.pi : ℂ)⁻¹ * ∫ w, (z - w)⁻¹ * φ w := by
  unfold cau
  rw [convolution_eq_swap]
  rfl

theorem dbar_cau {φ : ℂ → ℂ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (z : ℂ) :
    dbar (cau φ) z = φ z := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
  have hd := hc.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℂ)
    locallyIntegrable_inv hφ1 z
  have hdc : HasFDerivAt (cau φ) ((2 * Real.pi : ℂ)⁻¹ •
      ((fun u : ℂ => u⁻¹) ⋆[(ContinuousLinearMap.mul ℝ ℂ).precompR ℂ, volume] fderiv ℝ φ) z) z :=
    hd.const_smul (2 * Real.pi : ℂ)⁻¹
  have hv : ∀ v : ℂ, fderiv ℝ (cau φ) z v
      = (2 * Real.pi : ℂ)⁻¹ * ∫ u, u⁻¹ * fderiv ℝ φ (z - u) v := by
    intro v
    rw [hdc.fderiv, ContinuousLinearMap.smul_apply, smul_eq_mul,
      convolution_precompR_apply _ locallyIntegrable_inv (hc.fderiv ℝ)
        (hφ1.continuous_fderiv le_rfl)]
    rfl
  have hi : ∀ v : ℂ, Integrable fun u => u⁻¹ * fderiv ℝ φ (z - u) v := fun v =>
    (hc.fderiv_apply ℝ v).convolutionExists_right (ContinuousLinearMap.mul ℝ ℂ)
      locallyIntegrable_inv ((hφ1.continuous_fderiv le_rfl).clm_apply continuous_const) z
  set ψ : ℂ → ℂ := fun u => φ (z - u) with hψ
  have hψ1 : ContDiff ℝ 1 ψ := hφ1.comp (contDiff_const.sub contDiff_id)
  have hψc : HasCompactSupport ψ := hc.comp_homeomorph (Homeomorph.subLeft z)
  have hψd : ∀ u v : ℂ, fderiv ℝ ψ u v = -(fderiv ℝ φ (z - u) v) := by
    intro u v
    have h1 : HasFDerivAt (fun u : ℂ => z - u) (-(ContinuousLinearMap.id ℝ ℂ)) u :=
      (hasFDerivAt_id u).const_sub z
    have h2 := ((hφ1.differentiable le_rfl) (z - u)).hasFDerivAt.comp u h1
    have e : fderiv ℝ ψ u = (fderiv ℝ φ (z - u)).comp (-(ContinuousLinearMap.id ℝ ℂ)) := h2.fderiv
    rw [e]
    simp
  have key : (∫ u, u⁻¹ * fderiv ℝ φ (z - u) 1) + Complex.I * ∫ u, u⁻¹ * fderiv ℝ φ (z - u) Complex.I
      = (2 * Real.pi : ℂ) * φ z := by
    rw [← integral_mul_left, ← integral_add (hi 1) ((hi _).const_mul _)]
    have e : (fun u => u⁻¹ * fderiv ℝ φ (z - u) 1
          + Complex.I * (u⁻¹ * fderiv ℝ φ (z - u) Complex.I))
        = fun u => -(dbar ψ u * u⁻¹) := by
      funext u
      unfold dbar
      rw [hψd, hψd]
      ring
    rw [e, integral_neg, pompeiu hψ1 hψc]
    simp [hψ]
  have h2π : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  unfold dbar
  rw [hv, hv, mul_left_comm, ← mul_add, key, inv_mul_cancel_left₀ h2π]

/-! ## Integral operators with bounded kernels -/

theorem exists_kernel_op {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (κ : X → X → ℂ) (hκ : Measurable (Function.uncurry κ)) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x y, ‖κ x y‖ ≤ C) :
    ∃ T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ,
      (∀ f : Lp ℂ 2 μ, T f =ᵐ[μ] fun x => ∫ y, κ x y * f y ∂μ) ∧
      (∀ (f : Lp ℂ 2 μ) x, Integrable (fun y => κ x y * f y) μ) ∧
      ‖T‖ ≤ C * ((μ univ) ^ ((1:ℝ) / 2)).toReal ^ 2 := by
  set m : ℝ := ((μ univ) ^ ((1:ℝ) / 2)).toReal with hm
  have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
  have hfin : (μ univ) ^ ((1:ℝ) / 2) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)
  have hint : ∀ (f : Lp ℂ 2 μ), Integrable f μ := fun f =>
    (Lp.memℒp f).integrable (by norm_num)
  have hi : ∀ (f : Lp ℂ 2 μ) x, Integrable (fun y => κ x y * f y) μ := fun f x =>
    (hint f).bdd_mul (hκ.comp measurable_prod_mk_left).aestronglyMeasurable ⟨C, fun y => hC x y⟩
  have h1 : ∀ (f : Lp ℂ 2 μ), ∫ y, ‖f y‖ ∂μ ≤ ‖f‖ * m := by
    intro f
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ) (p := 1) (q := 2)
      (by norm_num) (Lp.aestronglyMeasurable f)
    have e : (1:ℝ) / (1:ℝ≥0∞).toReal - 1 / (2:ℝ≥0∞).toReal = 1 / 2 := by norm_num
    rw [e] at h
    rw [integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable f), Lp.norm_def, hm,
      ← ENNReal.toReal_mul]
    refine ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f) hfin) ?_
    rw [eLpNorm_one_eq_lintegral_enorm] at h
    exact h
  have hb : ∀ (f : Lp ℂ 2 μ) x, ‖∫ y, κ x y * f y ∂μ‖ ≤ C * (‖f‖ * m) := by
    intro f x
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono (hi f x).norm ((hint f).norm.const_mul C) fun y => ?_).trans ?_
    · show ‖κ x y * f y‖ ≤ C * ‖f y‖
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hC x y) (norm_nonneg _)
    · rw [integral_mul_left]
      exact mul_le_mul_of_nonneg_left (h1 f) hC0
  have hsm : ∀ (f : Lp ℂ 2 μ), AEStronglyMeasurable (fun x => ∫ y, κ x y * f y ∂μ) μ := by
    intro f
    have h : StronglyMeasurable fun p : X × X => κ p.1 p.2 * f p.2 :=
      hκ.stronglyMeasurable.mul ((Lp.stronglyMeasurable f).comp_measurable measurable_snd)
    exact h.integral_prod_right'.aestronglyMeasurable
  have hL : ∀ (f : Lp ℂ 2 μ), Memℒp (fun x => ∫ y, κ x y * f y ∂μ) 2 μ := fun f =>
    Memℒp.of_bound (hsm f) _ (Eventually.of_forall (hb f))
  let T0 : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ :=
    { toFun := fun f => (hL f).toLp _
      map_add' := by
        intro f g
        rw [← Memℒp.toLp_add (hL f) (hL g)]
        refine Memℒp.toLp_congr _ _ (Eventually.of_forall fun x => ?_)
        rw [Pi.add_apply, ← integral_add (hi f x) (hi g x)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add f g] with y hy
        rw [hy, Pi.add_apply, mul_add]
      map_smul' := by
        intro c f
        show (hL (c • f)).toLp _ = c • (hL f).toLp _
        rw [← Memℒp.toLp_const_smul c (hL f)]
        refine Memℒp.toLp_congr (hL (c • f)) ((hL f).const_smul c)
          (Eventually.of_forall fun x => ?_)
        rw [Pi.smul_apply, smul_eq_mul, ← integral_mul_left]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c f] with y hy
        rw [hy, Pi.smul_apply, smul_eq_mul]
        ring }
  have hbound : ∀ f, ‖T0 f‖ ≤ (C * m ^ 2) * ‖f‖ := by
    intro f
    have h2 : ‖T0 f‖ ≤ m * (C * (‖f‖ * m)) := by
      have h3 : ∀ᵐ x ∂μ, ‖(T0 f : X → ℂ) x‖ ≤ C * (‖f‖ * m) := by
        filter_upwards [(hL f).coeFn_toLp] with x hx
        show ‖((hL f).toLp _ : X → ℂ) x‖ ≤ _
        rw [hx]; exact hb f x
      have h4 := Lp.norm_le_of_ae_bound (p := 2) (μ := μ) (f := T0 f)
        (mul_nonneg hC0 (mul_nonneg (norm_nonneg f) hm0)) h3
      refine h4.trans (le_of_eq ?_)
      have e : (measureUnivNNReal μ : ℝ) ^ (2:ℝ≥0∞).toReal⁻¹ = m := by
        rw [hm, ← ENNReal.toReal_rpow]
        norm_num [measureUnivNNReal]
        rfl
      rw [e]
    exact h2.trans (le_of_eq (by ring))
  refine ⟨T0.mkContinuous _ hbound, fun f => ?_, hi, ?_⟩
  · exact (hL f).coeFn_toLp
  · exact T0.mkContinuous_norm_le (mul_nonneg hC0 (sq_nonneg _)) hbound

/-! ## A Fredholm alternative for kernels of approximately finite rank -/

theorem finite_obstructions {X : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (κ : X → X → ℂ) (hκ : Measurable (Function.uncurry κ)) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x y, ‖κ x y‖ ≤ C)
    (happ : ∀ ε > (0:ℝ), ∃ (N : Type) (_ : Fintype N) (a e : N → X → ℂ),
      (∀ m, Measurable (a m)) ∧ (∀ m, Measurable (e m)) ∧ (∃ B : ℝ, ∀ m x, ‖a m x‖ ≤ B) ∧
      (∀ m x, ‖e m x‖ ≤ 1) ∧ (∀ m x, (starRingEnd ℂ) (e m x) = e m x) ∧
      ∀ x y, ‖κ x y - ∑ m, a m x * e m y‖ ≤ ε) :
    ∃ (N : Type) (_ : Fintype N) (F : N → Lp ℂ 2 μ) (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ),
      (∀ f : Lp ℂ 2 μ, T f =ᵐ[μ] fun x => ∫ y, κ x y * f y ∂μ) ∧
      ∀ ψ : Lp ℂ 2 μ, (∀ m, ⟪F m, ψ⟫_ℂ = 0) → ∃ f, f + T f = ψ := by
  obtain ⟨T, hT, hTi, -⟩ := exists_kernel_op μ κ hκ hC0 hC
  obtain ⟨Nsq, hNsq⟩ : ∃ N : ℝ, N = ((μ univ) ^ ((1:ℝ) / 2)).toReal ^ 2 := ⟨_, rfl⟩
  have hNsq0 : 0 ≤ Nsq := by rw [hNsq]; exact sq_nonneg _
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 1 / (2 * (Nsq + 1)) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  obtain ⟨N, hN, a, e, ham, hem, ⟨B, hab⟩, heb, hreal, happr⟩ := happ ε hε0
  have heL : ∀ m, Memℒp (e m) 2 μ := fun m =>
    Memℒp.of_bound (hem m).aestronglyMeasurable 1 (Eventually.of_forall (heb m))
  have hdm : Measurable (Function.uncurry fun x y => κ x y - ∑ m, a m x * e m y) := by
    refine hκ.sub ?_
    exact Finset.measurable_sum _ fun m _ =>
      ((ham m).comp measurable_fst).mul ((hem m).comp measurable_snd)
  obtain ⟨TR, hTR, hTRi, hTRn⟩ := exists_kernel_op μ
    (fun x y => κ x y - ∑ m, a m x * e m y) hdm hε0.le happr
  have hlt : ‖TR‖ < 1 := by
    refine lt_of_le_of_lt hTRn ?_
    rw [← hNsq, hε, div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
    linarith
  obtain ⟨S, hinv⟩ : ∃ S : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ, ∀ ψ, S ψ + TR (S ψ) = ψ := by
    have hu : IsUnit (1 + TR) := by
      have := isUnit_one_sub_of_norm_lt_one (x := -TR) (by rwa [norm_neg])
      rwa [sub_neg_eq_add] at this
    obtain ⟨U, hU⟩ := hu
    refine ⟨↑U⁻¹, fun ψ => ?_⟩
    have h : (1 + TR) * (↑U⁻¹ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) = 1 := by rw [← hU]; exact U.mul_inv
    have := congrArg (fun L : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ => L ψ) h
    simpa using this
  refine ⟨N, hN, fun m => ContinuousLinearMap.adjoint S ((heL m).toLp _), T, hT, fun ψ hψ => ?_⟩
  obtain ⟨f, hf⟩ : ∃ f, f = S ψ := ⟨_, rfl⟩
  refine ⟨f, ?_⟩
  have horth : ∀ m, ∫ y, e m y * f y ∂μ = 0 := by
    intro m
    have h := hψ m
    rw [ContinuousLinearMap.adjoint_inner_left, ← hf, L2.inner_def] at h
    rw [← h]
    refine integral_congr_ae ?_
    filter_upwards [(heL m).coeFn_toLp] with y hy
    rw [hy, RCLike.inner_apply, hreal]
  have hfi : Integrable f μ := (Lp.memℒp f).integrable (by norm_num)
  have hTf : T f = TR f := by
    refine Lp.ext ?_
    filter_upwards [hT f, hTR f] with x h1 h2
    rw [h1, h2]
    have hei : ∀ m, Integrable (fun y => a m x * (e m y * f y)) μ := fun m =>
      (hfi.bdd_mul (hem m).aestronglyMeasurable ⟨1, heb m⟩).const_mul _
    have h3 : ∫ y, (∑ m, a m x * e m y) * f y ∂μ = 0 := by
      have e' : (fun y => (∑ m, a m x * e m y) * f y)
          = fun y => ∑ m, a m x * (e m y * f y) := by
        funext y
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun m _ => mul_assoc _ _ _
      rw [e', integral_finset_sum _ fun m _ => hei m]
      exact Finset.sum_eq_zero fun m _ => by rw [integral_mul_left, horth m, mul_zero]
    have h4 : (fun y => (∑ m, a m x * e m y) * f y)
        = fun y => κ x y * f y - (κ x y - ∑ m, a m x * e m y) * f y := by
      funext y; ring
    rw [h4, integral_sub (hTi f x) (hTRi f x), sub_eq_zero] at h3
    exact h3
  rw [hTf, hf]
  exact hinv ψ

/-! ## Smooth bumps in the plane -/

def bmp (c : ℂ) (a b : ℝ) (z : ℂ) : ℂ :=
  (Real.smoothTransition ((b ^ 2 - Complex.normSq (z - c)) / (b ^ 2 - a ^ 2)) : ℝ)

theorem bmp_contDiff (c : ℂ) (a b : ℝ) : ContDiff ℝ ∞ (bmp c a b) := by
  have hn : ContDiff ℝ ∞ (fun w : ℂ => Complex.normSq w) := by
    have e : (fun w : ℂ => Complex.normSq w) = fun w => Complex.reCLM w * Complex.reCLM w
        + Complex.imCLM w * Complex.imCLM w := by
      funext w; simp [Complex.normSq_apply]
    rw [e]
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  exact Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (hn.comp (contDiff_id.sub contDiff_const))).div_const _))

theorem sq_gap {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : 0 < b ^ 2 - a ^ 2 := by
  have h : a ^ 2 < b ^ 2 := pow_lt_pow_left₀ hab ha two_ne_zero
  linarith

theorem normSq_eq_sq (z : ℂ) : Complex.normSq z = ‖z‖ ^ 2 := by
  rw [Complex.normSq_eq_abs, Complex.norm_eq_abs]

theorem bmp_one {c z : ℂ} {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (h : ‖z - c‖ ≤ a) :
    bmp c a b z = 1 := by
  unfold bmp
  rw [Real.smoothTransition.one_of_one_le, Complex.ofReal_one]
  rw [one_le_div (sq_gap ha hab), normSq_eq_sq]
  have := pow_le_pow_left₀ (norm_nonneg _) h 2
  linarith

theorem bmp_zero {c z : ℂ} {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (h : b ≤ ‖z - c‖) :
    bmp c a b z = 0 := by
  unfold bmp
  rw [Real.smoothTransition.zero_of_nonpos, Complex.ofReal_zero]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_gap ha hab).le
  rw [normSq_eq_sq]
  have := pow_le_pow_left₀ (ha.trans hab.le) h 2
  linarith

/-! ## Coordinate discs, frames of the divisor bundle and transition factors -/

section Surface

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M]

/-- `y` lies in the coordinate disc of radius `R x` centred at `x`. -/
def InDisc (R : M → ℝ) (x y : M) : Prop :=
  y ∈ (chartAt ℂ x).source ∧ chartAt ℂ x y ∈ ball (chartAt ℂ x x) (R x)

/-- The coordinate disc in the chart at `x`. -/
def disc (R : M → ℝ) (x : M) : Set ℂ := ball (chartAt ℂ x x) (R x)

structure Radii (D : M → ℤ) (R : M → ℝ) : Prop where
  pos : ∀ x, 0 < R x
  sub : ∀ x, closedBall (chartAt ℂ x x) (R x) ⊆ (chartAt ℂ x).target
  avoid : ∀ x y, InDisc R x y → y ≠ x → D y = 0

/-- The local frame `(z - c)^(-D x)` of the divisor bundle. -/
def fr (D : M → ℤ) (x y : M) : ℂ := (chartAt ℂ x y - chartAt ℂ x x) ^ (-D x)

open Classical in
/-- The transition factor from the frame at `x'` to the frame at `x`. -/
def tf (D : M → ℤ) (x x' y : M) : ℂ := if x = x' then 1 else fr D x' y / fr D x y

variable {D : M → ℤ} {R : M → ℝ}

theorem tf_self (x y : M) : tf D x x y = 1 := by simp [tf]

theorem fr_ne (hR : Radii D R) {x x' y : M} (h : InDisc R x y) (h' : InDisc R x' y)
    (hne : x ≠ x') : fr D x y ≠ 0 := by
  unfold fr
  by_cases hD : D x = 0
  · simp [hD]
  intro h0
  rw [zpow_eq_zero_iff (neg_ne_zero.2 hD), sub_eq_zero] at h0
  have hyx : y = x := (chartAt ℂ x).injOn h.1 (mem_chart_source ℂ x) h0
  exact hD (hyx ▸ hR.avoid x' y h' (hyx ▸ hne))

theorem tf_cocycle (hR : Radii D R) {x x' x'' y : M} (h : InDisc R x y) (h' : InDisc R x' y)
    (h'' : InDisc R x'' y) : tf D x x'' y = tf D x x' y * tf D x' x'' y := by
  by_cases h1 : x = x'
  · subst h1; rw [tf_self, one_mul]
  by_cases h2 : x' = x''
  · subst h2; rw [tf_self, mul_one]
  have a := fr_ne hR h h' h1
  have b := fr_ne hR h' h (Ne.symm h1)
  by_cases h3 : x = x''
  · subst h3
    rw [tf_self]
    unfold tf
    rw [if_neg h1, if_neg h2]
    field_simp
  · unfold tf
    rw [if_neg h1, if_neg h2, if_neg h3]
    field_simp
    ring

theorem tf_ne (hR : Radii D R) {x x' y : M} (h : InDisc R x y) (h' : InDisc R x' y) :
    tf D x x' y ≠ 0 := by
  unfold tf
  split_ifs with h1
  · exact one_ne_zero
  exact div_ne_zero (fr_ne hR h' h (Ne.symm h1)) (fr_ne hR h h' h1)

theorem disc_target (hR : Radii D R) {x : M} {ζ : ℂ} (h : ζ ∈ disc R x) :
    ζ ∈ (chartAt ℂ x).target := hR.sub x (ball_subset_closedBall h)

theorem disc_symm (hR : Radii D R) {x : M} {ζ : ℂ} (h : ζ ∈ disc R x) :
    InDisc R x ((chartAt ℂ x).symm ζ) := by
  have ht := disc_target hR h
  refine ⟨(chartAt ℂ x).map_target ht, ?_⟩
  rw [(chartAt ℂ x).right_inv ht]
  exact h

theorem center_disc (hR : Radii D R) (x : M) : chartAt ℂ x x ∈ disc R x := mem_ball_self (hR.pos x)

/-- The part of the disc at `x` also lying in the disc at `x'`. -/
def ovl (R : M → ℝ) (x x' : M) : Set ℂ := disc R x ∩ (dom x' x ∩ tr x' x ⁻¹' disc R x')

theorem mem_ovl (hR : Radii D R) {x x' : M} {ζ : ℂ} (h : ζ ∈ disc R x)
    (h' : InDisc R x' ((chartAt ℂ x).symm ζ)) : ζ ∈ ovl R x x' :=
  ⟨h, ⟨disc_target hR h, h'.1⟩, h'.2⟩

theorem of_ovl {x x' : M} {ζ : ℂ} (h : ζ ∈ ovl R x x') :
    ζ ∈ disc R x ∧ InDisc R x' ((chartAt ℂ x).symm ζ) :=
  ⟨h.1, h.2.1.2, h.2.2⟩

theorem ovl_symm (x x' : M) {ζ : ℂ} (h : ζ ∈ ovl R x x') :
    (chartAt ℂ x').symm (tr x' x ζ) = (chartAt ℂ x).symm ζ := tr_symm x' x h.2.1

variable [IsManifold 𝓘(ℂ, ℂ) ω M]

theorem isOpen_ovl (x x' : M) : IsOpen (ovl R x x') := by
  have h : ContinuousOn (tr x' x) (dom x' x) := fun z hz =>
    (tr_analytic x' x hz).continuousAt.continuousWithinAt
  exact isOpen_ball.inter (h.isOpen_inter_preimage (isOpen_dom x' x) isOpen_ball)

theorem analyticAt_zpow' {f : ℂ → ℂ} {z : ℂ} {n : ℤ} (hf : AnalyticAt ℂ f z) (h : f z ^ n ≠ 0) :
    AnalyticAt ℂ (fun w => f w ^ n) z := by
  by_cases hn : n = 0
  · simp only [hn, zpow_zero]; exact analyticAt_const
  have h0 : f z ≠ 0 := fun h0 => h (by rw [h0, zero_zpow n hn])
  have hz : AnalyticAt ℂ (fun w : ℂ => w ^ n) (f z) :=
    (differentiableOn_zpow n ({0}ᶜ : Set ℂ) (Or.inl (by simp))).analyticAt
      (isOpen_compl_singleton.mem_nhds h0)
  exact hz.comp_of_eq hf rfl

theorem tf_analytic (hR : Radii D R) {x x' : M} {ζ : ℂ} (h : ζ ∈ ovl R x x') :
    AnalyticAt ℂ (fun ξ => tf D x x' ((chartAt ℂ x).symm ξ)) ζ := by
  by_cases h1 : x = x'
  · subst h1; simp only [tf_self]; exact analyticAt_const
  obtain ⟨hζ, hd⟩ := of_ovl h
  have hdx := disc_symm hR hζ
  have a : fr D x ((chartAt ℂ x).symm ζ) ≠ 0 := fr_ne hR hdx hd h1
  have b : fr D x' ((chartAt ℂ x).symm ζ) ≠ 0 := fr_ne hR hd hdx (Ne.symm h1)
  have hinv : chartAt ℂ x ((chartAt ℂ x).symm ζ) = ζ := (chartAt ℂ x).right_inv (disc_target hR hζ)
  have e : (fun ξ => tf D x x' ((chartAt ℂ x).symm ξ)) =ᶠ[𝓝 ζ]
      fun ξ => (tr x' x ξ - chartAt ℂ x' x') ^ (-D x') / (ξ - chartAt ℂ x x) ^ (-D x) := by
    filter_upwards [(chartAt ℂ x).open_target.mem_nhds (disc_target hR hζ)] with ξ hξ
    unfold tf fr tr
    rw [if_neg h1, (chartAt ℂ x).right_inv hξ]
  refine AnalyticAt.congr ?_ e.symm
  unfold fr at a b
  rw [hinv] at a
  refine AnalyticAt.div ?_ ?_ a
  · exact analyticAt_zpow' ((tr_analytic x' x h.2.1).sub analyticAt_const) b
  · exact analyticAt_zpow' (analyticAt_id.sub analyticAt_const) a

theorem deriv_tr_chain {x x' k : M} {ζ : ℂ} (h : ζ ∈ dom x' x)
    (hk : (chartAt ℂ x).symm ζ ∈ (chartAt ℂ k).source) :
    deriv (tr k x) ζ = deriv (tr k x') (tr x' x ζ) * deriv (tr x' x) ζ := by
  have hm : tr x' x ζ ∈ dom k x' :=
    ⟨(chartAt ℂ x').map_source h.2, by rw [mem_preimage, tr_symm x' x h]; exact hk⟩
  have h1 := (tr_analytic k x' hm).differentiableAt.hasDerivAt.comp ζ
    (tr_analytic x' x h).differentiableAt.hasDerivAt
  have e : tr k x =ᶠ[𝓝 ζ] tr k x' ∘ tr x' x := by
    filter_upwards [(isOpen_dom x' x).mem_nhds h] with ξ hξ
    show chartAt ℂ k ((chartAt ℂ x).symm ξ) = chartAt ℂ k ((chartAt ℂ x').symm (tr x' x ξ))
    rw [tr_symm x' x hξ]
  exact (h1.congr_of_eventuallyEq e).deriv

theorem deriv_tr_mul {x x' : M} {ζ : ℂ} (h : ζ ∈ dom x' x) :
    deriv (tr x x') (tr x' x ζ) * deriv (tr x' x) ζ = 1 := by
  have h1 := deriv_tr_chain (k := x) h ((chartAt ℂ x).map_target h.1)
  have e : tr x x =ᶠ[𝓝 ζ] id := by
    filter_upwards [(chartAt ℂ x).open_target.mem_nhds h.1] with ξ hξ
    exact (chartAt ℂ x).right_inv hξ
  rw [e.deriv_eq, deriv_id] at h1
  exact h1.symm

/-! ## Forms and sections -/

/-- Smooth `(0,1)`-forms with values in the divisor bundle, given by all local coefficients. -/
def IsForm (D : M → ℤ) (R : M → ℝ) (η : M → ℂ → ℂ) : Prop :=
  (∀ x, ContDiffOn ℝ ∞ (η x) (disc R x)) ∧
    ∀ x x' ζ, ζ ∈ ovl R x x' → η x ζ = tf D x x' ((chartAt ℂ x).symm ζ)
      * (starRingEnd ℂ) (deriv (tr x' x) ζ) * η x' (tr x' x ζ)

/-- Smooth sections of the divisor bundle, given by all local coefficients. -/
def IsSec (D : M → ℤ) (R : M → ℝ) (J : M → ℂ → ℂ) : Prop :=
  (∀ x, ContDiffOn ℝ ∞ (J x) (disc R x)) ∧
    ∀ x x' ζ, ζ ∈ ovl R x x' → J x ζ = tf D x x' ((chartAt ℂ x).symm ζ) * J x' (tr x' x ζ)

omit [IsManifold 𝓘(ℂ, ℂ) ω M] in
theorem IsForm.sub {η η' : M → ℂ → ℂ} (h : IsForm D R η) (h' : IsForm D R η') :
    IsForm D R (fun x ζ => η x ζ - η' x ζ) := by
  refine ⟨fun x => (h.1 x).sub (h'.1 x), fun x x' ζ hζ => ?_⟩
  show η x ζ - η' x ζ = _
  rw [h.2 x x' ζ hζ, h'.2 x x' ζ hζ, mul_sub]

omit [IsManifold 𝓘(ℂ, ℂ) ω M] in
theorem isForm_sum {κ : Type*} (s : Finset κ) (η : κ → M → ℂ → ℂ) (h : ∀ k ∈ s, IsForm D R (η k)) :
    IsForm D R (fun x ζ => ∑ k ∈ s, η k x ζ) := by
  refine ⟨fun x => ContDiffOn.sum fun k hk => (h k hk).1 x, fun x x' ζ hζ => ?_⟩
  show ∑ k ∈ s, η k x ζ = _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k hk => (h k hk).2 x x' ζ hζ

theorem contDiffOn_dbar {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) :
    ContDiffOn ℝ ∞ (dbar g) U := by
  have h := hg.fderiv_of_isOpen hU (m := ∞) (by exact_mod_cast le_rfl)
  exact (h.clm_apply contDiffOn_const).add
    (contDiffOn_const.mul (h.clm_apply contDiffOn_const))

omit [IsManifold 𝓘(ℂ, ℂ) ω M] in
theorem diffAt_of_disc {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) {z : ℂ}
    (hz : z ∈ U) : DifferentiableAt ℝ g z :=
  (hg.contDiffAt (hU.mem_nhds hz)).differentiableAt (by exact_mod_cast le_top)

theorem isForm_dbar (hR : Radii D R) {J : M → ℂ → ℂ} (hJ : IsSec D R J) :
    IsForm D R (fun x ζ => dbar (J x) ζ) := by
  refine ⟨fun x => contDiffOn_dbar isOpen_ball (hJ.1 x), fun x x' ζ hζ => ?_⟩
  have e : J x =ᶠ[𝓝 ζ] fun ξ => tf D x x' ((chartAt ℂ x).symm ξ) * J x' (tr x' x ξ) := by
    filter_upwards [(isOpen_ovl x x').mem_nhds hζ] with ξ hξ using hJ.2 x x' ξ hξ
  have hT := (tf_analytic hR hζ).differentiableAt
  have hτ := (tr_analytic x' x hζ.2.1).differentiableAt
  have hJ' : DifferentiableAt ℝ (J x') (tr x' x ζ) := diffAt_of_disc isOpen_ball (hJ.1 x') hζ.2.2
  have hc : DifferentiableAt ℝ (fun ξ => J x' (tr x' x ξ)) ζ :=
    hJ'.comp ζ (hτ.restrictScalars ℝ)
  show dbar (J x) ζ = _
  rw [dbar_congr e, dbar_mul (hT.restrictScalars ℝ) hc, dbar_holo hT, dbar_comp hJ' hτ, zero_mul,
    zero_add]
  ring

/-! ## Functions on the surface supported in a chart -/

/-- A function of the chart coordinate at `j`, extended by zero. -/
def lft (j : M) (h : ℂ → ℂ) (y : M) : ℂ :=
  open Classical in if y ∈ (chartAt ℂ j).source then h (chartAt ℂ j y) else 0

omit [IsManifold 𝓘(ℂ, ℂ) ω M] in
theorem lft_zero {j : M} {h : ℂ → ℂ} {b : ℝ} (h0 : ∀ z, b < ‖z - chartAt ℂ j j‖ → h z = 0)
    {y : M} (hy : y ∉ (chartAt ℂ j).symm '' closedBall (chartAt ℂ j j) b) : lft j h y = 0 := by
  unfold lft
  split_ifs with hs
  · refine h0 _ ?_
    by_contra hlt
    refine hy ⟨chartAt ℂ j y, ?_, (chartAt ℂ j).left_inv hs⟩
    rw [mem_closedBall_iff_norm]
    exact not_lt.1 hlt
  · rfl

omit [IsManifold 𝓘(ℂ, ℂ) ω M] in
theorem isClosed_disc_image [T2Space M] {j : M} {b : ℝ}
    (hb : closedBall (chartAt ℂ j j) b ⊆ (chartAt ℂ j).target) {K : Set ℂ} (hK : IsCompact K)
    (hKb : K ⊆ closedBall (chartAt ℂ j j) b) : IsCompact ((chartAt ℂ j).symm '' K) :=
  hK.image_of_continuousOn ((chartAt ℂ j).continuousOn_symm.mono (hKb.trans hb))

theorem lft_smooth [T2Space M] {j : M} {h : ℂ → ℂ} (hh : ContDiff ℝ ∞ h) {b : ℝ}
    (hb : closedBall (chartAt ℂ j j) b ⊆ (chartAt ℂ j).target)
    (h0 : ∀ z, b < ‖z - chartAt ℂ j j‖ → h z = 0) (x : M) :
    ContDiffOn ℝ ∞ (fun ζ => lft j h ((chartAt ℂ x).symm ζ)) (chartAt ℂ x).target := by
  intro ζ hζ
  refine ContDiffAt.contDiffWithinAt ?_
  have hK := isClosed_disc_image hb (isCompact_closedBall _ _) subset_rfl
  by_cases hu : (chartAt ℂ x).symm ζ ∈ (chartAt ℂ j).symm '' closedBall (chartAt ℂ j j) b
  · have hsrc : (chartAt ℂ x).symm ζ ∈ (chartAt ℂ j).source := by
      obtain ⟨s, hs, e⟩ := hu
      rw [← e]; exact (chartAt ℂ j).map_target (hb hs)
    have hzd : ζ ∈ dom j x := ⟨hζ, hsrc⟩
    have h1 : ContDiffAt ℝ ∞ (fun ξ => h (tr j x ξ)) ζ :=
      hh.contDiffAt.comp ζ (((tr_analytic j x hzd).contDiffAt (n := ∞)).restrict_scalars ℝ)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_dom j x).mem_nhds hzd] with v hv
    unfold lft tr
    rw [if_pos (show (chartAt ℂ x).symm v ∈ (chartAt ℂ j).source from hv.2)]
  · refine (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [((chartAt ℂ x).continuousAt_symm hζ).tendsto.eventually
      (hK.isClosed.isOpen_compl.mem_nhds hu)] with v hv
    exact lft_zero h0 hv

omit [IsManifold 𝓘(ℂ, ℂ) ω M] in
theorem lft_ev_zero [T2Space M] {j : M} {h : ℂ → ℂ} {b : ℝ}
    (hb : closedBall (chartAt ℂ j j) b ⊆ (chartAt ℂ j).target)
    (h0 : ∀ z, b < ‖z - chartAt ℂ j j‖ → h z = 0) {x : M} {ζ : ℂ} (hζ : ζ ∈ (chartAt ℂ x).target)
    (hu : (chartAt ℂ x).symm ζ ∉ (chartAt ℂ j).symm '' closedBall (chartAt ℂ j j) b) :
    ∀ᶠ ξ in 𝓝 ζ, lft j h ((chartAt ℂ x).symm ξ) = 0 := by
  have hK := isClosed_disc_image hb (isCompact_closedBall _ _) subset_rfl
  filter_upwards [((chartAt ℂ x).continuousAt_symm hζ).tendsto.eventually
    (hK.isClosed.isOpen_compl.mem_nhds hu)] with v hv
  exact lft_zero h0 hv

/-- Outside the transition annulus of a radial cut-off its `∂̄` vanishes identically. -/
theorem lft_alt [T2Space M] {j : M} {h : ℂ → ℂ} {a b : ℝ}
    (hb : closedBall (chartAt ℂ j j) b ⊆ (chartAt ℂ j).target)
    (h1 : ∀ z, ‖z - chartAt ℂ j j‖ ≤ a → h z = 1)
    (h0 : ∀ z, b < ‖z - chartAt ℂ j j‖ → h z = 0) (x : M) {ζ : ℂ}
    (hζ : ζ ∈ (chartAt ℂ x).target) :
    (chartAt ℂ x).symm ζ ∈ (chartAt ℂ j).symm ''
        (closedBall (chartAt ℂ j j) b \ ball (chartAt ℂ j j) a) ∨
      ∀ᶠ ξ in 𝓝 ζ, dbar (fun v => lft j h ((chartAt ℂ x).symm v)) ξ = 0 := by
  by_cases hA : (chartAt ℂ x).symm ζ ∈ (chartAt ℂ j).symm ''
      (closedBall (chartAt ℂ j j) b \ ball (chartAt ℂ j j) a)
  · exact Or.inl hA
  right
  have const : ∀ c : ℂ, (∀ᶠ ξ in 𝓝 ζ, lft j h ((chartAt ℂ x).symm ξ) = c) →
      ∀ᶠ ξ in 𝓝 ζ, dbar (fun v => lft j h ((chartAt ℂ x).symm v)) ξ = 0 := by
    intro c hc
    filter_upwards [hc.eventually_nhds] with ξ hξ
    have e : (fun v => lft j h ((chartAt ℂ x).symm v)) =ᶠ[𝓝 ξ] fun _ => c := hξ
    rw [dbar_congr e]
    simp [dbar]
  by_cases hB : (chartAt ℂ x).symm ζ ∈ (chartAt ℂ j).symm '' closedBall (chartAt ℂ j j) b
  · obtain ⟨s, hs, e⟩ := hB
    have hsa : s ∈ ball (chartAt ℂ j j) a := by
      by_contra hsa
      exact hA ⟨s, ⟨hs, hsa⟩, e⟩
    have hsrc : (chartAt ℂ x).symm ζ ∈ (chartAt ℂ j).source := by
      rw [← e]; exact (chartAt ℂ j).map_target (hb hs)
    have hsv : chartAt ℂ j ((chartAt ℂ x).symm ζ) = s := by
      rw [← e]; exact (chartAt ℂ j).right_inv (hb hs)
    have ho : IsOpen ((chartAt ℂ j).source ∩ chartAt ℂ j ⁻¹' ball (chartAt ℂ j j) a) :=
      (chartAt ℂ j).isOpen_inter_preimage isOpen_ball
    refine const 1 ?_
    filter_upwards [((chartAt ℂ x).continuousAt_symm hζ).tendsto.eventually
      (ho.mem_nhds ⟨hsrc, by rw [mem_preimage, hsv]; exact hsa⟩)] with v hv
    unfold lft
    rw [if_pos hv.1]
    exact h1 _ (le_of_lt (mem_ball_iff_norm.1 hv.2))
  · exact const 0 (lft_ev_zero hb h0 hζ hB)

theorem isForm_dbar_mul (hR : Radii D R) {j : M} {g : M → ℂ} {h : ℂ → ℂ} {K : Set M}
    (hg : ∀ x, ContDiffOn ℝ ∞ (fun ζ => g ((chartAt ℂ x).symm ζ)) (chartAt ℂ x).target)
    (halt : ∀ x ζ, ζ ∈ (chartAt ℂ x).target → (chartAt ℂ x).symm ζ ∈ K ∨
      ∀ᶠ ξ in 𝓝 ζ, dbar (fun v => g ((chartAt ℂ x).symm v)) ξ = 0)
    (hK : ∀ y ∈ K, InDisc R j y ∧ ContDiffAt ℝ ∞ h (chartAt ℂ j y)) :
    IsForm D R (fun x ζ => dbar (fun v => g ((chartAt ℂ x).symm v)) ζ
      * tf D x j ((chartAt ℂ x).symm ζ) * h (chartAt ℂ j ((chartAt ℂ x).symm ζ))) := by
  refine ⟨fun x ζ hζ => ContDiffAt.contDiffWithinAt ?_, fun x x' ζ hζ => ?_⟩
  · have ht := disc_target hR hζ
    have hdb : ContDiffOn ℝ ∞ (dbar (fun v => g ((chartAt ℂ x).symm v))) (chartAt ℂ x).target :=
      contDiffOn_dbar (chartAt ℂ x).open_target (hg x)
    rcases halt x ζ ht with hy | hy
    · obtain ⟨hd, hh⟩ := hK _ hy
      have ho := mem_ovl hR hζ hd
      have h1 := hdb.contDiffAt ((chartAt ℂ x).open_target.mem_nhds ht)
      have h2 : ContDiffAt ℝ ∞ (fun ξ => tf D x j ((chartAt ℂ x).symm ξ)) ζ :=
        ((tf_analytic hR ho).contDiffAt (n := ∞)).restrict_scalars ℝ
      have h3 : ContDiffAt ℝ ∞ (fun ξ => h (tr j x ξ)) ζ :=
        hh.comp ζ (((tr_analytic j x ho.2.1).contDiffAt (n := ∞)).restrict_scalars ℝ)
      exact (h1.mul h2).mul h3
    · refine (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hy] with ξ hξ
      rw [hξ, zero_mul, zero_mul]
  · obtain ⟨hζx, hd'⟩ := of_ovl hζ
    have hy' := ovl_symm x x' hζ
    have htx := disc_target hR hζx
    have htx' : tr x' x ζ ∈ (chartAt ℂ x').target := disc_target hR hζ.2.2
    have hτ := (tr_analytic x' x hζ.2.1).differentiableAt
    have hg' : DifferentiableAt ℝ (fun v => g ((chartAt ℂ x').symm v)) (tr x' x ζ) :=
      diffAt_of_disc (chartAt ℂ x').open_target (hg x') htx'
    have e : (fun v => g ((chartAt ℂ x).symm v)) =ᶠ[𝓝 ζ]
        fun ξ => (fun v => g ((chartAt ℂ x').symm v)) (tr x' x ξ) := by
      filter_upwards [(isOpen_dom x' x).mem_nhds hζ.2.1] with ξ hξ
      show g _ = g _
      rw [tr_symm x' x hξ]
    have hch : dbar (fun v => g ((chartAt ℂ x).symm v)) ζ
        = dbar (fun v => g ((chartAt ℂ x').symm v)) (tr x' x ζ)
          * (starRingEnd ℂ) (deriv (tr x' x) ζ) := by
      rw [dbar_congr e, dbar_comp hg' hτ]
    show dbar (fun v => g ((chartAt ℂ x).symm v)) ζ * tf D x j ((chartAt ℂ x).symm ζ)
        * h (chartAt ℂ j ((chartAt ℂ x).symm ζ))
      = tf D x x' ((chartAt ℂ x).symm ζ) * (starRingEnd ℂ) (deriv (tr x' x) ζ)
        * (dbar (fun v => g ((chartAt ℂ x').symm v)) (tr x' x ζ)
          * tf D x' j ((chartAt ℂ x').symm (tr x' x ζ))
          * h (chartAt ℂ j ((chartAt ℂ x').symm (tr x' x ζ))))
    rw [hy', hch]
    rcases halt x ζ htx with hy | hy
    · have hj := (hK _ hy).1
      rw [tf_cocycle hR (disc_symm hR hζx) hd' hj]
      ring
    · have h0 : dbar (fun v => g ((chartAt ℂ x').symm v)) (tr x' x ζ)
          * (starRingEnd ℂ) (deriv (tr x' x) ζ) = 0 := by
        rw [← hch]; exact hy.self_of_nhds
      linear_combination (tf D x j ((chartAt ℂ x).symm ζ) * h (chartAt ℂ j ((chartAt ℂ x).symm ζ))
        - tf D x x' ((chartAt ℂ x).symm ζ) * tf D x' j ((chartAt ℂ x).symm ζ)
          * h (chartAt ℂ j ((chartAt ℂ x).symm ζ))) * h0

theorem isSec_mul (hR : Radii D R) {j : M} {g : M → ℂ} {h : ℂ → ℂ} {K : Set M}
    (hg : ∀ x, ContDiffOn ℝ ∞ (fun ζ => g ((chartAt ℂ x).symm ζ)) (chartAt ℂ x).target)
    (halt : ∀ x ζ, ζ ∈ (chartAt ℂ x).target → (chartAt ℂ x).symm ζ ∈ K ∨
      ∀ᶠ ξ in 𝓝 ζ, g ((chartAt ℂ x).symm ξ) = 0)
    (hK : ∀ y ∈ K, InDisc R j y ∧ ContDiffAt ℝ ∞ h (chartAt ℂ j y)) :
    IsSec D R (fun x ζ => g ((chartAt ℂ x).symm ζ)
      * tf D x j ((chartAt ℂ x).symm ζ) * h (chartAt ℂ j ((chartAt ℂ x).symm ζ))) := by
  refine ⟨fun x ζ hζ => ContDiffAt.contDiffWithinAt ?_, fun x x' ζ hζ => ?_⟩
  · have ht := disc_target hR hζ
    rcases halt x ζ ht with hy | hy
    · obtain ⟨hd, hh⟩ := hK _ hy
      have ho := mem_ovl hR hζ hd
      have h1 := (hg x).contDiffAt ((chartAt ℂ x).open_target.mem_nhds ht)
      have h2 : ContDiffAt ℝ ∞ (fun ξ => tf D x j ((chartAt ℂ x).symm ξ)) ζ :=
        ((tf_analytic hR ho).contDiffAt (n := ∞)).restrict_scalars ℝ
      have h3 : ContDiffAt ℝ ∞ (fun ξ => h (tr j x ξ)) ζ :=
        hh.comp ζ (((tr_analytic j x ho.2.1).contDiffAt (n := ∞)).restrict_scalars ℝ)
      exact (h1.mul h2).mul h3
    · refine (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hy] with ξ hξ
      rw [hξ, zero_mul, zero_mul]
  · obtain ⟨hζx, hd'⟩ := of_ovl hζ
    have hy' := ovl_symm x x' hζ
    show g ((chartAt ℂ x).symm ζ) * tf D x j ((chartAt ℂ x).symm ζ)
        * h (chartAt ℂ j ((chartAt ℂ x).symm ζ))
      = tf D x x' ((chartAt ℂ x).symm ζ)
        * (g ((chartAt ℂ x').symm (tr x' x ζ)) * tf D x' j ((chartAt ℂ x').symm (tr x' x ζ))
          * h (chartAt ℂ j ((chartAt ℂ x').symm (tr x' x ζ))))
    rw [hy']
    rcases halt x ζ (disc_target hR hζx) with hy | hy
    · have hj := (hK _ hy).1
      rw [tf_cocycle hR (disc_symm hR hζx) hd' hj]
      ring
    · rw [hy.self_of_nhds]
      ring

end Surface
/-! ## The parametrix -/

section Parametrix

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M] [T2Space M]
variable {D : M → ℤ} {R : M → ℝ} {n : ℕ}

/-- The compact disc carrying the `k`-th piece. -/
def Qd (R : M → ℝ) (z : Fin n → M) (k : Fin n) : Set ℂ :=
  closedBall (chartAt ℂ (z k) (z k)) (R (z k) / 4)

def bb (R : M → ℝ) (z : Fin n → M) (k : Fin n) (y : M) : ℂ :=
  lft (z k) (bmp (chartAt ℂ (z k) (z k)) (R (z k) / 8) (R (z k) / 4)) y

/-- The partition of unity. -/
def rho (R : M → ℝ) (z : Fin n → M) (k : Fin n) (y : M) : ℂ := bb R z k y * (∑ j, bb R z j y)⁻¹

def chi (R : M → ℝ) (z : Fin n → M) (k : Fin n) (y : M) : ℂ :=
  lft (z k) (bmp (chartAt ℂ (z k) (z k)) (R (z k) / 2) (3 * R (z k) / 4)) y

/-- A smooth compactly supported function equal to `u⁻¹` for `R/4 ≤ ‖u‖ ≤ R`. -/
def kt (R : M → ℝ) (z : Fin n → M) (k : Fin n) (u : ℂ) : ℂ :=
  (1 - bmp 0 (R (z k) / 8) (R (z k) / 4) u) * bmp 0 (R (z k)) (2 * R (z k)) u * u⁻¹

def Ann (R : M → ℝ) (z : Fin n → M) (k : Fin n) : Set M :=
  (chartAt ℂ (z k)).symm '' (closedBall (chartAt ℂ (z k) (z k)) (3 * R (z k) / 4)
    \ ball (chartAt ℂ (z k) (z k)) (R (z k) / 2))

variable {z : Fin n → M}

omit [IsManifold 𝓘(ℂ, ℂ) ω M] in
theorem Qd_disc (hR : Radii D R) (k : Fin n) : Qd R z k ⊆ disc R (z k) :=
  closedBall_subset_ball (by have := hR.pos (z k); linarith)

omit [IsManifold 𝓘(ℂ, ℂ) ω M] in
theorem Qd_target (hR : Radii D R) (k : Fin n) : Qd R z k ⊆ (chartAt ℂ (z k)).target :=
  fun _ h => disc_target hR (Qd_disc hR k h)

omit [IsManifold 𝓘(ℂ, ℂ) ω M] [T2Space M] in
theorem sub_target (hR : Radii D R) (x : M) {b : ℝ} (hb : b ≤ R x) :
    closedBall (chartAt ℂ x x) b ⊆ (chartAt ℂ x).target :=
  (closedBall_subset_closedBall hb).trans (hR.sub x)

omit [IsManifold 𝓘(ℂ, ℂ) ω M] [T2Space M] in
theorem bb_real (k : Fin n) (y : M) : ∃ t : ℝ, 0 ≤ t ∧ bb R z k y = t := by
  unfold bb lft
  split_ifs
  · exact ⟨_, Real.smoothTransition.nonneg _, rfl⟩
  · exact ⟨0, le_rfl, by simp⟩

omit [IsManifold 𝓘(ℂ, ℂ) ω M] [T2Space M] in
theorem bb_sum_ne (hR : Radii D R)
    (hcov : ∀ y, ∃ k, y ∈ (chartAt ℂ (z k)).source ∧
      ‖chartAt ℂ (z k) y - chartAt ℂ (z k) (z k)‖ < R (z k) / 8) (y : M) :
    ∑ j, bb R z j y ≠ 0 := by
  obtain ⟨k, hs, hk⟩ := hcov y
  choose t ht0 ht using fun j => bb_real (R := R) (z := z) j y
  have h1 : bb R z k y = 1 := by
    unfold bb lft
    rw [if_pos hs]
    have := hR.pos (z k)
    exact bmp_one (by linarith) (by linarith) hk.le
  have htk : t k = 1 := by
    have := (ht k).symm.trans h1
    exact_mod_cast this
  have hpos : 0 < ∑ j, t j := lt_of_lt_of_le (by rw [htk]; exact one_pos)
    (Finset.single_le_sum (fun j _ => ht0 j) (Finset.mem_univ k))
  simp_rw [ht]
  rw [← Complex.ofReal_sum]
  exact_mod_cast hpos.ne'

omit [IsManifold 𝓘(ℂ, ℂ) ω M] [T2Space M] in
theorem rho_supp (hR : Radii D R) {k : Fin n} {y : M} (h : rho R z k y ≠ 0) :
    y ∈ (chartAt ℂ (z k)).source ∧
      ‖chartAt ℂ (z k) y - chartAt ℂ (z k) (z k)‖ < R (z k) / 4 := by
  have h1 : bb R z k y ≠ 0 := fun h0 => h (by unfold rho; rw [h0, zero_mul])
  unfold bb lft at h1
  split_ifs at h1 with hs
  · refine ⟨hs, ?_⟩
    by_contra hlt
    have := hR.pos (z k)
    exact h1 (bmp_zero (by linarith) (by linarith) (not_lt.1 hlt))
  · exact absurd rfl h1

omit [IsManifold 𝓘(ℂ, ℂ) ω M] [T2Space M] in
theorem chi_rho (hR : Radii D R) (k : Fin n) (y : M) : chi R z k y * rho R z k y = rho R z k y := by
  by_cases h : rho R z k y = 0
  · rw [h, mul_zero]
  obtain ⟨hs, hk⟩ := rho_supp hR h
  have hc : chi R z k y = 1 := by
    unfold chi lft
    rw [if_pos hs]
    have := hR.pos (z k)
    exact bmp_one (by linarith) (by linarith) (by linarith)
  rw [hc, one_mul]

omit [IsManifold 𝓘(ℂ, ℂ) ω M] [T2Space M] in
theorem rho_sum (hR : Radii D R)
    (hcov : ∀ y, ∃ k, y ∈ (chartAt ℂ (z k)).source ∧
      ‖chartAt ℂ (z k) y - chartAt ℂ (z k) (z k)‖ < R (z k) / 8) (y : M) :
    ∑ k, rho R z k y = 1 := by
  unfold rho
  rw [← Finset.sum_mul, mul_inv_cancel₀ (bb_sum_ne hR hcov y)]

theorem bb_smooth (hR : Radii D R) (k : Fin n) (x : M) :
    ContDiffOn ℝ ∞ (fun ζ => bb R z k ((chartAt ℂ x).symm ζ)) (chartAt ℂ x).target := by
  have := hR.pos (z k)
  exact lft_smooth (bmp_contDiff _ _ _) (sub_target hR (z k) (b := R (z k) / 4) (by linarith))
    (fun w hw => bmp_zero (by linarith) (by linarith) hw.le) x

theorem rho_smooth (hR : Radii D R)
    (hcov : ∀ y, ∃ k, y ∈ (chartAt ℂ (z k)).source ∧
      ‖chartAt ℂ (z k) y - chartAt ℂ (z k) (z k)‖ < R (z k) / 8) (k : Fin n) (x : M) :
    ContDiffOn ℝ ∞ (fun ζ => rho R z k ((chartAt ℂ x).symm ζ)) (chartAt ℂ x).target :=
  (bb_smooth hR k x).mul ((ContDiffOn.sum fun j _ => bb_smooth hR j x).inv
    fun _ _ => bb_sum_ne hR hcov _)

theorem chi_smooth (hR : Radii D R) (k : Fin n) (x : M) :
    ContDiffOn ℝ ∞ (fun ζ => chi R z k ((chartAt ℂ x).symm ζ)) (chartAt ℂ x).target := by
  have := hR.pos (z k)
  exact lft_smooth (bmp_contDiff _ _ _) (sub_target hR (z k) (b := 3 * R (z k) / 4) (by linarith))
    (fun w hw => bmp_zero (by linarith) (by linarith) hw.le) x

omit [IsManifold 𝓘(ℂ, ℂ) ω M] [T2Space M] in
theorem kt_contDiff (hR : Radii D R) (k : Fin n) : ContDiff ℝ ∞ (kt R z k) := by
  have hr := hR.pos (z k)
  refine contDiff_iff_contDiffAt.2 fun u => ?_
  by_cases hu : ‖u‖ < R (z k) / 8
  · refine (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hu)] with v hv
    unfold kt
    rw [bmp_one (by linarith) (by linarith) (by simpa using (mem_ball_zero_iff.1 hv).le),
      sub_self, zero_mul, zero_mul]
  · have hu0 : u ≠ 0 := by
      intro h; rw [h, norm_zero] at hu; exact hu (by linarith)
    exact ((contDiffAt_const.sub (bmp_contDiff _ _ _).contDiffAt).mul
      (bmp_contDiff _ _ _).contDiffAt).mul (contDiffAt_inv ℝ hu0)

omit [IsManifold 𝓘(ℂ, ℂ) ω M] [T2Space M] in
theorem kt_compact (hR : Radii D R) (k : Fin n) : HasCompactSupport (kt R z k) := by
  have hr := hR.pos (z k)
  refine HasCompactSupport.intro (isCompact_closedBall (0:ℂ) (2 * R (z k))) fun u hu => ?_
  unfold kt
  rw [bmp_zero (c := 0) (a := R (z k)) (b := 2 * R (z k)) hr.le (by linarith), mul_zero,
    zero_mul]
  rw [mem_closedBall_zero_iff, not_le] at hu
  simpa using hu.le

omit [IsManifold 𝓘(ℂ, ℂ) ω M] [T2Space M] in
theorem kt_eq (hR : Radii D R) (k : Fin n) {u : ℂ} (h1 : R (z k) / 4 ≤ ‖u‖) (h2 : ‖u‖ ≤ R (z k)) :
    kt R z k u = u⁻¹ := by
  have hr := hR.pos (z k)
  unfold kt
  rw [bmp_zero (c := 0) (a := R (z k) / 8) (b := R (z k) / 4) (by linarith) (by linarith)
      (by simpa using h1),
    bmp_one (c := 0) (a := R (z k)) (b := 2 * R (z k)) hr.le (by linarith) (by simpa using h2),
    sub_zero, one_mul, one_mul]

theorem chi_alt (hR : Radii D R) (k : Fin n) (x : M) {ζ : ℂ} (hζ : ζ ∈ (chartAt ℂ x).target) :
    (chartAt ℂ x).symm ζ ∈ Ann R z k ∨
      ∀ᶠ ξ in 𝓝 ζ, dbar (fun v => chi R z k ((chartAt ℂ x).symm v)) ξ = 0 := by
  have := hR.pos (z k)
  exact lft_alt (a := R (z k) / 2) (b := 3 * R (z k) / 4)
    (sub_target hR (z k) (by linarith))
    (fun w hw => bmp_one (by linarith) (by linarith) hw)
    (fun w hw => bmp_zero (by linarith) (by linarith) hw.le) x hζ

omit [IsManifold 𝓘(ℂ, ℂ) ω M] [T2Space M] in
theorem of_Ann (hR : Radii D R) {k : Fin n} {y : M} (h : y ∈ Ann R z k) :
    InDisc R (z k) y ∧
      R (z k) / 2 ≤ ‖chartAt ℂ (z k) y - chartAt ℂ (z k) (z k)‖ ∧
      ‖chartAt ℂ (z k) y - chartAt ℂ (z k) (z k)‖ ≤ 3 * R (z k) / 4 := by
  obtain ⟨s, ⟨hs1, hs2⟩, rfl⟩ := h
  have hr := hR.pos (z k)
  have ht : s ∈ (chartAt ℂ (z k)).target :=
    sub_target hR (z k) (b := 3 * R (z k) / 4) (by linarith) hs1
  rw [mem_closedBall_iff_norm] at hs1
  rw [mem_ball_iff_norm, not_lt] at hs2
  have e := (chartAt ℂ (z k)).right_inv ht
  refine ⟨⟨(chartAt ℂ (z k)).map_target ht, ?_⟩, by rw [e]; exact hs2, by rw [e]; exact hs1⟩
  rw [e, mem_ball_iff_norm]
  linarith

/-! ### The smoothing operator -/

/-- The integral kernel of `K`. -/
def kern (D : M → ℤ) (R : M → ℝ) (z : Fin n → M) (x : M) (k : Fin n) (ζ w : ℂ) : ℂ :=
  dbar (fun v => chi R z k ((chartAt ℂ x).symm v)) ζ * tf D x (z k) ((chartAt ℂ x).symm ζ)
    * ((2 * Real.pi : ℂ)⁻¹ * rho R z k ((chartAt ℂ (z k)).symm w)
      * kt R z k (chartAt ℂ (z k) ((chartAt ℂ x).symm ζ) - w))

def KK (D : M → ℤ) (R : M → ℝ) (z : Fin n → M) (f : Fin n → ℂ → ℂ) (x : M) (ζ : ℂ) : ℂ :=
  ∑ k, ∫ w in Qd R z k, kern D R z x k ζ w * f k w

def PP (R : M → ℝ) (z : Fin n → M) (f : Fin n → ℂ → ℂ) (k : Fin n) (v : ℂ) : ℂ :=
  ∫ w in Qd R z k, rho R z k ((chartAt ℂ (z k)).symm w) * f k w * kt R z k (v - w)

omit [IsManifold 𝓘(ℂ, ℂ) ω M] [T2Space M] in
theorem KK_eq (f : Fin n → ℂ → ℂ) (x : M) (ζ : ℂ) :
    KK D R z f x ζ = ∑ k, dbar (fun v => chi R z k ((chartAt ℂ x).symm v)) ζ
      * tf D x (z k) ((chartAt ℂ x).symm ζ)
      * ((2 * Real.pi : ℂ)⁻¹ * PP R z f k (chartAt ℂ (z k) ((chartAt ℂ x).symm ζ))) := by
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold PP kern
  rw [← integral_mul_left, ← integral_mul_left]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  dsimp only
  ring

theorem PP_smooth (hR : Radii D R)
    (hcov : ∀ y, ∃ k, y ∈ (chartAt ℂ (z k)).source ∧
      ‖chartAt ℂ (z k) y - chartAt ℂ (z k) (z k)‖ < R (z k) / 8)
    {f : Fin n → ℂ → ℂ} (hf : ∀ k, IntegrableOn (f k) (Qd R z k)) (k : Fin n) :
    ContDiff ℝ ∞ (PP R z f k) := by
  have hQ : IsCompact (Qd R z k) := isCompact_closedBall _ _
  set F : ℂ → ℂ := (Qd R z k).indicator
    (fun w => rho R z k ((chartAt ℂ (z k)).symm w) * f k w) with hF
  have hFi : Integrable F := by
    rw [hF]
    refine (integrable_indicator_iff
      (show MeasurableSet (Qd R z k) from measurableSet_closedBall)).2 ?_
    exact IntegrableOn.continuousOn_mul
      ((rho_smooth hR hcov k (z k)).continuousOn.mono (Qd_target hR k)) (hf k) hQ
  have e : PP R z f k = (F ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] kt R z k) := by
    funext v
    unfold PP
    rw [convolution_def, ← integral_indicator (show MeasurableSet (Qd R z k) from
      measurableSet_closedBall)]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    show _ = F w * kt R z k (v - w)
    rw [hF]
    by_cases hw : w ∈ Qd R z k
    · rw [indicator_of_mem hw, indicator_of_mem hw]
    · rw [indicator_of_not_mem hw, indicator_of_not_mem hw, zero_mul]
  rw [e]
  exact (kt_compact hR k).contDiff_convolution_right _ hFi.locallyIntegrable (kt_contDiff hR k)

theorem KK_form (hR : Radii D R)
    (hcov : ∀ y, ∃ k, y ∈ (chartAt ℂ (z k)).source ∧
      ‖chartAt ℂ (z k) y - chartAt ℂ (z k) (z k)‖ < R (z k) / 8)
    {f : Fin n → ℂ → ℂ} (hf : ∀ k, IntegrableOn (f k) (Qd R z k)) :
    IsForm D R (KK D R z f) := by
  have h := isForm_sum (D := D) (R := R) Finset.univ
    (fun k x ζ => dbar (fun v => chi R z k ((chartAt ℂ x).symm v)) ζ
      * tf D x (z k) ((chartAt ℂ x).symm ζ)
      * ((2 * Real.pi : ℂ)⁻¹ * PP R z f k (chartAt ℂ (z k) ((chartAt ℂ x).symm ζ))))
    (fun k _ => isForm_dbar_mul (D := D) (R := R) (j := z k) (g := chi R z k)
      (h := fun v => (2 * Real.pi : ℂ)⁻¹ * PP R z f k v) (K := Ann R z k) hR
      (chi_smooth hR k) (fun x _ hζ => chi_alt hR k x hζ)
      (fun y hy => ⟨(of_Ann hR hy).1,
        (contDiff_const.mul (PP_smooth hR hcov hf k)).contDiffAt⟩))
  have e : KK D R z f = fun x ζ => ∑ k, dbar (fun v => chi R z k ((chartAt ℂ x).symm v)) ζ
      * tf D x (z k) ((chartAt ℂ x).symm ζ)
      * ((2 * Real.pi : ℂ)⁻¹ * PP R z f k (chartAt ℂ (z k) ((chartAt ℂ x).symm ζ))) := by
    funext x ζ
    exact KK_eq f x ζ
  rw [e]
  exact h

theorem kern_cont (hR : Radii D R)
    (hcov : ∀ y, ∃ k, y ∈ (chartAt ℂ (z k)).source ∧
      ‖chartAt ℂ (z k) y - chartAt ℂ (z k) (z k)‖ < R (z k) / 8)
    (x : M) (k : Fin n) {S : Set ℂ} (hS : S ⊆ disc R x) :
    ContinuousOn (fun q : ℂ × ℂ => kern D R z x k q.1 q.2) (S ×ˢ Qd R z k) := by
  rintro ⟨ζ, w⟩ ⟨hζ, hw⟩
  have hd : ζ ∈ disc R x := hS hζ
  have ht := disc_target hR hd
  rcases chi_alt (z := z) hR k x ht with hy | hy
  · have ho := mem_ovl hR hd (of_Ann hR hy).1
    have h1 : ContinuousAt (fun ξ => dbar (fun v => chi R z k ((chartAt ℂ x).symm v)) ξ) ζ :=
      (contDiffOn_dbar (chartAt ℂ x).open_target (chi_smooth hR k x)).continuousOn.continuousAt
        ((chartAt ℂ x).open_target.mem_nhds ht)
    have h2 : ContinuousAt (fun ξ => tf D x (z k) ((chartAt ℂ x).symm ξ)) ζ :=
      (tf_analytic hR ho).continuousAt
    have h3 : ContinuousAt (tr (z k) x) ζ := (tr_analytic (z k) x ho.2.1).continuousAt
    have h4 : ContinuousOn (fun w => rho R z k ((chartAt ℂ (z k)).symm w)) (Qd R z k) :=
      (rho_smooth hR hcov k (z k)).continuousOn.mono (Qd_target hR k)
    have h5 : ContinuousWithinAt (fun q : ℂ × ℂ => rho R z k ((chartAt ℂ (z k)).symm q.2))
        (S ×ˢ Qd R z k) (ζ, w) :=
      (h4.comp continuous_snd.continuousOn
        (fun (q : ℂ × ℂ) (hq : q ∈ S ×ˢ Qd R z k) => hq.2)) (ζ, w) ⟨hζ, hw⟩
    have h6 : ContinuousAt (fun q : ℂ × ℂ => kt R z k (tr (z k) x q.1 - q.2)) (ζ, w) :=
      (kt_contDiff hR k).continuous.continuousAt.comp
        ((h3.comp (f := Prod.fst) (x := (ζ, w)) continuousAt_fst).sub continuousAt_snd)
    exact (((h1.comp (f := Prod.fst) (x := (ζ, w)) continuousAt_fst).mul
      (h2.comp (f := Prod.fst) (x := (ζ, w)) continuousAt_fst)).continuousWithinAt).mul
      ((continuousWithinAt_const.mul h5).mul h6.continuousWithinAt)
  · have h0 : (fun q : ℂ × ℂ => kern D R z x k q.1 q.2) =ᶠ[𝓝 (ζ, w)] fun _ => 0 := by
      have : ∀ᶠ q : ℂ × ℂ in 𝓝 (ζ, w),
          dbar (fun v => chi R z k ((chartAt ℂ x).symm v)) q.1 = 0 :=
        (continuousAt_fst (p := (ζ, w))).eventually hy
      filter_upwards [this] with q hq
      unfold kern
      rw [hq, zero_mul, zero_mul]
    exact (continuousAt_const.congr h0.symm).continuousWithinAt

/-! ### The `L²` space -/

def mu (R : M → ℝ) (z : Fin n → M) : Measure (Fin n × ℂ) :=
  ∑ k, (volume.restrict (Qd R z k)).map (Prod.mk k)

omit [IsManifold 𝓘(ℂ, ℂ) ω M] [T2Space M] in
instance (R : M → ℝ) (z : Fin n → M) : IsFiniteMeasure (mu R z) := by
  refine ⟨?_⟩
  unfold mu
  rw [Measure.coe_finset_sum, Finset.sum_apply]
  refine ENNReal.sum_lt_top.2 fun k _ => ?_
  rw [(measurableEmbedding_prod_mk_left k).map_apply, preimage_univ,
    Measure.restrict_apply_univ]
  exact measure_closedBall_lt_top

omit [IsManifold 𝓘(ℂ, ℂ) ω M] [T2Space M] in
theorem piece_le (k : Fin n) :
    (volume.restrict (Qd R z k)).map (Prod.mk k) ≤ mu R z := by
  refine Measure.le_iff.2 fun s _ => ?_
  unfold mu
  rw [Measure.coe_finset_sum, Finset.sum_apply]
  exact Finset.single_le_sum
    (f := fun k => (volume.restrict (Qd R z k)).map (Prod.mk k) s)
    (fun _ _ => zero_le _) (Finset.mem_univ k)

omit [IsManifold 𝓘(ℂ, ℂ) ω M] [T2Space M] in
theorem piece_integrable {g : Fin n × ℂ → ℂ} (hg : Integrable g (mu R z)) (k : Fin n) :
    IntegrableOn (fun v => g (k, v)) (Qd R z k) :=
  (measurableEmbedding_prod_mk_left k).integrable_map_iff.1 (hg.mono_measure (piece_le k))

omit [IsManifold 𝓘(ℂ, ℂ) ω M] [T2Space M] in
theorem int_mu {g : Fin n × ℂ → ℂ} (hg : Integrable g (mu R z)) :
    ∫ q, g q ∂(mu R z) = ∑ k, ∫ v in Qd R z k, g (k, v) := by
  unfold mu
  rw [integral_finset_sum_measure fun k _ => hg.mono_measure (piece_le k)]
  exact Finset.sum_congr rfl fun k _ => (measurableEmbedding_prod_mk_left k).integral_map _

omit [IsManifold 𝓘(ℂ, ℂ) ω M] [T2Space M] in
theorem ae_mu {P : Fin n × ℂ → Prop} (h : ∀ᵐ q ∂(mu R z), P q) (k : Fin n) :
    ∀ᵐ v ∂(volume.restrict (Qd R z k)), P (k, v) :=
  (measurableEmbedding_prod_mk_left k).ae_map_iff.1 (ae_mono (piece_le k) h)

omit [IsManifold 𝓘(ℂ, ℂ) ω M] [T2Space M] in
/-- A function on `Fin n × ℂ` which is continuous on each disc, cut off outside, is measurable. -/
theorem meas_pieces {g : Fin n → ℂ → ℂ} (hg : ∀ k, ContinuousOn (g k) (Qd R z k)) :
    Measurable (fun q : Fin n × ℂ => (Qd R z q.1).indicator (g q.1) q.2) := by
  have e : (fun q : Fin n × ℂ => (Qd R z q.1).indicator (g q.1) q.2)
      = fun q => ∑ k, if q.1 = k then (Qd R z k).indicator (g k) q.2 else 0 := by
    funext q
    rw [Finset.sum_ite_eq]
    simp
  rw [e]
  refine Finset.measurable_sum _ fun k _ => Measurable.ite
    (measurable_fst (measurableSet_singleton k)) ?_ measurable_const
  classical
  have h : Measurable ((Qd R z k).indicator (g k)) := by
    rw [← piecewise_eq_indicator]
    exact (hg k).measurable_piecewise continuousOn_const measurableSet_closedBall
  exact h.comp measurable_snd

def kap (D : M → ℤ) (R : M → ℝ) (z : Fin n → M) (q q' : Fin n × ℂ) : ℂ :=
  open Classical in
  if q.2 ∈ Qd R z q.1 ∧ q'.2 ∈ Qd R z q'.1 then kern D R z (z q.1) q'.1 q.2 q'.2 else 0

theorem kap_meas (hR : Radii D R)
    (hcov : ∀ y, ∃ k, y ∈ (chartAt ℂ (z k)).source ∧
      ‖chartAt ℂ (z k) y - chartAt ℂ (z k) (z k)‖ < R (z k) / 8) :
    Measurable (Function.uncurry (kap D R z)) := by
  classical
  have e : Function.uncurry (kap D R z) = fun p => ∑ i, ∑ k,
      if p.1.1 = i ∧ p.2.1 = k then
        (Qd R z i ×ˢ Qd R z k).indicator (fun a : ℂ × ℂ => kern D R z (z i) k a.1 a.2)
          (p.1.2, p.2.2) else 0 := by
    funext p
    simp_rw [ite_and]
    rw [Finset.sum_eq_single p.1.1, Finset.sum_eq_single p.2.1]
    · rw [if_pos rfl, if_pos rfl]
      unfold Function.uncurry kap
      by_cases h : p.1.2 ∈ Qd R z p.1.1 ∧ p.2.2 ∈ Qd R z p.2.1
      · rw [if_pos h, indicator_of_mem (show (p.1.2, p.2.2) ∈ Qd R z p.1.1 ×ˢ Qd R z p.2.1 from h)]
      · rw [if_neg h,
          indicator_of_not_mem (show (p.1.2, p.2.2) ∉ Qd R z p.1.1 ×ˢ Qd R z p.2.1 from h)]
    · intro k _ hk
      rw [if_pos rfl, if_neg (Ne.symm hk)]
    · simp
    · intro i _ hi
      exact Finset.sum_eq_zero fun k _ => by rw [if_neg (Ne.symm hi)]
    · simp
  rw [e]
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun k _ =>
    Measurable.ite ?_ ?_ measurable_const
  · exact ((measurable_fst.comp measurable_fst) (measurableSet_singleton i)).inter
      ((measurable_fst.comp measurable_snd) (measurableSet_singleton k))
  · have h : Measurable ((Qd R z i ×ˢ Qd R z k).indicator
        (fun a : ℂ × ℂ => kern D R z (z i) k a.1 a.2)) := by
      rw [← piecewise_eq_indicator]
      exact (kern_cont hR hcov (z i) k (Qd_disc hR i)).measurable_piecewise continuousOn_const
        (measurableSet_closedBall.prod measurableSet_closedBall)
    exact h.comp ((measurable_snd.comp measurable_fst).prod_mk
      (measurable_snd.comp measurable_snd))

theorem kap_bound (hR : Radii D R)
    (hcov : ∀ y, ∃ k, y ∈ (chartAt ℂ (z k)).source ∧
      ‖chartAt ℂ (z k) y - chartAt ℂ (z k) (z k)‖ < R (z k) / 8) :
    ∃ C, 0 ≤ C ∧ ∀ q q', ‖kap D R z q q'‖ ≤ C := by
  have h : ∀ i k : Fin n, ∃ C, ∀ a ∈ Qd R z i ×ˢ Qd R z k,
      ‖kern D R z (z i) k a.1 a.2‖ ≤ C := fun i k =>
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).exists_bound_of_continuousOn
      (kern_cont hR hcov (z i) k (Qd_disc hR i))
  choose C hC using h
  have h0 : 0 ≤ ∑ i, ∑ k, |C i k| :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => abs_nonneg _
  refine ⟨_, h0, fun q q' => ?_⟩
  unfold kap
  split_ifs with hq
  · refine (hC q.1 q'.1 (q.2, q'.2) hq).trans ((le_abs_self _).trans ?_)
    refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ k, |C i k|)
      (fun i _ => Finset.sum_nonneg fun k _ => abs_nonneg _) (Finset.mem_univ q.1))
    exact Finset.single_le_sum (f := fun k => |C q.1 k|) (fun k _ => abs_nonneg _)
      (Finset.mem_univ q'.1)
  · rw [norm_zero]; exact h0

section
attribute [local irreducible] kern kap

/-- Solvability of `(1 + K) f = ψ` up to finitely many linear conditions. -/
theorem exists_obstructions (hR : Radii D R)
    (hcov : ∀ y, ∃ k, y ∈ (chartAt ℂ (z k)).source ∧
      ‖chartAt ℂ (z k) y - chartAt ℂ (z k) (z k)‖ < R (z k) / 8) :
    ∃ (N : Type) (_ : Fintype N) (F : N → Lp ℂ 2 (mu R z))
      (T : Lp ℂ 2 (mu R z) →L[ℂ] Lp ℂ 2 (mu R z)),
      (∀ f : Lp ℂ 2 (mu R z), T f =ᵐ[mu R z] fun q => ∫ q', kap D R z q q' * f q' ∂(mu R z)) ∧
      ∀ ψ : Lp ℂ 2 (mu R z), (∀ m, ⟪F m, ψ⟫_ℂ = 0) → ∃ f, f + T f = ψ := by
  classical
  obtain ⟨C, hC0, hC⟩ := kap_bound hR hcov
  have hm := kap_meas hR hcov
  refine finite_obstructions (mu R z) (kap D R z) hm hC0 hC fun ε hε0 => ?_
  have huc : ∀ i k : Fin n, ∃ δ > 0, ∀ a ∈ Qd R z i ×ˢ Qd R z k, ∀ b ∈ Qd R z i ×ˢ Qd R z k,
      dist a b < δ → dist (kern D R z (z i) k a.1 a.2) (kern D R z (z i) k b.1 b.2) < ε :=
    fun i k => Metric.uniformContinuousOn_iff.1
      (((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).uniformContinuousOn_of_continuous
        (kern_cont hR hcov (z i) k (Qd_disc hR i))) ε hε0
  choose δ hδ hδ' using huc
  have hev : ∀ᶠ d in 𝓝 (0:ℝ), ∀ i k, d ≤ δ i k :=
    eventually_all.2 fun i => eventually_all.2 fun k => eventually_le_nhds (hδ i k)
  obtain ⟨d, hd, hd0⟩ := ((hev.filter_mono (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))).and
    self_mem_nhdsWithin).exists
  have hd0' : 0 < d := hd0
  have hcover : ∀ k : Fin n, ∃ t : Finset ℂ, (↑t ⊆ Qd R z k) ∧
      Qd R z k ⊆ ⋃ m ∈ t, ball m d := by
    intro k
    obtain ⟨s, hs, hfin, hsc⟩ := finite_cover_balls_of_compact
      (show IsCompact (Qd R z k) from isCompact_closedBall _ _) hd0'
    refine ⟨hfin.toFinset, by simpa using hs, ?_⟩
    simpa using hsc
  choose t ht htc using hcover
  obtain ⟨tent, htent⟩ : ∃ tent : ℂ → ℂ → ℝ, tent = fun m v => max 0 (d - ‖v - m‖) := ⟨_, rfl⟩
  have htent0 : ∀ m v, 0 ≤ tent m v := fun m v => by rw [htent]; exact le_max_left _ _
  have htc' : ∀ m : ℂ, Continuous (tent m) := fun m => by rw [htent]; fun_prop
  have hpos : ∀ k, ∀ v ∈ Qd R z k, 0 < ∑ m ∈ t k, tent m v := by
    intro k v hv
    obtain ⟨m, hm', hb⟩ := mem_iUnion₂.1 (htc k hv)
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun m _ => htent0 m v) hm')
    rw [mem_ball_iff_norm] at hb
    rw [htent]
    exact lt_max_of_lt_right (by linarith)
  obtain ⟨c, hc⟩ : ∃ c : Fin n → ℂ → ℂ → ℝ, c = fun k m v => tent m v / ∑ m' ∈ t k, tent m' v :=
    ⟨_, rfl⟩
  have hc0 : ∀ k m, ∀ v ∈ Qd R z k, 0 ≤ c k m v := fun k m v hv => by
    rw [hc]; exact div_nonneg (htent0 _ _) (hpos k v hv).le
  have hc1 : ∀ k, ∀ v ∈ Qd R z k, ∑ m ∈ t k, c k m v = 1 := fun k v hv => by
    rw [hc]
    show ∑ m ∈ t k, tent m v / ∑ m' ∈ t k, tent m' v = 1
    rw [← Finset.sum_div]
    exact div_self (hpos k v hv).ne'
  have hcle : ∀ k, ∀ m ∈ t k, ∀ v ∈ Qd R z k, c k m v ≤ 1 := fun k m hm' v hv => by
    rw [← hc1 k v hv]
    exact Finset.single_le_sum (f := fun m => c k m v) (fun m _ => hc0 k m v hv) hm'
  have hcm : ∀ k m, Measurable (c k m) := fun k m => by
    rw [hc]
    exact (htc' m).measurable.div
      (continuous_finset_sum _ fun m' _ => htc' m').measurable
  obtain ⟨e, he⟩ : ∃ e : (Σ k : Fin n, ↥(t k)) → Fin n × ℂ → ℂ, e = fun mm q =>
      if q.1 = mm.1 ∧ q.2 ∈ Qd R z mm.1 then (c mm.1 mm.2 q.2 : ℂ) else 0 := ⟨_, rfl⟩
  have hem : ∀ mm, Measurable (e mm) := by
    intro mm
    rw [he]
    refine Measurable.ite ?_ ?_ measurable_const
    · exact (measurable_fst (measurableSet_singleton mm.1)).inter
        (measurable_snd measurableSet_closedBall)
    · exact Complex.measurable_ofReal.comp ((hcm _ _).comp measurable_snd)
  have heb : ∀ mm q, ‖e mm q‖ ≤ 1 := by
    intro mm q
    rw [he]
    dsimp only
    split_ifs with h
    · rw [Complex.norm_real, Real.norm_of_nonneg (hc0 _ _ _ h.2)]
      exact hcle _ _ mm.2.2 _ h.2
    · rw [norm_zero]; exact zero_le_one
  have hreal : ∀ mm q, (starRingEnd ℂ) (e mm q) = e mm q := by
    intro mm q
    rw [he]
    dsimp only
    split_ifs
    · exact Complex.conj_ofReal _
    · exact map_zero _
  refine ⟨Σ k : Fin n, ↥(t k), inferInstance, fun mm q => kap D R z q (mm.1, mm.2), e,
    fun mm => hm.comp (measurable_id.prod_mk measurable_const), hem,
    ⟨C, fun mm q => hC _ _⟩, heb, hreal, ?_⟩
  intro q q'
  by_cases hq' : q'.2 ∈ Qd R z q'.1
  swap
  · have h1 : kap D R z q q' = 0 := by
      unfold kap; rw [if_neg fun h => hq' h.2]
    have h2 : ∑ mm : Σ k : Fin n, ↥(t k), kap D R z q (mm.1, mm.2) * e mm q' = 0 := by
      refine Finset.sum_eq_zero fun mm _ => ?_
      have : e mm q' = 0 := by
        rw [he]
        exact if_neg fun h => hq' (by rw [h.1]; exact h.2)
      rw [this, mul_zero]
    rw [h1, h2, sub_zero, norm_zero]; exact hε0.le
  obtain ⟨k, v⟩ := q'
  have h1 : ∑ mm : Σ k : Fin n, ↥(t k), kap D R z q (mm.1, mm.2) * e mm (k, v)
      = ∑ m ∈ t k, kap D R z q (k, m) * (c k m v : ℂ) := by
    rw [← Finset.univ_sigma_univ, Finset.sum_sigma, Finset.sum_eq_single k]
    · rw [← Finset.sum_coe_sort (t k) (fun m => kap D R z q (k, m) * (c k m v : ℂ))]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [he]
      dsimp only
      rw [if_pos (And.intro rfl hq')]
    · intro k' _ hk'
      refine Finset.sum_eq_zero fun m _ => ?_
      have : e ⟨k', m⟩ (k, v) = 0 := by
        rw [he]
        exact if_neg fun h => hk' h.1.symm
      rw [this, mul_zero]
    · simp
  have h2 : kap D R z q (k, v) = ∑ m ∈ t k, kap D R z q (k, v) * (c k m v : ℂ) := by
    rw [← Finset.mul_sum, ← Complex.ofReal_sum, hc1 k v hq', Complex.ofReal_one, mul_one]
  have h3 : ∀ m ∈ t k, ‖kap D R z q (k, v) * (c k m v : ℂ) - kap D R z q (k, m) * (c k m v : ℂ)‖
      ≤ ε * c k m v := by
    intro m hm'
    rw [← sub_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc0 k m v hq')]
    by_cases h0 : c k m v = 0
    · rw [h0, mul_zero, mul_zero]
    refine mul_le_mul_of_nonneg_right ?_ (hc0 k m v hq')
    have hmv : ‖v - m‖ < d := by
      by_contra hge
      apply h0
      have : tent m v = 0 := by
        rw [htent]; exact max_eq_left (by linarith [not_lt.1 hge])
      rw [hc]
      show tent m v / _ = 0
      rw [this, zero_div]
    have hmQ : m ∈ Qd R z k := ht k hm'
    by_cases hqQ : q.2 ∈ Qd R z q.1
    · have e1 : kap D R z q (k, v) = kern D R z (z q.1) k q.2 v := by
        unfold kap; exact if_pos ⟨hqQ, hq'⟩
      have e2 : kap D R z q (k, m) = kern D R z (z q.1) k q.2 m := by
        unfold kap; exact if_pos ⟨hqQ, hmQ⟩
      rw [e1, e2, ← dist_eq_norm]
      refine (hδ' q.1 k (q.2, v) ⟨hqQ, hq'⟩ (q.2, m) ⟨hqQ, hmQ⟩ ?_).le
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm]
      exact hmv.trans_le (hd q.1 k)
    · have e1 : kap D R z q (k, v) = 0 := by
        unfold kap; exact if_neg fun h => hqQ h.1
      have e2 : kap D R z q (k, m) = 0 := by
        unfold kap; exact if_neg fun h => hqQ h.1
      rw [e1, e2, sub_zero, norm_zero]
      exact hε0.le
  rw [h1]
  conv_lhs => rw [h2]
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum h3).trans ?_)
  rw [← Finset.mul_sum, hc1 k v hq', mul_one]

end

end Parametrix
/-! ## Correcting a form by a section -/

section Correct

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M] [T2Space M]
variable {D : M → ℤ} {R : M → ℝ} {n : ℕ} {z : Fin n → M}

/-- The local pieces of a form, weighted by the partition of unity. -/
def phi (R : M → ℝ) (z : Fin n → M) (h : M → ℂ → ℂ) (k : Fin n) (w : ℂ) : ℂ :=
  open Classical in
  if w ∈ disc R (z k) then rho R z k ((chartAt ℂ (z k)).symm w) * h (z k) w else 0

theorem phi_smooth (hR : Radii D R)
    (hcov : ∀ y, ∃ k, y ∈ (chartAt ℂ (z k)).source ∧
      ‖chartAt ℂ (z k) y - chartAt ℂ (z k) (z k)‖ < R (z k) / 8)
    {h : M → ℂ → ℂ} (hh : IsForm D R h) (k : Fin n) :
    ContDiff ℝ ∞ (phi R z h k) ∧ HasCompactSupport (phi R z h k) ∧
      ∀ w ∉ Qd R z k, phi R z h k w = 0 := by
  have hzero : ∀ w ∉ Qd R z k, phi R z h k w = 0 := by
    intro w hw
    unfold phi
    split_ifs with hd
    · have hr : rho R z k ((chartAt ℂ (z k)).symm w) = 0 := by
        by_contra hne
        have h1 := (rho_supp hR hne).2
        rw [(chartAt ℂ (z k)).right_inv (disc_target hR hd)] at h1
        exact hw (mem_closedBall_iff_norm.2 h1.le)
      rw [hr, zero_mul]
    · rfl
  refine ⟨contDiff_iff_contDiffAt.2 fun w => ?_,
    HasCompactSupport.intro (isCompact_closedBall _ _) hzero, hzero⟩
  by_cases hw : w ∈ disc R (z k)
  · have ht := disc_target hR hw
    have h1 : ContDiffAt ℝ ∞ (fun v => rho R z k ((chartAt ℂ (z k)).symm v)) w :=
      (rho_smooth hR hcov k (z k)).contDiffAt ((chartAt ℂ (z k)).open_target.mem_nhds ht)
    have h2 : ContDiffAt ℝ ∞ (h (z k)) w := (hh.1 (z k)).contDiffAt (isOpen_ball.mem_nhds hw)
    refine (h1.mul h2).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds (show w ∈ ball _ _ from hw)] with v hv
    exact if_pos hv
  · have hQ : w ∉ Qd R z k := fun h => hw (Qd_disc hR k h)
    refine (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [isClosed_ball.isOpen_compl.mem_nhds hQ] with v hv
    exact hzero v hv

/-- The parametrix applied to the pieces of `h` corrects `KK h + h` by `∂̄` of a section. -/
theorem exists_sec (hR : Radii D R)
    (hcov : ∀ y, ∃ k, y ∈ (chartAt ℂ (z k)).source ∧
      ‖chartAt ℂ (z k) y - chartAt ℂ (z k) (z k)‖ < R (z k) / 8)
    {h : M → ℂ → ℂ} (hh : IsForm D R h) :
    ∃ J, IsSec D R J ∧ ∀ x, ∀ ζ ∈ disc R x,
      dbar (J x) ζ = KK D R z (fun k => h (z k)) x ζ + h x ζ := by
  have hφ := phi_smooth (z := z) hR hcov hh
  have hcau : ∀ k, ContDiff ℝ ∞ (cau (phi R z h k)) := fun k =>
    cau_contDiff (hφ k).1 (hφ k).2.1
  set term : Fin n → M → ℂ → ℂ := fun k x ζ => chi R z k ((chartAt ℂ x).symm ζ)
    * tf D x (z k) ((chartAt ℂ x).symm ζ)
    * cau (phi R z h k) (chartAt ℂ (z k) ((chartAt ℂ x).symm ζ)) with hterm
  have halt : ∀ (k : Fin n) x ζ, ζ ∈ (chartAt ℂ x).target →
      (chartAt ℂ x).symm ζ ∈ (chartAt ℂ (z k)).symm '' closedBall (chartAt ℂ (z k) (z k))
          (3 * R (z k) / 4) ∨
        ∀ᶠ ξ in 𝓝 ζ, chi R z k ((chartAt ℂ x).symm ξ) = 0 := by
    intro k x ζ hζ
    by_cases hu : (chartAt ℂ x).symm ζ ∈ (chartAt ℂ (z k)).symm ''
        closedBall (chartAt ℂ (z k) (z k)) (3 * R (z k) / 4)
    · exact Or.inl hu
    have := hR.pos (z k)
    exact Or.inr (lft_ev_zero (sub_target hR (z k) (by linarith))
      (fun w hw => bmp_zero (by linarith) (by linarith) hw.le) hζ hu)
  have hK : ∀ (k : Fin n), ∀ y ∈ (chartAt ℂ (z k)).symm '' closedBall (chartAt ℂ (z k) (z k))
      (3 * R (z k) / 4), InDisc R (z k) y ∧
        ContDiffAt ℝ ∞ (cau (phi R z h k)) (chartAt ℂ (z k) y) := by
    rintro k y ⟨s, hs, rfl⟩
    have := hR.pos (z k)
    have ht : s ∈ (chartAt ℂ (z k)).target :=
      sub_target hR (z k) (b := 3 * R (z k) / 4) (by linarith) hs
    refine ⟨⟨(chartAt ℂ (z k)).map_target ht, ?_⟩, (hcau k).contDiffAt⟩
    rw [(chartAt ℂ (z k)).right_inv ht]
    exact closedBall_subset_ball (by linarith) hs
  have hsec : ∀ k, IsSec D R (term k) := fun k =>
    isSec_mul (D := D) (R := R) (j := z k) (g := chi R z k) (h := cau (phi R z h k)) hR
      (chi_smooth hR k) (halt k) (hK k)
  refine ⟨fun x ζ => ∑ k, term k x ζ, ⟨fun x => ContDiffOn.sum fun k _ => (hsec k).1 x,
    fun x x' ζ hζ => ?_⟩, fun x ζ hζ => ?_⟩
  · show ∑ k, term k x ζ = _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => (hsec k).2 x x' ζ hζ
  have ht := disc_target hR hζ
  have hd : ∀ k, DifferentiableAt ℝ (term k x) ζ := fun k =>
    diffAt_of_disc isOpen_ball ((hsec k).1 x) hζ
  have hsum : dbar (fun ξ => ∑ k, term k x ξ) ζ = ∑ k, dbar (term k x) ζ := by
    unfold dbar
    rw [fderiv_sum fun k _ => hd k]
    simp only [ContinuousLinearMap.sum_apply]
    rw [Finset.mul_sum, Finset.sum_add_distrib]
  have hpiece : ∀ k, dbar (term k x) ζ
      = dbar (fun v => chi R z k ((chartAt ℂ x).symm v)) ζ * tf D x (z k) ((chartAt ℂ x).symm ζ)
          * cau (phi R z h k) (chartAt ℂ (z k) ((chartAt ℂ x).symm ζ))
        + rho R z k ((chartAt ℂ x).symm ζ) * h x ζ := by
    intro k
    rcases halt k x ζ ht with hy | hy
    · obtain ⟨hD, -⟩ := hK k _ hy
      have ho := mem_ovl hR hζ hD
      have hχ : DifferentiableAt ℝ (fun v => chi R z k ((chartAt ℂ x).symm v)) ζ :=
        ((chi_smooth hR k x).contDiffAt ((chartAt ℂ x).open_target.mem_nhds ht)).differentiableAt
          (by exact_mod_cast le_top)
      have hT := (tf_analytic hR ho).differentiableAt
      have hτ := (tr_analytic (z k) x ho.2.1).differentiableAt
      have hc : DifferentiableAt ℝ (cau (phi R z h k)) (tr (z k) x ζ) :=
        ((hcau k).differentiable (by exact_mod_cast le_top)) _
      have hcc : DifferentiableAt ℝ (fun ξ => cau (phi R z h k) (tr (z k) x ξ)) ζ :=
        hc.comp ζ (hτ.restrictScalars ℝ)
      have hd2 : dbar (fun ξ => cau (phi R z h k) (tr (z k) x ξ)) ζ
          = phi R z h k (tr (z k) x ζ) * (starRingEnd ℂ) (deriv (tr (z k) x) ζ) := by
        rw [dbar_comp hc hτ, dbar_cau (hφ k).1 (hφ k).2.1]
      have e : term k x = fun ξ => (chi R z k ((chartAt ℂ x).symm ξ)
          * tf D x (z k) ((chartAt ℂ x).symm ξ)) * cau (phi R z h k) (tr (z k) x ξ) := rfl
      have hbase : dbar (term k x) ζ
          = dbar (fun v => chi R z k ((chartAt ℂ x).symm v)) ζ
              * tf D x (z k) ((chartAt ℂ x).symm ζ) * cau (phi R z h k) (tr (z k) x ζ)
            + chi R z k ((chartAt ℂ x).symm ζ) * tf D x (z k) ((chartAt ℂ x).symm ζ)
              * (phi R z h k (tr (z k) x ζ) * (starRingEnd ℂ) (deriv (tr (z k) x) ζ)) := by
        rw [e, dbar_mul (g := fun ξ => chi R z k ((chartAt ℂ x).symm ξ)
            * tf D x (z k) ((chartAt ℂ x).symm ξ)) (hχ.mul (hT.restrictScalars ℝ)) hcc,
          dbar_mul (g := fun ξ => chi R z k ((chartAt ℂ x).symm ξ)) hχ (hT.restrictScalars ℝ),
          dbar_holo hT, hd2, mul_zero, add_zero]
      have hdisc : tr (z k) x ζ ∈ disc R (z k) := ho.2.2
      have hφv : phi R z h k (tr (z k) x ζ)
          = rho R z k ((chartAt ℂ x).symm ζ) * h (z k) (tr (z k) x ζ) := by
        unfold phi
        rw [if_pos hdisc, tr_symm (z k) x ho.2.1]
      have hglue := hh.2 x (z k) ζ ho
      rw [hbase]
      congr 1
      rw [hφv, hglue]
      linear_combination (tf D x (z k) ((chartAt ℂ x).symm ζ) * h (z k) (tr (z k) x ζ)
        * (starRingEnd ℂ) (deriv (tr (z k) x) ζ))
        * chi_rho (z := z) hR k ((chartAt ℂ x).symm ζ)
    · have h0 : term k x =ᶠ[𝓝 ζ] fun _ => 0 := by
        filter_upwards [hy] with ξ hξ
        show chi R z k _ * _ * _ = 0
        rw [hξ, zero_mul, zero_mul]
      have h1 : dbar (fun v => chi R z k ((chartAt ℂ x).symm v)) ζ = 0 := dbar_of_zero hy
      have h2 : rho R z k ((chartAt ℂ x).symm ζ) = 0 := by
        rw [← chi_rho (z := z) hR, hy.self_of_nhds, zero_mul]
      rw [dbar_of_zero h0, h1, h2]
      ring
  have hcauP : ∀ k, dbar (fun v => chi R z k ((chartAt ℂ x).symm v)) ζ
        * tf D x (z k) ((chartAt ℂ x).symm ζ)
        * cau (phi R z h k) (chartAt ℂ (z k) ((chartAt ℂ x).symm ζ))
      = dbar (fun v => chi R z k ((chartAt ℂ x).symm v)) ζ * tf D x (z k) ((chartAt ℂ x).symm ζ)
        * ((2 * Real.pi : ℂ)⁻¹ * PP R z (fun k => h (z k)) k
          (chartAt ℂ (z k) ((chartAt ℂ x).symm ζ))) := by
    intro k
    rcases chi_alt (z := z) hR k x ht with hy | hy
    swap
    · rw [hy.self_of_nhds, zero_mul, zero_mul, zero_mul]
    obtain ⟨-, hlo, hhi⟩ := of_Ann hR hy
    have := hR.pos (z k)
    congr 1
    rw [cau_eq]
    congr 1
    unfold PP
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Qd R z k)]
    · refine setIntegral_congr_fun measurableSet_closedBall fun w hw => ?_
      have hwd : w ∈ disc R (z k) := Qd_disc hR k hw
      have hwn : ‖w - chartAt ℂ (z k) (z k)‖ ≤ R (z k) / 4 := mem_closedBall_iff_norm.1 hw
      have h1 : R (z k) / 4 ≤ ‖chartAt ℂ (z k) ((chartAt ℂ x).symm ζ) - w‖ := by
        have := norm_sub_le_norm_sub_add_norm_sub
          (chartAt ℂ (z k) ((chartAt ℂ x).symm ζ)) w (chartAt ℂ (z k) (z k))
        linarith
      have h2 : ‖chartAt ℂ (z k) ((chartAt ℂ x).symm ζ) - w‖ ≤ R (z k) := by
        have := norm_sub_le_norm_sub_add_norm_sub
          (chartAt ℂ (z k) ((chartAt ℂ x).symm ζ)) (chartAt ℂ (z k) (z k)) w
        rw [norm_sub_rev (chartAt ℂ (z k) (z k)) w] at this
        linarith
      dsimp only
      rw [kt_eq hR k h1 h2]
      unfold phi
      rw [if_pos hwd]
      ring
    · intro w hw
      rw [(hφ k).2.2 w hw, mul_zero]
  rw [hsum]
  simp_rw [hpiece]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, rho_sum hR hcov, one_mul, KK_eq]
  congr 1
  exact Finset.sum_congr rfl fun k _ => hcauP k

/-! ### The `L²` representative of a form -/

def Phi (R : M → ℝ) (z : Fin n → M) (η : M → ℂ → ℂ) (q : Fin n × ℂ) : ℂ :=
  (Qd R z q.1).indicator (η (z q.1)) q.2

theorem Phi_memℒp (hR : Radii D R) {η : M → ℂ → ℂ} (hη : IsForm D R η) :
    Memℒp (Phi R z η) 2 (mu R z) := by
  have hc : ∀ k, ContinuousOn (η (z k)) (Qd R z k) := fun k =>
    (hη.1 (z k)).continuousOn.mono (Qd_disc hR k)
  have h : ∀ k : Fin n, ∃ C, ∀ w ∈ Qd R z k, ‖η (z k) w‖ ≤ C := fun k =>
    (show IsCompact (Qd R z k) from isCompact_closedBall _ _).exists_bound_of_continuousOn (hc k)
  choose C hC using h
  refine Memℒp.of_bound (meas_pieces hc).aestronglyMeasurable (∑ k, |C k|)
    (Eventually.of_forall fun q => ?_)
  unfold Phi
  by_cases hq : q.2 ∈ Qd R z q.1
  · rw [indicator_of_mem hq]
    exact (hC _ _ hq).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun k => |C k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)))
  · rw [indicator_of_not_mem hq, norm_zero]
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- Solvability of `∂̄` on sections up to finitely many linear conditions. -/
theorem solve_of_orth (hR : Radii D R)
    (hcov : ∀ y, ∃ k, y ∈ (chartAt ℂ (z k)).source ∧
      ‖chartAt ℂ (z k) y - chartAt ℂ (z k) (z k)‖ < R (z k) / 8) :
    ∃ (N : Type) (_ : Fintype N) (F : N → Lp ℂ 2 (mu R z)),
      ∀ η, IsForm D R η → ∀ ψ : Lp ℂ 2 (mu R z), ψ =ᵐ[mu R z] Phi R z η →
        (∀ m, ⟪F m, ψ⟫_ℂ = 0) → ∃ J, IsSec D R J ∧ ∀ x, ∀ ζ ∈ disc R x, dbar (J x) ζ = η x ζ := by
  obtain ⟨N, hN, F, T, hT, hsolve⟩ := exists_obstructions (z := z) hR hcov
  refine ⟨N, hN, F, fun η hη ψ hψ horth => ?_⟩
  obtain ⟨f, hf⟩ := hsolve ψ horth
  set g : Fin n → ℂ → ℂ := fun k w => f (k, w) with hg
  have hfi : Integrable f (mu R z) := (Lp.memℒp f).integrable (by norm_num)
  have hgi : ∀ k, IntegrableOn (g k) (Qd R z k) := fun k => piece_integrable hfi k
  set h : M → ℂ → ℂ := fun x ζ => η x ζ - KK D R z g x ζ with hh
  have hform : IsForm D R h := hη.sub (KK_form hR hcov hgi)
  have hae : ∀ k, h (z k) =ᵐ[volume.restrict (Qd R z k)] g k := by
    intro k
    have h1 : ∀ᵐ q ∂(mu R z), f q + (∫ q', kap D R z q q' * f q' ∂(mu R z)) = Phi R z η q := by
      have h2 : ∀ᵐ q ∂(mu R z), ((f + T f : Lp ℂ 2 (mu R z)) : Fin n × ℂ → ℂ) q = ψ q := by
        rw [hf]; exact Eventually.of_forall fun _ => rfl
      filter_upwards [h2, Lp.coeFn_add f (T f), hT f, hψ] with q a b c d
      rw [b, Pi.add_apply, c] at a
      rw [a, d]
    filter_upwards [ae_mu h1 k, ae_restrict_mem (show MeasurableSet (Qd R z k) from
      measurableSet_closedBall)] with w hw hwQ
    have hKt : ∫ q', kap D R z (k, w) q' * f q' ∂(mu R z) = KK D R z g (z k) w := by
      obtain ⟨C, hC0, hC⟩ := kap_bound (z := z) hR hcov
      have hi : Integrable (fun q' => kap D R z (k, w) q' * f q') (mu R z) :=
        hfi.bdd_mul ((kap_meas hR hcov).comp measurable_prod_mk_left).aestronglyMeasurable
          ⟨C, fun q' => hC _ _⟩
      rw [int_mu hi]
      refine Finset.sum_congr rfl fun j _ => ?_
      refine setIntegral_congr_fun measurableSet_closedBall fun v hv => ?_
      have e : kap D R z (k, w) (j, v) = kern D R z (z k) j w v := by
        unfold kap; exact if_pos ⟨hwQ, hv⟩
      show kap D R z (k, w) (j, v) * f (j, v) = kern D R z (z k) j w v * g j v
      rw [e]
    rw [hKt] at hw
    have hP : Phi R z η (k, w) = η (z k) w := indicator_of_mem hwQ _
    rw [hP] at hw
    show η (z k) w - KK D R z g (z k) w = f (k, w)
    rw [← hw]
    ring
  have hKK : KK D R z (fun k => h (z k)) = KK D R z g := by
    funext x ζ
    refine Finset.sum_congr rfl fun k _ => integral_congr_ae ?_
    filter_upwards [hae k] with w hw
    rw [hw]
  obtain ⟨J, hJ, hJe⟩ := exists_sec hR hcov hform
  refine ⟨J, hJ, fun x ζ hζ => ?_⟩
  rw [hJe x ζ hζ, hKK]
  show KK D R z g x ζ + (η x ζ - KK D R z g x ζ) = η x ζ
  ring

/-! ## Duality: forms annihilating exact forms are holomorphic -/

/-- The part of the disc at `x` mapped into the `k`-th compact disc. -/
def Om (R : M → ℝ) (z : Fin n → M) (x : M) (k : Fin n) : Set ℂ :=
  disc R x ∩ (chartAt ℂ x).symm ⁻¹' ((chartAt ℂ (z k)).symm '' Qd R z k)

/-- The density on the disc at `x` of the linear form defined by `F`. -/
def dens (D : M → ℤ) (R : M → ℝ) (z : Fin n → M) (F : Fin n × ℂ → ℂ) (x : M) (k : Fin n)
    (ζ : ℂ) : ℂ :=
  (starRingEnd ℂ) (F (k, tr (z k) x ζ)) * deriv (tr (z k) x) ζ
    * tf D (z k) x ((chartAt ℂ x).symm ζ)

def gg (D : M → ℤ) (R : M → ℝ) (z : Fin n → M) (F : Fin n × ℂ → ℂ) (x : M) (ζ : ℂ) : ℂ :=
  ∑ k, (Om R z x k).indicator (dens D R z F x k) ζ

theorem of_Om (hR : Radii D R) {x : M} {k : Fin n} {ζ : ℂ} (h : ζ ∈ Om R z x k) :
    ζ ∈ ovl R x (z k) ∧ tr (z k) x ζ ∈ Qd R z k := by
  obtain ⟨hζ, v, hv, e⟩ := h
  have ht := Qd_target hR k hv
  have htr : tr (z k) x ζ = v := by
    show chartAt ℂ (z k) ((chartAt ℂ x).symm ζ) = v
    rw [← e]; exact (chartAt ℂ (z k)).right_inv ht
  refine ⟨mem_ovl hR hζ ?_, by rw [htr]; exact hv⟩
  refine ⟨by rw [← e]; exact (chartAt ℂ (z k)).map_target ht, ?_⟩
  show tr (z k) x ζ ∈ disc R (z k)
  rw [htr]; exact Qd_disc hR k hv

theorem Om_meas (hR : Radii D R) (x : M) (k : Fin n) : MeasurableSet (Om R z x k) := by
  have hK : IsClosed ((chartAt ℂ (z k)).symm '' Qd R z k) :=
    (isClosed_disc_image (Qd_target hR k) (show IsCompact (Qd R z k) from isCompact_closedBall _ _)
      subset_rfl).isClosed
  have hopen : IsOpen (disc R x ∩ (chartAt ℂ x).symm ⁻¹' ((chartAt ℂ (z k)).symm '' Qd R z k)ᶜ) :=
    ((chartAt ℂ x).continuousOn_symm.mono fun _ h => disc_target hR h).isOpen_inter_preimage
      isOpen_ball hK.isOpen_compl
  have e : Om R z x k = disc R x \ (disc R x ∩
      (chartAt ℂ x).symm ⁻¹' ((chartAt ℂ (z k)).symm '' Qd R z k)ᶜ) := by
    ext ζ
    unfold Om
    simp only [mem_inter_iff, mem_diff, mem_preimage, mem_compl_iff]
    tauto
  rw [e]
  exact isOpen_ball.measurableSet.diff hopen.measurableSet

theorem image_Om (hR : Radii D R) (x : M) (k : Fin n) :
    tr (z k) x '' Om R z x k
      = Qd R z k ∩ {v | InDisc R x ((chartAt ℂ (z k)).symm v)} := by
  apply Subset.antisymm
  · rintro v ⟨ζ, hζ, rfl⟩
    obtain ⟨ho, hQ⟩ := of_Om hR hζ
    refine ⟨hQ, ?_⟩
    show InDisc R x ((chartAt ℂ (z k)).symm (tr (z k) x ζ))
    rw [ovl_symm x (z k) ho]
    exact disc_symm hR hζ.1
  · rintro v ⟨hv, hd⟩
    have ht := Qd_target hR k hv
    refine ⟨chartAt ℂ x ((chartAt ℂ (z k)).symm v), ⟨hd.2, ?_⟩, ?_⟩
    · rw [mem_preimage, (chartAt ℂ x).left_inv hd.1]
      exact ⟨v, hv, rfl⟩
    · show chartAt ℂ (z k) ((chartAt ℂ x).symm _) = v
      rw [(chartAt ℂ x).left_inv hd.1]
      exact (chartAt ℂ (z k)).right_inv ht

/-- Real derivative and Jacobian of a transition map. -/
theorem tr_fderiv {x y : M} {ζ : ℂ} (h : ζ ∈ dom x y) :
    HasFDerivAt (tr x y) (deriv (tr x y) ζ • (1 : ℂ →L[ℝ] ℂ)) ζ :=
  (tr_analytic x y h).differentiableAt.hasDerivAt.complexToReal_fderiv

theorem jac_identity (hR : Radii D R) {x : M} {k : Fin n} {ζ : ℂ} (h : ζ ∈ Om R z x k)
    (F : Fin n × ℂ → ℂ) (w : ℂ) :
    (Complex.normSq (deriv (tr (z k) x) ζ) : ℂ)
        * ((starRingEnd ℂ) (F (k, tr (z k) x ζ))
          * (tf D (z k) x ((chartAt ℂ (z k)).symm (tr (z k) x ζ))
            * (starRingEnd ℂ) (deriv (tr x (z k)) (tr (z k) x ζ)) * w))
      = dens D R z F x k ζ * w := by
  obtain ⟨ho, -⟩ := of_Om hR h
  have h1 : deriv (tr x (z k)) (tr (z k) x ζ) * deriv (tr (z k) x) ζ = 1 := deriv_tr_mul ho.2.1
  have h2 := congrArg (starRingEnd ℂ) h1
  rw [map_mul, map_one] at h2
  rw [ovl_symm x (z k) ho]
  unfold dens
  rw [Complex.normSq_eq_conj_mul_self]
  linear_combination ((starRingEnd ℂ) (F (k, tr (z k) x ζ))
    * tf D (z k) x ((chartAt ℂ x).symm ζ) * deriv (tr (z k) x) ζ * w) * h2

/-- The linear form defined by `F` on a form supported in the disc at `x`. -/
theorem pairing_local (hR : Radii D R) (F : Fin n × ℂ → ℂ) {x : M} {k : Fin n}
    {η : M → ℂ → ℂ} (hη : IsForm D R η) {C : Set ℂ} (hC : C ⊆ disc R x)
    (hsupp : ∀ x', ∀ ζ ∈ disc R x', (chartAt ℂ x').symm ζ ∉ (chartAt ℂ x).symm '' C → η x' ζ = 0) :
    ∫ v in Qd R z k, (starRingEnd ℂ) (F (k, v)) * η (z k) v
      = ∫ ζ in Om R z x k, dens D R z F x k ζ * η x ζ := by
  have h1 : ∫ v in Qd R z k, (starRingEnd ℂ) (F (k, v)) * η (z k) v
      = ∫ v in tr (z k) x '' Om R z x k, (starRingEnd ℂ) (F (k, v)) * η (z k) v := by
    rw [image_Om hR]
    refine setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_closedBall
      inter_subset_left fun v hv => ?_
    have hvd : v ∈ disc R (z k) := Qd_disc hR k hv.1
    have : η (z k) v = 0 := by
      refine hsupp (z k) v hvd fun ⟨s, hs, e⟩ => hv.2 ⟨hv.1, ?_⟩
      show InDisc R x ((chartAt ℂ (z k)).symm v)
      rw [← e]
      exact disc_symm hR (hC hs)
    rw [this, mul_zero]
  have hinj : InjOn (tr (z k) x) (Om R z x k) :=
    (tr_injOn (z k) x).mono fun ζ h => (of_Om hR h).1.2.1
  rw [h1, integral_image_eq_integral_abs_det_fderiv_smul volume (Om_meas hR x k)
    (fun ζ h => (tr_fderiv (of_Om hR h).1.2.1).hasFDerivWithinAt) hinj]
  refine setIntegral_congr_fun (Om_meas hR x k) fun ζ hζ => ?_
  obtain ⟨ho, -⟩ := of_Om hR hζ
  have hm : tr (z k) x ζ ∈ ovl R (z k) x := by
    refine mem_ovl hR ho.2.2 ?_
    rw [ovl_symm x (z k) ho]; exact disc_symm hR hζ.1
  have hback : tr x (z k) (tr (z k) x ζ) = ζ := by
    show chartAt ℂ x ((chartAt ℂ (z k)).symm (tr (z k) x ζ)) = ζ
    rw [ovl_symm x (z k) ho]
    exact (chartAt ℂ x).right_inv (disc_target hR hζ.1)
  have hg := hη.2 (z k) x _ hm
  rw [hback] at hg
  rw [det_smul_one, abs_of_nonneg (Complex.normSq_nonneg _), Complex.real_smul, hg]
  exact jac_identity hR hζ F (η x ζ)

theorem dens_integrable (hR : Radii D R) {F : Fin n × ℂ → ℂ} (hF : Integrable F (mu R z))
    (x : M) (k : Fin n) {C : Set ℂ} (hC : C ⊆ disc R x) (hCc : IsCompact C) :
    IntegrableOn (dens D R z F x k) (C ∩ Om R z x k) := by
  set S := C ∩ Om R z x k with hS
  have hScl : S = C ∩ (chartAt ℂ x).symm ⁻¹' ((chartAt ℂ (z k)).symm '' Qd R z k) := by
    rw [hS]; unfold Om
    rw [← inter_assoc, inter_eq_left.2 hC]
  have hSc : IsCompact S := by
    have hK : IsClosed ((chartAt ℂ (z k)).symm '' Qd R z k) :=
      (isClosed_disc_image (Qd_target hR k)
        (show IsCompact (Qd R z k) from isCompact_closedBall _ _) subset_rfl).isClosed
    have h := ((chartAt ℂ x).continuousOn_symm.mono fun ζ h =>
      disc_target hR (hC h)).preimage_isClosed_of_isClosed hCc.isClosed hK
    rw [hScl]
    exact hCc.of_isClosed_subset h inter_subset_left
  have hSm : MeasurableSet S := hSc.isClosed.measurableSet
  have hdom : ∀ ζ ∈ S, ζ ∈ ovl R x (z k) := fun ζ h => (of_Om hR h.2).1
  have hτc : ContinuousOn (tr (z k) x) S := fun ζ h =>
    (tr_analytic (z k) x (hdom ζ h).2.1).continuousAt.continuousWithinAt
  have himg : IsCompact (tr (z k) x '' S) := hSc.image_of_continuousOn hτc
  have hsub : tr (z k) x '' S ⊆ Qd R z k := by
    rintro _ ⟨ζ, h, rfl⟩
    exact (of_Om hR h.2).2
  set W : ℂ → ℂ := fun v => tf D (z k) x ((chartAt ℂ (z k)).symm v)
    * (starRingEnd ℂ) (deriv (tr x (z k)) v) with hW
  have hWc : ContinuousOn W (tr (z k) x '' S) := by
    rintro _ ⟨ζ, h, rfl⟩
    have ho := hdom ζ h
    have hm : tr (z k) x ζ ∈ ovl R (z k) x := by
      refine mem_ovl hR ho.2.2 ?_
      rw [ovl_symm x (z k) ho]; exact disc_symm hR ho.1
    have h1 := (tf_analytic (D := D) hR hm).continuousAt
    have h2 := (analyticAt_deriv (tr_analytic x (z k) hm.2.1)).continuousAt
    exact (h1.mul (Complex.continuous_conj.continuousAt.comp h2)).continuousWithinAt
  have hFk : IntegrableOn (fun v => (starRingEnd ℂ) (F (k, v))) (tr (z k) x '' S) := by
    have h := (piece_integrable hF k).mono_set hsub
    exact (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp h
  have hG : IntegrableOn (fun v => W v * (starRingEnd ℂ) (F (k, v))) (tr (z k) x '' S) :=
    IntegrableOn.continuousOn_mul hWc hFk himg
  have h := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hSm
    (fun ζ h => (tr_fderiv (hdom ζ h).2.1).hasFDerivWithinAt)
    ((tr_injOn (z k) x).mono fun ζ h => (hdom ζ h).2.1) _).1 hG
  refine h.congr_fun (fun ζ hζ => ?_) hSm
  dsimp only
  rw [det_smul_one, abs_of_nonneg (Complex.normSq_nonneg _), Complex.real_smul]
  have h' := jac_identity (D := D) hR hζ.2 F 1
  rw [mul_one, mul_one] at h'
  rw [← h']
  simp only [hW]
  ring

theorem gg_integrable (hR : Radii D R) {F : Fin n × ℂ → ℂ} (hF : Integrable F (mu R z))
    (x : M) {C : Set ℂ} (hC : C ⊆ disc R x) (hCc : IsCompact C) :
    IntegrableOn (gg D R z F x) C := by
  have h : ∀ k, IntegrableOn ((Om R z x k).indicator (dens D R z F x k)) C := by
    intro k
    rw [IntegrableOn, integrable_indicator_iff (Om_meas hR x k), IntegrableOn,
      Measure.restrict_restrict (Om_meas hR x k), inter_comm]
    exact dens_integrable hR hF x k hC hCc
  have e : gg D R z F x = fun ζ => ∑ k, (Om R z x k).indicator (dens D R z F x k) ζ := rfl
  rw [e]
  exact integrable_finset_sum _ fun k _ => h k

/-- The linear form as an integral against the density. -/
theorem pairing_eq (hR : Radii D R) {F : Fin n × ℂ → ℂ} (hF : Integrable F (mu R z)) {x : M}
    {η : M → ℂ → ℂ} (hη : IsForm D R η) {C : Set ℂ} (hC : C ⊆ disc R x) (hCc : IsCompact C)
    (hsupp : ∀ x', ∀ ζ ∈ disc R x', (chartAt ℂ x').symm ζ ∉ (chartAt ℂ x).symm '' C → η x' ζ = 0) :
    ∑ k, ∫ v in Qd R z k, (starRingEnd ℂ) (F (k, v)) * η (z k) v
      = ∫ ζ in disc R x, gg D R z F x ζ * η x ζ := by
  have hzero : ∀ ζ ∈ disc R x, ζ ∉ C → η x ζ = 0 := by
    intro ζ hζ hn
    refine hsupp x ζ hζ fun ⟨s, hs, e⟩ => hn ?_
    have := (chartAt ℂ x).symm.injOn (disc_target hR (hC hs)) (disc_target hR hζ) e
    exact this ▸ hs
  have hi : ∀ k, IntegrableOn (fun ζ => (Om R z x k).indicator (dens D R z F x k) ζ * η x ζ)
      (disc R x) := by
    intro k
    have h1 : IntegrableOn ((Om R z x k).indicator (dens D R z F x k)) C := by
      rw [IntegrableOn, integrable_indicator_iff (Om_meas hR x k), IntegrableOn,
        Measure.restrict_restrict (Om_meas hR x k), inter_comm]
      exact dens_integrable hR hF x k hC hCc
    have h2 : IntegrableOn (fun ζ => η x ζ * (Om R z x k).indicator (dens D R z F x k) ζ) C :=
      IntegrableOn.continuousOn_mul ((hη.1 x).continuousOn.mono hC) h1 hCc
    have h3 : IntegrableOn (fun ζ => (Om R z x k).indicator (dens D R z F x k) ζ * η x ζ) C := by
      simp_rw [mul_comm] at h2 ⊢; exact h2
    refine h3.of_forall_diff_eq_zero isOpen_ball.measurableSet fun ζ hζ => ?_
    rw [hzero ζ hζ.1 hζ.2, mul_zero]
  have e : (fun ζ => gg D R z F x ζ * η x ζ)
      = fun ζ => ∑ k, (Om R z x k).indicator (dens D R z F x k) ζ * η x ζ := by
    funext ζ
    unfold gg
    rw [Finset.sum_mul]
  rw [e, integral_finset_sum _ fun k _ => hi k]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pairing_local hR F hη hC hsupp]
  have e2 : (fun ζ => (Om R z x k).indicator (dens D R z F x k) ζ * η x ζ)
      = (Om R z x k).indicator (fun ζ => dens D R z F x k ζ * η x ζ) := by
    funext ζ
    by_cases h : ζ ∈ Om R z x k
    · rw [indicator_of_mem h, indicator_of_mem h]
    · rw [indicator_of_not_mem h, indicator_of_not_mem h, zero_mul]
  rw [e2, setIntegral_indicator (Om_meas hR x k),
    inter_eq_right.2 (show Om R z x k ⊆ disc R x from inter_subset_left)]

/-- A density annihilating `∂̄` of all sections is holomorphic. -/
theorem gg_holomorphic (hR : Radii D R) {F : Fin n × ℂ → ℂ} (hF : Integrable F (mu R z))
    (hex : ∀ J, IsSec D R J →
      ∑ k, ∫ v in Qd R z k, (starRingEnd ℂ) (F (k, v)) * dbar (J (z k)) v = 0) (x : M) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (disc R x) ∧
      gg D R z F x =ᵐ[volume.restrict (disc R x)] G := by
  refine ImplicitAtlas.Full.DM.Impl.RiemannWeyl.weylHolomorphic (disc R x) isOpen_ball _ ?_ ?_
  · exact (locallyIntegrableOn_iff isOpen_ball.isLocallyClosed).2 fun C hC hCc =>
      gg_integrable hR hF x hC hCc
  intro φ hφ hφc hφs
  obtain ⟨b, ⟨-, hbR⟩, hb⟩ := exists_pos_lt_subset_ball (hR.pos x) (isClosed_tsupport φ) hφs
  have hbt : closedBall (chartAt ℂ x x) b ⊆ (chartAt ℂ x).target := sub_target hR x hbR.le
  have h0 : ∀ w : ℂ, b < ‖w - chartAt ℂ x x‖ → φ w = 0 := by
    intro w hw
    refine image_eq_zero_of_nmem_tsupport fun h => ?_
    have := mem_ball_iff_norm.1 (hb h)
    linarith
  set K : Set M := (chartAt ℂ x).symm '' tsupport φ with hK
  have htsub : tsupport φ ⊆ (chartAt ℂ x).target := fun w h => disc_target hR (hφs h)
  have hKc : IsClosed K :=
    (hφc.isCompact.image_of_continuousOn ((chartAt ℂ x).continuousOn_symm.mono htsub)).isClosed
  have hlft : ∀ u ∉ K, lft x φ u = 0 := by
    intro u hu
    unfold lft
    split_ifs with hs
    · refine image_eq_zero_of_nmem_tsupport fun h => hu ?_
      exact ⟨_, h, (chartAt ℂ x).left_inv hs⟩
    · rfl
  have halt : ∀ x' ζ, ζ ∈ (chartAt ℂ x').target → (chartAt ℂ x').symm ζ ∈ K ∨
      ∀ᶠ ξ in 𝓝 ζ, lft x φ ((chartAt ℂ x').symm ξ) = 0 := by
    intro x' ζ hζ
    by_cases h : (chartAt ℂ x').symm ζ ∈ K
    · exact Or.inl h
    right
    filter_upwards [((chartAt ℂ x').continuousAt_symm hζ).tendsto.eventually
      (hKc.isOpen_compl.mem_nhds h)] with v hv
    exact hlft _ hv
  set J : M → ℂ → ℂ := fun x' ζ => lft x φ ((chartAt ℂ x').symm ζ)
    * tf D x' x ((chartAt ℂ x').symm ζ) * 1 with hJ
  have hsec : IsSec D R J := by
    refine isSec_mul (D := D) (R := R) (j := x) (g := lft x φ) (h := fun _ => 1) (K := K) hR
      (lft_smooth hφ hbt h0) halt ?_
    rintro y ⟨s, hs, rfl⟩
    exact ⟨disc_symm hR (hφs hs), contDiffAt_const⟩
  have hform := isForm_dbar hR hsec
  have hsupp : ∀ x', ∀ ζ ∈ disc R x', (chartAt ℂ x').symm ζ ∉ (chartAt ℂ x).symm '' tsupport φ →
      dbar (J x') ζ = 0 := by
    intro x' ζ hζ hn
    refine dbar_of_zero ?_
    rcases halt x' ζ (disc_target hR hζ) with h | h
    · exact absurd h hn
    filter_upwards [h] with ξ hξ
    simp only [hJ, hξ, zero_mul]
  have h1 := pairing_eq (D := D) hR hF (x := x) (η := fun x' ζ => dbar (J x') ζ) hform hφs
    hφc.isCompact hsupp
  rw [hex J hsec] at h1
  have h2 : ∀ ζ ∈ disc R x, dbar (J x) ζ = dbar φ ζ := by
    intro ζ hζ
    refine dbar_congr ?_
    filter_upwards [(chartAt ℂ x).open_target.mem_nhds (disc_target hR hζ)] with ξ hξ
    have hs := (chartAt ℂ x).map_target hξ
    simp only [hJ, tf_self, mul_one, lft]
    rw [if_pos hs, (chartAt ℂ x).right_inv hξ]
  have h3 : ∫ ζ in disc R x, gg D R z F x ζ * dbar φ ζ = 0 := by
    rw [h1]
    exact setIntegral_congr_fun isOpen_ball.measurableSet fun ζ hζ => by
      show _ = _ * dbar (J x) ζ
      rw [h2 ζ hζ]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := disc R x)]
  · exact h3
  intro ζ hζ
  have : dbar φ ζ = 0 := by
    refine dbar_of_zero ?_
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds fun h => hζ (hφs h)] with v hv
    exact image_eq_zero_of_nmem_tsupport hv
  show gg D R z F x ζ * dbar φ ζ = 0
  rw [this, mul_zero]

theorem gg_glue (hR : Radii D R) (F : Fin n × ℂ → ℂ) {x x' : M} {ζ : ℂ} (h : ζ ∈ ovl R x x') :
    gg D R z F x ζ = deriv (tr x' x) ζ * tf D x' x ((chartAt ℂ x).symm ζ)
      * gg D R z F x' (tr x' x ζ) := by
  obtain ⟨hζ, hd⟩ := of_ovl h
  have hdx := disc_symm hR hζ
  have hy := ovl_symm x x' h
  unfold gg
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hmem : ζ ∈ Om R z x k ↔ tr x' x ζ ∈ Om R z x' k := by
    constructor
    · intro h1
      refine ⟨h.2.2, ?_⟩
      rw [mem_preimage, hy]; exact h1.2
    · intro h1
      refine ⟨hζ, ?_⟩
      rw [mem_preimage, ← hy]; exact h1.2
  by_cases h1 : ζ ∈ Om R z x k
  swap
  · rw [indicator_of_not_mem h1, indicator_of_not_mem (fun h => h1 (hmem.2 h)), mul_zero]
  rw [indicator_of_mem h1, indicator_of_mem (hmem.1 h1)]
  obtain ⟨ho, -⟩ := of_Om hR h1
  have hkd : InDisc R (z k) ((chartAt ℂ x).symm ζ) := (of_ovl ho).2
  have htr : tr (z k) x' (tr x' x ζ) = tr (z k) x ζ := by
    show chartAt ℂ (z k) ((chartAt ℂ x').symm (tr x' x ζ)) = _
    rw [hy]; rfl
  have hch := deriv_tr_chain (k := z k) (x := x) (x' := x') h.2.1 hkd.1
  unfold dens
  rw [htr, hy, hch, tf_cocycle hR hkd hd hdx]
  ring

end Correct

end SolveAux

/-! ## The Mittag-Leffler correction -/

open SolveAux in
theorem solve_correction (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    (D E : M → ℤ) (p : M) (hD : (Function.support D).Finite)
    (hp : E p = D p + 1) (hne : ∀ x, x ≠ p → E x = D x) (A : PoleChart D p)
    (horth : ∀ g ∈ diffSpace M 1 (fun x => -D x), A.pairing D E p g = 0) :
    ∃ u : M → ℂ, Correction D E p A u := by
  classical
  -- coordinate discs
  have hB : ∀ x, Nonempty (PoleChart D x) := exists_poleChart D hD
  obtain ⟨R, hRp, hR⟩ : ∃ R : M → ℝ, R p = 2 * A.r ∧ Radii D R := by
    refine ⟨fun x => if x = p then 2 * A.r else 2 * (Classical.choice (hB x)).r,
      if_pos rfl, ?_⟩
    have key : ∀ x, ∃ B : PoleChart D x,
        (if x = p then 2 * A.r else 2 * (Classical.choice (hB x)).r) = 2 * B.r := by
      intro x
      by_cases h : x = p
      · subst h; exact ⟨A, if_pos rfl⟩
      · exact ⟨Classical.choice (hB x), if_neg h⟩
    refine ⟨fun x => ?_, fun x => ?_, fun x y h hyx => ?_⟩
    · obtain ⟨B, e⟩ := key x
      rw [e]; exact mul_pos two_pos B.pos
    · obtain ⟨B, e⟩ := key x
      rw [e]; exact B.chart_sub
    · obtain ⟨B, e⟩ := key x
      have h2 : chartAt ℂ x y ∈ closedBall (chartAt ℂ x x) (2 * B.r) :=
        ball_subset_closedBall (e ▸ h.2)
      have h3 := B.avoids _ h2
      rw [(chartAt ℂ x).left_inv h.1] at h3
      exact h3 hyx
  -- finite cover
  obtain ⟨n, z, hcov⟩ : ∃ (n : ℕ) (z : Fin n → M), ∀ y, ∃ k, y ∈ (chartAt ℂ (z k)).source ∧
      ‖chartAt ℂ (z k) y - chartAt ℂ (z k) (z k)‖ < R (z k) / 8 := by
    set W : M → Set M := fun x => (chartAt ℂ x).source ∩
      chartAt ℂ x ⁻¹' ball (chartAt ℂ x x) (R x / 8) with hW
    have hWo : ∀ x, IsOpen (W x) := fun x => (chartAt ℂ x).isOpen_inter_preimage isOpen_ball
    have hWc : univ ⊆ ⋃ x, W x := fun x _ => mem_iUnion.2
      ⟨x, mem_chart_source ℂ x, mem_ball_self (by have := hR.pos x; linarith)⟩
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover W hWo hWc
    refine ⟨s.card, fun k => (s.equivFin.symm k : M), fun y => ?_⟩
    obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 (hs (mem_univ y))
    refine ⟨s.equivFin ⟨x, hx⟩, ?_⟩
    simp only [Equiv.symm_apply_apply]
    exact ⟨hy.1, mem_ball_iff_norm.1 hy.2⟩
  have hA := A.pos
  -- the form to be solved
  set c : M → ℂ := lft p (fun w => (beta A.r (Complex.normSq (w - chartAt ℂ p p)) : ℂ)) with hc
  set hfac : ℂ → ℂ := fun w => (w - chartAt ℂ p p)⁻¹ with hhfac
  set η : M → ℂ → ℂ := fun x ζ => dbar (fun v => c ((chartAt ℂ x).symm v)) ζ
    * tf D x p ((chartAt ℂ x).symm ζ) * hfac (chartAt ℂ p ((chartAt ℂ x).symm ζ)) with hη
  have hc0 : ∀ w : ℂ, A.r < ‖w - chartAt ℂ p p‖ →
      (beta A.r (Complex.normSq (w - chartAt ℂ p p)) : ℂ) = 0 := by
    intro w hw
    rw [beta_zero hA, Complex.ofReal_zero]
    rw [normSq_eq_sq]
    exact pow_le_pow_left₀ hA.le hw.le 2
  have hc1 : ∀ w : ℂ, ‖w - chartAt ℂ p p‖ ≤ A.r / 2 →
      (beta A.r (Complex.normSq (w - chartAt ℂ p p)) : ℂ) = 1 := by
    intro w hw
    rw [beta_one hA, Complex.ofReal_one]
    rw [normSq_eq_sq]
    have := pow_le_pow_left₀ (norm_nonneg _) hw 2
    linarith [show (A.r / 2) ^ 2 = A.r ^ 2 / 4 by ring]
  have hbt : closedBall (chartAt ℂ p p) A.r ⊆ (chartAt ℂ p).target :=
    (closedBall_subset_closedBall (by linarith)).trans A.chart_sub
  have hcs : ∀ x, ContDiffOn ℝ ∞ (fun ζ => c ((chartAt ℂ x).symm ζ)) (chartAt ℂ x).target :=
    fun x => lft_smooth (radial_smooth A.r _) hbt hc0 x
  set Ap : Set M := (chartAt ℂ p).symm '' (closedBall (chartAt ℂ p p) A.r
    \ ball (chartAt ℂ p p) (A.r / 2)) with hAp
  have hcalt : ∀ x ζ, ζ ∈ (chartAt ℂ x).target → (chartAt ℂ x).symm ζ ∈ Ap ∨
      ∀ᶠ ξ in 𝓝 ζ, dbar (fun v => c ((chartAt ℂ x).symm v)) ξ = 0 :=
    fun x ζ hζ => lft_alt (a := A.r / 2) hbt hc1 hc0 x hζ
  have hApK : ∀ y ∈ Ap, InDisc R p y ∧ ContDiffAt ℝ ∞ hfac (chartAt ℂ p y) := by
    rintro y ⟨s, ⟨hs1, hs2⟩, rfl⟩
    have ht := hbt hs1
    rw [mem_closedBall_iff_norm] at hs1
    rw [mem_ball_iff_norm, not_lt] at hs2
    have e := (chartAt ℂ p).right_inv ht
    refine ⟨⟨(chartAt ℂ p).map_target ht, ?_⟩, ?_⟩
    · rw [e, hRp, mem_ball_iff_norm]; linarith
    · rw [e]
      have h0 : s - chartAt ℂ p p ≠ 0 := by
        intro h; rw [h, norm_zero] at hs2; linarith
      exact (contDiffAt_inv ℝ h0).comp s (contDiffAt_id.sub contDiffAt_const)
  have hηf : IsForm D R η := isForm_dbar_mul (D := D) (R := R) (j := p) (g := c) (h := hfac)
    (K := Ap) hR hcs hcalt hApK
  -- the obstructions
  obtain ⟨N, hN, F, hsolve⟩ := solve_of_orth (z := z) hR hcov
  have hmem : ∀ J, IsSec D R J → Memℒp (Phi R z (fun x ζ => dbar (J x) ζ)) 2 (mu R z) :=
    fun J hJ => Phi_memℒp hR (isForm_dbar hR hJ)
  let secs : Submodule ℂ (M → ℂ → ℂ) :=
    { carrier := {J | IsSec D R J}
      zero_mem' := ⟨fun _ => contDiffOn_const, fun _ _ _ _ => by simp⟩
      add_mem' := fun {J J'} hJ hJ' =>
        ⟨fun x => (hJ.1 x).add (hJ'.1 x), fun x x' ζ h => by
          show J x ζ + J' x ζ = _
          rw [hJ.2 x x' ζ h, hJ'.2 x x' ζ h]
          exact (mul_add _ _ _).symm⟩
      smul_mem' := fun a J hJ =>
        ⟨fun x => (hJ.1 x).const_smul a, fun x x' ζ h => by
          show a * J x ζ = _
          rw [hJ.2 x x' ζ h]
          show a * (_ * J x' _) = _ * (a * J x' _)
          ring⟩ }
  have hdiff : ∀ J ∈ secs, ∀ k, ∀ v ∈ Qd R z k, DifferentiableAt ℝ (J (z k)) v :=
    fun J hJ k v hv => diffAt_of_disc isOpen_ball (hJ.1 (z k)) (Qd_disc hR k hv)
  let ex : secs →ₗ[ℂ] Lp ℂ 2 (mu R z) :=
    { toFun := fun J => (hmem J.1 J.2).toLp _
      map_add' := fun J J' => by
        rw [← Memℒp.toLp_add (hmem J.1 J.2) (hmem J'.1 J'.2)]
        refine Memℒp.toLp_congr (hmem (J + J').1 (J + J').2)
          ((hmem J.1 J.2).add (hmem J'.1 J'.2)) (Eventually.of_forall fun q => ?_)
        rw [Pi.add_apply]
        unfold Phi
        by_cases hq : q.2 ∈ Qd R z q.1
        swap
        · simp only [indicator_of_not_mem hq, add_zero]
        rw [indicator_of_mem hq, indicator_of_mem hq, indicator_of_mem hq]
        have h1 := hdiff J.1 J.2 q.1 q.2 hq
        have h2 := hdiff J'.1 J'.2 q.1 q.2 hq
        show dbar (fun v => J.1 (z q.1) v + J'.1 (z q.1) v) q.2 = _
        unfold dbar
        rw [fderiv_add h1 h2]
        simp only [ContinuousLinearMap.add_apply]
        ring
      map_smul' := fun a J => by
        rw [RingHom.id_apply, ← Memℒp.toLp_const_smul a (hmem J.1 J.2)]
        refine Memℒp.toLp_congr (hmem (a • J).1 (a • J).2)
          ((hmem J.1 J.2).const_smul a) (Eventually.of_forall fun q => ?_)
        rw [Pi.smul_apply, smul_eq_mul]
        unfold Phi
        by_cases hq : q.2 ∈ Qd R z q.1
        swap
        · simp only [indicator_of_not_mem hq, mul_zero]
        rw [indicator_of_mem hq, indicator_of_mem hq]
        have h1 := hdiff J.1 J.2 q.1 q.2 hq
        show dbar (fun v => a * J.1 (z q.1) v) q.2 = _
        unfold dbar
        rw [fderiv_const_mul h1]
        simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
        ring }
  set b : Lp ℂ 2 (mu R z) := (Phi_memℒp hR hηf).toLp _ with hb
  have hbae : b =ᵐ[mu R z] Phi R z η := (Phi_memℒp hR hηf).coeFn_toLp
  let Λ : Lp ℂ 2 (mu R z) →ₗ[ℂ] (N → ℂ) :=
    LinearMap.pi fun m => (innerSL ℂ (F m) : Lp ℂ 2 (mu R z) →ₗ[ℂ] ℂ)
  have hΛ : ∀ f m, Λ f m = ⟪F m, f⟫_ℂ := fun _ _ => rfl
  have hrange : Λ b ∈ LinearMap.range (Λ.comp ex) := by
    by_contra hnot
    obtain ⟨μ, hμ, hμ0⟩ := Submodule.exists_dual_map_eq_bot_of_nmem hnot inferInstance
    set cm : N → ℂ := fun m => μ (Pi.single m 1) with hcm
    have hμe : ∀ v : N → ℂ, μ v = ∑ m, v m * cm m := by
      intro v
      conv_lhs => rw [pi_eq_sum_univ v]
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [LinearMap.map_smul, smul_eq_mul]
      have e : (fun j => if m = j then (1:ℂ) else 0) = Pi.single m 1 := by
        funext j
        by_cases h : m = j
        · subst h; simp
        · rw [if_neg h, Pi.single_eq_of_ne (Ne.symm h)]
      rw [e]
    obtain ⟨Fs, hFs⟩ : ∃ Fs : Lp ℂ 2 (mu R z), ∀ f, ⟪Fs, f⟫_ℂ = μ (Λ f) := by
      refine ⟨∑ m, (starRingEnd ℂ) (cm m) • F m, fun f => ?_⟩
      rw [sum_inner, hμe]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [inner_smul_left, Complex.conj_conj, hΛ, mul_comm]
    obtain ⟨Fr, hFr⟩ : ∃ Fr : Fin n × ℂ → ℂ, Fr = ⇑Fs := ⟨_, rfl⟩
    have hFi : Integrable Fr (mu R z) := by rw [hFr]; exact (Lp.memℒp Fs).integrable (by norm_num)
    have hpair : ∀ (θ : M → ℂ → ℂ), IsForm D R θ → ∀ ψ : Lp ℂ 2 (mu R z),
        ψ =ᵐ[mu R z] Phi R z θ →
        ⟪Fs, ψ⟫_ℂ = ∑ k, ∫ v in Qd R z k, (starRingEnd ℂ) (Fr (k, v)) * θ (z k) v := by
      intro θ hθ ψ hψ
      have h1 : ⟪Fs, ψ⟫_ℂ = ∫ q, (starRingEnd ℂ) (Fr q) * Phi R z θ q ∂(mu R z) := by
        rw [L2.inner_def, hFr]
        refine integral_congr_ae ?_
        filter_upwards [hψ] with q hq
        rw [hq, RCLike.inner_apply]
      have h2 : Integrable (fun q => (starRingEnd ℂ) (Fr q) * Phi R z θ q) (mu R z) := by
        have h3 : Integrable (fun q => ⟪Fs q, ψ q⟫_ℂ) (mu R z) := L2.integrable_inner Fs ψ
        refine h3.congr ?_
        filter_upwards [hψ] with q hq
        rw [hq, RCLike.inner_apply, hFr]
      rw [h1, int_mu h2]
      refine Finset.sum_congr rfl fun k _ => ?_
      refine setIntegral_congr_fun measurableSet_closedBall fun v hv => ?_
      show _ * Phi R z θ (k, v) = _
      have e : Phi R z θ (k, v) = θ (z k) v := indicator_of_mem hv _
      rw [e]
    have hex : ∀ J, IsSec D R J →
        ∑ k, ∫ v in Qd R z k, (starRingEnd ℂ) (Fr (k, v)) * dbar (J (z k)) v = 0 := by
      intro J hJ
      have h1 := hpair (fun x ζ => dbar (J x) ζ) (isForm_dbar hR hJ) (ex ⟨J, hJ⟩)
        (hmem J hJ).coeFn_toLp
      rw [← h1, hFs]
      have h3 : μ (Λ (ex ⟨J, hJ⟩)) ∈ (LinearMap.range (Λ.comp ex)).map μ :=
        Submodule.mem_map_of_mem ⟨⟨J, hJ⟩, rfl⟩
      rw [hμ0] at h3
      exact (Submodule.mem_bot ℂ).1 h3
    -- holomorphic representatives
    have hG := gg_holomorphic (D := D) hR hFi hex
    choose G hGd hGae using hG
    have hglue : ∀ x x' : M, ∀ ζ ∈ ovl R x x', G x ζ = deriv (tr x' x) ζ
        * tf D x' x ((chartAt ℂ x).symm ζ) * G x' (tr x' x ζ) := by
      intro x x'
      have hW := isOpen_ovl (R := R) x x'
      have hGx' : ContinuousOn (G x') (disc R x') := (hGd x').continuousOn
      have hcont : ContinuousOn (fun ζ => deriv (tr x' x) ζ * tf D x' x ((chartAt ℂ x).symm ζ)
          * G x' (tr x' x ζ)) (ovl R x x') := by
        intro ζ hζ
        obtain ⟨hζx, hd⟩ := of_ovl hζ
        have h1 : ContinuousAt (deriv (tr x' x)) ζ :=
          (analyticAt_deriv (tr_analytic x' x hζ.2.1)).continuousAt
        have h2 : ContinuousAt (fun ξ => tf D x' x ((chartAt ℂ x).symm ξ)) ζ := by
          have hm : tr x' x ζ ∈ ovl R x' x := by
            refine mem_ovl hR hζ.2.2 ?_
            rw [ovl_symm x x' hζ]; exact disc_symm hR hζx
          have h3 := (tf_analytic (D := D) hR hm).continuousAt.comp
            (tr_analytic x' x hζ.2.1).continuousAt
          refine h3.congr ?_
          filter_upwards [hW.mem_nhds hζ] with ξ hξ
          show tf D x' x ((chartAt ℂ x').symm (tr x' x ξ)) = _
          rw [ovl_symm x x' hξ]
        have h4 : ContinuousAt (fun ξ => G x' (tr x' x ξ)) ζ :=
          (hGx'.continuousAt (isOpen_ball.mem_nhds hζ.2.2)).comp
            (tr_analytic x' x hζ.2.1).continuousAt
        exact ((h1.mul h2).mul h4).continuousWithinAt
      have hnull : ∀ᵐ ζ ∂(volume.restrict (ovl R x x')),
          gg D R z Fr x' (tr x' x ζ) = G x' (tr x' x ζ) := by
        set Nb : Set ℂ := {w | w ∈ disc R x' ∧ gg D R z Fr x' w ≠ G x' w} with hNb
        have hNb0 : volume Nb = 0 := by
          have h1 := (ae_restrict_iff' isOpen_ball.measurableSet).1 (hGae x')
          rw [ae_iff] at h1
          refine measure_mono_null (fun w hw => ?_) h1
          show ¬ (w ∈ disc R x' → gg D R z Fr x' w = G x' w)
          exact fun h => hw.2 (h hw.1)
        have himg : volume (tr x x' '' (Nb ∩ ovl R x' x)) = 0 :=
          addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
            (fun w hw => ((tr_analytic x x' hw.2.2.1).differentiableAt.restrictScalars
              ℝ).differentiableWithinAt)
            (measure_mono_null inter_subset_left hNb0)
        rw [ae_restrict_iff' hW.measurableSet, ae_iff]
        refine measure_mono_null (fun ζ hζ => ?_) himg
        have hζ' : ¬ (ζ ∈ ovl R x x' → gg D R z Fr x' (tr x' x ζ) = G x' (tr x' x ζ)) := hζ
        rw [Classical.not_imp] at hζ'
        obtain ⟨ho, hn⟩ := hζ'
        obtain ⟨hζx, hd⟩ := of_ovl ho
        have hm : tr x' x ζ ∈ ovl R x' x := by
          refine mem_ovl hR ho.2.2 ?_
          rw [ovl_symm x x' ho]; exact disc_symm hR hζx
        refine ⟨tr x' x ζ, ⟨⟨ho.2.2, hn⟩, hm⟩, ?_⟩
        show chartAt ℂ x ((chartAt ℂ x').symm (tr x' x ζ)) = ζ
        rw [ovl_symm x x' ho]
        exact (chartAt ℂ x).right_inv (disc_target hR hζx)
      have hae : G x =ᵐ[volume.restrict (ovl R x x')] fun ζ => deriv (tr x' x) ζ
          * tf D x' x ((chartAt ℂ x).symm ζ) * G x' (tr x' x ζ) := by
        have h1 : ∀ᵐ ζ ∂(volume.restrict (ovl R x x')), gg D R z Fr x ζ = G x ζ :=
          ae_restrict_of_ae_restrict_of_subset
            (show ovl R x x' ⊆ disc R x from inter_subset_left) (hGae x)
        filter_upwards [h1, hnull, ae_restrict_mem hW.measurableSet] with ζ a b hζ
        rw [← a, ← b]
        exact gg_glue hR Fr hζ
      exact Measure.eqOn_open_of_ae_eq hae hW
        ((hGd x).continuousOn.mono inter_subset_left) hcont
    set gl : M → ℂ := fun y => G y (chartAt ℂ y y) * (0:ℂ) ^ (D y) with hgl
    have hident : ∀ x, ∀ ζ ∈ disc R x, gl ((chartAt ℂ x).symm ζ) * chartFactor M x ζ
        = (ζ - chartAt ℂ x x) ^ (D x) * G x ζ := by
      intro x ζ hζ
      have ht := disc_target hR hζ
      have hinv := (chartAt ℂ x).right_inv ht
      have hdy := disc_symm hR hζ
      by_cases hyx : (chartAt ℂ x).symm ζ = x
      · have hζc : ζ = chartAt ℂ x x := by rw [← hinv, hyx]
        rw [hyx, hζc, chartFactor_center, mul_one, sub_self]
        simp only [hgl]
        ring
      have hDy : D ((chartAt ℂ x).symm ζ) = 0 := hR.avoid x _ hdy hyx
      obtain ⟨y, hy⟩ : ∃ y, y = (chartAt ℂ x).symm ζ := ⟨_, rfl⟩
      rw [← hy] at hyx hDy hdy ⊢
      have hsy : (chartAt ℂ y).symm (chartAt ℂ y y) = y :=
        (chartAt ℂ y).left_inv (mem_chart_source ℂ y)
      have htr : tr x y (chartAt ℂ y y) = ζ := by
        show chartAt ℂ x ((chartAt ℂ y).symm (chartAt ℂ y y)) = ζ
        rw [hsy, hy, hinv]
      have hm : chartAt ℂ y y ∈ ovl R y x :=
        mem_ovl hR (center_disc hR y) (by rw [hsy]; exact hdy)
      have h1 := hglue y x _ hm
      rw [htr, hsy] at h1
      have htf : tf D x y y = (ζ - chartAt ℂ x x) ^ (D x) := by
        unfold tf
        rw [if_neg (Ne.symm hyx)]
        have h2 : fr D y y = 1 := by unfold fr; rw [hDy, neg_zero, zpow_zero]
        have h3 : chartAt ℂ x y = ζ := by rw [hy, hinv]
        rw [h2]
        unfold fr
        rw [h3, one_div, zpow_neg, inv_inv]
      have hcf : chartFactor M x ζ = deriv (tr y x) ζ := by
        unfold chartFactor
        rw [← hy]
        rfl
      have hζd : ζ ∈ dom y x := ⟨ht, by rw [mem_preimage, ← hy]; exact mem_chart_source ℂ y⟩
      have hmul := deriv_tr_mul (x := x) (x' := y) hζd
      have hback : tr y x ζ = chartAt ℂ y y := by
        show chartAt ℂ y ((chartAt ℂ x).symm ζ) = _
        rw [← hy]
      rw [hback] at hmul
      have hg : gl y = G y (chartAt ℂ y y) := by
        simp only [hgl]
        rw [hDy, zpow_zero, mul_one]
      rw [hg, h1, htf, hcf]
      linear_combination ((ζ - chartAt ℂ x x) ^ (D x) * G x ζ) * hmul
    have hgl_mem : gl ∈ diffSpace M 1 (fun x => -D x) := by
      intro x
      refine ⟨G x, (hGd x).analyticAt (isOpen_ball.mem_nhds (center_disc hR x)), ?_⟩
      filter_upwards [isOpen_ball.mem_nhds (show chartAt ℂ x x ∈ ball _ _ from center_disc hR x)]
        with ζ hζ
      rw [pow_one, neg_neg]
      exact hident x ζ hζ
    have hpairing := horth gl hgl_mem
    -- the pairing is the linear form evaluated on `η`
    have hηp : ⟪Fs, b⟫_ℂ = ∫ ζ in disc R p, gg D R z Fr p ζ * η p ζ := by
      rw [hpair η hηf b hbae]
      have hC : closedBall (chartAt ℂ p p) A.r ⊆ disc R p := by
        unfold disc; rw [hRp]; exact closedBall_subset_ball (by linarith)
      refine pairing_eq (D := D) hR hFi hηf hC (isCompact_closedBall _ _) fun x' ζ hζ hn => ?_
      have h1 : dbar (fun v => c ((chartAt ℂ x').symm v)) ζ = 0 := by
        have h2 := lft_ev_zero (x := x') hbt hc0 (disc_target hR hζ) hn
        exact dbar_of_zero h2
      simp only [hη, h1, zero_mul]
    have hfinal : A.pairing D E p gl = ⟪Fs, b⟫_ℂ := by
      rw [hηp]
      unfold PoleChart.pairing
      have hrad : ∀ ζ, ζ ∉ disc R p → dbar (A.radial D p) ζ = 0 := by
        intro ζ hζ
        refine dbar_of_zero ?_
        have hn : ζ ∉ closedBall (chartAt ℂ p p) A.r := fun h => hζ (by
          unfold disc; rw [hRp]; exact closedBall_subset_ball (by linarith) h)
        filter_upwards [isClosed_ball.isOpen_compl.mem_nhds hn] with v hv
        rw [mem_compl_iff, mem_closedBall_iff_norm, not_le] at hv
        exact hc0 v hv
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := disc R p)
        (fun ζ hζ => by rw [hrad ζ hζ, zero_mul])]
      refine integral_congr_ae ?_
      filter_upwards [hGae p, ae_restrict_mem (show MeasurableSet (disc R p) from
        isOpen_ball.measurableSet)] with ζ hg hζ
      have ht := disc_target hR hζ
      have hinv := (chartAt ℂ p).right_inv ht
      have hdb : dbar (fun v => c ((chartAt ℂ p).symm v)) ζ = dbar (A.radial D p) ζ := by
        refine dbar_congr ?_
        filter_upwards [(chartAt ℂ p).open_target.mem_nhds ht] with v hv
        show c ((chartAt ℂ p).symm v) = _
        simp only [hc, lft]
        rw [if_pos ((chartAt ℂ p).map_target hv), (chartAt ℂ p).right_inv hv]
        rfl
      have hηv : η p ζ = dbar (A.radial D p) ζ * (ζ - chartAt ℂ p p)⁻¹ := by
        simp only [hη, hhfac, tf_self, mul_one, hinv, hdb]
      rw [hident p ζ hζ, hg, hηv]
      by_cases h0 : ζ - chartAt ℂ p p = 0
      · have h1 : dbar (A.radial D p) ζ = 0 := by
          have hζc : ζ = chartAt ℂ p p := sub_eq_zero.1 h0
          have : A.radial D p =ᶠ[𝓝 ζ] fun _ => 1 := by
            filter_upwards [isOpen_ball.mem_nhds (show ζ ∈ ball (chartAt ℂ p p) (A.r / 2) by
              rw [hζc]; exact mem_ball_self (by linarith))] with v hv
            exact hc1 v (le_of_lt (mem_ball_iff_norm.1 hv))
          rw [dbar_congr this]
          simp [dbar]
        rw [h1]; simp
      have hpow : (ζ - chartAt ℂ p p) ^ (-E p) * (ζ - chartAt ℂ p p) ^ (D p)
          = (ζ - chartAt ℂ p p)⁻¹ := by
        rw [← zpow_add₀ h0, hp, ← zpow_neg_one]
        congr 1
        ring
      linear_combination (dbar (A.radial D p) ζ * G p ζ) * hpow
    have h0 : μ (Λ b) = 0 := by rw [← hFs, ← hfinal]; exact hpairing
    exact hμ h0
  obtain ⟨J0, hJ0⟩ := hrange
  set η' : M → ℂ → ℂ := fun x ζ => η x ζ - dbar (J0.1 x) ζ with hη'
  have hη'f : IsForm D R η' := hηf.sub (isForm_dbar hR J0.2)
  have hψ : (b - ex J0 : Lp ℂ 2 (mu R z)) =ᵐ[mu R z] Phi R z η' := by
    filter_upwards [Lp.coeFn_sub b (ex J0), hbae, (hmem J0.1 J0.2).coeFn_toLp] with q h1 h2 h3
    have h3' : (ex J0 : Fin n × ℂ → ℂ) q = Phi R z (fun x ζ => dbar (J0.1 x) ζ) q := h3
    rw [h1, Pi.sub_apply, h2, h3']
    unfold Phi
    by_cases hq : q.2 ∈ Qd R z q.1
    · rw [indicator_of_mem hq, indicator_of_mem hq, indicator_of_mem hq]
    · rw [indicator_of_not_mem hq, indicator_of_not_mem hq, indicator_of_not_mem hq, sub_zero]
  obtain ⟨J1, hJ1, hJ1e⟩ := hsolve η' hη'f (b - ex J0) hψ fun m => by
    have h1 := congrFun hJ0 m
    rw [LinearMap.comp_apply, hΛ, hΛ] at h1
    rw [inner_sub_right, h1, sub_self]
  -- the solution
  set J : M → ℂ → ℂ := fun x ζ => J1 x ζ + J0.1 x ζ with hJdef
  have hJ : IsSec D R J := secs.add_mem hJ1 J0.2
  have hJd : ∀ x, ∀ ζ ∈ disc R x, dbar (J x) ζ = η x ζ := by
    intro x ζ hζ
    have h1 := diffAt_of_disc isOpen_ball (hJ1.1 x) hζ
    have h2 := diffAt_of_disc isOpen_ball (J0.2.1 x) hζ
    have e : dbar (J x) ζ = dbar (J1 x) ζ + dbar (J0.1 x) ζ := by
      show dbar (fun v => J1 x v + J0.1 x v) ζ = _
      unfold dbar
      rw [fderiv_add h1 h2]
      simp only [ContinuousLinearMap.add_apply]
      ring
    rw [e, hJ1e x ζ hζ]
    simp only [hη']
    ring
  set u : M → ℂ := fun y => fr D y y * J y (chartAt ℂ y y) with hu
  have husm : ∀ x, SmoothCoeff D u x (J x) := by
    intro x
    refine ⟨(hJ.1 x).contDiffAt (isOpen_ball.mem_nhds (center_disc hR x)), ?_⟩
    filter_upwards [isOpen_ball.mem_nhds (show chartAt ℂ x x ∈ ball _ _ from center_disc hR x)]
      with ζ hζ
    have ht := disc_target hR hζ
    have hinv := (chartAt ℂ x).right_inv ht
    have hdy := disc_symm hR hζ
    by_cases hyx : (chartAt ℂ x).symm ζ = x
    · have hζc : ζ = chartAt ℂ x x := by rw [← hinv, hyx]
      rw [hyx, hζc]
      rfl
    have hDy : D ((chartAt ℂ x).symm ζ) = 0 := hR.avoid x _ hdy hyx
    obtain ⟨y, hy⟩ : ∃ y, y = (chartAt ℂ x).symm ζ := ⟨_, rfl⟩
    rw [← hy] at hyx hDy hdy ⊢
    have hsy : (chartAt ℂ y).symm (chartAt ℂ y y) = y :=
      (chartAt ℂ y).left_inv (mem_chart_source ℂ y)
    have htr : tr x y (chartAt ℂ y y) = ζ := by
      show chartAt ℂ x ((chartAt ℂ y).symm (chartAt ℂ y y)) = ζ
      rw [hsy, hy, hinv]
    have hm : chartAt ℂ y y ∈ ovl R y x :=
      mem_ovl hR (center_disc hR y) (by rw [hsy]; exact hdy)
    have h1 := hJ.2 y x _ hm
    rw [htr, hsy] at h1
    have h2 : fr D y y = 1 := by unfold fr; rw [hDy, neg_zero, zpow_zero]
    have h3 : tf D y x y = (ζ - chartAt ℂ x x) ^ (-D x) := by
      unfold tf
      rw [if_neg hyx, h2, div_one]
      unfold fr
      rw [show chartAt ℂ x y = ζ by rw [hy, hinv]]
    show fr D y y * J y (chartAt ℂ y y) = _
    rw [h2, one_mul, h1, h3]
  -- assembly
  refine ⟨u, fun x => ?_⟩
  have hevd : ∀ᶠ ζ in 𝓝 (chartAt ℂ x x), ζ ∈ disc R x :=
    isOpen_ball.mem_nhds (center_disc hR x)
  by_cases hxp : x = p
  · subst x
    refine ⟨A.radial D p, J p, (raw_center D E p A).1, husm p, ?_⟩
    have hnear : ∀ᶠ ζ in 𝓝 (chartAt ℂ p p), ζ ∈ ball (chartAt ℂ p p) (A.r / 2) :=
      isOpen_ball.mem_nhds (mem_ball_self (by linarith))
    filter_upwards [hevd, hnear] with ζ hζ hn
    have hrad : A.radial D p =ᶠ[𝓝 ζ] fun _ => 1 := by
      filter_upwards [isOpen_ball.mem_nhds hn] with v hv
      exact hc1 v (le_of_lt (mem_ball_iff_norm.1 hv))
    have h1 : dbar (A.radial D p) ζ = 0 := by
      rw [dbar_congr hrad]; simp [dbar]
    have ht := disc_target hR hζ
    have h2 : η p ζ = 0 := by
      have h3 : dbar (fun v => c ((chartAt ℂ p).symm v)) ζ = 0 := by
        have h4 : (fun v => c ((chartAt ℂ p).symm v)) =ᶠ[𝓝 ζ] fun _ => 1 := by
          filter_upwards [isOpen_ball.mem_nhds hn, (chartAt ℂ p).open_target.mem_nhds ht]
            with v hv hvt
          simp only [hc, lft]
          rw [if_pos ((chartAt ℂ p).map_target hvt), (chartAt ℂ p).right_inv hvt]
          exact hc1 v (le_of_lt (mem_ball_iff_norm.1 hv))
        rw [dbar_congr h4]; simp [dbar]
      simp only [hη, h3, zero_mul]
    have hlift : liftCoeff p p (J p) = fun w => (w - chartAt ℂ p p) * J p w := by
      unfold liftCoeff; rw [if_pos rfl]
    have hJp : DifferentiableAt ℝ (J p) ζ := diffAt_of_disc isOpen_ball (hJ.1 p) hζ
    have hlin : DifferentiableAt ℂ (fun w => w - chartAt ℂ p p) ζ :=
      differentiableAt_id.sub_const _
    rw [h1, hlift, dbar_mul (hlin.restrictScalars ℝ) hJp, dbar_holo hlin, zero_mul, zero_add,
      hJd p ζ hζ, h2, mul_zero]
  · obtain ⟨H, hH⟩ := raw_smooth D E p hne A x
    refine ⟨H, J x, hH, husm x, ?_⟩
    have hlift : liftCoeff p x (J x) = J x := by unfold liftCoeff; rw [if_neg hxp]
    rw [hlift]
    have hEx : E x = D x := hne x hxp
    have hct : ∀ᶠ ζ in 𝓝 (chartAt ℂ x x), ζ ∈ (chartAt ℂ x).target :=
      (chartAt ℂ x).open_target.mem_nhds (mem_chart_target ℂ x)
    have hsx : (chartAt ℂ x).symm (chartAt ℂ x x) = x :=
      (chartAt ℂ x).left_inv (mem_chart_source ℂ x)
    have key : ∀ᶠ ζ in 𝓝 (chartAt ℂ x x), dbar H ζ = η x ζ := by
      by_cases hxK : x ∈ (chartAt ℂ p).symm '' closedBall (chartAt ℂ p p) A.r
      · obtain ⟨s, hs, e⟩ := hxK
        have hsrc : x ∈ (chartAt ℂ p).source := e ▸ (chartAt ℂ p).map_target (hbt hs)
        have hDx : D x = 0 := by
          have h := A.avoids s (closedBall_subset_closedBall (by linarith) hs)
          rw [e] at h
          exact h hxp
        have hdom : chartAt ℂ x x ∈ dom p x :=
          ⟨mem_chart_target ℂ x, by rw [mem_preimage, hsx]; exact hsrc⟩
        have hτ0 : tr p x (chartAt ℂ x x) - chartAt ℂ p p ≠ 0 := by
          refine sub_ne_zero.2 fun h => hxp ?_
          have h' : chartAt ℂ p x = chartAt ℂ p p := by
            unfold tr at h; rwa [hsx] at h
          exact (chartAt ℂ p).injOn hsrc (mem_chart_source ℂ p) h'
        have hτne : ∀ᶠ ζ in 𝓝 (chartAt ℂ x x), tr p x ζ - chartAt ℂ p p ≠ 0 :=
          ((tr_analytic p x hdom).continuousAt.sub continuousAt_const).eventually_ne hτ0
        have hdm : ∀ᶠ ζ in 𝓝 (chartAt ℂ x x), ζ ∈ dom p x := (isOpen_dom p x).mem_nhds hdom
        have hHe : H =ᶠ[𝓝 (chartAt ℂ x x)] fun ζ => c ((chartAt ℂ x).symm ζ)
            * (tr p x ζ - chartAt ℂ p p) ^ (-E p) := by
          filter_upwards [hH.2, hdm] with ζ h1 h2
          have h3 : (chartAt ℂ x).symm ζ ∈ (chartAt ℂ p).source := h2.2
          rw [hEx, hDx, neg_zero, zpow_zero, one_mul] at h1
          rw [← h1]
          unfold PoleChart.raw bump
          simp only [hc, lft, tr]
          rw [if_pos h3, if_pos h3]
        filter_upwards [hHe.eventually_nhds, hdm, hτne, hevd] with ζ h1 h2 h3 h4
        have ht := h2.1
        have hχ : DifferentiableAt ℝ (fun v => c ((chartAt ℂ x).symm v)) ζ :=
          ((hcs x).contDiffAt ((chartAt ℂ x).open_target.mem_nhds ht)).differentiableAt
            (by exact_mod_cast le_top)
        have hpow : DifferentiableAt ℂ (fun w => (tr p x w - chartAt ℂ p p) ^ (-E p)) ζ :=
          ((analyticAt_zpow' ((tr_analytic p x h2).sub analyticAt_const)
            (zpow_ne_zero _ h3))).differentiableAt
        rw [dbar_congr h1, dbar_mul hχ (hpow.restrictScalars ℝ), dbar_holo hpow, mul_zero,
          add_zero]
        have htf : tf D x p ((chartAt ℂ x).symm ζ)
            = (tr p x ζ - chartAt ℂ p p) ^ (-D p) := by
          unfold tf
          rw [if_neg hxp]
          unfold fr tr
          rw [hDx, neg_zero, zpow_zero, div_one]
        have hfv : hfac (chartAt ℂ p ((chartAt ℂ x).symm ζ)) = (tr p x ζ - chartAt ℂ p p)⁻¹ := rfl
        have hsplit : (tr p x ζ - chartAt ℂ p p) ^ (-E p)
            = (tr p x ζ - chartAt ℂ p p) ^ (-D p) * (tr p x ζ - chartAt ℂ p p)⁻¹ := by
          rw [← zpow_neg_one, ← zpow_add₀ h3, hp]
          congr 1
          ring
        simp only [hη]
        rw [htf, hfv, hsplit]
        ring
      · have hn : (chartAt ℂ x).symm (chartAt ℂ x x)
            ∉ (chartAt ℂ p).symm '' closedBall (chartAt ℂ p p) A.r := by rw [hsx]; exact hxK
        have hc_ev := lft_ev_zero (x := x) hbt hc0 (mem_chart_target ℂ x) hn
        have hraw : ∀ᶠ ζ in 𝓝 (chartAt ℂ x x),
            (ζ - chartAt ℂ x x) ^ (-E x) * H ζ = 0 := by
          filter_upwards [hH.2, hc_ev, hct] with ζ h1 h2 h3
          rw [← h1]
          have h4 : (bump p A.r ((chartAt ℂ x).symm ζ) : ℂ)
              = c ((chartAt ℂ x).symm ζ) := by
            unfold bump
            simp only [hc, lft]
            split_ifs
            · rfl
            · exact Complex.ofReal_zero
          unfold PoleChart.raw
          rw [h4]
          have h2' : c ((chartAt ℂ x).symm ζ) = 0 := h2
          rw [h2', zero_mul]
        have hpunct : ∀ᶠ ζ in 𝓝[≠] (chartAt ℂ x x), H ζ = 0 := by
          filter_upwards [nhdsWithin_le_nhds hraw, self_mem_nhdsWithin] with ζ h1 h2
          exact (mul_eq_zero.1 h1).resolve_left (zpow_ne_zero _ (sub_ne_zero.2 h2))
        have hHc : H (chartAt ℂ x x) = 0 := by
          have h1 : Tendsto H (𝓝[≠] (chartAt ℂ x x)) (𝓝 (H (chartAt ℂ x x))) :=
            hH.1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          have h2 : Tendsto H (𝓝[≠] (chartAt ℂ x x)) (𝓝 0) :=
            tendsto_const_nhds.congr' (hpunct.mono fun _ h => h.symm)
          exact tendsto_nhds_unique h1 h2
        have hH0 : H =ᶠ[𝓝 (chartAt ℂ x x)] fun _ => 0 := by
          filter_upwards [eventually_nhdsWithin_iff.1 hpunct] with ζ h1
          by_cases h : ζ = chartAt ℂ x x
          · rw [h, hHc]
          · exact h1 h
        filter_upwards [hH0.eventually_nhds, hc_ev.eventually_nhds] with ζ h1 h2
        rw [dbar_of_zero h1]
        have h3 : dbar (fun v => c ((chartAt ℂ x).symm v)) ζ = 0 := dbar_of_zero h2
        simp only [hη, h3, zero_mul]
    filter_upwards [key, hevd] with ζ h1 h2
    rw [h1, hJd x ζ h2]

end ImplicitAtlas.Full.DM.Impl.Deformation.RiemannRoch.MittagLeffler
end
