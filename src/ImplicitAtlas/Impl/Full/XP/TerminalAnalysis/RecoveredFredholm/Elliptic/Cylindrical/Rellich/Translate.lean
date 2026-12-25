import Mathlib
import ImplicitAtlas.Specs.Full.EL.WeakDerivatives

/-!
# Translation estimate for smooth compactly supported functions

`‖h(· - a) - h‖_p ≤ ‖a‖ (‖∂_0 h‖_p + ‖∂_1 h‖_p)` on the coordinate plane, for `h` of class `C¹`
and `1 < p < ∞` (Gilbarg–Trudinger §7.2, Evans Appendix C).  The proof is the fundamental
theorem of calculus along the segment, the `L¹ ≤ L^p` bound on the unit interval, Tonelli and
translation invariance.
-/

noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich

open MeasureTheory Set Filter
open scoped ENNReal NNReal
open ImplicitAtlas.Full.EL

private theorem continuous_dirDeriv {h : PlaneCoord → ℝ} (hC : ContDiff ℝ 1 h) (v : PlaneCoord) :
    Continuous (fun x => fderiv ℝ h x v) :=
  (hC.continuous_fderiv le_rfl).clm_apply continuous_const

private theorem sub_eq_integral {h : PlaneCoord → ℝ} (hC : ContDiff ℝ 1 h) (x a : PlaneCoord) :
    h (x - a) - h x = -∫ t in Ioc (0 : ℝ) 1, fderiv ℝ h (x - t • a) a := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => h (x - t • a))
      (-(fderiv ℝ h (x - t • a) a)) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => x - t • a) (-a) t := by
      simpa using ((hasDerivAt_id t).smul_const a).const_sub x
    have h2 := ((hC.differentiable le_rfl) (x - t • a)).hasFDerivAt.comp_hasDerivAt t h1
    simpa [map_neg] using h2
  have hcont : Continuous (fun t : ℝ => -(fderiv ℝ h (x - t • a) a)) :=
    ((continuous_dirDeriv hC a).comp
      (continuous_const.sub (continuous_id.smul continuous_const))).neg
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (fun t _ => hd t) (hcont.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le zero_le_one, integral_neg] at key
  simpa using key.symm

private theorem enorm_sub_rpow_le {h : PlaneCoord → ℝ} (hC : ContDiff ℝ 1 h) (a x : PlaneCoord)
    {q : ℝ} (hq : 1 ≤ q) :
    ‖h (x - a) - h x‖ₑ ^ q ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ h (x - t • a) a‖ₑ ^ q := by
  have : IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by simp⟩
  have hm : AEStronglyMeasurable (fun t : ℝ => fderiv ℝ h (x - t • a) a)
      (volume.restrict (Ioc (0 : ℝ) 1)) :=
    ((continuous_dirDeriv hC a).comp
      (continuous_const.sub (continuous_id.smul continuous_const))).aestronglyMeasurable
  have h1 : ‖h (x - a) - h x‖ₑ ≤
      ∫⁻ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ h (x - t • a) a‖ₑ := by
    rw [sub_eq_integral hC, enorm_neg]
    exact enorm_integral_le_lintegral_enorm _
  have key := eLpNorm'_le_eLpNorm'_of_exponent_le (μ := volume.restrict (Ioc (0 : ℝ) 1))
    one_pos hq hm
  rw [eLpNorm', eLpNorm'] at key
  simp only [ENNReal.rpow_one, div_one] at key
  have hq0 : 0 < q := lt_of_lt_of_le one_pos hq
  have h2 := ENNReal.rpow_le_rpow (h1.trans key) hq0.le
  rwa [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hq0.ne', ENNReal.rpow_one] at h2

private theorem eLpNorm_translate_le_dir {p : ℝ≥0∞} (hp : IsSobolevExponent p)
    {h : PlaneCoord → ℝ} (hC : ContDiff ℝ 1 h) (a : PlaneCoord) :
    eLpNorm (fun x => h (x - a) - h x) p volume ≤
      eLpNorm (fun x => fderiv ℝ h x a) p volume := by
  have hp0 : p ≠ 0 := (lt_trans one_pos hp.1).ne'
  have hpt : p ≠ ∞ := hp.2.ne
  have hq : 1 ≤ p.toReal := by
    have := ENNReal.toReal_mono hpt hp.1.le
    rwa [ENNReal.one_toReal] at this
  have hq0 : 0 < p.toReal := lt_of_lt_of_le one_pos hq
  rw [eLpNorm_eq_lintegral_rpow_enorm hp0 hpt, eLpNorm_eq_lintegral_rpow_enorm hp0 hpt]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  set G : PlaneCoord → ℝ≥0∞ := fun y => ‖fderiv ℝ h y a‖ₑ ^ p.toReal with hG
  have hGm : Measurable G :=
    ((continuous_dirDeriv hC a).measurable.nnnorm.coe_nnreal_ennreal).pow_const _
  have hm : AEMeasurable (Function.uncurry fun (x : PlaneCoord) (t : ℝ) => G (x - t • a))
      (volume.prod (volume.restrict (Ioc (0 : ℝ) 1))) :=
    (hGm.comp (measurable_fst.sub (measurable_snd.smul_const a))).aemeasurable
  calc ∫⁻ x, ‖h (x - a) - h x‖ₑ ^ p.toReal
      ≤ ∫⁻ x, ∫⁻ t in Ioc (0 : ℝ) 1, G (x - t • a) :=
        lintegral_mono fun x => enorm_sub_rpow_le hC a x hq
    _ = ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ x, G (x - t • a) := lintegral_lintegral_swap hm
    _ = ∫⁻ _t in Ioc (0 : ℝ) 1, ∫⁻ x, G x := by
        refine lintegral_congr fun t => ?_
        exact lintegral_sub_right_eq_self G (t • a)
    _ = ∫⁻ x, G x := by
        rw [setLIntegral_const, Real.volume_Ioc]
        simp

private theorem fderiv_decomp (h : PlaneCoord → ℝ) (x a : PlaneCoord) :
    fderiv ℝ h x a =
      a 0 * fderiv ℝ h x (planeDir 0) + a 1 * fderiv ℝ h x (planeDir 1) := by
  have ha : a = a 0 • planeDir 0 + a 1 • planeDir 1 := by
    ext i
    fin_cases i <;> simp [planeDir]
  conv_lhs => rw [ha]
  rw [map_add, _root_.map_smul, _root_.map_smul, smul_eq_mul, smul_eq_mul]

private theorem abs_coord_le (a : PlaneCoord) (i : Fin 2) : |a i| ≤ ‖a‖ := by
  rw [EuclideanSpace.norm_eq]
  refine Real.abs_le_sqrt ?_
  have := Finset.single_le_sum (f := fun j => ‖a j‖ ^ 2) (fun j _ => sq_nonneg _)
    (Finset.mem_univ i)
  simpa [Real.norm_eq_abs, sq_abs] using this

theorem eLpNorm_translate_smooth_le : ∀ {p : ℝ≥0∞} (_hp : IsSobolevExponent p)
    {h : PlaneCoord → ℝ} (_hC : ContDiff ℝ 1 h) (_hc : HasCompactSupport h) (a : PlaneCoord),
    eLpNorm (fun x => h (x - a) - h x) p volume ≤
      ENNReal.ofReal ‖a‖ * (eLpNorm (fun x => fderiv ℝ h x (planeDir 0)) p volume +
        eLpNorm (fun x => fderiv ℝ h x (planeDir 1)) p volume) := by
  intro p hp h hC _ a
  have hD : ∀ v : PlaneCoord, AEStronglyMeasurable (fun x => fderiv ℝ h x v) volume :=
    fun v => (continuous_dirDeriv hC v).aestronglyMeasurable
  have hcoef : ∀ i : Fin 2,
      eLpNorm (fun x => a i * fderiv ℝ h x (planeDir i)) p volume ≤
        ENNReal.ofReal ‖a‖ * eLpNorm (fun x => fderiv ℝ h x (planeDir i)) p volume := by
    intro i
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Eventually.of_forall fun x => ?_) p
    rw [norm_mul, Real.norm_eq_abs (a i)]
    exact mul_le_mul_of_nonneg_right (abs_coord_le a i) (norm_nonneg _)
  refine (eLpNorm_translate_le_dir hp hC a).trans ?_
  have he : (fun x => fderiv ℝ h x a) =
      (fun x => a 0 * fderiv ℝ h x (planeDir 0)) +
        (fun x => a 1 * fderiv ℝ h x (planeDir 1)) :=
    funext fun x => fderiv_decomp h x a
  rw [he]
  refine (eLpNorm_add_le ((hD _).const_mul _) ((hD _).const_mul _) hp.1.le).trans ?_
  rw [mul_add]
  exact add_le_add (hcoef 0) (hcoef 1)

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich

end
