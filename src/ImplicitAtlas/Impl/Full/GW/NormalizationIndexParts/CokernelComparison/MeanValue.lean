import Mathlib
import ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison.Mollifier

/-!
# Holomorphic mean value property against `radMoll`
-/

noncomputable section
open MeasureTheory Filter Metric Set ImplicitAtlas.Full.EL
open scoped Topology ContDiff

namespace ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison

private lemma circle_mean_value {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) {z₀ : ℂ} {r : ℝ}
    (hr : 0 < r) (hball : closedBall z₀ r ⊆ U) (hf : DifferentiableOn ℂ f U) :
    ∫ θ in Ioo (-Real.pi) Real.pi, f (z₀ - r * Complex.exp (θ * Complex.I)) =
      (2 * Real.pi : ℂ) * f z₀ := by
  have hci : (∮ z in C(z₀, r), (z - z₀)⁻¹ • f z) = (2 * Real.pi * Complex.I : ℂ) • f z₀ := by
    have hdiff : ∀ z ∈ ball z₀ r \ ∅, DifferentiableAt ℂ f z := fun z hz =>
      hf.differentiableAt (hU.mem_nhds (hball (ball_subset_closedBall hz.1)))
    simpa [smul_eq_mul] using
      Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
        Set.countable_empty (mem_ball_self hr) (hf.continuousOn.mono hball) hdiff
  have hci_eval : (∮ z in C(z₀, r), (z - z₀)⁻¹ • f z) =
      Complex.I * ∫ θ in (0 : ℝ)..(2 * Real.pi), f (z₀ + r * Complex.exp (θ * Complex.I)) := by
    rw [circleIntegral, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [circleMap, deriv_circleMap, add_sub_cancel_left, smul_eq_mul]
    have hne : (r : ℂ) * Complex.exp (θ * Complex.I) ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)
    field_simp [hne]; ring
  have h02pi : ∫ θ in (0 : ℝ)..(2 * Real.pi), f (z₀ + r * Complex.exp (θ * Complex.I)) =
      (2 * Real.pi : ℂ) * f z₀ := by
    apply mul_left_cancel₀ Complex.I_ne_zero
    rw [← hci_eval, hci, smul_eq_mul]; ring
  have hshift : ∫ θ in (-Real.pi)..Real.pi, f (z₀ - r * Complex.exp (θ * Complex.I)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), f (z₀ + r * Complex.exp (θ * Complex.I)) := by
    have heq : (fun θ : ℝ => f (z₀ - r * Complex.exp (θ * Complex.I))) =
        fun θ : ℝ => f (z₀ + r * Complex.exp (((θ + Real.pi : ℝ) : ℂ) * Complex.I)) := by
      funext θ; congr 1
      rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]; ring
    rw [heq, intervalIntegral.integral_comp_add_right
      (f := fun θ : ℝ => f (z₀ + r * Complex.exp ((θ : ℂ) * Complex.I)))]
    have h1 : (-Real.pi + Real.pi) = 0 := by ring
    have h2 : (Real.pi + Real.pi) = 2 * Real.pi := by ring
    rw [h1, h2]
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), hshift, h02pi]

private lemma polar_to_complex (r θ : ℝ) :
    equivRealProdMeasEquiv.symm (polarCoord.symm (r, θ)) =
      (r : ℂ) * Complex.exp (θ * Complex.I) := by
  change Complex.equivRealProdCLM.symm (r * Real.cos θ, r * Real.sin θ) = _
  rw [Complex.equivRealProdCLM_symm_apply, Complex.exp_mul_I]
  apply Complex.ext <;> simp

private lemma continuous_polar_to_complex :
    Continuous (fun p : ℝ × ℝ => equivRealProdMeasEquiv.symm (polarCoord.symm p)) :=
  Complex.equivRealProdCLM.symm.continuous.comp
    ((continuous_fst.mul (Real.continuous_cos.comp continuous_snd)).prod_mk
      (continuous_fst.mul (Real.continuous_sin.comp continuous_snd)))

private lemma integral_complex_polar (F : ℂ → ℂ) :
    ∫ w : ℂ, F w =
      ∫ p in polarCoord.target, p.1 • F (equivRealProdMeasEquiv.symm (polarCoord.symm p)) := by
  have hmp : MeasurePreserving equivRealProdMeasEquiv.symm volume volume :=
    MeasurePreserving.symm equivRealProdMeasEquiv measurePreserving_equivRealProd
  rw [(hmp.integral_comp' (g := F)).symm, ← integral_comp_polarCoord_symm]

private lemma radMoll_polar {ε r θ : ℝ} (hε : 0 < ε) (hr : 0 < r) :
    radMoll ε (planeToC.symm (equivRealProdMeasEquiv.symm (polarCoord.symm (r, θ)))) =
      radMollProf ε r := by
  rw [radMoll_eq_prof hε, planeToC_symm_norm, polar_to_complex, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hr.le, Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma integrableOn_polar_of_support (ε : ℝ) {Φ : ℝ × ℝ → ℂ} (hΦ : Continuous Φ)
    (hzero : ∀ p ∈ polarCoord.target, ε < p.1 → Φ p = 0) :
    IntegrableOn Φ polarCoord.target (volume.prod volume) := by
  let B : Set (ℝ × ℝ) := Icc 0 ε ×ˢ Icc (-Real.pi) Real.pi
  have hB : IntegrableOn Φ B (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact hΦ.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hsub : IntegrableOn Φ (polarCoord.target ∩ B) (volume.prod volume) :=
    hB.mono_set inter_subset_right
  have hm : MeasurableSet (polarCoord.target ∩ B) :=
    polarCoord.open_target.measurableSet.inter (measurableSet_Icc.prod measurableSet_Icc)
  have hind : Integrable ((polarCoord.target ∩ B).indicator Φ) (volume.prod volume) :=
    (integrable_indicator_iff hm).mpr hsub
  refine (integrableOn_congr_fun (s := polarCoord.target)
    (g := (polarCoord.target ∩ B).indicator Φ) (fun p hp => ?_)
    polarCoord.open_target.measurableSet).mpr hind.integrableOn
  by_cases hle : p.1 ≤ ε
  · have hp' : 0 < p.1 ∧ -Real.pi < p.2 ∧ p.2 < Real.pi := by
      simpa [polarCoord_target] using hp
    have hmem : p ∈ polarCoord.target ∩ B :=
      ⟨hp, ⟨⟨hp'.1.le, hle⟩, ⟨hp'.2.1.le, hp'.2.2.le⟩⟩⟩
    rw [Set.indicator_of_mem hmem]
  · push_neg at hle
    have hnmem : p ∉ polarCoord.target ∩ B := fun h => not_le_of_gt hle h.2.1.2
    rw [Set.indicator_of_not_mem hnmem]
    exact hzero p hp hle

private lemma radMollProf_polar_integral {ε : ℝ} (hε : 0 < ε) :
    ∫ r in Ioi (0 : ℝ), r * radMollProf ε r * (2 * Real.pi) = 1 := by
  have h1C : (∫ w : ℂ, (radMoll ε (planeToC.symm w) : ℂ)) = 1 := by
    rw [← measurePreserving_planeToC.integral_comp'
      (g := fun w : ℂ => (radMoll ε (planeToC.symm w) : ℂ))]
    have hsimp : (fun x : PlaneCoord => (radMoll ε (planeToC.symm (planeToCMeasEquiv x)) : ℂ)) =
        fun x => Complex.ofRealCLM (radMoll ε x) := by
      funext x; change (radMoll ε (planeToC.symm (planeToC x)) : ℂ) = _
      rw [planeToC.symm_apply_apply]; rfl
    rw [hsimp, Complex.ofRealCLM.integral_comp_comm (radMoll_integrable hε),
      radMoll_integral hε]; simp
  have hcont1 : Continuous (fun p : ℝ × ℝ =>
      p.1 • (radMoll ε (planeToC.symm (equivRealProdMeasEquiv.symm (polarCoord.symm p))) : ℂ)) :=
    continuous_fst.smul (Complex.continuous_ofReal.comp
      ((radMoll_contDiff ε).continuous.comp (planeToC.symm.continuous.comp continuous_polar_to_complex)))
  have hint1 : IntegrableOn (fun p : ℝ × ℝ =>
      p.1 • (radMoll ε (planeToC.symm (equivRealProdMeasEquiv.symm (polarCoord.symm p))) : ℂ))
      polarCoord.target (volume.prod volume) :=
    integrableOn_polar_of_support ε hcont1 fun ⟨r, θ⟩ hp hgt => by
      dsimp only at hgt ⊢
      rw [radMoll_polar hε hp.1, radMollProf_eq_zero hε hgt]
      simp
  have hintR : IntegrableOn (fun r : ℝ => r * radMollProf ε r * (2 * Real.pi)) (Ioi 0) volume := by
    have hcontR : Continuous (fun r : ℝ => r * radMollProf ε r * (2 * Real.pi)) :=
      (continuous_id.mul (continuous_const.mul (radBump1D.continuous.comp
        ((continuous_const.mul continuous_id).pow 2)))).mul continuous_const
    have hB : IntegrableOn (fun r : ℝ => r * radMollProf ε r * (2 * Real.pi)) (Icc 0 ε) volume :=
      hcontR.continuousOn.integrableOn_compact isCompact_Icc
    have hsubR : IntegrableOn (fun r : ℝ => r * radMollProf ε r * (2 * Real.pi))
        (Ioi 0 ∩ Icc 0 ε) volume := hB.mono_set inter_subset_right
    have hindR : Integrable ((Ioi 0 ∩ Icc 0 ε).indicator
        (fun r : ℝ => r * radMollProf ε r * (2 * Real.pi))) volume :=
      (integrable_indicator_iff (measurableSet_Ioi.inter measurableSet_Icc)).mpr hsubR
    refine (integrableOn_congr_fun (s := Ioi 0)
      (g := (Ioi 0 ∩ Icc 0 ε).indicator (fun r => r * radMollProf ε r * (2 * Real.pi)))
      (fun r hr => ?_) measurableSet_Ioi).mpr hindR.integrableOn
    by_cases hle : r ≤ ε
    · have hmem : r ∈ Ioi 0 ∩ Icc 0 ε := ⟨hr, ⟨hr.le, hle⟩⟩
      rw [Set.indicator_of_mem hmem]
    · push_neg at hle
      have hnmem : r ∉ Ioi 0 ∩ Icc 0 ε := fun h => not_le_of_gt hle h.2.2
      rw [Set.indicator_of_not_mem hnmem, radMollProf_eq_zero hε hle]
      ring
  have hpol1 : (∫ w : ℂ, (radMoll ε (planeToC.symm w) : ℂ)) =
      ((∫ r in Ioi (0 : ℝ), r * radMollProf ε r * (2 * Real.pi) : ℝ) : ℂ) := by
    rw [integral_complex_polar, polarCoord_target, Measure.volume_eq_prod, setIntegral_prod _ hint1]
    have hreal : ((∫ r in Ioi (0 : ℝ), r * radMollProf ε r * (2 * Real.pi) : ℝ) : ℂ) =
        ∫ r in Ioi (0 : ℝ), ((r * radMollProf ε r * (2 * Real.pi) : ℝ) : ℂ) :=
      (Complex.ofRealCLM.integral_comp_comm hintR).symm
    rw [hreal]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hconst : ∀ θ ∈ Ioo (-Real.pi) Real.pi,
        r • (radMoll ε (planeToC.symm (equivRealProdMeasEquiv.symm (polarCoord.symm (r, θ)))) : ℂ) =
        ((r * radMollProf ε r : ℝ) : ℂ) := by
      intro θ _; rw [radMoll_polar hε hr]; simp [Complex.real_smul]
    rw [setIntegral_congr_fun measurableSet_Ioo hconst, setIntegral_const, Real.volume_Ioo]
    have h2pi : (Real.pi - -Real.pi) = 2 * Real.pi := by ring
    rw [h2pi, ENNReal.toReal_ofReal (by positivity)]; simp [Complex.real_smul]; ring
  exact Complex.ofReal_injective (hpol1.symm.trans h1C)

/-- Mean value property for a holomorphic function convolved with `radMoll ε`. -/
theorem holomorphic_mean_value {f : PlaneCoord → ℂ} {U : Set PlaneCoord} (hU : IsOpen U)
    {z₀ : PlaneCoord} {ε : ℝ} (hε : 0 < ε) (hball : closedBall z₀ ε ⊆ U)
    (hf : DifferentiableOn ℂ (f ∘ planeToC.symm) (planeToC '' U)) :
    ∫ u : PlaneCoord, (radMoll ε (z₀ - u) : ℂ) * f u = f z₀ := by
  let g : ℂ → ℂ := f ∘ planeToC.symm
  let w₀ : ℂ := planeToC z₀
  let V : Set ℂ := planeToC '' U
  have hV : IsOpen V := planeToC.toHomeomorph.isOpenMap U hU
  have hballV : closedBall w₀ ε ⊆ V := by
    intro w hw
    refine ⟨planeToC.symm w, hball ?_, planeToC.apply_symm_apply w⟩
    rw [mem_closedBall, dist_eq_norm] at hw ⊢
    rw [← planeToC_norm, map_sub, planeToC.apply_symm_apply]; exact hw
  have hC : ∫ u : PlaneCoord, (radMoll ε (z₀ - u) : ℂ) * f u =
      ∫ w : ℂ, (radMoll ε (planeToC.symm w) : ℂ) * g (w₀ - w) := by
    have hsub : ∫ u : PlaneCoord, (radMoll ε (z₀ - u) : ℂ) * f u =
        ∫ u : PlaneCoord, (radMoll ε u : ℂ) * f (z₀ - u) := by
      simpa [sub_sub_cancel] using
        (integral_sub_left_eq_self (fun u => (radMoll ε (z₀ - u) : ℂ) * f u) volume z₀).symm
    rw [hsub]
    have hmp := measurePreserving_planeToC.integral_comp'
      (g := fun w : ℂ => (radMoll ε (planeToC.symm w) : ℂ) * g (w₀ - w))
    refine (?_ : _ = _).trans hmp
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    have hu : planeToC.symm (planeToCMeasEquiv u) = u := planeToC.symm_apply_apply u
    have hsub' : planeToC.symm (w₀ - planeToCMeasEquiv u) = z₀ - u := by
      change planeToC.symm (planeToC z₀ - planeToC u) = z₀ - u
      rw [← map_sub, planeToC.symm_apply_apply]
    simp only [g, Function.comp_apply, hu, hsub']
  have hcontC : Continuous (fun w : ℂ => (radMoll ε (planeToC.symm w) : ℂ) * g (w₀ - w)) := by
    refine continuous_iff_continuousAt.mpr fun w => ?_
    by_cases hw : ‖w‖ ≤ ε
    · have hg_at : ContinuousAt (fun u => g (w₀ - u)) w :=
        (hf.continuousOn.continuousAt (hV.mem_nhds (hballV (by
          simpa [mem_closedBall, dist_eq_norm] using hw)))).comp
          (continuous_const.sub continuous_id).continuousAt
      exact (Complex.continuous_ofReal.comp ((radMoll_contDiff ε).continuous.comp
        planeToC.symm.continuous)).continuousAt.mul hg_at
    · push_neg at hw
      have hev : (fun u : ℂ => (radMoll ε (planeToC.symm u) : ℂ) * g (w₀ - u)) =ᶠ[𝓝 w] 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hw] with u hu
        have hnot : planeToC.symm u ∉ tsupport (radMoll ε) := fun hmem => by
          have hle : ‖planeToC.symm u‖ ≤ ε := by
            simpa [mem_closedBall_zero_iff] using radMoll_tsupport hε hmem
          rw [planeToC_symm_norm] at hle; linarith
        change (radMoll ε (planeToC.symm u) : ℂ) * g (w₀ - u) = 0
        rw [image_eq_zero_of_nmem_tsupport hnot, Complex.ofReal_zero, zero_mul]
      exact continuousAt_const.congr hev.symm
  have hint_prod : IntegrableOn (fun p : ℝ × ℝ =>
      p.1 • ((radMoll ε (planeToC.symm (equivRealProdMeasEquiv.symm (polarCoord.symm p))) : ℂ) *
        g (w₀ - equivRealProdMeasEquiv.symm (polarCoord.symm p)))) polarCoord.target
      (volume.prod volume) :=
    integrableOn_polar_of_support ε (continuous_fst.smul (hcontC.comp continuous_polar_to_complex))
      fun ⟨r, θ⟩ hp hgt => by
        dsimp only at hgt ⊢
        rw [radMoll_polar hε hp.1, radMollProf_eq_zero hε hgt]
        simp
  rw [hC, integral_complex_polar, polarCoord_target, Measure.volume_eq_prod,
    setIntegral_prod _ hint_prod]
  have h1 : (∫ r in Ioi (0 : ℝ), ∫ θ in Ioo (-Real.pi) Real.pi,
      r • ((radMoll ε (planeToC.symm (equivRealProdMeasEquiv.symm (polarCoord.symm (r, θ)))) : ℂ) *
        g (w₀ - equivRealProdMeasEquiv.symm (polarCoord.symm (r, θ))))) =
      ∫ r in Ioi (0 : ℝ), (r * radMollProf ε r * (2 * Real.pi) : ℝ) • g w₀ := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hinner : ∀ θ ∈ Ioo (-Real.pi) Real.pi,
        r • ((radMoll ε (planeToC.symm (equivRealProdMeasEquiv.symm (polarCoord.symm (r, θ)))) : ℂ) *
          g (w₀ - equivRealProdMeasEquiv.symm (polarCoord.symm (r, θ)))) =
        (r * radMollProf ε r : ℝ) • g (w₀ - r * Complex.exp (θ * Complex.I)) := by
      intro θ _; rw [radMoll_polar hε hr, polar_to_complex]; simp [Complex.real_smul]; ring
    rw [setIntegral_congr_fun measurableSet_Ioo hinner, integral_smul]
    by_cases hre : r ≤ ε
    · rw [circle_mean_value hV hr ((closedBall_subset_closedBall hre).trans hballV) hf,
        Complex.real_smul, Complex.real_smul]
      push_cast; ring
    · push_neg at hre
      simp [radMollProf_eq_zero hε hre]
  rw [h1, integral_smul_const, radMollProf_polar_integral hε, one_smul]
  change f (planeToC.symm (planeToC z₀)) = f z₀
  rw [planeToC.symm_apply_apply]

end ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison
end
