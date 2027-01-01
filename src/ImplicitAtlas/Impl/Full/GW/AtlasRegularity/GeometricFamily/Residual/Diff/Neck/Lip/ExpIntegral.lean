import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist.WeightedL2

/-!
# Uniform Exponential Integral Bounds on Cylinders (`ExpIntegral`)

Proves `integral_exp_neg_positive_le` and `integral_exp_neg_finite_le`: for any `α > 0`,
`exp (-α * r.distance y)` is integrable on `r.period` with integral at most `2 / α`,
uniformly in the finite cylinder length `S > 0`.
-/

noncomputable section

open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Exist
open Set MeasureTheory Filter
open scoped Topology Classical

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Lip

set_option maxHeartbeats 800000

private lemma integrableOn_and_integral_exp_Ici {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun s : ℝ => Real.exp (-α * s)) (Ici (0 : ℝ)) volume ∧
    (∫ s in Ici (0 : ℝ), Real.exp (-α * s)) = 1 / α := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun s => -(1 / α) * Real.exp (-α * s))
      (Real.exp (-α * x)) x := fun x => by
    have hd := ((Real.hasDerivAt_exp _).comp x ((hasDerivAt_id x).const_mul (-α))).const_mul (-(1 / α))
    convert hd using 1; field_simp [hα.ne']
  have hlim : Tendsto (fun s => -(1 / α) * Real.exp (-α * s)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s => Real.exp (-α * s)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (show -α < 0 by linarith) tendsto_id)
    have h2 := h1.const_mul (-(1 / α))
    rw [mul_zero] at h2
    exact h2
  have hint_oi : IntegrableOn (fun s : ℝ => Real.exp (-α * s)) (Ioi (0 : ℝ)) volume :=
    integrableOn_Ioi_deriv_of_nonneg
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousWithinAt
      (fun x _ => hderiv x) (fun x _ => Real.exp_nonneg _) hlim
  have h_ae : (Ioi (0 : ℝ) : Set ℝ) =ᵐ[volume] Ici (0 : ℝ) := Ioi_ae_eq_Ici
  have hint_s : IntegrableOn (fun s : ℝ => Real.exp (-α * s)) (Ici (0 : ℝ)) volume := by
    rw [IntegrableOn, ← Measure.restrict_congr_set h_ae]
    exact hint_oi
  refine ⟨hint_s, ?_⟩
  rw [← Measure.restrict_congr_set h_ae]
  have h := integral_Ioi_of_hasDerivAt_of_tendsto
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousWithinAt
    (fun x _ => hderiv x) hint_oi hlim
  simpa using h

private lemma integral_exp_neg_alpha_pos {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun y : PlaneCoord => Real.exp (-α * y 1))
      (CylinderRegion.positive 0).period volume ∧
    (∫ y in (CylinderRegion.positive 0).period, Real.exp (-α * y 1)) = 1 / α := by
  obtain ⟨hint_s, hval_s⟩ := integrableOn_and_integral_exp_Ici hα
  have hpre : (CylinderRegion.positive 0).period = planeProdEquiv ⁻¹' (Ico 0 1 ×ˢ Ici 0) := by
    ext y; simp only [CylinderRegion.period, mem_preimage, mem_prod, mem_Ico, mem_Ici,
      mem_setOf_eq, planeProdEquiv_apply]; tauto
  have h1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ico (0 : ℝ) 1) volume :=
    integrableOn_const.mpr (Or.inr (by simp))
  have hprod : IntegrableOn (fun q : ℝ × ℝ => Real.exp (-α * q.2))
      (Ico (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) volume := by
    have hp : Integrable (fun q : ℝ × ℝ => (1 : ℝ) * Real.exp (-α * q.2))
        (((volume : Measure ℝ).restrict (Ico (0 : ℝ) 1)).prod
          ((volume : Measure ℝ).restrict (Ici (0 : ℝ)))) :=
      h1.prod_mul hint_s
    have hp' : Integrable (fun q : ℝ × ℝ => Real.exp (-α * q.2))
        (((volume : Measure ℝ).restrict (Ico (0 : ℝ) 1)).prod
          ((volume : Measure ℝ).restrict (Ici (0 : ℝ)))) := by
      simpa only [one_mul] using hp
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact hp'
  rw [hpre]
  have hmp := planeProdEquiv_mp.integrableOn_comp_preimage planeProdEquiv.measurableEmbedding
    (f := fun q : ℝ × ℝ => Real.exp (-α * q.2)) (s := Ico 0 1 ×ˢ Ici 0)
  refine ⟨hmp.mpr hprod, ?_⟩
  have heq := planeProdEquiv_mp.setIntegral_preimage_emb planeProdEquiv.measurableEmbedding
    (fun q : ℝ × ℝ => Real.exp (-α * q.2)) (Ico (0 : ℝ) 1 ×ˢ Ici (0 : ℝ))
  have hlhs : (∫ y in planeProdEquiv ⁻¹' (Ico (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)), Real.exp (-α * y 1)) =
      ∫ y in planeProdEquiv ⁻¹' (Ico (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)),
        (fun q : ℝ × ℝ => Real.exp (-α * q.2)) (planeProdEquiv y) := rfl
  rw [hlhs, heq, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hpm := integral_prod_mul (μ := (volume : Measure ℝ).restrict (Ico (0 : ℝ) 1))
    (ν := (volume : Measure ℝ).restrict (Ici (0 : ℝ)))
    (fun _ : ℝ => (1 : ℝ)) (fun s : ℝ => Real.exp (-α * s))
  simpa only [one_mul, integral_const, MeasurableSet.univ, Measure.restrict_apply, univ_inter,
    Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal zero_le_one, smul_eq_mul, mul_one, hval_s] using hpm

/-- Integrability and `≤ 2 / α` bound for `exp (-α * r.distance y)` on `CylinderRegion.positive 0`. -/
theorem integral_exp_neg_positive_le {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun y => Real.exp (-α * (CylinderRegion.positive 0).distance y))
      (CylinderRegion.positive 0).period volume ∧
    (∫ y in (CylinderRegion.positive 0).period,
      Real.exp (-α * (CylinderRegion.positive 0).distance y)) ≤ 2 / α := by
  obtain ⟨hint_pos, hval_pos⟩ := integral_exp_neg_alpha_pos hα
  have hd : ∀ y : PlaneCoord, (CylinderRegion.positive 0).distance y = y 1 := fun y => by
    simp [CylinderRegion.distance]
  simp_rw [hd]
  refine ⟨hint_pos, ?_⟩
  rw [hval_pos]
  have hpos : 0 < 1 / α := div_pos one_pos hα
  linarith [show (2 / α : ℝ) = 1 / α + 1 / α by ring]

/-- Uniform-in-`S` integrability and `≤ 2 / α` bound for `exp (-α * r.distance y)` on
`CylinderRegion.finite 0 (6 * S)`. -/
theorem integral_exp_neg_finite_le {S α : ℝ} (hS : 0 < S) (hα : 0 < α) :
    IntegrableOn (fun y => Real.exp (-α * (CylinderRegion.finite 0 (6 * S)).distance y))
      (CylinderRegion.finite 0 (6 * S)).period volume ∧
    (∫ y in (CylinderRegion.finite 0 (6 * S)).period,
      Real.exp (-α * (CylinderRegion.finite 0 (6 * S)).distance y)) ≤ 2 / α := by
  obtain ⟨hint_pos, hval_pos⟩ := integral_exp_neg_alpha_pos hα
  obtain ⟨hint_s, hval_s⟩ := integrableOn_and_integral_exp_Ici hα
  have hint_fin : IntegrableOn
      (fun y => Real.exp (-α * (CylinderRegion.finite 0 (6 * S)).distance y))
      (CylinderRegion.finite 0 (6 * S)).period volume := by
    simpa [show -2 * (α / 2) = -α by ring] using
      integrableOn_exp_neg_two_delta_distance_finite S (α / 2)
  refine ⟨hint_fin, ?_⟩
  let PL : Set PlaneCoord := (CylinderRegion.finite 0 (3 * S)).period
  let PR' : Set PlaneCoord := planeProdEquiv ⁻¹' (Ico 0 1 ×ˢ Ioc (3 * S) (6 * S))
  have hdisj : Disjoint PL PR' := by
    rw [Set.disjoint_left]
    intro y hyL hyR
    simp only [PR', mem_preimage, mem_prod, mem_Ico, mem_Ioc, planeProdEquiv_apply] at hyR
    linarith [hyL.2.2.2, hyR.2.1]
  have hPR'_meas : MeasurableSet PR' :=
    planeProdEquiv.measurable ((measurableSet_Ico).prod measurableSet_Ioc)
  have hunion : (CylinderRegion.finite 0 (6 * S)).period = PL ∪ PR' := by
    ext y
    simp only [CylinderRegion.period, PL, PR', mem_union, mem_preimage, mem_prod,
      mem_Ico, mem_Ioc, mem_setOf_eq, planeProdEquiv_apply]
    constructor
    · rintro ⟨h0, h1, h2, h3⟩
      rcases le_or_gt (y 1) (3 * S) with h | h
      · exact Or.inl ⟨h0, h1, h2, h⟩
      · exact Or.inr ⟨⟨h0, h1⟩, ⟨h, h3⟩⟩
    · rintro (⟨h0, h1, h2, h3⟩ | ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩) <;>
        exact ⟨h0, h1, by linarith, by linarith⟩
  have hunion_eq : (∫ y in (CylinderRegion.finite 0 (6 * S)).period,
        Real.exp (-α * (CylinderRegion.finite 0 (6 * S)).distance y)) =
      (∫ y in PL, Real.exp (-α * (CylinderRegion.finite 0 (6 * S)).distance y)) +
      (∫ y in PR', Real.exp (-α * (CylinderRegion.finite 0 (6 * S)).distance y)) := by
    rw [hunion]
    exact setIntegral_union hdisj hPR'_meas
      (hint_fin.mono_set (hunion ▸ subset_union_left))
      (hint_fin.mono_set (hunion ▸ subset_union_right))
  have hPL_le : (∫ y in PL, Real.exp (-α * (CylinderRegion.finite 0 (6 * S)).distance y)) ≤ 1 / α := by
    have hcongr : Set.EqOn (fun y => Real.exp (-α * (CylinderRegion.finite 0 (6 * S)).distance y))
        (fun y => Real.exp (-α * y 1)) PL := fun y hy => by
      simp only [CylinderRegion.distance, sub_zero,
        min_eq_left (show y 1 ≤ 6 * S - y 1 by linarith [hy.2.2.2])]
    rw [setIntegral_congr_fun (measurableSet_period_finite 0 (3 * S)) hcongr, ← hval_pos]
    exact setIntegral_mono_set hint_pos (Eventually.of_forall fun _ => (Real.exp_pos _).le)
      (Eventually.of_forall fun y hy => ⟨hy.1, hy.2.1, hy.2.2.1⟩)
  have hPR_le : (∫ y in PR', Real.exp (-α * (CylinderRegion.finite 0 (6 * S)).distance y)) ≤ 1 / α := by
    have hcongr : Set.EqOn (fun y => Real.exp (-α * (CylinderRegion.finite 0 (6 * S)).distance y))
        (fun y => Real.exp (-α * (6 * S - y 1))) PR' := fun y hy => by
      simp only [PR', mem_preimage, mem_prod, mem_Ico, mem_Ioc, planeProdEquiv_apply] at hy
      simp only [CylinderRegion.distance, sub_zero,
        min_eq_right (show 6 * S - y 1 ≤ y 1 by linarith [hy.2.1])]
    rw [setIntegral_congr_fun hPR'_meas hcongr]
    have heq := planeProdEquiv_mp.setIntegral_preimage_emb planeProdEquiv.measurableEmbedding
      (fun q : ℝ × ℝ => Real.exp (-α * (6 * S - q.2))) (Ico (0 : ℝ) 1 ×ˢ Ioc (3 * S) (6 * S))
    have hlhs : (∫ y in PR', Real.exp (-α * (6 * S - y 1))) =
        ∫ y in planeProdEquiv ⁻¹' (Ico (0 : ℝ) 1 ×ˢ Ioc (3 * S) (6 * S)),
          (fun q : ℝ × ℝ => Real.exp (-α * (6 * S - q.2))) (planeProdEquiv y) := rfl
    rw [hlhs, heq, Measure.volume_eq_prod, ← Measure.prod_restrict]
    have hprod_eq : (∫ q, Real.exp (-α * (6 * S - q.2)) ∂((volume : Measure ℝ).restrict (Ico (0 : ℝ) 1)).prod
          ((volume : Measure ℝ).restrict (Ioc (3 * S) (6 * S)))) =
        ∫ s in Ioc (3 * S) (6 * S), Real.exp (-α * (6 * S - s)) := by
      simpa [Real.volume_Ico] using
        integral_prod_mul (μ := (volume : Measure ℝ).restrict (Ico (0 : ℝ) 1))
          (ν := (volume : Measure ℝ).restrict (Ioc (3 * S) (6 * S)))
          (fun _ : ℝ => (1 : ℝ)) (fun s : ℝ => Real.exp (-α * (6 * S - s)))
    rw [hprod_eq, ← intervalIntegral.integral_of_le (by linarith : 3 * S ≤ 6 * S)]
    rw [intervalIntegral.integral_comp_sub_left (fun t => Real.exp (-α * t)) (6 * S)]
    rw [show 6 * S - 6 * S = (0 : ℝ) by ring, show 6 * S - 3 * S = 3 * S by ring,
      intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ 3 * S), ← hval_s]
    exact setIntegral_mono_set hint_s (Eventually.of_forall fun _ => (Real.exp_pos _).le)
      (Eventually.of_forall fun t ht => ht.1.le)
  linarith [show (1 / α + 1 / α : ℝ) = 2 / α by ring]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Lip
