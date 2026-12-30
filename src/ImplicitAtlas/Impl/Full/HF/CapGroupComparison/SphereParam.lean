import ImplicitAtlas.Specs.Full.HF.StableTrajectories
import ImplicitAtlas.Specs.Full.HF.CappedOrbits

/-!
# Explicit inverse and continuity of `AN.sphereParam`

Constructs the triangular gauge `triGauge`/`simplexGauge` on `AN.FloerSimplex 2`, proves
continuity of `AN.sphereParam : AN.FloerSimplex 2 → AN.RiemannSphere`, and defines its continuous
inverse `sphereParamInv : ℂ → AN.FloerSimplex 2` on the open interior of the 2-simplex.
-/

noncomputable section

open scoped Classical Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.HF

namespace ImplicitAtlas.Full.HF.CapGroup

def triGauge (q₀ q₁ : ℝ) : ℝ :=
  max (-3 * q₀) (max (3 * q₁) (3 * (q₀ - q₁)))

lemma triGauge_nonneg (q₀ q₁ : ℝ) : 0 ≤ triGauge q₀ q₁ := by
  unfold triGauge
  have h1 : -3 * q₀ ≤ max (-3 * q₀) (max (3 * q₁) (3 * (q₀ - q₁))) := le_max_left _ _
  have h2 : 3 * q₁ ≤ max (-3 * q₀) (max (3 * q₁) (3 * (q₀ - q₁))) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have h3 : 3 * (q₀ - q₁) ≤ max (-3 * q₀) (max (3 * q₁) (3 * (q₀ - q₁))) :=
    (le_max_right _ _).trans (le_max_right _ _)
  linarith only [h1, h2, h3]

lemma triGauge_smul {c : ℝ} (hc : 0 ≤ c) (q₀ q₁ : ℝ) :
    triGauge (c * q₀) (c * q₁) = c * triGauge q₀ q₁ := by
  unfold triGauge
  rw [show -3 * (c * q₀) = c * (-3 * q₀) by ring,
    show 3 * (c * q₁) = c * (3 * q₁) by ring,
    show 3 * (c * q₀ - c * q₁) = c * (3 * (q₀ - q₁)) by ring,
    mul_max_of_nonneg _ _ hc, mul_max_of_nonneg _ _ hc]

lemma triGauge_le_six_max (q₀ q₁ : ℝ) :
    triGauge q₀ q₁ ≤ 6 * max |q₀| |q₁| := by
  have h0 : |q₀| ≤ max |q₀| |q₁| := le_max_left _ _
  have h1 : |q₁| ≤ max |q₀| |q₁| := le_max_right _ _
  have hnn : 0 ≤ max |q₀| |q₁| := le_trans (abs_nonneg q₀) h0
  have h0a := neg_le_abs q₀
  have h0b := le_abs_self q₀
  have h1a := neg_le_abs q₁
  have h1b := le_abs_self q₁
  unfold triGauge
  apply max_le
  · linarith only [h0, h0a, hnn]
  · apply max_le
    · linarith only [h1, h1b, hnn]
    · linarith only [h0, h1, h0b, h1a]

lemma norm_le_triGauge (z : ℂ) : ‖z‖ ≤ (4 / 3 : ℝ) * triGauge z.im z.re := by
  have h1 : -3 * z.im ≤ triGauge z.im z.re := le_max_left _ _
  have h2 : 3 * z.re ≤ triGauge z.im z.re := (le_max_left _ _).trans (le_max_right _ _)
  have h3 : 3 * (z.im - z.re) ≤ triGauge z.im z.re := (le_max_right _ _).trans (le_max_right _ _)
  have hre : |z.re| ≤ (2 / 3 : ℝ) * triGauge z.im z.re :=
    abs_le.mpr ⟨by linarith only [h1, h3], by linarith only [h2, triGauge_nonneg z.im z.re]⟩
  have him : |z.im| ≤ (2 / 3 : ℝ) * triGauge z.im z.re :=
    abs_le.mpr ⟨by linarith only [h1, triGauge_nonneg z.im z.re], by linarith only [h2, h3]⟩
  have hnz : ‖z‖ ≤ |z.re| + |z.im| := by
    calc ‖z‖ = ‖(z.re : ℂ) + (z.im : ℂ) * Complex.I‖ := by rw [Complex.re_add_im]
      _ ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |z.re| + |z.im| := by
          simp only [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one]
  linarith only [hre, him, hnz]

def simplexGauge (p : AN.FloerSimplex 2) : ℝ :=
  triGauge (p.val 0 - 1 / 3) (p.val 1 - 2 / 3)

lemma continuous_simplexGauge : Continuous simplexGauge := by
  unfold simplexGauge triGauge
  have h0 : Continuous (fun p : AN.FloerSimplex 2 => p.val 0 - 1 / 3) :=
    ((continuous_apply 0).comp continuous_subtype_val).sub continuous_const
  have h1 : Continuous (fun p : AN.FloerSimplex 2 => p.val 1 - 2 / 3) :=
    ((continuous_apply 1).comp continuous_subtype_val).sub continuous_const
  exact (continuous_const.mul h0).max ((continuous_const.mul h1).max (continuous_const.mul (h0.sub h1)))

lemma simplexGauge_le_one (p : AN.FloerSimplex 2) : simplexGauge p ≤ 1 := by
  have h0 := (p.property.2 0).1
  have h1 := (p.property.2 1).2
  have h01 : p.val 0 ≤ p.val 1 := p.property.1 (by decide : (0 : Fin 2) ≤ 1)
  unfold simplexGauge triGauge
  apply max_le
  · linarith only [h0]
  · apply max_le
    · linarith only [h1]
    · linarith only [h01]

lemma simplexGauge_eq_one_iff (p : AN.FloerSimplex 2) :
    simplexGauge p = 1 ↔ p.val 0 = 0 ∨ p.val 1 = 1 ∨ p.val 0 = p.val 1 := by
  have h0 := (p.property.2 0).1
  have h1 := (p.property.2 1).2
  have h01 : p.val 0 ≤ p.val 1 := p.property.1 (by decide : (0 : Fin 2) ≤ 1)
  constructor
  · intro h
    by_contra hne
    push_neg at hne
    have hlt : simplexGauge p < 1 := by
      unfold simplexGauge triGauge
      apply max_lt
      · have : 0 < p.val 0 := lt_of_le_of_ne h0 hne.1.symm
        linarith only [this]
      · apply max_lt
        · have : p.val 1 < 1 := lt_of_le_of_ne h1 hne.2.1
          linarith only [this]
        · have : p.val 0 < p.val 1 := lt_of_le_of_ne h01 hne.2.2
          linarith only [this]
    linarith only [h, hlt]
  · intro h
    refine le_antisymm (simplexGauge_le_one p) ?_
    unfold simplexGauge triGauge
    rcases h with h | h | h
    · exact le_trans (by linarith only [h]) (le_max_left _ _)
    · exact le_trans (by linarith only [h]) ((le_max_left _ _).trans (le_max_right _ _))
    · exact le_trans (by linarith only [h]) ((le_max_right _ _).trans (le_max_right _ _))

/-- Inverse of `AN.sphereParam` on `ℂ`, mapping `ℂ` continuously into the open interior of
`AN.FloerSimplex 2`. -/
def sphereParamInv (z : ℂ) : AN.FloerSimplex 2 :=
  let m : ℝ := triGauge z.im z.re
  let q₀ : ℝ := z.im / (1 + m)
  let q₁ : ℝ := z.re / (1 + m)
  ⟨![q₀ + 1 / 3, q₁ + 2 / 3], by
    have hm : 0 ≤ m := triGauge_nonneg z.im z.re
    have hpos : 0 < 1 + m := by linarith only [hm]
    have h1 : -3 * z.im ≤ m := le_max_left _ _
    have h2 : 3 * z.re ≤ m := (le_max_left _ _).trans (le_max_right _ _)
    have h3 : 3 * (z.im - z.re) ≤ m := (le_max_right _ _).trans (le_max_right _ _)
    have hq0 : -3 * q₀ < 1 := by
      have : -3 * z.im < 1 + m := by linarith only [h1]
      change -3 * (z.im / (1 + m)) < 1
      rw [show -3 * (z.im / (1 + m)) = (-3 * z.im) / (1 + m) by ring]
      exact (div_lt_one hpos).mpr this
    have hq1 : 3 * q₁ < 1 := by
      have : 3 * z.re < 1 + m := by linarith only [h2]
      change 3 * (z.re / (1 + m)) < 1
      rw [show 3 * (z.re / (1 + m)) = (3 * z.re) / (1 + m) by ring]
      exact (div_lt_one hpos).mpr this
    have hq01 : 3 * (q₀ - q₁) < 1 := by
      have : 3 * (z.im - z.re) < 1 + m := by linarith only [h3]
      change 3 * (z.im / (1 + m) - z.re / (1 + m)) < 1
      rw [show 3 * (z.im / (1 + m) - z.re / (1 + m)) = (3 * (z.im - z.re)) / (1 + m) by ring]
      exact (div_lt_one hpos).mpr this
    constructor
    · intro i j hij
      fin_cases i
      · fin_cases j
        · exact le_rfl
        · change q₀ + 1 / 3 ≤ q₁ + 2 / 3
          linarith only [hq01]
      · fin_cases j
        · exact absurd hij (by decide)
        · exact le_rfl
    · intro i
      fin_cases i
      · simp; constructor <;> linarith only [hq0, hq1, hq01]
      · simp; constructor <;> linarith only [hq0, hq1, hq01]⟩

lemma continuous_sphereParamInv : Continuous sphereParamInv := by
  have hm_cont : Continuous (fun z : ℂ => triGauge z.im z.re) := by
    unfold triGauge
    exact (continuous_const.mul Complex.continuous_im).max
      ((continuous_const.mul Complex.continuous_re).max
        (continuous_const.mul (Complex.continuous_im.sub Complex.continuous_re)))
  have hden : ∀ z : ℂ, 1 + triGauge z.im z.re ≠ 0 := fun z => by
    have := triGauge_nonneg z.im z.re
    linarith only [this]
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  fin_cases i
  · change Continuous (fun z : ℂ => z.im / (1 + triGauge z.im z.re) + 1 / 3)
    exact (Complex.continuous_im.div (continuous_const.add hm_cont) hden).add continuous_const
  · change Continuous (fun z : ℂ => z.re / (1 + triGauge z.im z.re) + 2 / 3)
    exact (Complex.continuous_re.div (continuous_const.add hm_cont) hden).add continuous_const

lemma simplexGauge_sphereParamInv (z : ℂ) :
    simplexGauge (sphereParamInv z) = triGauge z.im z.re / (1 + triGauge z.im z.re) := by
  have hm : 0 ≤ triGauge z.im z.re := triGauge_nonneg z.im z.re
  have hpos : 0 < 1 + triGauge z.im z.re := by linarith only [hm]
  have hinv_nonneg : 0 ≤ (1 + triGauge z.im z.re)⁻¹ := inv_nonneg.mpr hpos.le
  unfold simplexGauge sphereParamInv
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, add_sub_cancel_right]
  rw [div_eq_inv_mul, div_eq_inv_mul, triGauge_smul hinv_nonneg, ← div_eq_inv_mul]

lemma sphereParamInv_sphereParam {p : AN.FloerSimplex 2} (hp : simplexGauge p < 1) :
    sphereParamInv (((p.val 1 - 2 / 3 : ℝ) + (p.val 0 - 1 / 3 : ℝ) * Complex.I) /
      ((1 - simplexGauge p : ℝ) : ℂ)) = p := by
  set q₀ := p.val 0 - 1 / 3
  set q₁ := p.val 1 - 2 / 3
  set l := simplexGauge p
  have hl : 0 < 1 - l := by linarith only [hp]
  have hinv : 0 ≤ (1 - l)⁻¹ := inv_nonneg.mpr hl.le
  set z : ℂ := ((q₁ : ℂ) + (q₀ : ℂ) * Complex.I) / ((1 - l : ℝ) : ℂ)
  have hz_re : z.re = q₁ / (1 - l) := by
    simp only [z, Complex.div_ofReal_re, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
      sub_self, add_zero]
  have hz_im : z.im = q₀ / (1 - l) := by
    simp only [z, Complex.div_ofReal_im, Complex.add_im, Complex.ofReal_im,
      Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero,
      add_zero, zero_add]
  have hm : triGauge z.im z.re = l / (1 - l) := by
    rw [hz_im, hz_re, div_eq_inv_mul, div_eq_inv_mul, triGauge_smul hinv, ← div_eq_inv_mul]
    rfl
  have h1m : 1 + triGauge z.im z.re = 1 / (1 - l) := by
    rw [hm]
    field_simp [hl.ne']
  apply Subtype.ext
  funext i
  fin_cases i
  · change z.im / (1 + triGauge z.im z.re) + 1 / 3 = p.val 0
    rw [h1m, hz_im]
    field_simp [hl.ne']
    ring
  · change z.re / (1 + triGauge z.im z.re) + 2 / 3 = p.val 1
    rw [h1m, hz_re]
    field_simp [hl.ne']
    ring

lemma coclosedCompact_complex_eq_cocompact : coclosedCompact ℂ = cocompact ℂ := by
  unfold coclosedCompact cocompact
  refine le_antisymm ?_ ?_
  · refine le_iInf fun s => le_iInf fun hs => ?_
    exact iInf_le_of_le s (iInf_le_of_le hs.isClosed (iInf_le _ hs))
  · refine le_iInf fun s => le_iInf fun _ => le_iInf fun hs => ?_
    exact iInf_le_of_le s (iInf_le _ hs)

lemma continuous_sphereParam : Continuous AN.sphereParam := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : simplexGauge p < 1
  · have hev : ∀ᶠ q in 𝓝 p, simplexGauge q < 1 :=
      (isOpen_lt continuous_simplexGauge continuous_const).mem_nhds hp
    let g : AN.FloerSimplex 2 → AN.RiemannSphere := fun q =>
      OnePoint.some (((q.val 1 - 2 / 3 : ℝ) + (q.val 0 - 1 / 3 : ℝ) * Complex.I) /
        ((1 - simplexGauge q : ℝ) : ℂ))
    have hg : ContinuousAt g p := by
      refine (OnePoint.continuous_coe.continuousAt).comp ?_
      refine ContinuousAt.div ?_ ?_ ?_
      · refine ContinuousAt.add ?_ (ContinuousAt.mul ?_ continuousAt_const)
        · exact (Complex.continuous_ofReal.comp
            (((continuous_apply 1).comp continuous_subtype_val).sub continuous_const)).continuousAt
        · exact (Complex.continuous_ofReal.comp
            (((continuous_apply 0).comp continuous_subtype_val).sub continuous_const)).continuousAt
      · exact (Complex.continuous_ofReal.comp (continuous_const.sub continuous_simplexGauge)).continuousAt
      · exact Complex.ofReal_ne_zero.mpr (by linarith only [hp])
    refine hg.congr ?_
    filter_upwards [hev] with q hq
    unfold AN.sphereParam
    exact (if_pos hq).symm
  · have hp1 : simplexGauge p = 1 := le_antisymm (simplexGauge_le_one p) (not_lt.mp hp)
    have hval : AN.sphereParam p = OnePoint.infty := by
      unfold AN.sphereParam
      exact if_neg (by change ¬ simplexGauge p < 1; exact hp)
    rw [ContinuousAt, hval, Filter.tendsto_def]
    intro s hs
    rw [OnePoint.nhds_infty_eq, coclosedCompact_complex_eq_cocompact, Filter.mem_sup,
      Filter.mem_map, Filter.mem_pure, Filter.mem_cocompact] at hs
    rcases hs with ⟨⟨K, hKc, hKsub⟩, hinf⟩
    obtain ⟨R, hR⟩ := hKc.isBounded.subset_closedBall (0 : ℂ)
    let R' : ℝ := max R 0
    have hR' : 0 ≤ R' := le_max_right R 0
    let δ : ℝ := max (1 / 2) (1 - 1 / (12 * (R' + 1)))
    have hδ : δ < 1 := by
      apply max_lt (by norm_num)
      have hpos : 0 < 12 * (R' + 1) := by linarith only [hR']
      have : 0 < 1 / (12 * (R' + 1)) := div_pos one_pos hpos
      linarith only [this]
    have hev : ∀ᶠ q in 𝓝 p, δ < simplexGauge q :=
      (isOpen_lt continuous_const continuous_simplexGauge).mem_nhds (by
        change δ < simplexGauge p
        rw [hp1]
        exact hδ)
    filter_upwards [hev] with q hq
    change (if simplexGauge q < 1 then
      OnePoint.some (((q.val 1 - 2 / 3 : ℝ) + (q.val 0 - 1 / 3 : ℝ) * Complex.I) /
        ((1 - simplexGauge q : ℝ) : ℂ))
      else OnePoint.infty) ∈ s
    by_cases hql : simplexGauge q < 1
    · rw [if_pos hql]
      apply hKsub
      intro hmem
      set q₀ := q.val 0 - 1 / 3
      set q₁ := q.val 1 - 2 / 3
      set z : ℂ := ((q₁ : ℂ) + (q₀ : ℂ) * Complex.I) / ((1 - simplexGauge q : ℝ) : ℂ)
      have hzb : ‖z‖ ≤ R' := by
        have h1 : z ∈ Metric.closedBall (0 : ℂ) R := hR hmem
        rw [Metric.mem_closedBall, dist_zero_right] at h1
        exact h1.trans (le_max_left R 0)
      have hnum : simplexGauge q / 6 ≤ ‖(q₁ : ℂ) + (q₀ : ℂ) * Complex.I‖ := by
        have h6 := triGauge_le_six_max q₀ q₁
        have hmax : max |q₀| |q₁| ≤ ‖(q₁ : ℂ) + (q₀ : ℂ) * Complex.I‖ := by
          set w : ℂ := (q₁ : ℂ) + (q₀ : ℂ) * Complex.I
          have hwre : w.re = q₁ := by simp [w]
          have hwim : w.im = q₀ := by simp [w]
          have hsq : ‖w‖ = Real.sqrt (w.re * w.re + w.im * w.im) := by
            rw [← Complex.normSq_apply]
            rfl
          apply max_le
          · rw [← hwim, ← Real.sqrt_sq_eq_abs, hsq]
            exact Real.sqrt_le_sqrt (by nlinarith only [mul_self_nonneg w.re])
          · rw [← hwre, ← Real.sqrt_sq_eq_abs, hsq]
            exact Real.sqrt_le_sqrt (by nlinarith only [mul_self_nonneg w.im])
        change triGauge q₀ q₁ / 6 ≤ _
        linarith only [h6, hmax]
      have hden_pos : 0 < 1 - simplexGauge q := by linarith only [hql]
      have hnorm_z : ‖z‖ = ‖(q₁ : ℂ) + (q₀ : ℂ) * Complex.I‖ / (1 - simplexGauge q) := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hden_pos.le]
      have hq_half : (1 / 2 : ℝ) < simplexGauge q := lt_of_le_of_lt (le_max_left _ _) hq
      have hq_R : 1 - 1 / (12 * (R' + 1)) < simplexGauge q := lt_of_le_of_lt (le_max_right _ _) hq
      have hden_lt : 1 - simplexGauge q < 1 / (12 * (R' + 1)) := by linarith only [hq_R]
      have hmul : (1 - simplexGauge q) * ‖z‖ = ‖(q₁ : ℂ) + (q₀ : ℂ) * Complex.I‖ := by
        rw [hnorm_z, mul_div_cancel₀ _ hden_pos.ne']
      have h12 : 12 * (R' + 1) > 0 := by linarith only [hR']
      have hprod : (1 - simplexGauge q) * R' < R' / (12 * (R' + 1)) := by
        by_cases hR0 : R' = 0
        · exfalso
          have hnz0 : ‖z‖ = 0 := le_antisymm (by rw [hR0] at hzb; exact hzb) (norm_nonneg _)
          rw [hnz0, mul_zero] at hmul
          linarith only [hq_half, hnum, hmul]
        · have hRpos : 0 < R' := lt_of_le_of_ne hR' (Ne.symm hR0)
          calc (1 - simplexGauge q) * R' < (1 / (12 * (R' + 1))) * R' :=
                mul_lt_mul_of_pos_right hden_lt hRpos
            _ = R' / (12 * (R' + 1)) := by ring
      have hRdiv : R' / (12 * (R' + 1)) < 1 / 12 := by
        rw [div_lt_div_iff₀ h12 (by norm_num : (0 : ℝ) < 12)]
        linarith only [hR']
      have hle : (1 - simplexGauge q) * ‖z‖ ≤ (1 - simplexGauge q) * R' :=
        mul_le_mul_of_nonneg_left hzb hden_pos.le
      linarith only [hq_half, hnum, hmul, hle, hprod, hRdiv]
    · rw [if_neg hql]
      exact hinf

lemma sphereParam_bdry {p : AN.FloerSimplex 2} (h : simplexGauge p = 1) :
    AN.sphereParam p = OnePoint.infty := by
  unfold AN.sphereParam
  exact if_neg (by change ¬ simplexGauge p < 1; linarith only [h])

end ImplicitAtlas.Full.HF.CapGroup
end
