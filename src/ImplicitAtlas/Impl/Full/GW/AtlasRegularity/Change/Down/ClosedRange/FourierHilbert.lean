import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange.FourierHilbertAux

/-!
Fourier multiplier identities for the damped Hilbert kernel and 2D Riesz transforms `rieszReg ε j`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange

open MeasureTheory Set Filter Topology Real

/-- Fourier transform of the damped Hilbert kernel `(u / (π (u² + ε²))) * (R² / (u² + R²))`. -/
lemma fourierIntegral_hilbertKernel_damped {ε R : ℝ} (hε : 0 < ε) (hεR : ε < R) (τ : ℝ) :
    ∫ u : ℝ, Complex.exp (-(2 * Real.pi * Complex.I * (u * τ : ℝ))) *
      (((Real.pi⁻¹ * (u / (u ^ 2 + ε ^ 2)) * (R ^ 2 / (u ^ 2 + R ^ 2))) : ℝ) : ℂ) =
      (((R ^ 2 / (R ^ 2 - ε ^ 2)) : ℝ) : ℂ) * (hilbertMult ε τ - hilbertMult R τ) := by
  have hR : 0 < R := lt_trans hε hεR
  have hdiff_pos : 0 < R ^ 2 - ε ^ 2 := by nlinarith
  have hg_int : Integrable (fun x : ℝ => hilbertMult ε x - hilbertMult R x) volume :=
    (integrable_hilbertMult hε).sub (integrable_hilbertMult hR)
  have hg_inv := fourierIntegralInv_hilbertMult_sub hε hR
  have hinv_int := integrable_fourierIntegralInv_hilbertMult_sub hε hεR
  have hfi_int : Integrable (Real.fourierIntegral (fun x : ℝ => hilbertMult ε x - hilbertMult R x)) volume := by
    have hEq : Real.fourierIntegral (fun x : ℝ => hilbertMult ε x - hilbertMult R x) =
        fun u => Real.fourierIntegralInv (fun x : ℝ => hilbertMult ε x - hilbertMult R x) (-u) := by
      ext u; rw [Real.fourierIntegral_eq, Real.fourierIntegralInv_eq]
      congr 1; ext v; simp [inner_neg_right]
    rw [hEq]; exact hinv_int.comp_neg
  have hinv_eq : Real.fourierIntegral (Real.fourierIntegralInv (fun x : ℝ => hilbertMult ε x - hilbertMult R x)) τ =
      hilbertMult ε τ - hilbertMult R τ :=
    hg_int.fourier_inversion_inv hfi_int continuous_hilbertMult_sub.continuousAt
  have hkernel : ∀ u : ℝ,
      Real.pi⁻¹ * (u / (u ^ 2 + ε ^ 2)) * (R ^ 2 / (u ^ 2 + R ^ 2)) =
      (R ^ 2 / (R ^ 2 - ε ^ 2)) * (Real.pi⁻¹ * (u / (u ^ 2 + ε ^ 2) - u / (u ^ 2 + R ^ 2))) := fun u => by
    have hd1 : u ^ 2 + ε ^ 2 ≠ 0 := by positivity
    have hd2 : u ^ 2 + R ^ 2 ≠ 0 := by positivity
    field_simp [hd1, hd2, hdiff_pos.ne']; ring
  have hint_eq : ∫ u : ℝ, Complex.exp (-(2 * Real.pi * Complex.I * (u * τ : ℝ))) *
        (((Real.pi⁻¹ * (u / (u ^ 2 + ε ^ 2)) * (R ^ 2 / (u ^ 2 + R ^ 2))) : ℝ) : ℂ) =
      (((R ^ 2 / (R ^ 2 - ε ^ 2)) : ℝ) : ℂ) *
        Real.fourierIntegral (Real.fourierIntegralInv (fun x : ℝ => hilbertMult ε x - hilbertMult R x)) τ := by
    rw [Real.fourierIntegral_eq, ← integral_mul_left]
    congr 1; ext u
    rw [hkernel u, hg_inv u, Circle.smul_def, Real.fourierChar_apply, RCLike.inner_apply,
      conj_trivial, smul_eq_mul, Complex.ofReal_mul]
    have hexp : Complex.exp (-(2 * Real.pi * Complex.I * ((u : ℂ) * (τ : ℂ)))) =
        Complex.exp (((2 * Real.pi * -(u * τ) : ℝ) : ℂ) * Complex.I) := by
      congr 1; push_cast; ring
    rw [hexp, Complex.ofReal_mul (R ^ 2 / (R ^ 2 - ε ^ 2))]; ring
  rw [hint_eq, hinv_eq]

/-- Fourier multiplier of the regularized 2D Riesz transform `rieszReg ε j`. -/
def rieszMult (ε : ℝ) (j : Fin 2) (ξ : ℝ × ℝ) : ℂ :=
  (2 : ℂ)⁻¹ * ∫ θ in Icc 0 Real.pi,
    (rieszWeight j θ : ℂ) * hilbertMult ε (ξ.1 * Real.cos θ + ξ.2 * Real.sin θ)

lemma rieszMult_norm_le {ε : ℝ} (hε : 0 < ε) (j : Fin 2) (ξ : ℝ × ℝ) :
    ‖rieszMult ε j ξ‖ ≤ Real.pi / 2 := by
  unfold rieszMult; rw [norm_mul, norm_inv, Complex.norm_ofNat]
  calc (2 : ℝ)⁻¹ * ‖∫ θ in Icc 0 Real.pi,
        (rieszWeight j θ : ℂ) * hilbertMult ε (ξ.1 * Real.cos θ + ξ.2 * Real.sin θ)‖
      ≤ (2 : ℝ)⁻¹ * ∫ θ in Icc 0 Real.pi,
        ‖(rieszWeight j θ : ℂ) * hilbertMult ε (ξ.1 * Real.cos θ + ξ.2 * Real.sin θ)‖ := by
          gcongr; exact norm_integral_le_integral_norm _
    _ ≤ (2 : ℝ)⁻¹ * ∫ _ in Icc 0 Real.pi, (1 : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
            ((integrableOn_const (C := (1 : ℝ)) (s := Icc 0 Real.pi) (μ := (volume : Measure ℝ))).mpr (Or.inr measure_Icc_lt_top))
            (ae_of_all _ fun θ => ?_)
          dsimp only; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hw : |rieszWeight j θ| ≤ 1 := by
            unfold rieszWeight; split_ifs <;> [exact Real.abs_cos_le_one θ; exact Real.abs_sin_le_one θ]
          exact mul_le_one₀ hw (norm_nonneg _) (hilbertMult_norm_le hε _)
    _ = Real.pi / 2 := by simp [Real.volume_Icc, ENNReal.toReal_ofReal Real.pi_pos.le]; ring

/-- Elementary trigonometric identity for the limit of `rieszMult ε j ξ` as `ε → 0⁺`. -/
lemma integral_rieszWeight_sign_cos (α : ℝ) (j : Fin 2) :
    (2 : ℝ)⁻¹ * ∫ θ in Icc 0 Real.pi,
      rieszWeight j θ * (if 0 < Real.cos (θ - α) then (1 : ℝ) else if Real.cos (θ - α) < 0 then -1 else 0) =
      if j = 0 then Real.cos α else Real.sin α := by
  let sgn : ℝ → ℝ := fun y => if 0 < y then 1 else if y < 0 then -1 else 0
  let F : ℝ → ℝ := fun θ => rieszWeight j θ * sgn (Real.cos (θ - α))
  have hper : Function.Periodic F Real.pi := fun θ => by
    simp only [F, sgn, rieszWeight]
    have hcos : Real.cos (θ + Real.pi - α) = -Real.cos (θ - α) := by
      rw [show θ + Real.pi - α = (θ - α) + Real.pi by ring, Real.cos_add_pi]
    rw [hcos]; split_ifs <;> simp [Real.cos_add_pi, Real.sin_add_pi] <;> linarith
  have hEq_int : ∫ θ in Icc 0 Real.pi, F θ = ∫ θ in (0 : ℝ)..(0 + Real.pi), F θ := by
    rw [zero_add, intervalIntegral.integral_of_le Real.pi_pos.le, MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [hEq_int, hper.intervalIntegral_add_eq 0 (α - Real.pi / 2),
    show α - Real.pi / 2 + Real.pi = α + Real.pi / 2 by ring]
  have hagree : ∫ θ in (α - Real.pi / 2)..(α + Real.pi / 2), F θ =
      ∫ θ in (α - Real.pi / 2)..(α + Real.pi / 2), rieszWeight j θ := by
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ θ : ℝ ∂volume, θ ≠ α + Real.pi / 2 := by rw [ae_iff]; simp
    filter_upwards [hne] with θ h2 hmem
    rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hmem
    have hlt2 : θ - α < Real.pi / 2 := by
      rcases lt_or_eq_of_le hmem.2 with h | h
      · linarith
      · exact absurd h h2
    simp [F, sgn, Real.cos_pos_of_mem_Ioo ⟨by linarith [hmem.1], hlt2⟩]
  rw [hagree]; unfold rieszWeight
  split_ifs
  · rw [integral_cos, Real.sin_add_pi_div_two, Real.sin_sub_pi_div_two]; ring
  · rw [integral_sin, Real.cos_sub_pi_div_two, Real.cos_add_pi_div_two]; ring

/-- Pointwise limit `rieszMult ε j ξ → -i ξ_j / |ξ|` as `ε → 0⁺` for `ξ ≠ 0`. -/
lemma rieszMult_tendsto {ξ : ℝ × ℝ} (hξ : ξ ≠ 0) (j : Fin 2) :
    Tendsto (fun ε : ℝ => rieszMult ε j ξ) (𝓝[>] 0)
      (𝓝 (-Complex.I * (((if j = 0 then ξ.1 else ξ.2) / Real.sqrt (ξ.1 ^ 2 + ξ.2 ^ 2) : ℝ) : ℂ))) := by
  let r : ℝ := Real.sqrt (ξ.1 ^ 2 + ξ.2 ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by
    by_contra hle; push_neg at hle
    exact hξ (show ξ = (0, 0) from Prod.ext (by dsimp; nlinarith [sq_nonneg ξ.1, sq_nonneg ξ.2])
      (by dsimp; nlinarith [sq_nonneg ξ.1, sq_nonneg ξ.2])))
  let z : ℂ := ⟨ξ.1, ξ.2⟩
  have hz_ne : z ≠ 0 := fun h => hξ (show ξ = (0, 0) from Prod.ext (congr_arg Complex.re h) (congr_arg Complex.im h))
  let α : ℝ := Complex.arg z
  have hnorm_z : ‖z‖ = r := by
    rw [Complex.norm_eq_abs, Complex.abs_apply, Complex.normSq_apply]; simp [z, r, sq]
  have hcos_α : Real.cos α = ξ.1 / r := by rw [← hnorm_z]; exact Complex.cos_arg hz_ne
  have hsin_α : Real.sin α = ξ.2 / r := by rw [← hnorm_z]; exact Complex.sin_arg z
  have hdot : ∀ θ : ℝ, ξ.1 * Real.cos θ + ξ.2 * Real.sin θ = r * Real.cos (θ - α) := fun θ => by
    rw [Real.cos_sub, hcos_α, hsin_α]; field_simp [hr_pos.ne']; ring
  let sgn : ℝ → ℝ := fun y => if 0 < y then 1 else if y < 0 then -1 else 0
  let limF : ℝ → ℂ := fun θ => -Complex.I * ((rieszWeight j θ * sgn (Real.cos (θ - α)) : ℝ) : ℂ)
  have hlim_val : (2 : ℂ)⁻¹ * ∫ θ in Icc 0 Real.pi, limF θ =
      -Complex.I * (((if j = 0 then ξ.1 else ξ.2) / r : ℝ) : ℂ) := by
    have hEq : ∫ θ in Icc 0 Real.pi, limF θ =
        -Complex.I * ((∫ θ in Icc 0 Real.pi, rieszWeight j θ * sgn (Real.cos (θ - α)) : ℝ) : ℂ) := by
      dsimp only [limF]; rw [integral_mul_left]
      have hreal_int : Integrable (fun θ : ℝ => rieszWeight j θ * sgn (Real.cos (θ - α)))
          (volume.restrict (Icc 0 Real.pi)) := by
        refine ((integrableOn_const (C := (1 : ℝ)) (s := Icc 0 Real.pi) (μ := (volume : Measure ℝ))).mpr
          (Or.inr measure_Icc_lt_top)).mono' ?_ (ae_of_all _ fun θ => ?_)
        · have hw : Measurable (rieszWeight j) :=
            (by unfold rieszWeight; split_ifs <;> [exact Real.continuous_cos; exact Real.continuous_sin] : Continuous (rieszWeight j)).measurable
          have hs : Measurable (fun θ : ℝ => sgn (Real.cos (θ - α))) :=
            (Measurable.ite measurableSet_Ioi measurable_const
              (Measurable.ite measurableSet_Iio measurable_const measurable_const)).comp
              (Real.continuous_cos.comp (continuous_id.sub continuous_const)).measurable
          exact (hw.mul hs).aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_mul]
          have hw : |rieszWeight j θ| ≤ 1 := by
            unfold rieszWeight; split_ifs <;> [exact Real.abs_cos_le_one θ; exact Real.abs_sin_le_one θ]
          have hs : |sgn (Real.cos (θ - α))| ≤ 1 := by dsimp [sgn]; split_ifs <;> norm_num
          exact mul_le_one₀ hw (abs_nonneg _) hs
      have hof : ∫ θ in Icc 0 Real.pi, ((rieszWeight j θ * sgn (Real.cos (θ - α)) : ℝ) : ℂ) =
          ((∫ θ in Icc 0 Real.pi, rieszWeight j θ * sgn (Real.cos (θ - α)) : ℝ) : ℂ) :=
        Complex.ofRealCLM.integral_comp_comm hreal_int
      rw [hof]
    rw [hEq, show (2 : ℂ)⁻¹ * (-Complex.I * ((∫ θ in Icc 0 Real.pi,
        rieszWeight j θ * sgn (Real.cos (θ - α)) : ℝ) : ℂ)) =
        -Complex.I * (((2 : ℝ)⁻¹ * ∫ θ in Icc 0 Real.pi,
          rieszWeight j θ * sgn (Real.cos (θ - α)) : ℝ) : ℂ) by push_cast; ring,
      integral_rieszWeight_sign_cos α j]
    split_ifs <;> [rw [hcos_α]; rw [hsin_α]]
  rw [← hlim_val]
  refine tendsto_const_nhds.mul (tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ ?_ ?_ ?_)
  · refine eventually_of_mem self_mem_nhdsWithin fun ε _ => ?_
    have hw_cont : Continuous (fun θ : ℝ => (rieszWeight j θ : ℂ)) :=
      Complex.continuous_ofReal.comp (by unfold rieszWeight; split_ifs <;> [exact Real.continuous_cos; exact Real.continuous_sin])
    exact hw_cont.aestronglyMeasurable.mul
      ((measurable_hilbertMult ε).comp
        ((continuous_const.mul Real.continuous_cos).add (continuous_const.mul Real.continuous_sin)).measurable).aestronglyMeasurable
  · refine eventually_of_mem self_mem_nhdsWithin fun ε hε => ae_of_all _ fun θ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hw : |rieszWeight j θ| ≤ 1 := by
      unfold rieszWeight; split_ifs <;> [exact Real.abs_cos_le_one θ; exact Real.abs_sin_le_one θ]
    exact mul_le_one₀ hw (norm_nonneg _) (hilbertMult_norm_le hε _)
  · exact (integrableOn_const (C := (1 : ℝ)) (s := Icc 0 Real.pi) (μ := (volume : Measure ℝ))).mpr (Or.inr measure_Icc_lt_top)
  · have hzero_ae : ∀ᵐ θ : ℝ ∂(volume.restrict (Icc 0 Real.pi)), Real.cos (θ - α) ≠ 0 := by
      have hcount : Set.Countable {θ : ℝ | Real.cos (θ - α) = 0} := by
        refine (Set.countable_iUnion fun k : ℤ =>
          Set.countable_singleton (α + (2 * (k : ℝ) + 1) * Real.pi / 2)).mono fun θ hθ => ?_
        obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp hθ
        exact Set.mem_iUnion.mpr ⟨k, by simp; linarith⟩
      rw [ae_iff]; exact measure_mono_null (fun _ h => by simpa using h)
        (le_antisymm ((Measure.restrict_apply_le _ _).trans_eq (hcount.measure_zero volume)) (zero_le _))
    filter_upwards [hzero_ae] with θ hne
    have hsgn_eq : (if 0 < ξ.1 * Real.cos θ + ξ.2 * Real.sin θ then (1 : ℂ)
        else if ξ.1 * Real.cos θ + ξ.2 * Real.sin θ < 0 then (-1 : ℂ) else 0) =
        ((sgn (Real.cos (θ - α)) : ℝ) : ℂ) := by
      rw [hdot θ]; simp only [sgn]
      rcases lt_or_gt_of_ne hne with h | h
      · have h1 : r * Real.cos (θ - α) < 0 := mul_neg_of_pos_of_neg hr_pos h
        simp [h, not_lt.mpr h.le, h1, not_lt.mpr h1.le]
      · have h1 : 0 < r * Real.cos (θ - α) := mul_pos hr_pos h; simp [h, h1]
    have hlim_eq : limF θ = (rieszWeight j θ : ℂ) *
        (-Complex.I * ((sgn (Real.cos (θ - α)) : ℝ) : ℂ) * Complex.exp (0 : ℂ)) := by
      simp only [limF, Complex.exp_zero, mul_one]; push_cast; ring
    rw [hlim_eq]; simp_rw [hilbertMult, hsgn_eq]
    refine tendsto_const_nhds.mul (tendsto_const_nhds.mul ?_)
    have hc : Continuous (fun ε : ℝ => -(2 * Real.pi * ε * |ξ.1 * Real.cos θ + ξ.2 * Real.sin θ|)) :=
      ((continuous_const.mul continuous_id).mul continuous_const).neg
    have hreal : Tendsto (fun ε : ℝ => -(2 * Real.pi * ε * |ξ.1 * Real.cos θ + ξ.2 * Real.sin θ|))
        (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    exact (Complex.continuous_exp.tendsto 0).comp ((Complex.continuous_ofReal.tendsto 0).comp hreal)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange

end
