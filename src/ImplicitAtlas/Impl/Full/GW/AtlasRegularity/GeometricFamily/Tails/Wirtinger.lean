import Mathlib

/-!
# The sharp Wirtinger inequality on the circle of length one

For a `C¹` map `v : ℝ → E` of period one with mean zero,
`(2π)² ∫₀¹ ‖v‖² ≤ ∫₀¹ ‖v'‖²`.  The proof is Parseval's identity together with
`ĉₙ(v') = 2πin ĉₙ(v)`.
-/

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Tails

open MeasureTheory Complex
open scoped InnerProductSpace Real

private lemma circle_parseval (f : ℝ → ℂ) (hper : Function.Periodic f 1) (hf : Continuous f) :
    HasSum (fun n : ℤ => ‖∫ x in (0:ℝ)..1, Complex.exp (2 * π * I * (-n : ℤ) * x) • f x‖ ^ 2)
      (∫ x in (0:ℝ)..1, ‖f x‖ ^ 2) := by
  haveI : Fact (0 < (1:ℝ)) := ⟨one_pos⟩
  let F : C(AddCircle (1:ℝ), ℂ) := ⟨hper.lift, continuous_coinduced_dom.2 hf⟩
  have hF : ∀ x : ℝ, F (x : AddCircle (1:ℝ)) = f x := fun x => rfl
  let G := ContinuousMap.toLp (E := ℂ) 2 (@AddCircle.haarAddCircle 1 _) ℂ F
  have hc : ∀ n : ℤ, fourierCoeff (G : AddCircle (1:ℝ) → ℂ) n =
      ∫ x in (0:ℝ)..1, Complex.exp (2 * π * I * (-n : ℤ) * x) • f x := by
    intro n
    rw [fourierCoeff_toLp, fourierCoeff_eq_intervalIntegral _ n 0, zero_add, div_one, one_smul]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [fourier_coe_apply, hF, ofReal_one, div_one]
  have hnorm : ∫ t : AddCircle (1:ℝ), ‖G t‖ ^ 2 ∂AddCircle.haarAddCircle
      = ∫ x in (0:ℝ)..1, ‖f x‖ ^ 2 := by
    have h1 : ∫ t : AddCircle (1:ℝ), ‖G t‖ ^ 2 ∂AddCircle.haarAddCircle
        = ∫ t : AddCircle (1:ℝ), ‖F t‖ ^ 2 ∂AddCircle.haarAddCircle := by
      apply integral_congr_ae
      filter_upwards [ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (𝕜 := ℂ)
        (@AddCircle.haarAddCircle 1 _) F] with t ht
      rw [ht]
    have h2 : (volume : Measure (AddCircle (1:ℝ))) = AddCircle.haarAddCircle := by
      rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
    have h3 := AddCircle.intervalIntegral_preimage 1 0 (fun t => ‖F t‖ ^ 2)
    rw [zero_add, h2] at h3
    rw [h1, ← h3]
    rfl
  have hs := lp.hasSum_norm (p := 2) (by norm_num) (fourierBasis.repr G)
  have hsum : Summable (fun n : ℤ => ‖fourierCoeff (G : AddCircle (1:ℝ) → ℂ) n‖ ^ 2) := by
    refine hs.summable.congr fun n => ?_
    rw [fourierBasis_repr, ENNReal.toReal_ofNat, Real.rpow_two]
  have := hsum.hasSum
  rw [tsum_sq_fourierCoeff, hnorm] at this
  simpa only [hc] using this

private lemma wirtingerC (f f' : ℝ → ℂ) (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : Continuous f')
    (hper : Function.Periodic f 1) (hmean : ∫ x in (0:ℝ)..1, f x = 0) :
    (2 * π) ^ 2 * ∫ x in (0:ℝ)..1, ‖f x‖ ^ 2 ≤ ∫ x in (0:ℝ)..1, ‖f' x‖ ^ 2 := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  have hper' : Function.Periodic f' 1 := by
    intro x
    have h1 : HasDerivAt (fun y => f (y + 1)) (f' (x + 1)) x := (hf (x+1)).comp_add_const x 1
    have h2 : (fun y => f (y + 1)) = f := funext hper
    rw [h2] at h1
    exact h1.unique (hf x)
  have hA := (circle_parseval f hper hfc).mul_left ((2 * π) ^ 2)
  have hB := circle_parseval f' hper' hf'
  refine hasSum_le (fun n => ?_) hA hB
  rcases eq_or_ne n 0 with rfl | hn
  · have h0 : (∫ x in (0:ℝ)..1, Complex.exp (2 * π * I * (-0 : ℤ) * x) • f x) = 0 := by
      simpa using hmean
    rw [h0, norm_zero]
    simp
  · have h01 : (0:ℝ) < 1 := one_pos
    have key := fourierCoeffOn_of_hasDerivAt h01 (f := f) (f' := f') hn (fun x _ => hf x)
      (hf'.intervalIntegrable 0 1)
    have h10 : f 1 = f 0 := by simpa using hper 0
    rw [h10, sub_self, mul_zero, zero_sub, fourierCoeffOn_eq_integral,
      fourierCoeffOn_eq_integral] at key
    simp only [fourier_coe_apply, sub_zero, ofReal_one, ofReal_zero, div_one, one_smul,
      one_mul] at key
    set c := ∫ x in (0:ℝ)..1, Complex.exp (2 * π * I * (-n : ℤ) * x) • f x with hc
    set d := ∫ x in (0:ℝ)..1, Complex.exp (2 * π * I * (-n : ℤ) * x) • f' x with hd
    have hnC : (n : ℂ) ≠ 0 := Int.cast_ne_zero.2 hn
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    have hdc : d = (2 * π * I * n) * c := by
      rw [key]
      field_simp [hnC, hπ, I_ne_zero]
    have hnn : (1:ℝ) ≤ ‖(n:ℂ)‖ := by
      rw [Complex.norm_intCast]; exact_mod_cast Int.one_le_abs hn
    have hdn : ‖d‖ = 2 * π * ‖(n:ℂ)‖ * ‖c‖ := by
      rw [hdc]
      simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos, RCLike.norm_ofNat]
    have hle : 2 * π * ‖c‖ ≤ 2 * π * ‖(n:ℂ)‖ * ‖c‖ :=
      mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (by positivity) hnn) (norm_nonneg _)
    calc (2 * π) ^ 2 * ‖c‖ ^ 2 = (2 * π * ‖c‖) ^ 2 := by ring
      _ ≤ (2 * π * ‖(n:ℂ)‖ * ‖c‖) ^ 2 := pow_le_pow_left₀ (by positivity) hle 2
      _ = ‖d‖ ^ 2 := by rw [hdn]

/-- **Wirtinger's inequality** for maps of period one with mean zero. -/
theorem wirtinger {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (v v' : ℝ → E) (hv : ∀ x, HasDerivAt v (v' x) x)
    (hv' : Continuous v') (hper : Function.Periodic v 1)
    (hmean : ∫ x in (0:ℝ)..1, v x = 0) :
    (2 * π) ^ 2 * ∫ x in (0:ℝ)..1, ‖v x‖ ^ 2 ≤ ∫ x in (0:ℝ)..1, ‖v' x‖ ^ 2 := by
  have hvc : Continuous v := continuous_iff_continuousAt.2 fun x => (hv x).continuousAt
  let b := stdOrthonormalBasis ℝ E
  let L : Fin (Module.finrank ℝ E) → E →L[ℝ] ℝ := fun i => innerSL ℝ (b i)
  have hsq : ∀ y : E, ‖y‖ ^ 2 = ∑ i, ‖((L i y : ℝ) : ℂ)‖ ^ 2 := by
    intro y
    rw [← b.repr.norm_map y, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [b.repr_apply_apply, Complex.norm_real]
    rfl
  have hint : ∀ w : ℝ → E, Continuous w →
      ∫ x in (0:ℝ)..1, ‖w x‖ ^ 2 = ∑ i, ∫ x in (0:ℝ)..1, ‖((L i (w x) : ℝ) : ℂ)‖ ^ 2 := by
    intro w hw
    rw [← intervalIntegral.integral_finset_sum]
    · exact intervalIntegral.integral_congr fun x _ => hsq (w x)
    · intro i _
      exact ((Complex.continuous_ofReal.comp ((L i).continuous.comp hw)).norm.pow 2
        ).intervalIntegrable _ _
  rw [hint v hvc, hint v' hv', Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  refine wirtingerC (fun x => ((L i (v x) : ℝ) : ℂ)) (fun x => ((L i (v' x) : ℝ) : ℂ))
    (fun x => ((L i).hasFDerivAt.comp_hasDerivAt x (hv x)).ofReal_comp)
    (Complex.continuous_ofReal.comp ((L i).continuous.comp hv'))
    (fun x => by simp only [hper x]) ?_
  rw [intervalIntegral.integral_ofReal,
    (L i).intervalIntegral_comp_comm (hvc.intervalIntegrable 0 1), hmean, map_zero,
    ofReal_zero]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Tails
