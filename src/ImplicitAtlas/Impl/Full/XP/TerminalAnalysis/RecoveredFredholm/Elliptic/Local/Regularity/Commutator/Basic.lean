import ImplicitAtlas.Specs.Full.EL.EllipticLocal
import ImplicitAtlas.Impl.Full.EL.SobolevChartEmbedding.Mollifier

/-!
# Commutator of a convolution kernel with a Lipschitz coefficient

The localization step in the interior regularity of a first order elliptic system with variable
coefficients (Pardon, arXiv:1309.2370v6, B.5.2 and (B.5.8)): moment bounds for the standard
mollifier and its derivative, and the Schur test for the commutator of a convolution operator
with a Lipschitz matrix coefficient (Friedrichs).
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Commutator

open MeasureTheory Filter
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.Mollifier

/-- Change of variables for the dilation of the plane. -/
private theorem integral_dilation (F : PlaneCoord → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∫ z, F (ε⁻¹ • z) ∂volume = ε ^ 2 * ∫ w, F w ∂volume := by
  rw [Measure.integral_comp_inv_smul_of_nonneg volume F hε.le, finrank_euclideanSpace_fin,
    smul_eq_mul]

/-- The derivative of the rescaled mollifier. -/
private theorem fderiv_mollKer_apply (ε : ℝ) (z v : PlaneCoord) :
    fderiv ℝ (mollKer ε) z v = ε⁻¹ ^ 3 * fderiv ℝ planeMollifier (ε⁻¹ • z) v := by
  have h1 : HasFDerivAt (fun x : PlaneCoord => ε⁻¹ • x)
      (ε⁻¹ • ContinuousLinearMap.id ℝ PlaneCoord) z :=
    (hasFDerivAt_id z).const_smul ε⁻¹
  have h2 : HasFDerivAt planeMollifier (fderiv ℝ planeMollifier (ε⁻¹ • z)) (ε⁻¹ • z) :=
    ((planeMollifier_contDiff 1).differentiable (by norm_num) _).hasFDerivAt
  have h3 := (h2.comp z h1).const_mul (ε⁻¹ ^ 2)
  have h4 : HasFDerivAt (mollKer ε)
      ((ε⁻¹ ^ 2) • (fderiv ℝ planeMollifier (ε⁻¹ • z)).comp
        (ε⁻¹ • ContinuousLinearMap.id ℝ PlaneCoord)) z := h3
  rw [h4.fderiv]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, _root_.map_smul, smul_eq_mul]
  ring

/-- Uniform first moments, in `L^1` and `L^2`, of the mollifier and of its derivative. -/
theorem kernelMoments : ∃ C : ℝ, 0 < C ∧ ∀ (v : PlaneCoord) (ε : ℝ), 0 < ε → ε ≤ 1 →
    (∫ z, ‖z‖ * |mollKer ε z| ∂volume ≤ C) ∧
    (∫ z, (‖z‖ * |mollKer ε z|) ^ 2 ∂volume ≤ C) ∧
    (∫ z, ‖z‖ * |fderiv ℝ (mollKer ε) z v| ∂volume ≤ C * ‖v‖) ∧
    (∫ z, (‖z‖ * |fderiv ℝ (mollKer ε) z v|) ^ 2 ∂volume ≤ C * ‖v‖ ^ 2 * ε⁻¹ ^ 2) := by
  have hρc : Continuous planeMollifier := (planeMollifier_contDiff 0).continuous
  have hρs : HasCompactSupport planeMollifier := planeMollifier_compactSupport
  have hDc : Continuous (fderiv ℝ planeMollifier) :=
    (planeMollifier_contDiff 1).continuous_fderiv (by norm_num)
  have hDs : HasCompactSupport (fderiv ℝ planeMollifier) := hρs.fderiv ℝ
  have hΦc : Continuous (fun w : PlaneCoord => ‖w‖ * planeMollifier w) := continuous_norm.mul hρc
  have hΦs : HasCompactSupport (fun w : PlaneCoord => ‖w‖ * planeMollifier w) :=
    HasCompactSupport.mul_left (f := fun w : PlaneCoord => ‖w‖) hρs
  have hΨc : Continuous (fun w : PlaneCoord => ‖w‖ * ‖fderiv ℝ planeMollifier w‖) :=
    continuous_norm.mul hDc.norm
  have hΨs : HasCompactSupport (fun w : PlaneCoord => ‖w‖ * ‖fderiv ℝ planeMollifier w‖) :=
    HasCompactSupport.mul_left (f := fun w : PlaneCoord => ‖w‖) hDs.norm
  have i1 : Integrable (fun w : PlaneCoord => ‖w‖ * planeMollifier w) volume :=
    hΦc.integrable_of_hasCompactSupport hΦs
  have i2 : Integrable (fun w : PlaneCoord => (‖w‖ * planeMollifier w) ^ 2) volume := by
    simp only [pow_two (_ * planeMollifier _)]
    exact (hΦc.mul hΦc).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left (f := fun w : PlaneCoord => ‖w‖ * planeMollifier w) hΦs)
  have i3 : Integrable (fun w : PlaneCoord => ‖w‖ * ‖fderiv ℝ planeMollifier w‖) volume :=
    hΨc.integrable_of_hasCompactSupport hΨs
  have i4 : Integrable (fun w : PlaneCoord => (‖w‖ * ‖fderiv ℝ planeMollifier w‖) ^ 2)
      volume := by
    simp only [pow_two (_ * ‖fderiv ℝ planeMollifier _‖)]
    exact (hΨc.mul hΨc).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left
        (f := fun w : PlaneCoord => ‖w‖ * ‖fderiv ℝ planeMollifier w‖) hΨs)
  obtain ⟨I1, hI1⟩ : ∃ I : ℝ, I = ∫ w : PlaneCoord, ‖w‖ * planeMollifier w ∂volume := ⟨_, rfl⟩
  obtain ⟨I2, hI2⟩ : ∃ I : ℝ, I = ∫ w : PlaneCoord, (‖w‖ * planeMollifier w) ^ 2 ∂volume :=
    ⟨_, rfl⟩
  obtain ⟨I3, hI3⟩ : ∃ I : ℝ, I = ∫ w : PlaneCoord, ‖w‖ * ‖fderiv ℝ planeMollifier w‖ ∂volume :=
    ⟨_, rfl⟩
  obtain ⟨I4, hI4⟩ : ∃ I : ℝ,
      I = ∫ w : PlaneCoord, (‖w‖ * ‖fderiv ℝ planeMollifier w‖) ^ 2 ∂volume := ⟨_, rfl⟩
  have h1 : 0 ≤ I1 := hI1 ▸ integral_nonneg fun w =>
    mul_nonneg (norm_nonneg _) (planeMollifier_nonneg _)
  have h2 : 0 ≤ I2 := hI2 ▸ integral_nonneg fun w => sq_nonneg _
  have h3 : 0 ≤ I3 := hI3 ▸ integral_nonneg fun w => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have h4 : 0 ≤ I4 := hI4 ▸ integral_nonneg fun w => sq_nonneg _
  refine ⟨I1 + I2 + I3 + I4 + 1, by linarith, fun v ε hε hε1 => ?_⟩
  have hεi : 0 < ε⁻¹ := inv_pos.2 hε
  have hmul : ε⁻¹ * ε = 1 := inv_mul_cancel₀ hε.ne'
  have hnorm : ∀ z : PlaneCoord, ‖ε⁻¹ • z‖ = ε⁻¹ * ‖z‖ := fun z => by
    rw [norm_smul, Real.norm_of_nonneg hεi.le]
  have e1 : ∀ z : PlaneCoord, ‖z‖ * |mollKer ε z|
      = ε⁻¹ * (‖ε⁻¹ • z‖ * planeMollifier (ε⁻¹ • z)) := by
    intro z
    rw [abs_of_nonneg (mollKer_nonneg ε z), hnorm]
    unfold mollKer
    ring
  have e3 : ∀ z : PlaneCoord, ‖z‖ * |fderiv ℝ (mollKer ε) z v|
      ≤ (ε⁻¹ ^ 2 * ‖v‖) * (‖ε⁻¹ • z‖ * ‖fderiv ℝ planeMollifier (ε⁻¹ • z)‖) := by
    intro z
    rw [fderiv_mollKer_apply, abs_mul, abs_of_nonneg (pow_nonneg hεi.le 3), hnorm]
    have h := (fderiv ℝ planeMollifier (ε⁻¹ • z)).le_opNorm v
    rw [Real.norm_eq_abs] at h
    have h' := mul_le_mul_of_nonneg_left h
      (mul_nonneg (norm_nonneg z) (pow_nonneg hεi.le 3))
    calc ‖z‖ * (ε⁻¹ ^ 3 * |fderiv ℝ planeMollifier (ε⁻¹ • z) v|)
        = ‖z‖ * ε⁻¹ ^ 3 * |fderiv ℝ planeMollifier (ε⁻¹ • z) v| := by ring
      _ ≤ ‖z‖ * ε⁻¹ ^ 3 * (‖fderiv ℝ planeMollifier (ε⁻¹ • z)‖ * ‖v‖) := h'
      _ = (ε⁻¹ ^ 2 * ‖v‖) * (ε⁻¹ * ‖z‖ * ‖fderiv ℝ planeMollifier (ε⁻¹ • z)‖) := by ring
  have hv : 0 ≤ ‖v‖ := norm_nonneg v
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [e1]
    rw [integral_mul_left, integral_dilation (fun w => ‖w‖ * planeMollifier w) hε, ← hI1]
    have h : ε⁻¹ * (ε ^ 2 * I1) = ε * I1 := by
      calc ε⁻¹ * (ε ^ 2 * I1) = (ε⁻¹ * ε) * (ε * I1) := by ring
        _ = ε * I1 := by rw [hmul, one_mul]
    rw [h]
    have := mul_le_mul_of_nonneg_right hε1 h1
    linarith
  · have e2 : ∀ z : PlaneCoord, (‖z‖ * |mollKer ε z|) ^ 2
        = ε⁻¹ ^ 2 * (‖ε⁻¹ • z‖ * planeMollifier (ε⁻¹ • z)) ^ 2 := fun z => by
      rw [e1, mul_pow]
    simp only [e2]
    rw [integral_mul_left, integral_dilation (fun w => (‖w‖ * planeMollifier w) ^ 2) hε, ← hI2]
    have h : ε⁻¹ ^ 2 * (ε ^ 2 * I2) = I2 := by
      calc ε⁻¹ ^ 2 * (ε ^ 2 * I2) = (ε⁻¹ * ε) ^ 2 * I2 := by ring
        _ = I2 := by rw [hmul, one_pow, one_mul]
    rw [h]
    linarith
  · have hint : Integrable (fun z : PlaneCoord =>
        (ε⁻¹ ^ 2 * ‖v‖) * (‖ε⁻¹ • z‖ * ‖fderiv ℝ planeMollifier (ε⁻¹ • z)‖)) volume :=
      (i3.comp_smul (inv_ne_zero hε.ne')).const_mul _
    refine (integral_mono_of_nonneg (Eventually.of_forall fun z =>
      mul_nonneg (norm_nonneg _) (abs_nonneg _)) hint (Eventually.of_forall e3)).trans ?_
    rw [integral_mul_left,
      integral_dilation (fun w => ‖w‖ * ‖fderiv ℝ planeMollifier w‖) hε, ← hI3]
    have h : (ε⁻¹ ^ 2 * ‖v‖) * (ε ^ 2 * I3) = I3 * ‖v‖ := by
      calc (ε⁻¹ ^ 2 * ‖v‖) * (ε ^ 2 * I3) = (ε⁻¹ * ε) ^ 2 * (I3 * ‖v‖) := by ring
        _ = I3 * ‖v‖ := by rw [hmul, one_pow, one_mul]
    rw [h]
    exact mul_le_mul_of_nonneg_right (by linarith) hv
  · have hint : Integrable (fun z : PlaneCoord => (ε⁻¹ ^ 2 * ‖v‖) ^ 2 *
        (‖ε⁻¹ • z‖ * ‖fderiv ℝ planeMollifier (ε⁻¹ • z)‖) ^ 2) volume :=
      (i4.comp_smul (inv_ne_zero hε.ne')).const_mul _
    have e4 : ∀ z : PlaneCoord, (‖z‖ * |fderiv ℝ (mollKer ε) z v|) ^ 2
        ≤ (ε⁻¹ ^ 2 * ‖v‖) ^ 2 * (‖ε⁻¹ • z‖ * ‖fderiv ℝ planeMollifier (ε⁻¹ • z)‖) ^ 2 := by
      intro z
      rw [← mul_pow]
      have h0 : 0 ≤ ‖z‖ * |fderiv ℝ (mollKer ε) z v| := mul_nonneg (norm_nonneg _) (abs_nonneg _)
      exact sq_le_sq' (le_trans (neg_nonpos.2 (h0.trans (e3 z))) h0) (e3 z)
    refine (integral_mono_of_nonneg (Eventually.of_forall fun z => sq_nonneg _) hint
      (Eventually.of_forall e4)).trans ?_
    rw [integral_mul_left,
      integral_dilation (fun w => (‖w‖ * ‖fderiv ℝ planeMollifier w‖) ^ 2) hε, ← hI4]
    have h : (ε⁻¹ ^ 2 * ‖v‖) ^ 2 * (ε ^ 2 * I4) = I4 * ‖v‖ ^ 2 * ε⁻¹ ^ 2 := by
      calc (ε⁻¹ ^ 2 * ‖v‖) ^ 2 * (ε ^ 2 * I4)
          = (ε⁻¹ * ε) ^ 2 * (I4 * ‖v‖ ^ 2 * ε⁻¹ ^ 2) := by ring
        _ = I4 * ‖v‖ ^ 2 * ε⁻¹ ^ 2 := by rw [hmul, one_pow, one_mul]
    rw [h]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
      (sq_nonneg _)

/-- **Friedrichs commutator estimate** by the Schur test: the commutator of the convolution with
`κ` and multiplication by a matrix which is Lipschitz on the support of the kernel is bounded on
`L^2` by the Lipschitz constant times the first moment of `κ`. -/
theorem commutatorBound {ι : Type} [Fintype ι] : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (L : ℝ), 0 ≤ L → ∀ κ : PlaneCoord → ℝ, Measurable κ →
    ∀ M : PlaneCoord → Matrix ι ι ℝ, (∀ i j, Measurable (fun x => M x i j)) →
    (∀ x y, κ (x - y) ≠ 0 → ∀ i j, |M x i j - M y i j| ≤ L * ‖x - y‖) →
    ∀ g : PlaneCoord → ι → ℝ, (∀ i, AEStronglyMeasurable (fun y => g y i) volume) →
      Integrable (fun y => ∑ i, g y i ^ 2) volume →
      Integrable (fun z => ‖z‖ * |κ z|) volume →
      Integrable (fun z => (‖z‖ * |κ z|) ^ 2) volume →
      ∫ x, ∑ i, (∫ y, (κ (x - y) • (M x - M y).mulVec (g y)) i ∂volume) ^ 2 ∂volume ≤
        (C * L * ∫ z, ‖z‖ * |κ z| ∂volume) ^ 2 * ∫ y, ∑ i, g y i ^ 2 ∂volume := by
  refine ⟨(Fintype.card ι : ℝ) ^ 2, by positivity,
    fun L hL κ _hκ M _hM hLip g _hg hg2 hK1 _hK2 => ?_⟩
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = (Fintype.card ι : ℝ) := ⟨_, rfl⟩
  have hn0 : 0 ≤ n := by rw [hn]; positivity
  obtain ⟨a, ha⟩ : ∃ a : PlaneCoord → ℝ, a = fun y => Real.sqrt (∑ i, g y i ^ 2) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : PlaneCoord → ℝ, K = fun z => L * (‖z‖ * |κ z|) := ⟨_, rfl⟩
  have hK0 : ∀ z, 0 ≤ K z := fun z => by
    rw [hK]
    exact mul_nonneg hL (mul_nonneg (norm_nonneg _) (abs_nonneg _))
  have hKi : Integrable K volume := by
    rw [hK]
    exact hK1.const_mul L
  obtain ⟨J, hJ⟩ : ∃ J : ℝ, J = ∫ z, K z ∂volume := ⟨_, rfl⟩
  have hJI : J = L * ∫ z, ‖z‖ * |κ z| ∂volume := by
    rw [hJ, hK]
    exact integral_mul_left _ _
  have hJ0 : 0 ≤ J := hJ ▸ integral_nonneg hK0
  have ha0 : ∀ y, 0 ≤ a y := fun y => by
    rw [ha]
    exact Real.sqrt_nonneg _
  have ha2 : ∀ y, a y ^ 2 = ∑ i, g y i ^ 2 := fun y => by
    rw [ha]
    exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have ham : AEStronglyMeasurable a volume := by
    rw [ha]
    exact Real.continuous_sqrt.comp_aestronglyMeasurable hg2.aestronglyMeasurable
  have ha2i : Integrable (fun y => a y ^ 2) volume := by
    simpa only [ha2] using hg2
  have hF : Integrable (fun p : PlaneCoord × PlaneCoord => a p.2 ^ 2 * K (p.1 - p.2))
      ((volume : Measure PlaneCoord).prod (volume : Measure PlaneCoord)) :=
    ha2i.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hKi
  have hKx : ∀ x : PlaneCoord, Integrable (fun y => K (x - y)) volume := fun x =>
    hKi.comp_sub_left x
  have hKx_int : ∀ x : PlaneCoord, ∫ y, K (x - y) ∂volume = J := fun x => by
    rw [hJ]
    exact integral_sub_left_eq_self K volume x
  have hKy_int : ∀ y : PlaneCoord, ∫ x, K (x - y) ∂volume = J := fun y => by
    rw [hJ]
    exact integral_sub_right_eq_self K y
  have hpt : ∀ᵐ x ∂(volume : Measure PlaneCoord),
      ∑ i, (∫ y, (κ (x - y) • (M x - M y).mulVec (g y)) i ∂volume) ^ 2 ≤
        n ^ 3 * J * ∫ y, a y ^ 2 * K (x - y) ∂volume := by
    filter_upwards [hF.prod_right_ae] with x hx
    replace hx : Integrable (fun y => a y ^ 2 * K (x - y)) volume := hx
    have hPint : Integrable (fun y => K (x - y) * a y) volume := by
      have hsum : Integrable (fun y => K (x - y) + a y ^ 2 * K (x - y)) volume := (hKx x).add hx
      refine hsum.mono' ((hKx x).aestronglyMeasurable.mul ham) (Eventually.of_forall fun y => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hK0 _) (ha0 _))]
      have h : a y ≤ 1 + a y ^ 2 := by nlinarith [sq_nonneg (a y - 1)]
      calc K (x - y) * a y ≤ K (x - y) * (1 + a y ^ 2) := mul_le_mul_of_nonneg_left h (hK0 _)
        _ = K (x - y) + a y ^ 2 * K (x - y) := by ring
    obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ∫ y, K (x - y) * a y ∂volume := ⟨_, rfl⟩
    obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = ∫ y, a y ^ 2 * K (x - y) ∂volume := ⟨_, rfl⟩
    rw [← hQ]
    have hCS : P ^ 2 ≤ J * Q := by
      have hq : ∀ t : ℝ, 0 ≤ J * (t * t) + (-2 * P) * t + Q := by
        intro t
        have h0 : 0 ≤ ∫ y, K (x - y) * (a y - t) ^ 2 ∂volume :=
          integral_nonneg fun y => mul_nonneg (hK0 _) (sq_nonneg _)
        have he : ∫ y, K (x - y) * (a y - t) ^ 2 ∂volume = J * (t * t) + (-2 * P) * t + Q := by
          have hfun : (fun y => K (x - y) * (a y - t) ^ 2) = fun y =>
              (a y ^ 2 * K (x - y) - (2 * t) * (K (x - y) * a y)) + (t * t) * K (x - y) := by
            funext y
            ring
          have i1 : Integrable (fun y => a y ^ 2 * K (x - y) - (2 * t) * (K (x - y) * a y))
              volume := hx.sub (hPint.const_mul _)
          have i2 : Integrable (fun y => (t * t) * K (x - y)) volume := (hKx x).const_mul _
          rw [hfun, integral_add i1 i2, integral_sub hx (hPint.const_mul (2 * t)),
            integral_mul_left, integral_mul_left, hKx_int, ← hP, ← hQ]
          ring
        rw [he] at h0
        exact h0
      have h := discrim_le_zero hq
      unfold discrim at h
      nlinarith
    have hterm : ∀ i, (∫ y, (κ (x - y) • (M x - M y).mulVec (g y)) i ∂volume) ^ 2
        ≤ (n * P) ^ 2 := by
      intro i
      have hb : ‖∫ y, (κ (x - y) • (M x - M y).mulVec (g y)) i ∂volume‖
          ≤ ∫ y, n * (K (x - y) * a y) ∂volume := by
        refine norm_integral_le_of_norm_le (hPint.const_mul n) (Eventually.of_forall fun y => ?_)
        have hgj : ∀ j, |g y j| ≤ a y := fun j => by
          rw [← Real.sqrt_sq_eq_abs, ha]
          exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun k => g y k ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
        rw [Real.norm_eq_abs, Pi.smul_apply, smul_eq_mul, abs_mul]
        by_cases h0 : κ (x - y) = 0
        · rw [h0, abs_zero, zero_mul]
          exact mul_nonneg hn0 (mul_nonneg (hK0 _) (ha0 _))
        have hv : |(M x - M y).mulVec (g y) i| ≤ ∑ _j : ι, (L * ‖x - y‖) * a y := by
          simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [abs_mul]
          exact mul_le_mul (hLip x y h0 i j) (hgj j) (abs_nonneg _)
            (mul_nonneg hL (norm_nonneg _))
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hn] at hv
        calc |κ (x - y)| * |(M x - M y).mulVec (g y) i|
            ≤ |κ (x - y)| * (n * ((L * ‖x - y‖) * a y)) :=
              mul_le_mul_of_nonneg_left hv (abs_nonneg _)
          _ = n * (K (x - y) * a y) := by
              rw [hK]
              ring
      rw [integral_mul_left, ← hP, Real.norm_eq_abs] at hb
      obtain ⟨hl, hr⟩ := abs_le.1 hb
      exact sq_le_sq' hl hr
    calc ∑ i, (∫ y, (κ (x - y) • (M x - M y).mulVec (g y)) i ∂volume) ^ 2
        ≤ ∑ _i : ι, (n * P) ^ 2 := Finset.sum_le_sum fun i _ => hterm i
      _ = n ^ 3 * P ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hn]
          ring
      _ ≤ n ^ 3 * (J * Q) := mul_le_mul_of_nonneg_left hCS (pow_nonneg hn0 3)
      _ = n ^ 3 * J * Q := by ring
  have hQx : Integrable (fun x : PlaneCoord => ∫ y, a y ^ 2 * K (x - y) ∂volume) volume :=
    hF.integral_prod_left
  have hQtot : ∫ x, ∫ y, a y ^ 2 * K (x - y) ∂volume ∂volume = J * ∫ y, a y ^ 2 ∂volume := by
    rw [integral_integral_swap (f := fun x y => a y ^ 2 * K (x - y)) hF]
    simp_rw [integral_mul_left, hKy_int]
    rw [integral_mul_right, mul_comm]
  refine (integral_mono_of_nonneg (Eventually.of_forall fun x =>
    Finset.sum_nonneg fun i _ => sq_nonneg _) (hQx.const_mul (n ^ 3 * J)) hpt).trans ?_
  have hsum : ∫ y, a y ^ 2 ∂volume = ∫ y, ∑ i, g y i ^ 2 ∂volume := by simp only [ha2]
  have hS0 : 0 ≤ ∫ y, ∑ i, g y i ^ 2 ∂volume :=
    integral_nonneg fun y => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h34 : n ^ 3 ≤ n ^ 4 := by
    rcases Nat.eq_zero_or_pos (Fintype.card ι) with h | h
    · have h' : n = 0 := by rw [hn, h, Nat.cast_zero]
      rw [h']
      norm_num
    · have h' : (1 : ℝ) ≤ n := by
        rw [hn]
        exact_mod_cast h
      have h'' := mul_le_mul_of_nonneg_left h' (pow_nonneg hn0 3)
      nlinarith
  have hR : ((Fintype.card ι : ℝ) ^ 2 * L * ∫ z, ‖z‖ * |κ z| ∂volume) ^ 2 = n ^ 4 * J ^ 2 := by
    rw [hJI, hn]
    ring
  rw [integral_mul_left, hQtot, hsum, hR]
  calc n ^ 3 * J * (J * ∫ y, ∑ i, g y i ^ 2 ∂volume)
      = n ^ 3 * (J ^ 2 * ∫ y, ∑ i, g y i ^ 2 ∂volume) := by ring
    _ ≤ n ^ 4 * (J ^ 2 * ∫ y, ∑ i, g y i ^ 2 ∂volume) :=
        mul_le_mul_of_nonneg_right h34 (mul_nonneg (sq_nonneg _) hS0)
    _ = n ^ 4 * J ^ 2 * ∫ y, ∑ i, g y i ^ 2 ∂volume := by ring

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Commutator
end
