import Mathlib
import ImplicitAtlas.Specs.Full.EL.CylindricalElliptic

/-!
# Weighted conjugation of the (0,1)-operator and its symbol (card EL04W)

Two elementary facts behind the weights of Pardon B.5.2 and C.4:

* `applySmooth_weightedConjugate`: conjugating a first order operator by the weight
  `e^{δ (σ s + τ)}` (`s = y 1`; `σ = 1`, `τ = -N` for the distance to a positive end `s ≥ N`,
  `σ = -1`, `τ = N` for a negative end `s ≤ N`) subtracts `δ σ` times the coefficient `a₁` of `∂_s`
  from the order zero term: `e^{δρ} D (e^{-δρ} u) = D u - δ σ a₁ u`.  With `D = a₁ (∂_s + A)` this
  is `a₁ (∂_s + A - δσ)`, the origin of the condition that `±δ` is not an eigenvalue of `A`.
* `cylindricalDbar_symbol_bijective`: the (0,1)-operator `cylindricalDbar` is elliptic when
  `J² = -1` and `κ ≠ 0`.
-/

noncomputable section
namespace ImplicitAtlas.Full.EL

section Conjugation

variable {ι : Type} [Fintype ι]

theorem applySmooth_weightedConjugate (D : ChartFirstOrder ι) (δ σ τ : ℝ)
    (u : PlaneCoord → ι → ℝ) (x : PlaneCoord) (hu : DifferentiableAt ℝ u x) :
    weightedConjugate D.applySmooth (fun y => σ * y 1 + τ) δ u x =
      D.applySmooth u x - (δ * σ) • (D.A x 1).mulVec (u x) := by
  have hc : HasFDerivAt (fun z : PlaneCoord => Real.exp (-δ * (σ * z 1 + τ)))
      (Real.exp (-δ * (σ * x 1 + τ)) •
        ((-δ) • (σ • (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ)))) x := by
    have h0 := (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).hasFDerivAt (x := x)
    have h1 := ((h0.const_mul σ).add_const τ).const_mul (-δ)
    exact h1.exp
  have hp := hc.smul hu.hasFDerivAt
  have hexp : Real.exp (δ * (σ * x 1 + τ)) * Real.exp (-δ * (σ * x 1 + τ)) = 1 := by
    rw [← Real.exp_add]; simp
  unfold weightedConjugate ChartFirstOrder.applySmooth ChartFirstOrder.onJet
  beta_reduce
  rw [hp.fderiv]
  simp only [Fin.sum_univ_two, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply,
    smul_eq_mul, planeDir, EuclideanSpace.single_apply]
  have e0 : (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ)
      (EuclideanSpace.single 0 1) = 0 := by
    simp [EuclideanSpace.single_apply]
  have e1 : (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ)
      (EuclideanSpace.single 1 1) = 1 := by
    simp [EuclideanSpace.single_apply]
  rw [e0, e1]
  have hexp2 : Real.exp (δ * (σ * x 1 + τ)) *
      (Real.exp (-δ * (σ * x 1 + τ)) * (-δ * (σ * 1))) = -(δ * σ) := by
    rw [← mul_assoc, hexp, one_mul]; ring
  simp only [mul_zero, zero_smul, add_zero, Matrix.mulVec_add, Matrix.mulVec_smul, smul_add,
    smul_smul]
  rw [hexp2, hexp]
  simp only [one_smul, neg_smul, sub_eq_add_neg]
  abel

/-- A positive end `s ≥ N`: the weight `e^{δ (s - N)}` subtracts `δ a₁`. -/
theorem applySmooth_weightedConjugate_positive (D : ChartFirstOrder ι) (δ N : ℝ)
    (u : PlaneCoord → ι → ℝ) (x : PlaneCoord) (hu : DifferentiableAt ℝ u x) :
    weightedConjugate D.applySmooth (CylinderRegion.positive N).distance δ u x =
      D.applySmooth u x - δ • (D.A x 1).mulVec (u x) := by
  have h := applySmooth_weightedConjugate D δ 1 (-N) u x hu
  have e : (CylinderRegion.positive N).distance = fun y : PlaneCoord => 1 * y 1 + -N := by
    funext y; simp [CylinderRegion.distance]; ring
  rw [e, h, mul_one]

/-- A negative end `s ≤ N`: the weight `e^{δ (N - s)}` adds `δ a₁`. -/
theorem applySmooth_weightedConjugate_negative (D : ChartFirstOrder ι) (δ N : ℝ)
    (u : PlaneCoord → ι → ℝ) (x : PlaneCoord) (hu : DifferentiableAt ℝ u x) :
    weightedConjugate D.applySmooth (CylinderRegion.negative N).distance δ u x =
      D.applySmooth u x + δ • (D.A x 1).mulVec (u x) := by
  have h := applySmooth_weightedConjugate D δ (-1) N u x hu
  have e : (CylinderRegion.negative N).distance = fun y : PlaneCoord => -1 * y 1 + N := by
    funext y; simp [CylinderRegion.distance]; ring
  rw [e, h, mul_neg_one, neg_smul, sub_neg_eq_add]

end Conjugation

section Symbol

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem cylindricalDbar_symbol_eq (κ : ℝ) (J Γs Γt Z : PlaneCoord → Matrix ι ι ℝ)
    (y ξ : PlaneCoord) :
    (cylindricalDbar κ J Γs Γt Z).symbol y ξ =
      (1 / 2 : ℝ) • ((ξ 1) • (1 : Matrix ι ι ℝ) + (ξ 0 * κ) • J y) := by
  unfold ChartFirstOrder.symbol cylindricalDbar
  simp only [Fin.sum_univ_two]
  simp
  module

/-- The (0,1)-operator is elliptic: for `J y² = -1`, `κ ≠ 0` and `ξ ≠ 0` the symbol is a bijection
of the fibre. -/
theorem cylindricalDbar_symbol_bijective {κ : ℝ} (hκ : κ ≠ 0)
    (J Γs Γt Z : PlaneCoord → Matrix ι ι ℝ) (y : PlaneCoord) (hJ : J y * J y = -1)
    {ξ : PlaneCoord} (hξ : ξ ≠ 0) :
    Function.Bijective ((cylindricalDbar κ J Γs Γt Z).symbol y ξ).mulVec := by
  rw [cylindricalDbar_symbol_eq]
  set a : ℝ := ξ 1 with ha
  set b : ℝ := ξ 0 * κ with hb
  have hr : a ^ 2 + b ^ 2 ≠ 0 := by
    intro h0
    have h1 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have h2 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    apply hξ
    have h3 : ξ 0 = 0 := by
      rcases mul_eq_zero.mp h2 with h | h
      · exact h
      · exact absurd h hκ
    ext i
    fin_cases i
    · simpa using h3
    · simpa [ha] using h1
  have key1 : (a • (1 : Matrix ι ι ℝ) + b • J y) * (a • (1 : Matrix ι ι ℝ) - b • J y) =
      (a ^ 2 + b ^ 2) • (1 : Matrix ι ι ℝ) := by
    simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hJ]
    module
  have key2 : (a • (1 : Matrix ι ι ℝ) - b • J y) * (a • (1 : Matrix ι ι ℝ) + b • J y) =
      (a ^ 2 + b ^ 2) • (1 : Matrix ι ι ℝ) := by
    simp only [add_mul, mul_add, sub_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hJ]
    module
  have hMN : ((1 / 2 : ℝ) • (a • (1 : Matrix ι ι ℝ) + b • J y)) *
      ((2 / (a ^ 2 + b ^ 2)) • (a • (1 : Matrix ι ι ℝ) - b • J y)) = 1 := by
    rw [smul_mul_smul_comm, key1, smul_smul]
    have : (1 / 2 : ℝ) * (2 / (a ^ 2 + b ^ 2)) * (a ^ 2 + b ^ 2) = 1 := by field_simp
    rw [this, one_smul]
  have hNM : ((2 / (a ^ 2 + b ^ 2)) • (a • (1 : Matrix ι ι ℝ) - b • J y)) *
      ((1 / 2 : ℝ) • (a • (1 : Matrix ι ι ℝ) + b • J y)) = 1 := by
    rw [smul_mul_smul_comm, key2, smul_smul]
    have : 2 / (a ^ 2 + b ^ 2) * (1 / 2 : ℝ) * (a ^ 2 + b ^ 2) = 1 := by field_simp; ring
    rw [this, one_smul]
  refine Function.bijective_iff_has_inverse.mpr
    ⟨((2 / (a ^ 2 + b ^ 2)) • (a • (1 : Matrix ι ι ℝ) - b • J y)).mulVec, ?_, ?_⟩
  · intro v
    rw [Matrix.mulVec_mulVec, hNM, Matrix.one_mulVec]
  · intro v
    rw [Matrix.mulVec_mulVec, hMN, Matrix.one_mulVec]

end Symbol

end ImplicitAtlas.Full.EL
end
