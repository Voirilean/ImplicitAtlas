import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.KernelRange.Cylinder
import ImplicitAtlas.Impl.Full.EL.CylindricalElliptic.Spectrum

/-!
# Constant symmetric weights for the asymptotic operators of the ends

The weight is the identity on a main end (self adjointness of `J L_{X_H}`) and `1 + Jᵀ J` on a
bubble end.  Together with the eigenvalue condition this gives the estimate on the cylinder.
-/

noncomputable section
namespace ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.KernelRange
open ImplicitAtlas.Full.EL MeasureTheory Filter Set Matrix
open scoped ENNReal Topology ContDiff RealInnerProductSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem symm_main (L : EndLimit ι) (h : ∀ t, (L.a₁ t).det ≠ 0)
    {A : OrbitOperator (EuclideanSpace ℝ ι)} (hA : IsLimitAsymptoticOperator L A)
    (hsa : OrbitSelfAdjoint A) : IsSymmetricFor L 1 := by
  intro v w hv hvp hw hwp
  simp only [one_mulVec]
  have dv := isOrbitDerivative_smooth hv hvp
  have dw := isOrbitDerivative_smooth hw hwp
  have Av := asymptotic_cls L h hA hv.continuous (contDiff_deriv_top hv) dv
  have Aw := asymptotic_cls L h hA hw.continuous (contDiff_deriv_top hw) dw
  have key := (hsa.2 (cls w hw.continuous)
    (A ⟨cls w hw.continuous, ⟨_, dw⟩⟩)).2 ⟨⟨_, dw⟩, rfl⟩ ⟨cls v hv.continuous, ⟨_, dv⟩⟩
  rw [Av, Aw] at key
  unfold orbitInner at key
  rw [L2.inner_def, L2.inner_def] at key
  have cv := cont_opVal L h hv.continuous (contDiff_deriv_top hv)
  have cw := cont_opVal L h hw.continuous (contDiff_deriv_top hw)
  have e1 : (∫ t, ⟪cls (opVal L v (_root_.deriv v)) cv t, cls w hw.continuous t⟫ ∂orbitMeasure) =
      ∫ t in (0:ℝ)..1, opVal L v (_root_.deriv v) t ⬝ᵥ w t := by
    rw [← integral_orbit]
    refine integral_congr_ae ?_
    filter_upwards [coe_cls _ cv, coe_cls w hw.continuous] with t a b
    rw [a, b, inner_ev]
  have e2 : (∫ t, ⟪cls v hv.continuous t, cls (opVal L w (_root_.deriv w)) cw t⟫ ∂orbitMeasure) =
      ∫ t in (0:ℝ)..1, v t ⬝ᵥ opVal L w (_root_.deriv w) t := by
    rw [← integral_orbit]
    refine integral_congr_ae ?_
    filter_upwards [coe_cls _ cw, coe_cls v hv.continuous] with t a b
    rw [a, b, inner_ev]
  exact e1.symm.trans (key.trans e2)

theorem symm_bubble (L : EndLimit ι) (J : Matrix ι ι ℝ) (hJ : J * J = -1)
    (hL : ∀ t, L.a₁ t = (1 / 2 : ℝ) • (1 : Matrix ι ι ℝ) ∧
      L.a₀ t = ((1 / 2 : ℝ) * (2 * Real.pi)⁻¹) • J ∧ L.b t = 0) :
    IsSymmetricFor L (1 + Jᵀ * J) := by
  intro v w hv hvp hw hwp
  set c : ℝ := (2 * Real.pi)⁻¹ with hc
  set Mm : Matrix ι ι ℝ := 1 + Jᵀ * J with hMm
  set K : Matrix ι ι ℝ := J - Jᵀ with hK
  have hMs : Mmᵀ = Mm := by
    rw [hMm, transpose_add, transpose_one, transpose_mul, transpose_transpose]
  have hMJ : Mm * J = K := by
    rw [hMm, hK, add_mul, one_mul, Matrix.mul_assoc, hJ, mul_neg, mul_one, ← sub_eq_add_neg]
  have hKt : Kᵀ = -K := by
    rw [hK, transpose_sub, transpose_transpose, neg_sub]
  have hinv : ∀ t, (L.a₁ t)⁻¹ = (2:ℝ) • (1 : Matrix ι ι ℝ) := by
    intro t
    refine inv_eq_right_inv ?_
    rw [(hL t).1, smul_mul_assoc, one_mul, smul_smul]
    norm_num
  have hop : ∀ (u : ℝ → ι → ℝ) (u' : ℝ → ι → ℝ) (t : ℝ), opVal L u u' t = c • (J *ᵥ u' t) := by
    intro u u' t
    simp only [opVal]
    rw [hinv, (hL t).2.1, (hL t).2.2, zero_mulVec, add_zero, smul_mulVec_assoc,
      smul_mulVec_assoc, one_mulVec, smul_smul]
    congr 1
    ring
  have hL1 : ∀ x y : ι → ℝ, (Mm *ᵥ (c • (J *ᵥ x))) ⬝ᵥ y = -(c * (x ⬝ᵥ (K *ᵥ y))) := by
    intro x y
    rw [mulVec_smul, mulVec_mulVec, hMJ, smul_dotProduct, smul_eq_mul]
    have : (K *ᵥ x) ⬝ᵥ y = -(x ⬝ᵥ (K *ᵥ y)) := by
      rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hKt, neg_mulVec,
        neg_dotProduct, dotProduct_comm]
    rw [this, mul_neg]
  have hR1 : ∀ x y : ι → ℝ, (Mm *ᵥ x) ⬝ᵥ (c • (J *ᵥ y)) = c * (x ⬝ᵥ (K *ᵥ y)) := by
    intro x y
    rw [dotProduct_smul, smul_eq_mul, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose,
      hMs, dotProduct_comm, mulVec_mulVec, hMJ]
  have e1 : (fun t => (Mm *ᵥ opVal L v (_root_.deriv v) t) ⬝ᵥ w t) =
      fun t => -(c * (_root_.deriv v t ⬝ᵥ (K *ᵥ w t))) := by
    funext t
    rw [hop, hL1]
  have e2 : (fun t => (Mm *ᵥ v t) ⬝ᵥ opVal L w (_root_.deriv w) t) =
      fun t => c * (v t ⬝ᵥ (K *ᵥ _root_.deriv w t)) := by
    funext t
    rw [hop, hR1]
  rw [e1, e2, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, ← mul_neg]
  congr 1
  set z : ℝ → EuclideanSpace ℝ ι := fun t => ev (K *ᵥ w t) with hz
  have dz : ∀ t, HasDerivAt z (ev (K *ᵥ _root_.deriv w t)) t := by
    intro t
    have hwt : HasDerivAt w (_root_.deriv w t) t :=
      (hw.differentiable (by simp)).differentiableAt.hasDerivAt
    have h1 : HasDerivAt (fun t => K *ᵥ w t) (K *ᵥ _root_.deriv w t) t :=
      (LinearMap.toContinuousLinearMap (Matrix.mulVecLin K)).hasFDerivAt.comp_hasDerivAt t hwt
    exact ((EuclideanSpace.equiv ι ℝ).symm.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt t h1
  have zs : ContDiff ℝ ∞ z :=
    (EuclideanSpace.equiv ι ℝ).symm.toContinuousLinearMap.contDiff.comp
      ((LinearMap.toContinuousLinearMap (Matrix.mulVecLin K)).contDiff.comp hw)
  have zp : Function.Periodic z 1 := fun t => by
    simp only [hz, hwp t]
  have h := parts_periodic hv hvp zs zp
  have ez : _root_.deriv z = fun t => ev (K *ᵥ _root_.deriv w t) := funext fun t => (dz t).deriv
  rw [ez] at h
  simp only [hz, inner_ev] at h
  rw [h, neg_neg]

/-- The estimate on the circle for the limit of an end, with either sign of the weight. -/
theorem end_circle (D : CylindricalEllipticData ι) (k : ℕ) (δb δm : ℝ)
    (hD : D.Admissible k δb δm) (e : D.E) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    (∀ t, ((D.endData e).limit.a₁ t).det ≠ 0) ∧ (∀ t, ((D.endData e).limit.a₀ t).det ≠ 0) ∧
    ∃ Mm : Matrix ι ι ℝ, Mmᵀ = Mm ∧ (∀ x : ι → ℝ, x ⬝ᵥ x ≤ x ⬝ᵥ (Mm *ᵥ x)) ∧
      IsSymmetricFor (D.endData e).limit Mm ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ v : ℝ → ι → ℝ, ContDiff ℝ ∞ v → Function.Periodic v 1 →
        ∫ t in (0:ℝ)..1, ‖v t‖ ^ 2 ≤
          C * ∫ t in (0:ℝ)..1, ‖opVal (D.endData e).limit v (_root_.deriv v) t -
            (σ * D.endWeight δb δm e) • v t‖ ^ 2 := by
  have hE := hD.ends e
  have h1 : ∀ t, ((D.endData e).limit.a₁ t).det ≠ 0 := by
    intro t
    refine det_ne_zero_of_bijective ?_
    have := hE.limit_elliptic t (planeDir 1) (by
      intro h
      have := congrArg (fun y : PlaneCoord => y 1) h
      simp [planeDir, EuclideanSpace.single_apply] at this)
    simpa [planeDir, EuclideanSpace.single_apply] using this
  have h0 : ∀ t, ((D.endData e).limit.a₀ t).det ≠ 0 := by
    intro t
    refine det_ne_zero_of_bijective ?_
    have := hE.limit_elliptic t (planeDir 0) (by
      intro h
      have := congrArg (fun y : PlaneCoord => y 0) h
      simp [planeDir, EuclideanSpace.single_apply] at this)
    simpa [planeDir, EuclideanSpace.single_apply] using this
  refine ⟨h1, h0, ?_⟩
  have hsp := hE.spectral
  have hw := hD.weight_not_eigenvalue e
  have hA : IsLimitAsymptoticOperator (D.endData e).limit (D.endData e).spectral.operator ∧
      ∃ Mm : Matrix ι ι ℝ, Mmᵀ = Mm ∧ (∀ x : ι → ℝ, x ⬝ᵥ x ≤ x ⬝ᵥ (Mm *ᵥ x)) ∧
        IsSymmetricFor (D.endData e).limit Mm := by
    generalize (D.endData e).spectral = sp at hsp ⊢
    cases sp with
    | bubble J A =>
      obtain ⟨hJ, hL, hAs, -, -⟩ := hsp
      refine ⟨hAs, 1 + Jᵀ * J, ?_, fun x => ?_, symm_bubble _ J hJ hL⟩
      · rw [transpose_add, transpose_one, transpose_mul, transpose_transpose]
      · rw [add_mulVec, one_mulVec, dotProduct_add, ← mulVec_mulVec, dotProduct_mulVec x Jᵀ,
          vecMul_transpose]
        have : 0 ≤ (J *ᵥ x) ⬝ᵥ (J *ᵥ x) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
        linarith
    | main m =>
      refine ⟨hsp, 1, transpose_one, fun x => ?_, symm_main _ h1 hsp m.selfAdjoint⟩
      rw [one_mulVec]
  obtain ⟨hA, Mm, hMs, hlow, hsym⟩ := hA
  refine ⟨Mm, hMs, hlow, hsym, ?_⟩
  refine circle_bound _ h1 h0 hA _ ?_
  rcases hσ with rfl | rfl
  · rw [one_mul]
    exact hw.1
  · rw [neg_one_mul]
    exact hw.2

/-- The estimate for the translation invariant operator of an end on the whole cylinder. -/
theorem end_smooth (D : CylindricalEllipticData ι) (k : ℕ) (δb δm : ℝ)
    (hD : D.Admissible k δb δm) (e : D.E) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ f : PlaneCoord → ι → ℝ, IsCyl f →
      (∫ y in strip01, ‖f y‖ ^ 2) ≤
        K * (∫ y in strip01, ‖Pop (D.endData e).limit (σ * D.endWeight δb δm e) f y‖ ^ 2) ∧
      (∫ y in strip01, ‖D1 f y‖ ^ 2) ≤
        K * (∫ y in strip01, ‖Pop (D.endData e).limit (σ * D.endWeight δb δm e) f y‖ ^ 2) := by
  obtain ⟨h1, -, Mm, hMs, hlow, hsym, C, hC0, hC⟩ := end_circle D k δb δm hD e σ hσ
  exact smooth_cylinder _ _ h1 hMs hlow hsym hC0 hC

end ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.KernelRange
end
