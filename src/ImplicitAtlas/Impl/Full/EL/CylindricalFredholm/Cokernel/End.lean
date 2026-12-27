import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel.Local

/-!
# The translation invariant operator of an end on the whole cylinder

`P_κ = ∂_s + a₁⁻¹ a₀ ∂_t + a₁⁻¹ b - κ` has a square integrable weak solution on the whole cylinder
for every periodic square integrable datum: its formal adjoint is, up to the constant symmetric
weight and the reflection `s ↦ -s`, the operator `P_κ` itself, so the estimate of
`KernelRange.end_smooth` applies to it (Pardon, arXiv:1309.2370v6, B.5.2 and C.4).
-/

noncomputable section
namespace ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel
open ImplicitAtlas.Full.EL MeasureTheory Filter Set Matrix Metric KernelRange
open scoped ENNReal Topology ContDiff RealInnerProductSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ### The operator -/

def Dinf (L : EndLimit ι) (κ : ℝ) : ChartFirstOrder ι where
  A y d := if d = 1 then 1 else M0 L (y 0)
  B y := N0 L κ (y 0)

theorem Dinf_A_zero (L : EndLimit ι) (κ : ℝ) (y : PlaneCoord) : (Dinf L κ).A y 0 = M0 L (y 0) := by
  simp [Dinf]

theorem Dinf_A_one (L : EndLimit ι) (κ : ℝ) (y : PlaneCoord) : (Dinf L κ).A y 1 = 1 := by
  simp [Dinf]

theorem applySmooth_Dinf (L : EndLimit ι) (κ : ℝ) (f : PlaneCoord → ι → ℝ) :
    (Dinf L κ).applySmooth f = Pop L κ f := by
  funext y
  unfold ChartFirstOrder.applySmooth ChartFirstOrder.onJet Pop
  rw [Fin.sum_univ_two, Dinf_A_zero, Dinf_A_one, one_mulVec, Bop_eq]
  simp only [Dinf, D0, D1]
  abel

theorem contDiff_inv_a₁ (L : EndLimit ι) (h₁ : ∀ t, (L.a₁ t).det ≠ 0) (i j : ι) :
    ContDiff ℝ ∞ fun t => (L.a₁ t)⁻¹ i j :=
  contDiffOn_univ.1 (contDiffOn_inv (m := L.a₁) (U := univ) (n := ∞)
    (fun a b => (L.smooth_a₁.2 a b).contDiffOn) (fun t _ => h₁ t) i j)

theorem contDiff_M0 (L : EndLimit ι) (h₁ : ∀ t, (L.a₁ t).det ≠ 0) (i j : ι) :
    ContDiff ℝ ∞ fun t => M0 L t i j := by
  simp only [M0, Matrix.mul_apply]
  exact ContDiff.sum fun l _ => (contDiff_inv_a₁ L h₁ i l).mul (L.smooth_a₀.2 l j)

theorem contDiff_N0 (L : EndLimit ι) (κ : ℝ) (h₁ : ∀ t, (L.a₁ t).det ≠ 0) (i j : ι) :
    ContDiff ℝ ∞ fun t => N0 L κ t i j := by
  simp only [N0, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply]
  exact (ContDiff.sum fun l _ => (contDiff_inv_a₁ L h₁ i l).mul (L.smooth_b.2 l j)).sub
    contDiff_const

theorem smoothElliptic_Dinf (L : EndLimit ι) (κ : ℝ) (h₁ : ∀ t, (L.a₁ t).det ≠ 0)
    (hell : ∀ t, ∀ ξ : PlaneCoord, ξ ≠ 0 →
      Function.Bijective (ξ 1 • L.a₁ t + ξ 0 • L.a₀ t).mulVec) :
    (Dinf L κ).SmoothEllipticOn univ := by
  refine ⟨fun d i j m => ?_, fun i j m => ?_, fun x _ ξ hξ => ?_⟩
  · refine (ContDiff.contDiffOn ?_)
    fin_cases d
    · have e : (fun x : PlaneCoord => (Dinf L κ).A x 0 i j) = fun x => M0 L (x 0) i j := by
        funext x
        rw [Dinf_A_zero]
      exact e ▸ ((contDiff_M0 L h₁ i j).comp (contDiff_coord 0)).of_le (by exact_mod_cast le_top)
    · have e : (fun x : PlaneCoord => (Dinf L κ).A x 1 i j) = fun _ => (1 : Matrix ι ι ℝ) i j := by
        funext x
        rw [Dinf_A_one]
      exact e ▸ contDiff_const
  · exact (((contDiff_N0 L κ h₁ i j).comp (contDiff_coord 0)).of_le
      (by exact_mod_cast le_top)).contDiffOn
  · have e : (Dinf L κ).symbol x ξ = (L.a₁ (x 0))⁻¹ * (ξ 1 • L.a₁ (x 0) + ξ 0 • L.a₀ (x 0)) := by
      unfold ChartFirstOrder.symbol
      rw [Fin.sum_univ_two, Dinf_A_zero, Dinf_A_one, mul_add, Matrix.mul_smul, Matrix.mul_smul,
        nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (h₁ _)), M0]
      abel
    rw [e]
    refine bijective_of_det ?_
    rw [det_mul]
    refine mul_ne_zero ?_ (det_ne_zero_of_bijective (hell _ ξ hξ))
    rw [det_nonsing_inv]
    simpa using h₁ (x 0)

/-! ### The circle identity for the constant weight -/

theorem contDiff_deriv' {v : ℝ → ι → ℝ} (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (_root_.deriv v) :=
  (contDiff_infty_iff_deriv.1 hv).2

theorem eq_of_forall_integral_dot {p q : ℝ → ι → ℝ} (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    (hpp : Function.Periodic p 1) (hqp : Function.Periodic q 1)
    (h : ∀ z : ℝ → ι → ℝ, ContDiff ℝ ∞ z → Function.Periodic z 1 →
      ∫ t in (0:ℝ)..1, p t ⬝ᵥ z t = ∫ t in (0:ℝ)..1, q t ⬝ᵥ z t) : p = q := by
  set z : ℝ → ι → ℝ := p - q with hz
  have zs : ContDiff ℝ ∞ z := hp.sub hq
  have zp : Function.Periodic z 1 := hpp.sub hqp
  have cz : Continuous fun t => z t ⬝ᵥ z t := cont_dot zs.continuous zs.continuous
  have h0 : ∫ t in (0:ℝ)..1, z t ⬝ᵥ z t = 0 := by
    have e : (fun t => z t ⬝ᵥ z t) = fun t => p t ⬝ᵥ z t - q t ⬝ᵥ z t := by
      funext t
      rw [← sub_dotProduct]
      rfl
    rw [e, intervalIntegral.integral_sub
      ((cont_dot hp.continuous zs.continuous).intervalIntegrable _ _)
      ((cont_dot hq.continuous zs.continuous).intervalIntegrable _ _), h z zs zp, sub_self]
  have nonneg : ∀ t, 0 ≤ z t ⬝ᵥ z t := fun t =>
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have zero : ∀ t ∈ Ioc (0:ℝ) 1, z t = 0 := by
    intro t ht
    by_contra hne
    have hpos : 0 < z t ⬝ᵥ z t := lt_of_lt_of_le (by positivity : 0 < ‖z t‖ ^ 2)
      (sq_norm_le_dot _)
    have : 0 < ∫ t in (0:ℝ)..1, z t ⬝ᵥ z t :=
      intervalIntegral.integral_pos zero_lt_one cz.continuousOn (fun s _ => nonneg s)
        ⟨t, Ioc_subset_Icc_self ht, hpos⟩
    exact this.ne' h0
  funext t
  have : z t = 0 := by
    obtain ⟨s, hs, e⟩ := zp.exists_mem_Ioc zero_lt_one t 0
    rw [e]
    exact zero s (by simpa using hs)
  exact sub_eq_zero.1 this

theorem parts_dot {p z : ℝ → ι → ℝ} (hp : ContDiff ℝ ∞ p) (hz : ContDiff ℝ ∞ z)
    (hpp : Function.Periodic p 1) (hzp : Function.Periodic z 1) :
    ∫ t in (0:ℝ)..1, p t ⬝ᵥ _root_.deriv z t = -∫ t in (0:ℝ)..1, _root_.deriv p t ⬝ᵥ z t := by
  have dp : Differentiable ℝ p := hp.differentiable (by simp)
  have dz : Differentiable ℝ z := hz.differentiable (by simp)
  have cp' : Continuous (_root_.deriv p) := hp.continuous_deriv (by simp)
  have cz' : Continuous (_root_.deriv z) := hz.continuous_deriv (by simp)
  have d : ∀ t, HasDerivAt (fun t => p t ⬝ᵥ z t)
      (_root_.deriv p t ⬝ᵥ z t + p t ⬝ᵥ _root_.deriv z t) t := by
    intro t
    have e : (fun t => p t ⬝ᵥ z t) = fun t => ∑ i, p t i * z t i := rfl
    have e' : _root_.deriv p t ⬝ᵥ z t + p t ⬝ᵥ _root_.deriv z t =
        ∑ i, (_root_.deriv p t i * z t i + p t i * _root_.deriv z t i) := by
      simp only [dotProduct, Finset.sum_add_distrib]
    rw [e, e']
    exact HasDerivAt.sum fun i _ =>
      (hasDerivAt_pi.1 (dp t).hasDerivAt i).mul (hasDerivAt_pi.1 (dz t).hasDerivAt i)
  have i1 : IntervalIntegrable (fun t => _root_.deriv p t ⬝ᵥ z t) volume 0 1 :=
    (cont_dot cp' hz.continuous).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun t => p t ⬝ᵥ _root_.deriv z t) volume 0 1 :=
    (cont_dot hp.continuous cz').intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t) (i1.add i2)
  rw [intervalIntegral.integral_add i1 i2] at h
  have e0 : p 1 ⬝ᵥ z 1 - p 0 ⬝ᵥ z 0 = 0 := by
    have h1 : p 1 = p 0 := by simpa using hpp 0
    have h2 : z 1 = z 0 := by simpa using hzp 0
    rw [h1, h2, sub_self]
  rw [e0] at h
  linarith

theorem contDiff_mulVec_t {m : ℝ → Matrix ι ι ℝ} {v : ℝ → ι → ℝ}
    (hm : ∀ i j, ContDiff ℝ ∞ fun t => m t i j) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ fun t => m t *ᵥ v t :=
  contDiff_pi.2 fun i => ContDiff.sum fun j _ => (hm i j).mul (contDiff_pi.1 hv j)

theorem circle_identity (L : EndLimit ι) (κ : ℝ) (h₁ : ∀ t, (L.a₁ t).det ≠ 0)
    {Mm : Matrix ι ι ℝ} (hMs : Mmᵀ = Mm) (hsym : IsSymmetricFor L Mm) {w : ℝ → ι → ℝ}
    (hw : ContDiff ℝ ∞ w) (hwp : Function.Periodic w 1) (t : ℝ) :
    Mm *ᵥ (M0 L t *ᵥ _root_.deriv w t + N0 L κ t *ᵥ w t) =
      (N0 L κ t)ᵀ *ᵥ (Mm *ᵥ w t) - _root_.deriv (fun t => (M0 L t)ᵀ *ᵥ (Mm *ᵥ w t)) t := by
  have sM : ∀ i j, ContDiff ℝ ∞ fun t => M0 L t i j := contDiff_M0 L h₁
  have sN : ∀ i j, ContDiff ℝ ∞ fun t => N0 L κ t i j := contDiff_N0 L κ h₁
  have sm : ∀ i j, ContDiff ℝ ∞ fun _ : ℝ => Mm i j := fun _ _ => contDiff_const
  set A : (ℝ → ι → ℝ) → ℝ → ι → ℝ := fun z t => M0 L t *ᵥ _root_.deriv z t + N0 L κ t *ᵥ z t
    with hA
  have Aop : ∀ z t, A z t = opVal L z (_root_.deriv z) t - κ • z t := by
    intro z t
    simp only [hA, opVal, M0, N0, mulVec_add, mulVec_mulVec, sub_mulVec, smul_mulVec_assoc,
      one_mulVec]
    abel
  have sA : ∀ z : ℝ → ι → ℝ, ContDiff ℝ ∞ z → ContDiff ℝ ∞ (A z) := fun z hz =>
    (contDiff_mulVec_t sM (contDiff_deriv' hz)).add (contDiff_mulVec_t sN hz)
  have pA : ∀ z : ℝ → ι → ℝ, Function.Periodic z 1 → Function.Periodic (A z) 1 := by
    intro z hz t
    have hd : _root_.deriv z (t + 1) = _root_.deriv z t := by
      rw [← deriv_comp_add_const, show (fun x => z (x + 1)) = z from funext hz]
    simp only [hA, periodic_M0 L t, periodic_N0 L κ t, hd, hz t]
  set q : ℝ → ι → ℝ := fun t => (M0 L t)ᵀ *ᵥ (Mm *ᵥ w t) with hq
  have sq : ContDiff ℝ ∞ q := contDiff_mulVec_t (fun i j => sM j i)
    (contDiff_mulVec_t sm hw)
  have pq : Function.Periodic q 1 := fun t => by simp only [hq, periodic_M0 L t, hwp t]
  set r : ℝ → ι → ℝ := fun t => (N0 L κ t)ᵀ *ᵥ (Mm *ᵥ w t) - _root_.deriv q t with hr
  have sr : ContDiff ℝ ∞ r := (contDiff_mulVec_t (fun i j => sN j i)
    (contDiff_mulVec_t sm hw)).sub (contDiff_deriv' sq)
  have pr : Function.Periodic r 1 := by
    intro t
    have hd : _root_.deriv q (t + 1) = _root_.deriv q t := by
      rw [← deriv_comp_add_const, show (fun x => q (x + 1)) = q from funext pq]
    simp only [hr, periodic_N0 L κ t, hd, hwp t]
  suffices (fun t => Mm *ᵥ A w t) = r from congrFun this t
  refine eq_of_forall_integral_dot (contDiff_mulVec_t sm (sA w hw)) sr
    (fun t => by simp only [pA w hwp t]) pr fun z hz hzp => ?_
  have cAz : Continuous (A z) := (sA z hz).continuous
  have cz' : Continuous (_root_.deriv z) := hz.continuous_deriv (by simp)
  have cq' : Continuous (_root_.deriv q) := sq.continuous_deriv (by simp)
  have cMw : Continuous fun t => Mm *ᵥ w t := cont_const_mulVec Mm hw.continuous
  have symm : ∫ t in (0:ℝ)..1, (Mm *ᵥ A w t) ⬝ᵥ z t = ∫ t in (0:ℝ)..1, (Mm *ᵥ w t) ⬝ᵥ A z t := by
    have h := hsym w z hw hwp hz hzp
    have cw' : Continuous (_root_.deriv w) := hw.continuous_deriv (by simp)
    have c1 : Continuous fun t => opVal L w (_root_.deriv w) t :=
      cont_opVal L h₁ hw.continuous cw'
    have c2 : Continuous fun t => opVal L z (_root_.deriv z) t :=
      cont_opVal L h₁ hz.continuous cz'
    have e1 : (fun t => (Mm *ᵥ A w t) ⬝ᵥ z t) = fun t =>
        (Mm *ᵥ opVal L w (_root_.deriv w) t) ⬝ᵥ z t - κ * ((Mm *ᵥ w t) ⬝ᵥ z t) := by
      funext t
      rw [Aop, mulVec_sub, mulVec_smul, sub_dotProduct, smul_dotProduct, smul_eq_mul]
    have e2 : (fun t => (Mm *ᵥ w t) ⬝ᵥ A z t) = fun t =>
        (Mm *ᵥ w t) ⬝ᵥ opVal L z (_root_.deriv z) t - κ * ((Mm *ᵥ w t) ⬝ᵥ z t) := by
      funext t
      rw [Aop, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have i3 : IntervalIntegrable (fun t => κ * ((Mm *ᵥ w t) ⬝ᵥ z t)) volume 0 1 :=
      (continuous_const.mul (cont_dot cMw hz.continuous)).intervalIntegrable _ _
    have i1 : IntervalIntegrable (fun t => (Mm *ᵥ opVal L w (_root_.deriv w) t) ⬝ᵥ z t)
        volume 0 1 :=
      (cont_dot (cont_const_mulVec Mm c1) hz.continuous).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun t => (Mm *ᵥ w t) ⬝ᵥ opVal L z (_root_.deriv z) t)
        volume 0 1 := (cont_dot cMw c2).intervalIntegrable _ _
    rw [e1, e2, intervalIntegral.integral_sub i1 i3, intervalIntegral.integral_sub i2 i3, h]
  have adjoint : ∫ t in (0:ℝ)..1, (Mm *ᵥ w t) ⬝ᵥ A z t = ∫ t in (0:ℝ)..1, r t ⬝ᵥ z t := by
    have e1 : (fun t => (Mm *ᵥ w t) ⬝ᵥ A z t) = fun t =>
        q t ⬝ᵥ _root_.deriv z t + ((N0 L κ t)ᵀ *ᵥ (Mm *ᵥ w t)) ⬝ᵥ z t := by
      funext t
      simp only [hA, hq, dotProduct_add, dotProduct_mulVec, mulVec_transpose]
    have e2 : (fun t => r t ⬝ᵥ z t) = fun t =>
        ((N0 L κ t)ᵀ *ᵥ (Mm *ᵥ w t)) ⬝ᵥ z t - _root_.deriv q t ⬝ᵥ z t := by
      funext t
      rw [hr]
      exact sub_dotProduct _ _ _
    have cN : Continuous fun t => (N0 L κ t)ᵀ *ᵥ (Mm *ᵥ w t) :=
      (contDiff_mulVec_t (fun i j => sN j i) (contDiff_mulVec_t sm hw)).continuous
    have i1 : IntervalIntegrable (fun t => q t ⬝ᵥ _root_.deriv z t) volume 0 1 :=
      (cont_dot sq.continuous cz').intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun t => ((N0 L κ t)ᵀ *ᵥ (Mm *ᵥ w t)) ⬝ᵥ z t) volume 0 1 :=
      (cont_dot cN hz.continuous).intervalIntegrable _ _
    have i3 : IntervalIntegrable (fun t => _root_.deriv q t ⬝ᵥ z t) volume 0 1 :=
      (cont_dot cq' hz.continuous).intervalIntegrable _ _
    rw [e1, e2, intervalIntegral.integral_add i1 i2, intervalIntegral.integral_sub i2 i3,
      parts_dot sq hz pq hzp]
    ring
  exact symm.trans adjoint

/-! ### The estimate for the formal adjoint -/

/-- The reflection `s ↦ -s`. -/
def refl (y : PlaneCoord) : PlaneCoord := pt (y 0) (-y 1)

theorem refl_apply (y : PlaneCoord) : refl y = y - (2 * y 1) • planeDir 1 := by
  ext i
  fin_cases i
  · simp [refl, pt_zero, planeDir, EuclideanSpace.single_apply]
  · simp [refl, pt_one, planeDir, EuclideanSpace.single_apply]
    ring

theorem contDiff_refl : ContDiff ℝ ∞ refl := by
  have e : refl = fun y : PlaneCoord => y - (2 * y 1) • planeDir 1 := funext refl_apply
  rw [e]
  exact contDiff_id.sub ((contDiff_const.mul (contDiff_coord 1)).smul contDiff_const)

theorem fderiv_refl (y v : PlaneCoord) : fderiv ℝ refl y v = v - (2 * v 1) • planeDir 1 := by
  have h : HasFDerivAt refl
      (ContinuousLinearMap.id ℝ PlaneCoord -
        ((2 : ℝ) • (EuclideanSpace.proj 1 : PlaneCoord →L[ℝ] ℝ)).smulRight (planeDir 1)) y := by
    have e : refl = fun y : PlaneCoord => y - (2 * y 1) • planeDir 1 := funext refl_apply
    rw [e]
    exact (hasFDerivAt_id y).sub
      ((((EuclideanSpace.proj 1 : PlaneCoord →L[ℝ] ℝ).hasFDerivAt).const_mul 2).smul_const _)
  rw [h.fderiv]
  simp

theorem refl_add_period (y : PlaneCoord) : refl (y + planeDir 0) = refl y + planeDir 0 := by
  have e0 : (y + planeDir 0 : PlaneCoord) 0 = y 0 + 1 := by
    simp [planeDir, EuclideanSpace.single_apply]
  have e1 : (y + planeDir 0 : PlaneCoord) 1 = y 1 := by
    simp [planeDir, EuclideanSpace.single_apply]
  unfold refl
  rw [e0, e1, pt_period]

theorem IsCyl.refl {f : PlaneCoord → ι → ℝ} (hf : IsCyl f) : IsCyl fun y => f (refl y) := by
  obtain ⟨R, hR⟩ := hf.support
  refine ⟨hf.smooth.comp contDiff_refl, fun y => ?_, R, fun y hy => hR _ ?_⟩
  · rw [refl_add_period, hf.periodic]
  · rwa [show Cokernel.refl y 1 = -y 1 from pt_one _ _, abs_neg]

theorem D_refl {f : PlaneCoord → ι → ℝ} (hf : ContDiff ℝ ∞ f) (y : PlaneCoord) :
    D0 (fun y => f (refl y)) y = D0 f (refl y) ∧ D1 (fun y => f (refl y)) y = -D1 f (refl y) := by
  have d : ∀ v, fderiv ℝ (fun y => f (refl y)) y v =
      fderiv ℝ f (refl y) (v - (2 * v 1) • planeDir 1) := by
    intro v
    have h := fderiv_comp y ((hf.differentiable (by simp)) (refl y))
      ((contDiff_refl.differentiable (by simp)) y)
    change fderiv ℝ (f ∘ Cokernel.refl) y v = _
    rw [h, ContinuousLinearMap.comp_apply, fderiv_refl]
  refine ⟨?_, ?_⟩
  · unfold D0
    rw [d, show planeDir 0 1 = 0 by simp [planeDir, EuclideanSpace.single_apply]]
    simp
  · unfold D1
    rw [d, show planeDir 1 1 = 1 by simp [planeDir, EuclideanSpace.single_apply]]
    rw [show planeDir 1 - (2 * (1:ℝ)) • planeDir 1 = -planeDir 1 by
      rw [mul_one, two_smul]; abel]
    exact map_neg _ _

theorem integral_strip_refl {g : PlaneCoord → ℝ} (hg : IntegrableOn g strip01)
    (hg' : IntegrableOn (fun y => g (refl y)) strip01) :
    ∫ y in strip01, g (refl y) = ∫ y in strip01, g y := by
  rw [integral_strip hg, integral_strip hg']
  have e : (fun s => ∫ t in (0:ℝ)..1, g (refl (pt t s))) =
      fun s => (fun s => ∫ t in (0:ℝ)..1, g (pt t s)) (-s) := by
    funext s
    simp only [refl, pt_zero, pt_one]
  rw [e]
  exact integral_neg_eq_self (fun s => ∫ t in (0:ℝ)..1, g (pt t s)) volume

/-- Continuous functions of compact support in `s` are integrable on a period. -/
theorem IsCyl.integrable_sq {f : PlaneCoord → ι → ℝ} (hf : IsCyl f) :
    IntegrableOn (fun y => ‖f y‖ ^ 2) strip01 := by
  obtain ⟨R, hR⟩ := hf.support
  refine integrableOn_strip_of_support (hf.smooth.continuous.norm.pow 2) (R := R) fun y hy => ?_
  simp [hR y hy]

def cylFields (ι : Type) [Fintype ι] : Submodule ℝ (PlaneCoord → ι → ℝ) where
  carrier := {v | IsCyl v}
  add_mem' {v w} hv hw := by
    obtain ⟨R, hR⟩ := hv.support
    obtain ⟨S, hS⟩ := hw.support
    refine ⟨hv.smooth.add hw.smooth, fun y => ?_, max R S, fun y hy => ?_⟩
    · simp only [Pi.add_apply, hv.periodic, hw.periodic]
    · rw [Pi.add_apply, hR y (le_trans (le_max_left _ _) hy),
        hS y (le_trans (le_max_right _ _) hy), add_zero]
  zero_mem' := ⟨contDiff_const, fun _ => rfl, 0, fun _ _ => rfl⟩
  smul_mem' c v hv := by
    obtain ⟨R, hR⟩ := hv.support
    refine ⟨hv.smooth.const_smul c, fun y => ?_, R, fun y hy => ?_⟩
    · simp only [Pi.smul_apply, hv.periodic]
    · rw [Pi.smul_apply, hR y hy, smul_zero]

/-- The formal adjoint of the translation invariant operator. -/
theorem adj_Dinf_apply (L : EndLimit ι) (κ : ℝ) (h₁ : ∀ t, (L.a₁ t).det ≠ 0)
    (v : PlaneCoord → ι → ℝ) (y : PlaneCoord) :
    (adj (Dinf L κ)).applySmooth v y =
      -((M0 L (y 0))ᵀ *ᵥ D0 v y) - D1 v y + (N0 L κ (y 0))ᵀ *ᵥ v y -
        (Matrix.of fun i j => _root_.deriv (fun t => M0 L t j i) (y 0)) *ᵥ v y := by
  have d0 : (Matrix.of fun i j => fderiv ℝ (fun z => (Dinf L κ).A z 0 j i) y (planeDir 0)) =
      Matrix.of fun i j => _root_.deriv (fun t => M0 L t j i) (y 0) := by
    ext i j
    simp only [Matrix.of_apply, Dinf_A_zero]
    have h1 : HasDerivAt (fun t => M0 L t j i) (_root_.deriv (fun t => M0 L t j i) (y 0)) (y 0) :=
      (((contDiff_M0 L h₁ j i).differentiable (by simp)) (y 0)).hasDerivAt
    have h2 := h1.comp_hasFDerivAt y
      ((EuclideanSpace.proj 0 : PlaneCoord →L[ℝ] ℝ).hasFDerivAt (x := y))
    rw [show fderiv ℝ (fun z : PlaneCoord => M0 L (z 0) j i) y = _ from h2.fderiv]
    simp [planeDir, EuclideanSpace.single_apply]
  have d1 : (Matrix.of fun i j => fderiv ℝ (fun z => (Dinf L κ).A z 1 j i) y (planeDir 1)) =
      (0 : Matrix ι ι ℝ) := by
    ext i j
    simp only [Matrix.of_apply, Dinf_A_one, fderiv_const_apply, ContinuousLinearMap.zero_apply,
      Matrix.zero_apply]
  unfold ChartFirstOrder.applySmooth ChartFirstOrder.onJet adj
  simp only [Fin.sum_univ_two]
  rw [d0, d1, Dinf_A_zero, Dinf_A_one, add_zero, transpose_one]
  simp only [Dinf, D0, D1, neg_mulVec, one_mulVec, sub_mulVec]
  abel

theorem adjoint_factor (L : EndLimit ι) (κ : ℝ) (h₁ : ∀ t, (L.a₁ t).det ≠ 0)
    {Mm : Matrix ι ι ℝ} (hMs : Mmᵀ = Mm) (hsym : IsSymmetricFor L Mm) {w : PlaneCoord → ι → ℝ}
    (hw : IsCyl w) (y : PlaneCoord) :
    (adj (Dinf L κ)).applySmooth (fun z => Mm *ᵥ w z) y =
      Mm *ᵥ (-D1 w y + (M0 L (y 0) *ᵥ D0 w y + N0 L κ (y 0) *ᵥ w y)) := by
  have hy : pt (y 0) (y 1) = y := by
    ext i
    fin_cases i
    · exact pt_zero _ _
    · exact pt_one _ _
  obtain ⟨hs, hp⟩ := hw.slice (y 1)
  set z : ℝ → ι → ℝ := fun t => w (pt t (y 1)) with hz
  have zd : _root_.deriv z (y 0) = D0 w y := by
    rw [hz, deriv_slice hw.smooth]
    simp only [hy]
  have z0 : z (y 0) = w y := by rw [hz]; simp only [hy]
  have lin : ∀ u : PlaneCoord, fderiv ℝ (fun z => Mm *ᵥ w z) y u = Mm *ᵥ fderiv ℝ w y u := by
    intro u
    have h := (LinearMap.toContinuousLinearMap (Matrix.mulVecLin Mm)).hasFDerivAt.comp y
      ((hw.smooth.differentiable (by simp)) y).hasFDerivAt
    rw [show fderiv ℝ (fun z => Mm *ᵥ w z) y = _ from h.fderiv]
    rfl
  have d0 : D0 (fun z => Mm *ᵥ w z) y = Mm *ᵥ D0 w y := lin _
  have d1 : D1 (fun z => Mm *ᵥ w z) y = Mm *ᵥ D1 w y := lin _
  have dq : _root_.deriv (fun t => (M0 L t)ᵀ *ᵥ (Mm *ᵥ z t)) (y 0) =
      (Matrix.of fun i j => _root_.deriv (fun t => M0 L t j i) (y 0)) *ᵥ (Mm *ᵥ w y) +
        (M0 L (y 0))ᵀ *ᵥ (Mm *ᵥ D0 w y) := by
    have hM : ∀ i j, HasDerivAt (fun t => M0 L t j i) (_root_.deriv (fun t => M0 L t j i) (y 0))
        (y 0) := fun i j => (((contDiff_M0 L h₁ j i).differentiable (by simp)) (y 0)).hasDerivAt
    have hz' : HasDerivAt (fun t => Mm *ᵥ z t) (Mm *ᵥ D0 w y) (y 0) := by
      have h0 : HasDerivAt z (D0 w y) (y 0) := by
        rw [← zd]
        exact ((hs.differentiable (by simp)) (y 0)).hasDerivAt
      exact (LinearMap.toContinuousLinearMap (Matrix.mulVecLin Mm)).hasFDerivAt.comp_hasDerivAt
        (y 0) h0
    refine (hasDerivAt_pi.2 fun i => ?_).deriv
    have h := HasDerivAt.sum (u := Finset.univ) (x := y 0) (A := fun j t =>
        M0 L t j i * (Mm *ᵥ z t) j) fun j _ => (hM i j).mul (hasDerivAt_pi.1 hz' j)
    refine h.congr_deriv ?_
    rw [Finset.sum_add_distrib, z0]
    rfl
  have ci := circle_identity L κ h₁ hMs hsym hs hp (y 0)
  rw [zd, z0, dq] at ci
  have d0' : D0 (fun z => Mm *ᵥ w z) y = Mm *ᵥ D0 w y := d0
  rw [adj_Dinf_apply L κ h₁, d0', d1, mulVec_add, mulVec_neg, ci]
  abel

/-- `‖v‖ ≤ C ‖P* v‖` on the cylinder. -/
theorem adjoint_estimate (D : CylindricalEllipticData ι) (k : ℕ) (δb δm : ℝ)
    (hD : D.Admissible k δb δm) (e : D.E) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ v : PlaneCoord → ι → ℝ, IsCyl v →
      (∫ y in strip01, ‖v y‖ ^ 2) ≤ K * ∫ y in strip01,
        ‖(adj (Dinf (D.endData e).limit (σ * D.endWeight δb δm e))).applySmooth v y‖ ^ 2 := by
  obtain ⟨h₁, -, Mm, hMs, hlow, hsym, -⟩ := end_circle D k δb δm hD e σ hσ
  obtain ⟨K, hK0, hK⟩ := end_smooth D k δb δm hD e σ hσ
  set L := (D.endData e).limit with hL
  set κ := σ * D.endWeight δb δm e with hκ
  have hdet : Mm.det ≠ 0 := by
    intro h0
    obtain ⟨x, hx, hMx⟩ := exists_mulVec_eq_zero_iff.2 h0
    have h1 := hlow x
    rw [hMx, dotProduct_zero] at h1
    have h2 : ‖x‖ ^ 2 ≤ 0 := (sq_norm_le_dot x).trans h1
    have h3 : ‖x‖ = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h2 (sq_nonneg _))
    exact hx (norm_eq_zero.1 h3)
  have hu : IsUnit Mm.det := isUnit_iff_ne_zero.2 hdet
  set a := mnorm Mm with ha
  set b := mnorm Mm⁻¹ with hb
  refine ⟨a ^ 2 * K * b ^ 2, by positivity, fun v hv => ?_⟩
  set w : PlaneCoord → ι → ℝ := fun y => Mm⁻¹ *ᵥ v y with hwdef
  have hw : IsCyl w := by
    obtain ⟨R, hR⟩ := hv.support
    refine ⟨?_, fun y => by simp only [hwdef, hv.periodic], R, fun y hy => by
      simp only [hwdef, hR y hy, mulVec_zero]⟩
    exact (LinearMap.toContinuousLinearMap (Matrix.mulVecLin Mm⁻¹)).contDiff.comp hv.smooth
  have hMw : (fun z => Mm *ᵥ w z) = v := by
    funext z
    rw [hwdef]
    simp only [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  set P : PlaneCoord → ι → ℝ := (adj (Dinf L κ)).applySmooth v with hP
  have hPw : ∀ y, P y = Mm *ᵥ (-D1 w y + (M0 L (y 0) *ᵥ D0 w y + N0 L κ (y 0) *ᵥ w y)) := by
    intro y
    have h := adjoint_factor L κ h₁ hMs hsym hw y
    rw [hMw] at h
    exact h
  have hpop : ∀ y, Pop L κ (fun y => w (refl y)) y = Mm⁻¹ *ᵥ P (refl y) := by
    intro y
    obtain ⟨d0, d1⟩ := D_refl hw.smooth y
    have e0 : (refl y) 0 = y 0 := pt_zero _ _
    have inv : ∀ x : ι → ℝ, Mm⁻¹ *ᵥ (Mm *ᵥ x) = x := fun x => by
      rw [mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]
    unfold Pop
    rw [d1, Bop_eq, d0, hPw, inv, e0]
  have wR : IsCyl fun y => w (refl y) := IsCyl.refl hw
  have Pc : Continuous P := by
    have e : P = fun y => Mm *ᵥ (-D1 w y + (M0 L (y 0) *ᵥ D0 w y + N0 L κ (y 0) *ᵥ w y)) :=
      funext hPw
    rw [e]
    refine cont_const_mulVec Mm ?_
    have c0 : Continuous (D0 w) := (contDiff_D w hw.smooth _).continuous
    have c1 : Continuous (D1 w) := (contDiff_D w hw.smooth _).continuous
    exact c1.neg.add ((cont_mulVec (fun i j => (continuous_M0 L h₁ i j).comp (continuous_coord 0))
      c0).add (cont_mulVec (fun i j => (continuous_N0 L κ h₁ i j).comp (continuous_coord 0))
      hw.smooth.continuous))
  obtain ⟨R, hR⟩ := hw.support
  have Psupp : ∀ y : PlaneCoord, R + 1 ≤ |y 1| → P y = 0 := by
    intro y hy
    rw [hPw, D0, D1, fderiv_support hR y _ hy, fderiv_support hR y _ hy, hR y (by linarith)]
    simp
  have iP : IntegrableOn (fun y => ‖P y‖ ^ 2) strip01 :=
    integrableOn_strip_of_support (Pc.norm.pow 2) (R := R + 1) fun y hy => by
      simp [Psupp y hy]
  have iPR : IntegrableOn (fun y => ‖P (refl y)‖ ^ 2) strip01 := by
    refine integrableOn_strip_of_support ((Pc.comp contDiff_refl.continuous).norm.pow 2)
      (R := R + 1) fun y hy => ?_
    have : R + 1 ≤ |(refl y) 1| := by
      rw [show (refl y) 1 = -y 1 from pt_one _ _, abs_neg]
      exact hy
    simp [Psupp _ this]
  have h1 : (∫ y in strip01, ‖v y‖ ^ 2) ≤ a ^ 2 * ∫ y in strip01, ‖w y‖ ^ 2 := by
    rw [← integral_mul_left]
    refine integral_mono (IsCyl.integrable_sq hv) ((IsCyl.integrable_sq hw).const_mul _) fun y => ?_
    have h := norm_mulVec_le Mm (w y)
    rw [show Mm *ᵥ w y = v y from congrFun hMw y] at h
    calc ‖v y‖ ^ 2 ≤ (a * ‖w y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
      _ = a ^ 2 * ‖w y‖ ^ 2 := mul_pow _ _ _
  have h2 : (∫ y in strip01, ‖w y‖ ^ 2) = ∫ y in strip01, ‖w (refl y)‖ ^ 2 :=
    (integral_strip_refl (g := fun y => ‖w y‖ ^ 2) (IsCyl.integrable_sq hw)
      (IsCyl.integrable_sq wR)).symm
  have h3 : (∫ y in strip01, ‖Pop L κ (fun y => w (refl y)) y‖ ^ 2) ≤
      b ^ 2 * ∫ y in strip01, ‖P y‖ ^ 2 := by
    rw [← integral_strip_refl (g := fun y => ‖P y‖ ^ 2) iP iPR, ← integral_mul_left]
    refine integral_mono_of_nonneg (Eventually.of_forall fun y => sq_nonneg _)
      (iPR.const_mul _) (Eventually.of_forall fun y => ?_)
    simp only [hpop]
    calc ‖Mm⁻¹ *ᵥ P (refl y)‖ ^ 2 ≤ (b * ‖P (refl y)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_mulVec_le _ _) 2
      _ = b ^ 2 * ‖P (refl y)‖ ^ 2 := mul_pow _ _ _
  have h4 := (hK _ wR).1
  calc (∫ y in strip01, ‖v y‖ ^ 2) ≤ a ^ 2 * ∫ y in strip01, ‖w (refl y)‖ ^ 2 := h2 ▸ h1
    _ ≤ a ^ 2 * (K * (b ^ 2 * ∫ y in strip01, ‖P y‖ ^ 2)) := by
        refine mul_le_mul_of_nonneg_left (h4.trans (mul_le_mul_of_nonneg_left h3 hK0))
          (sq_nonneg _)
    _ = a ^ 2 * K * b ^ 2 * ∫ y in strip01, ‖P y‖ ^ 2 := by ring

end ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel
end
