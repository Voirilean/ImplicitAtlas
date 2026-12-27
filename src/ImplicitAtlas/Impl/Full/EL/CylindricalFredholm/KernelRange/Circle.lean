import Mathlib
import ImplicitAtlas.Specs.Full.EL.CylindricalElliptic

/-!
# The asymptotic operator on the circle

If `δ` is not an eigenvalue of `A u = a₁⁻¹ (a₀ u' + b u)` then `‖v‖ ≤ C ‖A v - δ v‖` in `L²` for
smooth `1`-periodic `v` (Arzelà–Ascoli and the weak form of the eigenvalue equation).
-/

noncomputable section
namespace ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.KernelRange
open ImplicitAtlas.Full.EL MeasureTheory Filter Set Matrix
open scoped ENNReal Topology ContDiff RealInnerProductSpace

variable {ι : Type} [Fintype ι]

/-! ### Matrices -/

def mnorm (M : Matrix ι ι ℝ) : ℝ := ∑ i, ∑ j, |M i j|

theorem mnorm_nonneg (M : Matrix ι ι ℝ) : 0 ≤ mnorm M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem norm_mulVec_le (M : Matrix ι ι ℝ) (x : ι → ℝ) : ‖M *ᵥ x‖ ≤ mnorm M * ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (mnorm_nonneg M) (norm_nonneg x))).2 fun i => ?_
  have h1 : |(M *ᵥ x) i| ≤ ∑ j, |M i j| * ‖x‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    simpa [Real.norm_eq_abs] using norm_le_pi_norm x j
  rw [Real.norm_eq_abs]
  refine h1.trans ?_
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg x)
  exact Finset.single_le_sum (f := fun i => ∑ j, |M i j|)
    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)

theorem continuous_mnorm {X : Type*} [TopologicalSpace X] {m : X → Matrix ι ι ℝ}
    (h : ∀ i j, Continuous fun x => m x i j) : Continuous fun x => mnorm (m x) :=
  continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => (h i j).abs

theorem exists_bound_periodic {g : ℝ → ℝ} (hg : Continuous g) (hp : Function.Periodic g 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t, g t ≤ K := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).bddAbove_image hg.continuousOn
  refine ⟨max K 0, le_max_right _ _, fun t => ?_⟩
  obtain ⟨y, hy, he⟩ := hp.exists_mem_Ico₀ one_pos t
  rw [he]
  exact (hK ⟨y, ⟨hy.1, hy.2.le⟩, rfl⟩).trans (le_max_left _ _)

theorem contDiffOn_det [DecidableEq ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : E → Matrix ι ι ℝ} {U : Set E} {n : WithTop ℕ∞}
    (h : ∀ i j, ContDiffOn ℝ n (fun x => m x i j) U) : ContDiffOn ℝ n (fun x => (m x).det) U := by
  simp only [det_apply']
  exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun i _ => h _ _)

theorem contDiffOn_inv [DecidableEq ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : E → Matrix ι ι ℝ} {U : Set E} {n : WithTop ℕ∞}
    (h : ∀ i j, ContDiffOn ℝ n (fun x => m x i j) U) (hd : ∀ x ∈ U, (m x).det ≠ 0) (i j : ι) :
    ContDiffOn ℝ n (fun x => (m x)⁻¹ i j) U := by
  have e : (fun x => (m x)⁻¹ i j) = fun x => (m x).det⁻¹ * ((m x).updateRow j (Pi.single i 1)).det := by
    funext x
    rw [inv_def, Ring.inverse_eq_inv', smul_apply, adjugate_apply, smul_eq_mul]
  rw [e]
  refine ((contDiffOn_det h).inv hd).mul (contDiffOn_det fun a b => ?_)
  by_cases hab : a = j
  · subst hab
    simp only [updateRow_self]
    exact contDiffOn_const
  · simp only [updateRow_ne hab]
    exact h a b

theorem det_ne_zero_of_bijective [DecidableEq ι] {M : Matrix ι ι ℝ}
    (h : Function.Bijective M.mulVec) : M.det ≠ 0 := by
  have : IsUnit M := mulVec_injective_iff_isUnit.1 h.1
  exact ((isUnit_iff_isUnit_det M).1 this).ne_zero

theorem sq_norm_le_dot (x : ι → ℝ) : ‖x‖ ^ 2 ≤ x ⬝ᵥ x := by
  have h0 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have h : ‖x‖ ≤ Real.sqrt (x ⬝ᵥ x) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    rw [Real.norm_eq_abs]
    refine Real.abs_le_sqrt ?_
    rw [sq]
    exact Finset.single_le_sum (f := fun i => x i * x i) (fun i _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  have := pow_le_pow_left₀ (norm_nonneg x) h 2
  rwa [Real.sq_sqrt h0] at this

theorem dot_le_sq_norm (x : ι → ℝ) : x ⬝ᵥ x ≤ Fintype.card ι * ‖x‖ ^ 2 := by
  have h : ∀ i, x i * x i ≤ ‖x‖ ^ 2 := fun i => by
    have := norm_le_pi_norm x i
    rw [Real.norm_eq_abs] at this
    have := pow_le_pow_left₀ (abs_nonneg _) this 2
    rwa [sq_abs, sq] at this
  refine (Finset.sum_le_sum fun i _ => h i).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-! ### Periodic functions as classes on the circle -/

def ev (x : ι → ℝ) : EuclideanSpace ℝ ι := (EuclideanSpace.equiv ι ℝ).symm x

theorem inner_ev (x y : ι → ℝ) : ⟪ev x, ev y⟫ = x ⬝ᵥ y := by
  simp [PiLp.inner_apply, dotProduct, ev, mul_comm]

theorem continuous_ev {v : ℝ → ι → ℝ} (h : Continuous v) : Continuous fun t => ev (v t) :=
  (EuclideanSpace.equiv ι ℝ).symm.continuous.comp h

theorem memOrbit {F : Type*} [NormedAddCommGroup F] {f : ℝ → F} (hf : Continuous f) :
    Memℒp f 2 orbitMeasure := by
  haveI : IsFiniteMeasure orbitMeasure := by
    unfold orbitMeasure
    exact ⟨by simp⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuousOn
  refine Memℒp.of_bound ?_ C ?_
  · unfold orbitMeasure
    exact hf.aestronglyMeasurable
  · unfold orbitMeasure
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hC t ⟨ht.1.le, ht.2⟩

def cls (v : ℝ → ι → ℝ) (h : Continuous v) : OrbitL2 (EuclideanSpace ℝ ι) :=
  (memOrbit (continuous_ev h)).toLp _

theorem coe_cls (v : ℝ → ι → ℝ) (h : Continuous v) :
    ∀ᵐ t ∂orbitMeasure, cls v h t = ev (v t) := (memOrbit (continuous_ev h)).coeFn_toLp

theorem integral_orbit (g : ℝ → ℝ) : ∫ t, g t ∂orbitMeasure = ∫ t in (0:ℝ)..1, g t := by
  unfold orbitMeasure
  rw [intervalIntegral.integral_of_le zero_le_one]

/-- A weak derivative on the circle from the integration by parts identity. -/
theorem isOrbitDerivative_cls {v w : ℝ → ι → ℝ} (hv : Continuous v) (hw : Continuous w)
    (H : ∀ f : ℝ → EuclideanSpace ℝ ι, ContDiff ℝ ∞ f → Function.Periodic f 1 →
      ∫ t in (0:ℝ)..1, ⟪ev (w t), f t⟫ = -∫ t in (0:ℝ)..1, ⟪ev (v t), deriv f t⟫) :
    IsOrbitDerivative (cls v hv) (cls w hw) := by
  rintro φ dφ ⟨f, hf, hp, h1, h2⟩
  unfold orbitInner
  rw [L2.inner_def, L2.inner_def]
  have e1 : (∫ t, ⟪cls w hw t, φ t⟫ ∂orbitMeasure) = ∫ t, ⟪ev (w t), f t⟫ ∂orbitMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [coe_cls w hw, h1] with t a b
    rw [a, b]
  have e2 : (∫ t, ⟪cls v hv t, dφ t⟫ ∂orbitMeasure) =
      ∫ t, ⟪ev (v t), deriv f t⟫ ∂orbitMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [coe_cls v hv, h2] with t a b
    rw [a, b]
  rw [e1, e2, integral_orbit, integral_orbit]
  exact H f hf hp

theorem hasDerivAt_ev {v : ℝ → ι → ℝ} (hv : ContDiff ℝ ∞ v) (t : ℝ) :
    HasDerivAt (fun t => ev (v t)) (ev (deriv v t)) t :=
  ((EuclideanSpace.equiv ι ℝ).symm.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt t
    ((hv.differentiable (by simp)).differentiableAt.hasDerivAt)

theorem contDiff_deriv_top {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {v : ℝ → F}
    (hv : ContDiff ℝ ∞ v) : Continuous (deriv v) := hv.continuous_deriv (by simp)

theorem parts_periodic {v : ℝ → ι → ℝ} (hv : ContDiff ℝ ∞ v) (hvp : Function.Periodic v 1)
    {f : ℝ → EuclideanSpace ℝ ι} (hf : ContDiff ℝ ∞ f) (hfp : Function.Periodic f 1) :
    ∫ t in (0:ℝ)..1, ⟪ev (deriv v t), f t⟫ = -∫ t in (0:ℝ)..1, ⟪ev (v t), deriv f t⟫ := by
  have hd : ∀ t, HasDerivAt (fun t => ⟪ev (v t), f t⟫)
      (⟪ev (v t), deriv f t⟫ + ⟪ev (deriv v t), f t⟫) t := fun t =>
    (hasDerivAt_ev hv t).inner ℝ ((hf.differentiable (by simp)).differentiableAt.hasDerivAt)
  have c1 : Continuous fun t => ⟪ev (v t), deriv f t⟫ :=
    (continuous_ev hv.continuous).inner (contDiff_deriv_top hf)
  have c2 : Continuous fun t => ⟪ev (deriv v t), f t⟫ :=
    (continuous_ev (contDiff_deriv_top hv)).inner hf.continuous
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
    (fun t _ => hd t) ((c1.add c2).intervalIntegrable _ _)
  have e : (⟪ev (v 1), f 1⟫ : ℝ) = ⟪ev (v 0), f 0⟫ := by
    have a : v 1 = v 0 := by simpa using hvp 0
    have b : f 1 = f 0 := by simpa using hfp 0
    rw [a, b]
  rw [e, sub_self, intervalIntegral.integral_add (c1.intervalIntegrable _ _)
    (c2.intervalIntegrable _ _)] at h
  linarith

theorem isOrbitDerivative_smooth {v : ℝ → ι → ℝ} (hv : ContDiff ℝ ∞ v)
    (hvp : Function.Periodic v 1) :
    IsOrbitDerivative (cls v hv.continuous) (cls (deriv v) (contDiff_deriv_top hv)) :=
  isOrbitDerivative_cls _ _ fun _ hf hp => parts_periodic hv hvp hf hp

theorem mem_orbitH1_smooth {v : ℝ → ι → ℝ} (hv : ContDiff ℝ ∞ v) (hvp : Function.Periodic v 1) :
    cls v hv.continuous ∈ orbitH1 (EuclideanSpace ℝ ι) :=
  ⟨_, isOrbitDerivative_smooth hv hvp⟩

/-! ### The operator on smooth functions -/

variable [DecidableEq ι] (L : EndLimit ι)

/-- `a₁⁻¹ (a₀ w + b v)`. -/
def opVal (v w : ℝ → ι → ℝ) (t : ℝ) : ι → ℝ := (L.a₁ t)⁻¹ *ᵥ (L.a₀ t *ᵥ w t + L.b t *ᵥ v t)

theorem cont_entry {m : ℝ → Matrix ι ι ℝ} (h : IsPeriodicSmoothMatrix m) (i j : ι) :
    Continuous fun t => m t i j := (h.2 i j).continuous

theorem cont_mulVec {X : Type*} [TopologicalSpace X] {m : X → Matrix ι ι ℝ} {v : X → ι → ℝ}
    (hm : ∀ i j, Continuous fun x => m x i j) (hv : Continuous v) :
    Continuous fun x => m x *ᵥ v x :=
  continuous_pi fun i => continuous_finset_sum _ fun j _ =>
    (hm i j).mul ((continuous_apply j).comp hv)

theorem cont_inv_entry (h : ∀ t, (L.a₁ t).det ≠ 0) (i j : ι) :
    Continuous fun t => (L.a₁ t)⁻¹ i j := by
  have := contDiffOn_inv (m := L.a₁) (U := univ) (n := ∞)
    (fun a b => (L.smooth_a₁.2 a b).contDiffOn) (fun t _ => h t) i j
  exact (contDiffOn_univ.1 this).continuous

theorem cont_opVal (h : ∀ t, (L.a₁ t).det ≠ 0) {v w : ℝ → ι → ℝ} (hv : Continuous v)
    (hw : Continuous w) : Continuous (opVal L v w) :=
  cont_mulVec (cont_inv_entry L h)
    ((cont_mulVec (cont_entry L.smooth_a₀) hw).add (cont_mulVec (cont_entry L.smooth_b) hv))

/-- The asymptotic operator on the class of a function with a continuous weak derivative. -/
theorem asymptotic_cls (h : ∀ t, (L.a₁ t).det ≠ 0) {A : OrbitOperator (EuclideanSpace ℝ ι)}
    (hA : IsLimitAsymptoticOperator L A) {v w : ℝ → ι → ℝ} (hv : Continuous v) (hw : Continuous w)
    (hd : IsOrbitDerivative (cls v hv) (cls w hw)) :
    A ⟨cls v hv, ⟨_, hd⟩⟩ = cls (opVal L v w) (cont_opVal L h hv hw) := by
  refine (hA _ _).2 ⟨_, hd, ?_⟩
  filter_upwards [coe_cls v hv, coe_cls w hw, coe_cls _ (cont_opVal L h hv hw)] with t a b c
  rw [c, b]
  show ev (opVal L v w t) = eucMulVec (L.a₁ t)⁻¹ (eucMulVec (L.a₀ t) (ev (w t)) +
    eucMulVec (L.b t) (cls v hv t))
  rw [a]
  rfl

/-! ### The lower bound -/

theorem sq_integral_le {g : ℝ → ℝ} (hg : Continuous g) {a b ε : ℝ} (hab : a ≤ b) (hε : 0 < ε) :
    ∫ t in a..b, g t ≤ (ε * (b - a) + (∫ t in a..b, g t ^ 2) / ε) / 2 := by
  have h : ∫ t in a..b, g t ≤ ∫ t in a..b, (ε + g t ^ 2 / ε) / 2 := by
    refine intervalIntegral.integral_mono_on hab (hg.intervalIntegrable _ _)
      (((continuous_const.add ((hg.pow 2).div_const _)).div_const _).intervalIntegrable _ _)
      fun t _ => ?_
    have h1 : g t * (2 * ε) ≤ ε ^ 2 + g t ^ 2 := by nlinarith [sq_nonneg (g t - ε)]
    have h2 : (ε + g t ^ 2 / ε) / 2 = (ε ^ 2 + g t ^ 2) / (2 * ε) := by
      field_simp
      ring
    rw [h2, le_div_iff₀ (by positivity)]
    exact h1
  have e : ∫ t in a..b, (ε + g t ^ 2 / ε) / 2 = (ε * (b - a) + (∫ t in a..b, g t ^ 2) / ε) / 2 := by
    rw [intervalIntegral.integral_div, intervalIntegral.integral_add
      (continuous_const.intervalIntegrable _ _) (((hg.pow 2).div_const _).intervalIntegrable _ _),
      intervalIntegral.integral_div, intervalIntegral.integral_const, smul_eq_mul, mul_comm ε]
  exact h.trans e.le

set_option maxHeartbeats 1000000 in
/-- `δ` not an eigenvalue: a lower bound for `A - δ` in `L²` on smooth periodic functions. -/
theorem circle_bound (h₁ : ∀ t, (L.a₁ t).det ≠ 0) (h₀ : ∀ t, (L.a₀ t).det ≠ 0)
    {A : OrbitOperator (EuclideanSpace ℝ ι)} (hA : IsLimitAsymptoticOperator L A) (δ : ℝ)
    (hδ : δ ∉ endEigenvalues (orbitH1 (EuclideanSpace ℝ ι)) A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : ℝ → ι → ℝ, ContDiff ℝ ∞ v → Function.Periodic v 1 →
      ∫ t in (0:ℝ)..1, ‖v t‖ ^ 2 ≤
        C * ∫ t in (0:ℝ)..1, ‖opVal L v (deriv v) t - δ • v t‖ ^ 2 := by
  by_contra hcon
  push_neg at hcon
  have H : ∀ n : ℕ, ∃ v : ℝ → ι → ℝ, ContDiff ℝ ∞ v ∧ Function.Periodic v 1 ∧
      (∫ t in (0:ℝ)..1, ‖v t‖ ^ 2) = 1 ∧
      (∫ t in (0:ℝ)..1, ‖opVal L v (deriv v) t - δ • v t‖ ^ 2) ≤ 1 / ((n:ℝ) + 1) := by
    intro n
    obtain ⟨v, hv, hp, hlt⟩ := hcon ((n:ℝ) + 1) (by positivity)
    set I := ∫ t in (0:ℝ)..1, ‖v t‖ ^ 2 with hI
    set J := ∫ t in (0:ℝ)..1, ‖opVal L v (deriv v) t - δ • v t‖ ^ 2 with hJ
    have hJ0 : 0 ≤ J := intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
    have hI0 : 0 < I := lt_of_le_of_lt (mul_nonneg (by positivity) hJ0) hlt
    set c : ℝ := (Real.sqrt I)⁻¹ with hc
    have hc2 : c ^ 2 = I⁻¹ := by rw [hc, inv_pow, Real.sq_sqrt hI0.le]
    have hsm : ContDiff ℝ ∞ (c • v) := hv.const_smul c
    have hder : deriv (c • v) = c • deriv v := by
      funext t
      exact deriv_const_smul c (hv.differentiable (by simp)).differentiableAt
    have hop : ∀ t, opVal L (c • v) (deriv (c • v)) t - δ • (c • v) t =
        c • (opVal L v (deriv v) t - δ • v t) := by
      intro t
      rw [hder]
      simp only [opVal, Pi.smul_apply, mulVec_smul, ← smul_add]
      rw [smul_sub, smul_comm c δ]
    refine ⟨c • v, hsm, fun t => by simp [hp t], ?_, ?_⟩
    · have e : (fun t => ‖(c • v) t‖ ^ 2) = fun t => c ^ 2 * ‖v t‖ ^ 2 := by
        funext t
        rw [Pi.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      rw [e, intervalIntegral.integral_const_mul, ← hI, hc2, inv_mul_cancel₀ hI0.ne']
    · have e : (fun t => ‖opVal L (c • v) (deriv (c • v)) t - δ • (c • v) t‖ ^ 2) =
          fun t => c ^ 2 * ‖opVal L v (deriv v) t - δ • v t‖ ^ 2 := by
        funext t
        rw [hop, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      rw [e, intervalIntegral.integral_const_mul, ← hJ, hc2, le_div_iff₀ (by positivity)]
      have : J * ((n:ℝ) + 1) ≤ I := by rw [mul_comm]; exact hlt.le
      calc I⁻¹ * J * ((n:ℝ) + 1) = I⁻¹ * (J * ((n:ℝ) + 1)) := by ring
        _ ≤ I⁻¹ * I := mul_le_mul_of_nonneg_left this (inv_nonneg.2 hI0.le)
        _ = 1 := inv_mul_cancel₀ hI0.ne'
  choose v hv hp h1 h2 using H
  -- coefficient bounds
  obtain ⟨K₀, hK₀, hb₀⟩ := exists_bound_periodic
    (g := fun t => mnorm (L.a₀ t)⁻¹) (continuous_mnorm fun i j => by
      have := contDiffOn_inv (m := L.a₀) (U := univ) (n := ∞)
        (fun a b => (L.smooth_a₀.2 a b).contDiffOn) (fun t _ => h₀ t) i j
      exact (contDiffOn_univ.1 this).continuous)
    (fun t => by
      show mnorm (L.a₀ (t + 1))⁻¹ = mnorm (L.a₀ t)⁻¹
      rw [L.smooth_a₀.1 t])
  obtain ⟨K₁, hK₁, hb₁⟩ := exists_bound_periodic
    (g := fun t => mnorm (L.a₁ t)) (continuous_mnorm (cont_entry L.smooth_a₁))
    (fun t => by
      show mnorm (L.a₁ (t + 1)) = mnorm (L.a₁ t)
      rw [L.smooth_a₁.1 t])
  obtain ⟨K₂, hK₂, hb₂⟩ := exists_bound_periodic
    (g := fun t => mnorm (L.b t)) (continuous_mnorm (cont_entry L.smooth_b))
    (fun t => by
      show mnorm (L.b (t + 1)) = mnorm (L.b t)
      rw [L.smooth_b.1 t])
  -- the derivative from the operator
  have hsolve : ∀ (x y : ι → ℝ) (t : ℝ),
      y = (L.a₀ t)⁻¹ *ᵥ (L.a₁ t *ᵥ ((L.a₁ t)⁻¹ *ᵥ (L.a₀ t *ᵥ y + L.b t *ᵥ x)) - L.b t *ᵥ x) := by
    intro x y t
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (h₁ t)), one_mulVec,
      add_sub_cancel_right, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (h₀ t)),
      one_mulVec]
  set f : ℕ → ℝ → ι → ℝ := fun n t => opVal L (v n) (deriv (v n)) t - δ • v n t with hf
  have hderiv : ∀ n t, deriv (v n) t =
      (L.a₀ t)⁻¹ *ᵥ (L.a₁ t *ᵥ (f n t + δ • v n t) - L.b t *ᵥ v n t) := by
    intro n t
    have e : f n t + δ • v n t = opVal L (v n) (deriv (v n)) t := by simp [hf]
    rw [e]
    exact hsolve _ _ t
  have cf : ∀ n, Continuous (f n) := fun n =>
    (cont_opVal L h₁ (hv n).continuous (contDiff_deriv_top (hv n))).sub
      ((hv n).continuous.const_smul δ)
  set K : ℝ := K₀ * (K₁ * (1 + |δ|) + K₂) with hK
  have hK0 : 0 ≤ K := by positivity
  have hbound : ∀ n t, ‖deriv (v n) t‖ ≤ K * (‖f n t‖ + ‖v n t‖) := by
    intro n t
    rw [hderiv n t]
    have s1 : ‖f n t + δ • v n t‖ ≤ ‖f n t‖ + |δ| * ‖v n t‖ := by
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_smul, Real.norm_eq_abs]
    have s2 : ‖L.a₁ t *ᵥ (f n t + δ • v n t) - L.b t *ᵥ v n t‖ ≤
        K₁ * (‖f n t‖ + |δ| * ‖v n t‖) + K₂ * ‖v n t‖ := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · exact (norm_mulVec_le _ _).trans
          (mul_le_mul (hb₁ t) s1 (norm_nonneg _) hK₁)
      · exact (norm_mulVec_le _ _).trans (mul_le_mul_of_nonneg_right (hb₂ t) (norm_nonneg _))
    have s3 : K₁ * (‖f n t‖ + |δ| * ‖v n t‖) + K₂ * ‖v n t‖ ≤
        (K₁ * (1 + |δ|) + K₂) * (‖f n t‖ + ‖v n t‖) := by
      have a := norm_nonneg (f n t)
      have b := norm_nonneg (v n t)
      nlinarith [mul_nonneg (mul_nonneg hK₁ (abs_nonneg δ)) a, mul_nonneg hK₁ b,
        mul_nonneg hK₂ a]
    refine (norm_mulVec_le _ _).trans ?_
    rw [hK, mul_assoc]
    exact mul_le_mul (hb₀ t) (s2.trans s3) (norm_nonneg _) hK₀
  set M : ℝ := 2 * K ^ 2 * 2 + 1 with hM
  have hM0 : 0 < M := by positivity
  have hf1 : ∀ n, (∫ t in (0:ℝ)..1, ‖f n t‖ ^ 2) ≤ 1 := fun n =>
    (h2 n).trans (by
      rw [div_le_one (by positivity)]
      have : (0:ℝ) ≤ n := Nat.cast_nonneg n
      linarith)
  have cd : ∀ n, Continuous fun t => ‖deriv (v n) t‖ := fun n => (contDiff_deriv_top (hv n)).norm
  have hD : ∀ n, (∫ t in (0:ℝ)..1, ‖deriv (v n) t‖ ^ 2) ≤ M := by
    intro n
    have i1 : IntervalIntegrable (fun t => ‖f n t‖ ^ 2) volume 0 1 :=
      ((cf n).norm.pow 2).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun t => ‖v n t‖ ^ 2) volume 0 1 :=
      ((hv n).continuous.norm.pow 2).intervalIntegrable _ _
    have le : (∫ t in (0:ℝ)..1, ‖deriv (v n) t‖ ^ 2) ≤
        ∫ t in (0:ℝ)..1, 2 * K ^ 2 * (‖f n t‖ ^ 2 + ‖v n t‖ ^ 2) := by
      refine intervalIntegral.integral_mono_on zero_le_one
        (((cd n).pow 2).intervalIntegrable _ _) ((i1.add i2).const_mul _) fun t _ => ?_
      have := pow_le_pow_left₀ (norm_nonneg _) (hbound n t) 2
      refine this.trans ?_
      rw [mul_pow]
      nlinarith [mul_nonneg (sq_nonneg K) (sq_nonneg (‖f n t‖ - ‖v n t‖))]
    refine le.trans ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add i1 i2, hM]
    have := mul_le_mul_of_nonneg_left (add_le_add (hf1 n) (h1 n).le)
      (by positivity : (0:ℝ) ≤ 2 * K ^ 2)
    linarith
  have hdiff : ∀ n (s t : ℝ), 0 ≤ s → s ≤ t → t ≤ 1 → ∀ ε : ℝ, 0 < ε →
      ‖v n t - v n s‖ ≤ (ε * (t - s) + M / ε) / 2 := by
    intro n s t hs hst ht ε hε
    have e : v n t - v n s = ∫ x in s..t, deriv (v n) x :=
      (intervalIntegral.integral_deriv_eq_sub
        (fun x _ => ((hv n).differentiable (by simp)).differentiableAt)
        ((contDiff_deriv_top (hv n)).intervalIntegrable _ _)).symm
    rw [e]
    refine (intervalIntegral.norm_integral_le_integral_norm hst).trans
      ((sq_integral_le (cd n) hst hε).trans ?_)
    have : (∫ x in s..t, ‖deriv (v n) x‖ ^ 2) ≤ M := by
      refine le_trans ?_ (hD n)
      refine intervalIntegral.integral_mono_interval hs hst ht
        (Eventually.of_forall fun _ => sq_nonneg _) (((cd n).pow 2).intervalIntegrable _ _)
    exact div_le_div_of_nonneg_right (add_le_add le_rfl
      (div_le_div_of_nonneg_right this hε.le)) zero_le_two
  -- compactness
  set α := Set.Icc (0:ℝ) 1
  set g : ℕ → BoundedContinuousFunction α (ι → ℝ) := fun n =>
    BoundedContinuousFunction.mkOfCompact ⟨fun x => v n x, (hv n).continuous.comp continuous_subtype_val⟩
    with hg
  have hga : ∀ n (x : α), g n x = v n x := fun n x => rfl
  have hunif : ∀ n (x : α), ‖v n x‖ ≤ 1 + (1 * 1 + M / 1) / 2 := by
    intro n x
    obtain ⟨t₀, ht₀, hmin⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_isMinOn
      ⟨0, left_mem_Icc.2 zero_le_one⟩ ((hv n).continuous.norm.pow 2).continuousOn
    have h0 : ‖v n t₀‖ ^ 2 ≤ 1 := by
      rw [← h1 n]
      have c : (∫ _t in (0:ℝ)..1, ‖v n t₀‖ ^ 2) ≤ ∫ t in (0:ℝ)..1, ‖v n t‖ ^ 2 :=
        intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
          (((hv n).continuous.norm.pow 2).intervalIntegrable _ _) fun t ht => hmin ht
      simpa using c
    have h0' : ‖v n t₀‖ ≤ 1 := by
      have := norm_nonneg (v n t₀)
      nlinarith
    have hd : ‖v n x - v n t₀‖ ≤ (1 * 1 + M / 1) / 2 := by
      have key : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 → ‖v n t - v n s‖ ≤ (1 * 1 + M / 1) / 2 := by
        intro s t hs hst ht
        refine (hdiff n s t hs hst ht 1 one_pos).trans ?_
        have : t - s ≤ 1 := by linarith
        linarith
      rcases le_total t₀ (x:ℝ) with h | h
      · exact key _ _ ht₀.1 h x.2.2
      · rw [norm_sub_rev]
        exact key _ _ x.2.1 h ht₀.2
    have := norm_le_norm_add_norm_sub' (v n x) (v n t₀)
    linarith
  have hequi : Equicontinuous ((↑) : range g → α → (ι → ℝ)) := by
    intro x
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    refine ⟨ε ^ 2 / M, by positivity, fun y hy ⟨φ, n, hn⟩ => ?_⟩
    subst hn
    show dist (v n x) (v n y) < ε
    have hxy : |(x:ℝ) - y| < ε ^ 2 / M := by
      rw [dist_comm, Subtype.dist_eq, Real.dist_eq] at hy
      exact hy
    have key : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 → t - s < ε ^ 2 / M → ‖v n t - v n s‖ < ε := by
      intro s t hs hst ht hlt
      refine lt_of_le_of_lt (hdiff n s t hs hst ht (M / ε) (by positivity)) ?_
      have e1 : M / (M / ε) = ε := by field_simp
      have e2 : M / ε * (t - s) < ε := by
        have := mul_lt_mul_of_pos_left hlt (div_pos hM0 hε)
        refine this.trans_eq ?_
        field_simp
        ring
      rw [e1]
      linarith
    rw [dist_eq_norm]
    rcases le_total (y:ℝ) x with h | h
    · refine key _ _ y.2.1 h x.2.2 ?_
      rwa [abs_of_nonneg (by linarith)] at hxy
    · rw [norm_sub_rev]
      refine key _ _ x.2.1 h y.2.2 ?_
      rwa [abs_sub_comm, abs_of_nonneg (by linarith)] at hxy
  have hcpt : IsCompact (closure (range g)) := by
    refine BoundedContinuousFunction.arzela_ascoli
      (Metric.closedBall 0 (1 + (1 * 1 + M / 1) / 2)) (isCompact_closedBall _ _) (range g) ?_ hequi
    rintro f x ⟨n, rfl⟩
    rw [mem_closedBall_zero_iff]
    exact hunif n x
  obtain ⟨glim, _, φ, hφ, hlim⟩ := hcpt.tendsto_subseq (x := g) fun n => subset_closure ⟨n, rfl⟩
  set V : ℝ → ι → ℝ := fun t => glim (projIcc 0 1 zero_le_one t) with hVdef
  have hVc : Continuous V := glim.continuous.comp continuous_projIcc
  have hVa : ∀ (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1), V t = glim ⟨t, ht⟩ := fun t ht => by
    simp only [hVdef, projIcc_of_mem zero_le_one ht]
  set d : ℕ → ℝ := fun n => dist (g (φ n)) glim with hd
  have hd0 : Tendsto d atTop (𝓝 0) := tendsto_iff_dist_tendsto_zero.1 hlim
  have hclose : ∀ n, ∀ t ∈ Set.Icc (0:ℝ) 1, ‖v (φ n) t - V t‖ ≤ d n := by
    intro n t ht
    rw [hVa t ht, ← hga (φ n) ⟨t, ht⟩, ← dist_eq_norm]
    exact BoundedContinuousFunction.dist_coe_le_dist _
  have hVp : V 1 = V 0 := by
    have h01 : ∀ n, v (φ n) 1 = v (φ n) 0 := fun n => by simpa using hp (φ n) 0
    have l : ∀ t ∈ Set.Icc (0:ℝ) 1, Tendsto (fun n => v (φ n) t) atTop (𝓝 (V t)) := fun t ht =>
      tendsto_iff_norm_sub_tendsto_zero.2
        (squeeze_zero (fun _ => norm_nonneg _) (fun n => hclose n t ht) hd0)
    refine tendsto_nhds_unique (l 1 (right_mem_Icc.2 zero_le_one)) ?_
    simp only [h01]
    exact l 0 (left_mem_Icc.2 zero_le_one)
  set w : ℝ → ι → ℝ := fun t => (L.a₀ t)⁻¹ *ᵥ (L.a₁ t *ᵥ (δ • V t) - L.b t *ᵥ V t) with hw
  have hwc : Continuous w := by
    refine cont_mulVec (fun i j => ?_) ((cont_mulVec (cont_entry L.smooth_a₁)
      (hVc.const_smul δ)).sub (cont_mulVec (cont_entry L.smooth_b) hVc))
    have := contDiffOn_inv (m := L.a₀) (U := univ) (n := ∞)
      (fun a b => (L.smooth_a₀.2 a b).contDiffOn) (fun t _ => h₀ t) i j
    exact (contDiffOn_univ.1 this).continuous
  have hdw : ∀ n, ∀ t ∈ Set.Icc (0:ℝ) 1,
      ‖deriv (v (φ n)) t - w t‖ ≤ K * (‖f (φ n) t‖ + d n) := by
    intro n t ht
    have e : deriv (v (φ n)) t - w t = (L.a₀ t)⁻¹ *ᵥ
        (L.a₁ t *ᵥ (f (φ n) t + δ • (v (φ n) t - V t)) - L.b t *ᵥ (v (φ n) t - V t)) := by
      rw [hderiv (φ n) t, hw]
      simp only [mulVec_add, mulVec_sub, mulVec_smul, smul_sub]
      abel
    have hy := hclose n t ht
    have s1 : ‖f (φ n) t + δ • (v (φ n) t - V t)‖ ≤ ‖f (φ n) t‖ + |δ| * d n := by
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hy (abs_nonneg _)
    have s2 : ‖L.a₁ t *ᵥ (f (φ n) t + δ • (v (φ n) t - V t)) -
        L.b t *ᵥ (v (φ n) t - V t)‖ ≤ K₁ * (‖f (φ n) t‖ + |δ| * d n) + K₂ * d n := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · exact (norm_mulVec_le _ _).trans (mul_le_mul (hb₁ t) s1 (norm_nonneg _) hK₁)
      · exact (norm_mulVec_le _ _).trans (mul_le_mul (hb₂ t) hy (norm_nonneg _) hK₂)
    have s3 : K₁ * (‖f (φ n) t‖ + |δ| * d n) + K₂ * d n ≤
        (K₁ * (1 + |δ|) + K₂) * (‖f (φ n) t‖ + d n) := by
      have a := norm_nonneg (f (φ n) t)
      have b : 0 ≤ d n := dist_nonneg
      nlinarith [mul_nonneg (mul_nonneg hK₁ (abs_nonneg δ)) a, mul_nonneg hK₁ b,
        mul_nonneg hK₂ a]
    rw [e]
    refine (norm_mulVec_le _ _).trans ?_
    rw [hK, mul_assoc]
    exact mul_le_mul (hb₀ t) (s2.trans s3) (norm_nonneg _) hK₀
  have hfn : Tendsto (fun n => ∫ t in (0:ℝ)..1, ‖f (φ n) t‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => intervalIntegral.integral_nonneg zero_le_one
      fun _ _ => sq_nonneg _) (fun n => h2 (φ n)) ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hL1 : Tendsto (fun n => ∫ t in (0:ℝ)..1, ‖deriv (v (φ n)) t - w t‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set η : ℝ := ε / (2 * (K + 1)) with hη
    have hη0 : 0 < η := by positivity
    have a1 : ∀ᶠ n in atTop, (∫ t in (0:ℝ)..1, ‖f (φ n) t‖ ^ 2) < η ^ 2 :=
      hfn.eventually_lt_const (by positivity)
    have a2 : ∀ᶠ n in atTop, d n < η := hd0.eventually_lt_const hη0
    obtain ⟨N, hN⟩ := eventually_atTop.1 (a1.and a2)
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨b1, b2⟩ := hN n hn
    have hI0 : 0 ≤ ∫ t in (0:ℝ)..1, ‖deriv (v (φ n)) t - w t‖ :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ => norm_nonneg _
    rw [dist_zero_right, Real.norm_of_nonneg hI0]
    have hfc : Continuous fun t => ‖f (φ n) t‖ := (cf _).norm
    have le : (∫ t in (0:ℝ)..1, ‖deriv (v (φ n)) t - w t‖) ≤
        ∫ t in (0:ℝ)..1, K * (‖f (φ n) t‖ + d n) :=
      intervalIntegral.integral_mono_on zero_le_one
        (((contDiff_deriv_top (hv _)).sub hwc).norm.intervalIntegrable _ _)
        (((hfc.add continuous_const).const_smul K).intervalIntegrable _ _) fun t ht => hdw n t ht
    have e : (∫ t in (0:ℝ)..1, K * (‖f (φ n) t‖ + d n)) =
        K * ((∫ t in (0:ℝ)..1, ‖f (φ n) t‖) + d n) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
        (hfc.intervalIntegrable _ _) intervalIntegrable_const]
      simp
    have s : (∫ t in (0:ℝ)..1, ‖f (φ n) t‖) ≤ η := by
      refine (sq_integral_le hfc zero_le_one hη0).trans ?_
      have : (∫ t in (0:ℝ)..1, ‖f (φ n) t‖ ^ 2) / η ≤ η := by
        rw [div_le_iff₀ hη0, ← sq]
        exact b1.le
      linarith
    refine lt_of_le_of_lt (le.trans_eq e) ?_
    have : K * ((∫ t in (0:ℝ)..1, ‖f (φ n) t‖) + d n) ≤ K * (η + η) :=
      mul_le_mul_of_nonneg_left (add_le_add s b2.le) hK0
    refine lt_of_le_of_lt this ?_
    have e2 : ε = (K + 1) * (η + η) := by
      rw [hη]
      field_simp
      ring
    rw [e2]
    exact mul_lt_mul_of_pos_right (by linarith) (by positivity)
  have hlimit : ∀ (a : ℕ → ℝ → ι → ℝ) (alim χ : ℝ → EuclideanSpace ℝ ι) (b : ℝ → ι → ℝ),
      (∀ n, Continuous (a n)) → Continuous b → Continuous χ → (∀ t, alim t = ev (b t)) →
      Tendsto (fun n => ∫ t in (0:ℝ)..1, ‖a n t - b t‖) atTop (𝓝 0) →
      Tendsto (fun n => ∫ t in (0:ℝ)..1, ⟪ev (a n t), χ t⟫) atTop
        (𝓝 (∫ t in (0:ℝ)..1, ⟪alim t, χ t⟫)) := by
    intro a alim χ b ha hb hχ he hl
    set T : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ ι :=
      (EuclideanSpace.equiv ι ℝ).symm.toContinuousLinearMap with hT
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
      hχ.continuousOn
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (left_mem_Icc.2 zero_le_one))
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hz : Tendsto (fun n => ‖T‖ * B * ∫ t in (0:ℝ)..1, ‖a n t - b t‖) atTop (𝓝 0) := by
      simpa using hl.const_mul (‖T‖ * B)
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hz
    have c1 : Continuous fun t => ⟪ev (a n t), χ t⟫ := (continuous_ev (ha n)).inner hχ
    have c2 : Continuous fun t => ⟪alim t, χ t⟫ := by
      have e : alim = fun t => ev (b t) := funext he
      rw [e]
      exact (continuous_ev hb).inner hχ
    have c3 : Continuous fun t => ‖a n t - b t‖ := ((ha n).sub hb).norm
    rw [← intervalIntegral.integral_sub (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _),
      ← intervalIntegral.integral_const_mul]
    refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
    refine intervalIntegral.integral_mono_on zero_le_one ((c1.sub c2).norm.intervalIntegrable _ _)
      ((c3.const_smul (‖T‖ * B)).intervalIntegrable _ _) fun t ht => ?_
    rw [he t, ← inner_sub_left]
    have e : ev (a n t) - ev (b t) = T (a n t - b t) := by
      show T (a n t) - T (b t) = _
      rw [map_sub]
    rw [e]
    refine (norm_inner_le_norm _ _).trans ?_
    refine (mul_le_mul (T.le_opNorm _) (hB t ht) (norm_nonneg _)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq ?_
    ring
  have hv0 : Tendsto (fun n => ∫ t in (0:ℝ)..1, ‖v (φ n) t - V t‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => intervalIntegral.integral_nonneg zero_le_one
      fun _ _ => norm_nonneg _) (fun n => ?_) hd0
    have c : Continuous fun t => ‖v (φ n) t - V t‖ := ((hv _).continuous.sub hVc).norm
    have := intervalIntegral.integral_mono_on zero_le_one (c.intervalIntegrable _ _)
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => d n) volume 0 1)
      (fun t ht => hclose n t ht)
    simpa using this
  have hder : IsOrbitDerivative (cls V hVc) (cls w hwc) := by
    refine isOrbitDerivative_cls _ _ fun χ hχ hχp => ?_
    have l1 := hlimit (fun n => deriv (v (φ n))) (fun t => ev (w t)) χ w
      (fun n => contDiff_deriv_top (hv _)) hwc hχ.continuous (fun _ => rfl) hL1
    have l2 := hlimit (fun n => v (φ n)) (fun t => ev (V t)) (deriv χ) V
      (fun n => (hv _).continuous) hVc (contDiff_deriv_top hχ) (fun _ => rfl) hv0
    refine tendsto_nhds_unique l1 (l2.neg.congr fun n => ?_)
    exact (parts_periodic (hv _) (hp _) hχ hχp).symm
  have hV1 : (∫ t in (0:ℝ)..1, ‖V t‖ ^ 2) = 1 := by
    have l : Tendsto (fun n => ∫ t in (0:ℝ)..1, ‖v (φ n) t‖ ^ 2) atTop
        (𝓝 (∫ t in (0:ℝ)..1, ‖V t‖ ^ 2)) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ => (1 + (1 * 1 + M / 1) / 2) ^ 2)
        (Eventually.of_forall fun n => ((hv _).continuous.norm.pow 2).aestronglyMeasurable)
        (Eventually.of_forall fun n => Eventually.of_forall fun t ht => ?_)
        intervalIntegrable_const (Eventually.of_forall fun t ht => ?_)
      · have ht' : t ∈ Set.Icc (0:ℝ) 1 := by
          rw [uIoc_of_le zero_le_one] at ht
          exact ⟨ht.1.le, ht.2⟩
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hunif (φ n) ⟨t, ht'⟩) 2
      · have ht' : t ∈ Set.Icc (0:ℝ) 1 := by
          rw [uIoc_of_le zero_le_one] at ht
          exact ⟨ht.1.le, ht.2⟩
        exact ((tendsto_iff_norm_sub_tendsto_zero.2
          (squeeze_zero (fun _ => norm_nonneg _) (fun n => hclose n t ht') hd0)).norm.pow 2)
    simp only [h1] at l
    exact (tendsto_nhds_unique tendsto_const_nhds l).symm
  have hne : cls V hVc ≠ 0 := by
    intro h0
    have e : ⟪cls V hVc, cls V hVc⟫ = ∫ t in (0:ℝ)..1, V t ⬝ᵥ V t := by
      rw [L2.inner_def, ← integral_orbit]
      refine integral_congr_ae ?_
      filter_upwards [coe_cls V hVc] with t a
      rw [a, inner_ev]
    rw [h0, inner_zero_left] at e
    have c : Continuous fun t => V t ⬝ᵥ V t :=
      continuous_finset_sum _ fun i _ => ((continuous_apply i).comp hVc).mul
        ((continuous_apply i).comp hVc)
    have le : (∫ t in (0:ℝ)..1, ‖V t‖ ^ 2) ≤ ∫ t in (0:ℝ)..1, V t ⬝ᵥ V t :=
      intervalIntegral.integral_mono_on zero_le_one ((hVc.norm.pow 2).intervalIntegrable _ _)
        (c.intervalIntegrable _ _) fun t _ => sq_norm_le_dot (V t)
    rw [hV1, ← e] at le
    exact absurd le (by norm_num)
  refine hδ ⟨⟨cls V hVc, ⟨_, hder⟩⟩, hne, ?_⟩
  show A ⟨cls V hVc, _⟩ = δ • cls V hVc
  rw [asymptotic_cls L h₁ hA hVc hwc hder]
  refine Lp.ext ?_
  filter_upwards [coe_cls _ (cont_opVal L h₁ hVc hwc), coe_cls V hVc, Lp.coeFn_smul δ (cls V hVc)]
    with t a b c
  rw [a, c, Pi.smul_apply, b]
  have e : opVal L V w t = δ • V t := by
    unfold opVal
    rw [hw]
    simp only
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (h₀ t)), one_mulVec,
      sub_add_cancel, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (h₁ t)), one_mulVec]
  rw [e]
  exact (EuclideanSpace.equiv ι ℝ).symm.map_smul δ (V t)

end ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.KernelRange
