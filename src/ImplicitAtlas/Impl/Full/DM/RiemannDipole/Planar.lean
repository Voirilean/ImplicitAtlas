import Mathlib

/-!
# Planar calculus for the Dirichlet principle

Gradients of real functions on `ℂ`, conformal change of variables, integration by parts,
the Poincaré inequality on a disc and holomorphic primitives.
-/

open scoped Topology ContDiff InnerProductSpace
open MeasureTheory Metric Set Filter

noncomputable section
namespace ImplicitAtlas.Full.DM.Impl.RiemannDipole

/-- The gradient of a real function on `ℂ`, as a complex number. -/
def grad (h : ℂ → ℝ) (z : ℂ) : ℂ :=
  (fderiv ℝ h z 1 : ℂ) + Complex.I * (fderiv ℝ h z Complex.I : ℂ)

theorem inner_eq (a b : ℂ) : ⟪a, b⟫_ℝ = a.re * b.re + a.im * b.im := by
  rw [Complex.inner]
  simp [Complex.mul_re, Complex.mul_im]
  try ring

theorem grad_re (h : ℂ → ℝ) (z : ℂ) : (grad h z).re = fderiv ℝ h z 1 := by
  simp [grad]

theorem grad_im (h : ℂ → ℝ) (z : ℂ) : (grad h z).im = fderiv ℝ h z Complex.I := by
  simp [grad]

theorem fderiv_eq_inner_grad (h : ℂ → ℝ) (z v : ℂ) : fderiv ℝ h z v = ⟪grad h z, v⟫_ℝ := by
  have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
    apply Complex.ext <;> simp
  calc fderiv ℝ h z v = fderiv ℝ h z (v.re • (1 : ℂ) + v.im • Complex.I) := by rw [← hv]
    _ = v.re * fderiv ℝ h z 1 + v.im * fderiv ℝ h z Complex.I := by
      rw [map_add, _root_.map_smul, _root_.map_smul, smul_eq_mul, smul_eq_mul]
    _ = ⟪grad h z, v⟫_ℝ := by
      rw [inner_eq, grad_re, grad_im]; ring

theorem grad_congr {h k : ℂ → ℝ} {z : ℂ} (e : h =ᶠ[𝓝 z] k) : grad h z = grad k z := by
  simp only [grad, e.fderiv_eq]

theorem grad_add {h k : ℂ → ℝ} {z : ℂ} (hh : DifferentiableAt ℝ h z)
    (hk : DifferentiableAt ℝ k z) : grad (fun w => h w + k w) z = grad h z + grad k z := by
  simp only [grad, fderiv_add hh hk, ContinuousLinearMap.add_apply]
  push_cast
  ring

theorem grad_sub {h k : ℂ → ℝ} {z : ℂ} (hh : DifferentiableAt ℝ h z)
    (hk : DifferentiableAt ℝ k z) : grad (fun w => h w - k w) z = grad h z - grad k z := by
  simp only [grad, fderiv_sub hh hk, ContinuousLinearMap.sub_apply]
  push_cast
  ring

theorem grad_const_smul {h : ℂ → ℝ} {z : ℂ} (t : ℝ) (hh : DifferentiableAt ℝ h z) :
    grad (fun w => t * h w) z = t • grad h z := by
  simp only [grad, fderiv_const_mul hh, ContinuousLinearMap.smul_apply, smul_eq_mul,
    Complex.real_smul]
  push_cast
  ring

theorem grad_zero_of_eventually {h : ℂ → ℝ} {z : ℂ} (e : h =ᶠ[𝓝 z] fun _ => 0) :
    grad h z = 0 := by
  rw [grad_congr e]
  simp [grad]

theorem continuousOn_grad {h : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U) (hh : ContDiffOn ℝ ∞ h U) :
    ContinuousOn (grad h) U := by
  have hd : ContinuousOn (fderiv ℝ h) U :=
    hh.continuousOn_fderiv_of_isOpen hU (by exact_mod_cast le_top)
  have h1 : ContinuousOn (fun z => fderiv ℝ h z 1) U := hd.clm_apply continuousOn_const
  have h2 : ContinuousOn (fun z => fderiv ℝ h z Complex.I) U := hd.clm_apply continuousOn_const
  exact (Complex.continuous_ofReal.comp_continuousOn h1).add
    (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn h2))

theorem differentiableAt_of_smooth {h : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U)
    (hh : ContDiffOn ℝ ∞ h U) {z : ℂ} (hz : z ∈ U) : DifferentiableAt ℝ h z :=
  (hh.contDiffAt (hU.mem_nhds hz)).differentiableAt (by exact_mod_cast le_top)

/-! ### Holomorphic maps -/

theorem hasFDerivAt_real_of_hasDerivAt {ψ : ℂ → ℂ} {d z : ℂ} (hψ : HasDerivAt ψ d z) :
    HasFDerivAt ψ ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) d).restrictScalars ℝ) z :=
  hψ.hasFDerivAt.restrictScalars ℝ

theorem grad_comp {ψ : ℂ → ℂ} {d z : ℂ} {h : ℂ → ℝ} (hψ : HasDerivAt ψ d z)
    (hh : DifferentiableAt ℝ h (ψ z)) :
    grad (fun w => h (ψ w)) z = starRingEnd ℂ d * grad h (ψ z) := by
  have h1 : ∀ v : ℂ, fderiv ℝ (fun w => h (ψ w)) z v = ⟪grad h (ψ z), v * d⟫_ℝ := by
    intro v
    have := (hh.hasFDerivAt.comp z (hasFDerivAt_real_of_hasDerivAt hψ)).fderiv
    rw [show (fun w => h (ψ w)) = h ∘ ψ from rfl, this, ← fderiv_eq_inner_grad]
    simp
  apply Complex.ext
  · rw [grad_re, h1, inner_eq]
    simp [Complex.mul_re]
    ring
  · rw [grad_im, h1, inner_eq]
    simp [Complex.mul_re, Complex.mul_im]
    ring

theorem inner_conj_mul (d a b : ℂ) :
    ⟪starRingEnd ℂ d * a, starRingEnd ℂ d * b⟫_ℝ = Complex.normSq d * ⟪a, b⟫_ℝ := by
  simp only [inner_eq, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.normSq_apply]
  ring

theorem det_smulRight (d : ℂ) :
    ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) d).restrictScalars ℝ).det =
      Complex.normSq d := by
  have e : (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) d).restrictScalars ℝ) :
      ℂ →ₗ[ℝ] ℂ) = Algebra.lmul ℝ ℂ d := by
    apply LinearMap.ext
    intro v
    simp [mul_comm]
  rw [ContinuousLinearMap.det, e, ← Algebra.norm_apply, Algebra.norm_complex_apply]

/-- Change of variables along an injective holomorphic map. -/
theorem integral_image_holomorphic {ψ : ℂ → ℂ} {s : Set ℂ} (hs : MeasurableSet s)
    (hψ : ∀ z ∈ s, DifferentiableAt ℂ ψ z) (hinj : InjOn ψ s) (g : ℂ → ℝ) :
    ∫ w in ψ '' s, g w = ∫ z in s, Complex.normSq (deriv ψ z) * g (ψ z) := by
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hs
    (f' := fun z => (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv ψ z)).restrictScalars ℝ)
    (fun z hz => (hasFDerivAt_real_of_hasDerivAt (hψ z hz).hasDerivAt).hasFDerivWithinAt) hinj g]
  refine setIntegral_congr_fun hs fun z _ => ?_
  simp only [det_smulRight, abs_of_nonneg (Complex.normSq_nonneg _), smul_eq_mul]

/-- Conformal invariance of the Dirichlet integral. -/
theorem integral_inner_grad_comp {ψ : ℂ → ℂ} {s : Set ℂ} (hs : MeasurableSet s)
    (hψ : ∀ z ∈ s, DifferentiableAt ℂ ψ z) (hinj : InjOn ψ s) {a b : ℂ → ℝ}
    (ha : ∀ z ∈ s, DifferentiableAt ℝ a (ψ z)) (hb : ∀ z ∈ s, DifferentiableAt ℝ b (ψ z)) :
    ∫ z in s, ⟪grad (fun w => a (ψ w)) z, grad (fun w => b (ψ w)) z⟫_ℝ =
      ∫ w in ψ '' s, ⟪grad a w, grad b w⟫_ℝ := by
  rw [integral_image_holomorphic hs hψ hinj]
  refine setIntegral_congr_fun hs fun z hz => ?_
  rw [grad_comp (hψ z hz).hasDerivAt (ha z hz), grad_comp (hψ z hz).hasDerivAt (hb z hz),
    inner_conj_mul]

/-! ### Real parts of holomorphic functions -/

theorem fderiv_re_apply {h : ℂ → ℂ} {d z : ℂ} (hh : HasDerivAt h d z) (v : ℂ) :
    fderiv ℝ (fun w => (h w).re) z v = (v * d).re := by
  have := (Complex.reCLM.hasFDerivAt.comp z (hasFDerivAt_real_of_hasDerivAt hh)).fderiv
  rw [show (fun w => (h w).re) = Complex.reCLM ∘ h from rfl, this]
  simp

theorem grad_re_holomorphic {h : ℂ → ℂ} {d z : ℂ} (hh : HasDerivAt h d z) :
    grad (fun w => (h w).re) z = starRingEnd ℂ d := by
  apply Complex.ext
  · rw [grad_re, fderiv_re_apply hh, Complex.conj_re, one_mul]
  · rw [grad_im, fderiv_re_apply hh, Complex.conj_im, Complex.I_mul_re]

theorem contDiffOn_re_holomorphic {h : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hh : DifferentiableOn ℂ h U) : ContDiffOn ℝ ∞ (fun w => (h w).re) U := by
  have h1 : ContDiffOn ℂ ∞ h U := hh.contDiffOn hU
  exact Complex.reCLM.contDiff.comp_contDiffOn (h1.restrict_scalars ℝ)

/-- The Laplacian. -/
def lap (a : ℂ → ℝ) (z : ℂ) : ℝ :=
  fderiv ℝ (fun w => fderiv ℝ a w 1) z 1 +
    fderiv ℝ (fun w => fderiv ℝ a w Complex.I) z Complex.I

theorem lap_congr {a b : ℂ → ℝ} {z : ℂ} (e : a =ᶠ[𝓝 z] b) : lap a z = lap b z := by
  have h1 : ∀ v : ℂ, (fun w => fderiv ℝ a w v) =ᶠ[𝓝 z] fun w => fderiv ℝ b w v := by
    intro v
    filter_upwards [e.eventuallyEq_nhds] with w hw
    rw [hw.fderiv_eq]
  simp only [lap, (h1 1).fderiv_eq, (h1 Complex.I).fderiv_eq]

theorem lap_re_holomorphic {h : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hh : DifferentiableOn ℂ h U) {z : ℂ} (hz : z ∈ U) : lap (fun w => (h w).re) z = 0 := by
  have han : AnalyticOnNhd ℂ h U := hh.analyticOnNhd hU
  have hd : HasDerivAt (deriv h) (deriv (deriv h) z) z :=
    (han.deriv z hz).differentiableAt.hasDerivAt
  have key : ∀ v : ℂ, (fun w => fderiv ℝ (fun u => (h u).re) w v) =ᶠ[𝓝 z]
      fun w => (v * deriv h w).re := by
    intro v
    filter_upwards [hU.mem_nhds hz] with w hw
    exact fderiv_re_apply (han w hw).differentiableAt.hasDerivAt v
  have k2 : ∀ v : ℂ, fderiv ℝ (fun w => (v * deriv h w).re) z v =
      (v * (v * deriv (deriv h) z)).re := fun v =>
    fderiv_re_apply (hd.const_mul v) v
  simp only [lap, (key 1).fderiv_eq, (key Complex.I).fderiv_eq, k2]
  simp [← mul_assoc, Complex.I_mul_I]

/-! ### Integration by parts -/

theorem contDiff_mul_of_tsupport {A η : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U)
    (hA : ContDiffOn ℝ ∞ A U) (hη : ContDiff ℝ ∞ η) (hsub : tsupport η ⊆ U) :
    ContDiff ℝ ∞ (fun z => A z * η z) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ U
  · exact (hA.contDiffAt (hU.mem_nhds hz)).mul hη.contDiffAt
  · have h0 : η =ᶠ[𝓝 z] 0 := not_mem_tsupport_iff_eventuallyEq.1 fun c => hz (hsub c)
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [h0] with w hw
    simp [hw]

theorem integral_fderiv_eq_zero_of_compact {P : ℂ → ℝ} (hP : ContDiff ℝ ∞ P)
    (hc : HasCompactSupport P) (v : ℂ) : ∫ z, fderiv ℝ P z v = 0 := by
  have h1 : Continuous fun z => fderiv ℝ P z v :=
    (hP.continuous_fderiv (by exact_mod_cast le_top)).clm_apply continuous_const
  have h2 : HasCompactSupport fun z => fderiv ℝ P z v :=
    (hc.fderiv ℝ).comp_left (g := fun L : ℂ →L[ℝ] ℝ => L v) rfl
  have hPd : Differentiable ℝ P := hP.differentiable (by exact_mod_cast le_top)
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : ℂ => (1 : ℝ)) (g := P) (v := v)
    (by simp)
    (by simpa using h1.integrable_of_hasCompactSupport h2)
    (by simpa using hP.continuous.integrable_of_hasCompactSupport hc)
    (differentiable_const _) hPd
  simpa using this

/-- `∫ (∂_v A) η = - ∫ A ∂_v η` for `A` smooth near the support of the test function `η`. -/
theorem integral_fderiv_mul {A η : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A U)
    (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) (hsub : tsupport η ⊆ U) (v : ℂ) :
    Integrable (fun z => fderiv ℝ A z v * η z) ∧ Integrable (fun z => A z * fderiv ℝ η z v) ∧
      ∫ z, fderiv ℝ A z v * η z = - ∫ z, A z * fderiv ℝ η z v := by
  have hP := contDiff_mul_of_tsupport hU hA hη hsub
  have hPc : HasCompactSupport fun z => A z * η z := hc.mul_left
  have hAd : ContDiffOn ℝ ∞ (fun z => fderiv ℝ A z v) U :=
    (hA.fderiv_of_isOpen hU (by exact_mod_cast le_top)).clm_apply contDiffOn_const
  have hηd : ContDiff ℝ ∞ (fun z => fderiv ℝ η z v) :=
    (hη.fderiv_right (by exact_mod_cast le_top)).clm_apply contDiff_const
  have hηdc : HasCompactSupport fun z => fderiv ℝ η z v :=
    (hc.fderiv ℝ).comp_left (g := fun L : ℂ →L[ℝ] ℝ => L v) rfl
  have hsub' : tsupport (fun z => fderiv ℝ η z v) ⊆ U := by
    refine (closure_minimal ?_ (isClosed_tsupport η)).trans hsub
    intro z hz
    by_contra c
    apply hz
    have h0 : η =ᶠ[𝓝 z] 0 := not_mem_tsupport_iff_eventuallyEq.1 c
    show fderiv ℝ η z v = 0
    rw [h0.fderiv_eq]; simp [Pi.zero_def]
  have i1 : Integrable (fun z => fderiv ℝ A z v * η z) :=
    (contDiff_mul_of_tsupport hU hAd hη hsub).continuous.integrable_of_hasCompactSupport
      hc.mul_left
  have i2 : Integrable (fun z => A z * fderiv ℝ η z v) :=
    (contDiff_mul_of_tsupport hU hA hηd hsub').continuous.integrable_of_hasCompactSupport
      hηdc.mul_left
  refine ⟨i1, i2, ?_⟩
  have h0 := integral_fderiv_eq_zero_of_compact hP hPc v
  have e : (fun z => fderiv ℝ (fun z => A z * η z) z v) =
      fun z => fderiv ℝ A z v * η z + A z * fderiv ℝ η z v := by
    funext z
    by_cases hz : z ∈ U
    · rw [fderiv_mul (differentiableAt_of_smooth hU hA hz)
        ((hη.differentiable (by exact_mod_cast le_top)) z)]
      simp [mul_comm, add_comm]
    · have h0 : η =ᶠ[𝓝 z] 0 := not_mem_tsupport_iff_eventuallyEq.1 fun c => hz (hsub c)
      have h1 : (fun z => A z * η z) =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [h0] with w hw
        simp [hw]
      rw [h1.fderiv_eq, h0.fderiv_eq, h0.eq_of_nhds]
      simp [Pi.zero_def]
  rw [e, integral_add i1 i2] at h0
  linarith

/-- Green's first identity. -/
theorem integral_inner_grad_eq_neg_lap {a η : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U)
    (ha : ContDiffOn ℝ ∞ a U) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    (hsub : tsupport η ⊆ U) :
    ∫ z, ⟪grad a z, grad η z⟫_ℝ = - ∫ z, lap a z * η z := by
  have hd : ∀ v : ℂ, ContDiffOn ℝ ∞ (fun z => fderiv ℝ a z v) U := fun v =>
    (ha.fderiv_of_isOpen hU (by exact_mod_cast le_top)).clm_apply contDiffOn_const
  obtain ⟨i1, j1, e1⟩ := integral_fderiv_mul hU (hd 1) hη hc hsub 1
  obtain ⟨i2, j2, e2⟩ := integral_fderiv_mul hU (hd Complex.I) hη hc hsub Complex.I
  have l : (fun z => ⟪grad a z, grad η z⟫_ℝ) = fun z =>
      fderiv ℝ a z 1 * fderiv ℝ η z 1 + fderiv ℝ a z Complex.I * fderiv ℝ η z Complex.I := by
    funext z
    rw [inner_eq, grad_re, grad_re, grad_im, grad_im]
  have r : (fun z => lap a z * η z) = fun z =>
      fderiv ℝ (fun w => fderiv ℝ a w 1) z 1 * η z +
        fderiv ℝ (fun w => fderiv ℝ a w Complex.I) z Complex.I * η z := by
    funext z
    rw [lap, add_mul]
  rw [l, r, integral_add j1 j2, integral_add i1 i2, e1, e2]
  ring

/-- The "curl of a gradient" pairing vanishes. -/
theorem integral_inner_grad_rot {k η : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U)
    (hk : ContDiffOn ℝ ∞ k U) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    (hsub : tsupport η ⊆ U) :
    ∫ z, ⟪grad k z, -Complex.I * grad η z⟫_ℝ = 0 := by
  have hηd : ∀ v : ℂ, ContDiff ℝ ∞ (fun z => fderiv ℝ η z v) := fun v =>
    (hη.fderiv_right (by exact_mod_cast le_top)).clm_apply contDiff_const
  have hηdc : ∀ v : ℂ, HasCompactSupport fun z => fderiv ℝ η z v := fun v =>
    (hc.fderiv ℝ).comp_left (g := fun L : ℂ →L[ℝ] ℝ => L v) rfl
  have hsub' : ∀ v : ℂ, tsupport (fun z => fderiv ℝ η z v) ⊆ U := by
    intro v
    refine (closure_minimal ?_ (isClosed_tsupport η)).trans hsub
    intro z hz
    by_contra c
    apply hz
    have h0 : η =ᶠ[𝓝 z] 0 := not_mem_tsupport_iff_eventuallyEq.1 c
    show fderiv ℝ η z v = 0
    rw [h0.fderiv_eq]; simp [Pi.zero_def]
  obtain ⟨i1, j1, e1⟩ := integral_fderiv_mul hU hk (hηd Complex.I) (hηdc _) (hsub' _) 1
  obtain ⟨i2, j2, e2⟩ := integral_fderiv_mul hU hk (hηd 1) (hηdc _) (hsub' _) Complex.I
  have symm : ∀ z, fderiv ℝ (fun w => fderiv ℝ η w Complex.I) z 1 =
      fderiv ℝ (fun w => fderiv ℝ η w 1) z Complex.I := by
    intro z
    have hf : ∀ y, HasFDerivAt η (fderiv ℝ η y) y := fun y =>
      ((hη.differentiable (by exact_mod_cast le_top)) y).hasFDerivAt
    have hf2 : DifferentiableAt ℝ (fderiv ℝ η) z :=
      ((hη.fderiv_right (m := ∞) (by exact_mod_cast le_top)).differentiable
        (by exact_mod_cast le_top)) z
    have s := second_derivative_symmetric hf hf2.hasFDerivAt 1 Complex.I
    have c : ∀ v : ℂ, fderiv ℝ (fun w => fderiv ℝ η w v) z =
        (fderiv ℝ (fderiv ℝ η) z).flip v := by
      intro v
      rw [fderiv_clm_apply hf2 (differentiableAt_const v)]
      simp
    rw [c, c]
    simpa using s
  have l : (fun z => ⟪grad k z, -Complex.I * grad η z⟫_ℝ) = fun z =>
      fderiv ℝ k z 1 * fderiv ℝ η z Complex.I - fderiv ℝ k z Complex.I * fderiv ℝ η z 1 := by
    funext z
    rw [inner_eq]
    simp [grad_re, grad_im, Complex.mul_re, Complex.mul_im]
    ring
  have e : (fun z => k z * fderiv ℝ (fun w => fderiv ℝ η w Complex.I) z 1) =
      fun z => k z * fderiv ℝ (fun w => fderiv ℝ η w 1) z Complex.I := by
    funext z
    rw [symm]
  rw [l, integral_sub i1 i2, e1, e2, e, sub_self]

/-! ### The Poincaré inequality on a disc -/

theorem sq_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {u : α → ℝ} (hu : Integrable u μ) (hu2 : Integrable (fun x => u x ^ 2) μ) :
    (∫ x, u x ∂μ) ^ 2 ≤ (μ univ).toReal * ∫ x, u x ^ 2 ∂μ := by
  set V := (μ univ).toReal with hV
  set I := ∫ x, u x ∂μ with hI
  have h0 : 0 ≤ ∫ x, (V * u x - I) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  have e : ∫ x, (V * u x - I) ^ 2 ∂μ = V * (V * ∫ x, u x ^ 2 ∂μ) - V * I ^ 2 := by
    have a1 : Integrable (fun x => V ^ 2 * u x ^ 2) μ := hu2.const_mul _
    have a2 : Integrable (fun x => 2 * V * I * u x) μ := hu.const_mul _
    have : (fun x => (V * u x - I) ^ 2) =
        fun x => V ^ 2 * u x ^ 2 - 2 * V * I * u x + I ^ 2 := by
      funext x; ring
    have a12 : Integrable (fun x => V ^ 2 * u x ^ 2 - 2 * V * I * u x) μ := a1.sub a2
    rw [this, integral_add a12 (integrable_const _), integral_sub a1 a2,
      integral_mul_left, integral_mul_left, integral_const, smul_eq_mul, ← hV, ← hI]
    ring
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ (μ univ).toReal) with h | h
  · have : μ univ = 0 := by
      rcases (ENNReal.toReal_eq_zero_iff _).1 h.symm with c | c
      · exact c
      · exact absurd c (measure_ne_top μ univ)
    have hμ : μ = 0 := Measure.measure_univ_eq_zero.1 this
    simp [hI, hμ]
  · rw [e] at h0
    have : V * I ^ 2 ≤ V * (V * ∫ x, u x ^ 2 ∂μ) := by linarith
    exact le_of_mul_le_mul_left this h

/-- Radial retraction of the plane onto a closed disc. -/
def retract (a : ℂ) (r : ℝ) (z : ℂ) : ℂ := a + (r / max r ‖z - a‖) • (z - a)

theorem continuous_retract (a : ℂ) {r : ℝ} (hr : 0 < r) : Continuous (retract a r) := by
  have h : Continuous fun z => r / max r ‖z - a‖ :=
    continuous_const.div (continuous_const.max (continuous_id.sub continuous_const).norm)
      fun z => (lt_max_of_lt_left hr).ne'
  exact continuous_const.add (h.smul (continuous_id.sub continuous_const))

theorem retract_mem (a : ℂ) {r : ℝ} (hr : 0 < r) (z : ℂ) : retract a r z ∈ closedBall a r := by
  have hm : 0 < max r ‖z - a‖ := lt_max_of_lt_left hr
  rw [mem_closedBall, dist_eq_norm, retract, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg hr.le hm.le), div_mul_eq_mul_div, div_le_iff₀ hm]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) hr.le

theorem retract_of_mem {a : ℂ} {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ∈ closedBall a r) :
    retract a r z = z := by
  rw [mem_closedBall, dist_eq_norm] at hz
  rw [retract, max_eq_left hz, div_self hr.ne', one_smul]
  ring

/-- Contraction of one variable of a two-point average. -/
theorem integral_contract {a x : ℂ} {r t : ℝ} (hx : x ∈ ball a r) (ht0 : 0 ≤ t)
    (ht : t ≤ 1 / 2) {G : ℂ → ℝ} (hG : Continuous G) (hG0 : ∀ z, 0 ≤ G z) :
    ∫ y in ball a r, G ((1 - t) • y + t • x) ≤ 4 * ∫ z in ball a r, G z := by
  have h1t : 0 < 1 - t := by linarith
  set g := (ball a r).indicator G with hg
  have gi : Integrable g :=
    ((hG.continuousOn.integrableOn_compact (isCompact_closedBall a r)).mono_set
      ball_subset_closedBall).integrable_indicator measurableSet_ball
  have g0 : ∀ z, 0 ≤ g z := fun z => indicator_nonneg (fun w _ => hG0 w) z
  have c : Integrable fun y => g ((1 - t) • y + t • x) :=
    (gi.comp_add_right (t • x)).comp_smul h1t.ne'
  have le : ∫ y in ball a r, G ((1 - t) • y + t • x) ≤ ∫ y, g ((1 - t) • y + t • x) := by
    rw [← integral_indicator measurableSet_ball]
    refine integral_mono_of_nonneg
      (Eventually.of_forall fun y => indicator_nonneg (fun w _ => hG0 _) y) c
      (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ ball a r
    · have m : (1 - t) • y + t • x ∈ ball a r :=
        (convex_ball a r) hy hx h1t.le ht0 (by ring)
      rw [indicator_of_mem hy]
      exact le_of_eq (indicator_of_mem m G).symm
    · rw [indicator_of_not_mem hy]
      exact g0 _
  have ev : ∫ y, g ((1 - t) • y + t • x) = ((1 - t) ^ 2)⁻¹ * ∫ z, g z := by
    rw [Measure.integral_comp_smul volume (fun y => g (y + t • x)) (1 - t),
      integral_add_right_eq_self g (t • x), Complex.finrank_real_complex, smul_eq_mul,
      abs_of_nonneg (by positivity)]
  have gv : ∫ z, g z = ∫ z in ball a r, G z := integral_indicator measurableSet_ball
  have nn : 0 ≤ ∫ z in ball a r, G z := integral_nonneg fun z => hG0 z
  have bnd : ((1 - t) ^ 2)⁻¹ ≤ 4 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    nlinarith
  calc ∫ y in ball a r, G ((1 - t) • y + t • x) ≤ ((1 - t) ^ 2)⁻¹ * ∫ z in ball a r, G z :=
        le.trans (le_of_eq (ev.trans (by rw [gv])))
    _ ≤ 4 * ∫ z in ball a r, G z := mul_le_mul_of_nonneg_right bnd nn

theorem sq_sub_le_integral {h : ℂ → ℝ} {a x y : ℂ} {r : ℝ} (hr : 0 < r)
    (hh : ∀ z ∈ closedBall a r, DifferentiableAt ℝ h z)
    (hg : ContinuousOn (grad h) (closedBall a r)) (hx : x ∈ ball a r) (hy : y ∈ ball a r) :
    (h x - h y) ^ 2 ≤
      4 * r ^ 2 * ∫ t in (0:ℝ)..1, ‖grad h (retract a r ((1 - t) • y + t • x))‖ ^ 2 := by
  have mem : ∀ t ∈ Icc (0:ℝ) 1, (1 - t) • y + t • x ∈ closedBall a r := by
    intro t ht
    exact ball_subset_closedBall
      ((convex_ball a r) hy hx (by linarith [ht.2]) ht.1 (by ring))
  set p : ℝ → ℂ := fun t => (1 - t) • y + t • x with hp
  have pc : Continuous p := by
    exact ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have pd : ∀ t, HasDerivAt p (x - y) t := by
    intro t
    have := (((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).smul_const y).add
      ((hasDerivAt_id t).smul_const x)
    refine this.congr_deriv ?_
    simp [sub_eq_neg_add]
  set q : ℝ → ℝ := fun t => ⟪grad h (p t), x - y⟫_ℝ with hq
  have qc : ContinuousOn q (Icc 0 1) :=
    (hg.comp pc.continuousOn (fun t ht => mem t ht)).inner continuousOn_const
  have ftc : ∫ t in (0:ℝ)..1, q t = h x - h y := by
    have d : ∀ t ∈ uIcc (0:ℝ) 1, HasDerivAt (fun t => h (p t)) (q t) t := by
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      have := (hh _ (mem t ht)).hasFDerivAt.comp_hasDerivAt t (pd t)
      refine this.congr_deriv ?_
      rw [fderiv_eq_inner_grad]
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt d
      (qc.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
    rw [this]
    simp [hp]
  set G : ℝ → ℝ := fun t => ‖grad h (retract a r (p t))‖ ^ 2 with hG
  have Gc : ContinuousOn G (Icc 0 1) := by
    refine ((hg.comp_continuous ((continuous_retract a hr).comp pc)
      (fun t => retract_mem a hr _)).norm.pow 2).continuousOn
  have le : ∀ t ∈ Icc (0:ℝ) 1, q t ^ 2 ≤ 4 * r ^ 2 * G t := by
    intro t ht
    have e : retract a r (p t) = p t := retract_of_mem hr (mem t ht)
    have n1 : |q t| ≤ ‖grad h (p t)‖ * ‖x - y‖ := abs_real_inner_le_norm _ _
    have n2 : ‖x - y‖ ≤ 2 * r := by
      have := dist_triangle_right x y a
      rw [dist_eq_norm] at this
      have hx' := mem_ball.1 hx
      have hy' := mem_ball.1 hy
      linarith
    have n3 : |q t| ≤ ‖grad h (p t)‖ * (2 * r) :=
      n1.trans (mul_le_mul_of_nonneg_left n2 (norm_nonneg _))
    have := pow_le_pow_left₀ (abs_nonneg _) n3 2
    rw [sq_abs] at this
    simp only [hG, e]
    nlinarith
  have qi : Integrable q (volume.restrict (Ioc (0:ℝ) 1)) :=
    (qc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have q2i : Integrable (fun t => q t ^ 2) (volume.restrict (Ioc (0:ℝ) 1)) :=
    ((qc.pow 2).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have Gi : Integrable G (volume.restrict (Ioc (0:ℝ) 1)) :=
    (Gc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have cs := sq_integral_le qi q2i
  have vol : (volume.restrict (Ioc (0:ℝ) 1) univ).toReal = 1 := by
    simp
  rw [vol, one_mul] at cs
  rw [← ftc, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one, ← integral_mul_left]
  refine cs.trans (integral_mono_ae q2i (Gi.const_mul _) ?_)
  exact (ae_restrict_iff' measurableSet_Ioc).2
    (Eventually.of_forall fun t ht => le t (Ioc_subset_Icc_self ht))

theorem poincare_disc {h : ℂ → ℝ} {a : ℂ} {r : ℝ} (hr : 0 < r)
    (hh : ∀ z ∈ closedBall a r, DifferentiableAt ℝ h z)
    (hg : ContinuousOn (grad h) (closedBall a r)) :
    ∫ z in ball a r, (h z - ⨍ w in ball a r, h w) ^ 2 ≤
      8 * r ^ 2 * ∫ z in ball a r, ‖grad h z‖ ^ 2 := by
  set μ := volume.restrict (ball a r) with hμ
  have : IsFiniteMeasure μ := ⟨by rw [hμ, Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  set V := (μ univ).toReal with hV
  have Vpos : 0 < V := by
    rw [hV, hμ, Measure.restrict_apply_univ]
    exact ENNReal.toReal_pos (measure_ball_pos volume a hr).ne' measure_ball_lt_top.ne
  set m := ⨍ w, h w ∂μ with hm
  have hc : ContinuousOn h (closedBall a r) := fun z hz =>
    (hh z hz).continuousAt.continuousWithinAt
  have integ : ∀ k : ℂ → ℝ, ContinuousOn k (closedBall a r) → Integrable k μ := fun k hk =>
    (hk.integrableOn_compact (isCompact_closedBall a r)).mono_set ball_subset_closedBall
  set k : ℂ → ℝ := fun z => h z - m with hk
  have kc : ContinuousOn k (closedBall a r) := hc.sub continuousOn_const
  have ki : Integrable k μ := integ k kc
  have k2i : Integrable (fun z => k z ^ 2) μ := integ _ (kc.pow 2)
  have k0 : ∫ z, k z ∂μ = 0 := by
    have hi : Integrable h μ := integ h hc
    rw [hk, integral_sub hi (integrable_const _), integral_const, smul_eq_mul, hm, average_eq,
      smul_eq_mul, ← hV, mul_inv_cancel_left₀ Vpos.ne', sub_self]
  set G : ℂ → ℝ := fun z => ‖grad h (retract a r z)‖ ^ 2 with hG
  have Gc : Continuous G :=
    ((hg.comp_continuous (continuous_retract a hr) (retract_mem a hr)).norm).pow 2
  have G0 : ∀ z, 0 ≤ G z := fun z => sq_nonneg _
  have Gint : ∫ z, G z ∂μ = ∫ z, ‖grad h z‖ ^ 2 ∂μ := by
    refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
    simp only [hG, retract_of_mem hr (ball_subset_closedBall hz)]
  set F : (ℂ × ℂ) → ℝ → ℝ := fun q t => G ((1 - t) • q.2 + t • q.1) with hF
  have Fc : Continuous fun w : (ℂ × ℂ) × ℝ => F w.1 w.2 := by
    refine Gc.comp ?_
    exact ((continuous_const.sub continuous_snd).smul (continuous_snd.comp continuous_fst)).add
      (continuous_snd.smul (continuous_fst.comp continuous_fst))
  obtain ⟨M, hM⟩ := (isCompact_closedBall a r).exists_bound_of_continuousOn Gc.continuousOn
  set ν : Measure ℝ := volume.restrict (Ioc (0:ℝ) 1) with hν
  have νfin : IsFiniteMeasure ν :=
    ⟨by rw [hν, Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have ae_mem : ∀ᵐ w ∂((μ.prod μ).prod ν),
      w.1.1 ∈ ball a r ∧ w.1.2 ∈ ball a r ∧ w.2 ∈ Ioc (0:ℝ) 1 := by
    have h1 : ∀ᵐ z ∂μ, z ∈ ball a r := ae_restrict_mem measurableSet_ball
    have h2 : ∀ᵐ q ∂(μ.prod μ), q.1 ∈ ball a r ∧ q.2 ∈ ball a r := by
      rw [hμ, Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_ball.prod measurableSet_ball)] with q hq
      exact hq
    have h3 : (μ.prod μ).prod ν =
        ((volume.prod volume).prod volume).restrict
          ((ball a r ×ˢ ball a r) ×ˢ Ioc (0:ℝ) 1) := by
      rw [hμ, hν, Measure.prod_restrict, Measure.prod_restrict]
    rw [h3]
    filter_upwards [ae_restrict_mem
      ((measurableSet_ball.prod measurableSet_ball).prod measurableSet_Ioc)] with w hw
    exact ⟨hw.1.1, hw.1.2, hw.2⟩
  have Fi : Integrable (fun w : (ℂ × ℂ) × ℝ => F w.1 w.2) ((μ.prod μ).prod ν) := by
    refine Integrable.mono' (integrable_const M) Fc.aestronglyMeasurable ?_
    filter_upwards [ae_mem] with w hw
    have mem : (1 - w.2) • w.1.2 + w.2 • w.1.1 ∈ closedBall a r :=
      ball_subset_closedBall ((convex_ball a r) hw.2.1 hw.1 (by linarith [hw.2.2.2])
        hw.2.2.1.le (by ring))
    exact hM _ mem
  -- bound for each time
  have It : ∀ t ∈ Ioc (0:ℝ) 1, ∫ q, F q t ∂(μ.prod μ) ≤ 4 * V * ∫ z, G z ∂μ := by
    intro t ht
    have Fti : Integrable (fun q : ℂ × ℂ => F q t) (μ.prod μ) := by
      refine Integrable.mono' (integrable_const M)
        (Fc.comp (continuous_id.prod_mk continuous_const)).aestronglyMeasurable ?_
      rw [hμ, Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_ball.prod measurableSet_ball)] with q hq
      have mem : (1 - t) • q.2 + t • q.1 ∈ closedBall a r :=
        ball_subset_closedBall ((convex_ball a r) hq.2 hq.1 (by linarith [ht.2]) ht.1.le
          (by ring))
      exact hM _ mem
    have vol : ∀ c : ℝ, ∫ _ : ℂ, c ∂μ = V * c := fun c => by rw [integral_const, smul_eq_mul, hV]
    have nn : 0 ≤ ∫ z, G z ∂μ := integral_nonneg G0
    rcases le_total t (1 / 2) with h2 | h2
    · rw [integral_prod _ Fti]
      have : ∀ᵐ x ∂μ, ∫ y, F (x, y) t ∂μ ≤ 4 * ∫ z, G z ∂μ := by
        filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
        exact integral_contract hx ht.1.le h2 Gc G0
      refine (integral_mono_ae Fti.integral_prod_left (integrable_const _) this).trans ?_
      rw [vol]
      exact le_of_eq (by ring)
    · rw [integral_prod_symm _ Fti]
      have : ∀ᵐ y ∂μ, ∫ x, F (x, y) t ∂μ ≤ 4 * ∫ z, G z ∂μ := by
        filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
        have := integral_contract (a := a) (r := r) (t := 1 - t) hy (by linarith [ht.2])
          (by linarith) Gc G0
        refine le_trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun x => ?_))) this
        simp only [hF, sub_sub_cancel]
        rw [add_comm]
      refine (integral_mono_ae Fti.integral_prod_right (integrable_const _) this).trans ?_
      rw [vol]
      exact le_of_eq (by ring)
  -- the double integral
  have dbl : ∫ q, (h q.1 - h q.2) ^ 2 ∂(μ.prod μ) = 2 * V * ∫ z, k z ^ 2 ∂μ := by
    have a1 : Integrable (fun q : ℂ × ℂ => k q.1 ^ 2 * 1) (μ.prod μ) :=
      k2i.prod_mul (integrable_const (1:ℝ))
    have a2 : Integrable (fun q : ℂ × ℂ => k q.1 * k q.2) (μ.prod μ) := ki.prod_mul ki
    have a3 : Integrable (fun q : ℂ × ℂ => 1 * k q.2 ^ 2) (μ.prod μ) :=
      (integrable_const (1:ℝ)).prod_mul k2i
    have e : (fun q : ℂ × ℂ => (h q.1 - h q.2) ^ 2) =
        fun q => k q.1 ^ 2 * 1 - 2 * (k q.1 * k q.2) + 1 * k q.2 ^ 2 := by
      funext q
      simp only [hk]
      ring
    have a12 : Integrable (fun q : ℂ × ℂ => k q.1 ^ 2 * 1 - 2 * (k q.1 * k q.2)) (μ.prod μ) :=
      a1.sub (a2.const_mul 2)
    rw [e, integral_add a12 a3, integral_sub a1 (a2.const_mul 2),
      integral_mul_left, integral_prod_mul (fun x => k x ^ 2) (fun _ => (1:ℝ)),
      integral_prod_mul k k, integral_prod_mul (fun _ => (1:ℝ)) (fun y => k y ^ 2), k0,
      integral_const, smul_eq_mul, mul_one, ← hV]
    ring
  have inner_t : ∀ᵐ q ∂(μ.prod μ), (h q.1 - h q.2) ^ 2 ≤ 4 * r ^ 2 * ∫ t, F q t ∂ν := by
    have h2 : ∀ᵐ q ∂(μ.prod μ), q.1 ∈ ball a r ∧ q.2 ∈ ball a r := by
      rw [hμ, Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_ball.prod measurableSet_ball)] with q hq
      exact hq
    filter_upwards [h2] with q hq
    have := sq_sub_le_integral hr hh hg hq.1 hq.2
    rw [intervalIntegral.integral_of_le zero_le_one] at this
    exact this
  have sq_int : Integrable (fun q : ℂ × ℂ => (h q.1 - h q.2) ^ 2) (μ.prod μ) := by
    have cont : ContinuousOn (fun q : ℂ × ℂ => (h q.1 - h q.2) ^ 2)
        (closedBall a r ×ˢ closedBall a r) :=
      ((hc.comp continuousOn_fst fun q hq => hq.1).sub
        (hc.comp continuousOn_snd fun q hq => hq.2)).pow 2
    rw [hμ, Measure.prod_restrict]
    exact (cont.integrableOn_compact
      ((isCompact_closedBall a r).prod (isCompact_closedBall a r))).mono_set
        (prod_mono ball_subset_closedBall ball_subset_closedBall)
  have step : ∫ q, (h q.1 - h q.2) ^ 2 ∂(μ.prod μ) ≤
      4 * r ^ 2 * ∫ q, ∫ t, F q t ∂ν ∂(μ.prod μ) := by
    rw [← integral_mul_left]
    exact integral_mono_ae sq_int (Fi.integral_prod_left.const_mul _) inner_t
  have swap : ∫ q, ∫ t, F q t ∂ν ∂(μ.prod μ) = ∫ t, ∫ q, F q t ∂(μ.prod μ) ∂ν :=
    integral_integral_swap Fi
  have tbound : ∫ t, ∫ q, F q t ∂(μ.prod μ) ∂ν ≤ 4 * V * ∫ z, G z ∂μ := by
    have le : ∀ᵐ t ∂ν, ∫ q, F q t ∂(μ.prod μ) ≤ 4 * V * ∫ z, G z ∂μ := by
      rw [hν]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact It t ht
    refine (integral_mono_ae Fi.integral_prod_right (integrable_const _) le).trans (le_of_eq ?_)
    rw [integral_const, smul_eq_mul, hν]
    simp
  have final : 2 * V * ∫ z, k z ^ 2 ∂μ ≤ 2 * V * (8 * r ^ 2 * ∫ z, G z ∂μ) := by
    rw [← dbl]
    refine step.trans ?_
    rw [swap]
    refine (mul_le_mul_of_nonneg_left tbound (by positivity)).trans (le_of_eq (by ring))
  rw [← Gint]
  exact le_of_mul_le_mul_left final (by positivity)

/-! ### Primitives on a disc -/

theorem exists_primitive_ball {G : ℂ → ℂ} {a : ℂ} {r R : ℝ} (hrR : r < R)
    (hG : DifferentiableOn ℂ G (ball a R)) :
    ∃ F : ℂ → ℂ, ∀ z ∈ ball a r, HasDerivAt F (G z) z := by
  refine ⟨fun z => ∫ t in (0:ℝ)..1, G (a + (t:ℂ) * (z - a)) * (z - a), fun z hz => ?_⟩
  have hr : 0 < r := lt_of_le_of_lt dist_nonneg (mem_ball.1 hz)
  have sub : closedBall a r ⊆ ball a R := closedBall_subset_ball hrR
  have an : AnalyticOnNhd ℂ G (ball a R) := hG.analyticOnNhd isOpen_ball
  have mem : ∀ w ∈ closedBall a r, ∀ t ∈ Icc (0:ℝ) 1, a + (t:ℂ) * (w - a) ∈ closedBall a r := by
    intro w hw t ht
    rw [mem_closedBall, dist_eq_norm] at hw ⊢
    rw [add_sub_cancel_left, norm_mul, Complex.norm_eq_abs, Complex.abs_ofReal,
      abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hw
  have Gc : ContinuousOn G (closedBall a r) := hG.continuousOn.mono sub
  have G'c : ContinuousOn (deriv G) (closedBall a r) := an.deriv.continuousOn.mono sub
  obtain ⟨M0, hM0⟩ := (isCompact_closedBall a r).exists_bound_of_continuousOn Gc
  obtain ⟨M1, hM1⟩ := (isCompact_closedBall a r).exists_bound_of_continuousOn G'c
  set F' : ℂ → ℝ → ℂ := fun w t =>
    deriv G (a + (t:ℂ) * (w - a)) * (t:ℂ) * (w - a) + G (a + (t:ℂ) * (w - a)) with hF'
  have path : ∀ w : ℂ, Continuous fun t : ℝ => a + (t:ℂ) * (w - a) := fun w =>
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have Fc : ∀ w ∈ closedBall a r,
      ContinuousOn (fun t : ℝ => G (a + (t:ℂ) * (w - a)) * (w - a)) (Icc 0 1) := fun w hw =>
    (Gc.comp (path w).continuousOn (fun t ht => mem w hw t ht)).mul continuousOn_const
  have F'c : ∀ w ∈ closedBall a r, ContinuousOn (F' w) (Icc 0 1) := fun w hw =>
    (((G'c.comp (path w).continuousOn (fun t ht => mem w hw t ht)).mul
      Complex.continuous_ofReal.continuousOn).mul continuousOn_const).add
      (Gc.comp (path w).continuousOn (fun t ht => mem w hw t ht))
  set ε := r - dist z a with hε
  have εpos : 0 < ε := by
    have := mem_ball.1 hz
    linarith
  have near : ball z ε ⊆ ball a r := by
    refine ball_subset_ball' ?_
    linarith
  have zc : z ∈ closedBall a r := ball_subset_closedBall hz
  have Ioc_sub : Ι (0:ℝ) 1 ⊆ Icc 0 1 := by
    rw [uIoc_of_le zero_le_one]
    exact Ioc_subset_Icc_self
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := 1)
    (F := fun w t => G (a + (t:ℂ) * (w - a)) * (w - a)) (F' := F') (x₀ := z)
    (bound := fun _ => M1 * r + M0) εpos
    (by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self εpos)] with w hw
      exact ((Fc w (ball_subset_closedBall (near hw))).mono Ioc_sub).aestronglyMeasurable
        measurableSet_uIoc)
    ((Fc z zc).mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
    (((F'c z zc).mono Ioc_sub).aestronglyMeasurable measurableSet_uIoc)
    (Eventually.of_forall fun t ht w hw => by
      have hw' : w ∈ closedBall a r := ball_subset_closedBall (near hw)
      have m := mem w hw' t (Ioc_sub ht)
      have t01 := Ioc_sub ht
      have nt : ‖(t:ℂ)‖ ≤ 1 := by
        rw [Complex.norm_eq_abs, Complex.abs_ofReal, abs_of_nonneg t01.1]
        exact t01.2
      have nw : ‖w - a‖ ≤ r := by
        rw [← dist_eq_norm]
        exact mem_closedBall.1 hw'
      have M1nn : 0 ≤ M1 := (norm_nonneg _).trans (hM1 _ m)
      refine (norm_add_le _ _).trans (add_le_add ?_ (hM0 _ m))
      rw [norm_mul, norm_mul]
      refine mul_le_mul ?_ nw (norm_nonneg _) M1nn
      calc ‖deriv G (a + (t:ℂ) * (w - a))‖ * ‖(t:ℂ)‖ ≤ M1 * 1 :=
            mul_le_mul (hM1 _ m) nt (norm_nonneg _) M1nn
        _ = M1 := mul_one _)
    intervalIntegrable_const
    (Eventually.of_forall fun t ht w hw => by
      have hw' : w ∈ closedBall a r := ball_subset_closedBall (near hw)
      have m := mem w hw' t (Ioc_sub ht)
      have d1 : HasDerivAt (fun w => a + (t:ℂ) * (w - a)) (t:ℂ) w := by
        simpa using (((hasDerivAt_id w).sub_const a).const_mul (t:ℂ)).const_add a
      have d2 := ((an _ (sub m)).differentiableAt.hasDerivAt.comp w d1).mul
        ((hasDerivAt_id w).sub_const a)
      refine d2.congr_deriv ?_
      simp [hF'])
  refine key.2.congr_deriv ?_
  have ftc : ∀ t ∈ uIcc (0:ℝ) 1,
      HasDerivAt (fun s : ℝ => (s:ℂ) * G (a + (s:ℂ) * (z - a))) (F' z t) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have m := mem z zc t ht
    have d0 : HasDerivAt (fun s : ℝ => (s:ℂ)) 1 t := by
      simpa using (hasDerivAt_id t).ofReal_comp
    have d1 : HasDerivAt (fun s : ℝ => a + (s:ℂ) * (z - a)) (z - a) t := by
      simpa using (d0.mul_const (z - a)).const_add a
    have d2 := d0.mul ((an _ (sub m)).differentiableAt.hasDerivAt.comp t d1)
    refine d2.congr_deriv ?_
    simp only [hF', Function.comp_apply]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt ftc
    ((F'c z zc).mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable]
  simp

end ImplicitAtlas.Full.DM.Impl.RiemannDipole
