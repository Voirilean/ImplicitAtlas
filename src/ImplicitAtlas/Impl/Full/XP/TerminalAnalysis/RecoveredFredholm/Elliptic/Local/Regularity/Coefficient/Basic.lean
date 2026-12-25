import ImplicitAtlas.Specs.Full.EL.EllipticLocal
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Symbol.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Fourier.Basic

/-!
# Constant and frozen coefficient a priori estimates

Pardon, B.5.2, p. 146: at `p = 2` the estimate follows from Fourier analysis after localizing and
freezing the coefficients.  The constant coefficient estimate is the symbol bound and Plancherel.
For variable coefficients the difference to the frozen system is absorbed on small balls, and a
finite cover with cutoffs equal to one on the inner balls gives the estimate on a compact set.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Coefficient

open MeasureTheory Set Filter Metric Real
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Symbol
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Fourier
open scoped Topology ContDiff

variable {ι : Type} [Fintype ι]

/-- The squared length of the gradient. -/
def gradSq (v : PlaneCoord → ι → ℝ) (x : PlaneCoord) : ℝ :=
  ∑ d : Fin 2, ∑ i, |fderiv ℝ v x (planeDir d) i| ^ 2

theorem smooth_comp {v : PlaneCoord → ι → ℝ} (hv : ∀ m : ℕ, ContDiff ℝ m v) (i : ι) (m : ℕ) :
    ContDiff ℝ m (fun y => v y i) :=
  (contDiff_apply ℝ ℝ i).comp (hv m)

theorem differentiable_of_smooth {v : PlaneCoord → ι → ℝ} (hv : ∀ m : ℕ, ContDiff ℝ m v) :
    Differentiable ℝ v :=
  (hv 1).differentiable le_rfl

theorem fderiv_comp_apply {v : PlaneCoord → ι → ℝ} (hv : ∀ m : ℕ, ContDiff ℝ m v) (i : ι)
    (x u : PlaneCoord) : fderiv ℝ (fun y => v y i) x u = fderiv ℝ v x u i := by
  have h : HasFDerivAt (fun y => v y i)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).comp (fderiv ℝ v x)) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).hasFDerivAt.comp x
      (differentiable_of_smooth hv x).hasFDerivAt
  rw [h.fderiv]
  rfl

theorem continuous_deriv {v : PlaneCoord → ι → ℝ} (hv : ∀ m : ℕ, ContDiff ℝ m v) (d : Fin 2)
    (i : ι) : Continuous fun x => fderiv ℝ v x (planeDir d) i :=
  (continuous_apply i).comp (((hv 1).continuous_fderiv le_rfl).clm_apply continuous_const)

theorem compact_deriv {v : PlaneCoord → ι → ℝ} (hs : HasCompactSupport v) (d : Fin 2) (i : ι) :
    HasCompactSupport fun x => fderiv ℝ v x (planeDir d) i :=
  (hs.fderiv_apply ℝ (planeDir d)).comp_left (g := fun w : ι → ℝ => w i) rfl

theorem integrable_deriv_sq {v : PlaneCoord → ι → ℝ} (hv : ∀ m : ℕ, ContDiff ℝ m v)
    (hs : HasCompactSupport v) (d : Fin 2) (i : ι) :
    Integrable (fun x => (fderiv ℝ v x (planeDir d) i) ^ 2) volume :=
  ((continuous_deriv hv d i).pow 2).integrable_of_hasCompactSupport
    ((compact_deriv hs d i).comp_left (g := fun t : ℝ => t ^ 2) (by norm_num))

theorem integrable_gradSq {v : PlaneCoord → ι → ℝ} (hv : ∀ m : ℕ, ContDiff ℝ m v)
    (hs : HasCompactSupport v) : Integrable (gradSq v) volume := by
  refine integrable_finset_sum _ fun d _ => integrable_finset_sum _ fun i _ => ?_
  simpa only [sq_abs] using integrable_deriv_sq hv hs d i

theorem planeFourier_sum {κ : Type*} (s : Finset κ) (c : κ → ℝ) (f : κ → PlaneCoord → ℝ)
    (hf : ∀ k ∈ s, Continuous (f k) ∧ HasCompactSupport (f k)) (ξ : PlaneCoord) :
    planeFourier (fun x => ∑ k ∈ s, c k * f k x) ξ = ∑ k ∈ s, (c k : ℂ) * planeFourier (f k) ξ := by
  have hi : ∀ k ∈ s, Integrable (fun x => (c k : ℂ) *
      (Complex.exp (((-2 : ℝ) * π : ℂ) * Complex.I * ((∑ d, x d * ξ d : ℝ) : ℂ)) *
        (f k x : ℂ))) volume := by
    intro k hk
    refine Integrable.const_mul ?_ _
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (continuous_planeFourierKernel ξ).mul (Complex.continuous_ofReal.comp (hf k hk).1)
    · exact ((hf k hk).2.comp_left (g := Complex.ofReal) Complex.ofReal_zero).mul_left
  unfold planeFourier
  rw [show (∑ k ∈ s, (c k : ℂ) * ∫ x, Complex.exp (((-2 : ℝ) * π : ℂ) * Complex.I *
        ((∑ d, x d * ξ d : ℝ) : ℂ)) * (f k x : ℂ) ∂volume) =
      ∑ k ∈ s, ∫ x, (c k : ℂ) * (Complex.exp (((-2 : ℝ) * π : ℂ) * Complex.I *
        ((∑ d, x d * ξ d : ℝ) : ℂ)) * (f k x : ℂ)) ∂volume from
      Finset.sum_congr rfl fun k _ => (integral_mul_left _ _).symm]
  rw [← integral_finset_sum s hi]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show _ * ((∑ k ∈ s, c k * f k x : ℝ) : ℂ) = _
  push_cast
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.norm_eq_abs, Complex.sq_abs, Complex.normSq_apply]
  ring

/-- The constant coefficient estimate. -/
theorem constantCoeffEstimate (A : Fin 2 → Matrix ι ι ℝ)
    (hA : ∀ ξ : PlaneCoord, ξ ≠ 0 → Function.Bijective (∑ d, ξ d • A d).mulVec) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : PlaneCoord → ι → ℝ, (∀ m : ℕ, ContDiff ℝ m v) → HasCompactSupport v →
      ∫ x, ∑ d : Fin 2, ∑ i, |fderiv ℝ v x (planeDir d) i| ^ 2 ∂volume ≤
        C * ∫ x, ∑ i, ((∑ d : Fin 2, (A d).mulVec (fderiv ℝ v x (planeDir d))) i) ^ 2 ∂volume := by
  obtain ⟨c, hc, hsym⟩ := symbolLowerBoundConst A hA
  refine ⟨c⁻¹, inv_pos.2 hc, fun v hv hs => ?_⟩
  set w : Fin 2 → ι → PlaneCoord → ℝ := fun d i x => fderiv ℝ v x (planeDir d) i with hw
  have hws : ∀ d i (m : ℕ), ContDiff ℝ m (w d i) := by
    intro d i m
    have h1 : ContDiff ℝ m (fun x => fderiv ℝ v x (planeDir d)) :=
      ((hv (m + 1)).fderiv_right (m := (m : WithTop ℕ∞)) (by norm_cast)).clm_apply contDiff_const
    exact (contDiff_apply ℝ ℝ i).comp h1
  have hwc : ∀ d i, HasCompactSupport (w d i) := fun d i => compact_deriv hs d i
  set g : ι → PlaneCoord → ℝ := fun i x => ∑ p : Fin 2 × ι, A p.1 i p.2 * w p.1 p.2 x with hg
  have hgs : ∀ i (m : ℕ), ContDiff ℝ m (g i) := fun i m =>
    ContDiff.sum fun p _ => contDiff_const.mul (hws p.1 p.2 m)
  have hgc : ∀ i, HasCompactSupport (g i) := by
    intro i
    have h1 : HasCompactSupport v := hs
    refine HasCompactSupport.intro (K := tsupport v) h1 fun x hx => ?_
    refine Finset.sum_eq_zero fun p _ => ?_
    have h2 : fderiv ℝ v x = 0 := fderiv_of_not_mem_tsupport ℝ hx
    simp only [hw, h2]
    simp
  have hgeq : ∀ i x, ((∑ d : Fin 2, (A d).mulVec (fderiv ℝ v x (planeDir d))) i) = g i x := by
    intro i x
    simp only [hg, Fintype.sum_prod_type, Finset.sum_apply, Matrix.mulVec, dotProduct, hw]
  -- pointwise in frequency
  have hpt : ∀ ξ : PlaneCoord, c * ∑ d : Fin 2, ∑ i, ‖planeFourier (w d i) ξ‖ ^ 2 ≤
      ∑ i, ‖planeFourier (g i) ξ‖ ^ 2 := by
    intro ξ
    set z : ι → ℂ := fun j => planeFourier (fun y => v y j) ξ with hz
    have h1 : ∀ d i, planeFourier (w d i) ξ =
        ((2 * π : ℝ) : ℂ) * Complex.I * ((ξ d : ℝ) : ℂ) * z i := by
      intro d i
      have e : w d i = fun x => fderiv ℝ (fun y => v y i) x (planeDir d) := by
        funext x
        exact (fderiv_comp_apply hv i x (planeDir d)).symm
      rw [e]
      exact planeFourier_fderiv (smooth_comp hv i)
        (hs.comp_left (g := fun u : ι → ℝ => u i) rfl) d ξ
    have h2 : ∀ i, planeFourier (g i) ξ = ((2 * π : ℝ) : ℂ) * Complex.I *
        ∑ j, (((∑ d, ξ d • A d) i j : ℝ) : ℂ) * z j := by
      intro i
      have e : planeFourier (g i) ξ =
          ∑ p : Fin 2 × ι, (A p.1 i p.2 : ℂ) * planeFourier (w p.1 p.2) ξ :=
        planeFourier_sum Finset.univ (fun p : Fin 2 × ι => A p.1 i p.2) (fun p => w p.1 p.2)
          (fun p _ => ⟨(hws p.1 p.2 0).continuous, hwc p.1 p.2⟩) ξ
      rw [e, Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have e2 : (((∑ d, ξ d • A d) i j : ℝ) : ℂ) = ∑ d, ((ξ d : ℝ) : ℂ) * (A d i j : ℂ) := by
        rw [Matrix.sum_apply]
        push_cast
        exact Finset.sum_congr rfl fun d _ => by
          rw [Matrix.smul_apply, smul_eq_mul]
          push_cast
          ring
      rw [e2, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [h1]
      ring
    have hn : ‖((2 * π : ℝ) : ℂ) * Complex.I‖ = 2 * π := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h3 : ∀ d i, ‖planeFourier (w d i) ξ‖ ^ 2 = (2 * π) ^ 2 * (ξ d ^ 2 * ‖z i‖ ^ 2) := by
      intro d i
      rw [h1, norm_mul, norm_mul, hn, Complex.norm_real, Real.norm_eq_abs]
      rw [mul_pow, mul_pow, sq_abs]
      ring
    have h4 : ∀ i, ‖planeFourier (g i) ξ‖ ^ 2 = (2 * π) ^ 2 *
        (((∑ d, ξ d • A d).mulVec (fun j => (z j).re) i) ^ 2 +
          ((∑ d, ξ d • A d).mulVec (fun j => (z j).im) i) ^ 2) := by
      intro i
      rw [h2, norm_mul, hn, mul_pow, norm_sq_eq, Complex.re_sum, Complex.im_sum]
      congr 1
      congr 1
      · congr 1
        exact Finset.sum_congr rfl fun j _ => Complex.re_ofReal_mul _ _
      · congr 1
        exact Finset.sum_congr rfl fun j _ => Complex.im_ofReal_mul _ _
    have hξ : ‖ξ‖ ^ 2 = ∑ d : Fin 2, ξ d ^ 2 := by
      rw [EuclideanSpace.norm_eq, sq_sqrt (by positivity)]
      simp only [Real.norm_eq_abs, sq_abs]
    have hre := hsym ξ (fun j => (z j).re)
    have him := hsym ξ (fun j => (z j).im)
    have hsum : c * ‖ξ‖ ^ 2 * ∑ i, ‖z i‖ ^ 2 ≤
        ∑ i, (((∑ d, ξ d • A d).mulVec (fun j => (z j).re) i) ^ 2 +
          ((∑ d, ξ d • A d).mulVec (fun j => (z j).im) i) ^ 2) := by
      simp only [norm_sq_eq]
      rw [Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
      exact add_le_add hre him
    have hL : c * ∑ d : Fin 2, ∑ i, ‖planeFourier (w d i) ξ‖ ^ 2 =
        (2 * π) ^ 2 * (c * ‖ξ‖ ^ 2 * ∑ i, ‖z i‖ ^ 2) := by
      simp only [h3]
      rw [hξ]
      simp only [← Finset.mul_sum, ← Finset.sum_mul]
      ring
    rw [hL]
    simp only [h4]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hsum (by positivity)
  have hPw : ∀ d i, Integrable (fun ξ => ‖planeFourier (w d i) ξ‖ ^ 2) volume ∧
      ∫ ξ, ‖planeFourier (w d i) ξ‖ ^ 2 ∂volume = ∫ x, w d i x ^ 2 ∂volume := fun d i =>
    planeFourier_plancherel (hws d i) (hwc d i)
  have hPg : ∀ i, Integrable (fun ξ => ‖planeFourier (g i) ξ‖ ^ 2) volume ∧
      ∫ ξ, ‖planeFourier (g i) ξ‖ ^ 2 ∂volume = ∫ x, g i x ^ 2 ∂volume := fun i =>
    planeFourier_plancherel (hgs i) (hgc i)
  have hIw : Integrable (fun ξ => ∑ d : Fin 2, ∑ i, ‖planeFourier (w d i) ξ‖ ^ 2) volume :=
    integrable_finset_sum _ fun d _ => integrable_finset_sum _ fun i _ => (hPw d i).1
  have hIg : Integrable (fun ξ => ∑ i, ‖planeFourier (g i) ξ‖ ^ 2) volume :=
    integrable_finset_sum _ fun i _ => (hPg i).1
  have hmain : c * ∫ ξ, ∑ d : Fin 2, ∑ i, ‖planeFourier (w d i) ξ‖ ^ 2 ∂volume ≤
      ∫ ξ, ∑ i, ‖planeFourier (g i) ξ‖ ^ 2 ∂volume := by
    rw [← integral_mul_left]
    exact integral_mono (hIw.const_mul c) hIg hpt
  have eL : ∫ ξ, ∑ d : Fin 2, ∑ i, ‖planeFourier (w d i) ξ‖ ^ 2 ∂volume =
      ∫ x, ∑ d : Fin 2, ∑ i, |fderiv ℝ v x (planeDir d) i| ^ 2 ∂volume := by
    simp only [sq_abs]
    rw [integral_finset_sum _ fun d _ => integrable_finset_sum _ fun i _ => (hPw d i).1,
      integral_finset_sum _ fun d _ => integrable_finset_sum _ fun i _ =>
        integrable_deriv_sq hv hs d i]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [integral_finset_sum _ fun i _ => (hPw d i).1,
      integral_finset_sum _ fun i _ => integrable_deriv_sq hv hs d i]
    exact Finset.sum_congr rfl fun i _ => (hPw d i).2
  have eR : ∫ ξ, ∑ i, ‖planeFourier (g i) ξ‖ ^ 2 ∂volume =
      ∫ x, ∑ i, ((∑ d : Fin 2, (A d).mulVec (fderiv ℝ v x (planeDir d))) i) ^ 2 ∂volume := by
    simp only [hgeq]
    have hgi : ∀ i, Integrable (fun x => g i x ^ 2) volume := fun i =>
      ((hgs i 0).continuous.pow 2).integrable_of_hasCompactSupport
        ((hgc i).comp_left (g := fun t : ℝ => t ^ 2) (by norm_num))
    rw [integral_finset_sum _ fun i _ => (hPg i).1, integral_finset_sum _ fun i _ => hgi i]
    exact Finset.sum_congr rfl fun i _ => (hPg i).2
  rw [eL, eR] at hmain
  rw [inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
  exact hmain

/-- A function which is continuous on an open set and vanishes outside a compact subset of it is
integrable. -/
theorem integrable_of_zero_outside {U K : Set PlaneCoord} (hK : IsCompact K) (hKU : K ⊆ U)
    {f : PlaneCoord → ℝ} (hf : ContinuousOn f U) (h0 : ∀ x ∉ K, f x = 0) :
    Integrable f volume :=
  ((hf.mono hKU).integrableOn_compact hK).integrable_of_forall_not_mem_eq_zero h0

theorem sum_mulVec_sq_le {κ : Type*} [Fintype κ] (M : ι → κ → ℝ) (w : κ → ℝ) :
    ∑ i, (∑ k, M i k * w k) ^ 2 ≤ (∑ i, ∑ k, M i k ^ 2) * ∑ k, w k ^ 2 := by
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq _ _ _

section Frozen

variable (D : ChartFirstOrder ι) {U : Set PlaneCoord}

theorem continuousOn_applySmooth (hD : D.SmoothEllipticOn U) {v : PlaneCoord → ι → ℝ}
    (hv : ∀ m : ℕ, ContDiff ℝ m v) (i : ι) :
    ContinuousOn (fun x => D.applySmooth v x i) U := by
  have e : (fun x => D.applySmooth v x i) = fun x =>
      (∑ d : Fin 2, ∑ j, D.A x d i j * fderiv ℝ v x (planeDir d) j) +
        ∑ j, D.B x i j * v x j := by
    funext x
    simp only [ChartFirstOrder.applySmooth, ChartFirstOrder.onJet, Pi.add_apply,
      Finset.sum_apply, Matrix.mulVec, dotProduct]
  rw [e]
  refine ContinuousOn.add ?_ ?_
  · refine continuousOn_finset_sum _ fun d _ => continuousOn_finset_sum _ fun j _ => ?_
    exact ((hD.1 d i j 0).continuousOn).mul (continuous_deriv hv d j).continuousOn
  · refine continuousOn_finset_sum _ fun j _ => ?_
    exact ((hD.2.1 i j 0).continuousOn).mul
      ((continuous_apply j).comp (hv 0).continuous).continuousOn

theorem applySmooth_eq_zero {v : PlaneCoord → ι → ℝ} {x : PlaneCoord} (hx : x ∉ tsupport v) :
    D.applySmooth v x = 0 := by
  have h1 : v x = 0 := image_eq_zero_of_nmem_tsupport hx
  have h2 : fderiv ℝ v x = 0 := fderiv_of_not_mem_tsupport ℝ hx
  simp [ChartFirstOrder.applySmooth, ChartFirstOrder.onJet, h1, h2, Matrix.mulVec_zero]

theorem integrable_apply_sq (hU : IsOpen U) (hD : D.SmoothEllipticOn U) {K : Set PlaneCoord}
    (hK : IsCompact K) (hKU : K ⊆ U) {v : PlaneCoord → ι → ℝ} (hv : ∀ m : ℕ, ContDiff ℝ m v)
    (hs : tsupport v ⊆ K) :
    Integrable (fun x => ∑ i, (D.applySmooth v x i) ^ 2) volume := by
  refine integrable_of_zero_outside hK hKU
    (continuousOn_finset_sum _ fun i _ => (continuousOn_applySmooth D hD hv i).pow 2)
    fun x hx => ?_
  have h := applySmooth_eq_zero D (fun hc => hx (hs hc))
  simp [h]

theorem integrable_val_sq {v : PlaneCoord → ι → ℝ} (hv : ∀ m : ℕ, ContDiff ℝ m v)
    (hs : HasCompactSupport v) : Integrable (fun x => ∑ i, v x i ^ 2) volume := by
  refine integrable_finset_sum _ fun i _ => ?_
  refine Continuous.integrable_of_hasCompactSupport
    (((continuous_apply i).comp (hv 0).continuous).pow 2) ?_
  exact hs.comp_left (g := fun w : ι → ℝ => w i ^ 2) (by simp)

set_option maxHeartbeats 1600000 in
/-- The estimate on a small ball around a point of the chart. -/
theorem ball_estimate (hU : IsOpen U) (hD : D.SmoothEllipticOn U) {x₀ : PlaneCoord}
    (hx₀ : x₀ ∈ U) :
    ∃ r > 0, closedBall x₀ r ⊆ U ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ v : PlaneCoord → ι → ℝ,
      (∀ m : ℕ, ContDiff ℝ m v) → tsupport v ⊆ closedBall x₀ r →
      ∫ x, gradSq v x ∂volume ≤
        C * (∫ x, ∑ i, (D.applySmooth v x i) ^ 2 ∂volume + ∫ x, ∑ i, v x i ^ 2 ∂volume) := by
  have hell : ∀ ξ : PlaneCoord, ξ ≠ 0 →
      Function.Bijective (∑ d, ξ d • D.A x₀ d).mulVec := fun ξ hξ => hD.2.2 x₀ hx₀ ξ hξ
  obtain ⟨C₀, hC₀, hconst⟩ := constantCoeffEstimate (D.A x₀) hell
  obtain ⟨n2, hn2, hn2nn⟩ : ∃ n : ℝ, n = (∑ _d : Fin 2, ∑ _i : ι, ∑ _j : ι, (1 : ℝ)) ∧ 0 ≤ n :=
    ⟨_, rfl, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => zero_le_one⟩
  have hden : 0 < 6 * C₀ * n2 + 1 := by
    have h := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) hC₀.le) hn2nn
    linarith
  obtain ⟨δ, hδ0, hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ^ 2 = 1 / (6 * C₀ * n2 + 1) :=
    ⟨Real.sqrt (1 / (6 * C₀ * n2 + 1)), Real.sqrt_pos.2 (one_div_pos.2 hden),
      Real.sq_sqrt (one_div_pos.2 hden).le⟩
  have hAc : ∀ d i j, ContinuousOn (fun x => D.A x d i j) U := fun d i j => (hD.1 d i j 0).continuousOn
  have hnear : ∀ᶠ x in 𝓝 x₀, x ∈ U ∧ ∀ d i j, |D.A x d i j - D.A x₀ d i j| < δ := by
    refine Filter.Eventually.and (hU.mem_nhds hx₀) ?_
    refine eventually_all.2 fun d => eventually_all.2 fun i => eventually_all.2 fun j => ?_
    have h := (hAc d i j).continuousAt (hU.mem_nhds hx₀)
    exact (Metric.tendsto_nhds.1 h δ hδ0).mono fun x hx => by rwa [Real.dist_eq] at hx
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.1 hnear
  have hrU : closedBall x₀ r ⊆ U := fun x hx => (hball hx).1
  set BB : PlaneCoord → ℝ := fun x => ∑ i, ∑ j, D.B x i j ^ 2 with hBB
  have hBc : ContinuousOn BB (closedBall x₀ r) :=
    continuousOn_finset_sum _ fun i _ => continuousOn_finset_sum _ fun j _ =>
      (((hD.2.1 i j 0).continuousOn).mono hrU).pow 2
  obtain ⟨M, hM⟩ := (isCompact_closedBall x₀ r).exists_bound_of_continuousOn hBc
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x₀ (mem_closedBall_self hr.le))
  refine ⟨r, hr, hrU, 6 * C₀ * (1 + M), by positivity, fun v hv hsupp => ?_⟩
  have hsc : HasCompactSupport v :=
    (isCompact_closedBall x₀ r).of_isClosed_subset (isClosed_tsupport v) hsupp
  set F : PlaneCoord → ℝ := fun x => ∑ i, (D.applySmooth v x i) ^ 2 with hF
  set V : PlaneCoord → ℝ := fun x => ∑ i, v x i ^ 2 with hV
  set G0 : PlaneCoord → ℝ := fun x =>
    ∑ i, ((∑ d : Fin 2, (D.A x₀ d).mulVec (fderiv ℝ v x (planeDir d))) i) ^ 2 with hG0
  have hiF : Integrable F volume :=
    integrable_apply_sq D hU hD (isCompact_closedBall x₀ r) hrU hv hsupp
  have hiV : Integrable V volume := integrable_val_sq hv hsc
  have hiG : Integrable (gradSq v) volume := integrable_gradSq hv hsc
  have hpt : ∀ x, G0 x ≤ 3 * F x + 3 * (δ ^ 2 * n2) * gradSq v x + 3 * M * V x := by
    intro x
    by_cases hx : x ∈ tsupport v
    swap
    · have h2 : fderiv ℝ v x = 0 := fderiv_of_not_mem_tsupport ℝ hx
      have h1 : G0 x = 0 := by simp [hG0, h2, Matrix.mulVec_zero]
      rw [h1]
      have hF0 : 0 ≤ F x := Finset.sum_nonneg fun i _ => sq_nonneg _
      have hV0 : 0 ≤ V x := Finset.sum_nonneg fun i _ => sq_nonneg _
      have hG1 : 0 ≤ gradSq v x :=
        Finset.sum_nonneg fun d _ => Finset.sum_nonneg fun i _ => sq_nonneg _
      have e1 : 0 ≤ 3 * (δ ^ 2 * n2) * gradSq v x :=
        mul_nonneg (mul_nonneg zero_le_three (mul_nonneg (sq_nonneg _) hn2nn)) hG1
      have e2 : 0 ≤ 3 * M * V x := mul_nonneg (mul_nonneg zero_le_three hM0) hV0
      linarith only [hF0, e1, e2]
    have hxb : x ∈ closedBall x₀ r := hsupp hx
    set w : Fin 2 × ι → ℝ := fun p => fderiv ℝ v x (planeDir p.1) p.2 with hw
    set E : ι → Fin 2 × ι → ℝ := fun i p => D.A x p.1 i p.2 - D.A x₀ p.1 i p.2 with hE
    set a : ι → ℝ := fun i => D.applySmooth v x i with ha
    set b : ι → ℝ := fun i => ∑ p, E i p * w p with hb
    set e : ι → ℝ := fun i => ∑ j, D.B x i j * v x j with he
    have hdec : ∀ i, (∑ d : Fin 2, (D.A x₀ d).mulVec (fderiv ℝ v x (planeDir d))) i =
        a i - b i - e i := by
      intro i
      simp only [ha, hb, he, hE, hw, ChartFirstOrder.applySmooth, ChartFirstOrder.onJet,
        Pi.add_apply, Finset.sum_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        sub_mul, Finset.sum_sub_distrib]
      ring
    have h3 : G0 x ≤ 3 * ∑ i, a i ^ 2 + 3 * ∑ i, b i ^ 2 + 3 * ∑ i, e i ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [hdec]
      nlinarith [sq_nonneg (a i + b i), sq_nonneg (a i + e i), sq_nonneg (b i - e i)]
    have hwsq : ∑ p, w p ^ 2 = gradSq v x := by
      simp only [hw, gradSq, Fintype.sum_prod_type, sq_abs]
    have hbsq : ∑ i, b i ^ 2 ≤ δ ^ 2 * n2 * gradSq v x := by
      refine (sum_mulVec_sq_le E w).trans ?_
      rw [hwsq]
      refine mul_le_mul_of_nonneg_right ?_
        (Finset.sum_nonneg fun d _ => Finset.sum_nonneg fun i _ => sq_nonneg _)
      have e1 : δ ^ 2 * n2 = ∑ _i : ι, ∑ _p : Fin 2 × ι, δ ^ 2 := by
        simp only [hn2, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
        ring
      rw [e1]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun p _ => ?_
      have h := ((hball hxb).2 p.1 i p.2).le
      calc E i p ^ 2 = |E i p| ^ 2 := (sq_abs _).symm
        _ ≤ δ ^ 2 := by
          exact pow_le_pow_left₀ (abs_nonneg _) h 2
    have hesq : ∑ i, e i ^ 2 ≤ M * V x := by
      refine (sum_mulVec_sq_le (fun i j => D.B x i j) (fun j => v x j)).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun i _ => sq_nonneg _)
      exact (le_abs_self _).trans (hM x hxb)
    have haF : ∑ i, a i ^ 2 = F x := rfl
    rw [haF] at h3
    linarith
  have hiG0 : Integrable G0 volume := by
    have hA0 : ∀ i, Continuous fun x =>
        (∑ d : Fin 2, (D.A x₀ d).mulVec (fderiv ℝ v x (planeDir d))) i := by
      intro i
      have e : (fun x => (∑ d : Fin 2, (D.A x₀ d).mulVec (fderiv ℝ v x (planeDir d))) i) =
          fun x => ∑ d : Fin 2, ∑ j, D.A x₀ d i j * fderiv ℝ v x (planeDir d) j := by
        funext x
        simp only [Finset.sum_apply, Matrix.mulVec, dotProduct]
      rw [e]
      exact continuous_finset_sum _ fun d _ => continuous_finset_sum _ fun j _ =>
        continuous_const.mul (continuous_deriv hv d j)
    refine Continuous.integrable_of_hasCompactSupport
      (continuous_finset_sum _ fun i _ => (hA0 i).pow 2) ?_
    refine HasCompactSupport.intro (K := tsupport v) hsc fun x hx => ?_
    have h2 : fderiv ℝ v x = 0 := fderiv_of_not_mem_tsupport ℝ hx
    show ∑ i, ((∑ d : Fin 2, (D.A x₀ d).mulVec (fderiv ℝ v x (planeDir d))) i) ^ 2 = 0
    simp [h2, Matrix.mulVec_zero]
  have hint : ∫ x, G0 x ∂volume ≤ 3 * ∫ x, F x ∂volume +
      3 * (δ ^ 2 * n2) * ∫ x, gradSq v x ∂volume + 3 * M * ∫ x, V x ∂volume := by
    have h1 : Integrable (fun x => 3 * F x + 3 * (δ ^ 2 * n2) * gradSq v x) volume :=
      (hiF.const_mul 3).add (hiG.const_mul _)
    have h2 := integral_mono hiG0 (h1.add (hiV.const_mul (3 * M))) hpt
    rw [integral_add' h1 (hiV.const_mul (3 * M))] at h2
    rw [integral_add (hiF.const_mul 3) (hiG.const_mul _), integral_mul_left,
      integral_mul_left, integral_mul_left] at h2
    exact h2
  have h0 : ∫ x, gradSq v x ∂volume ≤ C₀ * ∫ x, G0 x ∂volume := hconst v hv hsc
  set IG : ℝ := ∫ x, gradSq v x ∂volume with hIG
  set IF : ℝ := ∫ x, F x ∂volume with hIF
  set IV : ℝ := ∫ x, V x ∂volume with hIV
  have hIG0 : 0 ≤ IG := integral_nonneg fun x =>
    Finset.sum_nonneg fun d _ => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hIF0 : 0 ≤ IF := integral_nonneg fun x => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hIV0 : 0 ≤ IV := integral_nonneg fun x => Finset.sum_nonneg fun i _ => sq_nonneg _
  have habs : C₀ * (3 * (δ ^ 2 * n2)) ≤ 1 / 2 := by
    rw [hδ2]
    have e : C₀ * (3 * (1 / (6 * C₀ * n2 + 1) * n2)) = 3 * C₀ * n2 / (6 * C₀ * n2 + 1) := by ring
    rw [e, div_le_iff₀ hden]
    linarith only
  have h4 : IG ≤ C₀ * (3 * IF + 3 * (δ ^ 2 * n2) * IG + 3 * M * IV) :=
    h0.trans (mul_le_mul_of_nonneg_left hint hC₀.le)
  have h5 : C₀ * (3 * (δ ^ 2 * n2)) * IG ≤ 1 / 2 * IG := mul_le_mul_of_nonneg_right habs hIG0
  have h6 : IG ≤ 6 * C₀ * IF + 6 * C₀ * M * IV := by nlinarith
  refine h6.trans ?_
  have h7 : 0 ≤ C₀ * M * IF := mul_nonneg (mul_nonneg hC₀.le hM0) hIF0
  have h8 : 0 ≤ C₀ * IV := mul_nonneg hC₀.le hIV0
  nlinarith

set_option maxHeartbeats 1600000 in
/-- The frozen coefficient estimate on a compact subset of the chart. -/
theorem frozenEstimate (hU : IsOpen U) (hD : D.SmoothEllipticOn U) {K : Set PlaneCoord}
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : PlaneCoord → ι → ℝ, (∀ m : ℕ, ContDiff ℝ m v) → tsupport v ⊆ K →
      ∫ x, ∑ d : Fin 2, ∑ i, |fderiv ℝ v x (planeDir d) i| ^ 2 ∂volume ≤
        C * (∫ x, ∑ i, (D.applySmooth v x i) ^ 2 ∂volume +
          ∫ x, ∑ i, v x i ^ 2 ∂volume) := by
  classical
  have hb : ∀ x : K, ∃ r > 0, closedBall (x : PlaneCoord) r ⊆ U ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ v : PlaneCoord → ι → ℝ, (∀ m : ℕ, ContDiff ℝ m v) →
      tsupport v ⊆ closedBall (x : PlaneCoord) r →
      ∫ y, gradSq v y ∂volume ≤
        C * (∫ y, ∑ i, (D.applySmooth v y i) ^ 2 ∂volume + ∫ y, ∑ i, v y i ^ 2 ∂volume) :=
    fun x => ball_estimate D hU hD (hKU x.2)
  choose r hr hrU C hC hest using hb
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : K => ball (x : PlaneCoord) (r x / 2))
    (fun _ => isOpen_ball)
    (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (half_pos (hr _))⟩)
  let χ : K → ContDiffBump (0 : ℝ) := fun _ => ⟨1, 2, one_pos, one_lt_two⟩
  let φ : ∀ x : K, ContDiffBump (x : PlaneCoord) := fun x =>
    ⟨r x / 2, r x, half_pos (hr x), half_lt_self (hr x)⟩
  -- bounds for the cutoffs
  have hbound : ∀ x : K, ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ closedBall (x : PlaneCoord) (r x),
      ∑ d : Fin 2, ∑ i, ∑ j, (fderiv ℝ (φ x) y (planeDir d) * D.A y d i j) ^ 2 ≤ M ∧
      ∑ d : Fin 2, (fderiv ℝ (φ x) y (planeDir d)) ^ 2 ≤ M := by
    intro x
    have hφ' : ∀ d : Fin 2, Continuous fun y => fderiv ℝ (φ x) y (planeDir d) := fun d =>
      (((φ x).contDiff (n := 1)).continuous_fderiv le_rfl).clm_apply continuous_const
    have h1 : ContinuousOn (fun y =>
        (∑ d : Fin 2, ∑ i, ∑ j, (fderiv ℝ (φ x) y (planeDir d) * D.A y d i j) ^ 2) +
          ∑ d : Fin 2, (fderiv ℝ (φ x) y (planeDir d)) ^ 2) (closedBall (x : PlaneCoord) (r x)) := by
      refine ContinuousOn.add ?_ ?_
      · refine continuousOn_finset_sum _ fun d _ => continuousOn_finset_sum _ fun i _ =>
          continuousOn_finset_sum _ fun j _ => ?_
        exact ((hφ' d).continuousOn.mul (((hD.1 d i j 0).continuousOn).mono (hrU x))).pow 2
      · exact continuousOn_finset_sum _ fun d _ => ((hφ' d).pow 2).continuousOn
    obtain ⟨M, hM⟩ := (isCompact_closedBall (x : PlaneCoord) (r x)).exists_bound_of_continuousOn h1
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x (mem_closedBall_self (hr x).le))
    refine ⟨M, hM0, fun y hy => ?_⟩
    have h2 := (le_abs_self _).trans (hM y hy)
    have h3 : 0 ≤ ∑ d : Fin 2, ∑ i, ∑ j, (fderiv ℝ (φ x) y (planeDir d) * D.A y d i j) ^ 2 :=
      Finset.sum_nonneg fun d _ => Finset.sum_nonneg fun i _ =>
        Finset.sum_nonneg fun j _ => sq_nonneg _
    have h4 : 0 ≤ ∑ d : Fin 2, (fderiv ℝ (φ x) y (planeDir d)) ^ 2 :=
      Finset.sum_nonneg fun d _ => sq_nonneg _
    exact ⟨by linarith, by linarith⟩
  choose M hM0 hM using hbound
  set Cs : ℝ := ∑ x ∈ t, C x * (4 * M x + 2) with hCs
  have hCs0 : 0 ≤ Cs := Finset.sum_nonneg fun x _ => by
    have h1 := hC x
    have h2 := hM0 x
    positivity
  refine ⟨Cs + 1, by linarith, fun v hv hsupp => ?_⟩
  have hsc : HasCompactSupport v := hK.of_isClosed_subset (isClosed_tsupport v) hsupp
  set F : PlaneCoord → ℝ := fun x => ∑ i, (D.applySmooth v x i) ^ 2 with hF
  set V : PlaneCoord → ℝ := fun x => ∑ i, v x i ^ 2 with hV
  have hiF : Integrable F volume := integrable_apply_sq D hU hD hK hKU hv hsupp
  have hiV : Integrable V volume := integrable_val_sq hv hsc
  set vx : K → PlaneCoord → ι → ℝ := fun x y => φ x y • v y with hvx
  have hvxs : ∀ x (m : ℕ), ContDiff ℝ m (vx x) := fun x m => ((φ x).contDiff).smul (hv m)
  have hvxt : ∀ x, tsupport (vx x) ⊆ closedBall (x : PlaneCoord) (r x) := by
    intro x
    refine (tsupport_smul_subset_left (φ x) v).trans ?_
    rw [(φ x).tsupport_eq]
  have hvxc : ∀ x, HasCompactSupport (vx x) := fun x =>
    (isCompact_closedBall (x : PlaneCoord) (r x)).of_isClosed_subset (isClosed_tsupport _) (hvxt x)
  have hderiv : ∀ x (y : PlaneCoord) (d : Fin 2), fderiv ℝ (vx x) y (planeDir d) =
      φ x y • fderiv ℝ v y (planeDir d) + fderiv ℝ (φ x) y (planeDir d) • v y := by
    intro x y d
    have h1 : DifferentiableAt ℝ (φ x) y :=
      (((φ x).contDiff (n := 1)).differentiable le_rfl) y
    have h2 : fderiv ℝ (vx x) y = _ := fderiv_smul h1 (differentiable_of_smooth hv y)
    rw [h2]
    rfl
  have hGle : ∀ y, gradSq v y ≤ ∑ x ∈ t, gradSq (vx x) y := by
    intro y
    have hnn : ∀ x ∈ t, 0 ≤ gradSq (vx x) y := fun x _ =>
      Finset.sum_nonneg fun d _ => Finset.sum_nonneg fun i _ => sq_nonneg _
    by_cases hy : y ∈ tsupport v
    swap
    · have h2 : fderiv ℝ v y = 0 := fderiv_of_not_mem_tsupport ℝ hy
      have h1 : gradSq v y = 0 := by simp [gradSq, h2]
      rw [h1]
      exact Finset.sum_nonneg hnn
    obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.1 (ht (hsupp hy))
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum hnn hxt)
    have heq : vx x =ᶠ[𝓝 y] v := by
      filter_upwards [isOpen_ball.mem_nhds hyx] with z hz
      have h1 : φ x z = 1 := (φ x).one_of_mem_closedBall (ball_subset_closedBall hz)
      simp [hvx, h1]
    simp only [gradSq, heq.fderiv_eq]
  have hiG : Integrable (gradSq v) volume := integrable_gradSq hv hsc
  have hiGx : ∀ x, Integrable (gradSq (vx x)) volume := fun x =>
    integrable_gradSq (hvxs x) (hvxc x)
  have hFx : ∀ x, ∫ y, ∑ i, (D.applySmooth (vx x) y i) ^ 2 ∂volume ≤
      ∫ y, 2 * F y + 2 * (M x * 2) * V y ∂volume := by
    intro x
    refine integral_mono (integrable_apply_sq D hU hD (isCompact_closedBall _ _) (hrU x)
      (hvxs x) (hvxt x)) ((hiF.const_mul 2).add (hiV.const_mul _)) fun y => ?_
    have hF0 : 0 ≤ F y := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hV0 : 0 ≤ V y := Finset.sum_nonneg fun i _ => sq_nonneg _
    show ∑ i, (D.applySmooth (vx x) y i) ^ 2 ≤ 2 * F y + 2 * (M x * 2) * V y
    by_cases hy : y ∈ closedBall (x : PlaneCoord) (r x)
    swap
    · have h := applySmooth_eq_zero D (v := vx x) (fun hc => hy (hvxt x hc))
      have h1 : ∑ i, (D.applySmooth (vx x) y i) ^ 2 = 0 := by simp [h]
      rw [h1]
      have e2 : 0 ≤ 2 * (M x * 2) * V y :=
        mul_nonneg (mul_nonneg zero_le_two (mul_nonneg (hM0 x) zero_le_two)) hV0
      linarith only [hF0, e2]
    set b : ι → ℝ := fun i =>
      ∑ p : Fin 2 × ι, (fderiv ℝ (φ x) y (planeDir p.1) * D.A y p.1 i p.2) * v y p.2 with hbdef
    have hsmulv : ∀ (c : ℝ) (A : Matrix ι ι ℝ) (w : ι → ℝ), A.mulVec (c • w) = c • A.mulVec w :=
      fun c A w => Matrix.mulVec_smul A c w
    have hdec : ∀ i, D.applySmooth (vx x) y i = φ x y * D.applySmooth v y i + b i := by
      intro i
      have e1 : D.applySmooth (vx x) y =
          φ x y • D.applySmooth v y +
            ∑ d : Fin 2, fderiv ℝ (φ x) y (planeDir d) • (D.A y d).mulVec (v y) := by
        unfold ChartFirstOrder.applySmooth ChartFirstOrder.onJet
        have e0 : vx x y = φ x y • v y := rfl
        simp only [hderiv, e0, Matrix.mulVec_add, hsmulv, Finset.sum_add_distrib, smul_add,
          Finset.smul_sum]
        abel
      rw [e1]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, hbdef,
        Fintype.sum_prod_type, Matrix.mulVec, dotProduct, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun j _ => by ring
    have hbsq : ∑ i, b i ^ 2 ≤ M x * 2 * V y := by
      refine (sum_mulVec_sq_le
        (fun i (p : Fin 2 × ι) => fderiv ℝ (φ x) y (planeDir p.1) * D.A y p.1 i p.2)
        (fun p => v y p.2)).trans ?_
      have h1 : ∑ i, ∑ p : Fin 2 × ι, (fderiv ℝ (φ x) y (planeDir p.1) * D.A y p.1 i p.2) ^ 2 =
          ∑ d : Fin 2, ∑ i, ∑ j, (fderiv ℝ (φ x) y (planeDir d) * D.A y d i j) ^ 2 := by
        simp only [Fintype.sum_prod_type]
        rw [Finset.sum_comm]
      have h2 : ∑ p : Fin 2 × ι, v y p.2 ^ 2 = 2 * V y := by
        rw [Fintype.sum_prod_type, Fin.sum_univ_two]
        simp only [hV]
        ring
      rw [h1, h2, mul_assoc]
      exact mul_le_mul_of_nonneg_right (hM x y hy).1 (mul_nonneg zero_le_two hV0)
    have hφ1 : φ x y ^ 2 ≤ 1 := by
      have h0 : 0 ≤ φ x y := (φ x).nonneg
      have h1 : φ x y ≤ 1 := (φ x).le_one
      nlinarith
    have h1 : ∑ i, (D.applySmooth (vx x) y i) ^ 2 ≤ 2 * F y + 2 * ∑ i, b i ^ 2 := by
      simp only [hF]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [hdec]
      have h2 : (φ x y * D.applySmooth v y i) ^ 2 ≤ (D.applySmooth v y i) ^ 2 := by
        rw [mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _) hφ1
      nlinarith [sq_nonneg (φ x y * D.applySmooth v y i - b i)]
    nlinarith
  have hVx : ∀ x, ∫ y, ∑ i, vx x y i ^ 2 ∂volume ≤ ∫ y, V y ∂volume := by
    intro x
    refine integral_mono (integrable_val_sq (hvxs x) (hvxc x)) hiV fun y => ?_
    refine Finset.sum_le_sum fun i _ => ?_
    have h0 : 0 ≤ φ x y := (φ x).nonneg
    have h1 : φ x y ≤ 1 := (φ x).le_one
    show (φ x y * v y i) ^ 2 ≤ v y i ^ 2
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
  set IF : ℝ := ∫ x, F x ∂volume with hIF
  set IV : ℝ := ∫ x, V x ∂volume with hIV
  have hIF0 : 0 ≤ IF := integral_nonneg fun x => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hIV0 : 0 ≤ IV := integral_nonneg fun x => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hone : ∀ x, ∫ y, gradSq (vx x) y ∂volume ≤
      C x * (4 * M x + 2) * (IF + IV) := by
    intro x
    have h1 := hest x (vx x) (hvxs x) (hvxt x)
    have h2 := hFx x
    rw [integral_add (hiF.const_mul 2) (hiV.const_mul _), integral_mul_left,
      integral_mul_left] at h2
    have h3 := hVx x
    have hm := hM0 x
    have hc := hC x
    refine h1.trans ?_
    have h4 : ∫ y, ∑ i, (D.applySmooth (vx x) y i) ^ 2 ∂volume + ∫ y, ∑ i, vx x y i ^ 2 ∂volume ≤
        (4 * M x + 2) * (IF + IV) := by
      refine (add_le_add h2 h3).trans ?_
      have e2 : 0 ≤ M x * IF := mul_nonneg hm hIF0
      nlinarith
    refine (mul_le_mul_of_nonneg_left h4 hc).trans (le_of_eq ?_)
    ring
  have hfinal : ∫ y, gradSq v y ∂volume ≤ Cs * (IF + IV) := by
    have h1 : ∫ y, gradSq v y ∂volume ≤ ∫ y, ∑ x ∈ t, gradSq (vx x) y ∂volume :=
      integral_mono hiG (integrable_finset_sum _ fun x _ => hiGx x) hGle
    rw [integral_finset_sum _ fun x _ => hiGx x] at h1
    refine h1.trans ((Finset.sum_le_sum fun x _ => hone x).trans (le_of_eq ?_))
    rw [hCs, ← Finset.sum_mul]
  show ∫ y, gradSq v y ∂volume ≤ (Cs + 1) * (IF + IV)
  exact hfinal.trans (mul_le_mul_of_nonneg_right (by linarith) (add_nonneg hIF0 hIV0))

end Frozen

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Coefficient

end
