import ImplicitAtlas.Impl.Full.GW.GromovLocal.Regularity.Smooth.Transform
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Data.Complex.FiniteDimensional

/-!
# One bootstrap step

A compactly supported `C¹` solution of `∂̄u = k + b (∂̄u + ∂u)` with `b` small in `C^{m,1/2}`
and `k` in `C^{m,1/2}` belongs to `C^{m+1,1/2}`.
-/

noncomputable section
open Set Metric Complex MeasureTheory Filter Topology
open scoped ContDiff

namespace ImplicitAtlas.Impl.Full.GW.GromovLocal.Regularity.Smooth

variable {n : ℕ}

/-- The Cauchy-Riemann operator. -/
def dbar (f : ℂ → Cn n) : ℂ → Cn n := fun z => (2:ℝ)⁻¹ • (pd 1 f z + I • pd I f z)

/-- The conjugate Cauchy-Riemann operator. -/
def dz (f : ℂ → Cn n) : ℂ → Cn n := fun z => (2:ℝ)⁻¹ • (pd 1 f z - I • pd I f z)

theorem two_smul_dbar (f : ℂ → Cn n) (z : ℂ) :
    pd 1 f z + I • pd I f z = (2:ℝ) • dbar f z := by
  rw [dbar, smul_smul, mul_inv_cancel₀ (two_ne_zero), one_smul]

theorem two_smul_dz (f : ℂ → Cn n) (z : ℂ) :
    pd 1 f z - I • pd I f z = (2:ℝ) • dz f z := by
  rw [dz, smul_smul, mul_inv_cancel₀ (two_ne_zero), one_smul]

theorem norm_two_smul_sq (x : Cn n) : ‖(2:ℝ) • x‖ ^ 2 = 4 * ‖x‖ ^ 2 := by
  rw [norm_smul, mul_pow, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

theorem continuous_pd {f : ℂ → Cn n} (hf : ContDiff ℝ 1 f) (e : ℂ) : Continuous (pd e f) :=
  (hf.continuous_fderiv le_rfl).clm_apply continuous_const

theorem continuous_dbar {f : ℂ → Cn n} (hf : ContDiff ℝ 1 f) : Continuous (dbar f) :=
  ((continuous_pd hf 1).add ((continuous_pd hf I).const_smul I)).const_smul (2:ℝ)⁻¹

theorem continuous_dz {f : ℂ → Cn n} (hf : ContDiff ℝ 1 f) : Continuous (dz f) :=
  ((continuous_pd hf 1).sub ((continuous_pd hf I).const_smul I)).const_smul (2:ℝ)⁻¹

theorem exists_fixed (ops : CauchyOps n) (m : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/4 ∧ ∀ (b : ℂ → Cn n →L[ℝ] Cn n) (k : ℂ → Cn n) (Ck : ℝ),
      HC (1/2) m b ε → (∀ z, 3 < ‖z‖ → b z = 0) →
      HC (1/2) m k Ck → (∀ z, 3 < ‖z‖ → k z = 0) →
      ∃ g : ℂ → Cn n, ∃ C, HC (1/2) m g C ∧ (∀ z, 3 < ‖z‖ → g z = 0) ∧
        ∀ z, g z = k z + b z (g z + ops.S g z) := by
  obtain ⟨K, hK, hS⟩ := exists_S_HC ops m
  obtain ⟨K0, hK0, hS0⟩ := ops.S_bound (1/2) 3 (by norm_num) (by norm_num) (by norm_num)
  have hden : (0:ℝ) < 2 * 2 ^ (m + 1) * (1 + K) := by positivity
  set ε : ℝ := min (1/4) (2 * 2 ^ (m + 1) * (1 + K))⁻¹ with hε
  have hε0 : 0 < ε := lt_min (by norm_num) (inv_pos.2 hden)
  have hq : 2 ^ (m + 1) * ε * (1 + K) ≤ 1/2 := by
    have h1 : ε ≤ (2 * 2 ^ (m + 1) * (1 + K))⁻¹ := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_right h1 hden.le
    rw [inv_mul_cancel₀ hden.ne'] at h2
    nlinarith
  refine ⟨ε, hε0, min_le_left _ _, fun b k Ck hb hbs hk hks => ?_⟩
  have hCk : 0 ≤ Ck := hk.holBd.nonneg
  let w : ℕ → ℂ → Cn n := Nat.rec (fun _ => 0) fun _ v z => k z + b z (v z + ops.S v z)
  have hw0 : w 0 = fun _ => 0 := rfl
  have hws : ∀ j z, w (j + 1) z = k z + b z (w j z + ops.S (w j) z) := fun j z => rfl
  have hsupp : ∀ j z, 3 < ‖z‖ → w j z = 0 := by
    intro j z hz
    cases j with
    | zero => rfl
    | succ j => rw [hws, hks z hz, hbs z hz, ContinuousLinearMap.zero_apply, add_zero]
  have adm : ∀ (v : ℂ → Cn n) (C : ℝ), HC (1/2) m v C → (∀ z, 3 < ‖z‖ → v z = 0) →
      Adm (1/2) v C 3 := fun v C hv hvs =>
    adm_of (by norm_num) (by norm_num) (by norm_num) hv.holBd hvs
  -- the product with `b`
  have hmul : ∀ (v : ℂ → Cn n) (C : ℝ), HC (1/2) m v C → (∀ z, 3 < ‖z‖ → v z = 0) →
      HC (1/2) m (fun z => b z (v z + ops.S v z)) (C / 2) := by
    intro v C hv hvs
    have hC := hv.holBd.nonneg
    have h1 := hv.add (hS v C hv hvs)
    have h2 := HC.bilin (ContinuousLinearMap.id ℝ (Cn n →L[ℝ] Cn n)) hb h1
    refine HC.mono (D := C / 2) h2 ?_
    have hid : ‖ContinuousLinearMap.id ℝ (Cn n →L[ℝ] Cn n)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have h3 : 2 ^ (m + 1) * ‖ContinuousLinearMap.id ℝ (Cn n →L[ℝ] Cn n)‖ * ε * (C + K * C) ≤
        2 ^ (m + 1) * 1 * ε * (C + K * C) := by
      have : 0 ≤ C + K * C := by positivity
      gcongr
    refine h3.trans ?_
    have h4 := mul_le_mul_of_nonneg_right hq hC
    nlinarith
  -- the increments
  let δ : ℕ → ℂ → Cn n := fun j z => w (j + 1) z - w j z
  have hδs : ∀ j z, 3 < ‖z‖ → δ j z = 0 := fun j z hz => by
    show w (j + 1) z - w j z = 0
    rw [hsupp (j+1) z hz, hsupp j z hz, sub_zero]
  have hwHC : ∀ j, ∃ C, HC (1/2) m (w j) C := by
    intro j
    induction j with
    | zero => exact ⟨0, HC.zero m le_rfl⟩
    | succ j ih =>
      obtain ⟨C, hC⟩ := ih
      exact ⟨_, hk.add (hmul _ C hC (hsupp j))⟩
  have hS00 : ∀ z, ops.S (fun _ => (0 : Cn n)) z = 0 := by
    intro z
    have := ops.S_smul (adm k Ck hk hks) 0 z
    simpa only [zero_smul] using this
  have hδ : ∀ j, HC (1/2) m (δ j) (Ck * (1/2) ^ j) := by
    intro j
    induction j with
    | zero =>
      have e : δ 0 = k := by
        funext z
        show k z + b z (0 + ops.S (fun _ => 0) z) - 0 = k z
        rw [hS00, add_zero, map_zero, add_zero, sub_zero]
      rw [e, pow_zero, mul_one]
      exact hk
    | succ j ih =>
      have e : δ (j + 1) = fun z => b z (δ j z + ops.S (δ j) z) := by
        funext z
        obtain ⟨C1, h1⟩ := hwHC (j + 1)
        obtain ⟨C0, h0⟩ := hwHC j
        have hsub : ops.S (δ j) z = ops.S (w (j + 1)) z - ops.S (w j) z :=
          ops.S_sub (adm _ _ h1 (hsupp (j+1))) (adm _ _ h0 (hsupp j)) z
        show w (j + 2) z - w (j + 1) z = b z ((w (j + 1) z - w j z) + ops.S (δ j) z)
        rw [hws (j + 1), hsub, add_sub_add_left_eq_sub, ← map_sub]
        congr 1
        rw [hws j]
        abel
      rw [e]
      refine (hmul _ _ ih (hδs j)).mono (le_of_eq ?_)
      rw [pow_succ]
      ring
  obtain ⟨g, hg, hgl⟩ := exists_HC_limit m w 0 Ck (by rw [hw0]; exact HC.zero m le_rfl) hCk hδ
  have hpow : Tendsto (fun j : ℕ => (1/2 : ℝ) ^ j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hgs : ∀ z, 3 < ‖z‖ → g z = 0 := by
    intro z hz
    have h1 : ∀ j, ‖g z‖ ≤ 2 * Ck * (1/2) ^ j := fun j => by
      have := (hgl j).bound z
      rwa [hsupp j z hz, zero_sub, norm_neg] at this
    have h2 := hpow.const_mul (2 * Ck)
    rw [mul_zero] at h2
    exact norm_le_zero_iff.1 (ge_of_tendsto' h2 h1)
  refine ⟨g, _, hg, hgs, fun z => ?_⟩
  have hga := adm g _ hg hgs
  have hbound : ∀ j : ℕ, ‖g z - (k z + b z (g z + ops.S g z))‖ ≤
      2 * Ck * (1/2) ^ (j + 1) + ε * (2 * Ck * (1/2) ^ j + K0 * (2 * Ck * (1/2) ^ j)) := by
    intro j
    obtain ⟨Cj, hj⟩ := hwHC j
    have hja := adm _ _ hj (hsupp j)
    have hdiff : Adm (1/2) (fun x => w j x - g x) (2 * Ck * (1/2) ^ j) 3 :=
      adm_of (by norm_num) (by norm_num) (by norm_num) (hgl j) fun x hx => by
        rw [hsupp j x hx, hgs x hx, sub_zero]
    have hSd := (hS0 _ _ hdiff).bound z
    rw [ops.S_sub hja hga] at hSd
    have e : g z - (k z + b z (g z + ops.S g z)) =
        -(w (j + 1) z - g z) + b z ((w j z - g z) + (ops.S (w j) z - ops.S g z)) := by
      rw [hws, map_add, map_add, map_add, map_sub, map_sub]
      abel
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_neg]; exact (hgl (j + 1)).bound z
    · refine (b z).le_of_opNorm_le_of_le (hb.holBd.bound z) ?_
      exact (norm_add_le _ _).trans (add_le_add ((hgl j).bound z) hSd)
  have hlim : Tendsto (fun j : ℕ => 2 * Ck * (1/2) ^ (j + 1) +
      ε * (2 * Ck * (1/2) ^ j + K0 * (2 * Ck * (1/2) ^ j))) atTop (𝓝 0) := by
    have h1 := (hpow.comp (tendsto_add_atTop_nat 1)).const_mul (2 * Ck)
    have h2 := hpow.const_mul (2 * Ck)
    have h3 := h1.add ((h2.add (h2.const_mul K0)).const_mul ε)
    simpa only [mul_zero, add_zero, Function.comp] using h3
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto' hlim hbound))

theorem exists_bump : ∃ η : ℂ → ℝ, ContDiff ℝ 1 η ∧ ∃ L : ℝ, 0 ≤ L ∧
    (∀ y e : ℂ, ‖e‖ = 1 → |fderiv ℝ η y e| ≤ L) ∧
    (∀ y : ℂ, ‖y‖ < 1 → η y = 1 ∧ fderiv ℝ η y = 0) ∧
    (∀ y : ℂ, 2 < ‖y‖ → fderiv ℝ η y = 0 ∧ η y = 0) := by
  let η : ContDiffBump (0:ℂ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hη : ContDiff ℝ 1 η := η.contDiff
  obtain ⟨L0, hL0⟩ := (η.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (hη.continuous_fderiv le_rfl)
  refine ⟨η, hη, max L0 0, le_max_right _ _, fun y e he1 => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · have h1 := (fderiv ℝ η y).le_opNorm e
    rw [he1, mul_one, Real.norm_eq_abs] at h1
    exact h1.trans ((hL0 y).trans (le_max_left _ _))
  · have h1 : ∀ x : ℂ, ‖x‖ < 1 → η x = 1 := fun x hx =>
      η.one_of_mem_closedBall (by rw [mem_closedBall, dist_zero_right]; exact hx.le)
    have h2 : (η : ℂ → ℝ) =ᶠ[𝓝 y] fun _ => 1 :=
      Filter.mem_of_superset ((isOpen_lt continuous_norm continuous_const).mem_nhds hy) h1
    exact ⟨h1 y hy, by rw [h2.fderiv_eq]; simp⟩
  · have h1 : ∀ x : ℂ, 2 < ‖x‖ → η x = 0 := fun x hx =>
      η.zero_of_le_dist (by rw [dist_zero_right]; exact hx.le)
    have h2 : (η : ℂ → ℝ) =ᶠ[𝓝 y] fun _ => 0 :=
      Filter.mem_of_superset ((isOpen_lt continuous_const continuous_norm).mem_nhds hy) h1
    exact ⟨by rw [h2.fderiv_eq]; simp, h1 y hy⟩

theorem pd_cutoff {η : ℂ → ℝ} (hη : ContDiff ℝ 1 η) {D : ℂ → Cn n} (hD : ContDiff ℝ 1 D)
    (R : ℝ) (e z : ℂ) :
    pd e (fun x => η (R⁻¹ • x) • D x) z =
      η (R⁻¹ • z) • pd e D z + (R⁻¹ * fderiv ℝ η (R⁻¹ • z) e) • D z := by
  have h1 : HasFDerivAt (fun x : ℂ => η (R⁻¹ • x)) ((fderiv ℝ η (R⁻¹ • z)).comp
      (R⁻¹ • ContinuousLinearMap.id ℝ ℂ)) z :=
    (hη.differentiable le_rfl _).hasFDerivAt.comp z ((hasFDerivAt_id z).const_smul R⁻¹)
  have h2 := h1.smul (hD.differentiable le_rfl z).hasFDerivAt
  simp only [pd]
  rw [h2.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_id', id_eq, ContinuousLinearMap.map_smul, smul_eq_mul]

theorem integral_sq_le_of_ball {E : ℂ → Cn n} (hEc : Continuous E) {r c : ℝ} (hr : 0 ≤ r)
    (hb : ∀ z, ‖E z‖ ^ 2 ≤ (closedBall (0:ℂ) r).indicator (fun _ => c ^ 2) z) :
    Integrable (fun z => ‖E z‖ ^ 2) ∧
      ∫ z, ‖E z‖ ^ 2 ≤ r ^ 2 * (volume (ball (0:ℂ) 1)).toReal * c ^ 2 := by
  have hEs : ∀ z : ℂ, z ∉ closedBall (0:ℂ) r → ‖E z‖ ^ 2 = 0 := by
    intro z hz
    refine le_antisymm ((hb z).trans (le_of_eq ?_)) (sq_nonneg _)
    exact indicator_of_not_mem hz _
  have hEint : Integrable (fun z => ‖E z‖ ^ 2) :=
    (hEc.norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_closedBall _ _) hEs)
  have hi : Integrable ((closedBall (0:ℂ) r).indicator (fun _ => c ^ 2)) :=
    (integrableOn_const.2 (Or.inr measure_closedBall_lt_top)).integrable_indicator
      measurableSet_closedBall
  refine ⟨hEint, (integral_mono hEint hi hb).trans_eq ?_⟩
  rw [integral_indicator_const _ measurableSet_closedBall,
    Measure.addHaar_closedBall volume (0:ℂ) hr, Complex.finrank_real_complex, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

theorem exists_cutoff_estimate (ops : CauchyOps n) {D : ℂ → Cn n} (hD : ContDiff ℝ 1 D)
    (hds : ∀ z, 3 < ‖z‖ → dbar D z = 0) {K : ℝ} (hK : 0 ≤ K)
    (hDdec : ∀ z : ℂ, 6 ≤ ‖z‖ → ‖D z‖ ≤ K / ‖z‖) :
    ∃ C : ℝ, ∀ R : ℝ, 6 ≤ R → ∃ I : ℝ, 0 ≤ I ∧ I ≤ C / R ^ 2 ∧
      ∀ ρ : ℝ, ρ < R → 4 * (∫ z in closedBall (0:ℂ) ρ, ‖dz D z‖ ^ 2) ≤
        4 * (∫ z, ‖dbar D z‖ ^ 2) + I := by
  obtain ⟨η, hη, L, hL, hηb, hη1, hη2⟩ := exists_bump
  set V1 := (volume (ball (0:ℂ) 1)).toReal with hV1
  have hV10 : 0 ≤ V1 := ENNReal.toReal_nonneg
  refine ⟨16 * V1 * L ^ 2 * K ^ 2, fun R hR => ?_⟩
  have hR0 : 0 < R := by linarith
  set DR : ℂ → Cn n := fun z => η (R⁻¹ • z) • D z with hDR
  have hη'c : ContDiff ℝ 1 (fun z : ℂ => η (R⁻¹ • z)) := hη.comp (contDiff_const_smul R⁻¹)
  have hDRc : ContDiff ℝ 1 DR := hη'c.smul hD
  have hnorm : ∀ z : ℂ, ‖R⁻¹ • z‖ = ‖z‖ / R := fun z => by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hR0.le, inv_mul_eq_div]
  have hin : ∀ z : ℂ, ‖z‖ < R → η (R⁻¹ • z) = 1 ∧ fderiv ℝ η (R⁻¹ • z) = 0 := by
    intro z hz
    exact hη1 _ (by rw [hnorm, div_lt_one hR0]; exact hz)
  have hout : ∀ z : ℂ, 2 * R < ‖z‖ → fderiv ℝ η (R⁻¹ • z) = 0 ∧ η (R⁻¹ • z) = 0 := by
    intro z hz
    exact hη2 _ (by rw [hnorm, lt_div_iff₀ hR0]; exact hz)
  have hDRcs : HasCompactSupport DR :=
    HasCompactSupport.intro (isCompact_closedBall (0:ℂ) (2 * R)) fun z hz => by
      rw [mem_closedBall, dist_zero_right, not_le] at hz
      show η (R⁻¹ • z) • D z = 0
      rw [(hout z hz).2, zero_smul]
  set a : ℂ → ℂ → ℝ := fun e z => R⁻¹ * fderiv ℝ η (R⁻¹ • z) e with ha
  have hpdR : ∀ e z : ℂ, pd e DR z = η (R⁻¹ • z) • pd e D z + a e z • D z :=
    fun e z => pd_cutoff hη hD R e z
  set E : ℂ → Cn n := fun z => a 1 z • D z + I • (a I z • D z) with hE
  have hplus : ∀ z, pd 1 DR z + I • pd I DR z = η (R⁻¹ • z) • ((2:ℝ) • dbar D z) + E z := by
    intro z
    rw [← two_smul_dbar, hpdR, hpdR, hE]
    simp only
    rw [smul_add I, smul_comm I (η (R⁻¹ • z)), smul_add (η (R⁻¹ • z))]
    abel
  have hminus : ∀ z, ‖z‖ < R → pd 1 DR z - I • pd I DR z = (2:ℝ) • dz D z := by
    intro z hz
    have h0 : ∀ e : ℂ, a e z = 0 := fun e => by
      show R⁻¹ * fderiv ℝ η (R⁻¹ • z) e = 0
      rw [(hin z hz).2, ContinuousLinearMap.zero_apply, mul_zero]
    rw [← two_smul_dz, hpdR, hpdR]
    simp only [h0, (hin z hz).1, one_smul, zero_smul, add_zero]
  have hEin : ∀ z : ℂ, ‖z‖ < R → E z = 0 := by
    intro z hz
    have h0 : ∀ e : ℂ, a e z = 0 := fun e => by
      show R⁻¹ * fderiv ℝ η (R⁻¹ • z) e = 0
      rw [(hin z hz).2, ContinuousLinearMap.zero_apply, mul_zero]
    simp only [hE, h0, zero_smul, smul_zero, add_zero]
  set c := 2 * L * K / R ^ 2 with hc
  have hc0 : 0 ≤ c := by positivity
  have hEb : ∀ z, ‖E z‖ ^ 2 ≤ (closedBall (0:ℂ) (2 * R)).indicator (fun _ => c ^ 2) z := by
    intro z
    by_cases h1 : ‖z‖ < R
    · rw [hEin z h1, norm_zero, zero_pow two_ne_zero]
      exact indicator_nonneg (fun _ _ => sq_nonneg _) _
    by_cases h2 : ‖z‖ ≤ 2 * R
    swap
    · have h0 : ∀ e : ℂ, a e z = 0 := fun e => by
        show R⁻¹ * fderiv ℝ η (R⁻¹ • z) e = 0
        rw [(hout z (not_le.1 h2)).1, ContinuousLinearMap.zero_apply, mul_zero]
      have : E z = 0 := by simp only [hE, h0, zero_smul, smul_zero, add_zero]
      rw [this, norm_zero, zero_pow two_ne_zero]
      exact indicator_nonneg (fun _ _ => sq_nonneg _) _
    rw [indicator_of_mem (by rwa [mem_closedBall, dist_zero_right])]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    have hz : R ≤ ‖z‖ := not_lt.1 h1
    have hDz : ‖D z‖ ≤ K / R :=
      (hDdec z (hR.trans hz)).trans (div_le_div_of_nonneg_left hK hR0 hz)
    have hterm : ∀ e : ℂ, ‖e‖ = 1 → ‖a e z • D z‖ ≤ L * K / R ^ 2 := by
      intro e he1
      rw [norm_smul, Real.norm_eq_abs]
      have h3 : |a e z| ≤ R⁻¹ * L := by
        show |R⁻¹ * fderiv ℝ η (R⁻¹ • z) e| ≤ _
        rw [abs_mul, abs_of_pos (inv_pos.2 hR0)]
        exact mul_le_mul_of_nonneg_left (hηb _ _ he1) (inv_nonneg.2 hR0.le)
      refine (mul_le_mul h3 hDz (norm_nonneg _) (by positivity)).trans_eq ?_
      rw [inv_mul_eq_div, div_mul_div_comm, ← pow_two]
    have h4 := hterm 1 norm_one
    have h5 : ‖I • (a I z • D z)‖ ≤ L * K / R ^ 2 := by
      rw [norm_smul, Complex.norm_eq_abs, Complex.abs_I, one_mul]
      exact hterm I (by rw [Complex.norm_eq_abs, Complex.abs_I])
    refine (norm_add_le _ _).trans ((add_le_add h4 h5).trans_eq ?_)
    rw [hc]
    ring
  have hdc : Continuous (dbar D) := continuous_dbar hD
  have hEc : Continuous E := by
    have e : E = fun z => (pd 1 DR z + I • pd I DR z) - η (R⁻¹ • z) • ((2:ℝ) • dbar D z) := by
      funext z
      rw [hplus]
      abel
    rw [e]
    exact ((continuous_pd hDRc 1).add ((continuous_pd hDRc I).const_smul I)).sub
      (hη'c.continuous.smul (hdc.const_smul (2:ℝ)))
  obtain ⟨hEint, hEI⟩ := integral_sq_le_of_ball hEc (by positivity : (0:ℝ) ≤ 2 * R) hEb
  refine ⟨∫ z, ‖E z‖ ^ 2, integral_nonneg fun z => sq_nonneg _, hEI.trans_eq ?_,
    fun ρ hρ => ?_⟩
  · rw [← hV1, hc]
    have hR2 : R ≠ 0 := hR0.ne'
    field_simp
    ring
  have hl2 := ops.l2 DR hDRc hDRcs
  have hsq : ∀ z, ‖pd 1 DR z + I • pd I DR z‖ ^ 2 = 4 * ‖dbar D z‖ ^ 2 + ‖E z‖ ^ 2 := by
    intro z
    rw [hplus]
    by_cases h1 : ‖z‖ ≤ 3
    · have h2 : ‖z‖ < R := by linarith
      rw [(hin z h2).1, hEin z h2, one_smul, add_zero, norm_zero, zero_pow two_ne_zero,
        add_zero, norm_two_smul_sq]
    · rw [hds z (not_le.1 h1), smul_zero, smul_zero, zero_add, norm_zero, zero_pow two_ne_zero,
        mul_zero, zero_add]
  have hdint : Integrable (fun z => ‖dbar D z‖ ^ 2) :=
    (hdc.norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_closedBall (0:ℂ) 3) fun z hz => by
        rw [mem_closedBall, dist_zero_right, not_le] at hz
        rw [hds z hz, norm_zero, zero_pow two_ne_zero])
  have hplusI : ∫ z, ‖pd 1 DR z + I • pd I DR z‖ ^ 2 =
      4 * (∫ z, ‖dbar D z‖ ^ 2) + ∫ z, ‖E z‖ ^ 2 := by
    rw [integral_congr_ae (Eventually.of_forall hsq), integral_add (hdint.const_mul 4) hEint,
      integral_mul_left]
  have hmint : Integrable (fun z => ‖pd 1 DR z - I • pd I DR z‖ ^ 2) := by
    refine (((continuous_pd hDRc 1).sub ((continuous_pd hDRc I).const_smul I)).norm.pow
      2).integrable_of_hasCompactSupport ?_
    have h1 : ∀ e : ℂ, HasCompactSupport (pd e DR) := fun e => hasCompactSupport_pd hDRcs e
    exact (h1 1).comp₂_left (h1 I) (m := fun x y : Cn n => ‖x - I • y‖ ^ 2) (by simp)
  have hlow : 4 * (∫ z in closedBall (0:ℂ) ρ, ‖dz D z‖ ^ 2) ≤
      ∫ z, ‖pd 1 DR z - I • pd I DR z‖ ^ 2 := by
    refine le_trans (le_of_eq ?_) (setIntegral_le_integral (s := closedBall (0:ℂ) ρ) hmint
      (Eventually.of_forall fun z => sq_nonneg _))
    rw [← integral_mul_left]
    refine setIntegral_congr_fun measurableSet_closedBall fun z hz => ?_
    rw [mem_closedBall, dist_zero_right] at hz
    show 4 * ‖dz D z‖ ^ 2 = ‖pd 1 DR z - I • pd I DR z‖ ^ 2
    rw [hminus z (lt_of_le_of_lt hz hρ), norm_two_smul_sq]
  rwa [← hl2, hplusI] at hlow

theorem integrable_dbar_sq {D : ℂ → Cn n} (hD : ContDiff ℝ 1 D)
    (hds : ∀ z, 3 < ‖z‖ → dbar D z = 0) : Integrable (fun z => ‖dbar D z‖ ^ 2) :=
  ((continuous_dbar hD).norm.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall (0:ℂ) 3) fun z hz => by
      rw [mem_closedBall, dist_zero_right, not_le] at hz
      rw [hds z hz, norm_zero, zero_pow two_ne_zero])

theorem integrableOn_dz_sq {D : ℂ → Cn n} (hD : ContDiff ℝ 1 D) (ρ : ℝ) :
    IntegrableOn (fun z => ‖dz D z‖ ^ 2) (closedBall (0:ℂ) ρ) :=
  ((continuous_dz hD).norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)

theorem contraction_integral {ε : ℝ}
    {b : ℂ → Cn n →L[ℝ] Cn n} {D : ℂ → Cn n}
    (hbε : ∀ z, ‖b z‖ ≤ ε) (hD : ContDiff ℝ 1 D)
    (hfix : ∀ z, dbar D z = b z (dbar D z + dz D z))
    (hds : ∀ z, 3 < ‖z‖ → dbar D z = 0) :
    ∫ z, ‖dbar D z‖ ^ 2 ≤ 2 * ε ^ 2 * (∫ z, ‖dbar D z‖ ^ 2) +
      2 * ε ^ 2 * (∫ z in closedBall (0:ℂ) 3, ‖dz D z‖ ^ 2) := by
  have hdint := integrable_dbar_sq hD hds
  have hz0 : ∫ z in closedBall (0:ℂ) 3, ‖dbar D z‖ ^ 2 = ∫ z, ‖dbar D z‖ ^ 2 :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      rw [mem_closedBall, dist_zero_right, not_le] at hz
      rw [hds z hz, norm_zero, zero_pow two_ne_zero]
  have i1 : IntegrableOn (fun z => 2 * ε ^ 2 * ‖dbar D z‖ ^ 2) (closedBall (0:ℂ) 3) :=
    hdint.integrableOn.const_mul _
  have i2 : IntegrableOn (fun z => 2 * ε ^ 2 * ‖dz D z‖ ^ 2) (closedBall (0:ℂ) 3) :=
    (integrableOn_dz_sq hD 3).const_mul _
  have h : ∫ z in closedBall (0:ℂ) 3, ‖dbar D z‖ ^ 2 ≤ ∫ z in closedBall (0:ℂ) 3,
      (2 * ε ^ 2 * ‖dbar D z‖ ^ 2 + 2 * ε ^ 2 * ‖dz D z‖ ^ 2) := by
    refine setIntegral_mono_on hdint.integrableOn (i1.add i2) measurableSet_closedBall
      fun z _ => ?_
    have h5 : ‖dbar D z‖ ≤ ε * (‖dbar D z‖ + ‖dz D z‖) := by
      conv_lhs => rw [hfix z]
      exact (b z).le_of_opNorm_le_of_le (hbε z) (norm_add_le _ _)
    have h6 := pow_le_pow_left₀ (norm_nonneg _) h5 2
    rw [mul_pow] at h6
    have h7 := mul_le_mul_of_nonneg_left (add_sq_le (a := ‖dbar D z‖) (b := ‖dz D z‖))
      (sq_nonneg ε)
    linarith
  rw [integral_add i1 i2, integral_mul_left, integral_mul_left, hz0] at h
  exact h

theorem eq_zero_of_integral_sq {f : ℂ → Cn n} (hf : Continuous f) {ρ : ℝ}
    (hi : IntegrableOn (fun z => ‖f z‖ ^ 2) (closedBall (0:ℂ) ρ))
    (h : ∫ z in closedBall (0:ℂ) ρ, ‖f z‖ ^ 2 ≤ 0) : ∀ z : ℂ, ‖z‖ < ρ → f z = 0 := by
  intro z hz
  have hI : ∫ z in closedBall (0:ℂ) ρ, ‖f z‖ ^ 2 = 0 :=
    le_antisymm h (integral_nonneg fun z => sq_nonneg _)
  have h1 := (integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg _) hi).1 hI
  have h2 : (fun z => ‖f z‖ ^ 2) =ᵐ[volume.restrict (ball (0:ℂ) ρ)] fun _ => (0:ℝ) :=
    ae_restrict_of_ae_restrict_of_subset ball_subset_closedBall h1
  have h3 : EqOn (fun z => ‖f z‖ ^ 2) (fun _ => (0:ℝ)) (ball (0:ℂ) ρ) :=
    Measure.eqOn_open_of_ae_eq h2 isOpen_ball (hf.norm.pow 2).continuousOn continuousOn_const
  have h6 : ‖f z‖ ^ 2 = 0 := h3 (by rwa [mem_ball, dist_zero_right])
  exact norm_eq_zero.1 (pow_eq_zero h6)

theorem eq_zero_of_dbar_dz {D : ℂ → Cn n} (hD : ContDiff ℝ 1 D) (hd0 : ∀ z, dbar D z = 0)
    (he0 : ∀ z, dz D z = 0) {K : ℝ} (hDdec : ∀ z : ℂ, 6 ≤ ‖z‖ → ‖D z‖ ≤ K / ‖z‖) :
    ∀ z, D z = 0 := by
  have hfd : ∀ z, fderiv ℝ D z = 0 := by
    intro z
    have h1 : pd 1 D z + I • pd I D z = 0 := by rw [two_smul_dbar, hd0, smul_zero]
    have h2 : pd 1 D z - I • pd I D z = 0 := by rw [two_smul_dz, he0, smul_zero]
    have h3 : pd 1 D z = 0 := by
      have : (2:ℝ) • pd 1 D z = 0 := by
        have h4 := congrArg₂ (· + ·) h1 h2
        simp only [add_zero] at h4
        rw [← h4, two_smul]
        abel
      exact (smul_eq_zero.1 this).resolve_left two_ne_zero
    have h5 : pd I D z = 0 := by
      rw [h3, zero_add] at h1
      exact (smul_eq_zero.1 h1).resolve_left I_ne_zero
    rw [fderiv_eq_assemble D z, h3, h5]
    refine ContinuousLinearMap.ext fun h => ?_
    rw [assemble_apply, smul_zero, smul_zero, add_zero, ContinuousLinearMap.zero_apply]
  have hconst : ∀ z, D z = D 0 := fun z =>
    is_const_of_fderiv_eq_zero (hD.differentiable le_rfl) hfd z 0
  have hD0 : D 0 = 0 := by
    refine norm_le_zero_iff.1 (ge_of_tendsto (tendsto_id.const_div_atTop K) ?_)
    filter_upwards [eventually_ge_atTop (6:ℝ)] with t ht
    have h1 : ‖(t:ℂ)‖ = t := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have h2 := hDdec (t:ℂ) (by rw [h1]; exact ht)
    rwa [hconst, h1] at h2
  exact fun z => (hconst z).trans hD0

theorem arith_dbar {A J I B ε : ℝ} (hA : 0 ≤ A) (hJ : 0 ≤ J) (hI : 0 ≤ I) (hIB : I ≤ B)
    (h4 : A ≤ 2 * ε ^ 2 * A + 2 * ε ^ 2 * J) (h3 : 4 * J ≤ 4 * A + I) (hε : 2 * ε ^ 2 ≤ 1/8) :
    A ≤ B := by
  have h8 := mul_le_mul_of_nonneg_right hε (add_nonneg hA hJ)
  linarith

theorem arith_dz {A J I B : ℝ} (hA : A ≤ 0) (hI : 0 ≤ I) (hIB : I ≤ B)
    (h3 : 4 * J ≤ 4 * A + I) : J ≤ B := by linarith

theorem eq_zero_of_dbar (ops : CauchyOps n) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1/4)
    {b : ℂ → Cn n →L[ℝ] Cn n} {D : ℂ → Cn n}
    (hbε : ∀ z, ‖b z‖ ≤ ε) (hbs : ∀ z, 3 < ‖z‖ → b z = 0) (hD : ContDiff ℝ 1 D)
    (hfix : ∀ z, dbar D z = b z (dbar D z + dz D z))
    {K : ℝ} (hK : 0 ≤ K) (hDdec : ∀ z : ℂ, 6 ≤ ‖z‖ → ‖D z‖ ≤ K / ‖z‖) : ∀ z, D z = 0 := by
  have hds : ∀ z, 3 < ‖z‖ → dbar D z = 0 := fun z hz => by
    rw [hfix z, hbs z hz, ContinuousLinearMap.zero_apply]
  obtain ⟨C, main⟩ := exists_cutoff_estimate ops hD hds hK hDdec
  have hlim : Tendsto (fun R : ℝ => C / R ^ 2) atTop (𝓝 0) :=
    (tendsto_pow_atTop (two_ne_zero)).const_div_atTop _
  have h4 := contraction_integral hbε hD hfix hds
  have hε2 : 2 * ε ^ 2 ≤ 1/8 := by
    have := pow_le_pow_left₀ hε0 hε 2
    norm_num at this ⊢
    linarith only [this]
  have hI0 : 0 ≤ ∫ z, ‖dbar D z‖ ^ 2 := integral_nonneg fun z => sq_nonneg _
  have hJ0 : ∀ ρ : ℝ, 0 ≤ ∫ z in closedBall (0:ℂ) ρ, ‖dz D z‖ ^ 2 := fun ρ =>
    integral_nonneg fun z => sq_nonneg _
  have hI' : ∫ z, ‖dbar D z‖ ^ 2 ≤ 0 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop (6:ℝ)] with R hR
    obtain ⟨I, hI, h1, h2⟩ := main R hR
    exact arith_dbar hI0 (hJ0 3) hI h1 h4 (h2 3 (lt_of_lt_of_le (by norm_num) hR)) hε2
  have hd0 : ∀ z, dbar D z = 0 := by
    intro z
    have i := integrable_dbar_sq hD hds
    have h5 : ∫ z in closedBall (0:ℂ) (‖z‖ + 1), ‖dbar D z‖ ^ 2 ≤ ∫ z, ‖dbar D z‖ ^ 2 :=
      setIntegral_le_integral i (Eventually.of_forall fun z => sq_nonneg _)
    exact eq_zero_of_integral_sq (continuous_dbar hD) i.integrableOn (le_trans h5 hI') z
      (lt_add_one _)
  have he0 : ∀ z, dz D z = 0 := by
    intro z
    have h5 : ∫ w in closedBall (0:ℂ) (‖z‖ + 1), ‖dz D w‖ ^ 2 ≤ 0 := by
      refine ge_of_tendsto hlim ?_
      filter_upwards [eventually_ge_atTop (6:ℝ), eventually_gt_atTop (‖z‖ + 1)] with R hR hR'
      obtain ⟨I, hI, h1, h2⟩ := main R hR
      exact arith_dz hI' hI h1 (h2 _ hR')
    exact eq_zero_of_integral_sq (continuous_dz hD) (integrableOn_dz_sq hD _) h5 z
      (lt_add_one _)
  exact eq_zero_of_dbar_dz hD hd0 he0 hDdec

theorem eq_T (ops : CauchyOps n) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1/4)
    {b : ℂ → Cn n →L[ℝ] Cn n} {k u g : ℂ → Cn n}
    (hbε : ∀ z, ‖b z‖ ≤ ε) (hbs : ∀ z, 3 < ‖z‖ → b z = 0)
    {β C : ℝ} (hg : Adm β g C 3) (hu : ContDiff ℝ 1 u) (hus : ∀ z, 3 < ‖z‖ → u z = 0)
    (hequ : ∀ z, dbar u z = k z + b z (dbar u z + dz u z))
    (heqg : ∀ z, g z = k z + b z (g z + ops.S g z)) : u = ops.T g := by
  set D : ℂ → Cn n := fun z => u z - ops.T g z with hDdef
  have hT := ops.contDiff hg
  have hD : ContDiff ℝ 1 D := hu.sub hT
  have hpd : ∀ (e z : ℂ), pd e D z = pd e u z - pd e (ops.T g) z := fun e z =>
    congrFun (pd_sub e (hu.differentiable le_rfl) (hT.differentiable le_rfl)) z
  have hII : ∀ x : Cn n, I • I • x = -x := fun x => by rw [smul_smul, I_mul_I, neg_one_smul]
  have hd : ∀ z, dbar D z = dbar u z - g z := by
    intro z
    simp only [dbar]
    rw [hpd, hpd, ops.pd_one hg, ops.pd_I hg, smul_sub I (pd I u z), hII]
    module
  have he : ∀ z, dz D z = dz u z - ops.S g z := by
    intro z
    simp only [dz]
    rw [hpd, hpd, ops.pd_one hg, ops.pd_I hg, smul_sub I (pd I u z), hII]
    module
  have hfix : ∀ z, dbar D z = b z (dbar D z + dz D z) := by
    intro z
    have e : (dbar u z - g z) + (dz u z - ops.S g z) =
        (dbar u z + dz u z) - (g z + ops.S g z) := by abel
    rw [hd, he, e, ContinuousLinearMap.map_sub]
    have h1 := congrArg₂ (fun x y : Cn n => x - y) (hequ z) (heqg z)
    simp only [add_sub_add_left_eq_sub] at h1
    exact h1
  obtain ⟨K1, hK1⟩ := ops.decay hg
  have hDdec : ∀ z : ℂ, 6 ≤ ‖z‖ → ‖D z‖ ≤ max K1 0 / ‖z‖ := by
    intro z hz
    have h1 := (hK1 z (by linarith)).1
    have h2 : D z = -ops.T g z := by
      show u z - ops.T g z = _
      rw [hus z (by linarith), zero_sub]
    rw [h2, norm_neg]
    exact h1.trans (div_le_div_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have h0 := eq_zero_of_dbar ops hε0 hε hbε hbs hD hfix (le_max_right K1 0) hDdec
  funext z
  exact sub_eq_zero.1 (h0 z)

/-- One step of the bootstrap. -/
theorem exists_step (ops : CauchyOps n) (m : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (b : ℂ → Cn n →L[ℝ] Cn n) (k u : ℂ → Cn n) (Ck : ℝ),
      HC (1/2) m b ε → (∀ z, 3 < ‖z‖ → b z = 0) →
      HC (1/2) m k Ck → (∀ z, 3 < ‖z‖ → k z = 0) →
      ContDiff ℝ 1 u → (∀ z, 3 < ‖z‖ → u z = 0) →
      (∀ z, dbar u z = k z + b z (dbar u z + dz u z)) →
      ∃ C, HC (1/2) (m + 1) u C := by
  obtain ⟨ε, hε0, hε, hfix⟩ := exists_fixed ops m
  obtain ⟨K, hK, hS⟩ := exists_S_HC ops m
  refine ⟨ε, hε0, fun b k u Ck hb hbs hk hks hu hus hequ => ?_⟩
  obtain ⟨g, Cg, hg, hgs, heqg⟩ := hfix b k Ck hb hbs hk hks
  have hga : Adm (1/2) g Cg 3 :=
    adm_of (by norm_num) (by norm_num) (by norm_num) hg.holBd hgs
  have hu' : u = ops.T g :=
    eq_T ops hε0.le hε (fun z => hb.holBd.bound z) hbs hga hu hus hequ heqg
  have hSg := hS g Cg hg hgs
  have h1 : pd 1 u = fun z => ops.S g z + g z := by
    funext z
    rw [hu', ops.pd_one hga]
  have h2 : pd I u = fun z => (I • ContinuousLinearMap.id ℝ (Cn n) : Cn n →L[ℝ] Cn n)
      (ops.S g z + (-ContinuousLinearMap.id ℝ (Cn n)) (g z)) := by
    funext z
    rw [hu', ops.pd_I hga]
    simp [sub_eq_add_neg]
  have hucs : HasCompactSupport u :=
    HasCompactSupport.intro (isCompact_closedBall (0:ℂ) 3) fun z hz => by
      rw [mem_closedBall, dist_zero_right, not_le] at hz
      exact hus z hz
  obtain ⟨M, Lu, hM, hLu, hb1, hl1⟩ := exists_bound_of_compact hu hucs
  have h0 : HolBd (1/2) u (2 * M + Lu) :=
    holBd_of_lip (by norm_num) (by norm_num) hM hLu hb1 hl1
  have H1 : HC (1/2) m (pd 1 u) (K * Cg + Cg) := by
    rw [h1]
    exact hSg.add hg
  have H2 : ∃ C2, HC (1/2) m (pd I u) C2 := by
    rw [h2]
    exact ⟨_, (hSg.add (hg.clm _)).clm _⟩
  obtain ⟨C2, H2⟩ := H2
  refine ⟨max (2 * M + Lu) (max (K * Cg + Cg) C2), h0.mono (le_max_left _ _),
    hu.differentiable le_rfl, H1.mono ?_, H2.mono ?_⟩
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

end ImplicitAtlas.Impl.Full.GW.GromovLocal.Regularity.Smooth
end
