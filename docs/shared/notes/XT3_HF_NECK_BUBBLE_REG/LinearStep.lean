import ImplicitAtlas.Impl.Full.GW.GromovLocal.Regularity.Smooth.Fixed
import ImplicitAtlas.Impl.Full.GW.GromovLocal.Regularity.Smooth.Main

/-!
# Linear-in-`Ck` quantitative bootstrap step and local cutoff equation

Adapts `exists_fixed` and `exists_step` from `GW.GromovLocal.Regularity.Smooth.Fixed` so that the
resulting `HC (1/2) (m + 1)` bound on `u` is explicitly `max Cu (L * Ck)` with `L` depending only
on `n` and `m`. Also provides a local version of `cutoff_equation` requiring differentiability of
`Vr` only on `closedBall 0 2`.
-/

noncomputable section

open Set Metric Complex Filter Topology
open scoped ContDiff
open ImplicitAtlas.Impl.Full.GW.GromovLocal.Regularity.Smooth

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckBubbleReg

variable {n : ℕ}

/-- Fixed point of `g = k + b (g + S g)` with explicit linear bound `HC (1/2) m g (2 * Ck)`. -/
theorem exists_fixed_linear (ops : CauchyOps n) (m : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧ ∀ (b : ℂ → Cn n →L[ℝ] Cn n) (k : ℂ → Cn n) (Ck : ℝ),
      HC (1 / 2) m b ε → (∀ z, 3 < ‖z‖ → b z = 0) →
      HC (1 / 2) m k Ck → (∀ z, 3 < ‖z‖ → k z = 0) →
      ∃ g : ℂ → Cn n, HC (1 / 2) m g (2 * Ck) ∧ (∀ z, 3 < ‖z‖ → g z = 0) ∧
        ∀ z, g z = k z + b z (g z + ops.S g z) := by
  obtain ⟨K, hK, hS⟩ := exists_S_HC ops m
  obtain ⟨K0, hK0, hS0⟩ := ops.S_bound (1 / 2) 3 (by norm_num) (by norm_num) (by norm_num)
  have hden : (0 : ℝ) < 2 * 2 ^ (m + 1) * (1 + K) := by positivity
  set ε : ℝ := min (1 / 4) (2 * 2 ^ (m + 1) * (1 + K))⁻¹ with hε
  have hε0 : 0 < ε := lt_min (by norm_num) (inv_pos.2 hden)
  have hq : 2 ^ (m + 1) * ε * (1 + K) ≤ 1 / 2 := by
    have h1 : ε ≤ (2 * 2 ^ (m + 1) * (1 + K))⁻¹ := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_right h1 hden.le
    rw [inv_mul_cancel₀ hden.ne'] at h2
    linarith only [h2]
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
  have adm : ∀ (v : ℂ → Cn n) (C : ℝ), HC (1 / 2) m v C → (∀ z, 3 < ‖z‖ → v z = 0) →
      Adm (1 / 2) v C 3 := fun v C hv hvs =>
    adm_of (by norm_num) (by norm_num) (by norm_num) hv.holBd hvs
  have hmul : ∀ (v : ℂ → Cn n) (C : ℝ), HC (1 / 2) m v C → (∀ z, 3 < ‖z‖ → v z = 0) →
      HC (1 / 2) m (fun z => b z (v z + ops.S v z)) (C / 2) := by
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
    linarith only [h4]
  let δ : ℕ → ℂ → Cn n := fun j z => w (j + 1) z - w j z
  have hδs : ∀ j z, 3 < ‖z‖ → δ j z = 0 := fun j z hz => by
    show w (j + 1) z - w j z = 0
    rw [hsupp (j + 1) z hz, hsupp j z hz, sub_zero]
  have hwHC : ∀ j, ∃ C, HC (1 / 2) m (w j) C := by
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
  have hδ : ∀ j, HC (1 / 2) m (δ j) (Ck * (1 / 2) ^ j) := by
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
          ops.S_sub (adm _ _ h1 (hsupp (j + 1))) (adm _ _ h0 (hsupp j)) z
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
  rw [zero_add] at hg
  have hpow : Tendsto (fun j : ℕ => (1 / 2 : ℝ) ^ j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hgs : ∀ z, 3 < ‖z‖ → g z = 0 := by
    intro z hz
    have h1 : ∀ j, ‖g z‖ ≤ 2 * Ck * (1 / 2) ^ j := fun j => by
      have := (hgl j).bound z
      rwa [hsupp j z hz, zero_sub, norm_neg] at this
    have h2 := hpow.const_mul (2 * Ck)
    rw [mul_zero] at h2
    exact norm_le_zero_iff.1 (ge_of_tendsto' h2 h1)
  refine ⟨g, hg, hgs, fun z => ?_⟩
  have hga := adm g _ hg hgs
  have hbound : ∀ j : ℕ, ‖g z - (k z + b z (g z + ops.S g z))‖ ≤
      2 * Ck * (1 / 2) ^ (j + 1) + ε * (2 * Ck * (1 / 2) ^ j + K0 * (2 * Ck * (1 / 2) ^ j)) := by
    intro j
    obtain ⟨Cj, hj⟩ := hwHC j
    have hja := adm _ _ hj (hsupp j)
    have hdiff : Adm (1 / 2) (fun x => w j x - g x) (2 * Ck * (1 / 2) ^ j) 3 :=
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
  have hlim : Tendsto (fun j : ℕ => 2 * Ck * (1 / 2) ^ (j + 1) +
      ε * (2 * Ck * (1 / 2) ^ j + K0 * (2 * Ck * (1 / 2) ^ j))) atTop (𝓝 0) := by
    have h1 := (hpow.comp (tendsto_add_atTop_nat 1)).const_mul (2 * Ck)
    have h2 := hpow.const_mul (2 * Ck)
    have h3 := h1.add ((h2.add (h2.const_mul K0)).const_mul ε)
    simpa only [mul_zero, add_zero, Function.comp] using h3
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto' hlim hbound))

/-- One linear bootstrap step: if `∂̄ u = k + b (∂̄ u + ∂ u)` with `b` small in `HC (1/2) m` and
`k` bounded by `Ck` in `HC (1/2) m`, then `u` is bounded by `max Cu (L * Ck)` in
`HC (1/2) (m + 1)`. -/
theorem exists_step_linear (ops : CauchyOps n) (m : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ L : ℝ, 0 ≤ L ∧
      ∀ (b : ℂ → Cn n →L[ℝ] Cn n) (k u : ℂ → Cn n) (Ck Cu : ℝ),
        HC (1 / 2) m b ε → (∀ z, 3 < ‖z‖ → b z = 0) →
        HC (1 / 2) m k Ck → (∀ z, 3 < ‖z‖ → k z = 0) →
        ContDiff ℝ 1 u → (∀ z, 3 < ‖z‖ → u z = 0) → HolBd (1 / 2) u Cu →
        (∀ z, dbar u z = k z + b z (dbar u z + dz u z)) →
        HC (1 / 2) (m + 1) u (max Cu (L * Ck)) := by
  obtain ⟨ε, hε0, hε, hfix⟩ := exists_fixed_linear ops m
  obtain ⟨K, hK, hS⟩ := exists_S_HC ops m
  refine ⟨ε, hε0, 2 * (K + 1), by positivity,
    fun b k u Ck Cu hb hbs hk hks hu hus hu0 hequ => ?_⟩
  obtain ⟨g, hg, hgs, heqg⟩ := hfix b k Ck hb hbs hk hks
  have hCk : 0 ≤ Ck := hk.holBd.nonneg
  have hga : Adm (1 / 2) g (2 * Ck) 3 :=
    adm_of (by norm_num) (by norm_num) (by norm_num) hg.holBd hgs
  have hu' : u = ops.T g :=
    eq_T ops hε0.le hε (fun z => hb.holBd.bound z) hbs hga hu hus hequ heqg
  have hSg := hS g (2 * Ck) hg hgs
  have h1 : pd 1 u = fun z => ops.S g z + g z := by
    funext z
    rw [hu', ops.pd_one hga]
  have h2 : pd I u = fun z => mulI n (ops.S g z + (-ContinuousLinearMap.id ℝ (Cn n)) (g z)) := by
    funext z
    rw [hu', ops.pd_I hga]
    simp [mulI, sub_eq_add_neg]
  have hmulI : ‖mulI n‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    rw [one_mul, mulI_apply, norm_smul, Complex.norm_I, one_mul]
  have hneg : ‖(-ContinuousLinearMap.id ℝ (Cn n))‖ ≤ 1 := by
    rw [norm_neg]
    exact ContinuousLinearMap.norm_id_le
  have hsum : K * (2 * Ck) + 2 * Ck = 2 * (K + 1) * Ck := by ring
  have H1 : HC (1 / 2) m (pd 1 u) (2 * (K + 1) * Ck) := by
    rw [h1, ← hsum]
    exact hSg.add hg
  have H2 : HC (1 / 2) m (pd I u) (2 * (K + 1) * Ck) := by
    rw [h2]
    have hsub := hSg.add ((hg.clm (-ContinuousLinearMap.id ℝ (Cn n))).mono
      (mul_le_of_le_one_left (by positivity) hneg))
    refine (hsub.clm (mulI n)).mono ?_
    rw [hsum]
    exact mul_le_of_le_one_left (by positivity) hmulI
  exact ⟨hu0.mono (le_max_left _ _), hu.differentiable le_rfl,
    H1.mono (le_max_right _ _), H2.mono (le_max_right _ _)⟩

/-- Local version of `cutoff_equation` requiring differentiability of `Vr` only on `closedBall 0 2`. -/
theorem cutoff_equation_local {χ : ℂ → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hχ0 : ∀ z : ℂ, 2 < ‖z‖ → χ =ᶠ[𝓝 z] fun _ => 0) {Vr : ℂ → Cn n}
    (hVd : ∀ z : ℂ, ‖z‖ ≤ 2 → DifferentiableAt ℝ Vr z)
    (b : ℂ → Cn n →L[ℝ] Cn n)
    (hb : ∀ z : ℂ, ‖z‖ ≤ 2 → b z (pd 1 Vr z) = (2 : ℝ)⁻¹ • (pd 1 Vr z + I • pd I Vr z))
    (z : ℂ) :
    dbar (fun x => χ x • Vr x) z =
      ((2 : ℝ)⁻¹ • (pd 1 χ z • Vr z + I • (pd I χ z • Vr z)) - b z (pd 1 χ z • Vr z)) +
        b z (dbar (fun x => χ x • Vr x) z + dz (fun x => χ x • Vr x) z) := by
  set u : ℂ → Cn n := fun x => χ x • Vr x with hu
  have hsum : dbar u z + dz u z = pd 1 u z := by
    simp only [dbar, dz]
    module
  rw [hsum]
  by_cases hz : ‖z‖ ≤ 2
  · have hpu : ∀ e : ℂ, pd e u z = pd e χ z • Vr z + χ z • pd e Vr z := by
      intro e
      have h4 := (hχ.differentiable le_rfl z).hasFDerivAt.smul (hVd z hz).hasFDerivAt
      simp only [pd, hu]
      rw [h4.fderiv]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.smulRight_apply]
      abel
    have hbu : b z (pd 1 u z) = b z (pd 1 χ z • Vr z) + χ z • b z (pd 1 Vr z) := by
      rw [hpu 1, map_add, map_smul (b z) (χ z)]
    rw [dbar, hbu, hpu 1, hpu I, hb z hz, smul_add I, smul_comm I (χ z)]
    module
  · have hz' : 2 < ‖z‖ := not_le.1 hz
    have h0 : u =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [hχ0 z hz'] with x hx
      show χ x • Vr x = 0
      rw [hx, zero_smul]
    have hpu : ∀ e : ℂ, pd e u z = 0 := fun e => by simp [pd, h0.fderiv_eq]
    have hpc : ∀ e : ℂ, pd e χ z = 0 := fun e => by simp [pd, (hχ0 z hz').fderiv_eq]
    simp only [dbar, hpu, hpc, zero_smul, map_zero, smul_zero, add_zero, sub_zero]

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckBubbleReg
end
