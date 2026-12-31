import ImplicitAtlas.Impl.Full.GW.GromovLocal.Regularity.Smooth.Cauchy
import ImplicitAtlas.Impl.Full.GW.GromovLocal.Regularity.Smooth.Fixed
import ImplicitAtlas.Impl.Full.GW.GromovLocal.Regularity.Smooth.Main

/-!
# Quantitative local `C¹` estimate for perturbed Cauchy-Riemann equations

Provides `local_dbar_c1_bound`: a quantitative `C¹` bound at the origin for a `C¹` map
`w : ℂ → Cn n` satisfying `∂_y w - A_e(z) ∂_x w = R(z)` on `closedBall 0 3`, in terms of the
`C⁰` and Lipschitz norms of `w`, `R`, and `(1 + i A_e)/2`.
-/

noncomputable section
set_option maxSynthPendingDepth 3

open Set Metric Complex Filter Topology
open scoped ContDiff
open ImplicitAtlas.Impl.Full.GW.GromovLocal.Regularity.Smooth

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Elliptic.Core

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

omit [NormedSpace ℝ G] in
/-- Interpolation from `C⁰` bound `a` and global Lipschitz bound `L` to `HolBd (1/2)`. -/
theorem holBd_of_bound_lip {f : ℂ → G} {a L : ℝ} (ha : 0 ≤ a) (hL : 0 ≤ L)
    (hb : ∀ z, ‖f z‖ ≤ a) (hlip : ∀ z w, ‖f z - f w‖ ≤ L * ‖z - w‖) :
    HolBd (1 / 2) f (max a (Real.sqrt (2 * a * L))) := by
  refine ⟨le_trans ha (le_max_left _ _), fun z => (hb z).trans (le_max_left _ _), fun z w => ?_⟩
  have h1 : ‖f z - f w‖ ≤ 2 * a := by
    calc ‖f z - f w‖ ≤ ‖f z‖ + ‖f w‖ := norm_sub_le _ _
      _ ≤ a + a := add_le_add (hb z) (hb w)
      _ = 2 * a := by ring
  have h2 : ‖f z - f w‖ ≤ L * ‖z - w‖ := hlip z w
  have hsq : ‖f z - f w‖ ^ 2 ≤ (2 * a * L) * ‖z - w‖ := by
    calc ‖f z - f w‖ ^ 2 = ‖f z - f w‖ * ‖f z - f w‖ := sq _
      _ ≤ (2 * a) * (L * ‖z - w‖) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = (2 * a * L) * ‖z - w‖ := by ring
  have hrt : ‖f z - f w‖ ≤ Real.sqrt (2 * a * L) * ‖z - w‖ ^ (1 / 2 : ℝ) := by
    calc ‖f z - f w‖ = Real.sqrt (‖f z - f w‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ((2 * a * L) * ‖z - w‖) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (2 * a * L) * Real.sqrt ‖z - w‖ := Real.sqrt_mul (by positivity) _
      _ = Real.sqrt (2 * a * L) * ‖z - w‖ ^ (1 / 2 : ℝ) := by rw [Real.sqrt_eq_rpow ‖z - w‖]
  exact hrt.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (Real.rpow_nonneg (norm_nonneg _) _))

/-- Global `C⁰` and Lipschitz bounds for `z ↦ χ z • f z` when `χ` vanishes outside
`closedBall 0 R` and `f` is bounded and Lipschitz on `closedBall 0 R`. -/
theorem cutoff_bound_lip {χ : ℂ → ℝ} {f : ℂ → G} {R Cχ Lχ a L : ℝ}
    (hCχ : 0 ≤ Cχ) (hLχ : 0 ≤ Lχ) (ha : 0 ≤ a) (hL : 0 ≤ L)
    (hχb : ∀ z, ‖χ z‖ ≤ Cχ) (hχl : ∀ z w, ‖χ z - χ w‖ ≤ Lχ * ‖z - w‖)
    (hχs : ∀ z, z ∉ closedBall (0 : ℂ) R → χ z = 0)
    (hfb : ∀ z ∈ closedBall (0 : ℂ) R, ‖f z‖ ≤ a)
    (hfl : ∀ z ∈ closedBall (0 : ℂ) R, ∀ w ∈ closedBall (0 : ℂ) R,
      ‖f z - f w‖ ≤ L * ‖z - w‖) :
    (∀ z, ‖χ z • f z‖ ≤ Cχ * a) ∧
    (∀ z w, ‖χ z • f z - χ w • f w‖ ≤ (Lχ * a + Cχ * L) * ‖z - w‖) := by
  refine ⟨fun z => ?_, fun z w => ?_⟩
  · by_cases hz : z ∈ closedBall (0 : ℂ) R
    · rw [norm_smul]
      exact mul_le_mul (hχb z) (hfb z hz) (norm_nonneg _) hCχ
    · rw [hχs z hz, zero_smul, norm_zero]
      positivity
  · by_cases hz : z ∈ closedBall (0 : ℂ) R <;> by_cases hw : w ∈ closedBall (0 : ℂ) R
    · have e : χ z • f z - χ w • f w = (χ z - χ w) • f z + χ w • (f z - f w) := by
        rw [sub_smul, smul_sub]; abel
      rw [e]
      calc ‖(χ z - χ w) • f z + χ w • (f z - f w)‖
          ≤ ‖(χ z - χ w) • f z‖ + ‖χ w • (f z - f w)‖ := norm_add_le _ _
        _ = ‖χ z - χ w‖ * ‖f z‖ + ‖χ w‖ * ‖f z - f w‖ := by rw [norm_smul, norm_smul]
        _ ≤ (Lχ * ‖z - w‖) * a + Cχ * (L * ‖z - w‖) :=
          add_le_add (mul_le_mul (hχl z w) (hfb z hz) (norm_nonneg _) (by positivity))
            (mul_le_mul (hχb w) (hfl z hz w hw) (norm_nonneg _) hCχ)
        _ = (Lχ * a + Cχ * L) * ‖z - w‖ := by ring
    · rw [hχs w hw, zero_smul, sub_zero]
      have e : χ z = χ z - χ w := by rw [hχs w hw, sub_zero]
      rw [e, norm_smul]
      calc ‖χ z - χ w‖ * ‖f z‖ ≤ (Lχ * ‖z - w‖) * a :=
            mul_le_mul (hχl z w) (hfb z hz) (norm_nonneg _) (by positivity)
        _ = Lχ * a * ‖z - w‖ := by ring
        _ ≤ (Lχ * a + Cχ * L) * ‖z - w‖ :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (norm_nonneg _)
    · rw [hχs z hz, zero_smul, zero_sub, norm_neg]
      have e : χ w = χ w - χ z := by rw [hχs z hz, sub_zero]
      rw [e, norm_smul]
      calc ‖χ w - χ z‖ * ‖f w‖ ≤ (Lχ * ‖w - z‖) * a :=
            mul_le_mul (hχl w z) (hfb w hw) (norm_nonneg _) (by positivity)
        _ = Lχ * a * ‖z - w‖ := by rw [norm_sub_rev]; ring
        _ ≤ (Lχ * a + Cχ * L) * ‖z - w‖ :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (norm_nonneg _)
    · rw [hχs z hz, hχs w hw, zero_smul, zero_smul, sub_self, norm_zero]
      positivity

/-- Quantitative fixed-point existence in `HolBd (1/2)` with explicit bound `2 * Ck`. -/
theorem exists_fixed_quant {n : ℕ} (ops : CauchyOps n) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 4 ∧
      ∀ (b : ℂ → Cn n →L[ℝ] Cn n) (k : ℂ → Cn n) (Ck : ℝ),
        HolBd (1 / 2) b ε₀ → (∀ z, 3 < ‖z‖ → b z = 0) →
        HolBd (1 / 2) k Ck → (∀ z, 3 < ‖z‖ → k z = 0) →
        ∃ g : ℂ → Cn n, HolBd (1 / 2) g (2 * Ck) ∧ (∀ z, 3 < ‖z‖ → g z = 0) ∧
          ∀ z, g z = k z + b z (g z + ops.S g z) := by
  obtain ⟨K, hK, hS⟩ := ops.S_bound (1 / 2) 3 (by norm_num) (by norm_num) (by norm_num)
  have hden : (0 : ℝ) < 4 * (1 + K) := by positivity
  set ε₀ : ℝ := min (1 / 4) (4 * (1 + K))⁻¹ with hε₀def
  have hε₀pos : 0 < ε₀ := lt_min (by norm_num) (inv_pos.2 hden)
  have hq : 2 * ε₀ * (1 + K) ≤ 1 / 2 := by
    have h1 : ε₀ ≤ (4 * (1 + K))⁻¹ := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_right h1 hden.le
    rw [inv_mul_cancel₀ hden.ne'] at h2
    linarith
  refine ⟨ε₀, hε₀pos, min_le_left _ _, fun b k Ck hb hbs hk hks => ?_⟩
  have hCk : 0 ≤ Ck := hk.nonneg
  have adm : ∀ (v : ℂ → Cn n) (C : ℝ), HolBd (1 / 2) v C → (∀ z, 3 < ‖z‖ → v z = 0) →
      Adm (1 / 2) v C 3 := fun v C hv hvs =>
    ⟨by norm_num, by norm_num, by norm_num, hv, hvs⟩
  have hmul : ∀ (v : ℂ → Cn n) (C : ℝ), HolBd (1 / 2) v C → (∀ z, 3 < ‖z‖ → v z = 0) →
      HolBd (1 / 2) (fun z => b z (v z + ops.S v z)) (C / 2) := by
    intro v C hv hvs
    have hC := hv.nonneg
    have hSv : HolBd (1 / 2) (ops.S v) (K * C) := hS v C (adm v C hv hvs)
    have hsum : HolBd (1 / 2) (fun z => v z + ops.S v z) ((1 + K) * C) := by
      have := hv.add hSv
      rwa [show C + K * C = (1 + K) * C by ring] at this
    refine ⟨by positivity, fun z => ?_, fun z w => ?_⟩
    · refine ((b z).le_of_opNorm_le_of_le (hb.bound z) (hsum.bound z)).trans ?_
      have := mul_le_mul_of_nonneg_right hq hC
      nlinarith [mul_nonneg hε₀pos.le (mul_nonneg (show (0:ℝ) ≤ 1 + K by positivity) hC)]
    · have e : b z (v z + ops.S v z) - b w (v w + ops.S v w) =
          b z ((v z + ops.S v z) - (v w + ops.S v w)) +
            (b z - b w) (v w + ops.S v w) := by
        rw [map_sub, ContinuousLinearMap.sub_apply]; abel
      rw [e]
      have hp : 0 ≤ ‖z - w‖ ^ (1 / 2 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
      have h1 : ‖b z ((v z + ops.S v z) - (v w + ops.S v w))‖ ≤
          ε₀ * ((1 + K) * C * ‖z - w‖ ^ (1 / 2 : ℝ)) :=
        (b z).le_of_opNorm_le_of_le (hb.bound z) (hsum.holder z w)
      have h2 : ‖(b z - b w) (v w + ops.S v w)‖ ≤
          ε₀ * ‖z - w‖ ^ (1 / 2 : ℝ) * ((1 + K) * C) :=
        (b z - b w).le_of_opNorm_le_of_le (hb.holder z w) (hsum.bound w)
      calc ‖b z ((v z + ops.S v z) - (v w + ops.S v w)) + (b z - b w) (v w + ops.S v w)‖
          ≤ ε₀ * ((1 + K) * C * ‖z - w‖ ^ (1 / 2 : ℝ)) +
              ε₀ * ‖z - w‖ ^ (1 / 2 : ℝ) * ((1 + K) * C) :=
            (norm_add_le _ _).trans (add_le_add h1 h2)
        _ = (2 * ε₀ * (1 + K)) * C * ‖z - w‖ ^ (1 / 2 : ℝ) := by ring
        _ ≤ (1 / 2) * C * ‖z - w‖ ^ (1 / 2 : ℝ) := by
            have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq hC) hp
            linarith
        _ = C / 2 * ‖z - w‖ ^ (1 / 2 : ℝ) := by ring
  let δ : ℕ → ℂ → Cn n := Nat.rec k fun _ prev z => b z (prev z + ops.S prev z)
  have hδ0 : δ 0 = k := rfl
  have hδs : ∀ j z, δ (j + 1) z = b z (δ j z + ops.S (δ j) z) := fun _ _ => rfl
  have hδsupp : ∀ j z, 3 < ‖z‖ → δ j z = 0 := by
    intro j z hz
    cases j with
    | zero => exact hks z hz
    | succ j => rw [hδs, hbs z hz, ContinuousLinearMap.zero_apply]
  have hδ : ∀ j, HolBd (1 / 2) (δ j) (Ck * (1 / 2) ^ j) := by
    intro j
    induction j with
    | zero => simpa [hδ0] using hk
    | succ j ih =>
      refine (hmul (δ j) _ ih (hδsupp j)).mono (le_of_eq ?_)
      rw [pow_succ]; ring
  have hgeo : ∀ N : ℕ, HasSum (fun i => Ck * (1 / 2 : ℝ) ^ (i + N)) (2 * Ck * (1 / 2) ^ N) := by
    intro N
    have h := hasSum_geometric_two.mul_left (Ck * (1 / 2 : ℝ) ^ N)
    have e1 : (fun i => Ck * (1 / 2 : ℝ) ^ N * (1 / 2) ^ i) =
        fun i => Ck * (1 / 2) ^ (i + N) := by funext i; rw [pow_add]; ring
    have e2 : Ck * (1 / 2 : ℝ) ^ N * 2 = 2 * Ck * (1 / 2) ^ N := by ring
    rwa [e1, e2] at h
  have hsum : ∀ N z, Summable (fun i => δ (i + N) z) := fun N z =>
    Summable.of_norm_bounded _ (hgeo N).summable (fun i => (hδ (i + N)).bound z)
  set τ : ℕ → ℂ → Cn n := fun N z => ∑' i, δ (i + N) z with hτdef
  have hτsupp : ∀ N z, 3 < ‖z‖ → τ N z = 0 := fun N z hz => by
    show ∑' i, δ (i + N) z = 0
    have : (fun i => δ (i + N) z) = fun _ => (0 : Cn n) := funext fun i => hδsupp (i + N) z hz
    rw [this, tsum_zero]
  have hτ : ∀ N, HolBd (1 / 2) (τ N) (2 * Ck * (1 / 2) ^ N) := by
    intro N
    refine ⟨by positivity, fun z => tsum_of_norm_bounded (hgeo N) (fun i => (hδ (i + N)).bound z),
      fun z w => ?_⟩
    have e : τ N z - τ N w = ∑' i, (δ (i + N) z - δ (i + N) w) :=
      (tsum_sub (hsum N z) (hsum N w)).symm
    rw [e]
    exact tsum_of_norm_bounded ((hgeo N).mul_right (‖z - w‖ ^ (1 / 2 : ℝ)))
      (fun i => (hδ (i + N)).holder z w)
  set g : ℂ → Cn n := τ 0 with hgdef
  have hsum0 : ∀ z, Summable (fun i => δ i z) := fun z => by simpa using hsum 0 z
  have hgz : ∀ z, g z = ∑' i, δ i z := fun z => by show ∑' i, δ (i + 0) z = _; simp
  have hg : HolBd (1 / 2) g (2 * Ck) := by simpa [hgdef] using hτ 0
  have hgs : ∀ z, 3 < ‖z‖ → g z = 0 := hτsupp 0
  have hSadd : ∀ (v₁ v₂ : ℂ → Cn n) (C₁ C₂ : ℝ),
      HolBd (1 / 2) v₁ C₁ → (∀ z, 3 < ‖z‖ → v₁ z = 0) →
      HolBd (1 / 2) v₂ C₂ → (∀ z, 3 < ‖z‖ → v₂ z = 0) →
      ∀ z, ops.S (fun x => v₁ x + v₂ x) z = ops.S v₁ z + ops.S v₂ z := by
    intro v₁ v₂ C₁ C₂ hv₁ hs₁ hv₂ hs₂ z
    have hneg : HolBd (1 / 2) (fun x => (-1 : ℝ) • v₂ x) C₂ :=
      ⟨hv₂.nonneg, fun x => by simpa using hv₂.bound x, fun x y => by
        rw [← smul_sub, norm_smul]; simpa using hv₂.holder x y⟩
    have hnegs : ∀ x, 3 < ‖x‖ → (-1 : ℝ) • v₂ x = 0 := fun x hx => by rw [hs₂ x hx, smul_zero]
    have e : (fun x => v₁ x + v₂ x) = fun x => v₁ x - (-1 : ℝ) • v₂ x := by
      funext x; rw [neg_one_smul, sub_neg_eq_add]
    rw [e, ops.S_sub (adm _ _ hv₁ hs₁) (adm _ _ hneg hnegs), ops.S_smul (adm _ _ hv₂ hs₂),
      neg_one_smul, sub_neg_eq_add]
  have hS0 : ∀ z, ops.S (fun _ => (0 : Cn n)) z = 0 := by
    intro z
    have := ops.S_smul (adm k Ck hk hks) 0 z
    simpa only [zero_smul] using this
  have hpart : ∀ N, HolBd (1 / 2) (fun z => ∑ i ∈ Finset.range N, δ i z)
      (∑ i ∈ Finset.range N, Ck * (1 / 2) ^ i) := by
    intro N
    induction N with
    | zero => simpa using (holBd_const (α := 1 / 2) (0 : Cn n))
    | succ N ih =>
      simp only [Finset.sum_range_succ]
      exact ih.add (hδ N)
  have hpart_s : ∀ N z, 3 < ‖z‖ → ∑ i ∈ Finset.range N, δ i z = 0 := fun N z hz =>
    Finset.sum_eq_zero fun i _ => hδsupp i z hz
  have hSfin : ∀ N z, ops.S (fun y => ∑ i ∈ Finset.range N, δ i y) z =
      ∑ i ∈ Finset.range N, ops.S (δ i) z := by
    intro N z
    induction N with
    | zero => simpa using hS0 z
    | succ N ih =>
      simp only [Finset.sum_range_succ]
      rw [hSadd _ _ _ _ (hpart N) (hpart_s N) (hδ N) (hδsupp N), ih]
  have hsplit : ∀ N, g = fun z => (∑ i ∈ Finset.range N, δ i z) + τ N z := by
    intro N; funext z; rw [hgz z]; exact (sum_add_tsum_nat_add N (hsum0 z)).symm
  have hSsum : ∀ z, HasSum (fun i => ops.S (δ i) z) (ops.S g z) := by
    intro z
    have hs : Summable (fun i => ops.S (δ i) z) :=
      Summable.of_norm_bounded _ ((hgeo 0).summable.mul_left K) fun i => by
        simpa using (hS _ _ (adm _ _ (hδ i) (hδsupp i))).bound z
    have h1 := hs.hasSum.tendsto_sum_nat
    have h2 : Tendsto (fun N => ∑ i ∈ Finset.range N, ops.S (δ i) z) atTop (𝓝 (ops.S g z)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hb' : ∀ N, ‖(∑ i ∈ Finset.range N, ops.S (δ i) z) - ops.S g z‖ ≤
          K * (2 * Ck * (1 / 2) ^ N) := by
        intro N
        have e : ops.S g z = (∑ i ∈ Finset.range N, ops.S (δ i) z) + ops.S (τ N) z := by
          conv_lhs => rw [hsplit N]
          rw [hSadd _ _ _ _ (hpart N) (hpart_s N) (hτ N) (hτsupp N), hSfin]
        rw [e, sub_add_cancel_left, norm_neg]
        exact (hS _ _ (adm _ _ (hτ N) (hτsupp N))).bound z
      refine squeeze_zero (fun _ => norm_nonneg _) hb' ?_
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).const_mul (2 * Ck)).const_mul K
      simpa using this
    rw [← tendsto_nhds_unique h1 h2]
    exact hs.hasSum
  refine ⟨g, hg, hgs, fun z => ?_⟩
  have h1 : b z (g z + ops.S g z) = ∑' i, δ (i + 1) z := by
    have hadd := ((hsum0 z).hasSum.add (hSsum z)).mapL (b z)
    rw [← hgz z] at hadd
    exact hadd.tsum_eq.symm
  rw [h1, hgz z, tsum_eq_zero_add (hsum0 z), hδ0]

/-- Quantitative `C¹` bound at the origin for a compactly supported `C¹` solution of
`dbar W = k + b (dbar W + dz W)`. -/
theorem c1_bound_at_zero (n : ℕ) :
    ∃ ε₀ C₀ : ℝ, 0 < ε₀ ∧ 0 < C₀ ∧
      ∀ (b : ℂ → Cn n →L[ℝ] Cn n) (k W : ℂ → Cn n) (Ck : ℝ),
        HolBd (1 / 2) b ε₀ → (∀ z, 3 < ‖z‖ → b z = 0) →
        HolBd (1 / 2) k Ck → (∀ z, 3 < ‖z‖ → k z = 0) →
        ContDiff ℝ 1 W → (∀ z, 3 < ‖z‖ → W z = 0) →
        (∀ z, dbar W z = k z + b z (dbar W z + dz W z)) →
        ‖fderiv ℝ W 0‖ ≤ C₀ * Ck := by
  let ops := cauchyOps n
  obtain ⟨ε₀, hε₀, hε₀4, hfix⟩ := exists_fixed_quant ops
  obtain ⟨K, hK, hS⟩ := ops.S_bound (1 / 2) 3 (by norm_num) (by norm_num) (by norm_num)
  refine ⟨ε₀, 4 * (K + 1), hε₀, by positivity, fun b k W Ck hb hbs hk hks hW hWs heq => ?_⟩
  obtain ⟨g, hg, hgs, hgeq⟩ := hfix b k Ck hb hbs hk hks
  have hga : Adm (1 / 2) g (2 * Ck) 3 := ⟨by norm_num, by norm_num, by norm_num, hg, hgs⟩
  have hWT : W = ops.T g := eq_T ops hε₀.le hε₀4 hb.bound hbs hga hW hWs heq hgeq
  have hSg0 : ‖ops.S g 0‖ ≤ K * (2 * Ck) := (hS g (2 * Ck) hga).bound 0
  have hg0 : ‖g 0‖ ≤ 2 * Ck := hg.bound 0
  have hpd1 : ‖pd 1 W 0‖ ≤ (K + 1) * (2 * Ck) := by
    rw [hWT, ops.pd_one hga]
    calc ‖ops.S g 0 + g 0‖ ≤ ‖ops.S g 0‖ + ‖g 0‖ := norm_add_le _ _
      _ ≤ K * (2 * Ck) + 2 * Ck := add_le_add hSg0 hg0
      _ = (K + 1) * (2 * Ck) := by ring
  have hpdI : ‖pd I W 0‖ ≤ (K + 1) * (2 * Ck) := by
    rw [hWT, ops.pd_I hga, norm_smul, Complex.norm_I, one_mul]
    calc ‖ops.S g 0 - g 0‖ ≤ ‖ops.S g 0‖ + ‖g 0‖ := norm_sub_le _ _
      _ ≤ K * (2 * Ck) + 2 * Ck := add_le_add hSg0 hg0
      _ = (K + 1) * (2 * Ck) := by ring
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by positivity) hk.nonneg) fun v => ?_
  have hv : v = v.re • (1 : ℂ) + v.im • I := by
    rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
  have hL : fderiv ℝ W 0 v = v.re • pd 1 W 0 + v.im • pd I W 0 := by
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul]; rfl
  have hre : ‖v.re‖ ≤ ‖v‖ := by
    rw [Real.norm_eq_abs, Complex.norm_eq_abs]; exact Complex.abs_re_le_abs v
  have him : ‖v.im‖ ≤ ‖v‖ := by
    rw [Real.norm_eq_abs, Complex.norm_eq_abs]; exact Complex.abs_im_le_abs v
  rw [hL]
  calc ‖v.re • pd 1 W 0 + v.im • pd I W 0‖
      ≤ ‖v.re‖ * ‖pd 1 W 0‖ + ‖v.im‖ * ‖pd I W 0‖ :=
        (norm_add_le _ _).trans_eq (by rw [norm_smul, norm_smul])
    _ ≤ ‖v‖ * ((K + 1) * (2 * Ck)) + ‖v‖ * ((K + 1) * (2 * Ck)) :=
        add_le_add (mul_le_mul hre hpd1 (norm_nonneg _) (norm_nonneg _))
          (mul_le_mul him hpdI (norm_nonneg _) (norm_nonneg _))
    _ = 4 * (K + 1) * Ck * ‖v‖ := by ring

/-- The algebraic deviation `(1 + i A) / 2` of an operator `A : Cn n →L[ℝ] Cn n` from `i`. -/
def devI {n : ℕ} (L : Cn n →L[ℝ] Cn n) : Cn n →L[ℝ] Cn n :=
  (2 : ℝ)⁻¹ • (ContinuousLinearMap.id ℝ (Cn n) + (mulI n).comp L)

theorem devI_apply {n : ℕ} (L : Cn n →L[ℝ] Cn n) (x : Cn n) :
    devI L x = (2 : ℝ)⁻¹ • (x + I • L x) := rfl

private theorem dbar_cutoff_alg {n : ℕ} (L : Cn n →L[ℝ] Cn n) (c cx cy : ℝ)
    (w wx wy R : Cn n) (hEq : wy - L wx = R) :
    (2 : ℝ)⁻¹ • ((cx • w + c • wx) + I • (cy • w + c • wy)) =
      ((2 : ℝ)⁻¹ • (cx • w + I • (cy • w) + I • (c • R)) - devI L (cx • w)) +
        devI L (cx • w + c • wx) := by
  have hwy : wy = L wx + R := by rw [← hEq]; abel
  rw [hwy, devI_apply, devI_apply, map_add, map_smul, map_smul]
  have h1 : I • (c • (L wx + R)) = c • (I • L wx) + I • (c • R) := by
    rw [smul_add, smul_add, smul_comm I c]
  rw [smul_add I (cy • w), h1]
  have h2 : (2 : ℝ)⁻¹ • (c • wx) = c • ((2 : ℝ)⁻¹ • wx) := smul_comm _ _ _
  have h3 : (2 : ℝ)⁻¹ • (c • (I • L wx)) = c • ((2 : ℝ)⁻¹ • (I • L wx)) := smul_comm _ _ _
  have h4 : (2 : ℝ)⁻¹ • (I • (c • L wx)) = c • ((2 : ℝ)⁻¹ • (I • L wx)) := by
    rw [smul_comm I c, smul_comm ((2 : ℝ)⁻¹) c]
  simp only [smul_add, h2, h3, h4]
  abel

private theorem holBd_cutoff_mul {χ : ℂ → ℝ} {f : ℂ → G} {Cχ Lχ a L M : ℝ}
    (hCχ : 0 ≤ Cχ) (hLχ : 0 ≤ Lχ) (ha : 0 ≤ a) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hCM : Cχ ≤ M) (hLM : Lχ ≤ M)
    (hχb : ∀ z, ‖χ z‖ ≤ Cχ) (hχl : ∀ z w, ‖χ z - χ w‖ ≤ Lχ * ‖z - w‖)
    (hχs : ∀ z, z ∉ closedBall (0 : ℂ) 3 → χ z = 0)
    (hfb : ∀ z ∈ closedBall (0 : ℂ) 3, ‖f z‖ ≤ a)
    (hfl : ∀ z ∈ closedBall (0 : ℂ) 3, ∀ w ∈ closedBall (0 : ℂ) 3,
      ‖f z - f w‖ ≤ L * ‖z - w‖) :
    HolBd (1 / 2) (fun z => χ z • f z)
      ((M + Real.sqrt (2 * M * M)) * (a + Real.sqrt (a * (a + L)))) := by
  obtain ⟨hb, hl⟩ := cutoff_bound_lip hCχ hLχ ha hL hχb hχl hχs hfb hfl
  refine (holBd_of_bound_lip (by positivity) (by positivity) hb hl).mono ?_
  rw [max_le_iff]
  constructor
  · calc Cχ * a ≤ M * a := mul_le_mul_of_nonneg_right hCM ha
      _ ≤ (M + Real.sqrt (2 * M * M)) * (a + Real.sqrt (a * (a + L))) :=
        mul_le_mul (le_add_of_nonneg_right (Real.sqrt_nonneg _))
          (le_add_of_nonneg_right (Real.sqrt_nonneg _)) ha (by positivity)
  · have h2 : 2 * (Cχ * a) * (Lχ * a + Cχ * L) ≤ (2 * M * M) * (a * (a + L)) := by
      have h1 : Lχ * a + Cχ * L ≤ M * (a + L) := by
        have := mul_le_mul_of_nonneg_right hLM ha
        have := mul_le_mul_of_nonneg_right hCM hL
        linarith
      have h3 : Cχ * a ≤ M * a := mul_le_mul_of_nonneg_right hCM ha
      have h4 : (Cχ * a) * (Lχ * a + Cχ * L) ≤ (M * a) * (M * (a + L)) :=
        mul_le_mul h3 h1 (by positivity) (by positivity)
      linarith
    calc Real.sqrt (2 * (Cχ * a) * (Lχ * a + Cχ * L))
        ≤ Real.sqrt ((2 * M * M) * (a * (a + L))) := Real.sqrt_le_sqrt h2
      _ = Real.sqrt (2 * M * M) * Real.sqrt (a * (a + L)) := Real.sqrt_mul (by positivity) _
      _ ≤ (M + Real.sqrt (2 * M * M)) * (a + Real.sqrt (a * (a + L))) :=
        mul_le_mul (le_add_of_nonneg_left hM) (le_add_of_nonneg_left ha)
          (Real.sqrt_nonneg _) (by positivity)

/-- Combine `HolBd (1/2)` bounds for `t1, t2, t3` and `b` into a `HolBd (1/2)` bound for
`k z = (2:ℝ)⁻¹ • (t1 z + I • t2 z + I • t3 z) - b z (t1 z)`. -/
theorem holBd_k_combine {n : ℕ} {b : ℂ → Cn n →L[ℝ] Cn n} {t1 t2 t3 : ℂ → Cn n}
    {ε₀ Q aw aR Lw LR : ℝ}
    (hε₀ : 0 < ε₀) (hQ0 : 0 ≤ Q) (haw : 0 ≤ aw) (haR : 0 ≤ aR)
    (hb_hol : HolBd (1 / 2) b ε₀)
    (ht1 : HolBd (1 / 2) t1 (Q * (aw + Real.sqrt (aw * (aw + Lw)))))
    (ht2 : HolBd (1 / 2) t2 (Q * (aw + Real.sqrt (aw * (aw + Lw)))))
    (ht3 : HolBd (1 / 2) t3 (Q * (aR + Real.sqrt (aR * (aR + LR))))) :
    HolBd (1 / 2) (fun z => (2 : ℝ)⁻¹ • (t1 z + I • t2 z + I • t3 z) - b z (t1 z))
      (4 * (1 + ε₀) * Q *
        (aw + aR + Real.sqrt (aw * (aw + Lw)) + Real.sqrt (aR * (aR + LR)))) := by
  set S_err : ℝ := aw + aR + Real.sqrt (aw * (aw + Lw)) + Real.sqrt (aR * (aR + LR))
  have hS0 : 0 ≤ S_err := by positivity
  have h1le : Q * (aw + Real.sqrt (aw * (aw + Lw))) ≤ Q * S_err :=
    mul_le_mul_of_nonneg_left (by dsimp only [S_err]; linarith [Real.sqrt_nonneg (aR * (aR + LR))]) hQ0
  have h3le : Q * (aR + Real.sqrt (aR * (aR + LR))) ≤ Q * S_err :=
    mul_le_mul_of_nonneg_left (by dsimp only [S_err]; linarith [Real.sqrt_nonneg (aw * (aw + Lw))]) hQ0
  have ht1' : HolBd (1 / 2) t1 (Q * S_err) := ht1.mono h1le
  have ht2' : HolBd (1 / 2) t2 (Q * S_err) := ht2.mono h1le
  have ht3' : HolBd (1 / 2) t3 (Q * S_err) := ht3.mono h3le
  have hbt1 : HolBd (1 / 2) (fun z => b z (t1 z)) (2 * ε₀ * (Q * S_err)) := by
    refine ⟨by positivity, fun z => ?_, fun z y => ?_⟩
    · refine ((b z).le_of_opNorm_le_of_le (hb_hol.bound z) (ht1'.bound z)).trans ?_
      linarith [mul_nonneg hε₀.le (mul_nonneg hQ0 hS0)]
    · have e : b z (t1 z) - b y (t1 y) = b z (t1 z - t1 y) + (b z - b y) (t1 y) := by
        rw [map_sub, ContinuousLinearMap.sub_apply]; abel
      rw [e]
      have h1 := (b z).le_of_opNorm_le_of_le (hb_hol.bound z) (ht1'.holder z y)
      have h2 := (b z - b y).le_of_opNorm_le_of_le (hb_hol.holder z y) (ht1'.bound y)
      calc ‖b z (t1 z - t1 y) + (b z - b y) (t1 y)‖
          ≤ ε₀ * (Q * S_err * ‖z - y‖ ^ (1 / 2 : ℝ)) +
              ε₀ * ‖z - y‖ ^ (1 / 2 : ℝ) * (Q * S_err) :=
            (norm_add_le _ _).trans (add_le_add h1 h2)
        _ = 2 * ε₀ * (Q * S_err) * ‖z - y‖ ^ (1 / 2 : ℝ) := by ring
  have hQS : 0 ≤ Q * S_err := mul_nonneg hQ0 hS0
  have hIt2 : HolBd (1 / 2) (fun z => I • t2 z) (Q * S_err) :=
    ⟨hQS, fun z => by rw [norm_smul, Complex.norm_I, one_mul]; exact ht2'.bound z,
      fun z y => by rw [← smul_sub, norm_smul, Complex.norm_I, one_mul]; exact ht2'.holder z y⟩
  have hIt3 : HolBd (1 / 2) (fun z => I • t3 z) (Q * S_err) :=
    ⟨hQS, fun z => by rw [norm_smul, Complex.norm_I, one_mul]; exact ht3'.bound z,
      fun z y => by rw [← smul_sub, norm_smul, Complex.norm_I, one_mul]; exact ht3'.holder z y⟩
  have hsum123 : HolBd (1 / 2) (fun z => t1 z + I • t2 z + I • t3 z) (3 * (Q * S_err)) := by
    have := (ht1'.add hIt2).add hIt3
    rwa [show Q * S_err + Q * S_err + Q * S_err = 3 * (Q * S_err) by ring] at this
  have hhalf : HolBd (1 / 2) (fun z => (2 : ℝ)⁻¹ • (t1 z + I • t2 z + I • t3 z))
      (3 * (Q * S_err)) := by
    refine ⟨by positivity, fun z => ?_, fun z y => ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans (hsum123.bound z)
    · rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans (hsum123.holder z y)
  have hneg : HolBd (1 / 2) (fun z => -(b z (t1 z))) (2 * ε₀ * (Q * S_err)) := by
    refine ⟨by positivity, fun z => by rw [norm_neg]; exact hbt1.bound z, fun z y => ?_⟩
    rw [neg_sub_neg, norm_sub_rev]; exact hbt1.holder z y
  have hcomb := hhalf.add hneg
  have heq_k : (fun z => (2 : ℝ)⁻¹ • (t1 z + I • t2 z + I • t3 z) - b z (t1 z)) =
      fun z => (2 : ℝ)⁻¹ • (t1 z + I • t2 z + I • t3 z) + -(b z (t1 z)) := by
    funext z; exact sub_eq_add_neg _ _
  rw [heq_k]
  refine hcomb.mono ?_
  nlinarith [hε₀]

/-- Local quantitative `C¹` bound at the origin for a `C¹` map `w : ℂ → Cn n` satisfying
`∂_y w - A_e(z) ∂_x w = R(z)` on `closedBall 0 3`. -/
theorem local_dbar_c1_bound (n : ℕ) :
    ∃ ε₁ C₁ : ℝ, 0 < ε₁ ∧ 0 < C₁ ∧
      ∀ (w R : ℂ → Cn n) (Ae : ℂ → Cn n →L[ℝ] Cn n) (a_w L_w a_b L_b a_R L_R : ℝ),
        0 ≤ a_w → 0 ≤ L_w → 0 ≤ a_b → 0 ≤ L_b → 0 ≤ a_R → 0 ≤ L_R →
        ContDiffOn ℝ 1 w (ball (0 : ℂ) 4) →
        (∀ z ∈ closedBall (0 : ℂ) 3, pd I w z - Ae z (pd 1 w z) = R z) →
        (∀ z ∈ closedBall (0 : ℂ) 3, ‖w z‖ ≤ a_w) →
        (∀ z ∈ closedBall (0 : ℂ) 3, ∀ y ∈ closedBall (0 : ℂ) 3, ‖w z - w y‖ ≤ L_w * ‖z - y‖) →
        (∀ z ∈ closedBall (0 : ℂ) 3, ‖devI (Ae z)‖ ≤ a_b) →
        (∀ z ∈ closedBall (0 : ℂ) 3, ∀ y ∈ closedBall (0 : ℂ) 3,
          ‖devI (Ae z) - devI (Ae y)‖ ≤ L_b * ‖z - y‖) →
        (∀ z ∈ closedBall (0 : ℂ) 3, ‖R z‖ ≤ a_R) →
        (∀ z ∈ closedBall (0 : ℂ) 3, ∀ y ∈ closedBall (0 : ℂ) 3, ‖R z - R y‖ ≤ L_R * ‖z - y‖) →
        a_b ≤ ε₁ → Real.sqrt (a_b * (a_b + L_b)) ≤ ε₁ →
        ‖fderiv ℝ w 0‖ ≤
          C₁ * (a_w + a_R + Real.sqrt (a_w * (a_w + L_w)) + Real.sqrt (a_R * (a_R + L_R))) := by
  obtain ⟨ε₀, C₀, hε₀, hC₀, hbound⟩ := c1_bound_at_zero n
  let χ : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩
  let ψ : ContDiffBump (0 : ℂ) := ⟨2, 3, two_pos, by norm_num⟩
  have hχs : ContDiff ℝ ∞ (χ : ℂ → ℝ) := χ.contDiff
  have hψs : ContDiff ℝ ∞ (ψ : ℂ → ℝ) := ψ.contDiff
  have hχ_lip : ∃ Lχ : ℝ, 0 ≤ Lχ ∧ ∀ z y, ‖χ z - χ y‖ ≤ Lχ * ‖z - y‖ := by
    obtain ⟨M, hM⟩ := (χ.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
      (hχs.continuous_fderiv (by simp))
    refine ⟨max M 0, le_max_right _ _, fun z y => ?_⟩
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => (hχs.differentiable (by simp)) x)
      (fun x _ => (hM x).trans (le_max_left _ _)) convex_univ (mem_univ _) (mem_univ _)
  have hψ_lip : ∃ Lψ : ℝ, 0 ≤ Lψ ∧ ∀ z y, ‖ψ z - ψ y‖ ≤ Lψ * ‖z - y‖ := by
    obtain ⟨M, hM⟩ := (ψ.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
      (hψs.continuous_fderiv (by simp))
    refine ⟨max M 0, le_max_right _ _, fun z y => ?_⟩
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => (hψs.differentiable (by simp)) x)
      (fun x _ => (hM x).trans (le_max_left _ _)) convex_univ (mem_univ _) (mem_univ _)
  have hpdχ_bl : ∀ e : ℂ, ∃ C L : ℝ, 0 ≤ C ∧ 0 ≤ L ∧
      (∀ z, ‖pd e χ z‖ ≤ C) ∧ (∀ z y, ‖pd e χ z - pd e χ y‖ ≤ L * ‖z - y‖) := by
    intro e
    have hcd : ContDiff ℝ ∞ (pd e χ) := contDiff_pd hχs e
    have hcs : HasCompactSupport (pd e χ) := hasCompactSupport_pd χ.hasCompactSupport e
    obtain ⟨C0, hC0'⟩ := hcs.exists_bound_of_continuous hcd.continuous
    obtain ⟨L0, hL0'⟩ := (hcs.fderiv ℝ).exists_bound_of_continuous
      (hcd.continuous_fderiv (by simp))
    refine ⟨max C0 0, max L0 0, le_max_right _ _, le_max_right _ _,
      fun z => (hC0' z).trans (le_max_left _ _), fun z y => ?_⟩
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun x _ => (hcd.differentiable (by simp)) x)
      (fun x _ => (hL0' x).trans (le_max_left _ _)) convex_univ (mem_univ _) (mem_univ _)
  obtain ⟨Lχ, hLχ0, hLχ⟩ := hχ_lip
  obtain ⟨Lψ, hLψ0, hLψ⟩ := hψ_lip
  obtain ⟨C1x, L1x, hC1x0, hL1x0, hC1x, hL1x⟩ := hpdχ_bl 1
  obtain ⟨C1y, L1y, hC1y0, hL1y0, hC1y, hL1y⟩ := hpdχ_bl I
  set Bψ : ℝ := max 1 (Real.sqrt (2 * max Lψ 1)) with hBψdef
  have hBψ_pos : 0 < Bψ := lt_of_lt_of_le one_pos (le_max_left _ _)
  set ε₁ : ℝ := ε₀ / Bψ with hε₁def
  have hε₁_pos : 0 < ε₁ := div_pos hε₀ hBψ_pos
  set M_c : ℝ := max 1 (max (max C1x L1x) (max (max C1y L1y) (max Lχ 1))) with hMcdef
  have hMc1 : 1 ≤ M_c := le_max_left _ _
  have hMc0 : 0 ≤ M_c := zero_le_one.trans hMc1
  set C₁ : ℝ := C₀ * (4 * (1 + ε₀) * (M_c + Real.sqrt (2 * M_c * M_c))) with hC₁def
  have hC₁_pos : 0 < C₁ := by positivity
  refine ⟨ε₁, C₁, hε₁_pos, hC₁_pos, fun w R Ae a_w L_w a_b L_b a_R L_R
      haw hLw hab hLb haR hLR hw hEq hwb hwl hbb hbl hRb hRl habε hrtε => ?_⟩
  have hχ_supp3 : ∀ z, z ∉ closedBall (0 : ℂ) 3 → (χ : ℂ → ℝ) z = 0 := fun z hz => by
    apply χ.zero_of_le_dist
    rw [mem_closedBall, dist_zero_right, not_le] at hz
    show (2 : ℝ) ≤ dist z 0
    rw [dist_zero_right]; linarith
  have hψ_supp3 : ∀ z, z ∉ closedBall (0 : ℂ) 3 → (ψ : ℂ → ℝ) z = 0 := fun z hz => by
    apply ψ.zero_of_le_dist
    rw [mem_closedBall, dist_zero_right, not_le] at hz
    show (3 : ℝ) ≤ dist z 0
    rw [dist_zero_right]; linarith
  have hχ_zero2 : ∀ z : ℂ, 2 < ‖z‖ → (χ : ℂ → ℝ) =ᶠ[𝓝 z] fun _ => 0 := fun z hz => by
    refine Filter.mem_of_superset ((isOpen_lt continuous_const continuous_norm).mem_nhds hz)
      fun x (hx : 2 < ‖x‖) => χ.zero_of_le_dist (by rw [dist_zero_right]; exact hx.le)
  have hpdχ_supp3 : ∀ e z, z ∉ closedBall (0 : ℂ) 3 → pd e χ z = 0 := fun e z hz => by
    rw [mem_closedBall, dist_zero_right, not_le] at hz
    simp [pd, (hχ_zero2 z (by linarith)).fderiv_eq]
  have hχ_norm : ∀ z, ‖(χ : ℂ → ℝ) z‖ ≤ 1 := fun z => by
    rw [Real.norm_of_nonneg χ.nonneg]; exact χ.le_one
  have hψ_norm : ∀ z, ‖(ψ : ℂ → ℝ) z‖ ≤ 1 := fun z => by
    rw [Real.norm_of_nonneg ψ.nonneg]; exact ψ.le_one
  -- Define W = χ • w, b = ψ • devI Ae
  set W : ℂ → Cn n := fun z => χ z • w z with hWdef
  set b : ℂ → Cn n →L[ℝ] Cn n := fun z => ψ z • devI (Ae z) with hbdef
  have hW_cd : ContDiff ℝ 1 W := by
    refine contDiff_iff_contDiffAt.2 fun z => ?_
    by_cases hz : ‖z‖ < 3
    · have h1 : ContDiffAt ℝ 1 w z :=
        hw.contDiffAt (isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff]; linarith))
      exact (hχs.contDiffAt.of_le (by simp)).smul h1
    · have h2 : 2 < ‖z‖ := by linarith [not_lt.1 hz]
      have h0 : W =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [hχ_zero2 z h2] with x hx
        show χ x • w x = 0; rw [hx, zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq h0
  have hW_supp : ∀ z, 3 < ‖z‖ → W z = 0 := fun z hz => by
    show χ z • w z = 0
    rw [hχ_supp3 z (by rw [mem_closedBall, dist_zero_right]; linarith), zero_smul]
  have hb_supp : ∀ z, 3 < ‖z‖ → b z = 0 := fun z hz => by
    show ψ z • devI (Ae z) = 0
    rw [hψ_supp3 z (by rw [mem_closedBall, dist_zero_right]; linarith), zero_smul]
  -- Bound HolBd (1/2) b ε₀
  have hb_hol : HolBd (1 / 2) b ε₀ := by
    obtain ⟨hbb', hbl'⟩ := cutoff_bound_lip zero_le_one hLψ0 hab hLb hψ_norm hLψ hψ_supp3 hbb hbl
    have h1 := holBd_of_bound_lip (by positivity) (by positivity) hbb' hbl'
    refine h1.mono ?_
    rw [max_le_iff]
    constructor
    · calc 1 * a_b = a_b := one_mul _
        _ ≤ ε₁ := habε
        _ = ε₀ / Bψ := rfl
        _ ≤ ε₀ / 1 := div_le_div_of_nonneg_left hε₀.le one_pos (le_max_left _ _)
        _ = ε₀ := div_one _
    · have h2 : 2 * (1 * a_b) * (Lψ * a_b + 1 * L_b) ≤
          (2 * max Lψ 1) * (a_b * (a_b + L_b)) := by
        have hLψm : Lψ ≤ max Lψ 1 := le_max_left _ _
        have h1m : 1 ≤ max Lψ 1 := le_max_right _ _
        nlinarith [mul_nonneg hab hab, mul_nonneg hab hLb]
      calc Real.sqrt (2 * (1 * a_b) * (Lψ * a_b + 1 * L_b))
          ≤ Real.sqrt ((2 * max Lψ 1) * (a_b * (a_b + L_b))) := Real.sqrt_le_sqrt h2
        _ = Real.sqrt (2 * max Lψ 1) * Real.sqrt (a_b * (a_b + L_b)) :=
            Real.sqrt_mul (by positivity) _
        _ ≤ Bψ * ε₁ := mul_le_mul (le_max_right _ _) hrtε (Real.sqrt_nonneg _) hBψ_pos.le
        _ = ε₀ := by rw [hε₁def, mul_div_cancel₀ _ hBψ_pos.ne']
  -- Define k and verify dbar W = k + b (dbar W + dz W)
  set t1 : ℂ → Cn n := fun z => pd 1 χ z • w z with ht1def
  set t2 : ℂ → Cn n := fun z => pd I χ z • w z with ht2def
  set t3 : ℂ → Cn n := fun z => χ z • R z with ht3def
  set k : ℂ → Cn n := fun z =>
    (2 : ℝ)⁻¹ • (t1 z + I • t2 z + I • t3 z) - b z (t1 z) with hkdef
  have hk_supp : ∀ z, 3 < ‖z‖ → k z = 0 := fun z hz => by
    have hnot : z ∉ closedBall (0 : ℂ) 3 := by rw [mem_closedBall, dist_zero_right]; linarith
    simp [hkdef, ht1def, ht2def, ht3def, hpdχ_supp3 1 z hnot, hpdχ_supp3 I z hnot,
      hχ_supp3 z hnot, hb_supp z hz]
  have heqW : ∀ z, dbar W z = k z + b z (dbar W z + dz W z) := by
    intro z
    have hsumW : dbar W z + dz W z = pd 1 W z := by simp only [dbar, dz]; module
    rw [hsumW]
    by_cases hz : ‖z‖ ≤ 2
    · have hz3 : z ∈ closedBall (0 : ℂ) 3 := by rw [mem_closedBall, dist_zero_right]; linarith
      have hz4 : z ∈ ball (0 : ℂ) 4 := by rw [mem_ball_zero_iff]; linarith
      have hψ1 : ψ z = 1 := ψ.one_of_mem_closedBall (by rw [mem_closedBall, dist_zero_right]; exact hz)
      have hwd : DifferentiableAt ℝ w z := (hw.contDiffAt (isOpen_ball.mem_nhds hz4)).differentiableAt le_rfl
      have hpdW : ∀ e : ℂ, pd e W z = pd e χ z • w z + χ z • pd e w z := fun e => by
        have h := ((hχs.differentiable (by simp)) z).hasFDerivAt.smul hwd.hasFDerivAt
        simp only [pd, hWdef]
        rw [h.fderiv]
        simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
          ContinuousLinearMap.smulRight_apply]
        abel
      have hb_eq : b z = devI (Ae z) := by
        show ψ z • devI (Ae z) = devI (Ae z)
        rw [hψ1, one_smul]
      rw [dbar, hpdW 1, hpdW I]
      change (2 : ℝ)⁻¹ • ((pd 1 χ z • w z + χ z • pd 1 w z) +
          I • (pd I χ z • w z + χ z • pd I w z)) =
        ((2 : ℝ)⁻¹ • (pd 1 χ z • w z + I • (pd I χ z • w z) + I • (χ z • R z)) -
          b z (pd 1 χ z • w z)) + b z (pd 1 χ z • w z + χ z • pd 1 w z)
      rw [hb_eq]
      exact dbar_cutoff_alg (Ae z) (χ z) (pd 1 χ z) (pd I χ z) (w z) (pd 1 w z) (pd I w z)
        (R z) (hEq z hz3)
    · have hz2 : 2 < ‖z‖ := not_le.1 hz
      have hW0 : W =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [hχ_zero2 z hz2] with x hx
        show χ x • w x = 0; rw [hx, zero_smul]
      have hpdW0 : ∀ e : ℂ, pd e W z = 0 := fun e => by simp [pd, hW0.fderiv_eq]
      have hpdχ0 : ∀ e : ℂ, pd e χ z = 0 := fun e => by simp [pd, (hχ_zero2 z hz2).fderiv_eq]
      have hχ0 : χ z = 0 := (hχ_zero2 z hz2).eq_of_nhds
      simp [dbar, hpdW0, hkdef, ht1def, ht2def, ht3def, hpdχ0, hχ0]
  -- Bound HolBd (1/2) for t1, t2, t3
  have ht1_hol : HolBd (1 / 2) t1
      ((M_c + Real.sqrt (2 * M_c * M_c)) * (a_w + Real.sqrt (a_w * (a_w + L_w)))) :=
    holBd_cutoff_mul hC1x0 hL1x0 haw hLw hMc0
      (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
      (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
      hC1x hL1x (hpdχ_supp3 1) hwb hwl
  have ht2_hol : HolBd (1 / 2) t2
      ((M_c + Real.sqrt (2 * M_c * M_c)) * (a_w + Real.sqrt (a_w * (a_w + L_w)))) :=
    holBd_cutoff_mul hC1y0 hL1y0 haw hLw hMc0
      (le_trans (le_max_left _ _)
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
      (le_trans (le_max_right _ _)
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
      hC1y hL1y (hpdχ_supp3 I) hwb hwl
  have ht3_hol : HolBd (1 / 2) t3
      ((M_c + Real.sqrt (2 * M_c * M_c)) * (a_R + Real.sqrt (a_R * (a_R + L_R)))) :=
    holBd_cutoff_mul zero_le_one hLχ0 haR hLR hMc0 hMc1
      (le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
      hχ_norm hLχ hχ_supp3 hRb hRl
  -- Combine into HolBd (1/2) k
  have hk_hol : HolBd (1 / 2) k
      (4 * (1 + ε₀) * (M_c + Real.sqrt (2 * M_c * M_c)) *
        (a_w + a_R + Real.sqrt (a_w * (a_w + L_w)) + Real.sqrt (a_R * (a_R + L_R)))) :=
    holBd_k_combine hε₀ (add_nonneg hMc0 (Real.sqrt_nonneg _)) haw haR hb_hol
      ht1_hol ht2_hol ht3_hol
  have hW0 := hbound b k W _ hb_hol hb_supp hk_hol hk_supp hW_cd hW_supp heqW
  have hW_eq_w : W =ᶠ[𝓝 (0 : ℂ)] w := by
    refine Filter.mem_of_superset (ball_mem_nhds (0 : ℂ) one_pos) fun x hx => ?_
    show χ x • w x = w x
    rw [χ.one_of_mem_closedBall (by rw [mem_closedBall]; exact (mem_ball.1 hx).le), one_smul]
  rw [← hW_eq_w.fderiv_eq]
  refine hW0.trans_eq ?_
  rw [hC₁def]; ring

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Elliptic.Core
