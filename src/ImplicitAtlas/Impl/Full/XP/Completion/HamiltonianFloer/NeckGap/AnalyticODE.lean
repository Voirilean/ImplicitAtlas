import Mathlib

/-!
# Local real-analytic solutions of linear ODEs via Cauchy majorants

Given a real Banach space `W` and a real-analytic operator family `L : ℝ → (W →L[ℝ] W)` near `t₀`,
we construct a power-series solution `y(t) = ∑' n, (t - t₀)^n • c n` of the linear ODE
`y'(t) = L(t)(y(t))`, `y(t₀) = y₀`, with explicit radius `δ > 0` independent of `y₀`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckGap

open Filter Metric Set Topology
open scoped ContDiff NNReal ENNReal

section AnalyticODE

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Inductive Taylor coefficients for the linear ODE `y' = L(t) y`, `y(t₀) = y₀`. -/
def odeCoeff (a : ℕ → (W →L[ℝ] W)) (y₀ : W) : ℕ → W
  | 0 => y₀
  | n + 1 => ((n + 1 : ℝ)⁻¹) • ∑ k ∈ Finset.range (n + 1), a k (odeCoeff a y₀ (n - k))

/-- Elementary Cauchy majorant: if `‖a k‖ ≤ M * R^k`, then `‖c n‖ ≤ ‖y₀‖ * (max R M + 1)^n`. -/
theorem odeCoeff_norm_le {a : ℕ → (W →L[ℝ] W)} {M R : ℝ} (hM : 0 ≤ M) (hR : 0 ≤ R)
    (ha : ∀ k, ‖a k‖ ≤ M * R ^ k) (y₀ : W) :
    ∀ n, ‖odeCoeff a y₀ n‖ ≤ ‖y₀‖ * (max R M + 1) ^ n := by
  set K : ℝ := max R M + 1 with hK_def
  have hRK : R ≤ K := le_trans (le_max_left R M) (by linarith only [hK_def])
  have hMK : M ≤ K := le_trans (le_max_right R M) (by linarith only [hK_def])
  have hKpos : 0 < K := by linarith only [hR, le_max_left R M, hK_def]
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      simp only [odeCoeff, pow_zero, mul_one, le_refl]
    | succ m =>
      rw [odeCoeff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hsum :
          ‖∑ k ∈ Finset.range (m + 1), a k (odeCoeff a y₀ (m - k))‖ ≤
            (m + 1 : ℝ) * (M * ‖y₀‖ * K ^ m) := by
        calc
          ‖∑ k ∈ Finset.range (m + 1), a k (odeCoeff a y₀ (m - k))‖
              ≤ ∑ k ∈ Finset.range (m + 1), ‖a k (odeCoeff a y₀ (m - k))‖ :=
                norm_sum_le _ _
          _ ≤ ∑ _k ∈ Finset.range (m + 1), (M * ‖y₀‖ * K ^ m) := by
                refine Finset.sum_le_sum fun k hk => ?_
                have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
                have hmk_lt : m - k < m + 1 := Nat.lt_succ_of_le (Nat.sub_le m k)
                have hc := ih (m - k) hmk_lt
                have hak := ha k
                have hRk : R ^ k ≤ K ^ k := pow_le_pow_left₀ hR hRK k
                have hpow : K ^ k * K ^ (m - k) = K ^ m := by
                  rw [← pow_add, Nat.add_sub_cancel' hkm]
                calc
                  ‖a k (odeCoeff a y₀ (m - k))‖
                      ≤ ‖a k‖ * ‖odeCoeff a y₀ (m - k)‖ := (a k).le_opNorm _
                  _ ≤ (M * R ^ k) * (‖y₀‖ * K ^ (m - k)) := by gcongr
                  _ ≤ (M * K ^ k) * (‖y₀‖ * K ^ (m - k)) := by gcongr
                  _ = M * ‖y₀‖ * (K ^ k * K ^ (m - k)) := by ring
                  _ = M * ‖y₀‖ * K ^ m := by rw [hpow]
          _ = (m + 1 : ℝ) * (M * ‖y₀‖ * K ^ m) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      have hpos_m : (0 : ℝ) < (m + 1 : ℝ) := by positivity
      calc
        (m + 1 : ℝ)⁻¹ * ‖∑ k ∈ Finset.range (m + 1), a k (odeCoeff a y₀ (m - k))‖
            ≤ (m + 1 : ℝ)⁻¹ * ((m + 1 : ℝ) * (M * ‖y₀‖ * K ^ m)) := by gcongr
        _ = M * ‖y₀‖ * K ^ m := by field_simp [hpos_m.ne']
        _ ≤ K * ‖y₀‖ * K ^ m := by gcongr
        _ = ‖y₀‖ * K ^ (m + 1) := by rw [pow_succ]; ring

/-- Antidiagonal equivalence `(Σ n : ℕ, Fin (n + 1)) ≃ ℕ × ℕ`. -/
def antidiagEquiv : (Σ n : ℕ, Fin (n + 1)) ≃ ℕ × ℕ where
  toFun p := (p.2.val, p.1 - p.2.val)
  invFun q := ⟨q.1 + q.2, ⟨q.1, Nat.lt_succ_of_le (Nat.le_add_right q.1 q.2)⟩⟩
  left_inv := by
    rintro ⟨n, ⟨k, hk⟩⟩
    ext
    · dsimp only
      omega
    · refine (Fin.heq_ext_iff (by dsimp only; omega)).mpr rfl
  right_inv := by
    rintro ⟨k, j⟩
    ext
    · dsimp only
    · dsimp only
      omega

omit [NormedSpace ℝ W] in
/-- Re-indexing a summable series on `ℕ × ℕ` along antidiagonals `k + j = n`. -/
private theorem tsum_prod_eq_tsum_antidiag {F : ℕ × ℕ → W} (hF : Summable F) :
    ∑' q : ℕ × ℕ, F q = ∑' n : ℕ, ∑ k : Fin (n + 1), F (k.val, n - k.val) := by
  have h1 : ∑' p : (Σ n : ℕ, Fin (n + 1)), F (antidiagEquiv p) = ∑' q : ℕ × ℕ, F q :=
    antidiagEquiv.tsum_eq F
  rw [← h1]
  have hF_comp : Summable (fun p => F (antidiagEquiv p)) :=
    (Equiv.summable_iff antidiagEquiv).mpr hF
  rw [tsum_sigma' (fun _ => (hasSum_fintype _).summable) hF_comp]
  congr 1
  funext n
  exact tsum_fintype (fun k : Fin (n + 1) => F (antidiagEquiv ⟨n, k⟩))

/-- Summability of `(n : ℝ) * r^(n - 1) * (C * K^n)` when `0 ≤ r`, `0 < K`, and `r * K < 1`. -/
private theorem summable_deriv_majorant {r K C : ℝ} (hr : 0 ≤ r) (hK : 0 < K) (hrK : r * K < 1) :
    Summable (fun n : ℕ => (n : ℝ) * r ^ (n - 1) * (C * K ^ n)) := by
  have hnorm : ‖r * K‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hrK
  have h1 : Summable (fun m : ℕ => (m : ℝ) * (r * K) ^ m) := by
    have h := summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
    exact h.congr fun m => by rw [pow_one]
  have h2 : Summable (fun m : ℕ => (r * K) ^ m) :=
    summable_geometric_of_lt_one (by positivity) hrK
  have h3 : Summable (fun m : ℕ => (C * K) * ((m : ℝ) * (r * K) ^ m + (r * K) ^ m)) :=
    (h1.add h2).mul_left (C * K)
  refine (summable_nat_add_iff 1).mp ?_
  refine h3.congr fun m => ?_
  simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, pow_succ, mul_pow]
  ring

/-- Term-by-term differentiation of a power series `∑' n, (z - t₀)^n • c n` inside `ball t₀ K⁻¹`. -/
private theorem odeSeries_hasDerivAt [CompleteSpace W] {c : ℕ → W} {C K t₀ t : ℝ} (hK : 0 < K)
    (hc : ∀ n, ‖c n‖ ≤ C * K ^ n) (ht : |t - t₀| < K⁻¹) :
    HasDerivAt (fun z : ℝ => ∑' n : ℕ, (z - t₀) ^ n • c n)
      (∑' n : ℕ, ((n : ℝ) * (t - t₀) ^ (n - 1)) • c n) t := by
  set r' : ℝ := (|t - t₀| + K⁻¹) / 2 with hr'_def
  have hr'_gt : |t - t₀| < r' := by linarith only [ht, hr'_def]
  have hr'_lt : r' < K⁻¹ := by linarith only [ht, hr'_def]
  have hr'_pos : 0 < r' := lt_of_le_of_lt (abs_nonneg _) hr'_gt
  have hr'K_lt : r' * K < 1 := by
    have hmul : r' * K < K⁻¹ * K := mul_lt_mul_of_pos_right hr'_lt hK
    rwa [inv_mul_cancel₀ hK.ne'] at hmul
  have hu_sum : Summable (fun n : ℕ => (n : ℝ) * r' ^ (n - 1) * (C * K ^ n)) :=
    summable_deriv_majorant hr'_pos.le hK hr'K_lt
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun n z => (z - t₀) ^ n • c n)
    (g' := fun n z => ((n : ℝ) * (z - t₀) ^ (n - 1)) • c n)
    hu_sum Metric.isOpen_ball (convex_ball t₀ r').isPreconnected ?_ ?_
    (Metric.mem_ball_self hr'_pos) ?_ ?_
  · intro n z _
    have h1 : HasDerivAt (fun w : ℝ => (w - t₀) ^ n) ((n : ℝ) * (z - t₀) ^ (n - 1) * 1) z :=
      ((hasDerivAt_id z).sub_const t₀).pow n
    rw [mul_one] at h1
    exact h1.smul_const (c n)
  · intro n z hz
    rw [Metric.mem_ball, Real.dist_eq] at hz
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg n), abs_pow]
    have hzpow : |z - t₀| ^ (n - 1) ≤ r' ^ (n - 1) :=
      pow_le_pow_left₀ (abs_nonneg _) hz.le _
    have hcn := hc n
    gcongr
  · refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
    have hn0 : n ≠ 0 := by
      intro h0
      exact hn (Finset.mem_singleton.mpr h0)
    dsimp only
    rw [sub_self, zero_pow hn0, zero_smul]
  · rw [Metric.mem_ball, Real.dist_eq]
    exact hr'_gt

/-- Single antidiagonal sum equals `((n + 1) * h^n) • odeCoeff a y₀ (n + 1)`. -/
private theorem antidiag_sum_eq_odeCoeff (a : ℕ → (W →L[ℝ] W)) (y₀ : W) (h : ℝ) (n : ℕ) :
    (∑ k : Fin (n + 1), (h ^ k.val • a k.val) (h ^ (n - k.val) • odeCoeff a y₀ (n - k.val))) =
      ((n + 1 : ℝ) * h ^ n) • odeCoeff a y₀ (n + 1) := by
  rw [Fin.sum_univ_eq_sum_range
    (fun k => (h ^ k • a k) (h ^ (n - k) • odeCoeff a y₀ (n - k))) (n + 1)]
  have hsum_eq :
      (∑ k ∈ Finset.range (n + 1), (h ^ k • a k) (h ^ (n - k) • odeCoeff a y₀ (n - k))) =
        h ^ n • ∑ k ∈ Finset.range (n + 1), a k (odeCoeff a y₀ (n - k)) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [ContinuousLinearMap.smul_apply, map_smul, smul_smul, ← pow_add,
      Nat.sub_add_cancel hkn]
  rw [hsum_eq]
  have hpos : (n + 1 : ℝ) ≠ 0 := by positivity
  simp only [odeCoeff, smul_smul]
  congr 1
  field_simp [hpos]

/-- Absolute summability of the Cauchy product array on `ℕ × ℕ`. -/
private theorem odeSeries_prod_summable [CompleteSpace W] {a : ℕ → (W →L[ℝ] W)}
    {M R h : ℝ} (hM : 0 ≤ M) (hR : 0 ≤ R) (ha : ∀ k, ‖a k‖ ≤ M * R ^ k)
    (y₀ : W) (hhK : |h| * (max R M + 1) < 1) :
    Summable (fun q : ℕ × ℕ => (h ^ q.1 • a q.1) (h ^ q.2 • odeCoeff a y₀ q.2)) := by
  set K : ℝ := max R M + 1 with hK_def
  have hRK : R ≤ K := le_trans (le_max_left R M) (by linarith only [hK_def])
  have hc_bound : ∀ n, ‖odeCoeff a y₀ n‖ ≤ ‖y₀‖ * K ^ n :=
    odeCoeff_norm_le hM hR ha y₀
  have hhR : |h| * R < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hRK (abs_nonneg h)) hhK
  refine Summable.of_norm ?_
  have hs1 : Summable (fun k : ℕ => M * (|h| * R) ^ k) :=
    (summable_geometric_of_lt_one (by positivity) hhR).mul_left M
  have hs2 : Summable (fun j : ℕ => ‖y₀‖ * (|h| * K) ^ j) :=
    (summable_geometric_of_lt_one (by positivity) hhK).mul_left ‖y₀‖
  have hsprod : Summable (fun q : ℕ × ℕ => (M * (|h| * R) ^ q.1) * (‖y₀‖ * (|h| * K) ^ q.2)) :=
    hs1.mul_of_nonneg hs2 (fun _ => by positivity) (fun _ => by positivity)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => ?_) hsprod
  have h1 : ‖(h ^ q.1 • a q.1) (h ^ q.2 • odeCoeff a y₀ q.2)‖ ≤
      |h| ^ q.1 * |h| ^ q.2 * (‖a q.1‖ * ‖odeCoeff a y₀ q.2‖) := by
    have hFq : (h ^ q.1 • a q.1) (h ^ q.2 • odeCoeff a y₀ q.2) =
        (h ^ q.1 * h ^ q.2) • a q.1 (odeCoeff a y₀ q.2) := by
      simp only [ContinuousLinearMap.smul_apply, map_smul, smul_smul, mul_comm]
    rw [hFq, norm_smul, Real.norm_eq_abs, abs_mul, abs_pow, abs_pow]
    exact mul_le_mul_of_nonneg_left ((a q.1).le_opNorm _) (by positivity)
  calc
    ‖(h ^ q.1 • a q.1) (h ^ q.2 • odeCoeff a y₀ q.2)‖
        ≤ |h| ^ q.1 * |h| ^ q.2 * (‖a q.1‖ * ‖odeCoeff a y₀ q.2‖) := h1
    _ ≤ |h| ^ q.1 * |h| ^ q.2 * ((M * R ^ q.1) * (‖y₀‖ * K ^ q.2)) := by
          gcongr
          · exact ha q.1
          · exact hc_bound q.2
    _ = (M * (|h| * R) ^ q.1) * (‖y₀‖ * (|h| * K) ^ q.2) := by
          rw [mul_pow, mul_pow]; ring

/-- Bilinear Cauchy product identifying the derivative series with `Lval (∑' n, h^n • c n)`. -/
private theorem odeSeries_cauchy_product [CompleteSpace W] {a : ℕ → (W →L[ℝ] W)} {Lval : W →L[ℝ] W}
    {M R h : ℝ} (hM : 0 ≤ M) (hR : 0 ≤ R) (ha : ∀ k, ‖a k‖ ≤ M * R ^ k)
    (y₀ : W) (hL : HasSum (fun k : ℕ => h ^ k • a k) Lval)
    (hhK : |h| * (max R M + 1) < 1) :
    (∑' n : ℕ, ((n : ℝ) * h ^ (n - 1)) • odeCoeff a y₀ n) =
      Lval (∑' j : ℕ, h ^ j • odeCoeff a y₀ j) := by
  set K : ℝ := max R M + 1 with hK_def
  have hKpos : 0 < K := by linarith only [hR, le_max_left R M, hK_def]
  have hc_bound : ∀ n, ‖odeCoeff a y₀ n‖ ≤ ‖y₀‖ * K ^ n :=
    odeCoeff_norm_le hM hR ha y₀
  have hy_summable : Summable (fun j : ℕ => h ^ j • odeCoeff a y₀ j) := by
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_)
      ((summable_geometric_of_lt_one (by positivity) hhK).mul_left ‖y₀‖)
    rw [norm_smul, Real.norm_eq_abs, abs_pow]
    calc
      |h| ^ j * ‖odeCoeff a y₀ j‖ ≤ |h| ^ j * (‖y₀‖ * K ^ j) := by gcongr; exact hc_bound j
      _ = ‖y₀‖ * (|h| * K) ^ j := by rw [mul_pow]; ring
  have hF_sum : Summable (fun q : ℕ × ℕ => (h ^ q.1 • a q.1) (h ^ q.2 • odeCoeff a y₀ q.2)) :=
    odeSeries_prod_summable hM hR ha y₀ hhK
  have hsum_iter :
      (∑' q : ℕ × ℕ, (h ^ q.1 • a q.1) (h ^ q.2 • odeCoeff a y₀ q.2)) =
        Lval (∑' j : ℕ, h ^ j • odeCoeff a y₀ j) := by
    have hrow : ∀ k : ℕ, Summable (fun j : ℕ => (h ^ k • a k) (h ^ j • odeCoeff a y₀ j)) :=
      fun k => (hy_summable.hasSum.map (h ^ k • a k).toLinearMap.toAddMonoidHom
        (h ^ k • a k).continuous).summable
    rw [tsum_prod' hF_sum hrow]
    have hinner : ∀ k : ℕ,
        (∑' j : ℕ, (h ^ k • a k) (h ^ j • odeCoeff a y₀ j)) =
          (h ^ k • a k) (∑' j : ℕ, h ^ j • odeCoeff a y₀ j) :=
      fun k => ((h ^ k • a k).map_tsum hy_summable).symm
    simp_rw [hinner]
    let yVal : W := ∑' j : ℕ, h ^ j • odeCoeff a y₀ j
    let ev : (W →L[ℝ] W) →+ W :=
      { toFun := fun T => T yVal
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hev_cont : Continuous ev := continuous_id.clm_apply continuous_const
    exact (hL.map ev hev_cont).tsum_eq
  have hsum_anti :
      (∑' q : ℕ × ℕ, (h ^ q.1 • a q.1) (h ^ q.2 • odeCoeff a y₀ q.2)) =
        ∑' n : ℕ, ((n : ℝ) * h ^ (n - 1)) • odeCoeff a y₀ n := by
    rw [tsum_prod_eq_tsum_antidiag hF_sum]
    simp_rw [antidiag_sum_eq_odeCoeff a y₀ h]
    have hs_deriv : Summable (fun n : ℕ => ((n : ℝ) * h ^ (n - 1)) • odeCoeff a y₀ n) := by
      refine Summable.of_norm ?_
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
        (summable_deriv_majorant (C := ‖y₀‖) (abs_nonneg h) hKpos hhK)
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg n), abs_pow]
      have hcn := hc_bound n
      gcongr
    rw [tsum_eq_zero_add hs_deriv]
    simp only [Nat.cast_zero, zero_mul, zero_smul, zero_add, Nat.cast_add, Nat.cast_one,
      Nat.add_sub_cancel]
  rw [← hsum_anti, hsum_iter]

/-- Local real-analytic linear ODE solver: around any `t₀` where `L : ℝ → (W →L[ℝ] W)` is
real-analytic, there exists a radius `δ > 0` (independent of the initial vector `y₀`) such that
for every `y₀ : W`, there is a real-analytic solution `y` on `Metric.ball t₀ δ` with `y t₀ = y₀`
and `HasDerivAt y (L t (y t)) t`. -/
theorem local_analytic_linear_ode [CompleteSpace W] {L : ℝ → (W →L[ℝ] W)} {t₀ : ℝ}
    (hL : AnalyticAt ℝ L t₀) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ y₀ : W, ∃ y : ℝ → W,
        y t₀ = y₀ ∧
        (∀ t ∈ Metric.ball t₀ δ, HasDerivAt y (L t (y t)) t) ∧
        (∀ t ∈ Metric.ball t₀ δ, AnalyticAt ℝ y t) := by
  obtain ⟨p, r, hpr⟩ := hL
  obtain ⟨ρ, hρ_pos, hρ_lt_r⟩ : ∃ ρ : ℝ≥0, 0 < ρ ∧ (ρ : ℝ≥0∞) < r := by
    obtain ⟨u, hu0, hur⟩ := exists_between hpr.r_pos
    have hu_ne : u ≠ ⊤ := ne_top_of_lt hur
    exact ⟨u.toNNReal, ENNReal.toNNReal_pos hu0.ne' hu_ne, by rwa [ENNReal.coe_toNNReal hu_ne]⟩
  have hρ_lt_rad : (ρ : ℝ≥0∞) < p.radius := lt_of_lt_of_le hρ_lt_r hpr.r_le
  obtain ⟨θ, ⟨hθ0, hθ1⟩, M, hM_pos, hbound⟩ := p.norm_mul_pow_le_mul_pow_of_lt_radius hρ_lt_rad
  let a : ℕ → (W →L[ℝ] W) := fun k => p k (fun _ => (1 : ℝ))
  have hρR_pos : (0 : ℝ) < (ρ : ℝ) := NNReal.coe_pos.mpr hρ_pos
  set R : ℝ := (ρ : ℝ)⁻¹ with hR_def
  have hR_pos : 0 < R := inv_pos.mpr hρR_pos
  have ha_bound : ∀ k, ‖a k‖ ≤ M * R ^ k := by
    intro k
    have h1 : ‖a k‖ ≤ ‖p k‖ := by
      have h := (p k).le_opNorm (fun _ : Fin k => (1 : ℝ))
      simp only [norm_one, Finset.prod_const_one, mul_one] at h
      exact h
    have h2 : ‖p k‖ * (ρ : ℝ) ^ k ≤ M := by
      have hθpow : θ ^ k ≤ 1 := pow_le_one₀ hθ0.le hθ1.le
      calc
        ‖p k‖ * (ρ : ℝ) ^ k ≤ M * θ ^ k := hbound k
        _ ≤ M * 1 := by gcongr
        _ = M := mul_one M
    have hρk : (0 : ℝ) < (ρ : ℝ) ^ k := pow_pos hρR_pos k
    have h3 : ‖p k‖ ≤ M * R ^ k := by
      rw [hR_def, inv_pow, ← div_eq_mul_inv]
      exact (le_div_iff₀ hρk).mpr h2
    exact h1.trans h3
  set K : ℝ := max R M + 1 with hK_def
  have hRK : R ≤ K := le_trans (le_max_left R M) (by linarith only [hK_def])
  have hK_pos : 0 < K := by linarith only [hR_pos, hRK]
  have hR_lt_K : R < K := lt_of_le_of_lt (le_max_left R M) (by linarith only [hK_def])
  set δ : ℝ := K⁻¹ with hδ_def
  have hδ_pos : 0 < δ := inv_pos.mpr hK_pos
  have hδ_lt_ρ : δ < (ρ : ℝ) := by
    rw [hδ_def, inv_lt_comm₀ hK_pos hρR_pos]
    exact hR_lt_K
  refine ⟨δ, hδ_pos, fun y₀ => ?_⟩
  let c : ℕ → W := odeCoeff a y₀
  have hc_bound : ∀ n, ‖c n‖ ≤ ‖y₀‖ * K ^ n :=
    odeCoeff_norm_le hM_pos.le hR_pos.le ha_bound y₀
  let q : FormalMultilinearSeries ℝ ℝ W :=
    fun n => ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (c n)
  have hq_apply : ∀ (n : ℕ) (h : ℝ), q n (fun _ => h) = h ^ n • c n := fun n h => by
    simp only [q, ContinuousMultilinearMap.mkPiRing_apply, Finset.prod_const, Finset.card_fin]
  let δnn : ℝ≥0 := ⟨δ, hδ_pos.le⟩
  have hδnn_pos : (0 : ℝ≥0) < δnn := NNReal.coe_pos.mp (show (0 : ℝ) < (δnn : ℝ) from hδ_pos)
  have hq_rad : (δnn : ℝ≥0∞) ≤ q.radius := by
    refine q.le_radius_of_bound ‖y₀‖ fun n => ?_
    rw [ContinuousMultilinearMap.norm_mkPiRing]
    have hKδ : K * (δnn : ℝ) = 1 := mul_inv_cancel₀ hK_pos.ne'
    calc
      ‖c n‖ * (δnn : ℝ) ^ n ≤ (‖y₀‖ * K ^ n) * (δnn : ℝ) ^ n := by gcongr; exact hc_bound n
      _ = ‖y₀‖ * (K * (δnn : ℝ)) ^ n := by rw [mul_pow]; ring
      _ = ‖y₀‖ := by rw [hKδ, one_pow, mul_one]
  have hq_rad_pos : 0 < q.radius := lt_of_lt_of_le (ENNReal.coe_pos.mpr hδnn_pos) hq_rad
  let y : ℝ → W := fun t => q.sum (t - t₀)
  have hy_eq : ∀ t : ℝ, y t = ∑' n : ℕ, (t - t₀) ^ n • c n := fun t => by
    simp only [y, FormalMultilinearSeries.sum, hq_apply]
  have hy_fps : HasFPowerSeriesOnBall y q t₀ q.radius := by
    have h0 := (q.hasFPowerSeriesOnBall hq_rad_pos).comp_sub t₀
    simpa only [zero_add] using h0
  refine ⟨y, ?_, ?_, ?_⟩
  · rw [hy_eq, sub_self, tsum_eq_single 0]
    · simp only [pow_zero, one_smul, c, odeCoeff]
    · intro n hn
      rw [zero_pow hn, zero_smul]
  · intro t ht
    rw [Metric.mem_ball, Real.dist_eq] at ht
    have hy_deriv := odeSeries_hasDerivAt hK_pos hc_bound (by rwa [← hδ_def])
    have hhK : |t - t₀| * K < 1 := by
      have hmul : |t - t₀| * K < δ * K := mul_lt_mul_of_pos_right ht hK_pos
      rwa [hδ_def, inv_mul_cancel₀ hK_pos.ne'] at hmul
    have hL_hasSum : HasSum (fun k : ℕ => (t - t₀) ^ k • a k) (L t) := by
      have hmem : t - t₀ ∈ EMetric.ball (0 : ℝ) r := by
        rw [EMetric.mem_ball, edist_dist, dist_zero_right, Real.norm_eq_abs]
        calc
          ENNReal.ofReal |t - t₀| < ENNReal.ofReal (ρ : ℝ) :=
            (ENNReal.ofReal_lt_ofReal_iff hρR_pos).mpr (lt_trans ht hδ_lt_ρ)
          _ = (ρ : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
          _ < r := hρ_lt_r
      have hs := hpr.hasSum hmem
      have ht_eq : t₀ + (t - t₀) = t := add_sub_cancel t₀ t
      rw [ht_eq] at hs
      refine hs.congr_fun fun k => ?_
      have hfun : (fun _ : Fin k => t - t₀) = fun _ : Fin k => (t - t₀) • (1 : ℝ) := by
        funext _; simp only [smul_eq_mul, mul_one]
      rw [hfun, (p k).map_smul_univ, Finset.prod_const, Finset.card_fin]
    have hcp := odeSeries_cauchy_product hM_pos.le hR_pos.le ha_bound y₀ hL_hasSum
      (by rwa [← hK_def])
    have hy_fun : y = fun z : ℝ => ∑' n : ℕ, (z - t₀) ^ n • c n := funext hy_eq
    rw [hy_fun, ← hcp]
    exact hy_deriv
  · intro t ht
    refine hy_fps.analyticAt_of_mem ?_
    rw [EMetric.mem_ball, edist_dist]
    rw [Metric.mem_ball] at ht
    calc
      ENNReal.ofReal (dist t t₀) < ENNReal.ofReal δ :=
        (ENNReal.ofReal_lt_ofReal_iff hδ_pos).mpr ht
      _ = (δnn : ℝ≥0∞) := by
            change ENNReal.ofReal (δnn : ℝ) = (δnn : ℝ≥0∞)
            exact ENNReal.ofReal_coe_nnreal
      _ ≤ q.radius := hq_rad

end AnalyticODE

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckGap
