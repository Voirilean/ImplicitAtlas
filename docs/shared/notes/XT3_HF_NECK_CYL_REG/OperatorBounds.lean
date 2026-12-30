import ImplicitAtlas.Specs.Full.HF.NeckDecaySplit

/-!
# Skew-Symmetry, Derivative Pairing, and Uniform Coercivity of `J(t)`

Given `1`-periodic real-analytic (`ContDiff ℝ ⊤`) operator families `J, Γ : ℝ → (V →L[ℝ] V)` on an
arbitrary real inner product space `V` (without finite-dimensionality, completeness, or `J² = -1`),
assuming symmetry of `asymptoticOperator J Γ` on `PeriodicSmooth` sections and
`0 < asymptoticGap J Γ`, we prove:

1. `J_skew`: `⟨J t u, v⟩ = -⟨u, J t v⟩` for all `t, u, v`.
2. `J_deriv_pairing`: `⟨J'(t) u, v⟩ = ⟨J(t) Γ(t) u, v⟩ - ⟨u, J(t) Γ(t) v⟩`.
3. `norm_J_deriv_sub_J_Gamma_le`: `‖J'(t) v - J(t) Γ(t) v‖ ≤ ‖Γ(t)‖ * ‖J(t) v‖`.
4. `J_coercive`: `∃ m > 0, ∀ t v, m * ‖v‖ ≤ ‖J t v‖`.

The proof of `J_coercive` uses the explicit `1`-periodic real-analytic localized test section
`ξ_N(t) = cos(π (t - t₀))^(2N) • (v - (sin(2π (t - t₀)) / (2π)) • Γ(t₀) v)` together with exact
Wallis-integral recurrences, requiring neither ODE existence nor completion of `V`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckCylReg

open MeasureTheory Filter Topology
open ImplicitAtlas.Full
open scoped RealInnerProductSpace

/-! ### Periodicity, derivative, and integral utilities -/

lemma integral_Icc_eq_interval {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    ∫ t in Set.Icc a b, f t = ∫ t in a..b, f t := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hab]

lemma periodic_intervalIntegral_eq {f : ℝ → ℝ} (hper : ∀ t, f (t + 1) = f t) (a : ℝ) :
    ∫ t in a..(a + 1), f t = ∫ t in (0 : ℝ)..1, f t := by
  have hp : Function.Periodic f 1 := hper
  simpa using hp.intervalIntegral_add_eq a 0

lemma periodic_add_int {E : Type*} {f : ℝ → E} (hper : ∀ t, f (t + 1) = f t) (k : ℤ) (s : ℝ) :
    f (s + k) = f s := by
  induction k using Int.induction_on generalizing s with
  | hz => simp
  | hp n ih =>
    rw [show s + (((n : ℤ) + 1 : ℤ) : ℝ) = (s + ((n : ℤ) : ℝ)) + 1 by push_cast; ring, hper, ih]
  | hn n ih =>
    rw [← hper (s + (((-(n : ℤ) - 1 : ℤ) : ℝ))),
      show s + (((-(n : ℤ) - 1 : ℤ) : ℝ)) + 1 = s + ((-(n : ℤ) : ℤ) : ℝ) by push_cast; ring, ih]

lemma periodic_bounded_of_continuous {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hcont : Continuous f) (hper : ∀ t, f (t + 1) = f t) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, ‖f t‖ ≤ M := by
  obtain ⟨x₀, _, hx₀⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), Set.left_mem_Icc.mpr zero_le_one⟩ hcont.norm.continuousOn
  refine ⟨max ‖f x₀‖ 0, le_max_right _ _, fun t => ?_⟩
  have hfl : t = Int.fract t + (⌊t⌋ : ℤ) := by simp only [Int.fract, sub_add_cancel]
  have hshift : f t = f (Int.fract t) := by
    conv_lhs => rw [hfl]
    exact periodic_add_int hper ⌊t⌋ (Int.fract t)
  rw [hshift]
  exact (hx₀ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩).trans (le_max_left _ _)

lemma periodic_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    (hdiff : ∀ t, DifferentiableAt ℝ f t) (hper : ∀ t, f (t + 1) = f t) (t : ℝ) :
    deriv f (t + 1) = deriv f t := by
  have hadd : HasDerivAt (fun x : ℝ => x + 1) 1 t := by
    simpa using (hasDerivAt_id t).add_const (1 : ℝ)
  have h1 : HasDerivAt (fun x => f (x + 1)) (deriv f (t + 1)) t := by
    simpa using (hdiff (t + 1)).hasDerivAt.scomp t hadd
  rw [show (fun x => f (x + 1)) = f from funext hper] at h1
  exact h1.unique (hdiff t).hasDerivAt

lemma abs_cos_sub_one_le (y : ℝ) : |Real.cos y - 1| ≤ |y| := by
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Real.cos) (f' := fun u => -Real.sin u) (s := Set.uIcc 0 y)
    (fun u _ => (Real.hasDerivAt_cos u).hasDerivWithinAt)
    (fun u _ => by rw [Real.norm_eq_abs, abs_neg]; exact Real.abs_sin_le_one u)
    (convex_uIcc 0 y) Set.left_mem_uIcc Set.right_mem_uIcc
  simpa [Real.norm_eq_abs, Real.cos_zero] using hmvt

lemma abs_sin_sub_self_le (y : ℝ) : |Real.sin y - y| ≤ y ^ 2 := by
  have hbound : ∀ u ∈ Set.uIcc 0 y, ‖Real.cos u - 1‖ ≤ |y| := fun u hu => by
    rw [Real.norm_eq_abs]
    have hu_le : |u| ≤ |y| := by
      rcases le_total 0 y with hy | hy
      · rw [Set.uIcc_of_le hy] at hu
        rw [abs_of_nonneg hu.1, abs_of_nonneg hy]; exact hu.2
      · rw [Set.uIcc_of_ge hy] at hu
        rw [abs_of_nonpos hu.2, abs_of_nonpos hy]; linarith only [hu.1]
    exact (abs_cos_sub_one_le u).trans hu_le
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => Real.sin t - t) (f' := fun u => Real.cos u - 1) (s := Set.uIcc 0 y)
    (fun u _ => ((Real.hasDerivAt_sin u).sub (hasDerivAt_id u)).hasDerivWithinAt)
    hbound (convex_uIcc 0 y) Set.left_mem_uIcc Set.right_mem_uIcc
  simpa [Real.norm_eq_abs, sq] using hmvt

/-! ### Real-analytic `1`-periodic cosine-power kernel -/

def cosPowKernel (t₀ : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  (Real.cos (Real.pi * (t - t₀))) ^ (2 * N)

lemma cosPowKernel_contDiff (t₀ : ℝ) (N : ℕ) : ContDiff ℝ ⊤ (cosPowKernel t₀ N) := by
  unfold cosPowKernel
  exact (Real.contDiff_cos.comp
    (contDiff_const.mul (contDiff_id.sub contDiff_const))).pow (2 * N)

lemma cosPowKernel_periodic (t₀ : ℝ) (N : ℕ) (t : ℝ) :
    cosPowKernel t₀ N (t + 1) = cosPowKernel t₀ N t := by
  unfold cosPowKernel
  have harg : Real.pi * (t + 1 - t₀) = Real.pi * (t - t₀) + Real.pi := by ring
  rw [harg, Real.cos_add_pi, pow_mul, neg_sq, ← pow_mul]

lemma cosPowKernel_nonneg (t₀ : ℝ) (N : ℕ) (t : ℝ) : 0 ≤ cosPowKernel t₀ N t := by
  unfold cosPowKernel
  rw [pow_mul]
  exact pow_nonneg (sq_nonneg _) N

lemma eq_zero_of_integral_cosPowKernel_eq_zero {h : ℝ → ℝ}
    (hcont : Continuous h) (hper : ∀ t, h (t + 1) = h t)
    (horth : ∀ (t₀ : ℝ) (N : ℕ), ∫ t in (0 : ℝ)..1, cosPowKernel t₀ N t * h t = 0) :
    ∀ t : ℝ, h t = 0 := by
  intro t₀
  by_contra hne
  have hpos_case : ∀ g : ℝ → ℝ, Continuous g → (∀ t, g (t + 1) = g t) →
      (∀ N : ℕ, ∫ t in (0 : ℝ)..1, cosPowKernel t₀ N t * g t = 0) → 0 < g t₀ → False := by
    intro g hgcont hgper hgorth hgpos
    obtain ⟨M, hMnn, hM⟩ := periodic_bounded_of_continuous hgcont hgper
    have hcont_at : ContinuousAt g t₀ := hgcont.continuousAt
    rw [Metric.continuousAt_iff] at hcont_at
    obtain ⟨δ₀, hδ₀pos, hδ₀⟩ := hcont_at (g t₀ / 2) (by linarith only [hgpos])
    set δ : ℝ := min (δ₀ / 2) (1 / 4)
    have hδpos : 0 < δ := lt_min (by linarith only [hδ₀pos]) (by norm_num)
    have hδle : δ ≤ 1 / 4 := min_le_right _ _
    have hδlt : δ < δ₀ := (min_le_left _ _).trans_lt (by linarith only [hδ₀pos])
    have hg_near : ∀ t, |t - t₀| ≤ δ → g t₀ / 2 ≤ g t := by
      intro t ht
      have h0 := hδ₀ (show dist t t₀ < δ₀ by rw [Real.dist_eq]; exact ht.trans_lt hδlt)
      rw [Real.dist_eq, abs_lt] at h0
      linarith only [h0.1]
    set a : ℝ := (Real.cos (Real.pi * (δ / 2))) ^ 2
    set b : ℝ := (Real.cos (Real.pi * δ)) ^ 2
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hangle1 : 0 ≤ Real.pi * (δ / 2) := by positivity
    have hangle2 : Real.pi * (δ / 2) < Real.pi * δ := by nlinarith only [hpi_pos, hδpos]
    have hangle3 : Real.pi * δ ≤ Real.pi / 2 := by nlinarith only [hpi_pos, hδle]
    have hcos_b_nonneg : 0 ≤ Real.cos (Real.pi * δ) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith only [hpi_pos, hangle1, hangle2], hangle3⟩
    have hcos_lt : Real.cos (Real.pi * δ) < Real.cos (Real.pi * (δ / 2)) :=
      Real.strictAntiOn_cos ⟨hangle1, by linarith only [hpi_pos, hangle2, hangle3]⟩
        ⟨by linarith only [hangle1, hangle2], by linarith only [hpi_pos, hangle3]⟩ hangle2
    have hcos_a_pos : 0 < Real.cos (Real.pi * (δ / 2)) := lt_of_le_of_lt hcos_b_nonneg hcos_lt
    have ha_pos : 0 < a := sq_pos_of_pos hcos_a_pos
    have hb_nonneg : 0 ≤ b := sq_nonneg _
    have hba_lt : b < a := by
      change Real.cos (Real.pi * δ) ^ 2 < Real.cos (Real.pi * (δ / 2)) ^ 2
      nlinarith only [hcos_b_nonneg, hcos_lt, hcos_a_pos]
    have hratio : b / a < 1 := (div_lt_one ha_pos).mpr hba_lt
    have hratio_nn : 0 ≤ b / a := div_nonneg hb_nonneg ha_pos.le
    have htend := tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nn hratio
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨N, hN⟩ := htend ((g t₀ / 2 * δ) / (M + 1)) (by positivity)
    have hN' : (b / a) ^ N < (g t₀ / 2 * δ) / (M + 1) := by
      have h0 := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hratio_nn N)] at h0
      exact h0
    have hN_ineq : M * b ^ N < (g t₀ / 2) * δ * a ^ N := by
      have h1 : (M + 1) * (b / a) ^ N < g t₀ / 2 * δ :=
        (lt_div_iff₀' (by linarith only [hMnn])).mp hN'
      have haN : 0 < a ^ N := pow_pos ha_pos N
      have h2 : (M + 1) * b ^ N < (g t₀ / 2 * δ) * a ^ N := by
        rw [div_pow] at h1
        have := mul_lt_mul_of_pos_right h1 haN
        rwa [mul_div_assoc', div_mul_cancel₀ _ haN.ne'] at this
      have hbN : 0 ≤ b ^ N := pow_nonneg hb_nonneg N
      nlinarith only [h2, hbN]
    have hshift : ∫ t in (t₀ - 1 / 2)..(t₀ + 1 / 2), cosPowKernel t₀ N t * g t = 0 := by
      have hper_prod : ∀ t, cosPowKernel t₀ N (t + 1) * g (t + 1) = cosPowKernel t₀ N t * g t :=
        fun t => by rw [cosPowKernel_periodic, hgper]
      have heq : t₀ - 1 / 2 + 1 = t₀ + 1 / 2 := by ring
      rw [← heq, periodic_intervalIntegral_eq hper_prod (t₀ - 1 / 2), hgorth N]
    have hci : ∀ u v : ℝ, IntervalIntegrable (fun t => cosPowKernel t₀ N t * g t) volume u v :=
      fun u v => ((cosPowKernel_contDiff t₀ N).continuous.mul hgcont).intervalIntegrable u v
    have hsplit1 : ∫ t in (t₀ - 1 / 2)..(t₀ + 1 / 2), cosPowKernel t₀ N t * g t =
        (∫ t in (t₀ - 1 / 2)..(t₀ - δ), cosPowKernel t₀ N t * g t) +
        (∫ t in (t₀ - δ)..(t₀ + δ), cosPowKernel t₀ N t * g t) +
        (∫ t in (t₀ + δ)..(t₀ + 1 / 2), cosPowKernel t₀ N t * g t) := by
      rw [intervalIntegral.integral_add_adjacent_intervals (hci _ _) (hci _ _),
          intervalIntegral.integral_add_adjacent_intervals (hci _ _) (hci _ _)]
    have hmid_nn : ∀ t ∈ Set.Icc (t₀ - δ) (t₀ + δ), 0 ≤ cosPowKernel t₀ N t * g t := by
      intro t ht
      refine mul_nonneg (cosPowKernel_nonneg t₀ N t) ?_
      have habs : |t - t₀| ≤ δ := abs_le.mpr ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
      linarith only [hg_near t habs, hgpos]
    have hmid_split : ∫ t in (t₀ - δ)..(t₀ + δ), cosPowKernel t₀ N t * g t =
        (∫ t in (t₀ - δ)..(t₀ - δ / 2), cosPowKernel t₀ N t * g t) +
        (∫ t in (t₀ - δ / 2)..(t₀ + δ / 2), cosPowKernel t₀ N t * g t) +
        (∫ t in (t₀ + δ / 2)..(t₀ + δ), cosPowKernel t₀ N t * g t) := by
      rw [intervalIntegral.integral_add_adjacent_intervals (hci _ _) (hci _ _),
          intervalIntegral.integral_add_adjacent_intervals (hci _ _) (hci _ _)]
    have hmid_left_nn : 0 ≤ ∫ t in (t₀ - δ)..(t₀ - δ / 2), cosPowKernel t₀ N t * g t :=
      intervalIntegral.integral_nonneg (by linarith only [hδpos]) fun t ht =>
        hmid_nn t ⟨ht.1, by linarith only [ht.2, hδpos]⟩
    have hmid_right_nn : 0 ≤ ∫ t in (t₀ + δ / 2)..(t₀ + δ), cosPowKernel t₀ N t * g t :=
      intervalIntegral.integral_nonneg (by linarith only [hδpos]) fun t ht =>
        hmid_nn t ⟨by linarith only [ht.1, hδpos], ht.2⟩
    have hcore_lb : (g t₀ / 2) * δ * a ^ N ≤
        ∫ t in (t₀ - δ / 2)..(t₀ + δ / 2), cosPowKernel t₀ N t * g t := by
      have hconst : ∫ _t in (t₀ - δ / 2)..(t₀ + δ / 2), (a ^ N * (g t₀ / 2)) =
          (g t₀ / 2) * δ * a ^ N := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [← hconst]
      refine intervalIntegral.integral_mono_on (by linarith only [hδpos])
        intervalIntegrable_const (hci _ _) fun t ht => ?_
      have habs : |t - t₀| ≤ δ / 2 := abs_le.mpr ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
      have hcos_ge : Real.cos (Real.pi * (δ / 2)) ≤ Real.cos (Real.pi * (t - t₀)) := by
        rw [← Real.cos_abs (Real.pi * (t - t₀)), abs_mul, abs_of_pos hpi_pos]
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨by positivity, by nlinarith only [hpi_pos, habs, hδle]⟩
          ⟨hangle1, by linarith only [hpi_pos, hangle2, hangle3]⟩
          (mul_le_mul_of_nonneg_left habs hpi_pos.le)
      have ha_le : a ≤ (Real.cos (Real.pi * (t - t₀))) ^ 2 :=
        pow_le_pow_left₀ hcos_a_pos.le hcos_ge 2
      have hkern : a ^ N ≤ cosPowKernel t₀ N t := by
        unfold cosPowKernel; rw [pow_mul]
        exact pow_le_pow_left₀ ha_pos.le ha_le N
      exact mul_le_mul hkern (hg_near t (habs.trans (by linarith only [hδpos])))
        (by linarith only [hgpos]) (cosPowKernel_nonneg t₀ N t)
    have houter_pt : ∀ t, δ ≤ |t - t₀| → |t - t₀| ≤ 1 / 2 →
        -(b ^ N * M) ≤ cosPowKernel t₀ N t * g t := by
      intro t hlo hhi
      have habs_cos : |Real.cos (Real.pi * (t - t₀))| ≤ Real.cos (Real.pi * δ) := by
        have hnn : 0 ≤ Real.cos (Real.pi * |t - t₀|) :=
          Real.cos_nonneg_of_mem_Icc ⟨by nlinarith only [hpi_pos, hlo, hδpos],
            by nlinarith only [hpi_pos, hhi]⟩
        rw [← Real.cos_abs (Real.pi * (t - t₀)), abs_mul, abs_of_pos hpi_pos, abs_of_nonneg hnn]
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨by linarith only [hangle1, hangle2], by linarith only [hpi_pos, hangle3]⟩
          ⟨by nlinarith only [hpi_pos, hlo, hδpos], by nlinarith only [hpi_pos, hhi]⟩
          (mul_le_mul_of_nonneg_left hlo hpi_pos.le)
      have hsq_le : (Real.cos (Real.pi * (t - t₀))) ^ 2 ≤ b := by
        rw [← sq_abs (Real.cos (Real.pi * (t - t₀)))]
        exact pow_le_pow_left₀ (abs_nonneg _) habs_cos 2
      have hkern_le : cosPowKernel t₀ N t ≤ b ^ N := by
        unfold cosPowKernel; rw [pow_mul]
        exact pow_le_pow_left₀ (sq_nonneg _) hsq_le N
      have hgt_ge : -M ≤ g t := by
        have h0 := hM t; rw [Real.norm_eq_abs, abs_le] at h0; exact h0.1
      have h1 : -(cosPowKernel t₀ N t * M) ≤ cosPowKernel t₀ N t * g t := by
        nlinarith only [cosPowKernel_nonneg t₀ N t, hgt_ge]
      have h2 : -(b ^ N * M) ≤ -(cosPowKernel t₀ N t * M) := by
        nlinarith only [hkern_le, hMnn]
      exact h2.trans h1
    have hout1 : -((1 / 2 - δ) * (b ^ N * M)) ≤
        ∫ t in (t₀ - 1 / 2)..(t₀ - δ), cosPowKernel t₀ N t * g t := by
      have hc : ∫ _t in (t₀ - 1 / 2)..(t₀ - δ), (-(b ^ N * M)) = -((1 / 2 - δ) * (b ^ N * M)) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [← hc]
      refine intervalIntegral.integral_mono_on (by linarith only [hδle])
        intervalIntegrable_const (hci _ _) fun t ht => houter_pt t ?_ ?_
      · rw [abs_of_nonpos (by linarith only [ht.2, hδpos])]; linarith only [ht.2]
      · rw [abs_of_nonpos (by linarith only [ht.2, hδpos])]; linarith only [ht.1]
    have hout2 : -((1 / 2 - δ) * (b ^ N * M)) ≤
        ∫ t in (t₀ + δ)..(t₀ + 1 / 2), cosPowKernel t₀ N t * g t := by
      have hc : ∫ _t in (t₀ + δ)..(t₀ + 1 / 2), (-(b ^ N * M)) = -((1 / 2 - δ) * (b ^ N * M)) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [← hc]
      refine intervalIntegral.integral_mono_on (by linarith only [hδle])
        intervalIntegrable_const (hci _ _) fun t ht => houter_pt t ?_ ?_
      · rw [abs_of_nonneg (by linarith only [ht.1, hδpos])]; linarith only [ht.1]
      · rw [abs_of_nonneg (by linarith only [ht.1, hδpos])]; linarith only [ht.2]
    have hout_sum : -(M * b ^ N) ≤ -((1 / 2 - δ) * (b ^ N * M)) + -((1 / 2 - δ) * (b ^ N * M)) := by
      have hbM : 0 ≤ b ^ N * M := mul_nonneg (pow_nonneg hb_nonneg N) hMnn
      have hcoef : 2 * (1 / 2 - δ) ≤ 1 := by linarith only [hδpos]
      nlinarith only [hbM, hcoef]
    linarith only [hshift, hsplit1, hmid_split, hmid_left_nn, hmid_right_nn, hcore_lb,
      hout1, hout2, hout_sum, hN_ineq]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hpos_case (fun t => -h t) hcont.neg (fun t => by dsimp only; rw [hper t])
      (fun N => by
        have : (fun t => cosPowKernel t₀ N t * -h t) = fun t => -(cosPowKernel t₀ N t * h t) := by
          ext t; ring
        rw [this, intervalIntegral.integral_neg, horth t₀ N, neg_zero])
      (by dsimp only; linarith only [hlt])
  · exact hpos_case h hcont hper (fun N => horth t₀ N) hgt

/-! ### Uniqueness of `NormedSpace ℝ V` on a `NormedAddCommGroup V` -/

/-- Any two `NormedSpace ℝ V` instances on the same `NormedAddCommGroup V` are equal:
their scalar multiplications agree on `ℚ` (uniquely determined by the `AddCommGroup` structure),
are continuous on `ℝ`, and `V` is Hausdorff (`T2Space`). -/
theorem normedSpace_real_eq (V : Type*) [NormedAddCommGroup V]
    (h1 h2 : NormedSpace ℝ V) : h1 = h2 := by
  have hsmul : ∀ (r : ℝ) (v : V), @SMul.smul ℝ V h1.toModule.toSMul r v =
      @SMul.smul ℝ V h2.toModule.toSMul r v := by
    intro r v
    have hcont1 : Continuous (fun t : ℝ => @SMul.smul ℝ V h1.toModule.toSMul t v) := by
      letI : NormedSpace ℝ V := h1
      exact continuous_id.smul continuous_const
    have hcont2 : Continuous (fun t : ℝ => @SMul.smul ℝ V h2.toModule.toSMul t v) := by
      letI : NormedSpace ℝ V := h2
      exact continuous_id.smul continuous_const
    have hq : ∀ q : ℚ, @SMul.smul ℝ V h1.toModule.toSMul (q : ℝ) v =
        @SMul.smul ℝ V h2.toModule.toSMul (q : ℝ) v := by
      intro q
      have hz : ∀ (z : ℤ) (w : V), @SMul.smul ℝ V h1.toModule.toSMul (z : ℝ) w =
          @SMul.smul ℝ V h2.toModule.toSMul (z : ℝ) w := fun z w => by
        refine Int.induction_on z ?_ ?_ ?_
        · have e1 : @SMul.smul ℝ V h1.toModule.toSMul ((0 : ℤ) : ℝ) w = 0 := by
            letI : NormedSpace ℝ V := h1
            change ((0 : ℤ) : ℝ) • w = 0
            simp only [Int.cast_zero, zero_smul]
          have e2 : @SMul.smul ℝ V h2.toModule.toSMul ((0 : ℤ) : ℝ) w = 0 := by
            letI : NormedSpace ℝ V := h2
            change ((0 : ℤ) : ℝ) • w = 0
            simp only [Int.cast_zero, zero_smul]
          rw [e1, e2]
        · intro n ih
          have e1 : @SMul.smul ℝ V h1.toModule.toSMul (((n : ℤ) + 1 : ℤ) : ℝ) w =
              @SMul.smul ℝ V h1.toModule.toSMul ((n : ℤ) : ℝ) w + w := by
            letI : NormedSpace ℝ V := h1
            change (((n : ℤ) + 1 : ℤ) : ℝ) • w = ((n : ℤ) : ℝ) • w + w
            rw [Int.cast_add, Int.cast_one, add_smul, one_smul]
          have e2 : @SMul.smul ℝ V h2.toModule.toSMul (((n : ℤ) + 1 : ℤ) : ℝ) w =
              @SMul.smul ℝ V h2.toModule.toSMul ((n : ℤ) : ℝ) w + w := by
            letI : NormedSpace ℝ V := h2
            change (((n : ℤ) + 1 : ℤ) : ℝ) • w = ((n : ℤ) : ℝ) • w + w
            rw [Int.cast_add, Int.cast_one, add_smul, one_smul]
          rw [e1, e2, ih]
        · intro n ih
          have e1 : @SMul.smul ℝ V h1.toModule.toSMul ((-(n : ℤ) - 1 : ℤ) : ℝ) w =
              @SMul.smul ℝ V h1.toModule.toSMul ((-(n : ℤ) : ℤ) : ℝ) w - w := by
            letI : NormedSpace ℝ V := h1
            change ((-(n : ℤ) - 1 : ℤ) : ℝ) • w = ((-(n : ℤ) : ℤ) : ℝ) • w - w
            rw [Int.cast_sub, Int.cast_one, sub_smul, one_smul]
          have e2 : @SMul.smul ℝ V h2.toModule.toSMul ((-(n : ℤ) - 1 : ℤ) : ℝ) w =
              @SMul.smul ℝ V h2.toModule.toSMul ((-(n : ℤ) : ℤ) : ℝ) w - w := by
            letI : NormedSpace ℝ V := h2
            change ((-(n : ℤ) - 1 : ℤ) : ℝ) • w = ((-(n : ℤ) : ℤ) : ℝ) • w - w
            rw [Int.cast_sub, Int.cast_one, sub_smul, one_smul]
          rw [e1, e2, ih]
      have hq_real : (q : ℝ) * (q.den : ℝ) = (q.num : ℝ) := by
        rw [Rat.cast_def]
        exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_nz)
      have hmul1 : @SMul.smul ℝ V h1.toModule.toSMul ((q.den : ℤ) : ℝ)
          (@SMul.smul ℝ V h1.toModule.toSMul (q : ℝ) v) =
          @SMul.smul ℝ V h1.toModule.toSMul (q.num : ℝ) v := by
        letI : NormedSpace ℝ V := h1
        change ((q.den : ℤ) : ℝ) • ((q : ℝ) • v) = (q.num : ℝ) • v
        rw [smul_smul, Int.cast_natCast, mul_comm, hq_real]
      have hmul2 : @SMul.smul ℝ V h2.toModule.toSMul ((q.den : ℤ) : ℝ)
          (@SMul.smul ℝ V h2.toModule.toSMul (q : ℝ) v) =
          @SMul.smul ℝ V h2.toModule.toSMul (q.num : ℝ) v := by
        letI : NormedSpace ℝ V := h2
        change ((q.den : ℤ) : ℝ) • ((q : ℝ) • v) = (q.num : ℝ) • v
        rw [smul_smul, Int.cast_natCast, mul_comm, hq_real]
      have heq_mul : @SMul.smul ℝ V h1.toModule.toSMul ((q.den : ℤ) : ℝ)
          (@SMul.smul ℝ V h1.toModule.toSMul (q : ℝ) v) =
          @SMul.smul ℝ V h1.toModule.toSMul ((q.den : ℤ) : ℝ)
          (@SMul.smul ℝ V h2.toModule.toSMul (q : ℝ) v) := by
        rw [hmul1, hz q.num v, ← hmul2, ← hz (q.den : ℤ)]
      letI : NormedSpace ℝ V := h1
      have hden_z : ((q.den : ℤ) : ℝ) ≠ 0 := by exact_mod_cast q.den_nz
      exact smul_right_injective V hden_z heq_mul
    have hfun : (fun t : ℝ => @SMul.smul ℝ V h1.toModule.toSMul t v) =
        (fun t : ℝ => @SMul.smul ℝ V h2.toModule.toSMul t v) :=
      Rat.denseRange_cast.equalizer hcont1 hcont2 (funext hq)
    exact congrFun hfun r
  have hmod : h1.toModule = h2.toModule := by
    ext r v
    exact hsmul r v
  cases h1
  cases h2
  congr

/-! ### Symmetry consequences: skew-symmetry of `J(t)` and derivative pairing -/

section SymmetryConsequences
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private lemma periodic_symmetry_identity
    {J Γ : ℝ → (V →L[ℝ] V)} (hJper : ∀ t, J (t + 1) = J t) (hΓper : ∀ t, Γ (t + 1) = Γ t)
    (hJcd : ContDiff ℝ ⊤ J) (hΓcd : ContDiff ℝ ⊤ Γ)
    (hsym : ∀ ξ η : ℝ → V, AN.PeriodicSmooth ξ → AN.PeriodicSmooth η →
      ∫ t in Set.Icc 0 1, @inner ℝ _ _ (AN.asymptoticOperator J Γ ξ t) (η t) =
        ∫ t in Set.Icc 0 1, @inner ℝ _ _ (ξ t) (AN.asymptoticOperator J Γ η t))
    (u v : V) {ψ : ℝ → ℝ} (hψcd : ContDiff ℝ ⊤ ψ) (hψper : ∀ t, ψ (t + 1) = ψ t) (t : ℝ) :
    deriv ψ t * (@inner ℝ _ _ (J t u) v + @inner ℝ _ _ u (J t v)) +
      ψ t * (@inner ℝ _ _ (deriv J t u) v - @inner ℝ _ _ (J t (Γ t u)) v +
        @inner ℝ _ _ u (J t (Γ t v))) = 0 := by
  let H : ℝ → ℝ := fun τ =>
    deriv ψ τ * (@inner ℝ _ _ (J τ u) v + @inner ℝ _ _ u (J τ v)) +
      ψ τ * (@inner ℝ _ _ (deriv J τ u) v - @inner ℝ _ _ (J τ (Γ τ u)) v +
        @inner ℝ _ _ u (J τ (Γ τ v)))
  have hJdiff : ∀ τ, HasDerivAt J (deriv J τ) τ := fun τ => (hJcd.differentiable le_top τ).hasDerivAt
  have hψdiff : ∀ τ, HasDerivAt ψ (deriv ψ τ) τ := fun τ => (hψcd.differentiable le_top τ).hasDerivAt
  have hdJ_cont : Continuous (deriv J) :=
    (hJcd.of_le (by decide : (1 : WithTop ℕ∞) ≤ ⊤)).continuous_deriv le_rfl
  have hdψ_cont : Continuous (deriv ψ) :=
    (hψcd.of_le (by decide : (1 : WithTop ℕ∞) ≤ ⊤)).continuous_deriv le_rfl
  have hJ_cont : Continuous J := hJcd.continuous
  have hΓ_cont : Continuous Γ := hΓcd.continuous
  have hψ_cont : Continuous ψ := hψcd.continuous
  have hH_cont : Continuous H :=
    (hdψ_cont.mul (((hJ_cont.clm_apply continuous_const).inner continuous_const).add
      (continuous_const.inner (hJ_cont.clm_apply continuous_const)))).add
    (hψ_cont.mul ((((hdJ_cont.clm_apply continuous_const).inner continuous_const).sub
      ((hJ_cont.clm_apply (hΓ_cont.clm_apply continuous_const)).inner continuous_const)).add
      (continuous_const.inner (hJ_cont.clm_apply (hΓ_cont.clm_apply continuous_const)))))
  have hdJ_per : ∀ τ, deriv J (τ + 1) = deriv J τ :=
    periodic_deriv (fun τ => (hJdiff τ).differentiableAt) hJper
  have hdψ_per : ∀ τ, deriv ψ (τ + 1) = deriv ψ τ :=
    periodic_deriv (fun τ => (hψdiff τ).differentiableAt) hψper
  have hH_per : ∀ τ, H (τ + 1) = H τ := fun τ => by
    simp only [H, hdψ_per, hψper, hJper, hΓper, hdJ_per]
  refine eq_zero_of_integral_cosPowKernel_eq_zero hH_cont hH_per (fun t₀ N => ?_) t
  let φ : ℝ → ℝ := cosPowKernel t₀ N
  have hφcd : ContDiff ℝ ⊤ φ := cosPowKernel_contDiff t₀ N
  have hφper : ∀ τ, φ (τ + 1) = φ τ := cosPowKernel_periodic t₀ N
  have hφdiff : ∀ τ, HasDerivAt φ (deriv φ τ) τ := fun τ => (hφcd.differentiable le_top τ).hasDerivAt
  have hdφ_cont : Continuous (deriv φ) :=
    (hφcd.of_le (by decide : (1 : WithTop ℕ∞) ≤ ⊤)).continuous_deriv le_rfl
  let ξ : ℝ → V := fun τ => φ τ • u
  let η : ℝ → V := fun τ => ψ τ • v
  have hξ : AN.PeriodicSmooth ξ := ⟨hφcd.smul contDiff_const, fun τ => by simp [ξ, hφper]⟩
  have hη : AN.PeriodicSmooth η := ⟨hψcd.smul contDiff_const, fun τ => by simp [η, hψper]⟩
  have hdξ : ∀ τ, deriv ξ τ = deriv φ τ • u := fun τ => ((hφdiff τ).smul_const u).deriv
  have hdη : ∀ τ, deriv η τ = deriv ψ τ • v := fun τ => ((hψdiff τ).smul_const v).deriv
  have hsym0 := hsym ξ η hξ hη
  rw [integral_Icc_eq_interval zero_le_one, integral_Icc_eq_interval zero_le_one] at hsym0
  have hlhs_eq : (fun τ => @inner ℝ _ _ (AN.asymptoticOperator J Γ ξ τ) (η τ)) =
      fun τ => deriv φ τ * (ψ τ * @inner ℝ _ _ (J τ u) v) +
        φ τ * (ψ τ * @inner ℝ _ _ (J τ (Γ τ u)) v) := by
    ext τ
    simp only [AN.asymptoticOperator, ξ, η, hdξ, map_add, _root_.map_smul, inner_add_left]
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right]
  have hrhs_eq : (fun τ => @inner ℝ _ _ (ξ τ) (AN.asymptoticOperator J Γ η τ)) =
      fun τ => φ τ * (deriv ψ τ * @inner ℝ _ _ u (J τ v) +
        ψ τ * @inner ℝ _ _ u (J τ (Γ τ v))) := by
    ext τ
    simp only [AN.asymptoticOperator, ξ, η, hdη, map_add, _root_.map_smul, inner_add_right]
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right]
    ring
  rw [hlhs_eq, hrhs_eq] at hsym0
  let w : ℝ → ℝ := fun τ => ψ τ * @inner ℝ _ _ (J τ u) v
  let w' : ℝ → ℝ := fun τ => deriv ψ τ * @inner ℝ _ _ (J τ u) v +
    ψ τ * @inner ℝ _ _ (deriv J τ u) v
  have hw_deriv : ∀ τ, HasDerivAt w (w' τ) τ := fun τ => by
    have hJu : HasDerivAt (fun x => J x u) (deriv J τ u) τ :=
      (ContinuousLinearMap.apply ℝ V u).hasFDerivAt.comp_hasDerivAt τ (hJdiff τ)
    have hinn : HasDerivAt (fun x => @inner ℝ _ _ (J x u) v) (@inner ℝ _ _ (deriv J τ u) v) τ := by
      simpa using hJu.inner ℝ (hasDerivAt_const τ v)
    simpa [w, w', mul_comm] using (hψdiff τ).mul hinn
  have hw'_cont : Continuous w' :=
    (hdψ_cont.mul ((hJ_cont.clm_apply continuous_const).inner continuous_const)).add
      (hψ_cont.mul ((hdJ_cont.clm_apply continuous_const).inner continuous_const))
  have hibp : ∫ τ in (0 : ℝ)..1, deriv φ τ * w τ = -(∫ τ in (0 : ℝ)..1, φ τ * w' τ) := by
    have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := 1)
      (u := φ) (v := w) (u' := deriv φ) (v' := w')
      (fun τ _ => hφdiff τ) (fun τ _ => hw_deriv τ)
      (hdφ_cont.intervalIntegrable 0 1) (hw'_cont.intervalIntegrable 0 1)
    have hbdry : φ 1 * w 1 - φ 0 * w 0 = 0 := by
      have hφ1 : φ 1 = φ 0 := by simpa using hφper 0
      have hψ1 : ψ 1 = ψ 0 := by simpa using hψper 0
      have hJ1 : J 1 = J 0 := by simpa using hJper 0
      have hw1 : w 1 = w 0 := by simp only [w, hψ1, hJ1]
      rw [hφ1, hw1, sub_self]
    linarith only [h1, hbdry]
  have hint1 : IntervalIntegrable (fun τ => deriv φ τ * w τ) volume 0 1 :=
    (hdφ_cont.mul (hψ_cont.mul ((hJ_cont.clm_apply continuous_const).inner continuous_const))).intervalIntegrable 0 1
  have hint2 : IntervalIntegrable (fun τ => φ τ * (ψ τ * @inner ℝ _ _ (J τ (Γ τ u)) v)) volume 0 1 :=
    (hφcd.continuous.mul (hψ_cont.mul
      ((hJ_cont.clm_apply (hΓ_cont.clm_apply continuous_const)).inner continuous_const))).intervalIntegrable 0 1
  have hint3 : IntervalIntegrable (fun τ => φ τ * w' τ) volume 0 1 :=
    (hφcd.continuous.mul hw'_cont).intervalIntegrable 0 1
  have hint4 : IntervalIntegrable
      (fun τ => φ τ * (deriv ψ τ * @inner ℝ _ _ u (J τ v) + ψ τ * @inner ℝ _ _ u (J τ (Γ τ v))))
      volume 0 1 :=
    (hφcd.continuous.mul ((hdψ_cont.mul (continuous_const.inner (hJ_cont.clm_apply continuous_const))).add
      (hψ_cont.mul (continuous_const.inner (hJ_cont.clm_apply (hΓ_cont.clm_apply continuous_const)))))).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add hint1 hint2, hibp] at hsym0
  have hcomb : ∫ τ in (0 : ℝ)..1, φ τ * H τ =
      (∫ τ in (0 : ℝ)..1, φ τ * (deriv ψ τ * @inner ℝ _ _ u (J τ v) + ψ τ * @inner ℝ _ _ u (J τ (Γ τ v)))) +
      (∫ τ in (0 : ℝ)..1, φ τ * w' τ) -
      (∫ τ in (0 : ℝ)..1, φ τ * (ψ τ * @inner ℝ _ _ (J τ (Γ τ u)) v)) := by
    rw [← intervalIntegral.integral_add hint4 hint3,
        ← intervalIntegral.integral_sub (hint4.add hint3) hint2]
    refine intervalIntegral.integral_congr fun τ _ => ?_
    simp only [H, w']
    ring
  rw [hcomb]
  linarith only [hsym0]

/-- Skew-symmetry of `J(t)` in the real inner product, derived from symmetry of `asymptoticOperator J Γ`. -/
theorem J_skew {J Γ : ℝ → (V →L[ℝ] V)} (hJper : ∀ t, J (t + 1) = J t) (hΓper : ∀ t, Γ (t + 1) = Γ t)
    (hJcd : ContDiff ℝ ⊤ J) (hΓcd : ContDiff ℝ ⊤ Γ)
    (hsym : ∀ ξ η : ℝ → V, AN.PeriodicSmooth ξ → AN.PeriodicSmooth η →
      ∫ t in Set.Icc 0 1, @inner ℝ _ _ (AN.asymptoticOperator J Γ ξ t) (η t) =
        ∫ t in Set.Icc 0 1, @inner ℝ _ _ (ξ t) (AN.asymptoticOperator J Γ η t))
    (t : ℝ) (u v : V) :
    @inner ℝ _ _ (J t u) v = -@inner ℝ _ _ u (J t v) := by
  let ψ : ℝ → ℝ := fun τ => Real.sin (2 * Real.pi * (τ - t))
  have hψcd : ContDiff ℝ ⊤ ψ :=
    Real.contDiff_sin.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hψper : ∀ τ, ψ (τ + 1) = ψ τ := fun τ => by
    simp only [ψ]
    have : 2 * Real.pi * (τ + 1 - t) = 2 * Real.pi * (τ - t) + 2 * Real.pi := by ring
    rw [this, Real.sin_add_two_pi]
  have hψ0 : ψ t = 0 := by simp [ψ]
  have hdψ0 : deriv ψ t = 2 * Real.pi := by
    have ha : HasDerivAt (fun τ => 2 * Real.pi * (τ - t)) (2 * Real.pi) t := by
      simpa using ((hasDerivAt_id t).sub_const t).const_mul (2 * Real.pi)
    rw [(by simpa using ha.sin : HasDerivAt ψ (Real.cos (2 * Real.pi * (t - t)) * (2 * Real.pi)) t).deriv]
    simp
  have hid := periodic_symmetry_identity hJper hΓper hJcd hΓcd hsym u v hψcd hψper t
  rw [hψ0, hdψ0, zero_mul, add_zero] at hid
  have hsum := (mul_eq_zero.mp hid).resolve_left (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  linarith only [hsum]

/-- Derivative pairing identity `⟨J'(t) u, v⟩ = ⟨J(t) Γ(t) u, v⟩ - ⟨u, J(t) Γ(t) v⟩`. -/
theorem J_deriv_pairing {J Γ : ℝ → (V →L[ℝ] V)} (hJper : ∀ t, J (t + 1) = J t)
    (hΓper : ∀ t, Γ (t + 1) = Γ t) (hJcd : ContDiff ℝ ⊤ J) (hΓcd : ContDiff ℝ ⊤ Γ)
    (hsym : ∀ ξ η : ℝ → V, AN.PeriodicSmooth ξ → AN.PeriodicSmooth η →
      ∫ t in Set.Icc 0 1, @inner ℝ _ _ (AN.asymptoticOperator J Γ ξ t) (η t) =
        ∫ t in Set.Icc 0 1, @inner ℝ _ _ (ξ t) (AN.asymptoticOperator J Γ η t))
    (t : ℝ) (u v : V) :
    @inner ℝ _ _ (deriv J t u) v =
      @inner ℝ _ _ (J t (Γ t u)) v - @inner ℝ _ _ u (J t (Γ t v)) := by
  have hid := periodic_symmetry_identity hJper hΓper hJcd hΓcd hsym u v
    (ψ := fun _ => 1) contDiff_const (fun _ => rfl) t
  rw [deriv_const, zero_mul, zero_add, one_mul] at hid
  linarith only [hid]

/-- Pointwise commutator bound `‖J'(t) v - J(t) Γ(t) v‖ ≤ ‖Γ(t)‖ * ‖J(t) v‖`. -/
theorem norm_J_deriv_sub_J_Gamma_le {J Γ : ℝ → (V →L[ℝ] V)} (hJper : ∀ t, J (t + 1) = J t)
    (hΓper : ∀ t, Γ (t + 1) = Γ t) (hJcd : ContDiff ℝ ⊤ J) (hΓcd : ContDiff ℝ ⊤ Γ)
    (hsym : ∀ ξ η : ℝ → V, AN.PeriodicSmooth ξ → AN.PeriodicSmooth η →
      ∫ t in Set.Icc 0 1, @inner ℝ _ _ (AN.asymptoticOperator J Γ ξ t) (η t) =
        ∫ t in Set.Icc 0 1, @inner ℝ _ _ (ξ t) (AN.asymptoticOperator J Γ η t))
    (t : ℝ) (v : V) :
    ‖deriv J t v - J t (Γ t v)‖ ≤ ‖Γ t‖ * ‖J t v‖ := by
  set w : V := deriv J t v - J t (Γ t v)
  by_cases hw : ‖w‖ = 0
  · rw [hw]; positivity
  · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw)
    have hsq : ‖w‖ ^ 2 = @inner ℝ _ _ (J t v) (Γ t w) := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left,
        J_deriv_pairing hJper hΓper hJcd hΓcd hsym t v w, sub_sub_cancel_left]
      have hsk := J_skew hJper hΓper hJcd hΓcd hsym t v (Γ t w)
      linarith only [hsk]
    have hle : ‖w‖ ^ 2 ≤ ‖J t v‖ * (‖Γ t‖ * ‖w‖) := by
      rw [hsq]
      calc @inner ℝ _ _ (J t v) (Γ t w)
          ≤ |@inner ℝ _ _ (J t v) (Γ t w)| := le_abs_self _
        _ ≤ ‖J t v‖ * ‖Γ t w‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖J t v‖ * (‖Γ t‖ * ‖w‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm (Γ t) w) (norm_nonneg _)
    nlinarith only [hle, hw_pos]

/-! ### Wallis integrals and localized cosine-power moments -/

private def wallis (k : ℕ) : ℝ :=
  ∫ x in (-1 / 2 : ℝ)..(1 / 2), (Real.cos (Real.pi * x)) ^ (2 * k)

private lemma wallis_integrable (k : ℕ) :
    IntervalIntegrable (fun x : ℝ => (Real.cos (Real.pi * x)) ^ (2 * k)) volume (-1 / 2) (1 / 2) :=
  ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow (2 * k)).intervalIntegrable _ _

private lemma wallis_pos (k : ℕ) : 0 < wallis k := by
  unfold wallis
  refine intervalIntegral.integral_pos (by norm_num) ?_ (fun x _ => ?_)
    ⟨0, ⟨by norm_num, by norm_num⟩, by simp⟩
  · exact ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow (2 * k)).continuousOn
  · rw [pow_mul]; exact pow_nonneg (sq_nonneg _) k

private lemma wallis_succ (k : ℕ) :
    (2 * k + 2 : ℝ) * wallis (k + 1) = (2 * k + 1 : ℝ) * wallis k := by
  let u : ℝ → ℝ := fun x => (Real.cos (Real.pi * x)) ^ (2 * k + 1)
  let u' : ℝ → ℝ := fun x => -((2 * k + 1 : ℝ) * Real.pi * Real.sin (Real.pi * x) *
    (Real.cos (Real.pi * x)) ^ (2 * k))
  let v : ℝ → ℝ := fun x => Real.sin (Real.pi * x) / Real.pi
  let v' : ℝ → ℝ := fun x => Real.cos (Real.pi * x)
  have hu : ∀ x, HasDerivAt u (u' x) x := fun x => by
    have ha : HasDerivAt (fun t => Real.pi * t) Real.pi x := by
      simpa using (hasDerivAt_id x).const_mul Real.pi
    have h2 := (by simpa using ha.cos :
      HasDerivAt (fun t => Real.cos (Real.pi * t)) (-Real.sin (Real.pi * x) * Real.pi) x).pow (2 * k + 1)
    convert h2 using 1
    simp only [u', Nat.add_sub_cancel]; push_cast; ring
  have hv : ∀ x, HasDerivAt v (v' x) x := fun x => by
    have ha : HasDerivAt (fun t => Real.pi * t) Real.pi x := by
      simpa using (hasDerivAt_id x).const_mul Real.pi
    convert ha.sin.div_const Real.pi using 1
    simp only [v']; field_simp [Real.pi_ne_zero]
  have hu'_cont : Continuous u' :=
    ((continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).mul
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow (2 * k))).neg
  have hv'_cont : Continuous v' := Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (fun x _ => hu x) (fun x _ => hv x) (hu'_cont.intervalIntegrable _ _) (hv'_cont.intervalIntegrable _ _)
  have hbdry : u (1 / 2) * v (1 / 2) - u (-1 / 2) * v (-1 / 2) = 0 := by
    have hc1 : Real.cos (Real.pi * (1 / 2)) = 0 := by
      rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.cos_pi_div_two]
    have hc2 : Real.cos (Real.pi * (-1 / 2)) = 0 := by
      rw [show Real.pi * (-1 / 2) = -(Real.pi / 2) by ring, Real.cos_neg, Real.cos_pi_div_two]
    have hu1 : u (1 / 2) = 0 := by simp only [u, hc1, zero_pow (Nat.succ_ne_zero _)]
    have hu2 : u (-1 / 2) = 0 := by simp only [u, hc2, zero_pow (Nat.succ_ne_zero _)]
    rw [hu1, hu2, zero_mul, zero_mul, sub_self]
  have hlhs : ∫ x in (-1 / 2 : ℝ)..(1 / 2), u x * v' x = wallis (k + 1) := by
    unfold wallis
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [u, v']
    rw [← pow_succ, show 2 * (k + 1) = 2 * k + 1 + 1 by ring]
  have hrhs : ∫ x in (-1 / 2 : ℝ)..(1 / 2), u' x * v x =
      -((2 * k + 1 : ℝ) * (wallis k - wallis (k + 1))) := by
    have heq : (fun x => u' x * v x) = fun x =>
        -((2 * k + 1 : ℝ) * ((Real.cos (Real.pi * x)) ^ (2 * k) -
          (Real.cos (Real.pi * x)) ^ (2 * (k + 1)))) := by
      ext x
      simp only [u', v]
      have hsc : Real.sin (Real.pi * x) ^ 2 = 1 - Real.cos (Real.pi * x) ^ 2 := Real.sin_sq _
      have hp : (Real.cos (Real.pi * x)) ^ (2 * (k + 1)) =
          (Real.cos (Real.pi * x)) ^ (2 * k) * (Real.cos (Real.pi * x)) ^ 2 := by
        rw [← pow_add, mul_add, mul_one]
      rw [hp]
      have hsin2 : Real.sin (Real.pi * x) * Real.sin (Real.pi * x) = Real.sin (Real.pi * x) ^ 2 :=
        (sq _).symm
      have hnum : (2 * (k : ℝ) + 1) * Real.pi * Real.sin (Real.pi * x) * Real.cos (Real.pi * x) ^ (2 * k) *
            Real.sin (Real.pi * x) =
          (2 * (k : ℝ) + 1) * (Real.cos (Real.pi * x) ^ (2 * k) -
            Real.cos (Real.pi * x) ^ (2 * k) * Real.cos (Real.pi * x) ^ 2) * Real.pi := by
        calc _ = (2 * (k : ℝ) + 1) * Real.pi * Real.cos (Real.pi * x) ^ (2 * k) *
              (Real.sin (Real.pi * x) * Real.sin (Real.pi * x)) := by ring
          _ = (2 * (k : ℝ) + 1) * Real.pi * Real.cos (Real.pi * x) ^ (2 * k) *
              (1 - Real.cos (Real.pi * x) ^ 2) := by rw [hsin2, hsc]
          _ = _ := by ring
      field_simp [Real.pi_ne_zero]
      exact hnum
    rw [heq, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (wallis_integrable k) (wallis_integrable (k + 1))]
    rfl
  rw [hlhs, hbdry, hrhs] at hibp
  linarith only [hibp]

private lemma wallis_sin_sq_cos (N : ℕ) :
    ∫ x in (-1 / 2 : ℝ)..(1 / 2),
      Real.sin (Real.pi * x) ^ 2 * Real.cos (Real.pi * x) ^ (4 * N) =
      wallis (2 * N) / (4 * N + 2 : ℝ) := by
  have heq : (fun x => Real.sin (Real.pi * x) ^ 2 * Real.cos (Real.pi * x) ^ (4 * N)) =
      fun x => Real.cos (Real.pi * x) ^ (2 * (2 * N)) -
        Real.cos (Real.pi * x) ^ (2 * (2 * N + 1)) := by
    ext x
    have hsc := Real.sin_sq (Real.pi * x)
    have h1 : 4 * N = 2 * (2 * N) := by ring
    have h2 : 2 * (2 * N + 1) = 4 * N + 2 := by ring
    rw [h2, pow_add, ← h1, hsc]; ring
  rw [heq, intervalIntegral.integral_sub (wallis_integrable (2 * N)) (wallis_integrable (2 * N + 1))]
  change wallis (2 * N) - wallis (2 * N + 1) = _
  have hrec := wallis_succ (2 * N)
  have hden : (4 * (N : ℝ) + 2) ≠ 0 := by positivity
  field_simp [hden]
  push_cast at hrec
  linarith only [hrec]

private lemma wallis_sin_sq_cos_pred {N : ℕ} (hN : 1 ≤ N) :
    ∫ x in (-1 / 2 : ℝ)..(1 / 2),
      Real.sin (Real.pi * x) ^ 2 * Real.cos (Real.pi * x) ^ (4 * N - 2) =
      wallis (2 * N) / (4 * N - 1 : ℝ) := by
  have h1 : 2 * (2 * N - 1) = 4 * N - 2 := by omega
  have h2 : 2 * N - 1 + 1 = 2 * N := by omega
  have heq : (fun x => Real.sin (Real.pi * x) ^ 2 * Real.cos (Real.pi * x) ^ (4 * N - 2)) =
      fun x => Real.cos (Real.pi * x) ^ (2 * (2 * N - 1)) -
        Real.cos (Real.pi * x) ^ (2 * (2 * N)) := by
    ext x
    have hsc := Real.sin_sq (Real.pi * x)
    have hp : 2 * (2 * N) = (4 * N - 2) + 2 := by omega
    rw [h1, hp, pow_add, hsc]; ring
  rw [heq, intervalIntegral.integral_sub (wallis_integrable (2 * N - 1)) (wallis_integrable (2 * N))]
  change wallis (2 * N - 1) - wallis (2 * N) = _
  have hrec := wallis_succ (2 * N - 1)
  rw [h2] at hrec
  have hcast : ((2 * N - 1 : ℕ) : ℝ) + 1 = 2 * (N : ℝ) := by exact_mod_cast h2
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hden : (4 * (N : ℝ) - 1) ≠ 0 := by linarith only [hN1]
  have hr' : 4 * (N : ℝ) * wallis (2 * N) = (4 * (N : ℝ) - 1) * wallis (2 * N - 1) := by
    rw [show 2 * ((2 * N - 1 : ℕ) : ℝ) + 2 = 4 * (N : ℝ) by linarith only [hcast],
      show 2 * ((2 * N - 1 : ℕ) : ℝ) + 1 = 4 * (N : ℝ) - 1 by linarith only [hcast]] at hrec
    exact hrec
  field_simp [hden]
  linarith only [hr']

private lemma wallis_sin_six_cos_pred {N : ℕ} (hN : 1 ≤ N) :
    ∫ x in (-1 / 2 : ℝ)..(1 / 2),
      Real.sin (Real.pi * x) ^ 6 * Real.cos (Real.pi * x) ^ (4 * N - 2) ≤
      (15 / (64 * (N : ℝ) ^ 3)) * wallis (2 * N) := by
  have h1 : 2 * (2 * N - 1) = 4 * N - 2 := by omega
  have h2 : 2 * N - 1 + 1 = 2 * N := by omega
  have heq : (fun x => Real.sin (Real.pi * x) ^ 6 * Real.cos (Real.pi * x) ^ (4 * N - 2)) =
      fun x => Real.cos (Real.pi * x) ^ (2 * (2 * N - 1)) -
        3 * Real.cos (Real.pi * x) ^ (2 * (2 * N)) +
        3 * Real.cos (Real.pi * x) ^ (2 * (2 * N + 1)) -
        Real.cos (Real.pi * x) ^ (2 * (2 * N + 2)) := by
    ext x
    have hsc := Real.sin_sq (Real.pi * x)
    have h6 : Real.sin (Real.pi * x) ^ 6 = (Real.sin (Real.pi * x) ^ 2) ^ 3 := by ring
    have ha : 2 * (2 * N) = (4 * N - 2) + 2 := by omega
    have hb : 2 * (2 * N + 1) = (4 * N - 2) + 4 := by omega
    have hc : 2 * (2 * N + 2) = (4 * N - 2) + 6 := by omega
    rw [h1, h6, hsc, ha, hb, hc, pow_add, pow_add, pow_add]; ring
  rw [heq,
    intervalIntegral.integral_sub
      (((wallis_integrable _).sub ((wallis_integrable _).const_mul 3)).add
        ((wallis_integrable _).const_mul 3)) (wallis_integrable _),
    intervalIntegral.integral_add ((wallis_integrable _).sub ((wallis_integrable _).const_mul 3))
      ((wallis_integrable _).const_mul 3),
    intervalIntegral.integral_sub (wallis_integrable _) ((wallis_integrable _).const_mul 3),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  change wallis (2 * N - 1) - 3 * wallis (2 * N) + 3 * wallis (2 * N + 1) - wallis (2 * N + 2) ≤ _
  have hr0 := wallis_succ (2 * N - 1); rw [h2] at hr0
  have hr1 := wallis_succ (2 * N)
  have hr2 := wallis_succ (2 * N + 1)
  have hcast : ((2 * N - 1 : ℕ) : ℝ) + 1 = 2 * (N : ℝ) := by exact_mod_cast h2
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hd1 : (4 * (N : ℝ) - 1) ≠ 0 := by linarith only [hN1]
  have hd2 : (4 * (N : ℝ) + 2) ≠ 0 := by positivity
  have hd3 : (4 * (N : ℝ) + 4) ≠ 0 := by positivity
  have hr0' : 4 * (N : ℝ) * wallis (2 * N) = (4 * (N : ℝ) - 1) * wallis (2 * N - 1) := by
    rw [show 2 * ((2 * N - 1 : ℕ) : ℝ) + 2 = 4 * (N : ℝ) by linarith only [hcast],
      show 2 * ((2 * N - 1 : ℕ) : ℝ) + 1 = 4 * (N : ℝ) - 1 by linarith only [hcast]] at hr0
    exact hr0
  have hw0 : wallis (2 * N - 1) = (4 * (N : ℝ)) / (4 * (N : ℝ) - 1) * wallis (2 * N) := by
    field_simp [hd1]; linarith only [hr0']
  have hw1 : wallis (2 * N + 1) = (4 * (N : ℝ) + 1) / (4 * (N : ℝ) + 2) * wallis (2 * N) := by
    field_simp [hd2]; push_cast at hr1; linarith only [hr1]
  have hw2 : wallis (2 * N + 2) =
      (4 * (N : ℝ) + 3) / (4 * (N : ℝ) + 4) * wallis (2 * N + 1) := by
    field_simp [hd3]; push_cast at hr2; linarith only [hr2]
  rw [hw0, hw2, hw1]
  have hexact : (4 * (N : ℝ)) / (4 * (N : ℝ) - 1) * wallis (2 * N) - 3 * wallis (2 * N) +
      3 * ((4 * (N : ℝ) + 1) / (4 * (N : ℝ) + 2) * wallis (2 * N)) -
      (4 * (N : ℝ) + 3) / (4 * (N : ℝ) + 4) * ((4 * (N : ℝ) + 1) / (4 * (N : ℝ) + 2) * wallis (2 * N)) =
      15 / ((4 * (N : ℝ) - 1) * (4 * (N : ℝ) + 2) * (4 * (N : ℝ) + 4)) * wallis (2 * N) := by
    field_simp [hd1, hd2, hd3]; ring
  rw [hexact]
  refine mul_le_mul_of_nonneg_right ?_ (wallis_pos (2 * N)).le
  have hprod_ge : 64 * (N : ℝ) ^ 3 ≤ (4 * (N : ℝ) - 1) * (4 * (N : ℝ) + 2) * (4 * (N : ℝ) + 4) := by
    nlinarith only [hN1]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hprod_ge

private lemma abs_le_half_abs_sin_pi {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |x| ≤ (1 / 2) * |Real.sin (Real.pi * x)| := by
  have h0 : 0 ≤ Real.pi * |x| := by positivity
  have h1 : Real.pi * |x| ≤ Real.pi / 2 := by nlinarith only [Real.pi_pos, hx]
  have hsin := Real.mul_le_sin h0 h1
  have habs_sin : |Real.sin (Real.pi * x)| = Real.sin (Real.pi * |x|) := by
    rcases le_total 0 x with hx0 | hx0
    · rw [abs_of_nonneg hx0]
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (by rw [abs_of_nonneg hx0] at h1; linarith only [h1, Real.pi_pos]))
    · rw [abs_of_nonpos hx0, mul_neg, Real.sin_neg]
      have hnn : 0 ≤ -Real.sin (Real.pi * x) := by
        rw [← Real.sin_neg, ← mul_neg]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith only [Real.pi_pos, hx0])
          (by rw [abs_of_nonpos hx0] at h1; linarith only [h1, Real.pi_pos])
      rw [← abs_neg, abs_of_nonneg hnn]
  rw [habs_sin]
  have hmul : 2 / Real.pi * (Real.pi * |x|) = 2 * |x| := by
    field_simp [Real.pi_ne_zero]; ring
  linarith only [hsin, hmul]

private lemma cosPow_deriv_at (t₀ : ℝ) (N : ℕ) (t : ℝ) :
    HasDerivAt (cosPowKernel t₀ N)
      (-(2 * (N : ℝ) * Real.pi * Real.sin (Real.pi * (t - t₀)) *
        Real.cos (Real.pi * (t - t₀)) ^ (2 * N - 1))) t := by
  have ha : HasDerivAt (fun x => Real.pi * (x - t₀)) Real.pi t := by
    simpa using ((hasDerivAt_id t).sub_const t₀).const_mul Real.pi
  have h1 := ha.cos.pow (2 * N)
  convert h1 using 1
  push_cast; ring

private lemma cosPow_moments (t₀ : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    (∫ t in (t₀ - 1 / 2)..(t₀ + 1 / 2), cosPowKernel t₀ N t ^ 2 = wallis (2 * N)) ∧
    (∫ t in (t₀ - 1 / 2)..(t₀ + 1 / 2), (t - t₀) ^ 2 * cosPowKernel t₀ N t ^ 2 ≤
      wallis (2 * N) / (16 * (N : ℝ))) ∧
    (∫ t in (t₀ - 1 / 2)..(t₀ + 1 / 2), deriv (cosPowKernel t₀ N) t ^ 2 ≤
      2 * Real.pi ^ 2 * (N : ℝ) * wallis (2 * N)) ∧
    (∫ t in (t₀ - 1 / 2)..(t₀ + 1 / 2), (t - t₀) ^ 4 * deriv (cosPowKernel t₀ N) t ^ 2 ≤
      (Real.pi ^ 2 / (N : ℝ)) * wallis (2 * N)) := by
  have hN1r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith only [hN1r]
  have hshift_eq : ∀ f : ℝ → ℝ,
      ∫ t in (t₀ - 1 / 2)..(t₀ + 1 / 2), f (t - t₀) = ∫ x in (-1 / 2 : ℝ)..(1 / 2), f x := fun f => by
    rw [intervalIntegral.integral_comp_sub_right]
    congr 1 <;> ring
  have hdφ_sq : ∀ t, deriv (cosPowKernel t₀ N) t ^ 2 =
      4 * (N : ℝ) ^ 2 * Real.pi ^ 2 *
        (Real.sin (Real.pi * (t - t₀)) ^ 2 * Real.cos (Real.pi * (t - t₀)) ^ (4 * N - 2)) := fun t => by
    rw [(cosPow_deriv_at t₀ N t).deriv]
    have hp : 2 * (2 * N - 1) = 4 * N - 2 := by omega
    rw [neg_sq, mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, mul_comm (2 * N - 1) 2, hp]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have heq : (fun t => cosPowKernel t₀ N t ^ 2) =
        fun t => (Real.cos (Real.pi * (t - t₀))) ^ (2 * (2 * N)) := by
      ext t; simp only [cosPowKernel, ← pow_mul]; congr 1; ring
    rw [heq, hshift_eq (fun x => (Real.cos (Real.pi * x)) ^ (2 * (2 * N)))]; rfl
  · have heq : (fun t => (t - t₀) ^ 2 * cosPowKernel t₀ N t ^ 2) =
        fun t => (t - t₀) ^ 2 * (Real.cos (Real.pi * (t - t₀))) ^ (4 * N) := by
      ext t; simp only [cosPowKernel, ← pow_mul]; congr 1; ring
    rw [heq, hshift_eq (fun x => x ^ 2 * (Real.cos (Real.pi * x)) ^ (4 * N))]
    have hmono : ∫ x in (-1 / 2 : ℝ)..(1 / 2), x ^ 2 * (Real.cos (Real.pi * x)) ^ (4 * N) ≤
        ∫ x in (-1 / 2 : ℝ)..(1 / 2),
          (1 / 4 : ℝ) * (Real.sin (Real.pi * x) ^ 2 * Real.cos (Real.pi * x) ^ (4 * N)) := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        (((continuous_id.pow 2).mul ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow _)).intervalIntegrable _ _)
        ((continuous_const.mul (((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2).mul
          ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow _))).intervalIntegrable _ _)
        fun x hx => ?_
      have hsq := pow_le_pow_left₀ (abs_nonneg x)
        (abs_le_half_abs_sin_pi (abs_le.mpr ⟨by linarith only [hx.1], hx.2⟩)) 2
      rw [sq_abs, mul_pow, sq_abs] at hsq
      have hcnn : 0 ≤ Real.cos (Real.pi * x) ^ (4 * N) := by
        rw [show 4 * N = 2 * (2 * N) by ring, pow_mul]; exact pow_nonneg (sq_nonneg _) _
      have := mul_le_mul_of_nonneg_right hsq hcnn
      linarith only [this]
    rw [intervalIntegral.integral_const_mul, wallis_sin_sq_cos N] at hmono
    refine hmono.trans ?_
    have hdiv : wallis (2 * N) / (4 * (4 * (N : ℝ) + 2)) ≤ wallis (2 * N) / (16 * (N : ℝ)) :=
      div_le_div_of_nonneg_left (wallis_pos (2 * N)).le (by positivity) (by linarith only [hNpos])
    have heq' : (1 / 4 : ℝ) * (wallis (2 * N) / (4 * (N : ℝ) + 2)) =
        wallis (2 * N) / (4 * (4 * (N : ℝ) + 2)) := by
      rw [div_mul_div_comm, one_mul]
    linarith only [hdiv, heq']
  · rw [show (fun t => deriv (cosPowKernel t₀ N) t ^ 2) = fun t =>
        (4 * (N : ℝ) ^ 2 * Real.pi ^ 2) *
          (Real.sin (Real.pi * (t - t₀)) ^ 2 * Real.cos (Real.pi * (t - t₀)) ^ (4 * N - 2)) from funext hdφ_sq,
      intervalIntegral.integral_const_mul,
      hshift_eq (fun x => Real.sin (Real.pi * x) ^ 2 * Real.cos (Real.pi * x) ^ (4 * N - 2)),
      wallis_sin_sq_cos_pred hN]
    have hfrac : 4 * (N : ℝ) ^ 2 / (4 * (N : ℝ) - 1) ≤ 2 * (N : ℝ) := by
      rw [div_le_iff₀ (by linarith only [hN1r])]; nlinarith only [hN1r]
    have h1 : 4 * (N : ℝ) ^ 2 * Real.pi ^ 2 * (wallis (2 * N) / (4 * (N : ℝ) - 1)) =
        (4 * (N : ℝ) ^ 2 / (4 * (N : ℝ) - 1)) * (Real.pi ^ 2 * wallis (2 * N)) := by ring
    rw [h1]
    have := mul_le_mul_of_nonneg_right hfrac (mul_nonneg (sq_nonneg Real.pi) (wallis_pos (2 * N)).le)
    linarith only [this]
  · have heq : (fun t => (t - t₀) ^ 4 * deriv (cosPowKernel t₀ N) t ^ 2) = fun t =>
        (4 * (N : ℝ) ^ 2 * Real.pi ^ 2) *
          ((t - t₀) ^ 4 * (Real.sin (Real.pi * (t - t₀)) ^ 2 * Real.cos (Real.pi * (t - t₀)) ^ (4 * N - 2))) := by
      ext t; rw [hdφ_sq t]; ring
    rw [heq, intervalIntegral.integral_const_mul,
      hshift_eq (fun x => x ^ 4 * (Real.sin (Real.pi * x) ^ 2 * Real.cos (Real.pi * x) ^ (4 * N - 2)))]
    have hmono : ∫ x in (-1 / 2 : ℝ)..(1 / 2),
          x ^ 4 * (Real.sin (Real.pi * x) ^ 2 * Real.cos (Real.pi * x) ^ (4 * N - 2)) ≤
        ∫ x in (-1 / 2 : ℝ)..(1 / 2),
          (1 / 16 : ℝ) * (Real.sin (Real.pi * x) ^ 6 * Real.cos (Real.pi * x) ^ (4 * N - 2)) := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        (((continuous_id.pow 4).mul (((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2).mul
          ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow _))).intervalIntegrable _ _)
        ((continuous_const.mul (((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 6).mul
          ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow _))).intervalIntegrable _ _)
        fun x hx => ?_
      have hsq := pow_le_pow_left₀ (abs_nonneg x)
        (abs_le_half_abs_sin_pi (abs_le.mpr ⟨by linarith only [hx.1], hx.2⟩)) 4
      have ha4 : |x| ^ 4 = x ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
      have hs4 : |Real.sin (Real.pi * x)| ^ 4 = Real.sin (Real.pi * x) ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
      rw [ha4, mul_pow, hs4] at hsq
      have hcnn : 0 ≤ Real.sin (Real.pi * x) ^ 2 * Real.cos (Real.pi * x) ^ (4 * N - 2) := by
        refine mul_nonneg (sq_nonneg _) ?_
        rw [show 4 * N - 2 = 2 * (2 * N - 1) by omega, pow_mul]; exact pow_nonneg (sq_nonneg _) _
      have := mul_le_mul_of_nonneg_right hsq hcnn
      have h6 : Real.sin (Real.pi * x) ^ 4 * (Real.sin (Real.pi * x) ^ 2 * Real.cos (Real.pi * x) ^ (4 * N - 2)) =
          Real.sin (Real.pi * x) ^ 6 * Real.cos (Real.pi * x) ^ (4 * N - 2) := by ring
      linarith only [this, h6]
    rw [intervalIntegral.integral_const_mul] at hmono
    have h1 := mul_le_mul_of_nonneg_left (hmono.trans (mul_le_mul_of_nonneg_left
      (wallis_sin_six_cos_pred hN) (by norm_num))) (by positivity : 0 ≤ 4 * (N : ℝ) ^ 2 * Real.pi ^ 2)
    refine h1.trans ?_
    have hcoeff : 4 * (N : ℝ) ^ 2 * Real.pi ^ 2 * ((1 / 16 : ℝ) * (15 / (64 * (N : ℝ) ^ 3) * wallis (2 * N))) =
        (15 / 256) * (Real.pi ^ 2 / (N : ℝ) * wallis (2 * N)) := by
      field_simp [hNpos.ne']; ring
    rw [hcoeff]
    have hnn : 0 ≤ Real.pi ^ 2 / (N : ℝ) * wallis (2 * N) :=
      mul_nonneg (div_nonneg (sq_nonneg _) hNpos.le) (wallis_pos (2 * N)).le
    linarith only [hnn]

private lemma asymptoticGap_mul_L2_le {J Γ : ℝ → (V →L[ℝ] V)} {ξ : ℝ → V}
    (hξ : AN.PeriodicSmooth ξ) (hpos : 0 < AN.cylinderL2Norm ξ) :
    AN.asymptoticGap J Γ * AN.cylinderL2Norm ξ ≤ AN.cylinderL2Norm (AN.asymptoticOperator J Γ ξ) := by
  set nrm := AN.cylinderL2Norm ξ
  let η : ℝ → V := fun t => nrm⁻¹ • ξ t
  have hη : AN.PeriodicSmooth η :=
    ⟨contDiff_const.smul hξ.1, fun t => by simp [η, hξ.2 t]⟩
  have hη_norm : AN.cylinderL2Norm η = 1 := by
    unfold AN.cylinderL2Norm
    have heq : (fun t => ‖η t‖ ^ 2) = fun t => (nrm⁻¹) ^ 2 * ‖ξ t‖ ^ 2 := by
      ext t; simp only [η, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), mul_pow]
    rw [heq, integral_mul_left, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_pos.mpr hpos).le]
    exact inv_mul_cancel₀ hpos.ne'
  have hAη : AN.asymptoticOperator J Γ η = fun t => nrm⁻¹ • AN.asymptoticOperator J Γ ξ t := by
    ext t
    have hd : deriv η t = nrm⁻¹ • deriv ξ t :=
      (((hξ.1.differentiable le_top t).hasDerivAt).const_smul nrm⁻¹).deriv
    simp only [AN.asymptoticOperator, η, hd, map_add, _root_.map_smul, smul_add]
  have hAη_norm : AN.cylinderL2Norm (AN.asymptoticOperator J Γ η) =
      nrm⁻¹ * AN.cylinderL2Norm (AN.asymptoticOperator J Γ ξ) := by
    rw [hAη]; unfold AN.cylinderL2Norm
    have heq : (fun t => ‖nrm⁻¹ • AN.asymptoticOperator J Γ ξ t‖ ^ 2) =
        fun t => (nrm⁻¹) ^ 2 * ‖AN.asymptoticOperator J Γ ξ t‖ ^ 2 := by
      ext t; simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), mul_pow]
    rw [heq, integral_mul_left, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_pos.mpr hpos).le]
  have hbdd : BddBelow {c : ℝ | ∃ ζ : ℝ → V, AN.PeriodicSmooth ζ ∧ AN.cylinderL2Norm ζ = 1 ∧
      c = AN.cylinderL2Norm (AN.asymptoticOperator J Γ ζ)} := by
    refine ⟨0, fun c hc => ?_⟩
    rcases hc with ⟨_, _, _, rfl⟩
    exact Real.sqrt_nonneg _
  have hle : AN.asymptoticGap J Γ ≤ nrm⁻¹ * AN.cylinderL2Norm (AN.asymptoticOperator J Γ ξ) := by
    rw [← hAη_norm]; exact csInf_le hbdd ⟨η, hη, hη_norm, rfl⟩
  have := mul_le_mul_of_nonneg_right hle hpos.le
  rwa [mul_comm nrm⁻¹ _, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one] at this

/-- Helper: Taylor remainder bound for `J` at order 2. -/
private lemma norm_taylor_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' f'' : ℝ → E} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ u, HasDerivAt f (f' u) u) (hf' : ∀ u, HasDerivAt f' (f'' u) u)
    (hbd : ∀ u, ‖f'' u‖ ≤ M) (t₀ t : ℝ) :
    ‖f t - f t₀ - (t - t₀) • f' t₀‖ ≤ M * (t - t₀) ^ 2 := by
  let g : ℝ → E := fun u => f u - f t₀ - (u - t₀) • f' t₀
  have hg_deriv : ∀ u, HasDerivAt g (f' u - f' t₀) u := fun u => by
    have h1 : HasDerivAt (fun y => (y - t₀) • f' t₀) ((1 : ℝ) • f' t₀) u :=
      ((hasDerivAt_id u).sub_const t₀).smul_const (f' t₀)
    simpa [g] using ((hf u).sub (hasDerivAt_const u (f t₀))).sub h1
  have hg_bd : ∀ u ∈ Set.uIcc t₀ t, ‖f' u - f' t₀‖ ≤ M * |t - t₀| := fun u hu => by
    have hmvt1 : ‖f' u - f' t₀‖ ≤ M * |u - t₀| := by
      simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := f') (f' := f'') (s := Set.uIcc t₀ u)
        (fun y _ => (hf' y).hasDerivWithinAt) (fun y _ => hbd y)
        (convex_uIcc t₀ u) Set.left_mem_uIcc Set.right_mem_uIcc
    have hu_le : |u - t₀| ≤ |t - t₀| := by
      rcases le_total t₀ t with htt | htt
      · rw [Set.uIcc_of_le htt] at hu
        rw [abs_of_nonneg (by linarith only [hu.1]), abs_of_nonneg (by linarith only [htt])]
        linarith only [hu.2]
      · rw [Set.uIcc_of_ge htt] at hu
        rw [abs_of_nonpos (by linarith only [hu.2]), abs_of_nonpos (by linarith only [htt])]
        linarith only [hu.1]
    exact hmvt1.trans (mul_le_mul_of_nonneg_left hu_le hM)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := g) (f' := fun u => f' u - f' t₀) (s := Set.uIcc t₀ t)
    (fun u _ => (hg_deriv u).hasDerivWithinAt) hg_bd
    (convex_uIcc t₀ t) Set.left_mem_uIcc Set.right_mem_uIcc
  have hg0 : g t₀ = 0 := by simp [g]
  rw [hg0, sub_zero] at hmvt
  have hmvt' : ‖g t‖ ≤ M * |t - t₀| * |t - t₀| := by simpa [Real.norm_eq_abs] using hmvt
  rwa [mul_assoc, show |t - t₀| * |t - t₀| = (t - t₀) ^ 2 by rw [← sq, sq_abs]] at hmvt'

/-- Lower bound on `‖ξ t‖²` for the localized test section `ξ(t) = φ(t) • (v - s(t) • Γ(t₀) v)`. -/
private lemma localized_test_lower {Γ : ℝ → (V →L[ℝ] V)} {MΓ : ℝ}
    (hMΓnn : 0 ≤ MΓ) (hMΓ : ∀ t, ‖Γ t‖ ≤ MΓ) (t₀ : ℝ) (N : ℕ) (v : V) (t : ℝ) :
    let φ := cosPowKernel t₀ N
    let s := fun τ => Real.sin (2 * Real.pi * (τ - t₀)) / (2 * Real.pi)
    let ξ : ℝ → V := fun τ => φ τ • (v - s τ • Γ t₀ v)
    (1 / 2 - MΓ ^ 2 * (t - t₀) ^ 2) * (φ t) ^ 2 * ‖v‖ ^ 2 ≤ ‖ξ t‖ ^ 2 := by
  intro φ s ξ
  set x : ℝ := t - t₀
  have hs_le : |s t| ≤ |x| := by
    simp only [s, x, abs_div, abs_of_pos (show (0 : ℝ) < 2 * Real.pi by positivity)]
    rw [div_le_iff₀ (show (0 : ℝ) < 2 * Real.pi by positivity)]
    have hsin := Real.abs_sin_le_abs (x := 2 * Real.pi * (t - t₀))
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < 2 * Real.pi by positivity)] at hsin
    linarith only [hsin]
  have hΓv : ‖Γ t₀ v‖ ≤ MΓ * ‖v‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hMΓ t₀) (norm_nonneg _))
  have hsub : ‖v‖ - MΓ * |x| * ‖v‖ ≤ ‖v - s t • Γ t₀ v‖ := by
    have h1 := norm_sub_norm_le v (s t • Γ t₀ v)
    have h2 : ‖s t • Γ t₀ v‖ ≤ MΓ * |x| * ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have := mul_le_mul hs_le hΓv (norm_nonneg _) (abs_nonneg _)
      linarith only [this, show |x| * (MΓ * ‖v‖) = MΓ * |x| * ‖v‖ by ring]
    linarith only [h1, h2]
  have hsq1 : (1 / 2 - MΓ ^ 2 * x ^ 2) * ‖v‖ ^ 2 ≤ ‖v - s t • Γ t₀ v‖ ^ 2 := by
    have hgen : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → a - b ≤ c → 0 ≤ c → (1 / 2) * a ^ 2 - b ^ 2 ≤ c ^ 2 := by
      intro a b c ha hb h1 hc
      by_cases hab : a ≤ b
      · nlinarith only [ha, hb, hab, sq_nonneg c]
      · push_neg at hab
        have hsq : (a - b) ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (by linarith only [hab]) h1 2
        nlinarith [sq_nonneg (a - 2 * b), hsq]
    have h0 := hgen ‖v‖ (MΓ * |x| * ‖v‖) ‖v - s t • Γ t₀ v‖ (norm_nonneg v)
      (mul_nonneg (mul_nonneg hMΓnn (abs_nonneg x)) (norm_nonneg v)) hsub (norm_nonneg _)
    have hsqx : |x| ^ 2 = x ^ 2 := sq_abs x
    have hrew : (MΓ * |x| * ‖v‖) ^ 2 = MΓ ^ 2 * x ^ 2 * ‖v‖ ^ 2 := by
      rw [mul_pow, mul_pow, hsqx]
    have hrew2 : (1 / 2 - MΓ ^ 2 * x ^ 2) * ‖v‖ ^ 2 = 1 / 2 * ‖v‖ ^ 2 - MΓ ^ 2 * x ^ 2 * ‖v‖ ^ 2 := by ring
    rw [hrew] at h0
    rw [hrew2]
    exact h0
  have hξ_norm : ‖ξ t‖ ^ 2 = (φ t) ^ 2 * ‖v - s t • Γ t₀ v‖ ^ 2 := by
    simp only [ξ, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hξ_norm]
  have := mul_le_mul_of_nonneg_left hsq1 (sq_nonneg (φ t))
  have hrew2 : (φ t) ^ 2 * ((1 / 2 - MΓ ^ 2 * x ^ 2) * ‖v‖ ^ 2) =
      (1 / 2 - MΓ ^ 2 * x ^ 2) * (φ t) ^ 2 * ‖v‖ ^ 2 := by ring
  linarith only [this, hrew2]

/-- First piece of the upper bound on `AN.asymptoticOperator J Γ ξ t`. -/
private lemma localized_test_part1
    {J Γ : ℝ → (V →L[ℝ] V)} {MJ1 MJ2 MΓ : ℝ}
    (hMJ1nn : 0 ≤ MJ1) (hMJ2nn : 0 ≤ MJ2)
    (hMJ1 : ∀ t, ‖deriv J t‖ ≤ MJ1) (hMJ2 : ∀ t, ‖deriv (deriv J) t‖ ≤ MJ2) (hMΓ : ∀ t, ‖Γ t‖ ≤ MΓ)
    (hJdiff : ∀ t, HasDerivAt J (deriv J t) t)
    (hdJdiff : ∀ t, HasDerivAt (deriv J) (deriv (deriv J) t) t)
    (hcomm : ∀ t v, ‖deriv J t v - J t (Γ t v)‖ ≤ ‖Γ t‖ * ‖J t v‖)
    (t₀ : ℝ) (v : V) (t : ℝ) (ht : |t - t₀| ≤ 1 / 2) :
    let s := Real.sin (2 * Real.pi * (t - t₀)) / (2 * Real.pi)
    ‖J t (v - s • Γ t₀ v)‖ ≤
      (1 + MΓ) * ‖J t₀ v‖ + (7 * MJ1 + MJ2 + MJ1 * MΓ) * (t - t₀) ^ 2 * ‖v‖ := by
  intro s
  set x : ℝ := t - t₀
  have hs_le : |s| ≤ |x| := by
    simp only [s, x, abs_div, abs_of_pos (show (0 : ℝ) < 2 * Real.pi by positivity)]
    rw [div_le_iff₀ (show (0 : ℝ) < 2 * Real.pi by positivity)]
    have hsin := Real.abs_sin_le_abs (x := 2 * Real.pi * (t - t₀))
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < 2 * Real.pi by positivity)] at hsin
    linarith only [hsin]
  have hs_sub : |s - x| ≤ 7 * x ^ 2 := by
    have h1 : s - x = (Real.sin (2 * Real.pi * x) - 2 * Real.pi * x) / (2 * Real.pi) := by
      simp only [s, x]; field_simp [Real.pi_ne_zero]
    rw [h1, abs_div, abs_of_pos (show (0 : ℝ) < 2 * Real.pi by positivity)]
    have h2 := abs_sin_sub_self_le (2 * Real.pi * x)
    have h3 : (2 * Real.pi * x) ^ 2 / (2 * Real.pi) = 2 * Real.pi * x ^ 2 := by
      field_simp [Real.pi_ne_zero]; ring
    have h4 : |Real.sin (2 * Real.pi * x) - 2 * Real.pi * x| / (2 * Real.pi) ≤ 2 * Real.pi * x ^ 2 := by
      rw [← h3]; exact div_le_div_of_nonneg_right h2 (by positivity)
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    nlinarith only [h4, hpi, sq_nonneg x]
  have hΓv : ‖Γ t₀ v‖ ≤ MΓ * ‖v‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hMΓ t₀) (norm_nonneg _))
  have hJ_lip : ‖J t - J t₀‖ ≤ MJ1 * |x| := by
    simpa [x, Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := J) (f' := deriv J) (s := Set.uIcc t₀ t)
      (fun u _ => (hJdiff u).hasDerivWithinAt) (fun u _ => hMJ1 u)
      (convex_uIcc t₀ t) Set.left_mem_uIcc Set.right_mem_uIcc
  have hJ_taylor : ‖J t - J t₀ - x • deriv J t₀‖ ≤ MJ2 * x ^ 2 :=
    norm_taylor_two hMJ2nn hJdiff hdJdiff hMJ2 t₀ t
  have hid : J t (v - s • Γ t₀ v) =
      J t₀ v + s • (deriv J t₀ v - J t₀ (Γ t₀ v)) +
      (x - s) • deriv J t₀ v + (J t - J t₀ - x • deriv J t₀) v -
      s • (J t - J t₀) (Γ t₀ v) := by
    simp only [map_sub, _root_.map_smul, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply, smul_sub, sub_smul]; abel
  rw [hid]
  have hb1 : ‖s • (deriv J t₀ v - J t₀ (Γ t₀ v))‖ ≤ MΓ * ‖J t₀ v‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hs1 : |s| ≤ 1 := hs_le.trans (ht.trans (by norm_num))
    have h0 := mul_le_mul hs1 (hcomm t₀ v) (norm_nonneg _) zero_le_one
    have h1 := mul_le_mul_of_nonneg_right (hMΓ t₀) (norm_nonneg (J t₀ v))
    linarith only [h0, h1]
  have hb2 : ‖(x - s) • deriv J t₀ v‖ ≤ 7 * MJ1 * x ^ 2 * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_sub_comm]
    have hdJv : ‖deriv J t₀ v‖ ≤ MJ1 * ‖v‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hMJ1 t₀) (norm_nonneg _))
    have h0 := mul_le_mul hs_sub hdJv (norm_nonneg _) (by positivity)
    linarith only [h0, show 7 * x ^ 2 * (MJ1 * ‖v‖) = 7 * MJ1 * x ^ 2 * ‖v‖ by ring]
  have hb3 : ‖(J t - J t₀ - x • deriv J t₀) v‖ ≤ MJ2 * x ^ 2 * ‖v‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hJ_taylor (norm_nonneg _))
  have hb4 : ‖s • (J t - J t₀) (Γ t₀ v)‖ ≤ MJ1 * MΓ * x ^ 2 * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hinner : ‖(J t - J t₀) (Γ t₀ v)‖ ≤ (MJ1 * |x|) * (MΓ * ‖v‖) :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hJ_lip hΓv (norm_nonneg _) (by positivity))
    have hprod := mul_le_mul hs_le hinner (norm_nonneg _) (abs_nonneg x)
    have hsq : |x| * (MJ1 * |x| * (MΓ * ‖v‖)) = MJ1 * MΓ * x ^ 2 * ‖v‖ := by
      have hxx : |x| * |x| = x ^ 2 := by rw [← sq, sq_abs]
      calc |x| * (MJ1 * |x| * (MΓ * ‖v‖)) = MJ1 * MΓ * (|x| * |x|) * ‖v‖ := by ring
        _ = MJ1 * MΓ * x ^ 2 * ‖v‖ := by rw [hxx]
    linarith only [hprod, hsq]
  have htri1 := norm_sub_le (J t₀ v + s • (deriv J t₀ v - J t₀ (Γ t₀ v)) +
        (x - s) • deriv J t₀ v + (J t - J t₀ - x • deriv J t₀) v) (s • (J t - J t₀) (Γ t₀ v))
  have htri2 := norm_add_le (J t₀ v + s • (deriv J t₀ v - J t₀ (Γ t₀ v)) +
        (x - s) • deriv J t₀ v) ((J t - J t₀ - x • deriv J t₀) v)
  have htri3 := norm_add_le (J t₀ v + s • (deriv J t₀ v - J t₀ (Γ t₀ v))) ((x - s) • deriv J t₀ v)
  have htri4 := norm_add_le (J t₀ v) (s • (deriv J t₀ v - J t₀ (Γ t₀ v)))
  have hcomb : ‖J t₀ v‖ + MΓ * ‖J t₀ v‖ + 7 * MJ1 * x ^ 2 * ‖v‖ + MJ2 * x ^ 2 * ‖v‖ +
      MJ1 * MΓ * x ^ 2 * ‖v‖ = (1 + MΓ) * ‖J t₀ v‖ + (7 * MJ1 + MJ2 + MJ1 * MΓ) * x ^ 2 * ‖v‖ := by ring
  linarith only [htri1, htri2, htri3, htri4, hb1, hb2, hb3, hb4, hcomb]

/-- Second piece of the upper bound on `AN.asymptoticOperator J Γ ξ t`. -/
private lemma localized_test_part2
    {J Γ : ℝ → (V →L[ℝ] V)} {MJ MΓ MΓ1 : ℝ}
    (hMJnn : 0 ≤ MJ) (hMΓnn : 0 ≤ MΓ)
    (hMJ : ∀ t, ‖J t‖ ≤ MJ) (hMΓ : ∀ t, ‖Γ t‖ ≤ MΓ) (hMΓ1 : ∀ t, ‖deriv Γ t‖ ≤ MΓ1)
    (hΓdiff : ∀ t, HasDerivAt Γ (deriv Γ t) t) (t₀ : ℝ) (v : V) (t : ℝ) :
    let s := Real.sin (2 * Real.pi * (t - t₀)) / (2 * Real.pi)
    ‖J t ((Γ t - Real.cos (2 * Real.pi * (t - t₀)) • Γ t₀) v - s • Γ t (Γ t₀ v))‖ ≤
      (MJ * (MΓ1 + 7 * MΓ + MΓ ^ 2)) * |t - t₀| * ‖v‖ := by
  intro s
  set x : ℝ := t - t₀
  have hs_le : |s| ≤ |x| := by
    simp only [s, x, abs_div, abs_of_pos (show (0 : ℝ) < 2 * Real.pi by positivity)]
    rw [div_le_iff₀ (show (0 : ℝ) < 2 * Real.pi by positivity)]
    have hsin := Real.abs_sin_le_abs (x := 2 * Real.pi * (t - t₀))
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < 2 * Real.pi by positivity)] at hsin
    linarith only [hsin]
  have hcos_sub : |Real.cos (2 * Real.pi * x) - 1| ≤ 7 * |x| := by
    have h1 := abs_cos_sub_one_le (2 * Real.pi * x)
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < 2 * Real.pi by positivity)] at h1
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    nlinarith only [h1, hpi, abs_nonneg x]
  have hΓv : ‖Γ t₀ v‖ ≤ MΓ * ‖v‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hMΓ t₀) (norm_nonneg _))
  have hΓ_lip : ‖Γ t - Γ t₀‖ ≤ MΓ1 * |x| := by
    simpa [x, Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := Γ) (f' := deriv Γ) (s := Set.uIcc t₀ t)
      (fun u _ => (hΓdiff u).hasDerivWithinAt) (fun u _ => hMΓ1 u)
      (convex_uIcc t₀ t) Set.left_mem_uIcc Set.right_mem_uIcc
  have hsplit : (Γ t - Real.cos (2 * Real.pi * x) • Γ t₀) v =
      (Γ t - Γ t₀) v - (Real.cos (2 * Real.pi * x) - 1) • Γ t₀ v := by
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, sub_smul, one_smul]; abel
  have hc1 : ‖(Γ t - Γ t₀) v‖ ≤ MΓ1 * |x| * ‖v‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hΓ_lip (norm_nonneg _))
  have hc2 : ‖(Real.cos (2 * Real.pi * x) - 1) • Γ t₀ v‖ ≤ 7 * MΓ * |x| * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have h0 := mul_le_mul hcos_sub hΓv (norm_nonneg _) (by positivity)
    linarith only [h0, show 7 * |x| * (MΓ * ‖v‖) = 7 * MΓ * |x| * ‖v‖ by ring]
  have hc3 : ‖s • Γ t (Γ t₀ v)‖ ≤ MΓ ^ 2 * |x| * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hgg : ‖Γ t (Γ t₀ v)‖ ≤ MΓ * (MΓ * ‖v‖) :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hMΓ t) hΓv (norm_nonneg _) hMΓnn)
    have h0 := mul_le_mul hs_le hgg (norm_nonneg _) (abs_nonneg _)
    linarith only [h0, show |x| * (MΓ * (MΓ * ‖v‖)) = MΓ ^ 2 * |x| * ‖v‖ by ring]
  have harg : ‖(Γ t - Real.cos (2 * Real.pi * x) • Γ t₀) v - s • Γ t (Γ t₀ v)‖ ≤
      (MΓ1 + 7 * MΓ + MΓ ^ 2) * |x| * ‖v‖ := by
    rw [hsplit]
    have ht1 := norm_sub_le ((Γ t - Γ t₀) v - (Real.cos (2 * Real.pi * x) - 1) • Γ t₀ v) (s • Γ t (Γ t₀ v))
    have ht2 := norm_sub_le ((Γ t - Γ t₀) v) ((Real.cos (2 * Real.pi * x) - 1) • Γ t₀ v)
    linarith only [ht1, ht2, hc1, hc2, hc3]
  have hJop := (ContinuousLinearMap.le_opNorm (J t) _).trans (mul_le_mul (hMJ t) harg (norm_nonneg _) hMJnn)
  linarith only [hJop, show MJ * ((MΓ1 + 7 * MΓ + MΓ ^ 2) * |x| * ‖v‖) =
    MJ * (MΓ1 + 7 * MΓ + MΓ ^ 2) * |x| * ‖v‖ by ring]

/-- Pointwise Taylor estimate for the localized test section `ξ(t) = φ(t) • (v - s(t) • Γ(t₀) v)`. -/
private lemma localized_test_pointwise
    {J Γ : ℝ → (V →L[ℝ] V)} {MJ MJ1 MJ2 MΓ MΓ1 : ℝ}
    (hMJnn : 0 ≤ MJ) (hMJ1nn : 0 ≤ MJ1) (hMJ2nn : 0 ≤ MJ2) (hMΓnn : 0 ≤ MΓ)
    (hMJ : ∀ t, ‖J t‖ ≤ MJ) (hMJ1 : ∀ t, ‖deriv J t‖ ≤ MJ1)
    (hMJ2 : ∀ t, ‖deriv (deriv J) t‖ ≤ MJ2) (hMΓ : ∀ t, ‖Γ t‖ ≤ MΓ) (hMΓ1 : ∀ t, ‖deriv Γ t‖ ≤ MΓ1)
    (hJdiff : ∀ t, HasDerivAt J (deriv J t) t)
    (hdJdiff : ∀ t, HasDerivAt (deriv J) (deriv (deriv J) t) t)
    (hΓdiff : ∀ t, HasDerivAt Γ (deriv Γ t) t)
    (hcomm : ∀ t v, ‖deriv J t v - J t (Γ t v)‖ ≤ ‖Γ t‖ * ‖J t v‖)
    (t₀ : ℝ) (N : ℕ) (v : V) (t : ℝ) (ht : |t - t₀| ≤ 1 / 2) :
    let φ := cosPowKernel t₀ N
    let s := fun τ => Real.sin (2 * Real.pi * (τ - t₀)) / (2 * Real.pi)
    let ξ : ℝ → V := fun τ => φ τ • (v - s τ • Γ t₀ v)
    ((1 / 2 - MΓ ^ 2 * (t - t₀) ^ 2) * (φ t) ^ 2 * ‖v‖ ^ 2 ≤ ‖ξ t‖ ^ 2) ∧
    (‖AN.asymptoticOperator J Γ ξ t‖ ^ 2 ≤
      3 * (1 + MΓ) ^ 2 * ‖J t₀ v‖ ^ 2 * (deriv φ t) ^ 2 +
      3 * (7 * MJ1 + MJ2 + MJ1 * MΓ) ^ 2 * ‖v‖ ^ 2 * ((t - t₀) ^ 4 * (deriv φ t) ^ 2) +
      3 * (MJ * (MΓ1 + 7 * MΓ + MΓ ^ 2)) ^ 2 * ‖v‖ ^ 2 * ((t - t₀) ^ 2 * (φ t) ^ 2)) := by
  intro φ s ξ
  refine ⟨localized_test_lower hMΓnn hMΓ t₀ N v t, ?_⟩
  have hds : HasDerivAt s (Real.cos (2 * Real.pi * (t - t₀))) t := by
    have ha : HasDerivAt (fun τ => 2 * Real.pi * (τ - t₀)) (2 * Real.pi) t := by
      simpa using ((hasDerivAt_id t).sub_const t₀).const_mul (2 * Real.pi)
    have h1 := ha.sin.div_const (2 * Real.pi)
    have h2 : Real.cos (2 * Real.pi * (t - t₀)) * (2 * Real.pi) / (2 * Real.pi) =
        Real.cos (2 * Real.pi * (t - t₀)) := by field_simp [Real.pi_ne_zero]
    rwa [h2] at h1
  have hdξ : deriv ξ t =
      deriv φ t • (v - s t • Γ t₀ v) - (φ t * Real.cos (2 * Real.pi * (t - t₀))) • Γ t₀ v := by
    have h1 : HasDerivAt (fun τ => v - s τ • Γ t₀ v)
        (-(Real.cos (2 * Real.pi * (t - t₀)) • Γ t₀ v)) t := by
      simpa using (hasDerivAt_const t v).sub (hds.smul_const (Γ t₀ v))
    have h2 := ((cosPow_deriv_at t₀ N t).smul h1)
    have hdφ_eq : deriv φ t =
        -(2 * (N : ℝ) * Real.pi * Real.sin (Real.pi * (t - t₀)) * Real.cos (Real.pi * (t - t₀)) ^ (2 * N - 1)) :=
      (cosPow_deriv_at t₀ N t).deriv
    rw [h2.deriv, ← hdφ_eq]
    change φ t • -(Real.cos (2 * Real.pi * (t - t₀)) • Γ t₀ v) + deriv φ t • (v - s t • Γ t₀ v) = _
    rw [smul_neg, smul_smul, add_comm, ← sub_eq_add_neg]
  have hdecomp : AN.asymptoticOperator J Γ ξ t =
      deriv φ t • J t (v - s t • Γ t₀ v) +
      φ t • J t ((Γ t - Real.cos (2 * Real.pi * (t - t₀)) • Γ t₀) v - s t • Γ t (Γ t₀ v)) := by
    have hin : deriv ξ t + Γ t (ξ t) =
        deriv φ t • (v - s t • Γ t₀ v) +
        φ t • ((Γ t - Real.cos (2 * Real.pi * (t - t₀)) • Γ t₀) v - s t • Γ t (Γ t₀ v)) := by
      rw [hdξ]
      simp only [ξ, map_sub, _root_.map_smul, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.smul_apply, smul_sub, mul_smul]
      abel
    unfold AN.asymptoticOperator
    rw [hin, map_add, _root_.map_smul, _root_.map_smul]
  have hpart1 := localized_test_part1 hMJ1nn hMJ2nn hMJ1 hMJ2 hMΓ hJdiff hdJdiff hcomm t₀ v t ht
  have hpart2 := localized_test_part2 hMJnn hMΓnn hMJ hMΓ hMΓ1 hΓdiff t₀ v t
  have htri : ‖AN.asymptoticOperator J Γ ξ t‖ ≤
      |deriv φ t| * ((1 + MΓ) * ‖J t₀ v‖ + (7 * MJ1 + MJ2 + MJ1 * MΓ) * (t - t₀) ^ 2 * ‖v‖) +
      |φ t| * ((MJ * (MΓ1 + 7 * MΓ + MΓ ^ 2)) * |t - t₀| * ‖v‖) := by
    rw [hdecomp]
    have h0 := norm_add_le (deriv φ t • J t (v - s t • Γ t₀ v))
      (φ t • J t ((Γ t - Real.cos (2 * Real.pi * (t - t₀)) • Γ t₀) v - s t • Γ t (Γ t₀ v)))
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at h0
    have h1 := mul_le_mul_of_nonneg_left hpart1 (abs_nonneg (deriv φ t))
    have h2 := mul_le_mul_of_nonneg_left hpart2 (abs_nonneg (φ t))
    linarith only [h0, h1, h2]
  have hsq3 : ∀ a b c : ℝ, (a + b + c) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 := fun a b c => by
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  have hnorm_split : ‖AN.asymptoticOperator J Γ ξ t‖ ≤
      (1 + MΓ) * ‖J t₀ v‖ * |deriv φ t| +
      (7 * MJ1 + MJ2 + MJ1 * MΓ) * ‖v‖ * ((t - t₀) ^ 2 * |deriv φ t|) +
      (MJ * (MΓ1 + 7 * MΓ + MΓ ^ 2)) * ‖v‖ * (|t - t₀| * |φ t|) := by
    linarith only [htri, show |deriv φ t| * ((1 + MΓ) * ‖J t₀ v‖ +
        (7 * MJ1 + MJ2 + MJ1 * MΓ) * (t - t₀) ^ 2 * ‖v‖) +
        |φ t| * ((MJ * (MΓ1 + 7 * MΓ + MΓ ^ 2)) * |t - t₀| * ‖v‖) =
        (1 + MΓ) * ‖J t₀ v‖ * |deriv φ t| +
        (7 * MJ1 + MJ2 + MJ1 * MΓ) * ‖v‖ * ((t - t₀) ^ 2 * |deriv φ t|) +
        (MJ * (MΓ1 + 7 * MΓ + MΓ ^ 2)) * ‖v‖ * (|t - t₀| * |φ t|) by ring]
  have hstep := (pow_le_pow_left₀ (norm_nonneg _) hnorm_split 2).trans (hsq3 _ _ _)
  have ha : ((1 + MΓ) * ‖J t₀ v‖ * |deriv φ t|) ^ 2 =
      (1 + MΓ) ^ 2 * ‖J t₀ v‖ ^ 2 * (deriv φ t) ^ 2 := by rw [mul_pow, mul_pow, sq_abs]
  have hb : ((7 * MJ1 + MJ2 + MJ1 * MΓ) * ‖v‖ * ((t - t₀) ^ 2 * |deriv φ t|)) ^ 2 =
      (7 * MJ1 + MJ2 + MJ1 * MΓ) ^ 2 * ‖v‖ ^ 2 * ((t - t₀) ^ 4 * (deriv φ t) ^ 2) := by
    rw [mul_pow, mul_pow, mul_pow, sq_abs]; ring
  have hc : ((MJ * (MΓ1 + 7 * MΓ + MΓ ^ 2)) * ‖v‖ * (|t - t₀| * |φ t|)) ^ 2 =
      (MJ * (MΓ1 + 7 * MΓ + MΓ ^ 2)) ^ 2 * ‖v‖ ^ 2 * ((t - t₀) ^ 2 * (φ t) ^ 2) := by
    simp only [mul_pow, sq_abs]
  rw [ha, hb, hc] at hstep
  linarith only [hstep, show 3 * ((1 + MΓ) ^ 2 * ‖J t₀ v‖ ^ 2 * (deriv φ t) ^ 2) +
      3 * ((7 * MJ1 + MJ2 + MJ1 * MΓ) ^ 2 * ‖v‖ ^ 2 * ((t - t₀) ^ 4 * (deriv φ t) ^ 2)) +
      3 * ((MJ * (MΓ1 + 7 * MΓ + MΓ ^ 2)) ^ 2 * ‖v‖ ^ 2 * ((t - t₀) ^ 2 * (φ t) ^ 2)) =
      3 * (1 + MΓ) ^ 2 * ‖J t₀ v‖ ^ 2 * (deriv φ t) ^ 2 +
      3 * (7 * MJ1 + MJ2 + MJ1 * MΓ) ^ 2 * ‖v‖ ^ 2 * ((t - t₀) ^ 4 * (deriv φ t) ^ 2) +
      3 * (MJ * (MΓ1 + 7 * MΓ + MΓ ^ 2)) ^ 2 * ‖v‖ ^ 2 * ((t - t₀) ^ 2 * (φ t) ^ 2) by ring]

/-- Uniform lower bound `m * ‖v‖ ≤ ‖J t v‖` (`m > 0`) on an arbitrary real inner product space `V`,
derived purely from periodicity, smoothness, symmetry of `asymptoticOperator J Γ`, and
`0 < asymptoticGap J Γ`. -/
theorem J_coercive {J Γ : ℝ → (V →L[ℝ] V)} (hJper : ∀ t, J (t + 1) = J t)
    (hΓper : ∀ t, Γ (t + 1) = Γ t) (hJcd : ContDiff ℝ ⊤ J) (hΓcd : ContDiff ℝ ⊤ Γ)
    (hsym : ∀ ξ η : ℝ → V, AN.PeriodicSmooth ξ → AN.PeriodicSmooth η →
      ∫ t in Set.Icc 0 1, @inner ℝ _ _ (AN.asymptoticOperator J Γ ξ t) (η t) =
        ∫ t in Set.Icc 0 1, @inner ℝ _ _ (ξ t) (AN.asymptoticOperator J Γ η t))
    (hgap : 0 < AN.asymptoticGap J Γ) :
    ∃ m : ℝ, 0 < m ∧ ∀ t : ℝ, ∀ v : V, m * ‖v‖ ≤ ‖J t v‖ := by
  set δ : ℝ := AN.asymptoticGap J Γ
  have hJ2 : ContDiff ℝ 2 J := hJcd.of_le (by decide : (2 : WithTop ℕ∞) ≤ ⊤)
  have hdJ1 : ContDiff ℝ 1 (deriv J) := by
    have := (contDiff_succ_iff_deriv (n := (1 : ℕ))).mp hJ2
    exact this.2.2
  have hJdiff : ∀ t, HasDerivAt J (deriv J t) t := fun t => (hJcd.differentiable le_top t).hasDerivAt
  have hdJdiff : ∀ t, HasDerivAt (deriv J) (deriv (deriv J) t) t := fun t =>
    (hdJ1.differentiable le_rfl t).hasDerivAt
  have hΓdiff : ∀ t, HasDerivAt Γ (deriv Γ t) t := fun t => (hΓcd.differentiable le_top t).hasDerivAt
  have hdJper : ∀ t, deriv J (t + 1) = deriv J t :=
    periodic_deriv (fun t => (hJdiff t).differentiableAt) hJper
  have hd2Jper : ∀ t, deriv (deriv J) (t + 1) = deriv (deriv J) t :=
    periodic_deriv (fun t => (hdJdiff t).differentiableAt) hdJper
  have hdΓper : ∀ t, deriv Γ (t + 1) = deriv Γ t :=
    periodic_deriv (fun t => (hΓdiff t).differentiableAt) hΓper
  obtain ⟨MJ, hMJnn, hMJ⟩ := periodic_bounded_of_continuous hJcd.continuous hJper
  obtain ⟨MJ1, hMJ1nn, hMJ1⟩ := periodic_bounded_of_continuous hdJ1.continuous hdJper
  obtain ⟨MJ2, hMJ2nn, hMJ2⟩ := periodic_bounded_of_continuous (hdJ1.continuous_deriv le_rfl) hd2Jper
  obtain ⟨MΓ, hMΓnn, hMΓ⟩ := periodic_bounded_of_continuous hΓcd.continuous hΓper
  obtain ⟨MΓ1, hMΓ1nn, hMΓ1⟩ := periodic_bounded_of_continuous
    ((hΓcd.of_le (by decide : (1 : WithTop ℕ∞) ≤ ⊤)).continuous_deriv le_rfl) hdΓper
  set A1 : ℝ := 1 + MΓ
  set A2 : ℝ := 7 * MJ1 + MJ2 + MJ1 * MΓ
  set A3 : ℝ := MJ * (MΓ1 + 7 * MΓ + MΓ ^ 2)
  set K_err : ℝ := 3 * A2 ^ 2 * Real.pi ^ 2 + 3 * A3 ^ 2
  have hA1_pos : 0 < A1 := by positivity
  have hK_nn : 0 ≤ K_err := by positivity
  obtain ⟨N, hN_ge⟩ := exists_nat_gt (max 1 (max (MΓ ^ 2 / 4) (8 * K_err / δ ^ 2)))
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN_ge
    exact_mod_cast this.le
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hN1)
  have hN_Γ : MΓ ^ 2 / (16 * (N : ℝ)) ≤ 1 / 4 := by
    have h1 : MΓ ^ 2 / 4 < (N : ℝ) := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hN_ge
    rw [div_le_iff₀ (by positivity)]; linarith only [h1]
  have hN_err : K_err / (N : ℝ) ≤ δ ^ 2 / 8 := by
    have h1 : 8 * K_err / δ ^ 2 < (N : ℝ) := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hN_ge
    have h2 : 8 * K_err < (N : ℝ) * δ ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hgap)).mp h1
    rw [div_le_div_iff₀ hN_pos (by norm_num)]; linarith only [h2]
  set m : ℝ := Real.sqrt (δ ^ 2 / (48 * Real.pi ^ 2 * A1 ^ 2 * (N : ℝ)))
  have hm_pos : 0 < m := Real.sqrt_pos.mpr (by positivity)
  refine ⟨m, hm_pos, fun t₀ v => ?_⟩
  by_cases hv : v = 0
  · simp [hv]
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let φ : ℝ → ℝ := cosPowKernel t₀ N
  let s : ℝ → ℝ := fun t => Real.sin (2 * Real.pi * (t - t₀)) / (2 * Real.pi)
  let ξ : ℝ → V := fun t => φ t • (v - s t • Γ t₀ v)
  have hφcd : ContDiff ℝ ⊤ φ := cosPowKernel_contDiff t₀ N
  have hφper : ∀ t, φ (t + 1) = φ t := cosPowKernel_periodic t₀ N
  have hscd : ContDiff ℝ ⊤ s :=
    (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).div_const _
  have hsper : ∀ t, s (t + 1) = s t := fun t => by
    simp only [s]
    rw [show 2 * Real.pi * (t + 1 - t₀) = 2 * Real.pi * (t - t₀) + 2 * Real.pi by ring,
      Real.sin_add_two_pi]
  have hξ_ps : AN.PeriodicSmooth ξ :=
    ⟨hφcd.smul (contDiff_const.sub (hscd.smul contDiff_const)), fun t => by simp [ξ, hφper, hsper]⟩
  obtain ⟨hI_phi, hI_x2_phi, hI_dphi, hI_x4_dphi⟩ := cosPow_moments t₀ hN1
  have hpt : ∀ t, |t - t₀| ≤ 1 / 2 →
      ((1 / 2 - MΓ ^ 2 * (t - t₀) ^ 2) * (φ t) ^ 2 * ‖v‖ ^ 2 ≤ ‖ξ t‖ ^ 2) ∧
      (‖AN.asymptoticOperator J Γ ξ t‖ ^ 2 ≤
        3 * A1 ^ 2 * ‖J t₀ v‖ ^ 2 * (deriv φ t) ^ 2 +
        3 * A2 ^ 2 * ‖v‖ ^ 2 * ((t - t₀) ^ 4 * (deriv φ t) ^ 2) +
        3 * A3 ^ 2 * ‖v‖ ^ 2 * ((t - t₀) ^ 2 * (φ t) ^ 2)) := fun t ht =>
    localized_test_pointwise hMJnn hMJ1nn hMJ2nn hMΓnn hMJ hMJ1 hMJ2 hMΓ hMΓ1
      hJdiff hdJdiff hΓdiff (norm_J_deriv_sub_J_Gamma_le hJper hΓper hJcd hΓcd hsym) t₀ N v t ht
  have hξ_int_shift : ∫ t in Set.Icc (0 : ℝ) 1, ‖ξ t‖ ^ 2 =
      ∫ t in (t₀ - 1 / 2)..(t₀ + 1 / 2), ‖ξ t‖ ^ 2 := by
    rw [integral_Icc_eq_interval zero_le_one]
    rw [show t₀ + 1 / 2 = t₀ - 1 / 2 + 1 by ring]
    exact (periodic_intervalIntegral_eq (fun t => by rw [hξ_ps.2 t]) (t₀ - 1 / 2)).symm
  have hAξ_per : ∀ t, AN.asymptoticOperator J Γ ξ (t + 1) = AN.asymptoticOperator J Γ ξ t := fun t => by
    have hd_per := periodic_deriv (fun τ => hξ_ps.1.differentiable le_top τ) hξ_ps.2 t
    simp only [AN.asymptoticOperator, hJper, hΓper, hξ_ps.2, hd_per]
  have hAξ_cont : Continuous (AN.asymptoticOperator J Γ ξ) :=
    hJcd.continuous.clm_apply
      (((hξ_ps.1.of_le (by decide : (1 : WithTop ℕ∞) ≤ ⊤)).continuous_deriv le_rfl).add
        (hΓcd.continuous.clm_apply hξ_ps.1.continuous))
  have hAξ_int_shift : ∫ t in Set.Icc (0 : ℝ) 1, ‖AN.asymptoticOperator J Γ ξ t‖ ^ 2 =
      ∫ t in (t₀ - 1 / 2)..(t₀ + 1 / 2), ‖AN.asymptoticOperator J Γ ξ t‖ ^ 2 := by
    rw [integral_Icc_eq_interval zero_le_one]
    rw [show t₀ + 1 / 2 = t₀ - 1 / 2 + 1 by ring]
    exact (periodic_intervalIntegral_eq (fun t => by rw [hAξ_per t]) (t₀ - 1 / 2)).symm
  have hL2_lower : (1 / 4) * ‖v‖ ^ 2 * wallis (2 * N) ≤ ∫ t in Set.Icc (0 : ℝ) 1, ‖ξ t‖ ^ 2 := by
    rw [hξ_int_shift]
    let f1 : ℝ → ℝ := fun t => (1 / 2 * ‖v‖ ^ 2) * (φ t) ^ 2
    let f2 : ℝ → ℝ := fun t => (MΓ ^ 2 * ‖v‖ ^ 2) * ((t - t₀) ^ 2 * (φ t) ^ 2)
    have hf1i : IntervalIntegrable f1 volume (t₀ - 1 / 2) (t₀ + 1 / 2) :=
      (continuous_const.mul (hφcd.continuous.pow 2)).intervalIntegrable _ _
    have hf2i : IntervalIntegrable f2 volume (t₀ - 1 / 2) (t₀ + 1 / 2) :=
      (continuous_const.mul (((continuous_id.sub continuous_const).pow 2).mul (hφcd.continuous.pow 2))).intervalIntegrable _ _
    have hmono : ∫ t in (t₀ - 1 / 2)..(t₀ + 1 / 2), (f1 t - f2 t) ≤
        ∫ t in (t₀ - 1 / 2)..(t₀ + 1 / 2), ‖ξ t‖ ^ 2 := by
      refine intervalIntegral.integral_mono_on (by linarith) (hf1i.sub hf2i)
        ((hξ_ps.1.continuous.norm.pow 2).intervalIntegrable _ _) fun t ht => ?_
      have h1 := (hpt t (abs_le.mpr ⟨by linarith only [ht.1], by linarith only [ht.2]⟩)).1
      have hrew : (1 / 2 - MΓ ^ 2 * (t - t₀) ^ 2) * (φ t) ^ 2 * ‖v‖ ^ 2 = f1 t - f2 t := by
        simp only [f1, f2]; ring
      linarith only [h1, hrew]
    rw [intervalIntegral.integral_sub hf1i hf2i] at hmono
    have hf1_eq : ∫ t in (t₀ - 1 / 2)..(t₀ + 1 / 2), f1 t = (1 / 2 * ‖v‖ ^ 2) * wallis (2 * N) := by
      simp only [f1, intervalIntegral.integral_const_mul]
      rw [show (∫ x in (t₀ - 1 / 2)..(t₀ + 1 / 2), φ x ^ 2) = wallis (2 * N) from hI_phi]
    have hf2_le : ∫ t in (t₀ - 1 / 2)..(t₀ + 1 / 2), f2 t ≤ (1 / 4) * ‖v‖ ^ 2 * wallis (2 * N) := by
      simp only [f2, intervalIntegral.integral_const_mul]
      calc (MΓ ^ 2 * ‖v‖ ^ 2) * ∫ t in (t₀ - 1 / 2)..(t₀ + 1 / 2), (t - t₀) ^ 2 * (φ t) ^ 2
          ≤ (MΓ ^ 2 * ‖v‖ ^ 2) * (wallis (2 * N) / (16 * (N : ℝ))) :=
            mul_le_mul_of_nonneg_left hI_x2_phi (by positivity)
        _ = (MΓ ^ 2 / (16 * (N : ℝ))) * (‖v‖ ^ 2 * wallis (2 * N)) := by ring
        _ ≤ (1 / 4) * (‖v‖ ^ 2 * wallis (2 * N)) :=
            mul_le_mul_of_nonneg_right hN_Γ (mul_nonneg (sq_nonneg _) (wallis_pos (2 * N)).le)
        _ = (1 / 4) * ‖v‖ ^ 2 * wallis (2 * N) := by ring
    linarith only [hmono, hf1_eq, hf2_le]
  have hL2_upper : ∫ t in Set.Icc (0 : ℝ) 1, ‖AN.asymptoticOperator J Γ ξ t‖ ^ 2 ≤
      (6 * Real.pi ^ 2 * A1 ^ 2 * (N : ℝ) * ‖J t₀ v‖ ^ 2 + (K_err / (N : ℝ)) * ‖v‖ ^ 2) *
        wallis (2 * N) := by
    rw [hAξ_int_shift]
    have hdφ_cont : Continuous (deriv φ) :=
      (hφcd.of_le (by decide : (1 : WithTop ℕ∞) ≤ ⊤)).continuous_deriv le_rfl
    have hi1 : IntervalIntegrable (fun t => 3 * A1 ^ 2 * ‖J t₀ v‖ ^ 2 * (deriv φ t) ^ 2)
        volume (t₀ - 1 / 2) (t₀ + 1 / 2) := (continuous_const.mul (hdφ_cont.pow 2)).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun t => 3 * A2 ^ 2 * ‖v‖ ^ 2 * ((t - t₀) ^ 4 * (deriv φ t) ^ 2))
        volume (t₀ - 1 / 2) (t₀ + 1 / 2) :=
      (continuous_const.mul (((continuous_id.sub continuous_const).pow 4).mul (hdφ_cont.pow 2))).intervalIntegrable _ _
    have hi3 : IntervalIntegrable (fun t => 3 * A3 ^ 2 * ‖v‖ ^ 2 * ((t - t₀) ^ 2 * (φ t) ^ 2))
        volume (t₀ - 1 / 2) (t₀ + 1 / 2) :=
      (continuous_const.mul (((continuous_id.sub continuous_const).pow 2).mul (hφcd.continuous.pow 2))).intervalIntegrable _ _
    have hmono : ∫ t in (t₀ - 1 / 2)..(t₀ + 1 / 2), ‖AN.asymptoticOperator J Γ ξ t‖ ^ 2 ≤
        ∫ t in (t₀ - 1 / 2)..(t₀ + 1 / 2),
          (3 * A1 ^ 2 * ‖J t₀ v‖ ^ 2 * (deriv φ t) ^ 2 +
           3 * A2 ^ 2 * ‖v‖ ^ 2 * ((t - t₀) ^ 4 * (deriv φ t) ^ 2) +
           3 * A3 ^ 2 * ‖v‖ ^ 2 * ((t - t₀) ^ 2 * (φ t) ^ 2)) := by
      refine intervalIntegral.integral_mono_on (by linarith)
        ((hAξ_cont.norm.pow 2).intervalIntegrable _ _) ((hi1.add hi2).add hi3) fun t ht =>
        (hpt t (abs_le.mpr ⟨by linarith only [ht.1], by linarith only [ht.2]⟩)).2
    rw [intervalIntegral.integral_add (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul] at hmono
    have ht1 := mul_le_mul_of_nonneg_left hI_dphi (by positivity : 0 ≤ 3 * A1 ^ 2 * ‖J t₀ v‖ ^ 2)
    have ht2 := mul_le_mul_of_nonneg_left hI_x4_dphi (by positivity : 0 ≤ 3 * A2 ^ 2 * ‖v‖ ^ 2)
    have ht3 := mul_le_mul_of_nonneg_left
      (hI_x2_phi.trans (div_le_div_of_nonneg_left (wallis_pos (2 * N)).le hN_pos (by linarith only [hN_pos])))
      (by positivity : 0 ≤ 3 * A3 ^ 2 * ‖v‖ ^ 2)
    have hsum_eq : 3 * A1 ^ 2 * ‖J t₀ v‖ ^ 2 * (2 * Real.pi ^ 2 * (N : ℝ) * wallis (2 * N)) +
        3 * A2 ^ 2 * ‖v‖ ^ 2 * (Real.pi ^ 2 / (N : ℝ) * wallis (2 * N)) +
        3 * A3 ^ 2 * ‖v‖ ^ 2 * (wallis (2 * N) / (N : ℝ)) =
        (6 * Real.pi ^ 2 * A1 ^ 2 * (N : ℝ) * ‖J t₀ v‖ ^ 2 + (K_err / (N : ℝ)) * ‖v‖ ^ 2) *
          wallis (2 * N) := by
      simp only [K_err]; field_simp [hN_pos.ne']; ring
    linarith only [hmono, ht1, ht2, ht3, hsum_eq]
  have hξ_L2_pos : 0 < AN.cylinderL2Norm ξ := by
    unfold AN.cylinderL2Norm
    exact Real.sqrt_pos.mpr (lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hv_pos))
      (wallis_pos (2 * N))) hL2_lower)
  have hgap_sq : δ ^ 2 * (∫ t in Set.Icc (0 : ℝ) 1, ‖ξ t‖ ^ 2) ≤
      ∫ t in Set.Icc (0 : ℝ) 1, ‖AN.asymptoticOperator J Γ ξ t‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (mul_nonneg hgap.le (Real.sqrt_nonneg _))
      (asymptoticGap_mul_L2_le (J := J) (Γ := Γ) hξ_ps hξ_L2_pos) 2
    rw [mul_pow] at hsq
    simp only [AN.cylinderL2Norm] at hsq
    rwa [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
        Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at hsq
  have hw_pos : 0 < wallis (2 * N) := wallis_pos (2 * N)
  have hcomb : (δ ^ 2 * (1 / 4) * ‖v‖ ^ 2) * wallis (2 * N) ≤
      (6 * Real.pi ^ 2 * A1 ^ 2 * (N : ℝ) * ‖J t₀ v‖ ^ 2 + (δ ^ 2 / 8) * ‖v‖ ^ 2) * wallis (2 * N) := by
    have h1 : (δ ^ 2 * (1 / 4) * ‖v‖ ^ 2) * wallis (2 * N) ≤
        δ ^ 2 * (∫ t in Set.Icc (0 : ℝ) 1, ‖ξ t‖ ^ 2) := by
      have := mul_le_mul_of_nonneg_left hL2_lower (sq_nonneg δ); linarith only [this]
    have h2 : (K_err / (N : ℝ)) * ‖v‖ ^ 2 ≤ (δ ^ 2 / 8) * ‖v‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hN_err (sq_nonneg _)
    have h3 : (6 * Real.pi ^ 2 * A1 ^ 2 * (N : ℝ) * ‖J t₀ v‖ ^ 2 + (K_err / (N : ℝ)) * ‖v‖ ^ 2) *
          wallis (2 * N) ≤
        (6 * Real.pi ^ 2 * A1 ^ 2 * (N : ℝ) * ‖J t₀ v‖ ^ 2 + (δ ^ 2 / 8) * ‖v‖ ^ 2) * wallis (2 * N) :=
      mul_le_mul_of_nonneg_right (by linarith only [h2]) hw_pos.le
    exact (h1.trans hgap_sq).trans (hL2_upper.trans h3)
  have hcancel := le_of_mul_le_mul_right hcomb hw_pos
  have hfinal_sq : (m * ‖v‖) ^ 2 ≤ ‖J t₀ v‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div,
      div_le_iff₀ (show (0 : ℝ) < 48 * Real.pi ^ 2 * A1 ^ 2 * (N : ℝ) by positivity)]
    have hmul8 : ‖J t₀ v‖ ^ 2 * (48 * Real.pi ^ 2 * A1 ^ 2 * (N : ℝ)) =
        8 * (6 * Real.pi ^ 2 * A1 ^ 2 * (N : ℝ) * ‖J t₀ v‖ ^ 2) := by ring
    have h1 : (1 / 8) * (δ ^ 2 * ‖v‖ ^ 2) ≤ 6 * Real.pi ^ 2 * A1 ^ 2 * (N : ℝ) * ‖J t₀ v‖ ^ 2 := by
      have hlhs : δ ^ 2 * (1 / 4) * ‖v‖ ^ 2 - δ ^ 2 / 8 * ‖v‖ ^ 2 = (1 / 8) * (δ ^ 2 * ‖v‖ ^ 2) := by ring
      linarith only [hcancel, hlhs]
    rw [hmul8]
    have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 8)
    rw [← mul_assoc, show (8 : ℝ) * (1 / 8) = 1 by norm_num, one_mul] at h2
    exact h2
  have hroot := Real.sqrt_le_sqrt hfinal_sq
  rwa [Real.sqrt_sq (mul_nonneg hm_pos.le (norm_nonneg _)), Real.sqrt_sq (norm_nonneg _)] at hroot

end SymmetryConsequences

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckCylReg
