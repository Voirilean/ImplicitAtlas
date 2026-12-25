import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.Cousin.Nonlinear.Solve.Linear

/-!
# The nonlinear Cousin problem

Kodaira–Spencer, Acta Math. 100 (1958), completeness theorem: the classifying map is built degree
by degree in the base variable, and the series is shown to converge by a majorant argument.  The
base variable is written `t = ρ λ τ`, and all Taylor expansions are taken in the single variable
`λ`, with coefficients bounded holomorphic functions of `(z, τ)`.
-/

noncomputable section
open Set Metric Filter
open scoped Topology Nat NNReal ENNReal

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality

open ImplicitAtlas.Full.DM

namespace Cousin

/-! ### Majorants of compositions -/

section Comp

variable {V G : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]

/-- The terms of degree `k` of `p (v₀ + y)` which contain `y` at least `m₀` times. -/
def part (p : FormalMultilinearSeries ℂ V G) (m0 : ℕ) (y v0 : V) (k : ℕ) : G :=
  ∑ T ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun T => m0 ≤ T.card),
    p k (T.piecewise (fun _ => y) (fun _ => v0))

omit [CompleteSpace V] [CompleteSpace G] in
theorem norm_part_le (p : FormalMultilinearSeries ℂ V G) (m0 : ℕ) (y v0 : V) (k : ℕ) :
    ‖part p m0 y v0 k‖ ≤ ‖p k‖ * (‖y‖ + ‖v0‖) ^ k := by
  have h1 : ∀ T : Finset (Fin k), ‖p k (T.piecewise (fun _ => y) (fun _ => v0))‖
      ≤ ‖p k‖ * ∏ i, T.piecewise (fun _ => ‖y‖) (fun _ => ‖v0‖) i := by
    intro T
    refine ((p k).le_opNorm _).trans_eq ?_
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ T
    · simp [Finset.piecewise_eq_of_mem _ _ _ hi]
    · simp [Finset.piecewise_eq_of_not_mem _ _ _ hi]
  have h2 : (‖y‖ + ‖v0‖) ^ k
      = ∑ T : Finset (Fin k), ∏ i, T.piecewise (fun _ => ‖y‖) (fun _ => ‖v0‖) i := by
    have h3 := Finset.prod_add (fun _ : Fin k => ‖y‖) (fun _ => ‖v0‖) Finset.univ
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.powerset_univ] at h3
    rw [h3]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.prod_piecewise, Finset.univ_inter]
  unfold part
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun T _ => h1 T).trans ?_)
  rw [h2, Finset.mul_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun T _ _ =>
    mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun i _ => by
      by_cases hi : i ∈ T
      · simp [Finset.piecewise_eq_of_mem _ _ _ hi]
      · simp [Finset.piecewise_eq_of_not_mem _ _ _ hi])

theorem maj_series {P : Type*} {S : Set P} (m0 : ℕ) {K r B : ℝ} (hr : 0 < r) (hK : 0 ≤ K)
    (p : P → FormalMultilinearSeries ℂ V G) (R : P → ℝ) (v0 : P → V) (y : P → ℂ → V) (b : ℕ → ℝ)
    (hR : ∀ q ∈ S, r ≤ R q) (hp : ∀ q ∈ S, ∀ k, ‖p q k‖ ≤ K / R q ^ k)
    (hv : ∀ q ∈ S, ‖v0 q‖ ≤ R q / 4) (hy : Maj S y b)
    (hyd : ∀ q ∈ S, DifferentiableOn ℂ (y q) (ball 0 1))
    (hyb : ∀ q ∈ S, ∀ l ∈ ball (0 : ℂ) 1, ‖y q l‖ ≤ r / 4)
    (hb : ∀ N, ∑ n ∈ Finset.range N, b n ≤ B) (hb0 : ∀ n, 0 ≤ b n) (hB : B ≤ r / 4) :
    ∃ β : ℕ → ℝ, (∀ n, 0 ≤ β n) ∧ (∀ N, ∑ n ∈ Finset.range N, β n ≤ 2 * K * (4 * B / r) ^ m0) ∧
      Maj S (fun q l => ∑' k, part (p q) m0 (y q l) (v0 q) k) β := by
  classical
  have hB0 : 0 ≤ B := by simpa using hb 0
  obtain ⟨γ, hγ⟩ : ∃ γ : (k : ℕ) → Finset (Fin k) → Fin k → ℕ → ℝ, γ = fun k T l =>
      if l ∈ T then fun n => b n / r else fun n => if n = 0 then 1 / 4 else 0 := ⟨_, rfl⟩
  have hγ0 : ∀ k T l n, 0 ≤ γ k T l n := by
    intro k T l n
    rw [hγ]; dsimp only
    split_ifs
    · exact div_nonneg (hb0 _) hr.le
    · dsimp only; split_ifs <;> norm_num
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℕ → ℝ, β = fun k n =>
      ∑ T ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun T => m0 ≤ T.card),
        K * mconv k (γ k T) n := ⟨_, rfl⟩
  have hβ0 : ∀ k n, 0 ≤ β k n := fun k n => by
    rw [hβ]
    exact Finset.sum_nonneg fun T _ => mul_nonneg hK (mconv_nonneg _ _ (hγ0 k T) _)
  have hq1 : 4 * B / r ≤ 1 := by rw [div_le_one hr]; linarith
  have hq0 : 0 ≤ 4 * B / r := div_nonneg (by positivity) hr.le
  have hβs : ∀ k N, ∑ n ∈ Finset.range N, β k n ≤ K * (4 * B / r) ^ m0 * (1 / 2) ^ k := by
    intro k N
    have h1 : ∀ T ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun T => m0 ≤ T.card),
        ∑ n ∈ Finset.range N, K * mconv k (γ k T) n ≤ K * ((4 * B / r) ^ m0 * (1 / 4) ^ k) := by
      intro T hT
      have hT' : m0 ≤ T.card := (Finset.mem_filter.1 hT).2
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ((sum_mconv_le N k _ (hγ0 k T)).trans ?_) hK
      have h2 : ∀ l, ∑ n ∈ Finset.range N, γ k T l n
          ≤ T.piecewise (fun _ => B / r) (fun _ => 1 / 4) l := by
        intro l
        rw [hγ]; dsimp only
        by_cases hl : l ∈ T
        · rw [if_pos hl, Finset.piecewise_eq_of_mem _ _ _ hl, ← Finset.sum_div]
          exact div_le_div_of_nonneg_right (hb N) hr.le
        · rw [if_neg hl, Finset.piecewise_eq_of_not_mem _ _ _ hl, Finset.sum_ite_eq']
          split_ifs <;> norm_num
      refine (Finset.prod_le_prod (fun l _ => Finset.sum_nonneg fun n _ => hγ0 k T l n)
        fun l _ => h2 l).trans ?_
      rw [Finset.prod_piecewise, Finset.univ_inter, Finset.prod_const, Finset.prod_const,
        Finset.card_univ_diff, Fintype.card_fin]
      have hTk : T.card ≤ k := by simpa using T.card_le_univ
      have e : B / r = (1 / 4) * (4 * B / r) := by ring
      rw [e, mul_pow, mul_right_comm, ← pow_add, Nat.add_sub_cancel' hTk, mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq0 hq1 hT')
        (pow_nonneg (by norm_num) _)
    rw [hβ]
    dsimp only
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum h1).trans ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
      mul_nonneg hK (mul_nonneg (pow_nonneg hq0 _) (pow_nonneg (by norm_num) _))).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
    have e : ((2 : ℝ)) ^ k * (1 / 4) ^ k = (1 / 2) ^ k := by rw [← mul_pow]; norm_num
    rw [← e]; push_cast; ring
  have hg : Summable fun k : ℕ => K * (4 * B / r) ^ m0 * (1 / 2 : ℝ) ^ k :=
    summable_geometric_two.mul_left _
  have hβk : ∀ k n, β k n ≤ K * (4 * B / r) ^ m0 * (1 / 2) ^ k := fun k n =>
    (Finset.single_le_sum (fun i _ => hβ0 k i) (Finset.self_mem_range_succ n)).trans (hβs k _)
  have hβsum : ∀ n, Summable fun k => β k n := fun n =>
    Summable.of_nonneg_of_le (fun k => hβ0 k n) (fun k => hβk k n) hg
  refine ⟨fun n => ∑' k, β k n, fun n => tsum_nonneg fun k => hβ0 k n, fun N => ?_, ?_⟩
  · rw [← tsum_sum fun n _ => hβsum n]
    refine (tsum_le_tsum (fun k => hβs k N) (summable_sum fun n _ => hβsum n) hg).trans_eq ?_
    rw [tsum_mul_left, tsum_geometric_two]; ring
  have hmaj : ∀ k, Maj S (fun q l => part (p q) m0 (y q l) (v0 q) k) (β k) := by
    intro k q hq
    have hRq : 0 < R q := hr.trans_le (hR q hq)
    have hone : Maj ({q} : Set P) (fun q' l => part (p q) m0 (y q' l) (v0 q') k) (β k) := by
      rw [hβ]
      unfold part
      refine Maj.sum _ (β := fun T n => K * mconv k (γ k T) n) fun T _ => ?_
      have hslot : ∀ l : Fin k, Maj ({q} : Set P)
          (fun q' t => T.piecewise (fun _ => y q' t) (fun _ => v0 q') l)
          (fun n => R q * γ k T l n) := by
        intro l
        by_cases hl : l ∈ T
        · have e : (fun q' t => T.piecewise (fun _ => y q' t) (fun _ => v0 q') l) = y := by
            funext q' t; exact Finset.piecewise_eq_of_mem _ _ _ hl
          rw [e]
          intro q' hq'
          have hq'' : q' = q := hq'
          refine ⟨(hy q' (hq'' ▸ hq)).1, fun n => ((hy q' (hq'' ▸ hq)).2 n).trans ?_⟩
          rw [hγ]; dsimp only; rw [if_pos hl]
          rw [← mul_div_assoc, le_div_iff₀ hr, mul_comm]
          exact mul_le_mul_of_nonneg_right (hR q hq) (hb0 n)
        · have e : (fun q' t => T.piecewise (fun _ => y q' t) (fun _ => v0 q') l)
              = fun q' _ => v0 q' := by
            funext q' t; exact Finset.piecewise_eq_of_not_mem _ _ _ hl
          rw [e]
          refine (Maj.const (S := ({q} : Set P)) v0 (c := R q / 4) (fun q' hq' => ?_)).mono
            fun n => le_of_eq ?_
          · have hq'' : q' = q := hq'
            rw [hq'']; exact hv q hq
          · rw [hγ]; dsimp only; rw [if_neg hl]
            split_ifs <;> ring
      refine (Maj.multi k (p q k) _ _ hslot).mono fun n => ?_
      rw [mconv_smul, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (mconv_nonneg _ _ (hγ0 k T) _)
      have h1 := hp q hq k
      rwa [le_div_iff₀ (pow_pos hRq _)] at h1
    exact hone q rfl
  refine Maj.tsum hmaj hβ0 hβsum fun q hq => ?_
  refine ⟨1, one_pos, fun k => K * (1 / 2) ^ k, summable_geometric_two.mul_left _,
    fun k => ?_, fun k l hl => ?_⟩
  · intro l hl
    unfold part
    refine (DifferentiableAt.sum fun T _ => ?_).differentiableWithinAt
    have h1 : DifferentiableAt ℂ (fun l => T.piecewise (fun _ => y q l) (fun _ => v0 q)) l := by
      refine differentiableAt_pi.2 fun i => ?_
      by_cases hi : i ∈ T
      · simp only [Finset.piecewise_eq_of_mem _ _ _ hi]
        exact (hyd q hq).differentiableAt (isOpen_ball.mem_nhds hl)
      · simp only [Finset.piecewise_eq_of_not_mem _ _ _ hi]
        exact differentiableAt_const _
    exact ((p q k).hasFDerivAt _).differentiableAt.comp l h1
  · have hRq : 0 < R q := hr.trans_le (hR q hq)
    refine (norm_part_le _ _ _ _ _).trans ?_
    have h1 : ‖y q l‖ + ‖v0 q‖ ≤ R q / 2 := by
      have := (hyb q hq l hl).trans (div_le_div_of_nonneg_right (hR q hq) (by norm_num))
      linarith [hv q hq]
    refine (mul_le_mul (hp q hq k) (pow_le_pow_left₀ (by positivity) h1 k)
      (by positivity) (div_nonneg hK (pow_nonneg hRq.le _))).trans_eq ?_
    have hRk : R q ^ k ≠ 0 := pow_ne_zero _ hRq.ne'
    have e : (R q / 2) ^ k = R q ^ k * (1 / 2) ^ k := by rw [← mul_pow]; ring_nf
    rw [e]; field_simp

theorem part_one {f : V → G} {p : FormalMultilinearSeries ℂ V G} {x0 v0 y : V} {R : ℝ} (hR : 0 < R)
    (hf : HasFPowerSeriesOnBall f p x0 (ENNReal.ofReal R)) (hv : ‖v0‖ ≤ R / 4)
    (hy : ‖y‖ ≤ R / 4) : ∑' k, part p 1 y v0 k = f (x0 + v0 + y) - f (x0 + v0) := by
  classical
  have mem : ∀ w : V, ‖w‖ < R → w ∈ EMetric.ball (0 : V) (ENNReal.ofReal R) := by
    intro w hw
    rw [EMetric.mem_ball, edist_zero_right, ← ofReal_norm_eq_coe_nnnorm]
    exact (ENNReal.ofReal_lt_ofReal_iff hR).2 hw
  have h1 := hf.hasSum (mem (v0 + y) ((norm_add_le _ _).trans_lt (by linarith)))
  have h2 := hf.hasSum (mem v0 (by linarith))
  have e : ∀ k, part p 1 y v0 k = p k (fun _ => v0 + y) - p k (fun _ => v0) := by
    intro k
    have h3 := (p k).toMultilinearMap.map_add_univ (fun _ => y) (fun _ => v0)
    have h4 : ((fun _ : Fin k => y) + fun _ => v0) = fun _ => v0 + y := by
      funext i; exact add_comm _ _
    rw [h4] at h3
    have h5 := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset (Fin k)))
      (fun T => 1 ≤ T.card) (fun T => p k (T.piecewise (fun _ => y) (fun _ => v0)))
    have h6 : (Finset.univ : Finset (Finset (Fin k))).filter (fun T => ¬ 1 ≤ T.card) = {∅} := by
      ext T
      simp [Nat.lt_one_iff, Finset.card_eq_zero]
    rw [h6, Finset.sum_singleton, Finset.piecewise_empty] at h5
    change p k (fun _ => v0 + y) = _ at h3
    rw [h3]
    exact eq_sub_of_add_eq h5
  rw [tsum_congr e, (h1.sub h2).tsum_eq, add_assoc]

theorem part_two {f : V → G} {p : FormalMultilinearSeries ℂ V G} {x0 v0 y : V} {R K : ℝ}
    (hR : 0 < R) (hf : HasFPowerSeriesOnBall f p x0 (ENNReal.ofReal R))
    (hp : ∀ k, ‖p k‖ ≤ K / R ^ k) (hK : 0 ≤ K) (hv : ‖v0‖ ≤ R / 4) (hy : ‖y‖ ≤ R / 4) :
    ∑' k, part p 2 y v0 k = f (x0 + v0 + y) - f (x0 + v0) - fderiv ℂ f (x0 + v0) y := by
  classical
  have mem : ∀ w : V, ‖w‖ < R → w ∈ EMetric.ball (0 : V) (ENNReal.ofReal R) := by
    intro w hw
    rw [EMetric.mem_ball, edist_zero_right, ← ofReal_norm_eq_coe_nnnorm]
    exact (ENNReal.ofReal_lt_ofReal_iff hR).2 hw
  have h1 := hf.hasSum (mem (v0 + y) ((norm_add_le _ _).trans_lt (by linarith)))
  have h2 := hf.hasSum (mem v0 (by linarith))
  have hline : ∀ μ ∈ ball (0 : ℂ) 1, ‖v0 + μ • y‖ ≤ R / 2 := by
    intro μ hμ
    have h3 : ‖μ • y‖ ≤ R / 4 := by
      rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (mem_ball_zero_iff.1 hμ).le).trans hy
    exact (norm_add_le _ _).trans (by linarith)
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℂ → G, F = fun k μ => p k (fun _ => v0 + μ • y) := ⟨_, rfl⟩
  have hFder : ∀ k, HasDerivAt (F k)
      (∑ i, p k (Function.update (fun _ => v0) i y)) 0 := by
    intro k
    have h3 : HasDerivAt (fun μ : ℂ => (fun _ : Fin k => v0 + μ • y)) (fun _ => y) 0 := by
      refine hasDerivAt_pi.2 fun _ => ?_
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const y).const_add v0
    have h4 := (p k).hasFDerivAt (fun _ : Fin k => v0 + (0 : ℂ) • y)
    have h5 := h4.comp_hasDerivAt (0 : ℂ) h3
    rw [hF]
    simp only [zero_smul, add_zero, ContinuousMultilinearMap.linearDeriv_apply] at h5
    exact h5
  have hFd : ∀ k, DifferentiableOn ℂ (F k) (ball 0 1) := by
    intro k μ _
    rw [hF]
    have h3 : DifferentiableAt ℂ (fun μ : ℂ => (fun _ : Fin k => v0 + μ • y)) μ :=
      differentiableAt_pi.2 fun _ => (differentiableAt_const _).add
        (differentiableAt_id.smul_const _)
    exact (((p k).hasFDerivAt _).differentiableAt.comp μ h3).differentiableWithinAt
  have hFb : ∀ k, ∀ μ ∈ ball (0 : ℂ) 1, ‖F k μ‖ ≤ K * (1 / 2) ^ k := by
    intro k μ hμ
    rw [hF]
    refine ((p k).le_opNorm _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    refine (mul_le_mul (hp k) (pow_le_pow_left₀ (norm_nonneg _) (hline μ hμ) k)
      (pow_nonneg (norm_nonneg _) _) (div_nonneg hK (pow_nonneg hR.le _))).trans_eq ?_
    have hRk : R ^ k ≠ 0 := pow_ne_zero _ hR.ne'
    rw [div_pow, div_pow, one_pow]; field_simp
  have h6 := Complex.hasSum_deriv_of_summable_norm (summable_geometric_two.mul_left K) hFd
    isOpen_ball hFb (mem_ball_self one_pos)
  have h7 : HasDerivAt (fun μ => ∑' k, F k μ) (fderiv ℂ f (x0 + v0) y) 0 := by
    have hd : DifferentiableAt ℂ f (x0 + v0) := by
      have h8 : x0 + v0 ∈ EMetric.ball x0 (ENNReal.ofReal R) := by
        rw [EMetric.mem_ball, edist_eq_coe_nnnorm_sub, add_sub_cancel_left,
          ← ofReal_norm_eq_coe_nnnorm]
        exact (ENNReal.ofReal_lt_ofReal_iff hR).2 (by linarith)
      exact (hf.analyticAt_of_mem h8).differentiableAt
    have h9 : HasDerivAt (fun μ : ℂ => x0 + v0 + μ • y) y 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const y).const_add (x0 + v0)
    have h10 : HasFDerivAt f (fderiv ℂ f (x0 + v0)) (x0 + v0 + (0 : ℂ) • y) := by
      rw [zero_smul, add_zero]; exact hd.hasFDerivAt
    refine (h10.comp_hasDerivAt (0 : ℂ) h9).congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with μ hμ
    have h11 := hf.hasSum (mem (v0 + μ • y) ((hline μ hμ).trans_lt (by linarith)))
    rw [hF]
    exact h11.tsum_eq.trans (by simp [add_assoc])
  rw [h7.deriv] at h6
  have h12 : HasSum (fun k => ∑ i, p k (Function.update (fun _ => v0) i y))
      (fderiv ℂ f (x0 + v0) y) := h6.congr_fun fun k => (hFder k).deriv.symm
  have e : ∀ k, part p 2 y v0 k = p k (fun _ => v0 + y) - p k (fun _ => v0)
      - ∑ i, p k (Function.update (fun _ => v0) i y) := by
    intro k
    have h3 := (p k).toMultilinearMap.map_add_univ (fun _ => y) (fun _ => v0)
    have h4 : ((fun _ : Fin k => y) + fun _ => v0) = fun _ => v0 + y := by
      funext i; exact add_comm _ _
    rw [h4] at h3
    have h5 := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset (Fin k)))
      (fun T => 2 ≤ T.card) (fun T => p k (T.piecewise (fun _ => y) (fun _ => v0)))
    have h6' : (Finset.univ : Finset (Finset (Fin k))).filter (fun T => ¬ 2 ≤ T.card)
        = insert ∅ (Finset.univ.image fun i => {i}) := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image]
      constructor
      · intro h
        rcases Nat.lt_or_ge T.card 1 with h0 | h0
        · exact Or.inl (Finset.card_eq_zero.1 (by omega))
        · obtain ⟨i, hi⟩ := Finset.card_eq_one.1 (show T.card = 1 by omega)
          exact Or.inr ⟨i, hi.symm⟩
      · rintro (rfl | ⟨i, rfl⟩) <;> simp
    have h7' : ∑ T ∈ insert ∅ (Finset.univ.image fun i : Fin k => ({i} : Finset (Fin k))),
        p k (T.piecewise (fun _ => y) (fun _ => v0))
        = p k (fun _ => v0) + ∑ i, p k (Function.update (fun _ => v0) i y) := by
      rw [Finset.sum_insert (by simp), Finset.piecewise_empty,
        Finset.sum_image (fun a _ b _ h => Finset.singleton_injective h)]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.piecewise_singleton]
    rw [h6', h7'] at h5
    change p k (fun _ => v0 + y) = _ at h3
    rw [h3, sub_sub]
    exact eq_sub_of_add_eq h5
  rw [tsum_congr e, ((h1.sub h2).sub h12).tsum_eq, add_assoc]

end Comp

/-! ### Elementary Taylor facts -/

section Taylor

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

theorem cf_pow_smul (k n : ℕ) (c : F) :
    cf n (fun l : ℂ => l ^ k • c) = if n = k then c else 0 := by
  have h1 : AnalyticAt ℂ (fun l : ℂ => l ^ k) 0 := analyticAt_id.pow k
  have h2 := cf_clm ((ContinuousLinearMap.id ℂ ℂ).smulRight c) h1 n
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply] at h2
  rw [h2]
  have h3 : cf n (fun l : ℂ => l ^ k) = if n = k then 1 else 0 := by
    rw [cf, iteratedDeriv_eq_iterate, iter_deriv_pow]
    split_ifs with h
    · subst h
      have h4 : ∏ i ∈ Finset.range n, ((n : ℂ) - i) = (n ! : ℂ) := by
        rw [← Finset.prod_range_reflect, ← Finset.prod_range_add_one_eq_factorial, Nat.cast_prod]
        refine Finset.prod_congr rfl fun i hi => ?_
        have hi' := Finset.mem_range.1 hi
        rw [← Nat.cast_sub (by omega)]
        congr 1; omega
      rw [h4, Nat.sub_self, pow_zero, mul_one, smul_eq_mul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n))]
    · rcases Nat.lt_or_ge n k with hnk | hnk
      · rw [zero_pow (by omega), mul_zero, smul_zero]
      · have : ∏ i ∈ Finset.range n, ((k : ℂ) - i) = 0 :=
          Finset.prod_eq_zero (Finset.mem_range.2 (show k < n by omega)) (sub_self _)
        rw [this, zero_mul, smul_zero]
  rw [h3]
  split_ifs <;> simp

theorem maj_pow_smul {P : Type*} {S : Set P} (M : ℕ) (c : ℕ → P → F) (η : ℕ → ℝ)
    (h : ∀ k < M, ∀ q ∈ S, ‖c k q‖ ≤ η k) :
    Maj S (fun q (l : ℂ) => ∑ k ∈ Finset.range M, l ^ k • c k q)
      (fun n => if n < M then η n else 0) := by
  intro q _hq
  have ha : ∀ k ∈ Finset.range M, AnalyticAt ℂ (fun l : ℂ => l ^ k • c k q) 0 := fun k _ =>
    (analyticAt_id.pow k).smul analyticAt_const
  refine ⟨(cf_sum _ ha 0).1, fun n => ?_⟩
  rw [(cf_sum _ ha n).2]
  simp only [cf_pow_smul, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hn
  · exact h n hn q _hq
  · simp

theorem maj_shift {P : Type*} {S : Set P} {Φ : P → ℂ → F} {β : ℕ → ℝ} (h : Maj S Φ β) (k : ℕ) :
    Maj S (fun q l => l ^ k • Φ q l) (fun n => if k ≤ n then β (n - k) else 0) := by
  have hmul : Maj S (fun (_ : P) (l : ℂ) => l ^ k • ContinuousLinearMap.id ℂ F)
      (fun n => if n = k then 1 else 0) := by
    intro q _
    refine ⟨(analyticAt_id.pow k).smul analyticAt_const, fun n => ?_⟩
    rw [cf_pow_smul]
    dsimp only
    split_ifs
    · exact ContinuousLinearMap.norm_id_le
    · simp
  refine (hmul.apply h).mono fun n => le_of_eq ?_
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => if i = k then β j else 0), Finset.sum_ite_eq']
  simp only [Finset.mem_range, Nat.lt_succ_iff]

omit [CompleteSpace F] in
theorem sum_shift_le {β : ℕ → ℝ} (h : ∀ n, 0 ≤ β n) (k N : ℕ) :
    ∑ n ∈ Finset.range N, (if k ≤ n then β (n - k) else 0) ≤ ∑ n ∈ Finset.range N, β n := by
  have h1 : ∑ n ∈ Finset.range N, (if k ≤ n then β (n - k) else 0)
      ≤ ∑ n ∈ Finset.range (k + N), (if k ≤ n then β (n - k) else 0) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun n _ _ => by
      split_ifs <;> simp [h]
  refine h1.trans_eq ?_
  rw [Finset.sum_range_add, Finset.sum_eq_zero (fun n hn => if_neg (by
    have := Finset.mem_range.1 hn; omega)), zero_add]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [if_pos (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

/-- Coefficients of a small holomorphic function on a large disc. -/
theorem maj_small {f : ℂ → ℂ} {R M : ℝ} (hR : 0 < R) (hf : DifferentiableOn ℂ f (ball 0 R))
    (hM : ∀ l ∈ ball (0 : ℂ) R, ‖f l‖ ≤ M) (h0 : f 0 = 0) (n : ℕ) :
    ‖cf n f‖ ≤ if n = 0 then 0 else M * (2 / R) ^ n := by
  split_ifs with hn
  · subst hn; simp [cf_zero, h0]
  have hsub : closedBall (0 : ℂ) (R / 2) ⊆ ball 0 R := closedBall_subset_ball (by linarith)
  have h1 := norm_cf_le (half_pos hR) (C := M) (fn := f) (by
    refine DifferentiableOn.diffContOnCl (hf.mono ?_)
    rw [closure_ball (0 : ℂ) (half_pos hR).ne']; exact hsub)
    (fun z hz => hM z (hsub (sphere_subset_closedBall hz))) n
  refine h1.trans_eq ?_
  rw [div_pow, div_pow, div_div_eq_mul_div, mul_div_assoc]

theorem isBigO_of_cf {f : ℂ → F} {R C : ℝ} {n : ℕ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball 0 R)) (hC : ∀ z ∈ ball (0 : ℂ) R, ‖f z‖ ≤ C)
    (h0 : ∀ k < n, cf k f = 0) :
    ∀ᶠ l in 𝓝 (0 : ℂ), ‖f l‖ ≤ 2 * C * (2 / R) ^ n * ‖l‖ ^ n := by
  filter_upwards [closedBall_mem_nhds (0 : ℂ) (show (0 : ℝ) < R / 4 by positivity)] with l hl
  refine (norm_le_of_cf_eq_zero hR hf hC h0 (mem_closedBall_zero_iff.1 hl)).trans_eq ?_
  rw [mul_assoc (2 * C), ← mul_pow]
  congr 2; ring

end Taylor

/-! ### The data used by the recursion -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {m : ℕ}
  (D : CousinDatum E m)

/-- Uniform power series expansions of the transition functions. -/
def Exp (K r : ℝ) : Prop :=
  ∀ i j, ∀ z ∈ Kc D i j, ∃ (x0 : ℂ × E) (p : FormalMultilinearSeries ℂ (ℂ × E) ℂ) (R : ℝ),
    r ≤ R ∧ HasFPowerSeriesOnBall (Gm D i j) p x0 (ENNReal.ofReal R) ∧
      (∀ k, ‖p k‖ ≤ K / R ^ k) ∧ ‖((z, 0) : ℂ × E) - x0‖ ≤ R / 4

theorem exists_exp : ∃ K r : ℝ, 0 ≤ K ∧ 0 < r ∧ Exp D K r := by
  have h : ∀ q : Fin m × Fin m, ∃ K r : ℝ, 0 ≤ K ∧ 0 < r ∧ ∀ z ∈ Kc D q.1 q.2,
      ∃ (x0 : ℂ × E) (p : FormalMultilinearSeries ℂ (ℂ × E) ℂ) (R : ℝ), r ≤ R ∧
        HasFPowerSeriesOnBall (Gm D q.1 q.2) p x0 (ENNReal.ofReal R) ∧
          (∀ k, ‖p k‖ ≤ K / R ^ k) ∧ ‖((z, 0) : ℂ × E) - x0‖ ≤ R / 4 := by
    intro ⟨i, j⟩
    refine (isCompact_Kc D i j).induction_on (p := fun s => ∃ K r : ℝ, 0 ≤ K ∧ 0 < r ∧ ∀ z ∈ s,
      ∃ (x0 : ℂ × E) (p : FormalMultilinearSeries ℂ (ℂ × E) ℂ) (R : ℝ), r ≤ R ∧
        HasFPowerSeriesOnBall (Gm D i j) p x0 (ENNReal.ofReal R) ∧
          (∀ k, ‖p k‖ ≤ K / R ^ k) ∧ ‖((z, 0) : ℂ × E) - x0‖ ≤ R / 4)
      ⟨0, 1, le_rfl, one_pos, fun z hz => hz.elim⟩ ?_ ?_ ?_
    · rintro s t hst ⟨K, r, hK, hr, h⟩
      exact ⟨K, r, hK, hr, fun z hz => h z (hst hz)⟩
    · rintro s t ⟨K1, r1, hK1, hr1, h1⟩ ⟨K2, r2, hK2, hr2, h2⟩
      refine ⟨max K1 K2, min r1 r2, hK1.trans (le_max_left _ _), lt_min hr1 hr2, fun z hz => ?_⟩
      rcases hz with hz | hz
      · obtain ⟨x0, p, R, hR, hf, hp, hx⟩ := h1 z hz
        have hR0 : 0 < R := hr1.trans_le hR
        exact ⟨x0, p, R, (min_le_left _ _).trans hR, hf, fun k => (hp k).trans
          (div_le_div_of_nonneg_right (le_max_left _ _) (pow_nonneg hR0.le _)), hx⟩
      · obtain ⟨x0, p, R, hR, hf, hp, hx⟩ := h2 z hz
        have hR0 : 0 < R := hr2.trans_le hR
        exact ⟨x0, p, R, (min_le_right _ _).trans hR, hf, fun k => (hp k).trans
          (div_le_div_of_nonneg_right (le_max_right _ _) (pow_nonneg hR0.le _)), hx⟩
    · intro z0 hz0
      obtain ⟨p, ρ, hf⟩ := G_analytic D i j hz0.2.1
      obtain ⟨R', hR'0, hR'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hf.r_pos
      have hR'pos : (0 : ℝ) < R' := by exact_mod_cast hR'0
      obtain ⟨C, hC, hb⟩ := p.norm_mul_pow_le_of_lt_radius (r := R') (hR'.trans_le hf.r_le)
      have hof : ENNReal.ofReal (R' : ℝ) = (R' : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
      refine ⟨ball z0 ((R' : ℝ) / 4), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (by positivity)),
        C, R', hC.le, hR'pos, fun z hz => ⟨(z0, 0), p, R', le_rfl, ?_, fun k => ?_, ?_⟩⟩
      · rw [hof]; exact hf.mono hR'0 hR'.le
      · rw [le_div_iff₀ (pow_pos hR'pos _)]; exact hb k
      · rw [Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
        exact (mem_ball_iff_norm.1 hz).le
  choose K r hK hr h using h
  obtain ⟨r0, hr0, hr0'⟩ : ∃ r0 : ℝ, 0 < r0 ∧ ∀ q, r0 ≤ r q := by
    have : ∀ s : Finset (Fin m × Fin m), ∃ r0 : ℝ, 0 < r0 ∧ ∀ q ∈ s, r0 ≤ r q := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨1, one_pos, fun q hq => absurd hq (Finset.not_mem_empty q)⟩
      | @insert a s _ ih =>
        obtain ⟨r1, h1, h2⟩ := ih
        refine ⟨min r1 (r a), lt_min h1 (hr a), fun q hq => ?_⟩
        rcases Finset.mem_insert.1 hq with rfl | hq
        · exact min_le_right _ _
        · exact (min_le_left _ _).trans (h2 q hq)
    obtain ⟨r0, h1, h2⟩ := this Finset.univ
    exact ⟨r0, h1, fun q => h2 q (Finset.mem_univ q)⟩
  refine ⟨∑ q, K q, r0, Finset.sum_nonneg fun q _ => hK q, hr0, fun i j z hz => ?_⟩
  obtain ⟨x0, p, R, hR, hf, hp, hx⟩ := h (i, j) z hz
  have hR0 : 0 < R := (hr (i, j)).trans_le hR
  exact ⟨x0, p, R, (hr0' (i, j)).trans hR, hf, fun k => (hp k).trans
    (div_le_div_of_nonneg_right (Finset.single_le_sum (fun q _ => hK q) (Finset.mem_univ (i, j)))
      (pow_nonneg hR0.le _)), hx⟩

/-- Uniform bounds for the second family. -/
def Bd2 (s0 M : ℝ) : Prop :=
  ∀ i j, ∀ z ∈ Kc D i j, ∀ s : E, ‖s‖ ≤ s0 →
    AnalyticAt ℂ (Gm' D i j) (z, s) ∧ ‖Gm' D i j (z, s)‖ ≤ M

theorem exists_bd2 : ∃ s0 M : ℝ, 0 < s0 ∧ 0 ≤ M ∧ Bd2 D s0 M := by
  have h : ∀ q : Fin m × Fin m, ∃ s0 M : ℝ, 0 < s0 ∧ ∀ z ∈ Kc D q.1 q.2, ∀ s : E, ‖s‖ ≤ s0 →
      AnalyticAt ℂ (Gm' D q.1 q.2) (z, s) ∧ ‖Gm' D q.1 q.2 (z, s)‖ ≤ M := by
    intro ⟨i, j⟩
    have hK : IsCompact ((fun z : ℂ => (z, (0 : E))) '' Kc D i j) :=
      (isCompact_Kc D i j).image (continuous_id.prod_mk continuous_const)
    have hsub : (fun z : ℂ => (z, (0 : E))) '' Kc D i j
        ⊆ {x : ℂ × E | AnalyticAt ℂ (Gm' D i j) x} := by
      rintro _ ⟨z, hz, rfl⟩
      exact G'_analytic D i j hz.2.1
    obtain ⟨δ, hδ, hth⟩ := hK.exists_cthickening_subset_open (isOpen_analyticAt ℂ _) hsub
    obtain ⟨M, hM⟩ := (hK.cthickening (r := δ)).exists_bound_of_continuousOn
      (f := Gm' D i j) fun x hx => (hth hx).continuousAt.continuousWithinAt
    refine ⟨δ, M, hδ, fun z hz s hs => ?_⟩
    have hmem : ((z, s) : ℂ × E) ∈ cthickening δ ((fun z : ℂ => (z, (0 : E))) '' Kc D i j) := by
      refine mem_cthickening_of_dist_le _ ((z, 0) : ℂ × E) δ _ (mem_image_of_mem _ hz) ?_
      rw [dist_eq_norm, Prod.mk_sub_mk, sub_self, sub_zero, Prod.norm_mk, norm_zero,
        max_eq_right (norm_nonneg _)]
      exact hs
    exact ⟨hth hmem, hM _ hmem⟩
  choose s0 M hs0 h using h
  obtain ⟨t, ht, ht'⟩ : ∃ t : ℝ, 0 < t ∧ ∀ q, t ≤ s0 q := by
    have : ∀ s : Finset (Fin m × Fin m), ∃ t : ℝ, 0 < t ∧ ∀ q ∈ s, t ≤ s0 q := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨1, one_pos, fun q hq => absurd hq (Finset.not_mem_empty q)⟩
      | @insert a s _ ih =>
        obtain ⟨r1, h1, h2⟩ := ih
        refine ⟨min r1 (s0 a), lt_min h1 (hs0 a), fun q hq => ?_⟩
        rcases Finset.mem_insert.1 hq with rfl | hq
        · exact min_le_right _ _
        · exact (min_le_left _ _).trans (h2 q hq)
    obtain ⟨r0, h1, h2⟩ := this Finset.univ
    exact ⟨r0, h1, fun q => h2 q (Finset.mem_univ q)⟩
  refine ⟨t, ∑ q, |M q|, ht, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun i j z hz s hs => ?_⟩
  obtain ⟨h1, h2⟩ := h (i, j) z hz s (hs.trans (ht' (i, j)))
  exact ⟨h1, h2.trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun q => |M q|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ (i, j))))⟩

/-! ### The recursion -/

/-- One homogeneous term: the fibre corrections and the classifying map. -/
abbrev Term (E : Type) (m : ℕ) := (Fin m → ℂ → E → ℂ) × (E → E)

def Ph (x : ℕ → Term E m) (n : ℕ) (i : Fin m) (z : ℂ) (τ : E) (l : ℂ) : ℂ :=
  ∑ k ∈ Finset.range n, l ^ k • (x k).1 i z τ

def Qf (x : ℕ → Term E m) (n : ℕ) (τ : E) (l : ℂ) : E :=
  ∑ k ∈ Finset.range n, l ^ k • (x k).2 τ

def gp (ρ : ℝ) (i j : Fin m) (z : ℂ) (τ : E) (l : ℂ) : ℂ := D.g' i j z (((ρ : ℂ) * l) • τ)

/-- The error of the approximate solution of order `n`. -/
def res (ρ : ℝ) (x : ℕ → Term E m) (n : ℕ) (i j : Fin m) (z : ℂ) (τ : E) (l : ℂ) : ℂ :=
  Gm D i j (z + Ph x n i z τ l, Qf x n τ l) - gp D ρ i j z τ l -
    Ph x n j (gp D ρ i j z τ l) τ l

/-- The normalised obstruction. -/
def th (ρ : ℝ) (x : ℕ → Term E m) (n : ℕ) (i j : Fin m) (z : ℂ) (τ : E) : ℂ :=
  cf n (res D ρ x n i j z τ) / da D i j z

def Good (θ : Fin m → Fin m → ℂ → E → ℂ) (q : (E → E) × (Fin m → ℂ → E → ℂ)) : Prop :=
  (∀ τ ∈ ball (0 : E) 1, IsSol D (fun i j z => θ i j z τ) (q.1 τ) (fun i z => q.2 i z τ)) ∧
    DifferentiableOn ℂ q.1 (ball 0 1) ∧
    ∀ i, DifferentiableOn ℂ (fun p : ℂ × E => q.2 i p.1 p.2) (Vd ×ˢ ball 0 1)

open Classical in
def solve (θ : Fin m → Fin m → ℂ → E → ℂ) : Term E m :=
  if H : ∃ q, Good D θ q then (H.choose.2, fun τ => -H.choose.1 τ) else 0

def seq (ρ : ℝ) : ℕ → Term E m
  | n => solve D (th D ρ (fun k => if _h : k < n then seq ρ k else 0) n)

theorem res_congr (ρ : ℝ) {x y : ℕ → Term E m} {n : ℕ} (h : ∀ k < n, x k = y k) (i j : Fin m)
    (z : ℂ) (τ : E) : res D ρ x n i j z τ = res D ρ y n i j z τ := by
  have h1 : ∀ i z τ l, Ph x n i z τ l = Ph y n i z τ l := fun i z τ l =>
    Finset.sum_congr rfl fun k hk => by rw [h k (Finset.mem_range.1 hk)]
  have h2 : ∀ τ l, Qf x n τ l = Qf y n τ l := fun τ l =>
    Finset.sum_congr rfl fun k hk => by rw [h k (Finset.mem_range.1 hk)]
  funext l
  unfold res
  rw [h1, h2, h1]

theorem seq_eq (ρ : ℝ) (n : ℕ) : seq D ρ n = solve D (th D ρ (seq D ρ) n) := by
  rw [seq]
  congr 1
  funext i j z τ
  unfold th
  rw [res_congr D ρ (y := seq D ρ) fun k hk => by rw [dif_pos hk]]

/-- The constants of the construction. -/
structure Const (ρ δ : ℝ) where
  CL : ℝ
  A : ℝ
  K : ℝ
  r : ℝ
  s0 : ℝ
  Mg : ℝ
  Cg : ℝ
  CL_pos : 0 < CL
  A_one : 1 ≤ A
  K_nonneg : 0 ≤ K
  r_pos : 0 < r
  s0_pos : 0 < s0
  Mg_nonneg : 0 ≤ Mg
  Cg_eq : Cg = 4 * (Mg + 1) / s0
  rho_pos : 0 < ρ
  rho_s0 : ρ ≤ s0 / 4
  delta_nonneg : 0 ≤ δ
  delta_r : δ ≤ r / 4
  delta_small : δ ≤ 1 / 16
  Cg_rho : Cg * ρ ≤ 1 / 128
  closes : CL * A * (2 * K * (4 * δ / r) ^ 2 + Cg * ρ + 256 * Cg * ρ * δ) ≤ δ
  bounds : ∀ i j, ∀ z ∈ Kc D i j, ‖(da D i j z)⁻¹‖ ≤ A ∧ ‖Ds D i j z‖ ≤ A
  exp : Exp D K r
  bd2 : Bd2 D s0 Mg
  sol : ∀ (M : ℝ) (θ : Fin m → Fin m → ℂ → ℂ) (v : E) (w : Fin m → ℂ → ℂ), 0 ≤ M →
    IsCoc D θ M → IsSol D θ v w → ‖v‖ ≤ CL * M ∧ ∀ i, ∀ z ∈ Vd, ‖w i z‖ ≤ CL * M

theorem exists_const (hL : D.LinearSolvable) : ∃ ρ δ : ℝ, Nonempty (Const D ρ δ) := by
  obtain ⟨CL, hCL, hsol⟩ := exists_sol D hL
  obtain ⟨A, hA, hAb⟩ := exists_bounds D
  obtain ⟨K, r, hK, hr, hexp⟩ := exists_exp D
  obtain ⟨s0, Mg, hs0, hMg, hbd⟩ := exists_bd2 D
  obtain ⟨Cg, hCg⟩ : ∃ Cg : ℝ, Cg = 4 * (Mg + 1) / s0 := ⟨_, rfl⟩
  have hCg0 : 0 < Cg := by rw [hCg]; positivity
  have hA0 : 0 < A := one_pos.trans_le hA
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 2 * CL * A * Cg := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have small : ∀ a b : ℝ, 0 < b → ∀ᶠ ρ in 𝓝[>] (0 : ℝ), a * ρ ≤ b := by
    intro a b hb
    have h1 : Tendsto (fun ρ : ℝ => a * ρ) (𝓝 0) (𝓝 (a * 0)) := tendsto_id.const_mul a
    rw [mul_zero] at h1
    exact ((h1.mono_left nhdsWithin_le_nhds).eventually_lt_const hb).mono fun _ h => h.le
  have hev := ((((small 1 (s0 / 4) (by positivity)).and (small c (r / 4) (by positivity))).and
    (small c (1 / 16) (by norm_num))).and (small Cg (1 / 128) (by norm_num))).and
    (small (2 * K * (4 * c / r) ^ 2 + 256 * Cg * c) Cg hCg0)
  obtain ⟨ρ, ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, hρ⟩ := (hev.and self_mem_nhdsWithin).exists
  have hρ0 : 0 < ρ := hρ
  refine ⟨ρ, c * ρ, ⟨⟨CL, A, K, r, s0, Mg, Cg, hCL, hA, hK, hr, hs0, hMg, hCg, hρ0,
    by simpa using h1, by positivity, h2, h3, h4, ?_, hAb, hexp, hbd, ?_⟩⟩⟩
  · have e : 2 * K * (4 * (c * ρ) / r) ^ 2 + Cg * ρ + 256 * Cg * ρ * (c * ρ)
        = ρ * ((2 * K * (4 * c / r) ^ 2 + 256 * Cg * c) * ρ + Cg) := by ring
    rw [e]
    have h6 : ρ * ((2 * K * (4 * c / r) ^ 2 + 256 * Cg * c) * ρ + Cg) ≤ ρ * (2 * Cg) :=
      mul_le_mul_of_nonneg_left (by linarith) hρ0.le
    refine (mul_le_mul_of_nonneg_left h6 (by positivity)).trans_eq ?_
    rw [hc]; ring
  · intro M θ v w hM hθ hs
    obtain ⟨v', w', hs', hv', hw'⟩ := hsol M θ hM hθ
    obtain ⟨a, b⟩ := hs.eq D hL hs'
    exact ⟨a ▸ hv', fun i z hz => by rw [b i z hz]; exact hw' i z hz⟩

/-- The linear part of the term of degree `k` in the error. -/
def br (x : ℕ → Term E m) (k : ℕ) (i j : Fin m) (z : ℂ) (τ : E) : ℂ :=
  da D i j z * (x k).1 i z τ + Ds D i j z ((x k).2 τ) - (x k).1 j (sig D i j z) τ

/-- Size and regularity of the terms of degree below `n`. -/
structure Pre (δ : ℝ) (η : ℕ → ℝ) (x : ℕ → Term E m) (n : ℕ) : Prop where
  nonneg : ∀ k < n, 0 ≤ η k
  sum : ∑ k ∈ Finset.range n, η k ≤ δ
  diffh : ∀ k < n, ∀ i, DifferentiableOn ℂ (fun p : ℂ × E => (x k).1 i p.1 p.2) (Vd ×ˢ ball 0 1)
  difff : ∀ k < n, DifferentiableOn ℂ (x k).2 (ball 0 1)
  boundh : ∀ k < n, ∀ i, ∀ z ∈ Vd, ∀ τ ∈ ball (0 : E) 1, ‖(x k).1 i z τ‖ ≤ η k
  boundf : ∀ k < n, ∀ τ ∈ ball (0 : E) 1, ‖(x k).2 τ‖ ≤ η k
  zeroh : 0 < n → ∀ i, ∀ z ∈ Vd, ∀ τ ∈ ball (0 : E) 1, (x 0).1 i z τ = 0
  zerof : 0 < n → ∀ τ ∈ ball (0 : E) 1, (x 0).2 τ = 0
  marked : ∀ k < n, ∀ i, D.marked i → ∀ τ ∈ ball (0 : E) 1, (x k).1 i 0 τ = 0
  origin : ∀ k < n, (∀ i, ∀ z ∈ Vd, (x k).1 i z 0 = 0) ∧ (x k).2 0 = 0

/-- The terms of degree below `n` solve the equation to order `n`. -/
structure Inv (ρ δ : ℝ) (η : ℕ → ℝ) (x : ℕ → Term E m) (n : ℕ)
    extends Pre D δ η x n : Prop where
  eqn : ∀ k < n, ∀ i j, ∀ z ∈ Wd D i j, ∀ τ ∈ ball (0 : E) 1,
    cf k (res D ρ x k i j z τ) + br D x k i j z τ = 0
  order : ∀ i j, ∀ z ∈ Wd D i j, ∀ τ ∈ ball (0 : E) 1, ∀ k < n, cf k (res D ρ x n i j z τ) = 0

section Step

variable {D} {ρ δ : ℝ} (c : Const D ρ δ) {η : ℕ → ℝ} {x : ℕ → Term E m} {n : ℕ}

theorem sum_norm_le (I : Pre D δ η x n) {l : ℂ} (hl : ‖l‖ ≤ 1) (a : ℕ → ℝ)
    (ha : ∀ k < n, 0 ≤ a k ∧ a k ≤ η k) : ∑ k ∈ Finset.range n, ‖l‖ ^ k * a k ≤ δ := by
  refine le_trans (Finset.sum_le_sum fun k hk => ?_) I.sum
  have h := ha k (Finset.mem_range.1 hk)
  exact (mul_le_of_le_one_left h.1 (pow_le_one₀ (norm_nonneg _) hl)).trans h.2

theorem norm_Ph_le (I : Pre D δ η x n) (i : Fin m) {z : ℂ} (hz : z ∈ Vd) {τ : E}
    (hτ : τ ∈ ball (0 : E) 1) {l : ℂ} (hl : ‖l‖ ≤ 1) : ‖Ph x n i z τ l‖ ≤ δ := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_smul, norm_pow]
  exact sum_norm_le I hl _ fun k hk => ⟨norm_nonneg _, I.boundh k hk i z hz τ hτ⟩

theorem norm_Qf_le (I : Pre D δ η x n) {τ : E} (hτ : τ ∈ ball (0 : E) 1) {l : ℂ} (hl : ‖l‖ ≤ 1) :
    ‖Qf x n τ l‖ ≤ δ := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_smul, norm_pow]
  exact sum_norm_le I hl _ fun k hk => ⟨norm_nonneg _, I.boundf k hk τ hτ⟩

include c

theorem norm_base {τ : E} (hτ : τ ∈ ball (0 : E) 1) {l : ℂ} (hl : ‖l‖ < c.s0 / ρ) :
    ‖((ρ : ℂ) * l) • τ‖ ≤ c.s0 := by
  rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg c.rho_pos.le]
  have h1 : ρ * ‖l‖ ≤ c.s0 := by
    have := (lt_div_iff₀ c.rho_pos).1 hl
    linarith
  exact (mul_le_of_le_one_right (mul_nonneg c.rho_pos.le (norm_nonneg _))
    (mem_ball_zero_iff.1 hτ).le).trans h1

theorem one_lt_radius : (1 : ℝ) < c.s0 / ρ := by
  rw [lt_div_iff₀ c.rho_pos]
  have := c.rho_s0
  have := c.s0_pos
  linarith

/-- The majorant of the base transition. -/
theorem sum_bphi (N : ℕ) :
    ∑ n ∈ Finset.range N, (if n = 0 then 0 else (c.Mg + 1) * (2 * ρ / c.s0) ^ n) ≤ c.Cg * ρ := by
  obtain ⟨q, hq⟩ : ∃ q, q = 2 * ρ / c.s0 := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by
    rw [hq]; exact div_nonneg (mul_nonneg zero_le_two c.rho_pos.le) c.s0_pos.le
  have hq1 : q ≤ 1 / 2 := by
    rw [hq, div_le_iff₀ c.s0_pos]; linarith [c.rho_s0]
  have hM : 0 ≤ c.Mg + 1 := by linarith [c.Mg_nonneg]
  rw [← hq]
  have h1 : ∑ n ∈ Finset.range N, (if n = 0 then 0 else (c.Mg + 1) * q ^ n)
      ≤ ∑ n ∈ Finset.range (N + 1), (if n = 0 then 0 else (c.Mg + 1) * q ^ n) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun n _ _ => by
      split_ifs
      · exact le_rfl
      · exact mul_nonneg hM (pow_nonneg hq0 _)
  refine h1.trans ?_
  rw [Finset.sum_range_succ']
  simp only [Nat.succ_ne_zero, ↓reduceIte, add_zero]
  have h2 : ∑ k ∈ Finset.range N, q ^ k ≤ 2 := by
    refine (sum_le_tsum _ (fun k _ => pow_nonneg hq0 _)
      (summable_geometric_of_lt_one hq0 (by linarith))).trans ?_
    rw [tsum_geometric_of_lt_one hq0 (by linarith), inv_le_comm₀ (by linarith) two_pos]
    linarith
  have e : ∑ k ∈ Finset.range N, (c.Mg + 1) * q ^ (k + 1)
      = (c.Mg + 1) * q * ∑ k ∈ Finset.range N, q ^ k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e]
  refine (mul_le_mul_of_nonneg_left h2 (mul_nonneg hM hq0)).trans_eq ?_
  rw [c.Cg_eq, hq]; ring

/-- The second base transition minus the central one, as a function of `λ`. -/
theorem gp_facts {i j : Fin m} {z : ℂ} (hz : z ∈ Wd D i j) {τ : E} (hτ : τ ∈ ball (0 : E) 1) :
    DifferentiableOn ℂ (fun l => gp D ρ i j z τ l - sig D i j z) (ball 0 (c.s0 / ρ)) ∧
    (∀ n, ‖cf n (fun l => gp D ρ i j z τ l - sig D i j z)‖
        ≤ if n = 0 then 0 else (c.Mg + 1) * (2 * ρ / c.s0) ^ n) ∧
    ∀ l : ℂ, ‖l‖ ≤ 1 → ‖gp D ρ i j z τ l - sig D i j z‖ ≤ c.Cg * ρ := by
  have hzK := Wd_sub_Kc D i j hz
  have hR : 0 < c.s0 / ρ := div_pos c.s0_pos c.rho_pos
  have hd : DifferentiableOn ℂ (fun l => gp D ρ i j z τ l - sig D i j z) (ball 0 (c.s0 / ρ)) := by
    intro l hl
    have h1 := (c.bd2 i j z hzK _ (norm_base c hτ (mem_ball_zero_iff.1 hl))).1.differentiableAt
    have h2 : DifferentiableAt ℂ (fun l : ℂ => ((z, ((ρ : ℂ) * l) • τ) : ℂ × E)) l :=
      (differentiableAt_const z).prod
        ((differentiableAt_id.const_mul (ρ : ℂ)).smul_const τ)
    exact ((h1.comp (f := fun l : ℂ => ((z, ((ρ : ℂ) * l) • τ) : ℂ × E)) l h2).sub_const
      _).differentiableWithinAt
  have hb : ∀ l ∈ ball (0 : ℂ) (c.s0 / ρ), ‖gp D ρ i j z τ l - sig D i j z‖ ≤ c.Mg + 1 := by
    intro l hl
    have h1 := (c.bd2 i j z hzK _ (norm_base c hτ (mem_ball_zero_iff.1 hl))).2
    have h2 : ‖sig D i j z‖ ≤ 1 :=
      (mem_closedBall_zero_iff.1 hzK.2.2).trans (by norm_num)
    exact (norm_sub_le _ _).trans (add_le_add h1 h2)
  have h0 : gp D ρ i j z τ 0 - sig D i j z = 0 := by
    unfold gp
    rw [mul_zero, zero_smul, g'_central D hz.2.1, sub_self]
  have hcf : ∀ n, ‖cf n (fun l => gp D ρ i j z τ l - sig D i j z)‖
      ≤ if n = 0 then 0 else (c.Mg + 1) * (2 * ρ / c.s0) ^ n := by
    intro n
    have e : 2 / (c.s0 / ρ) = 2 * ρ / c.s0 := by rw [div_div_eq_mul_div]
    rw [← e]
    exact maj_small hR hd hb h0 n
  refine ⟨hd, hcf, fun l hl => ?_⟩
  have hs := hasSum_cf hd (z := l) (mem_ball_zero_iff.2 (hl.trans_lt (one_lt_radius c)))
  have hbound : ∀ n, ‖l ^ n • cf n (fun l => gp D ρ i j z τ l - sig D i j z)‖
      ≤ if n = 0 then 0 else (c.Mg + 1) * (2 * ρ / c.s0) ^ n := by
    intro n
    rw [norm_smul, norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hl)).trans (hcf n)
  rw [← hs.tsum_eq]
  have hsn := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound
    (summable_of_sum_range_le (fun n => (norm_nonneg _).trans (hbound n)) (sum_bphi c))
  refine (norm_tsum_le_tsum_norm hsn).trans ?_
  refine Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _) fun N => ?_
  exact (Finset.sum_le_sum fun n _ => hbound n).trans (sum_bphi c N)

theorem gp_mem {i j : Fin m} {z : ℂ} (hz : z ∈ Wd D i j) {τ : E} (hτ : τ ∈ ball (0 : E) 1)
    {l : ℂ} (hl : ‖l‖ ≤ 1) : gp D ρ i j z τ l ∈ Vd := by
  have h1 := (gp_facts c hz hτ).2.2 l hl
  have h2 : ‖sig D i j z‖ < 13 / 16 := mem_ball_zero_iff.1 hz.2.2
  have h3 := norm_le_norm_add_norm_sub' (gp D ρ i j z τ l) (sig D i j z)
  refine mem_ball_zero_iff.2 ?_
  linarith [c.Cg_rho]

theorem G_at (i j : Fin m) {z : ℂ} (hz : z ∈ Kc D i j) {a : ℂ} {s : E} (ha : ‖a‖ ≤ δ)
    (hs : ‖s‖ ≤ δ) : AnalyticAt ℂ (Gm D i j) (z + a, s) := by
  obtain ⟨x0, p, R, hR, hf, -, hx⟩ := c.exp i j z hz
  have hR0 : 0 < R := c.r_pos.trans_le hR
  refine hf.analyticAt_of_mem ?_
  rw [EMetric.mem_ball, edist_eq_coe_nnnorm_sub, ← ofReal_norm_eq_coe_nnnorm]
  refine (ENNReal.ofReal_lt_ofReal_iff hR0).2 ?_
  have e : ((z + a, s) : ℂ × E) - x0 = (((z, 0) : ℂ × E) - x0) + (a, s) := by
    have : ((z + a, s) : ℂ × E) = (z, 0) + (a, s) := by simp
    rw [this]; abel
  have h1 : ‖((a, s) : ℂ × E)‖ ≤ δ := by rw [Prod.norm_mk]; exact max_le ha hs
  rw [e]
  exact (norm_add_le _ _).trans_lt (by linarith [c.delta_r])

/-- The error is jointly holomorphic. -/
theorem res_diff (I : Pre D δ η x n) (i j : Fin m) :
    DifferentiableOn ℂ (fun q : (ℂ × E) × ℂ => res D ρ x n i j q.1.1 q.1.2 q.2)
      ((Wd D i j ×ˢ ball 0 1) ×ˢ ball 0 1) := by
  rintro q ⟨⟨hz, hτ⟩, hl⟩
  have hl' : ‖q.2‖ ≤ 1 := (mem_ball_zero_iff.1 hl).le
  have hzV : q.1.1 ∈ Vd := hz.1
  have hzd : DifferentiableAt ℂ (fun q : (ℂ × E) × ℂ => q.1.1) q :=
    differentiableAt_fst.comp q differentiableAt_fst
  have hτd : DifferentiableAt ℂ (fun q : (ℂ × E) × ℂ => q.1.2) q :=
    differentiableAt_snd.comp q differentiableAt_fst
  have hld : DifferentiableAt ℂ (fun q : (ℂ × E) × ℂ => q.2) q := differentiableAt_snd
  have hP : ∀ (i : Fin m) (w : (ℂ × E) × ℂ → ℂ), DifferentiableAt ℂ w q → w q ∈ Vd →
      DifferentiableAt ℂ (fun q => Ph x n i (w q) q.1.2 q.2) q := by
    intro i w hw hwV
    refine DifferentiableAt.sum fun k hk => (hld.pow k).smul ?_
    have h1 : DifferentiableAt ℂ (fun p : ℂ × E => (x k).1 i p.1 p.2) (w q, q.1.2) :=
      (I.diffh k (Finset.mem_range.1 hk) i).differentiableAt
        ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨hwV, hτ⟩)
    exact h1.comp (f := fun q : (ℂ × E) × ℂ => (w q, q.1.2)) q (hw.prod hτd)
  have hQ : DifferentiableAt ℂ (fun q : (ℂ × E) × ℂ => Qf x n q.1.2 q.2) q := by
    refine DifferentiableAt.sum fun k hk => (hld.pow k).smul ?_
    exact ((I.difff k (Finset.mem_range.1 hk)).differentiableAt
      (isOpen_ball.mem_nhds hτ)).comp (f := fun q : (ℂ × E) × ℂ => q.1.2) q hτd
  have hg' : DifferentiableAt ℂ (fun q : (ℂ × E) × ℂ => gp D ρ i j q.1.1 q.1.2 q.2) q := by
    have h1 := (c.bd2 i j q.1.1 (Wd_sub_Kc D i j hz) _ (norm_base c hτ
      (hl'.trans_lt (one_lt_radius c)))).1.differentiableAt
    exact h1.comp (f := fun q : (ℂ × E) × ℂ => (q.1.1, ((ρ : ℂ) * q.2) • q.1.2)) q
      (hzd.prod ((hld.const_mul (ρ : ℂ)).smul hτd))
  have hG : DifferentiableAt ℂ (fun q : (ℂ × E) × ℂ =>
      Gm D i j (q.1.1 + Ph x n i q.1.1 q.1.2 q.2, Qf x n q.1.2 q.2)) q := by
    have h1 := (G_at c i j (Wd_sub_Kc D i j hz) (norm_Ph_le I i hzV hτ hl')
      (norm_Qf_le I hτ hl')).differentiableAt
    exact h1.comp (f := fun q : (ℂ × E) × ℂ =>
      (q.1.1 + Ph x n i q.1.1 q.1.2 q.2, Qf x n q.1.2 q.2)) q
      ((hzd.add (hP i _ hzd hzV)).prod hQ)
  exact ((hG.sub hg').sub (hP j _ hg' (gp_mem c hz hτ hl'))).differentiableWithinAt

theorem res_an (I : Pre D δ η x n) (i j : Fin m) {z : ℂ} (hz : z ∈ Wd D i j) {τ : E}
    (hτ : τ ∈ ball (0 : E) 1) : DifferentiableOn ℂ (res D ρ x n i j z τ) (ball 0 1) := by
  intro l hl
  have h1 := (res_diff c I i j).differentiableAt
    (((isOpen_Wd D i j).prod isOpen_ball).prod isOpen_ball |>.mem_nhds
      (show (((z, τ), l) : (ℂ × E) × ℂ) ∈ (Wd D i j ×ˢ ball 0 1) ×ˢ ball 0 1 from
        ⟨⟨hz, hτ⟩, hl⟩))
  exact (h1.comp (f := fun l : ℂ => (((z, τ), l) : (ℂ × E) × ℂ)) l
    ((differentiableAt_const _).prod differentiableAt_id)).differentiableWithinAt

/-- The majorant estimate for the nonlinear part of the error. -/
theorem main_maj (I : Pre D δ η x n) : ∃ β : ℕ → ℝ, (∀ k, 0 ≤ β k) ∧
    (∀ N, ∑ k ∈ Finset.range N, β k
      ≤ 2 * c.K * (4 * δ / c.r) ^ 2 + c.Cg * ρ + 256 * c.Cg * ρ * δ) ∧
    ∀ i j, ∀ z ∈ Wd D i j, ∀ τ ∈ ball (0 : E) 1, ∀ k,
      ‖cf k (fun l => res D ρ x n i j z τ l
        - ∑ a ∈ Finset.range n, l ^ a • br D x a i j z τ)‖ ≤ β k := by
  classical
  obtain ⟨P, hP⟩ : ∃ P : Type, P = {q : (Fin m × Fin m) × ℂ × E //
      q.2.1 ∈ Wd D q.1.1 q.1.2 ∧ q.2.2 ∈ ball (0 : E) 1} := ⟨_, rfl⟩
  subst hP
  have hδ0 := c.delta_nonneg
  have hρ0 := c.rho_pos
  -- the quadratic part
  have hdata : ∀ q : {q : (Fin m × Fin m) × ℂ × E //
      q.2.1 ∈ Wd D q.1.1 q.1.2 ∧ q.2.2 ∈ ball (0 : E) 1},
      ∃ (x0 : ℂ × E) (p : FormalMultilinearSeries ℂ (ℂ × E) ℂ) (R : ℝ), c.r ≤ R ∧
        HasFPowerSeriesOnBall (Gm D q.1.1.1 q.1.1.2) p x0 (ENNReal.ofReal R) ∧
        (∀ k, ‖p k‖ ≤ c.K / R ^ k) ∧ ‖((q.1.2.1, 0) : ℂ × E) - x0‖ ≤ R / 4 :=
    fun q => c.exp _ _ _ (Wd_sub_Kc D _ _ q.2.1)
  choose x0 p R hR hf hp hx using hdata
  obtain ⟨y, hy⟩ : ∃ y : {q : (Fin m × Fin m) × ℂ × E //
      q.2.1 ∈ Wd D q.1.1 q.1.2 ∧ q.2.2 ∈ ball (0 : E) 1} → ℂ → ℂ × E,
      y = fun q l => (Ph x n q.1.1.1 q.1.2.1 q.1.2.2 l, Qf x n q.1.2.2 l) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ → ℝ, b = fun k => if k < n then η k else 0 := ⟨_, rfl⟩
  have hb0 : ∀ k, 0 ≤ b k := fun k => by
    rw [hb]; dsimp only; split_ifs with h
    · exact I.nonneg k h
    · exact le_rfl
  have hbs : ∀ N, ∑ k ∈ Finset.range N, b k ≤ δ := by
    intro N
    refine le_trans ?_ I.sum
    rw [hb, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun k hk _ =>
      I.nonneg k (Finset.mem_range.1 hk)
    exact Finset.mem_range.2 (Finset.mem_filter.1 hk).2
  have hymaj : Maj univ y b := by
    have h := maj_pow_smul (S := (univ : Set {q : (Fin m × Fin m) × ℂ × E //
        q.2.1 ∈ Wd D q.1.1 q.1.2 ∧ q.2.2 ∈ ball (0 : E) 1})) n
      (fun k q => (((x k).1 q.1.1.1 q.1.2.1 q.1.2.2, (x k).2 q.1.2.2) : ℂ × E)) η
      (fun k hk q _ => by
        rw [Prod.norm_mk]
        exact max_le (I.boundh k hk _ _ q.2.1.1 _ q.2.2) (I.boundf k hk _ q.2.2))
    have e : y = fun q l => ∑ k ∈ Finset.range n,
        l ^ k • (((x k).1 q.1.1.1 q.1.2.1 q.1.2.2, (x k).2 q.1.2.2) : ℂ × E) := by
      funext q l
      rw [hy]
      refine Prod.ext ?_ ?_
      · simp [Ph, Prod.fst_sum]
      · simp [Qf, Prod.snd_sum]
    rw [e, hb]; exact h
  have hyb : ∀ q, ∀ l ∈ ball (0 : ℂ) 1, ‖y q l‖ ≤ δ := by
    intro q l hl
    have hl' := (mem_ball_zero_iff.1 hl).le
    rw [hy]; dsimp only
    rw [Prod.norm_mk]
    exact max_le (norm_Ph_le I _ q.2.1.1 q.2.2 hl') (norm_Qf_le I q.2.2 hl')
  have hyd : ∀ q, DifferentiableOn ℂ (y q) (ball 0 1) := by
    intro q l _
    rw [hy]
    refine (DifferentiableAt.prod ?_ ?_).differentiableWithinAt
    · exact DifferentiableAt.sum fun k _ => (differentiableAt_id.pow k).smul_const _
    · exact DifferentiableAt.sum fun k _ => (differentiableAt_id.pow k).smul_const _
  obtain ⟨β1, h10, h1s, h1⟩ := maj_series (S := univ) 2 (K := c.K) (r := c.r) (B := δ) c.r_pos
    c.K_nonneg p R (fun q => ((q.1.2.1, 0) : ℂ × E) - x0 q) y b (fun q _ => hR q)
    (fun q _ => hp q) (fun q _ => hx q) hymaj (fun q _ => hyd q)
    (fun q _ l hl => (hyb q l hl).trans c.delta_r) hbs hb0 c.delta_r
  -- the base transition
  have h2 : Maj (univ : Set {q : (Fin m × Fin m) × ℂ × E //
      q.2.1 ∈ Wd D q.1.1 q.1.2 ∧ q.2.2 ∈ ball (0 : E) 1})
      (fun q l => gp D ρ q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 l - sig D q.1.1.1 q.1.1.2 q.1.2.1)
      (fun k => if k = 0 then 0 else (c.Mg + 1) * (2 * ρ / c.s0) ^ k) := by
    intro q _
    have h := gp_facts c q.2.1 q.2.2
    exact ⟨h.1.analyticAt (ball_mem_nhds _ (div_pos c.s0_pos hρ0)), h.2.1⟩
  -- the composed corrections
  have h3 : ∀ a < n, ∃ β3 : ℕ → ℝ, (∀ k, 0 ≤ β3 k) ∧
      (∀ N, ∑ k ∈ Finset.range N, β3 k ≤ 256 * c.Cg * ρ * η a) ∧
      Maj (univ : Set {q : (Fin m × Fin m) × ℂ × E //
        q.2.1 ∈ Wd D q.1.1 q.1.2 ∧ q.2.2 ∈ ball (0 : E) 1})
        (fun q l => (x a).1 q.1.1.2 (gp D ρ q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 l) q.1.2.2
          - (x a).1 q.1.1.2 (sig D q.1.1.1 q.1.1.2 q.1.2.1) q.1.2.2) β3 := by
    intro a ha
    have hr32 : (0 : ℝ) < 1 / 32 := by norm_num
    have hsub : ∀ q : {q : (Fin m × Fin m) × ℂ × E //
        q.2.1 ∈ Wd D q.1.1 q.1.2 ∧ q.2.2 ∈ ball (0 : E) 1},
        closedBall (sig D q.1.1.1 q.1.1.2 q.1.2.1) (1 / 32) ⊆ Vd := by
      intro q w hw
      have h1 : ‖sig D q.1.1.1 q.1.1.2 q.1.2.1‖ < 13 / 16 := mem_ball_zero_iff.1 q.2.1.2.2
      have h2 := norm_le_norm_add_norm_sub' w (sig D q.1.1.1 q.1.1.2 q.1.2.1)
      have h3 := mem_closedBall_iff_norm.1 hw
      exact mem_ball_zero_iff.2 (by linarith)
    have hcomp : ∀ q : {q : (Fin m × Fin m) × ℂ × E //
        q.2.1 ∈ Wd D q.1.1 q.1.2 ∧ q.2.2 ∈ ball (0 : E) 1},
        DifferentiableOn ℂ (fun w => (x a).1 q.1.1.2 w q.1.2.2) Vd := by
      intro q w hw
      have h1 := (I.diffh a ha q.1.1.2).differentiableAt
        ((isOpen_ball.prod isOpen_ball).mem_nhds
          (show ((w, q.1.2.2) : ℂ × E) ∈ Vd ×ˢ ball 0 1 from ⟨hw, q.2.2⟩))
      exact (h1.comp (f := fun w : ℂ => ((w, q.1.2.2) : ℂ × E)) w
        (differentiableAt_id.prod (differentiableAt_const _))).differentiableWithinAt
    obtain ⟨p3, hp3⟩ : ∃ p3 : {q : (Fin m × Fin m) × ℂ × E //
        q.2.1 ∈ Wd D q.1.1 q.1.2 ∧ q.2.2 ∈ ball (0 : E) 1} → FormalMultilinearSeries ℂ ℂ ℂ,
        p3 = fun q => cauchyPowerSeries (fun w => (x a).1 q.1.1.2 w q.1.2.2)
          (sig D q.1.1.1 q.1.1.2 q.1.2.1) (1 / 32) := ⟨_, rfl⟩
    have hf3 : ∀ q, HasFPowerSeriesOnBall (fun w => (x a).1 q.1.1.2 w q.1.2.2) (p3 q)
        (sig D q.1.1.1 q.1.1.2 q.1.2.1) (ENNReal.ofReal (1 / 32)) := by
      intro q
      have hcl : DiffContOnCl ℂ (fun w => (x a).1 q.1.1.2 w q.1.2.2)
          (ball (sig D q.1.1.1 q.1.1.2 q.1.2.1) ((1 / 32 : ℝ≥0) : ℝ)) := by
        refine DifferentiableOn.diffContOnCl ((hcomp q).mono ?_)
        rw [closure_ball _ (by norm_num : ((1 / 32 : ℝ≥0) : ℝ) ≠ 0)]
        have e : ((1 / 32 : ℝ≥0) : ℝ) = 1 / 32 := by norm_num
        rw [e]; exact hsub q
      have h := hcl.hasFPowerSeriesOnBall (by norm_num : (0 : ℝ≥0) < 1 / 32)
      have e : ((1 / 32 : ℝ≥0) : ℝ) = 1 / 32 := by norm_num
      have e2 : ENNReal.ofReal (1 / 32) = ((1 / 32 : ℝ≥0) : ℝ≥0∞) := by
        rw [← e, ENNReal.ofReal_coe_nnreal]
      rw [hp3, e2]; dsimp only; rw [← e]; exact h
    have hp3n : ∀ q k, ‖p3 q k‖ ≤ η a / (1 / 32 : ℝ) ^ k := by
      intro q k
      rw [hp3]
      refine (norm_cauchyPowerSeries_le _ _ _ _).trans ?_
      have hint : ∫ θ : ℝ in (0 : ℝ)..2 * Real.pi,
          ‖(x a).1 q.1.1.2 (circleMap (sig D q.1.1.1 q.1.1.2 q.1.2.1) (1 / 32) θ) q.1.2.2‖
          ≤ 2 * Real.pi * η a := by
        have hmem : ∀ θ, circleMap (sig D q.1.1.1 q.1.1.2 q.1.2.1) (1 / 32) θ ∈ Vd := fun θ =>
          hsub q (sphere_subset_closedBall (circleMap_mem_sphere _ hr32.le θ))
        have hcont : Continuous fun θ : ℝ =>
            ‖(x a).1 q.1.1.2 (circleMap (sig D q.1.1.1 q.1.1.2 q.1.2.1) (1 / 32) θ) q.1.2.2‖ :=
          ((hcomp q).continuousOn.comp_continuous (continuous_circleMap _ _) hmem).norm
        refine (intervalIntegral.integral_mono_on (g := fun _ => η a) (by positivity)
          (hcont.intervalIntegrable _ _) (by simp)
          fun θ _ => I.boundh a ha _ _ (hmem θ) _ q.2.2).trans_eq ?_
        simp
      have h3 : (2 * Real.pi)⁻¹ * ∫ θ : ℝ in (0 : ℝ)..2 * Real.pi,
          ‖(x a).1 q.1.1.2 (circleMap (sig D q.1.1.1 q.1.1.2 q.1.2.1) (1 / 32) θ) q.1.2.2‖
          ≤ η a := by
        rw [inv_mul_le_iff₀ (by positivity)]; exact hint
      rw [abs_of_pos hr32, inv_pow, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right h3 (inv_nonneg.2 (pow_nonneg hr32.le _))
    have hCρ0 : 0 ≤ c.Cg * ρ := by
      refine mul_nonneg ?_ hρ0.le
      rw [c.Cg_eq]
      exact div_nonneg (mul_nonneg (by norm_num) (by linarith [c.Mg_nonneg])) c.s0_pos.le
    have hB : c.Cg * ρ ≤ 1 / 32 / 4 := c.Cg_rho.trans_eq (by norm_num)
    have hone : ball (0 : ℂ) 1 ⊆ ball 0 (c.s0 / ρ) := ball_subset_ball (one_lt_radius c).le
    obtain ⟨β3, h30, h3s, h3m⟩ := maj_series (S := univ) 1 (K := η a) (r := 1 / 32)
      (B := c.Cg * ρ) hr32 (I.nonneg a ha) p3 (fun _ => 1 / 32) (fun _ => (0 : ℂ))
      (fun q l => gp D ρ q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 l - sig D q.1.1.1 q.1.1.2 q.1.2.1)
      (fun k => if k = 0 then 0 else (c.Mg + 1) * (2 * ρ / c.s0) ^ k) (fun _ _ => le_rfl)
      (fun q _ => hp3n q) (fun _ _ => by rw [norm_zero]; norm_num) h2
      (fun q _ => (gp_facts c q.2.1 q.2.2).1.mono hone)
      (fun q _ l hl => ((gp_facts c q.2.1 q.2.2).2.2 l (mem_ball_zero_iff.1 hl).le).trans hB)
      (sum_bphi c) (fun k => by
        dsimp only
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (by linarith [c.Mg_nonneg])
            (pow_nonneg (div_nonneg (mul_nonneg zero_le_two hρ0.le) c.s0_pos.le) _))
      hB
    refine ⟨β3, h30, fun N => (h3s N).trans_eq (by ring), h3m.congr fun q _ => ?_⟩
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with l hl
    have hsm : ‖gp D ρ q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 l - sig D q.1.1.1 q.1.1.2 q.1.2.1‖
        ≤ 1 / 32 / 4 := ((gp_facts c q.2.1 q.2.2).2.2 l (mem_ball_zero_iff.1 hl).le).trans hB
    rw [part_one hr32 (hf3 q) (by rw [norm_zero]; norm_num) hsm, add_zero, add_sub_cancel]
  choose! β3 h30 h3s h3m using h3
  have h3sum := Maj.sum (S := univ) (Finset.range n)
    (β := fun a k => if a ≤ k then β3 a (k - a) else 0)
    fun a ha => maj_shift (h3m a (Finset.mem_range.1 ha)) a
  have htot := (h1.sub h2).sub h3sum
  refine ⟨fun k => β1 k + (if k = 0 then 0 else (c.Mg + 1) * (2 * ρ / c.s0) ^ k)
    + ∑ a ∈ Finset.range n, (if a ≤ k then β3 a (k - a) else 0), fun k => ?_, fun N => ?_, ?_⟩
  · refine add_nonneg (add_nonneg (h10 k) ?_) (Finset.sum_nonneg fun a ha => ?_)
    · split_ifs
      · exact le_rfl
      · exact mul_nonneg (by linarith [c.Mg_nonneg])
          (pow_nonneg (div_nonneg (mul_nonneg zero_le_two hρ0.le) c.s0_pos.le) _)
    · split_ifs
      · exact h30 a (Finset.mem_range.1 ha) _
      · exact le_rfl
  · rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    refine add_le_add (add_le_add (h1s N) (sum_bphi c N)) ?_
    rw [Finset.sum_comm]
    have hstep : ∀ a ∈ Finset.range n,
        ∑ k ∈ Finset.range N, (if a ≤ k then β3 a (k - a) else 0) ≤ 256 * c.Cg * ρ * η a :=
      fun a ha => (sum_shift_le (h30 a (Finset.mem_range.1 ha)) a N).trans
        (h3s a (Finset.mem_range.1 ha) N)
    refine (Finset.sum_le_sum hstep).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left I.sum ?_
    have : 0 ≤ c.Cg := by
      rw [c.Cg_eq]
      exact div_nonneg (mul_nonneg (by norm_num) (by linarith [c.Mg_nonneg])) c.s0_pos.le
    exact mul_nonneg (mul_nonneg (by norm_num) this) hρ0.le
  · intro i j z hz τ hτ k
    obtain ⟨q, hq⟩ : ∃ q : {q : (Fin m × Fin m) × ℂ × E //
        q.2.1 ∈ Wd D q.1.1 q.1.2 ∧ q.2.2 ∈ ball (0 : E) 1}, q = ⟨((i, j), z, τ), hz, hτ⟩ :=
      ⟨_, rfl⟩
    have hfin := htot.congr (Ψ := fun q l => res D ρ x n q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 l
        - ∑ a ∈ Finset.range n, l ^ a • br D x a q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2) fun q _ => by
      filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with l hl
      have hl' := (mem_ball_zero_iff.1 hl).le
      have hyl : ‖y q l‖ ≤ R q / 4 :=
        (hyb q l hl).trans (c.delta_r.trans (div_le_div_of_nonneg_right (hR q) (by norm_num)))
      have hR0 : 0 < R q := c.r_pos.trans_le (hR q)
      have e1 := part_two (f := Gm D q.1.1.1 q.1.1.2) (p := p q) (x0 := x0 q)
        (v0 := ((q.1.2.1, 0) : ℂ × E) - x0 q) (y := y q l) hR0 (hf q) (hp q) c.K_nonneg (hx q) hyl
      rw [add_sub_cancel] at e1
      rw [e1, hy]
      dsimp only
      have e2 : ((q.1.2.1, 0) : ℂ × E) + (Ph x n q.1.1.1 q.1.2.1 q.1.2.2 l, Qf x n q.1.2.2 l)
          = (q.1.2.1 + Ph x n q.1.1.1 q.1.2.1 q.1.2.2 l, Qf x n q.1.2.2 l) := by simp
      have e3 : Gm D q.1.1.1 q.1.1.2 (q.1.2.1, 0) = sig D q.1.1.1 q.1.1.2 q.1.2.1 := rfl
      rw [e2, e3, fderiv_G_apply D _ _ q.2.1.2.1]
      have e4 : ∑ a ∈ Finset.range n, l ^ a • br D x a q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2
          = Ph x n q.1.1.1 q.1.2.1 q.1.2.2 l * da D q.1.1.1 q.1.1.2 q.1.2.1
            + Ds D q.1.1.1 q.1.1.2 q.1.2.1 (Qf x n q.1.2.2 l)
            - Ph x n q.1.1.2 (sig D q.1.1.1 q.1.1.2 q.1.2.1) q.1.2.2 l := by
        unfold Ph Qf br
        rw [map_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_smul]
        simp only [smul_eq_mul]
        ring
      have e5 : ∑ a ∈ Finset.range n,
          l ^ a • ((x a).1 q.1.1.2 (gp D ρ q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 l) q.1.2.2
            - (x a).1 q.1.1.2 (sig D q.1.1.1 q.1.1.2 q.1.2.1) q.1.2.2)
          = Ph x n q.1.1.2 (gp D ρ q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 l) q.1.2.2 l
            - Ph x n q.1.1.2 (sig D q.1.1.1 q.1.1.2 q.1.2.1) q.1.2.2 l := by
        unfold Ph
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun a _ => smul_sub _ _ _
      rw [e4, e5]
      unfold res
      ring
    have h := (hfin q (mem_univ q)).2 k
    rw [hq] at h
    exact h

end Step

/-! ### Auxiliary analytic facts -/

theorem cf_congr {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) (n : ℕ) : cf n f = cf n g := by
  simp only [cf]
  rw [h.iteratedDeriv_eq n]

theorem differentiableOn_cf {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [FiniteDimensional ℂ X] {U : Set X} (hU : IsOpen U) {F : X × ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (U ×ˢ ball 0 1)) (n : ℕ) :
    DifferentiableOn ℂ (fun x => cf n (fun l => F (x, l))) U := by
  have hO : IsOpen (U ×ˢ ball (0 : ℂ) 1) := hU.prod isOpen_ball
  have key : ∀ k, ∃ Fk : X × ℂ → ℂ, DifferentiableOn ℂ Fk (U ×ˢ ball 0 1) ∧
      ∀ x ∈ U, ∀ l ∈ ball (0 : ℂ) 1, iteratedDeriv k (fun l => F (x, l)) l = Fk (x, l) := by
    intro k
    induction k with
    | zero => exact ⟨F, hF, fun x _ l _ => by simp⟩
    | succ k ih =>
      obtain ⟨Fk, hFk, he⟩ := ih
      have han : AnalyticOnNhd ℂ Fk (U ×ˢ ball 0 1) := fun q hq =>
        analyticAt_of_differentiableOn hO hFk hq
      refine ⟨fun q => fderiv ℂ Fk q (0, 1), fun q hq => ?_, fun x hx l hl => ?_⟩
      · exact ((han.fderiv q hq).differentiableAt.clm_apply
          (differentiableAt_const _)).differentiableWithinAt
      · have hev : iteratedDeriv k (fun l => F (x, l)) =ᶠ[𝓝 l] fun l => Fk (x, l) := by
          filter_upwards [isOpen_ball.mem_nhds hl] with w hw using he x hx w hw
        rw [iteratedDeriv_succ, hev.deriv_eq]
        have h1 : HasDerivAt (fun l : ℂ => (x, l)) ((0 : X), (1 : ℂ)) l :=
          (hasDerivAt_const l x).prod (hasDerivAt_id l)
        exact ((han (x, l) ⟨hx, hl⟩).differentiableAt.hasFDerivAt.comp_hasDerivAt l h1).deriv
  obtain ⟨Fn, hFn, he⟩ := key n
  have h : DifferentiableOn ℂ (fun x => ((n ! : ℂ))⁻¹ * Fn (x, 0)) U := by
    intro x hx
    refine (DifferentiableAt.const_mul ?_ _).differentiableWithinAt
    exact (hFn.differentiableAt (hO.mem_nhds ⟨hx, mem_ball_self one_pos⟩)).comp
      (f := fun x : X => (x, (0 : ℂ))) x (differentiableAt_id.prod (differentiableAt_const _))
  refine h.congr fun x hx => ?_
  rw [cf, he x hx 0 (mem_ball_self one_pos), smul_eq_mul]

theorem lip_second {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    {f : V → ℂ} {x0 : V} (hf : AnalyticAt ℂ f x0) :
    ∃ L ε : ℝ, 0 ≤ L ∧ 0 < ε ∧ ∀ u ∈ ball x0 ε, ∀ v ∈ ball x0 ε,
      ‖f u - f v - fderiv ℂ f x0 (u - v)‖ ≤ L * max ‖u - x0‖ ‖v - x0‖ * ‖u - v‖ := by
  obtain ⟨L, s, hs, hL⟩ := hf.fderiv.hasStrictFDerivAt.exists_lipschitzOnWith
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 (inter_mem hs hf.eventually_analyticAt)
  refine ⟨L, ε, L.coe_nonneg, hε, fun u hu v hv => ?_⟩
  obtain ⟨t, ht⟩ : ∃ t, t = max ‖u - x0‖ ‖v - x0‖ := ⟨_, rfl⟩
  have htε : t < ε := by rw [ht]; exact max_lt (mem_ball_iff_norm.1 hu) (mem_ball_iff_norm.1 hv)
  have hsub : closedBall x0 t ⊆ ball x0 ε := closedBall_subset_ball htε
  have hx0 : x0 ∈ ball x0 ε := mem_ball_self hε
  rw [← ht]
  refine (convex_closedBall x0 t).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℂ) (f := f)
    («φ» := fderiv ℂ f x0) (x := v) (y := u)
    (fun y hy => (hb (hsub hy)).2.differentiableAt) (fun y hy => ?_) ?_ ?_
  · have h1 := hL.norm_sub_le (hb (hsub hy)).1 (hb hx0).1
    exact h1.trans (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 hy) L.coe_nonneg)
  · exact mem_closedBall_iff_norm.2 (ht ▸ le_max_right _ _)
  · exact mem_closedBall_iff_norm.2 (ht ▸ le_max_left _ _)

theorem lip_of_bounded {h : ℂ → ℂ} {y w : ℂ} {ε B : ℝ} (hε : 0 < ε)
    (hd : DifferentiableOn ℂ h (ball y ε)) (hB : ∀ x ∈ ball y ε, ‖h x‖ ≤ B)
    (hw : ‖w - y‖ < ε / 4) : ‖h w - h y‖ ≤ B / (ε / 4) * ‖w - y‖ := by
  have hdx : ∀ x ∈ ball y (ε / 4), DifferentiableAt ℂ h x := fun x hx =>
    hd.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hx))
  have hder : ∀ x ∈ ball y (ε / 4), ‖deriv h x‖ ≤ B / (ε / 4) := by
    intro x hx
    have hsub : closedBall x (ε / 4) ⊆ ball y ε := by
      intro a ha
      have h1 := mem_closedBall.1 ha
      have h2 := mem_ball.1 hx
      have h3 := dist_triangle a x y
      rw [mem_ball]; linarith
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) ?_
      (fun a ha => hB a (hsub (sphere_subset_closedBall ha)))
    refine DifferentiableOn.diffContOnCl (hd.mono ?_)
    rw [closure_ball x (by positivity : ε / 4 ≠ 0)]; exact hsub
  exact (convex_ball y (ε / 4)).norm_image_sub_le_of_norm_deriv_le hdx hder
    (mem_ball_self (by positivity)) (mem_ball_iff_norm.2 hw)

theorem differentiableOn_tsum_of_bound {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y] {U : Set X} (hU : IsOpen U)
    {F : ℕ → X → Y} (hF : ∀ k, DifferentiableOn ℂ (F k) U) {u : ℕ → ℝ} (hu : Summable u)
    (hb : ∀ k, ∀ x ∈ U, ‖F k x‖ ≤ u k) : DifferentiableOn ℂ (fun x => ∑' k, F k x) U := by
  intro x hx
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hU x hx
  obtain ⟨r, hr⟩ : ∃ r, r = ε / 2 := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  have hu0 : ∀ k, 0 ≤ u k := fun k => (norm_nonneg _).trans (hb k x hx)
  have hin : ∀ y ∈ ball x r, y ∈ U := fun y hy => hsub (ball_subset_ball (by linarith) hy)
  have hder : ∀ k, ∀ y ∈ ball x r, ‖fderiv ℂ (F k) y‖ ≤ u k / (r / 2) := by
    intro k y hy
    have hyU := hin y hy
    have unit : ∀ v : X, ‖v‖ ≤ 1 → ‖fderiv ℂ (F k) y v‖ ≤ u k / (r / 2) := by
      intro v hv
      have hline : ∀ t : ℂ, ‖t‖ ≤ r / 2 → y + t • v ∈ U := by
        intro t ht
        refine hsub (mem_ball_iff_norm.2 ?_)
        have h1 : ‖t • v‖ ≤ r / 2 := by
          rw [norm_smul]; exact (mul_le_of_le_one_right (norm_nonneg _) hv).trans ht
        rw [show y + t • v - x = (y - x) + t • v by abel]
        have h2 := mem_ball_iff_norm.1 hy
        exact (norm_add_le _ _).trans_lt (by linarith)
      have hcl : DiffContOnCl ℂ (fun t : ℂ => F k (y + t • v)) (ball 0 (r / 2)) := by
        apply DifferentiableOn.diffContOnCl
        rw [closure_ball (0 : ℂ) (by positivity : r / 2 ≠ 0)]
        intro t ht
        have h1 : DifferentiableAt ℂ (fun t : ℂ => y + t • v) t := by fun_prop
        exact (((hF k).differentiableAt (hU.mem_nhds (hline t (by simpa using ht)))).comp t
          h1).differentiableWithinAt
      have hd : HasDerivAt (fun t : ℂ => F k (y + t • v)) (fderiv ℂ (F k) y v) 0 := by
        have h1 : HasDerivAt (fun t : ℂ => y + t • v) v 0 := by
          simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add y
        have h2 : HasFDerivAt (F k) (fderiv ℂ (F k) y) (y + (0 : ℂ) • v) := by
          rw [zero_smul, add_zero]
          exact ((hF k).differentiableAt (hU.mem_nhds hyU)).hasFDerivAt
        exact h2.comp_hasDerivAt (0 : ℂ) h1
      rw [← hd.deriv]
      exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) hcl
        fun t ht => hb k _ (hline t (mem_sphere_zero_iff_norm.1 ht).le)
    have hB : 0 ≤ u k / (r / 2) := div_nonneg (hu0 k) (by positivity)
    refine ContinuousLinearMap.opNorm_le_bound _ hB fun v => ?_
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    have hn : (0 : ℝ) < ‖v‖ := norm_pos_iff.2 hv
    have h1 := unit ((‖v‖ : ℂ)⁻¹ • v) (by
      rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ hn.ne'])
    rw [map_smul, norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_le_iff₀ hn] at h1
    exact h1.trans_eq (mul_comm _ _)
  have hsum0 : Summable fun k => F k x := Summable.of_norm_bounded u hu fun k => hb k x hx
  exact (hasFDerivAt_tsum_of_isPreconnected (hu.div_const (r / 2)) isOpen_ball
    (convex_ball x r).isPreconnected
    (fun k y hy => ((hF k).differentiableAt (hU.mem_nhds (hin y hy))).hasFDerivAt) hder
    (mem_ball_self hr0) hsum0 (mem_ball_self hr0)).differentiableAt.differentiableWithinAt

theorem IsSol.isCoc {θ : Fin m → Fin m → ℂ → ℂ} {v : E} {w : Fin m → ℂ → ℂ} {M : ℝ}
    (h : IsSol D θ v w) (hb : ∀ i j, ∀ z ∈ Wd D i j, ‖θ i j z‖ ≤ M) : IsCoc D θ M := by
  have hσ : ∀ i j, ∀ z ∈ Wd D i j, sig D i j z ∈ Vd := fun i j z hz =>
    ball_subset_ball (by norm_num) hz.2.2
  refine ⟨fun i j z hz => ?_, hb, fun i j k z hij hik => ?_⟩
  · have h1 := hz.2.1
    have hda : DifferentiableAt ℂ (da D i j) z :=
      (Uniq.analyticAt_deriv (sig_analytic D i j h1)).differentiableAt
    have hDs : DifferentiableAt ℂ (fun x => fderiv ℂ (Gm D i j) (x, 0) (0, v)) z := by
      have h4 : DifferentiableAt ℂ (fun x : ℂ => fderiv ℂ (Gm D i j) (x, 0)) z :=
        (G_analytic D i j h1).fderiv.differentiableAt.comp (f := fun x : ℂ => (x, (0 : E))) z
          (differentiableAt_id.prod (differentiableAt_const _))
      exact h4.clm_apply (differentiableAt_const _)
    have hwj : DifferentiableAt ℂ (fun x => w j (sig D i j x)) z :=
      ((h.1 j).differentiableAt (isOpen_ball.mem_nhds (hσ i j z hz))).comp z
        (sig_analytic D i j h1).differentiableAt
    have hwi : DifferentiableAt ℂ (w i) z := (h.1 i).differentiableAt (isOpen_ball.mem_nhds hz.1)
    have hrhs : DifferentiableAt ℂ (fun x => fderiv ℂ (Gm D i j) (x, 0) (0, v) / da D i j x
        + (w j (sig D i j x) / da D i j x - w i x)) z :=
      (hDs.div hda (da_ne_zero D h1)).add ((hwj.div hda (da_ne_zero D h1)).sub hwi)
    refine (hrhs.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [(isOpen_Wd D i j).mem_nhds hz] with x hx
    rw [h.2.2 i j x hx, KS_eq D i j hx.2.1]
    rfl
  · obtain ⟨hy, h6⟩ := Wd_triple D hij hik
    have e : ∀ a b : Fin m, ∀ x ∈ Wd D a b,
        θ a b x = D.KS a b v x + (w b (sig D a b x) / da D a b x - w a x) := fun a b x hx =>
      h.2.2 a b x hx
    have e2 := KS_cocycle D hij.2.1 hy.2.1 v
    have e3 := da_cocycle D hij.2.1 hy.2.1
    have n1 := da_ne_zero D hij.2.1
    have n2 := da_ne_zero D hy.2.1
    rw [e i k z hik, e i j z hij, e j k _ hy, h6, e2, e3]
    field_simp
    ring

section Induction

variable {D} {ρ δ : ℝ} (c : Const D ρ δ) {η : ℕ → ℝ} {x : ℕ → Term E m} {n : ℕ}

theorem Ph_zero (I : Pre D δ η x n) (i : Fin m) {z : ℂ} (hz : z ∈ Vd) {τ : E}
    (hτ : τ ∈ ball (0 : E) 1) : Ph x n i z τ 0 = 0 := by
  refine Finset.sum_eq_zero fun k hk => ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [I.zeroh (Finset.mem_range.1 hk) i z hz τ hτ, smul_zero]
  · rw [zero_pow hk0.ne', zero_smul]

theorem Qf_zero (I : Pre D δ η x n) {τ : E} (hτ : τ ∈ ball (0 : E) 1) : Qf x n τ 0 = 0 := by
  refine Finset.sum_eq_zero fun k hk => ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [I.zerof (Finset.mem_range.1 hk) τ hτ, smul_zero]
  · rw [zero_pow hk0.ne', zero_smul]

theorem Pre.restrict (I : Pre D δ η x n) {k : ℕ} (hk : k ≤ n) : Pre D δ η x k where
  nonneg a ha := I.nonneg a (ha.trans_le hk)
  sum := le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
    fun a ha _ => I.nonneg a (Finset.mem_range.1 ha)) I.sum
  diffh a ha := I.diffh a (ha.trans_le hk)
  difff a ha := I.difff a (ha.trans_le hk)
  boundh a ha := I.boundh a (ha.trans_le hk)
  boundf a ha := I.boundf a (ha.trans_le hk)
  zeroh h := I.zeroh (h.trans_le hk)
  zerof h := I.zerof (h.trans_le hk)
  marked a ha := I.marked a (ha.trans_le hk)
  origin a ha := I.origin a (ha.trans_le hk)

theorem gp_zero (i j : Fin m) {z : ℂ} (hz : z ∈ D.Ω i j) (τ : E) :
    gp D ρ i j z τ 0 = sig D i j z := by
  unfold gp
  rw [mul_zero, zero_smul, g'_central D hz]

include c

theorem gp_diff (i j : Fin m) {z : ℂ} (hz : z ∈ Wd D i j) {τ : E} (hτ : τ ∈ ball (0 : E) 1) :
    DifferentiableAt ℂ (gp D ρ i j z τ) 0 := by
  have h := (gp_facts c hz hτ).1.differentiableAt
    (ball_mem_nhds (0 : ℂ) (div_pos c.s0_pos c.rho_pos))
  have h2 := h.add_const (sig D i j z)
  simpa using h2

/-- The obstructions satisfy the twisted cocycle identity. -/
theorem obstruction_cocycle (I : Inv D ρ δ η x n) (hn : 0 < n) (i j k : Fin m) {z : ℂ}
    (hij : z ∈ Wd D i j) (hik : z ∈ Wd D i k) {τ : E} (hτ : τ ∈ ball (0 : E) 1) :
    cf n (res D ρ x n i k z τ)
      = da D j k (sig D i j z) * cf n (res D ρ x n i j z τ)
        + cf n (res D ρ x n j k (sig D i j z) τ) := by
  have hyW := (Wd_triple D hij hik).1
  obtain ⟨y, hy⟩ : ∃ y, y = sig D i j z := ⟨_, rfl⟩
  rw [← hy] at hyW ⊢
  obtain ⟨y', hy'⟩ : ∃ y' : ℂ → ℂ, y' = gp D ρ i j z τ := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℂ → ℂ, r = res D ρ x n i j z τ := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℂ → ℂ, u = fun l => y' l + Ph x n j (y' l) τ l := ⟨_, rfl⟩
  have hyV : y ∈ Vd := hyW.1
  have hzV : z ∈ Vd := hij.1
  have hy'0 : y' 0 = y := by rw [hy', gp_zero i j hij.2.1, hy]
  have hy'd : DifferentiableAt ℂ y' 0 := hy' ▸ gp_diff c i j hij hτ
  have han : ∀ a b : Fin m, ∀ w ∈ Wd D a b, DifferentiableOn ℂ (res D ρ x n a b w τ) (ball 0 1) :=
    fun a b w hw => res_an c I.toPre a b hw hτ
  have hrd : DifferentiableAt ℂ r 0 :=
    hr ▸ (han i j z hij).differentiableAt (ball_mem_nhds _ one_pos)
  have hr0 : r 0 = 0 := by
    have := I.order i j z hij τ hτ 0 hn
    rwa [cf_zero, ← hr] at this
  have hPid : ∀ i : Fin m, ∀ w : ℂ → ℂ, DifferentiableAt ℂ w 0 → w 0 ∈ Vd →
      DifferentiableAt ℂ (fun l => Ph x n i (w l) τ l) 0 := by
    intro i w hw hwV
    refine DifferentiableAt.sum fun a ha => (differentiableAt_id.pow a).smul ?_
    have h1 : DifferentiableAt ℂ (fun p : ℂ × E => (x a).1 i p.1 p.2) (w 0, τ) :=
      (I.diffh a (Finset.mem_range.1 ha) i).differentiableAt
        ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨hwV, hτ⟩)
    exact h1.comp (f := fun l : ℂ => (w l, τ)) 0 (hw.prod (differentiableAt_const _))
  have hQd : DifferentiableAt ℂ (fun l => Qf x n τ l) 0 :=
    DifferentiableAt.sum fun a _ => (differentiableAt_id.pow a).smul_const _
  have hud : DifferentiableAt ℂ u 0 :=
    hu ▸ hy'd.add (hPid j y' hy'd (by rw [hy'0]; exact hyV))
  have hu0 : u 0 = y := by
    rw [hu]; dsimp only
    rw [hy'0, Ph_zero I.toPre j hyV hτ, add_zero]
  -- the cocycle identity of the approximate solution
  have hPd : DifferentiableAt ℂ (fun l => Ph x n i z τ l) 0 :=
    hPid i (fun _ => z) (differentiableAt_const _) hzV
  have ht1 : Tendsto (fun l => ((z + Ph x n i z τ l, Qf x n τ l) : ℂ × E)) (𝓝 0) (𝓝 (z, 0)) := by
    have h := ((differentiableAt_const z).add hPd).continuousAt.prod hQd.continuousAt
    have e : ((z + Ph x n i z τ 0, Qf x n τ 0) : ℂ × E) = (z, 0) := by
      rw [Ph_zero I.toPre i hzV hτ, Qf_zero I.toPre hτ, add_zero]
    rw [← e]; exact h
  have ht2 : Tendsto (fun l : ℂ => ((z, ((ρ : ℂ) * l) • τ) : ℂ × E)) (𝓝 0) (𝓝 (z, 0)) := by
    have h : ContinuousAt (fun l : ℂ => ((z, ((ρ : ℂ) * l) • τ) : ℂ × E)) 0 :=
      (continuous_const.prod_mk ((continuous_const.mul continuous_id).smul
        continuous_const)).continuousAt
    have e : ((z, ((ρ : ℂ) * 0) • τ) : ℂ × E) = (z, 0) := by rw [mul_zero, zero_smul]
    rw [← e]; exact h
  have hcoc := g_cocycle_ev D hij.2.1 (hy ▸ hyW.2.1 : sig D i j z ∈ D.Ω j k)
  have hid : ∀ᶠ l in 𝓝 (0 : ℂ), res D ρ x n i k z τ l
      = res D ρ x n j k (y' l) τ l
        + (Gm D j k (u l + r l, Qf x n τ l) - Gm D j k (u l, Qf x n τ l)) := by
    filter_upwards [ht1.eventually hcoc, ht2.eventually hcoc] with l h1 h2
    have e1 : Gm D i k (z + Ph x n i z τ l, Qf x n τ l)
        = Gm D j k (Gm D i j (z + Ph x n i z τ l, Qf x n τ l), Qf x n τ l) := h1.1
    have e2 : gp D ρ i k z τ l = gp D ρ j k (y' l) τ l := by rw [hy']; exact h2.2
    have e3 : Gm D i j (z + Ph x n i z τ l, Qf x n τ l) = u l + r l := by
      rw [hu, hr, hy']; unfold res; ring
    unfold res
    rw [e1, e2, e3, hu]
    ring
  -- first error term
  have hB1 : (fun l => Gm D j k (u l + r l, Qf x n τ l) - Gm D j k (u l, Qf x n τ l)
      - da D j k y * r l) =O[𝓝 0] fun l : ℂ => l ^ (n + 1) := by
    obtain ⟨L, ε, hL, hε, hlip⟩ := lip_second (G_analytic D j k hyW.2.1)
    obtain ⟨U, hU⟩ : ∃ U : ℂ → ℂ × E, U = fun l => (u l + r l, Qf x n τ l) := ⟨_, rfl⟩
    obtain ⟨W, hW⟩ : ∃ W : ℂ → ℂ × E, W = fun l => (u l, Qf x n τ l) := ⟨_, rfl⟩
    have hU0 : U 0 = (y, 0) := by
      rw [hU]; dsimp only; rw [hu0, hr0, add_zero, Qf_zero I.toPre hτ]
    have hW0 : W 0 = (y, 0) := by
      rw [hW]; dsimp only; rw [hu0, Qf_zero I.toPre hτ]
    have hUd : DifferentiableAt ℂ U 0 := hU ▸ (hud.add hrd).prod hQd
    have hWd : DifferentiableAt ℂ W 0 := hW ▸ hud.prod hQd
    have hUO : (fun l => U l - (y, 0)) =O[𝓝 0] fun l : ℂ => l := by
      have h := hUd.hasFDerivAt.isBigO_sub
      simp only [hU0, sub_zero] at h
      exact h
    have hWO : (fun l => W l - (y, 0)) =O[𝓝 0] fun l : ℂ => l := by
      have h := hWd.hasFDerivAt.isBigO_sub
      simp only [hW0, sub_zero] at h
      exact h
    have hrO : r =O[𝓝 0] fun l : ℂ => l ^ n := by
      have hd : DifferentiableOn ℂ r (ball 0 (1 / 2)) :=
        hr ▸ (han i j z hij).mono (ball_subset_ball (by norm_num))
      have hsub : closedBall (0 : ℂ) (1 / 2) ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
      obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).exists_bound_of_continuousOn
        (f := r) (hr ▸ (han i j z hij).continuousOn.mono hsub)
      have h := isBigO_of_cf (C := C) (by norm_num : (0 : ℝ) < 1 / 2) hd
        (fun l hl => hC l (ball_subset_closedBall hl))
        (fun a ha => hr ▸ I.order i j z hij τ hτ a ha)
      refine Asymptotics.IsBigO.of_bound (2 * C * (2 / (1 / 2)) ^ n) (h.mono fun l hl => ?_)
      rw [norm_pow]; exact hl
    have hmax : (fun l => ‖U l - (y, 0)‖ + ‖W l - (y, 0)‖) =O[𝓝 0] fun l : ℂ => l :=
      hUO.norm_left.add hWO.norm_left
    have hprod := hmax.mul hrO.norm_left
    have hUt : Tendsto U (𝓝 0) (𝓝 (y, 0)) := hU0 ▸ hUd.continuousAt
    have hWt : Tendsto W (𝓝 0) (𝓝 (y, 0)) := hW0 ▸ hWd.continuousAt
    refine (Asymptotics.IsBigO.of_bound L ?_).trans
      (hprod.congr_right fun l => (pow_succ' l n).symm)
    filter_upwards [hUt.eventually (ball_mem_nhds _ hε), hWt.eventually (ball_mem_nhds _ hε)]
      with l h1 h2
    have h3 := hlip _ h1 _ h2
    have e1 : U l - W l = (r l, 0) := by
      rw [hU, hW]; dsimp only
      rw [Prod.mk_sub_mk, add_sub_cancel_left, sub_self]
    have e2 : fderiv ℂ (Gm D j k) (y, 0) (r l, 0) = da D j k y * r l := by
      rw [fderiv_G_apply D j k hyW.2.1, map_zero, add_zero, mul_comm]
    have e3 : ‖((r l, 0) : ℂ × E)‖ = ‖r l‖ := by
      rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
    rw [e1, e2, e3] at h3
    have e4 : Gm D j k (u l + r l, Qf x n τ l) - Gm D j k (u l, Qf x n τ l)
        = Gm D j k (U l) - Gm D j k (W l) := by rw [hU, hW]
    rw [e4]
    refine h3.trans ?_
    rw [Real.norm_of_nonneg (mul_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
      (norm_nonneg _)), mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) hL
    exact max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)
  -- second error term
  have hB2 : (fun l => res D ρ x n j k (y' l) τ l - res D ρ x n j k y τ l)
      =O[𝓝 0] fun l : ℂ => l ^ (n + 1) := by
    obtain ⟨ε0, hε0, hb0⟩ := Metric.isOpen_iff.1 (isOpen_Wd D j k) y hyW
    obtain ⟨ε, hε⟩ : ∃ ε, ε = min (ε0 / 2) (1 / 2) := ⟨_, rfl⟩
    have hε' : 0 < ε := by rw [hε]; exact lt_min (by positivity) (by norm_num)
    have hsub : closedBall y ε ⊆ Wd D j k := fun w hw => hb0 (mem_ball.2
      ((mem_closedBall.1 hw).trans_lt (by
        have : ε ≤ ε0 / 2 := by rw [hε]; exact min_le_left _ _
        linarith)))
    have hsub' : closedBall (0 : ℂ) ε ⊆ ball 0 1 := closedBall_subset_ball (by
      have : ε ≤ 1 / 2 := by rw [hε]; exact min_le_right _ _
      linarith)
    have hjoint : DifferentiableOn ℂ (fun p : ℂ × ℂ => res D ρ x n j k p.1 τ p.2)
        (Wd D j k ×ˢ ball 0 1) := by
      intro p hp
      have h1 := (res_diff c I.toPre j k).differentiableAt
        (((isOpen_Wd D j k).prod isOpen_ball).prod isOpen_ball |>.mem_nhds
          (show (((p.1, τ), p.2) : (ℂ × E) × ℂ) ∈ (Wd D j k ×ˢ ball 0 1) ×ˢ ball 0 1 from
            ⟨⟨hp.1, hτ⟩, hp.2⟩))
      exact (h1.comp (f := fun p : ℂ × ℂ => (((p.1, τ), p.2) : (ℂ × E) × ℂ)) p
        ((differentiableAt_fst.prod (differentiableAt_const _)).prod
          differentiableAt_snd)).differentiableWithinAt
    obtain ⟨C, hC⟩ := ((isCompact_closedBall y ε).prod
      (isCompact_closedBall (0 : ℂ) ε)).exists_bound_of_continuousOn
      (f := fun p : ℂ × ℂ => res D ρ x n j k p.1 τ p.2)
      (hjoint.continuousOn.mono (prod_mono hsub hsub'))
    have hC0 : 0 ≤ C := (norm_nonneg _).trans
      (hC (y, 0) ⟨mem_closedBall_self hε'.le, mem_closedBall_self hε'.le⟩)
    have huni : ∀ l : ℂ, ‖l‖ ≤ ε / 4 → ∀ w ∈ ball y ε,
        ‖res D ρ x n j k w τ l‖ ≤ 2 * C * (2 * ‖l‖ / ε) ^ n := by
      intro l hl w hw
      have hwW := hsub (ball_subset_closedBall hw)
      exact norm_le_of_cf_eq_zero hε' ((han j k w hwW).mono
        ((ball_subset_closedBall).trans hsub'))
        (fun a ha => hC (w, a) ⟨ball_subset_closedBall hw, ball_subset_closedBall ha⟩)
        (fun a ha => I.order j k w hwW τ hτ a ha) hl
    have hyO : (fun l => y' l - y) =O[𝓝 0] fun l : ℂ => l := by
      have h := hy'd.hasFDerivAt.isBigO_sub
      simp only [hy'0, sub_zero] at h
      exact h
    have hprod := (Asymptotics.isBigO_refl (fun l : ℂ => l ^ n) (𝓝 0)).norm_left.mul
      hyO.norm_left
    refine (Asymptotics.IsBigO.of_bound (2 * C * (2 / ε) ^ n / (ε / 4)) ?_).trans
      (hprod.congr_right fun l => (pow_succ l n).symm)
    have hyt : Tendsto y' (𝓝 0) (𝓝 y) := hy'0 ▸ hy'd.continuousAt
    filter_upwards [closedBall_mem_nhds (0 : ℂ) (show (0 : ℝ) < ε / 4 by positivity),
      closedBall_mem_nhds (0 : ℂ) (show (0 : ℝ) < ε by exact hε'),
      hyt.eventually (ball_mem_nhds y (show (0 : ℝ) < ε / 4 by positivity))] with l h1 h2 h3
    have hl4 := mem_closedBall_zero_iff.1 h1
    have hl1 : l ∈ ball (0 : ℂ) 1 := hsub' h2
    have hdw : DifferentiableOn ℂ (fun w => res D ρ x n j k w τ l) (ball y ε) := by
      intro w hw
      have hwW := hsub (ball_subset_closedBall hw)
      have h4 := hjoint.differentiableAt (((isOpen_Wd D j k).prod isOpen_ball).mem_nhds
        (show ((w, l) : ℂ × ℂ) ∈ Wd D j k ×ˢ ball 0 1 from ⟨hwW, hl1⟩))
      exact (h4.comp (f := fun w : ℂ => ((w, l) : ℂ × ℂ)) w
        (differentiableAt_id.prod (differentiableAt_const _))).differentiableWithinAt
    have h5 := lip_of_bounded hε' hdw (huni l hl4) (mem_ball_iff_norm.1 h3)
    refine h5.trans_eq ?_
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)), norm_pow]
    have e : (2 * ‖l‖ / ε) ^ n = (2 / ε) ^ n * ‖l‖ ^ n := by
      rw [← mul_pow]; congr 1; ring
    rw [e]; ring
  obtain ⟨E', hE'⟩ : ∃ E' : ℂ → ℂ, E' = fun l => res D ρ x n i k z τ l
      - res D ρ x n j k y τ l - da D j k y * r l := ⟨_, rfl⟩
  have hikan : AnalyticAt ℂ (res D ρ x n i k z τ) 0 :=
    (han i k z hik).analyticAt (ball_mem_nhds _ one_pos)
  have hjkan : AnalyticAt ℂ (res D ρ x n j k y τ) 0 :=
    (han j k y hyW).analyticAt (ball_mem_nhds _ one_pos)
  have hran : AnalyticAt ℂ r 0 := hr ▸ (han i j z hij).analyticAt (ball_mem_nhds _ one_pos)
  have haran : AnalyticAt ℂ (fun l => da D j k y * r l) 0 := analyticAt_const.mul hran
  have hE'an : AnalyticAt ℂ E' 0 := hE' ▸ (hikan.sub hjkan).sub haran
  have hE'O : E' =O[𝓝 0] fun l : ℂ => l ^ (n + 1) := by
    refine (hB2.add hB1).congr' ?_ EventuallyEq.rfl
    filter_upwards [hid] with l hl
    rw [hE']; dsimp only; rw [hl]; ring
  have hE'0 : cf n E' = 0 := by
    obtain ⟨C, hC⟩ := hE'O.bound
    refine cf_eq_zero_of_bound hE'an (C := C) (M := n + 1) (hC.mono fun l hl => ?_)
      (Nat.lt_succ_self n)
    rwa [norm_pow] at hl
  have hmul : cf n (fun l => da D j k y * r l) = da D j k y * cf n r := by
    have h := cf_clm ((ContinuousLinearMap.id ℂ ℂ).smulRight (da D j k y)) hran n
    simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul] at h
    simp only [mul_comm (da D j k y)]
    exact h
  have e : res D ρ x n i k z τ = fun l => (res D ρ x n j k y τ l + da D j k y * r l) + E' l := by
    funext l; rw [hE']; ring
  have hsum : AnalyticAt ℂ (fun l => res D ρ x n j k y τ l + da D j k y * r l) 0 :=
    hjkan.add haran
  rw [e, cf_add hsum hE'an, cf_add hjkan haran, hE'0, hmul, ← hr]
  ring

set_option maxHeartbeats 1600000 in
/-- The induction step. -/
theorem step (hL : D.LinearSolvable) (I : Inv D ρ δ η x n) (hx : x n = solve D (th D ρ x n)) :
    ∃ η', Inv D ρ δ η' x (n + 1) := by
  obtain ⟨β, hβ0, hβs, hβ⟩ := main_maj c I.toPre
  have hA0 : 0 ≤ c.A := zero_le_one.trans c.A_one
  have hbr : ∀ i j, ∀ z : ℂ, ∀ τ : E, ∀ k,
      AnalyticAt ℂ (fun l : ℂ => ∑ a ∈ Finset.range n, l ^ a • br D x a i j z τ) 0 ∧
      cf k (fun l : ℂ => ∑ a ∈ Finset.range n, l ^ a • br D x a i j z τ)
        = if k < n then br D x k i j z τ else 0 := by
    intro i j z τ k
    have h := cf_sum (Finset.range n) (fn := fun a (l : ℂ) => l ^ a • br D x a i j z τ)
      (fun a _ => (analyticAt_id.pow a).smul analyticAt_const) k
    refine ⟨h.1, h.2.trans ?_⟩
    simp only [cf_pow_smul, Finset.sum_ite_eq, Finset.mem_range]
  have hR : ∀ k ≤ n, ∀ i j, ∀ z ∈ Wd D i j, ∀ τ ∈ ball (0 : E) 1,
      ‖cf k (res D ρ x k i j z τ)‖ ≤ β k := by
    intro k hk i j z hz τ hτ
    have h := hβ i j z hz τ hτ k
    have han : AnalyticAt ℂ (res D ρ x n i j z τ) 0 :=
      (res_an c I.toPre i j hz hτ).analyticAt (ball_mem_nhds _ one_pos)
    rw [cf_sub han (hbr i j z τ k).1, (hbr i j z τ k).2] at h
    rcases hk.lt_or_eq with hk | rfl
    · rw [if_pos hk, I.order i j z hz τ hτ k hk, zero_sub, norm_neg] at h
      have e := I.eqn k hk i j z hz τ hτ
      rw [eq_neg_of_add_eq_zero_left e, norm_neg]; exact h
    · rwa [if_neg (lt_irrefl _), sub_zero] at h
  have hθb : ∀ k ≤ n, ∀ i j, ∀ z ∈ Wd D i j, ∀ τ ∈ ball (0 : E) 1,
      ‖th D ρ x k i j z τ‖ ≤ c.A * β k := by
    intro k hk i j z hz τ hτ
    unfold th
    rw [div_eq_mul_inv, norm_mul, mul_comm]
    exact mul_le_mul (c.bounds i j z (Wd_sub_Kc D i j hz)).1 (hR k hk i j z hz τ hτ)
      (norm_nonneg _) hA0
  have hθd : ∀ i j, DifferentiableOn ℂ (fun p : ℂ × E => th D ρ x n i j p.1 p.2)
      (Wd D i j ×ˢ ball 0 1) := by
    intro i j p hp
    have h1 := differentiableOn_cf ((isOpen_Wd D i j).prod isOpen_ball)
      (F := fun q : (ℂ × E) × ℂ => res D ρ x n i j q.1.1 q.1.2 q.2) (res_diff c I.toPre i j) n
    have h2 := h1.differentiableAt (((isOpen_Wd D i j).prod isOpen_ball).mem_nhds hp)
    have hda : DifferentiableAt ℂ (fun p : ℂ × E => da D i j p.1) p :=
      (Uniq.analyticAt_deriv (sig_analytic D i j hp.1.2.1)).differentiableAt.comp p
        differentiableAt_fst
    have h3 : DifferentiableAt ℂ (fun p : ℂ × E => th D ρ x n i j p.1 p.2) p := by
      have e : (fun p : ℂ × E => th D ρ x n i j p.1 p.2)
          = fun q => cf n (fun l => res D ρ x n i j q.1 q.2 l) * (da D i j q.1)⁻¹ := by
        funext q; unfold th; rw [div_eq_mul_inv]
      rw [e]
      refine DifferentiableAt.mul h2 (DifferentiableAt.inv hda ?_)
      exact da_ne_zero D hp.1.2.1
    exact h3.differentiableWithinAt
  have hθ0 : n = 0 → ∀ i j, ∀ z ∈ Wd D i j, ∀ τ ∈ ball (0 : E) 1, th D ρ x n i j z τ = 0 := by
    intro hn i j z hz τ _
    subst hn
    unfold th
    rw [cf_zero]
    have e : res D ρ x 0 i j z τ 0 = 0 := by
      unfold res Ph Qf
      simp only [Finset.range_zero, Finset.sum_empty, add_zero, sub_zero]
      rw [gp_zero i j hz.2.1]
      exact sub_self _
    rw [e, zero_div]
  have hcoc : ∀ τ ∈ ball (0 : E) 1,
      IsCoc D (fun i j z => th D ρ x n i j z τ) (c.A * β n) := by
    intro τ hτ
    refine ⟨fun i j z hz => ?_, fun i j z hz => hθb n le_rfl i j z hz τ hτ,
      fun i j k z hij hik => ?_⟩
    · have h1 := (hθd i j).differentiableAt (((isOpen_Wd D i j).prod isOpen_ball).mem_nhds
        (show ((z, τ) : ℂ × E) ∈ Wd D i j ×ˢ ball 0 1 from ⟨hz, hτ⟩))
      exact (h1.comp (f := fun z : ℂ => ((z, τ) : ℂ × E)) z
        (differentiableAt_id.prod (differentiableAt_const _))).differentiableWithinAt
    · have hy := (Wd_triple D hij hik).1
      dsimp only
      rcases Nat.eq_zero_or_pos n with hn | hn
      · rw [hθ0 hn i k z hik τ hτ, hθ0 hn i j z hij τ hτ, hθ0 hn j k _ hy τ hτ, zero_div,
          add_zero]
      · unfold th
        rw [obstruction_cocycle c I hn i j k hij hik hτ, da_cocycle D hij.2.1 hy.2.1]
        have n1 := da_ne_zero D hij.2.1
        have n2 := da_ne_zero D hy.2.1
        field_simp
        ring
  have hgood : ∃ q, Good D (th D ρ x n) q := by
    obtain ⟨C, -, hpar⟩ := exists_sol_param D hL
    obtain ⟨v, w, h1, h2, h3⟩ := hpar (c.A * β n) (th D ρ x n) (mul_nonneg hA0 (hβ0 n)) hθd hcoc
    exact ⟨(v, w), fun τ hτ => (h1 τ hτ).1, h2, h3⟩
  obtain ⟨v, w, hsolv, hvd, hwd, hx1, hx2⟩ : ∃ (v : E → E) (w : Fin m → ℂ → E → ℂ),
      (∀ τ ∈ ball (0 : E) 1, IsSol D (fun i j z => th D ρ x n i j z τ) (v τ)
        (fun i z => w i z τ)) ∧ DifferentiableOn ℂ v (ball 0 1) ∧
      (∀ i, DifferentiableOn ℂ (fun p : ℂ × E => w i p.1 p.2) (Vd ×ˢ ball 0 1)) ∧
      (x n).1 = w ∧ (x n).2 = fun τ => -v τ := by
    have e : x n = (hgood.choose.2, fun τ => -hgood.choose.1 τ) := by
      rw [hx, solve, dif_pos hgood]
    exact ⟨hgood.choose.1, hgood.choose.2, hgood.choose_spec.1, hgood.choose_spec.2.1,
      hgood.choose_spec.2.2, by rw [e], by rw [e]⟩
  -- the equation satisfied by all terms up to degree `n`
  have hsol : ∀ k, k < n + 1 → ∀ τ ∈ ball (0 : E) 1,
      IsSol D (fun i j z => th D ρ x k i j z τ) (-(x k).2 τ) (fun i z => (x k).1 i z τ) := by
    intro k hk τ hτ
    rcases (Nat.lt_succ_iff.1 hk).lt_or_eq with hk | rfl
    · refine ⟨fun i z hz => ?_, fun i hi => I.marked k hk i hi τ hτ, fun i j z hz => ?_⟩
      · have h1 := (I.diffh k hk i).differentiableAt ((isOpen_ball.prod isOpen_ball).mem_nhds
          (show ((z, τ) : ℂ × E) ∈ Vd ×ˢ ball 0 1 from ⟨hz, hτ⟩))
        exact (h1.comp (f := fun z : ℂ => ((z, τ) : ℂ × E)) z
          (differentiableAt_id.prod (differentiableAt_const _))).differentiableWithinAt
      · have e := I.eqn k hk i j z hz τ hτ
        have n1 := da_ne_zero D hz.2.1
        have e2 : D.g i j z 0 = sig D i j z := rfl
        have e3 : deriv (fun x => D.g i j x 0) z = da D i j z := rfl
        unfold th
        dsimp only
        rw [eq_neg_of_add_eq_zero_left e, KS_eq D i j hz.2.1]
        simp only [CousinDatum.δ, e2, e3, br, map_neg]
        field_simp
        ring
    · have e : -(x k).2 τ = v τ := by rw [hx2]; exact neg_neg _
      rw [e, hx1]
      exact hsolv τ hτ
  have hbounds : ∀ k, k < n + 1 → ∀ τ ∈ ball (0 : E) 1,
      ‖(x k).2 τ‖ ≤ c.CL * (c.A * β k) ∧
        ∀ i, ∀ z ∈ Vd, ‖(x k).1 i z τ‖ ≤ c.CL * (c.A * β k) := by
    intro k hk τ hτ
    have hk' := Nat.lt_succ_iff.1 hk
    have h := hsol k hk τ hτ
    have h2 := c.sol (c.A * β k) _ _ _ (mul_nonneg hA0 (hβ0 k))
      (h.isCoc D fun i j z hz => hθb k hk' i j z hz τ hτ) h
    rwa [norm_neg] at h2
  obtain ⟨η', hη'⟩ : ∃ η' : ℕ → ℝ, η' = fun k => c.CL * (c.A * β k) := ⟨_, rfl⟩
  have hη0 : ∀ k, 0 ≤ η' k := fun k => by
    rw [hη']; exact mul_nonneg c.CL_pos.le (mul_nonneg hA0 (hβ0 k))
  have hηs : ∑ k ∈ Finset.range (n + 1), η' k ≤ δ := by
    rw [hη', ← Finset.mul_sum, ← Finset.mul_sum, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hβs (n + 1)) (mul_nonneg c.CL_pos.le hA0)).trans c.closes
  have split : ∀ k, k < n + 1 → k < n ∨ k = n := fun k hk => (Nat.lt_succ_iff.1 hk).lt_or_eq
  have hzero : n = 0 → ∀ τ ∈ ball (0 : E) 1, v τ = 0 ∧ ∀ i, ∀ z ∈ Vd, w i z τ = 0 := by
    intro hn τ hτ
    exact sol_unique D hL ((hsolv τ hτ).congr D fun i j z hz => hθ0 hn i j z hz τ hτ)
  have horigin : (∀ i, ∀ z ∈ Vd, w i z 0 = 0) ∧ v 0 = 0 := by
    have h0 : (0 : E) ∈ ball (0 : E) 1 := mem_ball_self one_pos
    have hθz : ∀ i j, ∀ z ∈ Wd D i j, th D ρ x n i j z 0 = 0 := by
      intro i j z hz
      have hσ : sig D i j z ∈ Vd := ball_subset_ball (by norm_num) hz.2.2
      have e : res D ρ x n i j z 0 = fun _ => 0 := by
        funext l
        have e1 : Ph x n i z 0 l = 0 := Finset.sum_eq_zero fun a ha => by
          rw [(I.origin a (Finset.mem_range.1 ha)).1 i z hz.1, smul_zero]
        have e2 : Qf x n (0 : E) l = 0 := Finset.sum_eq_zero fun a ha => by
          rw [(I.origin a (Finset.mem_range.1 ha)).2, smul_zero]
        have e3 : gp D ρ i j z 0 l = sig D i j z := by
          unfold gp; rw [smul_zero, g'_central D hz.2.1]
        have e4 : Ph x n j (sig D i j z) 0 l = 0 := Finset.sum_eq_zero fun a ha => by
          rw [(I.origin a (Finset.mem_range.1 ha)).1 j _ hσ, smul_zero]
        unfold res
        rw [e1, e2, e3, e4, add_zero, sub_zero]
        exact sub_self _
      unfold th
      rw [e, cf_const]
      simp
    obtain ⟨a, b⟩ := sol_unique D hL ((hsolv 0 h0).congr D hθz)
    exact ⟨b, a⟩
  have P : Pre D δ η' x (n + 1) := by
    refine ⟨fun k _ => hη0 k, hηs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk i
      rcases split k hk with h | h
      · exact I.diffh k h i
      · rw [h, hx1]; exact hwd i
    · intro k hk
      rcases split k hk with h | h
      · exact I.difff k h
      · rw [h, hx2]; exact hvd.neg
    · intro k hk i z hz τ hτ
      rw [hη']; exact (hbounds k hk τ hτ).2 i z hz
    · intro k hk τ hτ
      rw [hη']; exact (hbounds k hk τ hτ).1
    · intro _ i z hz τ hτ
      rcases Nat.eq_zero_or_pos n with hn | hn
      · have e : (x 0).1 = w := by rw [← hn]; exact hx1
        rw [e]; exact (hzero hn τ hτ).2 i z hz
      · exact I.zeroh hn i z hz τ hτ
    · intro _ τ hτ
      rcases Nat.eq_zero_or_pos n with hn | hn
      · have e : (x 0).2 = fun τ => -v τ := by rw [← hn]; exact hx2
        rw [e]; dsimp only; rw [(hzero hn τ hτ).1, neg_zero]
      · exact I.zerof hn τ hτ
    · intro k hk i hi τ hτ
      exact (hsol k hk τ hτ).2.1 i hi
    · intro k hk
      rcases split k hk with h | h
      · exact I.origin k h
      · rw [h, hx1, hx2]
        exact ⟨horigin.1, by dsimp only; rw [horigin.2, neg_zero]⟩
  have heqn : ∀ k < n + 1, ∀ i j, ∀ z ∈ Wd D i j, ∀ τ ∈ ball (0 : E) 1,
      cf k (res D ρ x k i j z τ) + br D x k i j z τ = 0 := by
    intro k hk i j z hz τ hτ
    have h := (hsol k hk τ hτ).2.2 i j z hz
    have n1 := da_ne_zero D hz.2.1
    have e2 : D.g i j z 0 = sig D i j z := rfl
    have e3 : deriv (fun x => D.g i j x 0) z = da D i j z := rfl
    unfold th at h
    rw [KS_eq D i j hz.2.1] at h
    simp only [CousinDatum.δ, e2, e3, map_neg] at h
    rw [div_eq_iff n1] at h
    rw [h]
    unfold br
    field_simp
    ring
  refine ⟨η', P, heqn, fun i j z hz τ hτ k hk => ?_⟩
  have hzV : z ∈ Vd := hz.1
  have hσ : sig D i j z ∈ Vd := ball_subset_ball (by norm_num) hz.2.2
  have h0mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have han1 : AnalyticAt ℂ (res D ρ x (n + 1) i j z τ) 0 :=
    (res_an c P i j hz hτ).analyticAt (ball_mem_nhds _ one_pos)
  have han : AnalyticAt ℂ (res D ρ x n i j z τ) 0 :=
    (res_an c I.toPre i j hz hτ).analyticAt (ball_mem_nhds _ one_pos)
  rcases Nat.eq_zero_or_pos n with hn | hn
  · have hk0 : k = 0 := by omega
    subst hk0
    rw [cf_zero]
    unfold res
    rw [Ph_zero P i hzV hτ, Qf_zero P hτ, gp_zero i j hz.2.1, Ph_zero P j hσ hτ, add_zero,
      sub_zero]
    exact sub_self _
  obtain ⟨b, hb⟩ : ∃ b, b = br D x n i j z τ := ⟨_, rfl⟩
  obtain ⟨Er, hEr⟩ : ∃ Er : ℂ → ℂ, Er = fun l => res D ρ x (n + 1) i j z τ l
      - res D ρ x n i j z τ l - l ^ n • b := ⟨_, rfl⟩
  have hban : AnalyticAt ℂ (fun l : ℂ => l ^ n • b) 0 := (analyticAt_id.pow n).smul analyticAt_const
  have hEran : AnalyticAt ℂ Er 0 := hEr ▸ (han1.sub han).sub hban
  have hErO : Er =O[𝓝 0] fun l : ℂ => l ^ (n + 1) := by
    obtain ⟨a, ha⟩ : ∃ a : ℂ → ℂ × E, a = fun l => (z + Ph x n i z τ l, Qf x n τ l) := ⟨_, rfl⟩
    obtain ⟨e, he⟩ : ∃ e : ℂ × E, e = ((x n).1 i z τ, (x n).2 τ) := ⟨_, rfl⟩
    obtain ⟨h, hh⟩ : ∃ h : ℂ → ℂ, h = fun q => (x n).1 j q τ := ⟨_, rfl⟩
    have ha0 : a 0 = (z, 0) := by
      rw [ha]; dsimp only
      rw [Ph_zero I.toPre i hzV hτ, Qf_zero I.toPre hτ, add_zero]
    have had : DifferentiableAt ℂ a 0 := by
      rw [ha]
      refine ((differentiableAt_const z).add ?_).prod ?_
      · refine DifferentiableAt.sum fun q _ => (differentiableAt_id.pow q).smul_const _
      · exact DifferentiableAt.sum fun q _ => (differentiableAt_id.pow q).smul_const _
    have haO : (fun l => a l - (z, 0)) =O[𝓝 0] fun l : ℂ => l := by
      have h1 := had.hasFDerivAt.isBigO_sub
      simp only [ha0, sub_zero] at h1
      exact h1
    have heO : (fun l : ℂ => l ^ n • e) =O[𝓝 0] fun l : ℂ => l ^ n := by
      refine Asymptotics.IsBigO.of_bound ‖e‖ (Eventually.of_forall fun l => ?_)
      rw [norm_smul, mul_comm]
    have heO1 : (fun l : ℂ => l ^ n • e) =O[𝓝 0] fun l : ℂ => l := by
      refine heO.trans (Asymptotics.IsBigO.of_bound 1 ?_)
      filter_upwards [closedBall_mem_nhds (0 : ℂ) one_pos] with l hl
      rw [one_mul, norm_pow]
      exact pow_le_of_le_one (norm_nonneg _) (mem_closedBall_zero_iff.1 hl) (by omega)
    obtain ⟨L, ε, hL0, hε, hlip⟩ := lip_second (G_analytic D i j hz.2.1)
    have hpart1 : (fun l => Gm D i j (a l + l ^ n • e) - Gm D i j (a l)
        - fderiv ℂ (Gm D i j) (z, 0) (l ^ n • e)) =O[𝓝 0] fun l : ℂ => l ^ (n + 1) := by
      have hmax : (fun l => ‖a l + l ^ n • e - (z, 0)‖ + ‖a l - (z, 0)‖) =O[𝓝 0]
          fun l : ℂ => l := by
        have h1 : (fun l => a l + l ^ n • e - (z, 0)) =O[𝓝 0] fun l : ℂ => l := by
          refine (haO.add heO1).congr_left fun l => ?_
          abel
        exact h1.norm_left.add haO.norm_left
      have hprod := hmax.mul heO.norm_left
      have hat : Tendsto a (𝓝 0) (𝓝 (z, 0)) := ha0 ▸ had.continuousAt
      have hat2 : Tendsto (fun l => a l + l ^ n • e) (𝓝 0) (𝓝 (z, 0)) := by
        have h1 := hat.add (((continuous_pow n).smul continuous_const).tendsto
          (f := fun l : ℂ => l ^ n • e) 0)
        rwa [zero_pow (by omega : n ≠ 0), zero_smul, add_zero] at h1
      refine (Asymptotics.IsBigO.of_bound L ?_).trans
        (hprod.congr_right fun l => (pow_succ' l n).symm)
      filter_upwards [hat2.eventually (ball_mem_nhds _ hε), hat.eventually (ball_mem_nhds _ hε)]
        with l h1 h2
      have h3 := hlip _ h1 _ h2
      rw [add_sub_cancel_left] at h3
      refine h3.trans ?_
      rw [Real.norm_of_nonneg (mul_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
        (norm_nonneg _)), mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) hL0
      exact max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)
    have hpart2 : (fun l => l ^ n * (h (gp D ρ i j z τ l) - h (sig D i j z))) =O[𝓝 0]
        fun l : ℂ => l ^ (n + 1) := by
      have hhd : DifferentiableAt ℂ h (sig D i j z) := by
        have h1 := (P.diffh n (Nat.lt_succ_self n) j).differentiableAt
          ((isOpen_ball.prod isOpen_ball).mem_nhds
            (show ((sig D i j z, τ) : ℂ × E) ∈ Vd ×ˢ ball 0 1 from ⟨hσ, hτ⟩))
        rw [hh]
        exact h1.comp (f := fun q : ℂ => ((q, τ) : ℂ × E)) (sig D i j z)
          (differentiableAt_id.prod (differentiableAt_const _))
      have hcd : DifferentiableAt ℂ (fun l => h (gp D ρ i j z τ l)) 0 := by
        have h1 : DifferentiableAt ℂ h (gp D ρ i j z τ 0) := by
          rw [gp_zero i j hz.2.1]; exact hhd
        exact h1.comp 0 (gp_diff c i j hz hτ)
      have h2 : (fun l => h (gp D ρ i j z τ l) - h (sig D i j z)) =O[𝓝 0] fun l : ℂ => l := by
        have h3 := hcd.hasFDerivAt.isBigO_sub
        simp only [gp_zero i j hz.2.1, sub_zero] at h3
        exact h3
      exact ((Asymptotics.isBigO_refl (fun l : ℂ => l ^ n) (𝓝 0)).mul h2).congr_right
        fun l => (pow_succ l n).symm
    refine (hpart1.sub hpart2).congr_left fun l => ?_
    have e1 : res D ρ x (n + 1) i j z τ l = Gm D i j (a l + l ^ n • e) - gp D ρ i j z τ l
        - (Ph x n j (gp D ρ i j z τ l) τ l + l ^ n * h (gp D ρ i j z τ l)) := by
      have e2 : ((z + Ph x (n + 1) i z τ l, Qf x (n + 1) τ l) : ℂ × E) = a l + l ^ n • e := by
        rw [ha, he]
        unfold Ph Qf
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        dsimp only
        rw [Prod.smul_mk, Prod.mk_add_mk, add_assoc]
      have e3 : Ph x (n + 1) j (gp D ρ i j z τ l) τ l
          = Ph x n j (gp D ρ i j z τ l) τ l + l ^ n * h (gp D ρ i j z τ l) := by
        rw [hh]; unfold Ph; rw [Finset.sum_range_succ]; rfl
      unfold res
      rw [e2, e3]
    have e4 : res D ρ x n i j z τ l = Gm D i j (a l) - gp D ρ i j z τ l
        - Ph x n j (gp D ρ i j z τ l) τ l := by rw [ha]; rfl
    have e5 : fderiv ℂ (Gm D i j) (z, 0) (l ^ n • e) = l ^ n • b + l ^ n * h (sig D i j z) := by
      rw [map_smul, he, fderiv_G_apply D i j hz.2.1, hb, hh]
      unfold br
      dsimp only
      simp only [smul_eq_mul]
      ring
    rw [hEr]
    dsimp only
    rw [e1, e4, e5]
    ring
  have hEr0 : cf k Er = 0 := by
    obtain ⟨C, hC⟩ := hErO.bound
    refine cf_eq_zero_of_bound hEran (C := C) (M := n + 1) (hC.mono fun l hl => ?_) hk
    rwa [norm_pow] at hl
  have e : res D ρ x (n + 1) i j z τ
      = fun l => (res D ρ x n i j z τ l + l ^ n • b) + Er l := by
    funext l; rw [hEr]; ring
  have hsum : AnalyticAt ℂ (fun l => res D ρ x n i j z τ l + l ^ n • b) 0 := han.add hban
  rw [e, cf_add hsum hEran, cf_add han hban, hEr0, add_zero, cf_pow_smul]
  rcases (Nat.lt_succ_iff.1 hk).lt_or_eq with hk | rfl
  · rw [if_neg hk.ne, add_zero, I.order i j z hz τ hτ k hk]
  · rw [if_pos rfl, hb]
    exact heqn k (Nat.lt_succ_self k) i j z hz τ hτ

theorem exists_inv (hL : D.LinearSolvable) (n : ℕ) : ∃ η, Inv D ρ δ η (seq D ρ) n := by
  induction n with
  | zero =>
    have h : ∀ k : ℕ, ¬ k < 0 := fun k => Nat.not_lt_zero k
    refine ⟨0, ⟨fun k hk => (h k hk).elim, by simpa using c.delta_nonneg,
      fun k hk => (h k hk).elim, fun k hk => (h k hk).elim, fun k hk => (h k hk).elim,
      fun k hk => (h k hk).elim, fun hk => (h 0 hk).elim, fun hk => (h 0 hk).elim,
      fun k hk => (h k hk).elim, fun k hk => (h k hk).elim⟩, fun k hk => (h k hk).elim,
      fun _ _ _ _ _ _ k hk => (h k hk).elim⟩
  | succ n ih =>
    obtain ⟨η, I⟩ := ih
    exact step c hL I (seq_eq D ρ n)

end Induction

/-! ### Convergence -/

set_option maxHeartbeats 1600000 in
theorem solvable (hL : D.LinearSolvable) : D.Solvable := by
  obtain ⟨ρ, δ, ⟨c⟩⟩ := exists_const D hL
  have hinv := exists_inv c hL
  obtain ⟨x, hxdef⟩ : ∃ x : ℕ → Term E m, x = seq D ρ := ⟨_, rfl⟩
  rw [← hxdef] at hinv
  have hρ := c.rho_pos
  have hpre : ∀ k, ∃ η, Pre D δ η x (k + 1) := fun k => by
    obtain ⟨η, I⟩ := hinv (k + 1); exact ⟨η, I.toPre⟩
  obtain ⟨S, hS⟩ : ∃ S : ℕ → Set ℝ, ∀ k, S k = {e | 0 ≤ e ∧
      (∀ i, ∀ z ∈ Vd, ∀ τ ∈ ball (0 : E) 1, ‖(x k).1 i z τ‖ ≤ e) ∧
      ∀ τ ∈ ball (0 : E) 1, ‖(x k).2 τ‖ ≤ e} := ⟨_, fun _ => rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε : ℕ → ℝ, ∀ k, ε k = sInf (S k) := ⟨_, fun _ => rfl⟩
  have hmem : ∀ (η : ℕ → ℝ) (N k : ℕ), Pre D δ η x N → k < N → η k ∈ S k := by
    intro η N k P hk
    rw [hS]
    exact ⟨P.nonneg k hk, P.boundh k hk, P.boundf k hk⟩
  have hne : ∀ k, (S k).Nonempty := fun k => by
    obtain ⟨η, P⟩ := hpre k
    exact ⟨_, hmem η _ k P (Nat.lt_succ_self k)⟩
  have hbdd : ∀ k, BddBelow (S k) := fun k => ⟨0, fun e he => by rw [hS] at he; exact he.1⟩
  have hε0 : ∀ k, 0 ≤ ε k := fun k => by
    rw [hε]; exact le_csInf (hne k) fun e he => by rw [hS] at he; exact he.1
  have hεh : ∀ k i, ∀ z ∈ Vd, ∀ τ ∈ ball (0 : E) 1, ‖(x k).1 i z τ‖ ≤ ε k := by
    intro k i z hz τ hτ
    rw [hε]; exact le_csInf (hne k) fun e he => by rw [hS] at he; exact he.2.1 i z hz τ hτ
  have hεf : ∀ k, ∀ τ ∈ ball (0 : E) 1, ‖(x k).2 τ‖ ≤ ε k := by
    intro k τ hτ
    rw [hε]; exact le_csInf (hne k) fun e he => by rw [hS] at he; exact he.2.2 τ hτ
  have hεs : ∀ N, ∑ k ∈ Finset.range N, ε k ≤ δ := by
    intro N
    obtain ⟨η, I⟩ := hinv N
    refine le_trans (Finset.sum_le_sum fun k hk => ?_) I.sum
    rw [hε]; exact csInf_le (hbdd k) (hmem η N k I.toPre (Finset.mem_range.1 hk))
  have hεsum : Summable ε := summable_of_sum_range_le hε0 hεs
  have hεt : ∑' k, ε k ≤ δ := Real.tsum_le_of_sum_range_le hε0 hεs
  have horigin : ∀ k, (∀ i, ∀ z ∈ Vd, (x k).1 i z 0 = 0) ∧ (x k).2 0 = 0 := fun k => by
    obtain ⟨η, P⟩ := hpre k
    exact P.origin k (Nat.lt_succ_self k)
  have hdh : ∀ k i, DifferentiableOn ℂ (fun p : ℂ × E => (x k).1 i p.1 p.2)
      (Vd ×ˢ ball 0 1) := fun k i => by
    obtain ⟨η, P⟩ := hpre k
    exact P.diffh k (Nat.lt_succ_self k) i
  have hdf : ∀ k, DifferentiableOn ℂ (x k).2 (ball 0 1) := fun k => by
    obtain ⟨η, P⟩ := hpre k
    exact P.difff k (Nat.lt_succ_self k)
  -- terms with a parameter of norm at most one are dominated by `ε`
  have hterm : ∀ (l : ℂ), ‖l‖ ≤ 1 → ∀ (k : ℕ) (a : ℂ), ‖a‖ ≤ ε k → ‖l ^ k • a‖ ≤ ε k := by
    intro l hl k a ha
    rw [norm_smul, norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hl)).trans ha
  have hterm' : ∀ (l : ℂ), ‖l‖ ≤ 1 → ∀ (k : ℕ) (a : E), ‖a‖ ≤ ε k → ‖l ^ k • a‖ ≤ ε k := by
    intro l hl k a ha
    rw [norm_smul, norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hl)).trans ha
  have hhalf : ‖(1 / 2 : ℂ)‖ ≤ 1 := by norm_num
  have hτ : ∀ t ∈ ball (0 : E) (ρ / 2), ((2 / ρ : ℂ)) • t ∈ ball (0 : E) 1 := by
    intro t ht
    have h1 := mem_ball_zero_iff.1 ht
    have e : ‖(2 / ρ : ℂ)‖ = 2 / ρ := by
      rw [show (2 / ρ : ℂ) = ((2 / ρ : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg zero_le_two hρ.le)]
    rw [mem_ball_zero_iff, norm_smul, e, div_mul_eq_mul_div, div_lt_one hρ]
    linarith
  obtain ⟨f, hf⟩ : ∃ f : E → E,
      f = fun t => ∑' k, (1 / 2 : ℂ) ^ k • (x k).2 ((2 / ρ : ℂ) • t) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : Fin m → ℂ → E → ℂ,
      u = fun i z t => z + ∑' k, (1 / 2 : ℂ) ^ k • (x k).1 i z ((2 / ρ : ℂ) • t) := ⟨_, rfl⟩
  have hfd : DifferentiableOn ℂ f (ball 0 (ρ / 2)) := by
    rw [hf]
    refine differentiableOn_tsum_of_bound isOpen_ball (fun k t ht => ?_) hεsum
      fun k t ht => hterm' _ hhalf k _ (hεf k _ (hτ t ht))
    have h1 := (hdf k).differentiableAt (isOpen_ball.mem_nhds (hτ t ht))
    exact ((h1.comp (f := fun t : E => (2 / ρ : ℂ) • t) t
      (differentiableAt_id.const_smul _)).const_smul _).differentiableWithinAt
  have hud : ∀ i, DifferentiableOn ℂ (fun p : ℂ × E => u i p.1 p.2)
      (ball (0 : ℂ) (7 / 8) ×ˢ ball (0 : E) (ρ / 2)) := by
    intro i
    have hO : IsOpen (ball (0 : ℂ) (7 / 8) ×ˢ ball (0 : E) (ρ / 2)) := isOpen_ball.prod isOpen_ball
    have h1 : DifferentiableOn ℂ (fun p : ℂ × E => ∑' k, (1 / 2 : ℂ) ^ k •
        (x k).1 i p.1 ((2 / ρ : ℂ) • p.2)) (ball (0 : ℂ) (7 / 8) ×ˢ ball (0 : E) (ρ / 2)) := by
      refine differentiableOn_tsum_of_bound hO (fun k p hp => ?_) hεsum
        fun k p hp => hterm _ hhalf k _ (hεh k i _ hp.1 _ (hτ _ hp.2))
      have h2 := (hdh k i).differentiableAt ((isOpen_ball.prod isOpen_ball).mem_nhds
        (show ((p.1, (2 / ρ : ℂ) • p.2) : ℂ × E) ∈ Vd ×ˢ ball 0 1 from ⟨hp.1, hτ _ hp.2⟩))
      exact ((h2.comp (f := fun p : ℂ × E => ((p.1, (2 / ρ : ℂ) • p.2) : ℂ × E)) p
        (differentiableAt_fst.prod (differentiableAt_snd.const_smul _))).const_smul
          _).differentiableWithinAt
    rw [hu]
    exact differentiableOn_fst.add h1
  refine ⟨ρ / 2, half_pos hρ, f, u, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hf]
    dsimp only
    rw [smul_zero]
    simp [fun k => (horigin k).2]
  · exact fun t ht => analyticAt_of_differentiableOn isOpen_ball hfd ht
  · exact fun i p hp => analyticAt_of_differentiableOn (isOpen_ball.prod isOpen_ball) (hud i) hp
  · intro i z hz t ht
    rw [hu]
    dsimp only
    have h1 : ‖∑' k, (1 / 2 : ℂ) ^ k • (x k).1 i z ((2 / ρ : ℂ) • t)‖ ≤ δ :=
      (tsum_of_norm_bounded hεsum.hasSum fun k =>
        hterm _ hhalf k _ (hεh k i z hz _ (hτ t ht))).trans hεt
    have h2 := mem_ball_zero_iff.1 hz
    exact mem_ball_zero_iff.2 ((norm_add_le _ _).trans_lt (by linarith [c.delta_small]))
  · intro i z hz
    rw [hu]
    dsimp only
    rw [smul_zero]
    simp [fun k => (horigin k).1 i z hz]
  · intro i hi t ht
    rw [hu]
    dsimp only
    have h1 : ∀ k, (x k).1 i 0 ((2 / ρ : ℂ) • t) = 0 := fun k => by
      obtain ⟨η, P⟩ := hpre k
      exact P.marked k (Nat.lt_succ_self k) i hi _ (hτ t ht)
    simp [h1]
  · intro i j z hz t ht
    have hzW : z ∈ Wd D i j := ⟨ball_subset_ball (by norm_num) hz.1, hz.2.1,
      ball_subset_ball (by norm_num) hz.2.2⟩
    have hzV : z ∈ Vd := hzW.1
    obtain ⟨τ, hτdef⟩ : ∃ τ : E, τ = (2 / ρ : ℂ) • t := ⟨_, rfl⟩
    have hτ1 : τ ∈ ball (0 : E) 1 := hτdef ▸ hτ t ht
    obtain ⟨H, hH⟩ : ∃ H : Fin m → ℂ → ℂ → ℂ, H = fun i w l => ∑' k, l ^ k • (x k).1 i w τ :=
      ⟨_, rfl⟩
    obtain ⟨F, hF⟩ : ∃ F : ℂ → E, F = fun l => ∑' k, l ^ k • (x k).2 τ := ⟨_, rfl⟩
    obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℂ → ℂ, Φ = fun l => Gm D i j (z + H i z l, F l) - gp D ρ i j z τ l
        - H j (gp D ρ i j z τ l) l := ⟨_, rfl⟩
    have hHs : ∀ i, ∀ w ∈ Vd, ∀ l : ℂ, ‖l‖ ≤ 1 → Summable fun k => l ^ k • (x k).1 i w τ :=
      fun i w hw l hl => Summable.of_norm_bounded ε hεsum fun k =>
        hterm l hl k _ (hεh k i w hw τ hτ1)
    have hFs : ∀ l : ℂ, ‖l‖ ≤ 1 → Summable fun k => l ^ k • (x k).2 τ := fun l hl =>
      Summable.of_norm_bounded ε hεsum fun k => hterm' l hl k _ (hεf k τ hτ1)
    have hHb : ∀ i, ∀ w ∈ Vd, ∀ l : ℂ, ‖l‖ ≤ 1 → ‖H i w l‖ ≤ δ := by
      intro i w hw l hl
      rw [hH]
      exact (tsum_of_norm_bounded hεsum.hasSum fun k =>
        hterm l hl k _ (hεh k i w hw τ hτ1)).trans hεt
    have hFb : ∀ l : ℂ, ‖l‖ ≤ 1 → ‖F l‖ ≤ δ := by
      intro l hl
      rw [hF]
      exact (tsum_of_norm_bounded hεsum.hasSum fun k =>
        hterm' l hl k _ (hεf k τ hτ1)).trans hεt
    have hHd : ∀ i, DifferentiableOn ℂ (fun p : ℂ × ℂ => H i p.1 p.2) (Vd ×ˢ ball 0 1) := by
      intro i
      rw [hH]
      have hO : IsOpen (Vd ×ˢ ball (0 : ℂ) 1) := isOpen_ball.prod isOpen_ball
      refine differentiableOn_tsum_of_bound hO (fun k p hp => ?_) hεsum fun k p hp =>
        hterm _ (mem_ball_zero_iff.1 hp.2).le k _ (hεh k i _ hp.1 τ hτ1)
      have h2 := (hdh k i).differentiableAt ((isOpen_ball.prod isOpen_ball).mem_nhds
        (show ((p.1, τ) : ℂ × E) ∈ Vd ×ˢ ball 0 1 from ⟨hp.1, hτ1⟩))
      exact ((differentiableAt_snd.pow k).smul (h2.comp (f := fun p : ℂ × ℂ =>
        ((p.1, τ) : ℂ × E)) p (differentiableAt_fst.prod
          (differentiableAt_const _)))).differentiableWithinAt
    have hFd : DifferentiableOn ℂ F (ball 0 1) := by
      rw [hF]
      exact differentiableOn_tsum_of_bound isOpen_ball
        (fun k l _ => ((differentiableAt_id.pow k).smul_const _).differentiableWithinAt) hεsum
        fun k l hl => hterm' l (mem_ball_zero_iff.1 hl).le k _ (hεf k τ hτ1)
    have hHl : ∀ i, ∀ w ∈ Vd, ∀ l ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ (fun l => H i w l) l := by
      intro i w hw l hl
      have h1 := (hHd i).differentiableAt ((isOpen_ball.prod isOpen_ball).mem_nhds
        (show ((w, l) : ℂ × ℂ) ∈ Vd ×ˢ ball 0 1 from ⟨hw, hl⟩))
      exact h1.comp (f := fun l : ℂ => ((w, l) : ℂ × ℂ)) l
        ((differentiableAt_const _).prod differentiableAt_id)
    have hgpd : ∀ l ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ (gp D ρ i j z τ) l := by
      intro l hl
      have h1 := (gp_facts c hzW hτ1).1.differentiableAt (isOpen_ball.mem_nhds
        (ball_subset_ball (one_lt_radius c).le hl))
      simpa using h1.add_const (sig D i j z)
    have hΦd : DifferentiableOn ℂ Φ (ball 0 1) := by
      intro l hl
      have hl' := (mem_ball_zero_iff.1 hl).le
      rw [hΦ]
      have hGd : DifferentiableAt ℂ (fun l => Gm D i j (z + H i z l, F l)) l := by
        have h1 := (G_at c i j (Wd_sub_Kc D i j hzW) (hHb i z hzV l hl')
          (hFb l hl')).differentiableAt
        exact h1.comp (f := fun l : ℂ => (z + H i z l, F l)) l
          (((differentiableAt_const z).add (hHl i z hzV l hl)).prod
            (hFd.differentiableAt (isOpen_ball.mem_nhds hl)))
      have hHg : DifferentiableAt ℂ (fun l => H j (gp D ρ i j z τ l) l) l := by
        have h1 := (hHd j).differentiableAt ((isOpen_ball.prod isOpen_ball).mem_nhds
          (show ((gp D ρ i j z τ l, l) : ℂ × ℂ) ∈ Vd ×ˢ ball 0 1 from
            ⟨gp_mem c hzW hτ1 hl', hl⟩))
        exact h1.comp (f := fun l : ℂ => ((gp D ρ i j z τ l, l) : ℂ × ℂ)) l
          ((hgpd l hl).prod differentiableAt_id)
      exact ((hGd.sub (hgpd l hl)).sub hHg).differentiableWithinAt
    have htail : ∀ i, ∀ w ∈ Vd, ∀ l : ℂ, ‖l‖ ≤ 1 → ∀ M : ℕ,
        ‖H i w l - Ph x M i w τ l‖ ≤ δ * ‖l‖ ^ M ∧ ‖F l - Qf x M τ l‖ ≤ δ * ‖l‖ ^ M := by
      intro i w hw l hl M
      have hs : Summable fun k => ε (k + M) := (summable_nat_add_iff M).2 hεsum
      have hsle : ∑' k, ε (k + M) ≤ δ := by
        have h1 := sum_add_tsum_nat_add M hεsum
        have h2 : 0 ≤ ∑ k ∈ Finset.range M, ε k := Finset.sum_nonneg fun k _ => hε0 k
        linarith
      have key : ∀ (k : ℕ) (a : ℝ), 0 ≤ a → a ≤ ε (k + M) → ‖l‖ ^ (k + M) * a ≤
          ‖l‖ ^ M * ε (k + M) := by
        intro k a ha hak
        exact mul_le_mul (pow_le_pow_of_le_one (norm_nonneg _) hl (Nat.le_add_left _ _)) hak ha
          (pow_nonneg (norm_nonneg _) _)
      constructor
      · have e : H i w l - Ph x M i w τ l = ∑' k, l ^ (k + M) • (x (k + M)).1 i w τ := by
          rw [hH]; dsimp only
          rw [← sum_add_tsum_nat_add M (hHs i w hw l hl)]
          unfold Ph
          rw [add_sub_cancel_left]
        rw [e]
        refine (tsum_of_norm_bounded (hs.mul_left (‖l‖ ^ M)).hasSum fun k => ?_).trans ?_
        · rw [norm_smul, norm_pow]
          exact key k _ (norm_nonneg _) (hεh _ i w hw τ hτ1)
        · rw [tsum_mul_left, mul_comm]
          exact mul_le_mul_of_nonneg_right hsle (pow_nonneg (norm_nonneg _) _)
      · have e : F l - Qf x M τ l = ∑' k, l ^ (k + M) • (x (k + M)).2 τ := by
          rw [hF]; dsimp only
          rw [← sum_add_tsum_nat_add M (hFs l hl)]
          unfold Qf
          rw [add_sub_cancel_left]
        rw [e]
        refine (tsum_of_norm_bounded (hs.mul_left (‖l‖ ^ M)).hasSum fun k => ?_).trans ?_
        · rw [norm_smul, norm_pow]
          exact key k _ (norm_nonneg _) (hεf _ τ hτ1)
        · rw [tsum_mul_left, mul_comm]
          exact mul_le_mul_of_nonneg_right hsle (pow_nonneg (norm_nonneg _) _)
    have hΦ0 : ∀ n, cf n Φ = 0 := by
      intro n
      obtain ⟨η, I⟩ := hinv (n + 1)
      have hRan : AnalyticAt ℂ (res D ρ x (n + 1) i j z τ) 0 :=
        (res_an c I.toPre i j hzW hτ1).analyticAt (ball_mem_nhds _ one_pos)
      have hΦan : AnalyticAt ℂ Φ 0 := hΦd.analyticAt (ball_mem_nhds _ one_pos)
      obtain ⟨L, s, hs, hLip⟩ := (G_analytic D i j hzW.2.1).hasStrictFDerivAt.exists_lipschitzOnWith
      have hx0 : (x 0).1 i z τ = 0 := I.zeroh (Nat.succ_pos n) i z hzV τ hτ1
      have h0f : (x 0).2 τ = 0 := I.zerof (Nat.succ_pos n) τ hτ1
      have hzero : ∀ (k : ℕ), (0 : ℂ) ^ k • (x k).1 i z τ = 0 ∧ (0 : ℂ) ^ k • (x k).2 τ = 0 := by
        intro k
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · rw [hx0, h0f, smul_zero, smul_zero]; exact ⟨rfl, rfl⟩
        · rw [zero_pow hk.ne', zero_smul, zero_smul]; exact ⟨rfl, rfl⟩
      have hH0 : H i z 0 = 0 := by
        rw [hH]; exact (tsum_congr fun k => (hzero k).1).trans tsum_zero
      have hF0 : F 0 = 0 := by
        rw [hF]; exact (tsum_congr fun k => (hzero k).2).trans tsum_zero
      have ht1 : Tendsto (fun l => ((z + H i z l, F l) : ℂ × E)) (𝓝 0) (𝓝 (z, 0)) := by
        have h1 := ((differentiableAt_const z).add
          (hHl i z hzV 0 (mem_ball_self one_pos))).continuousAt.prod
          (hFd.differentiableAt (ball_mem_nhds (0 : ℂ) one_pos)).continuousAt
        have e : ((z + H i z 0, F 0) : ℂ × E) = (z, 0) := by rw [hH0, hF0, add_zero]
        rw [← e]; exact h1
      have ht2 : Tendsto (fun l => ((z + Ph x (n + 1) i z τ l, Qf x (n + 1) τ l) : ℂ × E)) (𝓝 0)
          (𝓝 (z, 0)) := by
        have h1 : ContinuousAt (fun l => ((z + Ph x (n + 1) i z τ l, Qf x (n + 1) τ l) : ℂ × E))
            0 := by
          refine (continuousAt_const.add ?_).prod ?_
          · exact (DifferentiableAt.sum (u := Finset.range (n + 1)) fun k _ =>
              ((differentiableAt_id (𝕜 := ℂ) (E := ℂ)).pow k).smul_const ((x k).1 i z τ)).continuousAt
          · exact (DifferentiableAt.sum (u := Finset.range (n + 1)) fun k _ =>
              ((differentiableAt_id (𝕜 := ℂ) (E := ℂ)).pow k).smul_const ((x k).2 τ)).continuousAt
        have e : ((z + Ph x (n + 1) i z τ 0, Qf x (n + 1) τ 0) : ℂ × E) = (z, 0) := by
          rw [Ph_zero I.toPre i hzV hτ1, Qf_zero I.toPre hτ1, add_zero]
        rw [← e]; exact h1
      have hdiff : ∀ᶠ l in 𝓝 (0 : ℂ), ‖Φ l - res D ρ x (n + 1) i j z τ l‖
          ≤ (L * δ + δ) * ‖l‖ ^ (n + 1) := by
        filter_upwards [ht1.eventually hs, ht2.eventually hs,
          closedBall_mem_nhds (0 : ℂ) one_pos] with l h1 h2 h3
        have hl := mem_closedBall_zero_iff.1 h3
        have hg := gp_mem c hzW hτ1 hl
        have e : Φ l - res D ρ x (n + 1) i j z τ l
            = (Gm D i j (z + H i z l, F l)
              - Gm D i j (z + Ph x (n + 1) i z τ l, Qf x (n + 1) τ l))
              - (H j (gp D ρ i j z τ l) l - Ph x (n + 1) j (gp D ρ i j z τ l) τ l) := by
          rw [hΦ]; unfold res; ring
        rw [e, add_mul]
        refine (norm_sub_le _ _).trans (add_le_add ?_ (htail j _ hg l hl (n + 1)).1)
        refine (hLip.norm_sub_le h1 h2).trans ?_
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ L.coe_nonneg
        rw [Prod.mk_sub_mk, add_sub_add_left_eq_sub, Prod.norm_mk]
        exact max_le (htail i z hzV l hl (n + 1)).1 (htail i z hzV l hl (n + 1)).2
      have h4 := cf_eq_zero_of_bound (hΦan.sub hRan) hdiff (Nat.lt_succ_self n)
      have h5 : cf n (fun l => Φ l - res D ρ x (n + 1) i j z τ l) = 0 := h4
      rw [cf_sub hΦan hRan, I.order i j z hzW τ hτ1 n (Nat.lt_succ_self n), sub_zero] at h5
      exact h5
    have hmain : Φ (1 / 2) = 0 := by
      have h := hasSum_cf hΦd (z := 1 / 2) (mem_ball_zero_iff.2 (by norm_num))
      simp only [hΦ0, smul_zero] at h
      exact h.unique hasSum_zero
    have et : (((ρ : ℂ)) * (1 / 2)) • τ = t := by
      rw [hτdef, smul_smul]
      have : (ρ : ℂ) * (1 / 2) * (2 / ρ) = 1 := by
        have : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
        field_simp
      rw [this, one_smul]
    have eg : gp D ρ i j z τ (1 / 2) = D.g' i j z t := by unfold gp; rw [et]
    have eu : ∀ i w, u i w t = w + H i w (1 / 2) := by
      intro i w; rw [hu, hH]; dsimp only; rw [hτdef]
    have ef : f t = F (1 / 2) := by rw [hf, hF]; dsimp only; rw [hτdef]
    rw [eu, eu, ef]
    rw [hΦ] at hmain
    dsimp only at hmain
    rw [eg] at hmain
    exact sub_eq_zero.1 (by rw [← sub_sub]; exact hmain)

end Cousin

open Cousin in
/-- The nonlinear Cousin problem: a solvable linearisation gives a holomorphic classifying map. -/
theorem cousin_solve :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      (m : ℕ) (D : CousinDatum E m), D.LinearSolvable → D.Solvable :=
  fun _ _ _ _ _ D hL => Cousin.solvable D hL

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality
