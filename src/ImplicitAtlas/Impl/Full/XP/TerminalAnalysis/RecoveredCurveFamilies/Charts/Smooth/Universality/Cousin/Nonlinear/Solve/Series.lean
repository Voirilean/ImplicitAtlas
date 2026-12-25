import ImplicitAtlas.Impl.Full.DM.Deformation.Osgood.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.Uniqueness.Taylor

/-!
# Taylor majorants in one parameter and analyticity of holomorphic maps

`cf n fn` is the `n`-th Taylor coefficient of `fn : ℂ → F` at the origin.  `Maj S Φ β` says that
`β` majorises the coefficients of the family `Φ` uniformly over `S`.
-/

noncomputable section
open Set Metric Filter
open scoped Topology Nat ContDiff NNReal

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.Cousin

variable {F G V : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

/-- The `n`-th Taylor coefficient at `0`. -/
def cf (n : ℕ) (fn : ℂ → F) : F := ((n ! : ℂ))⁻¹ • iteratedDeriv n fn 0

omit [CompleteSpace F] in
theorem cf_zero (fn : ℂ → F) : cf 0 fn = fn 0 := by simp [cf]

theorem analyticAt_of_ev {fn : ℂ → F} (h : ∀ᶠ l in 𝓝 (0 : ℂ), DifferentiableAt ℂ fn l) :
    AnalyticAt ℂ fn 0 :=
  Complex.analyticAt_iff_eventually_differentiableAt.2 h

theorem ev_of_analyticAt {fn : ℂ → F} (h : AnalyticAt ℂ fn 0) :
    ∀ᶠ l in 𝓝 (0 : ℂ), DifferentiableAt ℂ fn l :=
  h.eventually_analyticAt.mono fun _ hl => hl.differentiableAt

theorem analyticAt_iteratedDeriv {fn : ℂ → F} (h : AnalyticAt ℂ fn 0) (n : ℕ) :
    AnalyticAt ℂ (iteratedDeriv n fn) 0 := by
  induction n with
  | zero => simpa using h
  | succ n ih => rw [iteratedDeriv_succ]; exact Uniq.analyticAt_deriv ih

theorem cf_add {fn ψ : ℂ → F} (hfn : AnalyticAt ℂ fn 0) (hψ : AnalyticAt ℂ ψ 0) (n : ℕ) :
    cf n (fun l => fn l + ψ l) = cf n fn + cf n ψ := by
  have key : ∀ n, iteratedDeriv n (fun l => fn l + ψ l) =ᶠ[𝓝 0]
      fun l => iteratedDeriv n fn l + iteratedDeriv n ψ l := by
    intro n
    induction n with
    | zero => exact Eventually.of_forall fun l => by simp
    | succ n ih =>
      filter_upwards [ih.deriv, ev_of_analyticAt (analyticAt_iteratedDeriv hfn n),
        ev_of_analyticAt (analyticAt_iteratedDeriv hψ n)] with l h a b
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, h]
      exact deriv_add a b
  simp only [cf]
  rw [(key n).eq_of_nhds, smul_add]

theorem cf_clm (L : F →L[ℂ] G) {fn : ℂ → F} (hfn : AnalyticAt ℂ fn 0) (n : ℕ) :
    cf n (fun l => L (fn l)) = L (cf n fn) := by
  have key : ∀ n, iteratedDeriv n (fun l => L (fn l)) =ᶠ[𝓝 0]
      fun l => L (iteratedDeriv n fn l) := by
    intro n
    induction n with
    | zero => exact Eventually.of_forall fun l => by simp
    | succ n ih =>
      filter_upwards [ih.deriv, ev_of_analyticAt (analyticAt_iteratedDeriv hfn n)] with l h a
      rw [iteratedDeriv_succ, iteratedDeriv_succ, h]
      exact (L.hasFDerivAt.comp_hasDerivAt l a.hasDerivAt).deriv
  simp only [cf]
  rw [(key n).eq_of_nhds, map_smul]

theorem cf_neg {fn : ℂ → F} (hfn : AnalyticAt ℂ fn 0) (n : ℕ) :
    cf n (fun l => -fn l) = -cf n fn := by
  simpa using cf_clm (-ContinuousLinearMap.id ℂ F) hfn n

theorem cf_sub {fn ψ : ℂ → F} (hfn : AnalyticAt ℂ fn 0) (hψ : AnalyticAt ℂ ψ 0) (n : ℕ) :
    cf n (fun l => fn l - ψ l) = cf n fn - cf n ψ := by
  have h := cf_add (ψ := fun l => -ψ l) hfn hψ.neg n
  rw [cf_neg hψ] at h
  simpa only [sub_eq_add_neg] using h

omit [CompleteSpace F] in
theorem cf_const (a : F) (n : ℕ) : cf n (fun _ : ℂ => a) = if n = 0 then a else 0 := by
  split_ifs with h
  · subst h; simp [cf_zero]
  · rw [cf, iteratedDeriv_eq_iteratedFDeriv, iteratedFDeriv_const_of_ne h]
    simp

theorem cf_id (n : ℕ) : cf n (fun l : ℂ => l) = if n = 1 then 1 else 0 := by
  match n with
  | 0 => simp [cf_zero]
  | n + 1 =>
    have h : deriv (fun l : ℂ => l) = fun _ => (1 : ℂ) := by funext l; simp
    have h2 := cf_const (1 : ℂ) n
    simp only [cf] at h2 ⊢
    rw [iteratedDeriv_succ', h]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [if_neg hn, smul_eq_zero] at h2
      rw [if_neg (by omega), h2.resolve_left (inv_ne_zero (Nat.cast_ne_zero.2
        (Nat.factorial_ne_zero n))), smul_zero]

/-- Cauchy estimate for Taylor coefficients. -/
theorem norm_cf_le {fn : ℂ → F} {R C : ℝ} (hR : 0 < R) (h : DiffContOnCl ℂ fn (ball 0 R))
    (hC : ∀ z ∈ sphere (0 : ℂ) R, ‖fn z‖ ≤ C) (n : ℕ) : ‖cf n fn‖ ≤ C / R ^ n := by
  obtain ⟨R', hR'⟩ : ∃ R' : ℝ≥0, (R' : ℝ) = R := ⟨⟨R, hR.le⟩, rfl⟩
  subst hR'
  have hp := h.hasFPowerSeriesOnBall (R := R') (by exact_mod_cast hR)
  have e : cf n fn = cauchyPowerSeries fn 0 R' n (fun _ => 1) := by
    have h1 := hp.factorial_smul 1 n
    rw [cf, iteratedDeriv_eq_iteratedFDeriv, ← h1, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)), one_smul]
  have h2 : ‖cf n fn‖ ≤ ‖cauchyPowerSeries fn 0 R' n‖ := by
    rw [e]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans_eq ?_
    simp
  refine h2.trans ((norm_cauchyPowerSeries_le _ _ _ _).trans ?_)
  have hint : ∫ θ : ℝ in (0 : ℝ)..2 * Real.pi, ‖fn (circleMap 0 R' θ)‖ ≤ 2 * Real.pi * C := by
    have hcont : Continuous fun θ : ℝ => ‖fn (circleMap 0 R' θ)‖ := by
      refine (h.continuousOn.comp_continuous (continuous_circleMap _ _) fun θ => ?_).norm
      rw [closure_ball (0 : ℂ) hR.ne']
      exact sphere_subset_closedBall (circleMap_mem_sphere _ hR.le θ)
    refine (intervalIntegral.integral_mono_on (g := fun _ => C) (by positivity)
      (hcont.intervalIntegrable _ _) (by simp)
      fun θ _ => hC _ (circleMap_mem_sphere _ hR.le θ)).trans_eq ?_
    simp
  have h3 : (2 * Real.pi)⁻¹ * ∫ θ : ℝ in (0 : ℝ)..2 * Real.pi, ‖fn (circleMap 0 R' θ)‖ ≤ C := by
    rw [inv_mul_le_iff₀ (by positivity)]; exact hint
  rw [abs_of_pos hR, inv_pow, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right h3 (inv_nonneg.2 (pow_nonneg hR.le _))

/-- A function which is `O(z^M)` has vanishing coefficients below `M`. -/
theorem cf_eq_zero_of_bound {fn : ℂ → F} (hfn : AnalyticAt ℂ fn 0) {C : ℝ} {M n : ℕ}
    (h : ∀ᶠ l in 𝓝 (0 : ℂ), ‖fn l‖ ≤ C * ‖l‖ ^ M) (hn : n < M) : cf n fn = 0 := by
  obtain ⟨r0, hr0, hb⟩ := Metric.eventually_nhds_iff_ball.1 (h.and (ev_of_analyticAt hfn))
  have key : ∀ r, 0 < r → r < r0 → ‖cf n fn‖ ≤ C * r ^ (M - n) := by
    intro r hr hrr
    have hsub : closedBall (0 : ℂ) r ⊆ ball 0 r0 := closedBall_subset_ball hrr
    have hd : DiffContOnCl ℂ fn (ball 0 r) := by
      refine DifferentiableOn.diffContOnCl fun l hl => ?_
      rw [closure_ball (0 : ℂ) hr.ne'] at hl
      exact (hb l (hsub hl)).2.differentiableWithinAt
    have h1 := norm_cf_le hr hd (C := C * r ^ M) (fun z hz => by
      have hz' : ‖z‖ = r := mem_sphere_zero_iff_norm.1 hz
      simpa [hz'] using (hb z (hsub (sphere_subset_closedBall hz))).1) n
    refine h1.trans_eq ?_
    rw [pow_sub₀ r hr.ne' hn.le, div_eq_mul_inv, mul_assoc]
  have ht : Tendsto (fun r : ℝ => C * r ^ (M - n)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ => C * r ^ (M - n)) (𝓝 0) (𝓝 (C * 0 ^ (M - n))) :=
      (tendsto_id.pow _).const_mul C
    rw [zero_pow (by omega), mul_zero] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have : ‖cf n fn‖ ≤ 0 := by
    refine ge_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsWithin_Ioi ⟨le_rfl, hr0⟩] with r hr using key r hr.1 hr.2
  simpa using this

/-- The Taylor series on a disc. -/
theorem hasSum_cf {fn : ℂ → F} {R : ℝ} (h : DifferentiableOn ℂ fn (ball 0 R)) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) R) : HasSum (fun n => z ^ n • cf n fn) (fn z) := by
  have h1 := Complex.hasSum_taylorSeries_on_ball h hz
  refine h1.congr_fun fun n => ?_
  rw [cf, sub_zero, smul_comm]

/-- Quantitative Schwarz lemma from vanishing coefficients. -/
theorem norm_le_of_cf_eq_zero {fn : ℂ → F} {R C : ℝ} {M : ℕ} (hR : 0 < R)
    (h : DifferentiableOn ℂ fn (ball 0 R)) (hC : ∀ z ∈ ball (0 : ℂ) R, ‖fn z‖ ≤ C)
    (h0 : ∀ n < M, cf n fn = 0) {z : ℂ} (hz : ‖z‖ ≤ R / 4) :
    ‖fn z‖ ≤ 2 * C * (2 * ‖z‖ / R) ^ M := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (mem_ball_self hR))
  have hzb : z ∈ ball (0 : ℂ) R := mem_ball_zero_iff.2 (by linarith)
  have hcf : ∀ n, ‖cf n fn‖ ≤ C / (R / 2) ^ n := by
    intro n
    have hsub : closedBall (0 : ℂ) (R / 2) ⊆ ball 0 R := closedBall_subset_ball (by linarith)
    refine norm_cf_le (by positivity) ?_
      (fun w hw => hC w (hsub (sphere_subset_closedBall hw))) n
    refine DifferentiableOn.diffContOnCl (h.mono ?_)
    rw [closure_ball (0 : ℂ) (by positivity : R / 2 ≠ 0)]; exact hsub
  obtain ⟨q, hq⟩ : ∃ q, q = 2 * ‖z‖ / R := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  have hq1 : q ≤ 1 / 2 := by rw [hq, div_le_iff₀ hR]; linarith
  have hs := hasSum_cf h hzb
  have hb : ∀ n, ‖z ^ (n + M) • cf (n + M) fn‖ ≤ C * q ^ M * (1 / 2) ^ n := by
    intro n
    rw [norm_smul, norm_pow]
    refine (mul_le_mul_of_nonneg_left (hcf _) (pow_nonneg (norm_nonneg _) _)).trans ?_
    have e : ‖z‖ ^ (n + M) * (C / (R / 2) ^ (n + M)) = C * q ^ (n + M) := by
      have e2 : q = ‖z‖ / (R / 2) := by rw [hq]; field_simp; ring
      rw [e2, div_pow]; ring
    rw [e, pow_add]
    calc C * (q ^ n * q ^ M) = C * q ^ M * q ^ n := by ring
      _ ≤ C * q ^ M * (1 / 2) ^ n :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0 hq1 n)
            (mul_nonneg hC0 (pow_nonneg hq0 _))
  have htail : HasSum (fun n => z ^ (n + M) • cf (n + M) fn) (fn z) := by
    have h1 := (hasSum_nat_add_iff' (f := fun n => z ^ n • cf n fn) M).2 hs
    rwa [Finset.sum_eq_zero fun i hi => by rw [h0 i (Finset.mem_range.1 hi), smul_zero], sub_zero]
      at h1
  have hg : HasSum (fun n : ℕ => C * q ^ M * (1 / 2 : ℝ) ^ n) (C * q ^ M * 2) :=
    hasSum_geometric_two.mul_left _
  rw [← htail.tsum_eq, ← hq]
  exact (tsum_of_norm_bounded hg hb).trans_eq (by ring)

/-! ### Majorants -/

section Maj

variable {P : Type*} {S : Set P}

/-- `β` majorises the Taylor coefficients of `Φ` over `S`. -/
def Maj (S : Set P) (Φ : P → ℂ → F) (β : ℕ → ℝ) : Prop :=
  ∀ p ∈ S, AnalyticAt ℂ (Φ p) 0 ∧ ∀ n, ‖cf n (Φ p)‖ ≤ β n

theorem Maj.congr {Φ Ψ : P → ℂ → F} {β : ℕ → ℝ} (h : Maj S Φ β)
    (e : ∀ p ∈ S, Φ p =ᶠ[𝓝 0] Ψ p) : Maj S Ψ β := by
  intro p hp
  refine ⟨(h p hp).1.congr (e p hp), fun n => ?_⟩
  have : cf n (Ψ p) = cf n (Φ p) := by
    simp only [cf]
    rw [(e p hp).symm.iteratedDeriv_eq n]
  rw [this]; exact (h p hp).2 n

theorem Maj.mono {Φ : P → ℂ → F} {β γ : ℕ → ℝ} (h : Maj S Φ β) (e : ∀ n, β n ≤ γ n) :
    Maj S Φ γ := fun p hp => ⟨(h p hp).1, fun n => ((h p hp).2 n).trans (e n)⟩

theorem Maj.const (a : P → F) {c : ℝ} (h : ∀ p ∈ S, ‖a p‖ ≤ c) :
    Maj S (fun p _ => a p) (fun n => if n = 0 then c else 0) := by
  intro p hp
  refine ⟨analyticAt_const, fun n => ?_⟩
  rw [cf_const]
  dsimp only
  split_ifs
  · exact h p hp
  · simp

theorem Maj.add {Φ Ψ : P → ℂ → F} {a b : ℕ → ℝ} (h : Maj S Φ a) (h' : Maj S Ψ b) :
    Maj S (fun p l => Φ p l + Ψ p l) (fun n => a n + b n) := by
  intro p hp
  refine ⟨(h p hp).1.add (h' p hp).1, fun n => ?_⟩
  rw [cf_add (h p hp).1 (h' p hp).1]
  exact (norm_add_le _ _).trans (add_le_add ((h p hp).2 n) ((h' p hp).2 n))

theorem Maj.sub {Φ Ψ : P → ℂ → F} {a b : ℕ → ℝ} (h : Maj S Φ a) (h' : Maj S Ψ b) :
    Maj S (fun p l => Φ p l - Ψ p l) (fun n => a n + b n) := by
  intro p hp
  refine ⟨(h p hp).1.sub (h' p hp).1, fun n => ?_⟩
  rw [cf_sub (h p hp).1 (h' p hp).1]
  exact (norm_sub_le _ _).trans (add_le_add ((h p hp).2 n) ((h' p hp).2 n))

theorem Maj.apply {Φ : P → ℂ → (V →L[ℂ] G)} {Ψ : P → ℂ → V} {a b : ℕ → ℝ} (h : Maj S Φ a)
    (h' : Maj S Ψ b) :
    Maj S (fun p l => Φ p l (Ψ p l)) (fun n => ∑ x ∈ Finset.antidiagonal n, a x.1 * b x.2) := by
  intro p hp
  have h1 := ev_of_analyticAt (h p hp).1
  have h2 := ev_of_analyticAt (h' p hp).1
  refine ⟨analyticAt_of_ev ((h1.and h2).mono fun l hl => hl.1.clm_apply hl.2), fun n => ?_⟩
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and h2)
  have hs : IsOpen (ball (0 : ℂ) r) := isOpen_ball
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self hr
  have hf : ContDiffOn ℂ (n : ℕ) (Φ p) (ball 0 r) :=
    DifferentiableOn.contDiffOn (fun l hl => (hb l hl).1.differentiableWithinAt) hs
  have hg : ContDiffOn ℂ (n : ℕ) (Ψ p) (ball 0 r) :=
    DifferentiableOn.contDiffOn (fun l hl => (hb l hl).2.differentiableWithinAt) hs
  have key := ContinuousLinearMap.norm_iteratedFDerivWithin_le_of_bilinear_of_le_one
    (ContinuousLinearMap.id ℂ (V →L[ℂ] G)) hf hg hs.uniqueDiffOn h0 (n := n) le_rfl
    ContinuousLinearMap.norm_id_le
  simp only [ContinuousLinearMap.id_apply] at key
  simp only [iteratedFDerivWithin_of_isOpen _ hs h0] at key
  have e : ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] (k : ℕ) (fn : ℂ → X),
      ‖cf k fn‖ = ‖iteratedFDeriv ℂ k fn 0‖ / k ! := by
    intro X _ _ k fn
    rw [cf, norm_smul, norm_inv, RCLike.norm_natCast,
      norm_iteratedFDeriv_eq_norm_iteratedDeriv, div_eq_inv_mul]
  dsimp only
  rw [e, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => a i * b j)]
  refine (div_le_div_of_nonneg_right key (Nat.cast_nonneg _)).trans ?_
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hc : (n.choose i : ℝ) / n ! = ((i ! : ℝ))⁻¹ * (((n - i) ! : ℝ))⁻¹ := by
    rw [Nat.cast_choose ℝ hi']
    have : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    field_simp
    ring
  have e2 : (n.choose i : ℝ) * ‖iteratedFDeriv ℂ i (Φ p) 0‖ * ‖iteratedFDeriv ℂ (n - i) (Ψ p) 0‖ / n !
      = ‖cf i (Φ p)‖ * ‖cf (n - i) (Ψ p)‖ := by
    rw [e, e, mul_assoc, mul_div_right_comm, hc]; ring
  rw [e2]
  exact mul_le_mul ((h p hp).2 i) ((h' p hp).2 _) (norm_nonneg _)
    ((norm_nonneg _).trans ((h p hp).2 i))

/-- Majorant of a product of `k` factors. -/
def mconv : (k : ℕ) → (Fin k → ℕ → ℝ) → ℕ → ℝ
  | 0, _, n => if n = 0 then 1 else 0
  | k + 1, β, n =>
      ∑ x ∈ Finset.antidiagonal n, mconv k (fun l => β l.castSucc) x.1 * β (Fin.last k) x.2

theorem mconv_nonneg : ∀ (k : ℕ) (β : Fin k → ℕ → ℝ), (∀ l n, 0 ≤ β l n) → ∀ n, 0 ≤ mconv k β n
  | 0, _, _, n => by simp only [mconv]; split_ifs <;> norm_num
  | k + 1, β, h, n => by
      simp only [mconv]
      exact Finset.sum_nonneg fun x _ =>
        mul_nonneg (mconv_nonneg k _ (fun l m => h _ m) _) (h _ _)

theorem mconv_smul (c : ℝ) : ∀ (k : ℕ) (β : Fin k → ℕ → ℝ) (n : ℕ),
    mconv k (fun l m => c * β l m) n = c ^ k * mconv k β n
  | 0, _, n => by simp [mconv]
  | k + 1, β, n => by
      simp only [mconv]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mconv_smul c k, pow_succ]; ring

theorem sum_antidiagonal_le {f g : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n) (N : ℕ) :
    ∑ n ∈ Finset.range N, ∑ x ∈ Finset.antidiagonal n, f x.1 * g x.2 ≤
      (∑ n ∈ Finset.range N, f n) * ∑ n ∈ Finset.range N, g n := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_)
      (fun x _ _ => mul_nonneg (hf _) (hg _))
    obtain ⟨n, hn, hx⟩ := Finset.mem_biUnion.1 hx
    rw [Finset.mem_antidiagonal] at hx
    rw [Finset.mem_range] at hn
    exact Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩
  · intro a _ b _ hab
    refine Finset.disjoint_left.2 fun x hx hy => hab ?_
    rw [Finset.mem_antidiagonal] at hx hy
    omega

theorem sum_mconv_le (N : ℕ) : ∀ (k : ℕ) (β : Fin k → ℕ → ℝ), (∀ l n, 0 ≤ β l n) →
    ∑ n ∈ Finset.range N, mconv k β n ≤ ∏ l, ∑ n ∈ Finset.range N, β l n
  | 0, _, _ => by
      simp only [mconv, Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_ite_eq']
      split_ifs <;> norm_num
  | k + 1, β, h => by
      simp only [mconv]
      rw [Fin.prod_univ_castSucc]
      refine (sum_antidiagonal_le (mconv_nonneg k _ (fun l m => h _ m)) (h _) N).trans ?_
      exact mul_le_mul_of_nonneg_right (sum_mconv_le N k _ (fun l m => h _ m))
        (Finset.sum_nonneg fun n _ => h _ n)

theorem Maj.multi : ∀ (k : ℕ) {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G]
    [CompleteSpace G] (q : ContinuousMultilinearMap ℂ (fun _ : Fin k => V) G)
    (Y : Fin k → P → ℂ → V) (β : Fin k → ℕ → ℝ), (∀ l, Maj S (Y l) (β l)) →
    Maj S (fun p t => q fun l => Y l p t) (fun n => ‖q‖ * mconv k β n) := by
  intro k
  induction k with
  | zero =>
    intro G _ _ _ q Y β _
    have e : ∀ (p : P) (t : ℂ), (q fun l => Y l p t) = q 0 := fun p t =>
      congrArg q (Subsingleton.elim _ _)
    intro p _
    simp only [e]
    refine ⟨analyticAt_const, fun n => ?_⟩
    rw [cf_const]
    simp only [mconv]
    split_ifs
    · simpa using q.le_opNorm 0
    · simp
  | succ k ih =>
    intro G _ _ _ q Y β h
    have h1 := ih q.curryRight (fun l => Y l.castSucc) (fun l => β l.castSucc) fun l => h _
    have h2 := h1.apply (h (Fin.last k))
    have e : ∀ (p : P) (t : ℂ), (q fun l => Y l p t)
        = q.curryRight (fun l => Y l.castSucc p t) (Y (Fin.last k) p t) := by
      intro p t
      rw [ContinuousMultilinearMap.curryRight_apply]
      exact congrArg q (Fin.snoc_init_self (fun l => Y l p t)).symm
    simp only [e]
    refine h2.mono fun n => le_of_eq ?_
    simp only [mconv, Finset.mul_sum, ContinuousMultilinearMap.curryRight_norm, mul_assoc]

theorem cf_sum {ι : Type*} (s : Finset ι) {fn : ι → ℂ → F} (h : ∀ i ∈ s, AnalyticAt ℂ (fn i) 0)
    (n : ℕ) : AnalyticAt ℂ (fun l => ∑ i ∈ s, fn i l) 0 ∧
      cf n (fun l => ∑ i ∈ s, fn i l) = ∑ i ∈ s, cf n (fn i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using analyticAt_const, by simp [cf_const]⟩
  | insert hi ih =>
    obtain ⟨ha, he⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    have h0 := h _ (Finset.mem_insert_self _ _)
    simp only [Finset.sum_insert hi]
    exact ⟨h0.add ha, by rw [cf_add h0 ha, he]⟩

theorem Maj.sum {ι : Type*} (s : Finset ι) {Φ : ι → P → ℂ → F} {β : ι → ℕ → ℝ}
    (h : ∀ i ∈ s, Maj S (Φ i) (β i)) :
    Maj S (fun p l => ∑ i ∈ s, Φ i p l) (fun n => ∑ i ∈ s, β i n) := by
  intro p hp
  have h1 := fun n => cf_sum s (fn := fun i => Φ i p) (fun i hi => (h i hi p hp).1) n
  refine ⟨(h1 0).1, fun n => ?_⟩
  rw [(h1 n).2]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => (h i hi p hp).2 n)

theorem Maj.tsum {Φ : ℕ → P → ℂ → F} {β : ℕ → ℕ → ℝ} (h : ∀ k, Maj S (Φ k) (β k))
    (h0 : ∀ k n, 0 ≤ β k n) (hβ : ∀ n, Summable fun k => β k n)
    (hu : ∀ p ∈ S, ∃ r : ℝ, 0 < r ∧ ∃ u : ℕ → ℝ, Summable u ∧
      (∀ k, DifferentiableOn ℂ (Φ k p) (ball 0 r)) ∧ ∀ k, ∀ z ∈ ball (0 : ℂ) r, ‖Φ k p z‖ ≤ u k) :
    Maj S (fun p t => ∑' k, Φ k p t) (fun n => ∑' k, β k n) := by
  intro p hp
  obtain ⟨r, hr, u, hus, hd, hb⟩ := hu p hp
  have hsum : ∀ z ∈ ball (0 : ℂ) r, Summable fun k => Φ k p z := fun z hz =>
    Summable.of_norm_bounded u hus fun k => hb k z hz
  have hdtail : ∀ N, DifferentiableOn ℂ (fun t => ∑' k, Φ (k + N) p t) (ball 0 r) := by
    intro N
    exact Complex.differentiableOn_tsum_of_summable_norm ((summable_nat_add_iff N).2 hus)
      (fun k => hd _) isOpen_ball fun k z hz => hb _ z hz
  have han : ∀ (ψ : ℂ → F), DifferentiableOn ℂ ψ (ball 0 r) → AnalyticAt ℂ ψ 0 := fun ψ hψ =>
    hψ.analyticAt (ball_mem_nhds _ hr)
  have hd0 : DifferentiableOn ℂ (fun t => ∑' k, Φ k p t) (ball 0 r) := by
    simpa using hdtail 0
  refine ⟨han _ hd0, fun n => ?_⟩
  have key : ∀ N, ‖cf n (fun t => ∑' k, Φ k p t)‖ ≤
      (∑' k, β k n) + (∑' k, u (k + N)) / (r / 2) ^ n := by
    intro N
    have hfin := cf_sum (Finset.range N) (fn := fun k => Φ k p) (fun k _ => (h k p hp).1) n
    have e : (fun t => ∑' k, Φ k p t) =ᶠ[𝓝 0]
        fun t => (∑ k ∈ Finset.range N, Φ k p t) + ∑' k, Φ (k + N) p t := by
      filter_upwards [ball_mem_nhds (0 : ℂ) hr] with z hz
      exact (sum_add_tsum_nat_add N (hsum z hz)).symm
    have e2 : cf n (fun t => ∑' k, Φ k p t)
        = cf n (fun t => (∑ k ∈ Finset.range N, Φ k p t) + ∑' k, Φ (k + N) p t) := by
      simp only [cf]; rw [e.iteratedDeriv_eq n]
    rw [e2, cf_add hfin.1 (han _ (hdtail N)), hfin.2]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => (h k p hp).2 n).trans ?_)
      exact sum_le_tsum _ (fun k _ => h0 k n) (hβ n)
    · have hsub : closedBall (0 : ℂ) (r / 2) ⊆ ball 0 r := closedBall_subset_ball (by linarith)
      refine norm_cf_le (by positivity) ?_ (fun z hz => ?_) n
      · refine DifferentiableOn.diffContOnCl ((hdtail N).mono ?_)
        rw [closure_ball (0 : ℂ) (by positivity : r / 2 ≠ 0)]; exact hsub
      · have hz' := hsub (sphere_subset_closedBall hz)
        exact tsum_of_norm_bounded ((summable_nat_add_iff N).2 hus).hasSum fun k => hb _ z hz'
  have ht : Tendsto (fun N => (∑' k, β k n) + (∑' k, u (k + N)) / (r / 2) ^ n) atTop
      (𝓝 ((∑' k, β k n) + 0 / (r / 2) ^ n)) :=
    ((tendsto_sum_nat_add u).div_const _).const_add _
  rw [zero_div, add_zero] at ht
  exact ge_of_tendsto' ht key

end Maj

/-! ### Holomorphic maps of several variables are analytic -/

section Analytic

variable {d : ℕ}

theorem contDiffOn_nat_of_differentiableOn {U : Set (Fin d → ℂ)} (hU : IsOpen U) (n : ℕ) :
    ∀ f : (Fin d → ℂ) → ℂ, DifferentiableOn ℂ f U → ContDiffOn ℂ n f U := by
  induction n with
  | zero => intro f hf; exact contDiffOn_zero.2 hf.continuousOn
  | succ n ih =>
    intro f hf
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨hf, by simp, ?_⟩
    have h : ContDiffOn ℂ n (fun z => ∑ k, fderiv ℂ f z (Pi.single k 1) •
        (ContinuousLinearMap.proj k : (Fin d → ℂ) →L[ℂ] ℂ)) U :=
      ContDiffOn.sum fun k _ =>
        (ih _ (ImplicitAtlas.Full.DM.Impl.Deformation.OsgoodAux.differentiableOn_fderiv_apply
          hU hf _)).smul contDiffOn_const
    exact h.congr fun z _ => ImplicitAtlas.Full.DM.Impl.Deformation.OsgoodAux.clm_eq_sum _

theorem norm_iteratedFDeriv_le_of_bounded (x0 : Fin d → ℂ) {s : ℝ} (hs : 0 < s) (n : ℕ) :
    ∀ (f : (Fin d → ℂ) → ℂ) (M R : ℝ), DifferentiableOn ℂ f (ball x0 R) →
      (∀ y ∈ ball x0 R, ‖f y‖ ≤ M) → n * s < R → ∀ m : Fin n → (Fin d → ℂ),
      ‖iteratedFDeriv ℂ n f x0 m‖ ≤ M / s ^ n * ∏ i, ‖m i‖ := by
  induction n with
  | zero =>
    intro f M R _ hM hR m
    have : x0 ∈ ball x0 R := mem_ball_self (by simpa using hR)
    simpa using hM x0 this
  | succ n ih =>
    intro f M R hf hM hR m
    have hR0 : 0 < R := lt_of_le_of_lt (by positivity) hR
    have hsR : s ≤ R := by
      refine le_trans ?_ hR.le
      have : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
      nlinarith
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x0 (mem_ball_self hR0))
    obtain ⟨v, hv⟩ : ∃ v, v = m (Fin.last n) := ⟨_, rfl⟩
    have hx0 : x0 ∈ ball x0 R := mem_ball_self hR0
    have hC : ContDiffOn ℂ (n : ℕ) (fderiv ℂ f) (ball x0 R) := by
      have h1 := contDiffOn_nat_of_differentiableOn (isOpen_ball (x := x0) (ε := R)) (n + 1) f hf
      rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball] at h1
      exact h1.2.2
    have e : iteratedFDeriv ℂ (n + 1) f x0 m
        = iteratedFDeriv ℂ n (fun y => fderiv ℂ f y v) x0 (Fin.init m) := by
      rw [iteratedFDeriv_succ_apply_right]
      have h2 := (ContinuousLinearMap.apply ℂ ℂ v).iteratedFDerivWithin_comp_left
        (i := n) (n := (n : ℕ)) (hC x0 hx0) isOpen_ball.uniqueDiffOn hx0 le_rfl
      rw [iteratedFDerivWithin_of_isOpen n isOpen_ball hx0,
        iteratedFDerivWithin_of_isOpen n isOpen_ball hx0] at h2
      have h3 : (⇑(ContinuousLinearMap.apply ℂ ℂ v) ∘ fderiv ℂ f) = fun y => fderiv ℂ f y v := by
        funext y; simp
      rw [h3] at h2
      rw [h2, ← hv]
      rfl
    have hsub : ball x0 (R - s) ⊆ ball x0 R := ball_subset_ball (by linarith)
    have hg : DifferentiableOn ℂ (fun y => fderiv ℂ f y v) (ball x0 (R - s)) :=
      (ImplicitAtlas.Full.DM.Impl.Deformation.OsgoodAux.differentiableOn_fderiv_apply
        isOpen_ball hf v).mono hsub
    have hgb : ∀ y ∈ ball x0 (R - s), ‖fderiv ℂ f y v‖ ≤ M * ‖v‖ / s := by
      intro y hy
      rcases eq_or_ne v 0 with h0 | h0
      · simp [h0]
      have hv0 : 0 < ‖v‖ := norm_pos_iff.2 h0
      have hσ : 0 < s / ‖v‖ := div_pos hs hv0
      have hline : ∀ t : ℂ, ‖t‖ ≤ s / ‖v‖ → y + t • v ∈ ball x0 R := by
        intro t ht
        have h1 : ‖t • v‖ ≤ s := by
          rw [norm_smul]
          exact (mul_le_mul_of_nonneg_right ht hv0.le).trans_eq (div_mul_cancel₀ _ hv0.ne')
        rw [mem_ball_iff_norm, show y + t • v - x0 = (y - x0) + t • v by abel]
        have h2 := mem_ball_iff_norm.1 hy
        exact (norm_add_le _ _).trans_lt (by linarith)
      have hfd : ∀ w ∈ ball x0 R, DifferentiableAt ℂ f w := fun w hw =>
        hf.differentiableAt (isOpen_ball.mem_nhds hw)
      have hcl : DiffContOnCl ℂ (fun t : ℂ => f (y + t • v)) (ball 0 (s / ‖v‖)) := by
        apply DifferentiableOn.diffContOnCl
        rw [closure_ball (0 : ℂ) hσ.ne']
        intro t ht
        have h1 : DifferentiableAt ℂ (fun t : ℂ => y + t • v) t := by fun_prop
        exact ((hfd _ (hline t (by simpa using ht))).comp t h1).differentiableWithinAt
      have hder : HasDerivAt (fun t : ℂ => f (y + t • v)) (fderiv ℂ f y v) 0 := by
        have h1 : HasDerivAt (fun t : ℂ => y + t • v) v 0 := by
          simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add y
        have h2 : HasFDerivAt f (fderiv ℂ f y) (y + (0 : ℂ) • v) := by
          rw [zero_smul, add_zero]; exact (hfd y (hsub hy)).hasFDerivAt
        exact h2.comp_hasDerivAt (0 : ℂ) h1
      rw [← hder.deriv]
      refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (C := M) hσ hcl
        fun t ht => hM _ (hline t (mem_sphere_zero_iff_norm.1 ht).le)).trans_eq ?_
      rw [div_div_eq_mul_div]
    have h1 := ih (fun y => fderiv ℂ f y v) (M * ‖v‖ / s) (R - s) hg hgb (by
      have : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      rw [this] at hR; linarith) (Fin.init m)
    rw [e]
    refine h1.trans_eq ?_
    rw [Fin.prod_univ_castSucc, hv, pow_succ]
    simp only [Fin.init]
    ring

theorem analyticAt_of_differentiableOn_pi {U : Set (Fin d → ℂ)} (hU : IsOpen U)
    {f : (Fin d → ℂ) → ℂ} (hf : DifferentiableOn ℂ f U) {x0 : Fin d → ℂ} (hx0 : x0 ∈ U) :
    AnalyticAt ℂ f x0 := by
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (hU.mem_nhds hx0)
    ((hf.continuousOn.continuousAt (hU.mem_nhds hx0)).norm.eventually_lt_const
      (lt_add_one ‖f x0‖)))
  obtain ⟨M, hMdef⟩ : ∃ M, M = ‖f x0‖ + 1 := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hMdef]; positivity
  have hfb : DifferentiableOn ℂ f (ball x0 R) := hf.mono fun y hy => (hball hy).1
  have hMb : ∀ y ∈ ball x0 R, ‖f y‖ ≤ M := fun y hy => by rw [hMdef]; exact (hball hy).2.le
  obtain ⟨p, hp⟩ : ∃ p : FormalMultilinearSeries ℂ (Fin d → ℂ) ℂ,
      p = fun n => ((n ! : ℂ))⁻¹ • iteratedFDeriv ℂ n f x0 := ⟨_, rfl⟩
  have he1 : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  obtain ⟨r, hr⟩ : ∃ r, r = R / (2 * Real.exp 1) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  have hnorm : ∀ n, ‖p n‖ ≤ M * Real.exp 1 * (Real.exp 1 / R) ^ n := by
    intro n
    have hs : (0 : ℝ) < R / (n + 1) := by positivity
    have h1 : ‖iteratedFDeriv ℂ n f x0‖ ≤ M / (R / (n + 1)) ^ n := by
      refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m => ?_
      refine norm_iteratedFDeriv_le_of_bounded x0 hs n f M R hfb hMb ?_ m
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
      linarith
    have hfac : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
    rw [hp]
    simp only
    have h0 : ‖((n ! : ℂ))⁻¹‖ = ((n ! : ℝ))⁻¹ := by rw [norm_inv, RCLike.norm_natCast]
    refine (norm_smul_le (((n ! : ℂ))⁻¹) (iteratedFDeriv ℂ n f x0)).trans ?_
    rw [h0]
    refine (mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hfac.le)).trans ?_
    have h2 : ((n : ℝ) + 1) ^ n / n ! ≤ Real.exp 1 ^ (n + 1) := by
      rw [← Real.exp_nat_mul, mul_one, Nat.cast_add_one]
      exact Real.pow_div_factorial_le_exp _ (by positivity) n
    have e : ((n ! : ℝ))⁻¹ * (M / (R / (n + 1)) ^ n)
        = M * (((n : ℝ) + 1) ^ n / n !) / R ^ n := by
      rw [div_pow]; field_simp
    rw [e, div_pow]
    have e2 : M * Real.exp 1 * (Real.exp 1 ^ n / R ^ n) = M * Real.exp 1 ^ (n + 1) / R ^ n := by
      rw [pow_succ]; ring
    rw [e2]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hM0) (pow_nonneg hR.le _)
  have hrad : ENNReal.ofReal r ≤ p.radius := by
    refine p.le_radius_of_bound (M * Real.exp 1) (r := r.toNNReal) fun n => ?_
    rw [Real.coe_toNNReal _ hr0.le]
    refine (mul_le_mul_of_nonneg_right (hnorm n) (pow_nonneg hr0.le _)).trans ?_
    have e : M * Real.exp 1 * (Real.exp 1 / R) ^ n * r ^ n = M * Real.exp 1 * (1 / 2) ^ n := by
      rw [mul_assoc, ← mul_pow]
      congr 2
      rw [hr]; field_simp; ring
    rw [e]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  refine HasFPowerSeriesOnBall.analyticAt (p := p) (r := ENNReal.ofReal r)
    ⟨hrad, ENNReal.ofReal_pos.2 hr0, fun {y} hy => ?_⟩
  have hyr : ‖y‖ < r := by
    rw [EMetric.mem_ball, edist_zero_right, ← ofReal_norm_eq_coe_nnnorm] at hy
    exact (ENNReal.ofReal_lt_ofReal_iff hr0).1 hy
  have hrR : 2 * r < R := by
    have h1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.2 one_pos
    rw [hr, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith
  have hline : ∀ t ∈ ball (0 : ℂ) 2, x0 + t • y ∈ ball x0 R := by
    intro t ht
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul]
    have h1 : ‖t‖ < 2 := mem_ball_zero_iff.1 ht
    have h2 : ‖t‖ * ‖y‖ ≤ 2 * r := mul_le_mul h1.le hyr.le (norm_nonneg _) (by norm_num)
    linarith
  have hC : ∀ n : ℕ, ContDiffOn ℂ n f (ball x0 R) := fun n =>
    contDiffOn_nat_of_differentiableOn isOpen_ball n f hfb
  have hit : ∀ n, ∀ t ∈ ball (0 : ℂ) 2, iteratedDeriv n (fun t : ℂ => f (x0 + t • y)) t
      = iteratedFDeriv ℂ n f (x0 + t • y) (fun _ => y) := by
    intro n
    induction n with
    | zero => intro t _; simp
    | succ n ih =>
      intro t ht
      have hev : iteratedDeriv n (fun t : ℂ => f (x0 + t • y)) =ᶠ[𝓝 t]
          fun t => iteratedFDeriv ℂ n f (x0 + t • y) (fun _ => y) := by
        filter_upwards [isOpen_ball.mem_nhds ht] with w hw using ih w hw
      rw [iteratedDeriv_succ, hev.deriv_eq]
      have hw := hline t ht
      have hdi : DifferentiableAt ℂ (iteratedFDeriv ℂ n f) (x0 + t • y) := by
        have h1 := (hC (n + 1)).differentiableOn_iteratedFDerivWithin (m := n)
          (by exact_mod_cast Nat.lt_succ_self n) isOpen_ball.uniqueDiffOn
        have h2 := h1.differentiableAt (isOpen_ball.mem_nhds hw)
        refine h2.congr_of_eventuallyEq ?_
        filter_upwards [isOpen_ball.mem_nhds hw] with z hz
        exact (iteratedFDerivWithin_of_isOpen n isOpen_ball hz).symm
      have h3 : HasDerivAt (fun t : ℂ => x0 + t • y) y t := by
        simpa using ((hasDerivAt_id t).smul_const y).const_add x0
      have h4 := (hdi.hasFDerivAt.comp_hasDerivAt t h3)
      have h5 := (ContinuousMultilinearMap.apply ℂ (fun _ : Fin n => Fin d → ℂ) ℂ
        (fun _ => y)).hasFDerivAt.comp_hasDerivAt t h4
      rw [iteratedFDeriv_succ_apply_left]
      exact h5.deriv
  have hfn : DifferentiableOn ℂ (fun t : ℂ => f (x0 + t • y)) (ball 0 2) := by
    intro t ht
    have h1 : DifferentiableAt ℂ (fun t : ℂ => x0 + t • y) t := by fun_prop
    exact ((hfb.differentiableAt (isOpen_ball.mem_nhds (hline t ht))).comp t
      h1).differentiableWithinAt
  have h1 := hasSum_cf hfn (z := 1) (mem_ball_zero_iff.2 (by simp))
  rw [one_smul] at h1
  refine h1.congr_fun fun n => ?_
  rw [hp]
  simp only [ContinuousMultilinearMap.smul_apply, one_pow, one_smul, cf]
  rw [hit n 0 (mem_ball_self two_pos), zero_smul, add_zero]

theorem analyticAt_of_differentiableOn {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [FiniteDimensional ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y] [FiniteDimensional ℂ Y]
    {U : Set X} (hU : IsOpen U) {f : X → Y} (hf : DifferentiableOn ℂ f U) {x : X} (hx : x ∈ U) :
    AnalyticAt ℂ f x := by
  obtain ⟨e⟩ : Nonempty (X ≃L[ℂ] (Fin (Module.finrank ℂ X) → ℂ)) :=
    ⟨ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℂ).symm⟩
  obtain ⟨b⟩ : Nonempty (Basis (Fin (Module.finrank ℂ Y)) ℂ Y) := ⟨Module.finBasis ℂ Y⟩
  have hV : IsOpen (e.symm ⁻¹' U) := hU.preimage e.symm.continuous
  have key : ∀ i, AnalyticAt ℂ (fun z => b.coord i (f z)) x := by
    intro i
    have hL : Differentiable ℂ (fun y => b.coord i y) :=
      (LinearMap.toContinuousLinearMap (b.coord i)).differentiable
    have h1 : DifferentiableOn ℂ (fun w => b.coord i (f (e.symm w))) (e.symm ⁻¹' U) :=
      hL.comp_differentiableOn (hf.comp e.symm.differentiable.differentiableOn
        (Set.mapsTo_preimage _ _))
    have h2 := analyticAt_of_differentiableOn_pi hV h1 (x0 := e x) (by simpa using hx)
    have h3 := h2.comp (e.toContinuousLinearMap.analyticAt x)
    refine h3.congr (Eventually.of_forall fun z => ?_)
    simp
  have hsum : AnalyticAt ℂ (fun z => ∑ i, b.coord i (f z) • b i) x := by
    have : ∀ s : Finset (Fin (Module.finrank ℂ Y)),
        AnalyticAt ℂ (fun z => ∑ i ∈ s, b.coord i (f z) • b i) x := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using analyticAt_const
      | insert hi ih =>
        simp only [Finset.sum_insert hi]
        exact ((key _).smul analyticAt_const).add ih
    exact this _
  refine hsum.congr (Eventually.of_forall fun z => ?_)
  simpa using b.sum_repr (f z)

end Analytic

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.Cousin
