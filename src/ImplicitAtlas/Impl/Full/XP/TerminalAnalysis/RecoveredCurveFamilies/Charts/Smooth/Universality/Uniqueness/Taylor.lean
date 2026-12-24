import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Leading Taylor coefficients of holomorphic maps

Elementary facts used for the induction on the Taylor order of the difference of two
classifying maps (Arbarello–Cornalba–Griffiths, Ch. XI; Deligne–Mumford 1969, §1).
-/

noncomputable section
open Set Filter Metric
open scoped Topology Nat

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.Uniq

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- The `n`-th Taylor coefficient at the origin. -/
def lead (n : ℕ) (g : ℂ → E) : E := ((n ! : ℂ))⁻¹ • iteratedDeriv n g 0

theorem analyticAt_deriv {g : ℂ → E} {x : ℂ} (h : AnalyticAt ℂ g x) : AnalyticAt ℂ (deriv g) x :=
  ((ContinuousLinearMap.apply ℂ E (1 : ℂ)).analyticAt _).comp h.fderiv

omit [CompleteSpace E] in
theorem iteratedDeriv_eq_zero_of_lead {n : ℕ} {g : ℂ → E} (h : lead n g = 0) :
    iteratedDeriv n g 0 = 0 :=
  (smul_eq_zero.mp h).resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)))

/-- When the lower coefficients vanish, `g τ / τ ^ n` tends to the `n`-th coefficient. -/
theorem tendsto_lead : ∀ (n : ℕ) (g : ℂ → E), AnalyticAt ℂ g 0 →
    (∀ m < n, iteratedDeriv m g 0 = 0) →
    Tendsto (fun τ : ℂ => (τ ^ n)⁻¹ • g τ) (𝓝[≠] 0) (𝓝 (lead n g)) := by
  intro n
  induction n with
  | zero =>
    intro g hg _
    have h : Tendsto g (𝓝[≠] 0) (𝓝 (g 0)) := hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa [lead] using h
  | succ n ih =>
    intro g hg h0
    have h00 : g 0 = 0 := by simpa using h0 0 (Nat.succ_pos n)
    have hd := ih (deriv g) (analyticAt_deriv hg) (fun m hm => by
      rw [← iteratedDeriv_succ']; exact h0 _ (Nat.succ_lt_succ hm))
    have hlead : lead n (deriv g) = ((n : ℂ) + 1) • lead (n + 1) g := by
      unfold lead
      rw [← iteratedDeriv_succ', smul_smul]
      congr 1
      have hn : (n : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
      rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, ← mul_assoc, Nat.cast_add_one,
        mul_inv_cancel₀ hn, one_mul]
    obtain ⟨L, hL⟩ : ∃ L : E, L = lead (n + 1) g := ⟨_, rfl⟩
    rw [← hL] at hlead ⊢
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have h1 := Metric.tendsto_nhds.mp hd (ε / 2) (half_pos hε)
    have h2 := (eventually_nhdsWithin_iff.mp h1).and hg.eventually_analyticAt
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp h2
    refine ⟨δ, hδ, fun τ hτ0 hτδ => ?_⟩
    have hτ : τ ≠ 0 := hτ0
    have hsub : closedBall (0 : ℂ) ‖τ‖ ⊆ ball 0 δ := by
      intro u hu
      rw [mem_closedBall_zero_iff] at hu
      rw [mem_ball_zero_iff]
      rw [dist_zero_right] at hτδ
      exact lt_of_le_of_lt hu hτδ
    have hdiff : ∀ u ∈ closedBall (0 : ℂ) ‖τ‖, HasDerivAt (fun u => g u - u ^ (n + 1) • L)
        (deriv g u - (((n : ℂ) + 1) * u ^ n) • L) u := by
      intro u hu
      have hgu := (hball u (hsub hu)).2.differentiableAt.hasDerivAt
      have hp : HasDerivAt (fun u : ℂ => u ^ (n + 1)) (((n : ℂ) + 1) * u ^ n) u := by
        simpa using hasDerivAt_pow (n + 1) u
      exact hgu.sub (hp.smul_const L)
    have hbound : ∀ u ∈ closedBall (0 : ℂ) ‖τ‖,
        ‖deriv (fun u => g u - u ^ (n + 1) • L) u‖ ≤ ε / 2 * ‖τ‖ ^ n := by
      intro u hu
      rw [(hdiff u hu).deriv]
      by_cases hu0 : u = 0
      · have hz : deriv g 0 - (((n : ℂ) + 1) * (0 : ℂ) ^ n) • L = 0 := by
          cases n with
          | zero =>
            have : deriv g 0 = L := by
              have h := hlead
              simp [lead] at h
              simpa [lead] using h
            simp [this]
          | succ k =>
            have : deriv g 0 = 0 := by
              have h := h0 1 (by omega)
              rwa [iteratedDeriv_one] at h
            simp [this]
        rw [hu0, hz, norm_zero]
        positivity
      · have hun : u ^ n ≠ 0 := pow_ne_zero _ hu0
        have e : deriv g u - (((n : ℂ) + 1) * u ^ n) • L
            = u ^ n • ((u ^ n)⁻¹ • deriv g u - lead n (deriv g)) := by
          rw [smul_sub, smul_inv_smul₀ hun, hlead, smul_smul, mul_comm]
        have h3 := (hball u (hsub hu)).1 hu0
        rw [dist_eq_norm] at h3
        rw [e, norm_smul, norm_pow, mul_comm]
        rw [mem_closedBall_zero_iff] at hu
        exact mul_le_mul h3.le (pow_le_pow_left₀ (norm_nonneg _) hu n)
          (pow_nonneg (norm_nonneg _) _) (half_pos hε).le
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ)
      (f := fun u => g u - u ^ (n + 1) • L) (s := closedBall (0 : ℂ) ‖τ‖)
      (C := ε / 2 * ‖τ‖ ^ n) (x := 0) (y := τ)
      (fun u hu => (hdiff u hu).differentiableAt) hbound (convex_closedBall _ _)
      (mem_closedBall_self (norm_nonneg _)) (mem_closedBall_zero_iff.mpr le_rfl)
    have hτn : τ ^ (n + 1) ≠ 0 := pow_ne_zero _ hτ
    have e : (τ ^ (n + 1))⁻¹ • g τ - L = (τ ^ (n + 1))⁻¹ • (g τ - τ ^ (n + 1) • L) := by
      rw [smul_sub, inv_smul_smul₀ hτn]
    simp only [h00, zero_pow (Nat.succ_ne_zero n), zero_smul, sub_zero] at hmv
    rw [dist_eq_norm, e, norm_smul, norm_inv, norm_pow]
    have hpos : 0 < ‖τ‖ ^ (n + 1) := pow_pos (norm_pos_iff.mpr hτ) _
    rw [inv_mul_lt_iff₀ hpos]
    refine lt_of_le_of_lt hmv ?_
    have : ε / 2 * ‖τ‖ ^ n * ‖τ‖ = ‖τ‖ ^ (n + 1) * (ε / 2) := by ring
    rw [this]
    exact mul_lt_mul_of_pos_left (half_lt_self hε) hpos

/-- A bound on the `n`-th derivative bounds `g` when the lower coefficients vanish. -/
theorem norm_le_of_iteratedDeriv_le : ∀ (n : ℕ) (g : ℂ → E) (ρ K : ℝ),
    (∀ u ∈ closedBall (0 : ℂ) ρ, AnalyticAt ℂ g u) → (∀ m < n, iteratedDeriv m g 0 = 0) →
    (∀ u ∈ closedBall (0 : ℂ) ρ, ‖iteratedDeriv n g u‖ ≤ K) →
    ∀ τ ∈ closedBall (0 : ℂ) ρ, ‖g τ‖ ≤ K * ‖τ‖ ^ n := by
  intro n
  induction n with
  | zero =>
    intro g ρ K _ _ hK τ hτ
    simpa using hK τ hτ
  | succ n ih =>
    intro g ρ K hg h0 hK τ hτ
    have h00 : g 0 = 0 := by simpa using h0 0 (Nat.succ_pos n)
    have hd := ih (deriv g) ρ K (fun u hu => analyticAt_deriv (hg u hu))
      (fun m hm => by rw [← iteratedDeriv_succ']; exact h0 _ (Nat.succ_lt_succ hm))
      (fun u hu => by rw [← iteratedDeriv_succ']; exact hK u hu)
    have hsub : closedBall (0 : ℂ) ‖τ‖ ⊆ closedBall 0 ρ :=
      closedBall_subset_closedBall (mem_closedBall_zero_iff.mp hτ)
    have hK0 : 0 ≤ K := le_trans (norm_nonneg _) (hK τ hτ)
    have hbound : ∀ u ∈ closedBall (0 : ℂ) ‖τ‖, ‖deriv g u‖ ≤ K * ‖τ‖ ^ n := by
      intro u hu
      refine le_trans (hd u (hsub hu)) (mul_le_mul_of_nonneg_left ?_ hK0)
      exact pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp hu) n
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (f := g)
      (s := closedBall (0 : ℂ) ‖τ‖) (C := K * ‖τ‖ ^ n) (x := 0) (y := τ)
      (fun u hu => (hg u (hsub hu)).differentiableAt) hbound (convex_closedBall _ _)
      (mem_closedBall_self (norm_nonneg _)) (mem_closedBall_zero_iff.mpr le_rfl)
    simp only [h00, sub_zero] at hmv
    rw [pow_succ, ← mul_assoc]
    exact hmv

/-- The partial derivative in the second variable. -/
def D2 (G : ℂ × ℂ → E) : ℂ × ℂ → E := fun q => fderiv ℂ G q (0, 1)

theorem analyticOnNhd_D2_iterate {G : ℂ × ℂ → E} {s : Set (ℂ × ℂ)} (hG : AnalyticOnNhd ℂ G s) :
    ∀ n, AnalyticOnNhd ℂ (D2^[n] G) s := by
  intro n
  induction n with
  | zero => exact hG
  | succ n ih =>
    intro q hq
    rw [Function.iterate_succ_apply']
    exact ((ContinuousLinearMap.apply ℂ E ((0, 1) : ℂ × ℂ)).analyticAt _).comp (ih q hq).fderiv

theorem iteratedDeriv_section {G : ℂ × ℂ → E} {s : Set (ℂ × ℂ)} (hs : IsOpen s)
    (hG : AnalyticOnNhd ℂ G s) : ∀ (n : ℕ), ∀ q ∈ s,
    iteratedDeriv n (fun t => G (q.1, t)) q.2 = D2^[n] G q := by
  intro n
  induction n with
  | zero => intro q _; simp
  | succ n ih =>
    rintro ⟨z, τ⟩ hq
    have ho : IsOpen {t : ℂ | (z, t) ∈ s} := hs.preimage (continuous_const.prod_mk continuous_id)
    have he : iteratedDeriv n (fun t => G (z, t)) =ᶠ[𝓝 τ] fun t => D2^[n] G (z, t) := by
      filter_upwards [ho.mem_nhds hq] with t ht
      exact ih (z, t) ht
    rw [iteratedDeriv_succ, Function.iterate_succ_apply']
    change deriv (iteratedDeriv n fun t => G (z, t)) τ = fderiv ℂ (D2^[n] G) (z, τ) (0, 1)
    rw [he.deriv_eq]
    have h1 := (analyticOnNhd_D2_iterate hG n (z, τ) hq).differentiableAt.hasFDerivAt
    have h2 : HasDerivAt (fun t : ℂ => (z, t)) ((0, 1) : ℂ × ℂ) τ :=
      (hasDerivAt_const τ z).prod (hasDerivAt_id τ)
    exact (h1.comp_hasDerivAt τ h2).deriv

theorem analyticAt_section {G : ℂ × ℂ → E} {R ρ : ℝ} (hG : AnalyticOnNhd ℂ G (ball 0 R ×ˢ ball 0 ρ))
    {z t : ℂ} (hz : z ∈ ball (0 : ℂ) R) (ht : t ∈ ball (0 : ℂ) ρ) :
    AnalyticAt ℂ (fun t => G (z, t)) t :=
  (hG (z, t) ⟨hz, ht⟩).comp₂ analyticAt_const analyticAt_id

/-- The Taylor coefficient depends holomorphically on the parameter. -/
theorem analyticOnNhd_lead {G : ℂ × ℂ → E} {R ρ : ℝ} (hρ : 0 < ρ)
    (hG : AnalyticOnNhd ℂ G (ball 0 R ×ˢ ball 0 ρ)) (n : ℕ) :
    AnalyticOnNhd ℂ (fun z => lead n (fun τ => G (z, τ))) (ball 0 R) := by
  have h : AnalyticOnNhd ℂ (fun z : ℂ => ((n ! : ℂ))⁻¹ • D2^[n] G (z, 0)) (ball 0 R) := by
    intro z hz
    exact analyticAt_const.smul ((analyticOnNhd_D2_iterate hG n (z, 0)
      ⟨hz, mem_ball_self hρ⟩).comp₂ analyticAt_id analyticAt_const)
  refine h.congr isOpen_ball fun z hz => ?_
  have e := iteratedDeriv_section (isOpen_ball.prod isOpen_ball) hG n (z, 0) ⟨hz, mem_ball_self hρ⟩
  simp only at e
  simp only [lead, e]

/-- Leading coefficient along a moving parameter. -/
theorem tendsto_lead_moving {G : ℂ × ℂ → E} {R ρ : ℝ} (hρ : 0 < ρ)
    (hG : AnalyticOnNhd ℂ G (ball 0 R ×ˢ ball 0 ρ)) (n : ℕ)
    (h0 : ∀ z ∈ ball (0 : ℂ) R, ∀ m < n, iteratedDeriv m (fun τ => G (z, τ)) 0 = 0)
    {z0 : ℂ} (hz0 : z0 ∈ ball (0 : ℂ) R) (z' : ℂ → ℂ) (hz' : Tendsto z' (𝓝[≠] 0) (𝓝 z0)) :
    Tendsto (fun τ => (τ ^ n)⁻¹ • G (z' τ, τ)) (𝓝[≠] 0)
      (𝓝 (lead n (fun τ => G (z0, τ)))) := by
  obtain ⟨ε, hε, hεsub⟩ : ∃ ε : ℝ, 0 < ε ∧ closedBall z0 ε ⊆ ball (0 : ℂ) R := by
    obtain ⟨d, hd, hsub⟩ := Metric.isOpen_iff.mp isOpen_ball z0 hz0
    exact ⟨d / 2, half_pos hd, (closedBall_subset_ball (half_lt_self hd)).trans hsub⟩
  have hρ2 : closedBall (0 : ℂ) (ρ / 2) ⊆ ball 0 ρ := closedBall_subset_ball (half_lt_self hρ)
  have hcomp : IsCompact (closedBall z0 ε ×ˢ closedBall (0 : ℂ) (ρ / 2)) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hsubdom : closedBall z0 ε ×ˢ closedBall (0 : ℂ) (ρ / 2) ⊆ ball 0 R ×ˢ ball 0 ρ :=
    prod_mono hεsub hρ2
  obtain ⟨K, hK⟩ := hcomp.exists_bound_of_continuousOn
    ((analyticOnNhd_D2_iterate hG n).continuousOn.mono hsubdom)
  have hbound : ∀ z ∈ closedBall z0 ε, ∀ τ ∈ closedBall (0 : ℂ) (ρ / 2),
      ‖G (z, τ)‖ ≤ K * ‖τ‖ ^ n := by
    intro z hz τ hτ
    refine norm_le_of_iteratedDeriv_le n (fun τ => G (z, τ)) (ρ / 2) K
      (fun u hu => analyticAt_section hG (hεsub hz) (hρ2 hu)) (h0 z (hεsub hz))
      (fun u hu => ?_) τ hτ
    have e := iteratedDeriv_section (isOpen_ball.prod isOpen_ball) hG n (z, u)
      ⟨hεsub hz, hρ2 hu⟩
    simp only at e
    rw [e]
    exact hK (z, u) ⟨hz, hu⟩
  have hdiff : ∀ τ ∈ closedBall (0 : ℂ) (ρ / 2), ∀ z ∈ ball (0 : ℂ) R,
      DifferentiableAt ℂ (fun w => G (w, τ)) z := by
    intro τ hτ z hz
    exact ((hG (z, τ) ⟨hz, hρ2 hτ⟩).comp₂ analyticAt_id analyticAt_const).differentiableAt
  have hlip : ∀ z ∈ closedBall z0 (ε / 2), ∀ τ ∈ closedBall (0 : ℂ) (ρ / 2),
      ‖G (z, τ) - G (z0, τ)‖ ≤ K * ‖τ‖ ^ n / (ε / 2) * ‖z - z0‖ := by
    intro z hz τ hτ
    have hderiv : ∀ x ∈ closedBall z0 (ε / 2),
        ‖deriv (fun w => G (w, τ)) x‖ ≤ K * ‖τ‖ ^ n / (ε / 2) := by
      intro x hx
      have hx' : closedBall x (ε / 2) ⊆ closedBall z0 ε := by
        intro w hw
        rw [mem_closedBall] at hw hx ⊢
        linarith [dist_triangle w x z0]
      refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hε) ?_
        (fun w hw => hbound w (hx' (sphere_subset_closedBall hw)) τ hτ)
      exact DifferentiableOn.diffContOnCl_ball (U := ball (0 : ℂ) R)
        (fun w hw => (hdiff τ hτ w hw).differentiableWithinAt) (hx'.trans hεsub)
    exact Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (f := fun w => G (w, τ))
      (s := closedBall z0 (ε / 2)) (x := z0) (y := z)
      (fun w hw => hdiff τ hτ w
        (hεsub (closedBall_subset_closedBall (half_le_self hε.le) hw)))
      hderiv (convex_closedBall _ _) (mem_closedBall_self (half_pos hε).le) hz
  have h1 := tendsto_lead n (fun τ => G (z0, τ))
    (analyticAt_section hG hz0 (mem_ball_self hρ)) (h0 z0 hz0)
  have h2 : Tendsto (fun τ => (τ ^ n)⁻¹ • (G (z' τ, τ) - G (z0, τ))) (𝓝[≠] 0) (𝓝 0) := by
    have hbd : Tendsto (fun τ => K / (ε / 2) * ‖z' τ - z0‖) (𝓝[≠] 0) (𝓝 0) := by
      have := ((tendsto_iff_norm_sub_tendsto_zero.mp hz').const_mul (K / (ε / 2)))
      simpa using this
    refine squeeze_zero_norm' ?_ hbd
    have e1 : ∀ᶠ τ in 𝓝[≠] (0 : ℂ), τ ∈ closedBall (0 : ℂ) (ρ / 2) :=
      mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ (half_pos hρ))
    have e2 : ∀ᶠ τ in 𝓝[≠] (0 : ℂ), z' τ ∈ closedBall z0 (ε / 2) :=
      hz'.eventually (closedBall_mem_nhds _ (half_pos hε))
    filter_upwards [e1, e2, self_mem_nhdsWithin] with τ hτ hz hτ0
    have hτn : 0 < ‖τ‖ ^ n := pow_pos (norm_pos_iff.mpr hτ0) _
    rw [norm_smul, norm_inv, norm_pow, inv_mul_le_iff₀ hτn]
    refine le_trans (hlip _ hz _ hτ) (le_of_eq ?_)
    ring
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine h3.congr fun τ => ?_
  rw [smul_sub, add_sub_cancel]

/-- Strict differentiability transports scaled differences. -/
theorem tendsto_smul_sub_of_strict {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] {T : F → G} {T' : F →L[ℂ] G} {x0 : F}
    (hT : HasStrictFDerivAt T T' x0) {α : Type*} {l : Filter α} (c : α → ℂ) (x1 x2 : α → F)
    (h1 : Tendsto x1 l (𝓝 x0)) (h2 : Tendsto x2 l (𝓝 x0)) {v : F}
    (hv : Tendsto (fun a => c a • (x1 a - x2 a)) l (𝓝 v)) :
    Tendsto (fun a => c a • (T (x1 a) - T (x2 a))) l (𝓝 (T' v)) := by
  have ho : (fun p : F × F => T p.1 - T p.2 - T' (p.1 - p.2)) =o[𝓝 (x0, x0)]
      fun p : F × F => p.1 - p.2 := hT.isLittleO
  have ho2 := ho.comp_tendsto (h1.prod_mk_nhds h2)
  have ho3 := (Asymptotics.isBigO_refl c l).smul_isLittleO ho2
  have ho4 := ho3.trans_isBigO (hv.isBigO_one ℂ)
  have ho5 := (Asymptotics.isLittleO_one_iff ℂ).mp ho4
  have h3 := ho5.add ((T'.continuous.tendsto v).comp hv)
  rw [zero_add] at h3
  refine h3.congr fun a => ?_
  simp only [Function.comp_apply, map_smul, smul_sub, map_sub]
  abel

/-- A holomorphic function on a disc with vanishing Taylor series vanishes. -/
theorem eq_zero_of_iteratedDeriv {g : ℂ → E} {R : NNReal}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) R)) (h : ∀ n, iteratedDeriv n g 0 = 0)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) : g z = 0 := by
  have e := Complex.taylorSeries_eq_on_ball hg hz
  rw [← e]
  simp [h]

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.Uniq
