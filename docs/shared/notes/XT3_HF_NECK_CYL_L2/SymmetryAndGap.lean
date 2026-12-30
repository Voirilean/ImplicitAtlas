import ImplicitAtlas.Specs.Full.AN.NeckDecay

/-!
# Symmetry Identities, Spectral Gap, and Uniform Lower Bound for `J(t)`

Works in an arbitrary real inner product space `[NormedAddCommGroup V] [NormedSpace ℝ V]
[InnerProductSpace ℝ V]` without `[FiniteDimensional ℝ V]`, `[CompleteSpace V]`, or `J² = -1`.

From `L²`-symmetry of `AN.asymptoticOperator J Γ` on `AN.PeriodicSmooth` sections and
positivity of the variational spectral gap `0 < AN.asymptoticGap J Γ`, we derive:
1. Pointwise skew-symmetry `⟪J t u, v⟫_ℝ = -⟪u, J t v⟫_ℝ`.
2. Pointwise commutator identity `⟪deriv J t u - J t (Γ t u), v⟫_ℝ = ⟪J t u, Γ t v⟫_ℝ`.
3. The unnormalized spectral gap inequality `δ² ∫ ‖ξ‖² ≤ ∫ ‖A_γ ξ‖²`.
4. A uniform lower bound `∃ m > 0, ∀ t v, m * ‖v‖ ≤ ‖J t v‖`, proved using the real-analytic
   `1`-periodic test family `ξ_N(t) = exp(-N sin²(π(t - t₀))) • (v - (sin(2π(t - t₀))/(2π)) • Γ t₀ v)`
   and a Gronwall estimate on `t ↦ ‖J t (u t)‖`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckCylL2

open MeasureTheory Filter Topology Set
open ImplicitAtlas.Full
open scoped InnerProductSpace

section PeriodicCalculus

/-- `∫ t in Set.Icc 0 1, f t = ∫ t in (0 : ℝ)..1, f t`. -/
lemma integral_Icc_zero_one_eq (f : ℝ → ℝ) :
    ∫ t in Icc (0 : ℝ) 1, f t = ∫ t in (0 : ℝ)..1, f t := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le zero_le_one]

/-- Integral of a continuous derivative over `[0, 1]` vanishes when `f 1 = f 0`. -/
lemma integral_Icc_zero_one_deriv_eq_zero {f f' : ℝ → ℝ}
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' t) t)
    (hc : ContinuousOn f' (Icc (0 : ℝ) 1))
    (hper : f 1 = f 0) :
    ∫ t in Icc (0 : ℝ) 1, f' t = 0 := by
  rw [integral_Icc_zero_one_eq]
  have hint : IntervalIntegrable f' volume (0 : ℝ) 1 :=
    hc.intervalIntegrable_of_Icc zero_le_one
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hd t (by rwa [uIcc_of_le zero_le_one] at ht)) hint,
    hper, sub_self]

/-- Continuous `1`-periodic function into a normed group is uniformly bounded. -/
lemma exists_bound_of_continuous_periodic {E : Type*} [NormedAddCommGroup E]
    {F : ℝ → E} (hcont : Continuous F) (hper : ∀ t, F (t + 1) = F t) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, ‖F t‖ ≤ M := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := F) hcont.continuousOn
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  have hadd_int : ∀ (n : ℤ) (t : ℝ), F (t + n) = F t := by
    intro n
    induction n using Int.induction_on with
    | hz => intro t; simp
    | hp n ih =>
      intro t
      have : t + ((n : ℤ) + 1 : ℤ) = (t + (n : ℤ)) + 1 := by push_cast; ring
      rw [this, hper, ih]
    | hn n ih =>
      intro t
      have h1 : t + (-(n : ℤ) - 1 : ℤ) + 1 = t + (-(n : ℤ) : ℤ) := by push_cast; ring
      rw [← hper (t + (-(n : ℤ) - 1 : ℤ)), h1, ih]
  intro t
  let t₀ : ℝ := t - ⌊t⌋
  have ht₀ : t₀ ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  have hEq : t₀ + (⌊t⌋ : ℤ) = t := by simp [t₀]
  rw [← hEq, hadd_int]
  exact le_trans (hB t₀ ht₀) (le_max_left _ _)

/-- A `1`-periodic continuous nonnegative function with zero integral over `[0, 1]` vanishes everywhere. -/
lemma eq_zero_of_integral_Icc_sq_eq_zero {h : ℝ → ℝ}
    (hcont : Continuous h) (hper : ∀ t, h (t + 1) = h t)
    (hint : ∫ t in Icc (0 : ℝ) 1, h t ^ 2 = 0) :
    ∀ t : ℝ, h t = 0 := by
  have hIcc : ∀ t ∈ Icc (0 : ℝ) 1, h t = 0 := by
    have hsq_cont : Continuous fun t => h t ^ 2 := hcont.pow 2
    have hsq_int : ∫ t in (0 : ℝ)..1, h t ^ 2 = 0 := by
      rwa [← integral_Icc_zero_one_eq]
    have hsq_zero : ∀ t ∈ Icc (0 : ℝ) 1, h t ^ 2 = 0 := by
      intro t ht
      by_contra hne
      have hpos : 0 < h t ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
      have hopen : ∀ᶠ x in 𝓝 t, h t ^ 2 / 2 < h x ^ 2 :=
        hsq_cont.continuousAt.eventually (Ioi_mem_nhds (by linarith only [hpos]))
      rw [Metric.eventually_nhds_iff] at hopen
      obtain ⟨δ, hδ, hball⟩ := hopen
      let a : ℝ := max 0 (t - δ / 2)
      let b : ℝ := min 1 (t + δ / 2)
      have hab : a < b := by
        have h1 : 0 < min 1 (t + δ / 2) := lt_min zero_lt_one (by linarith only [ht.1, hδ])
        have h2 : t - δ / 2 < 1 := by linarith only [ht.2, hδ]
        have h3 : t - δ / 2 < t + δ / 2 := by linarith only [hδ]
        exact max_lt h1 (lt_min h2 h3)
      have hsub : ∀ x ∈ Icc a b, h t ^ 2 / 2 ≤ h x ^ 2 := by
        intro x hx
        have hdist : dist x t < δ := by
          rw [Real.dist_eq, abs_lt]
          have hx1 : t - δ / 2 ≤ x := le_trans (le_max_right _ _) hx.1
          have hx2 : x ≤ t + δ / 2 := le_trans hx.2 (min_le_right _ _)
          constructor <;> linarith only [hx1, hx2, hδ]
        exact (hball hdist).le
      have hI1 : ∫ x in a..b, h t ^ 2 / 2 ≤ ∫ x in a..b, h x ^ 2 :=
        intervalIntegral.integral_mono_on hab.le intervalIntegrable_const
          (hsq_cont.intervalIntegrable a b) hsub
      have hI2 : ∫ x in a..b, h x ^ 2 ≤ ∫ x in (0 : ℝ)..1, h x ^ 2 := by
        have ha0 : 0 ≤ a := le_max_left _ _
        have hb1 : b ≤ 1 := min_le_left _ _
        have hsplit1 : (∫ x in (0 : ℝ)..a, h x ^ 2) + (∫ x in a..b, h x ^ 2) =
            ∫ x in (0 : ℝ)..b, h x ^ 2 :=
          intervalIntegral.integral_add_adjacent_intervals
            (hsq_cont.intervalIntegrable (μ := volume) 0 a)
            (hsq_cont.intervalIntegrable (μ := volume) a b)
        have hsplit2 : (∫ x in (0 : ℝ)..b, h x ^ 2) + (∫ x in b..1, h x ^ 2) =
            ∫ x in (0 : ℝ)..1, h x ^ 2 :=
          intervalIntegral.integral_add_adjacent_intervals
            (hsq_cont.intervalIntegrable (μ := volume) 0 b)
            (hsq_cont.intervalIntegrable (μ := volume) b 1)
        have hnn1 : 0 ≤ ∫ x in (0 : ℝ)..a, h x ^ 2 :=
          intervalIntegral.integral_nonneg ha0 fun x _ => sq_nonneg _
        have hnn2 : 0 ≤ ∫ x in b..1, h x ^ 2 :=
          intervalIntegral.integral_nonneg hb1 fun x _ => sq_nonneg _
        linarith only [hsplit1, hsplit2, hnn1, hnn2]
      have hconst : ∫ x in a..b, h t ^ 2 / 2 = (b - a) * (h t ^ 2 / 2) := by
        simp only [intervalIntegral.integral_const, smul_eq_mul]
      have hpos_int : 0 < (b - a) * (h t ^ 2 / 2) :=
        mul_pos (sub_pos.mpr hab) (by linarith only [hpos])
      linarith only [hI1, hI2, hconst, hpos_int, hsq_int]
    intro t ht
    exact sq_eq_zero_iff.mp (hsq_zero t ht)
  have hadd_int : ∀ (n : ℤ) (t : ℝ), h (t + n) = h t := by
    intro n
    induction n using Int.induction_on with
    | hz => intro t; simp
    | hp n ih =>
      intro t
      have : t + ((n : ℤ) + 1 : ℤ) = (t + (n : ℤ)) + 1 := by push_cast; ring
      rw [this, hper, ih]
    | hn n ih =>
      intro t
      have h1 : t + (-(n : ℤ) - 1 : ℤ) + 1 = t + (-(n : ℤ) : ℤ) := by push_cast; ring
      rw [← hper (t + (-(n : ℤ) - 1 : ℤ)), h1, ih]
  intro t
  let t₀ : ℝ := t - ⌊t⌋
  have ht₀ : t₀ ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  have hEq : t₀ + (⌊t⌋ : ℤ) = t := by simp [t₀]
  rw [← hEq, hadd_int]
  exact hIcc t₀ ht₀

end PeriodicCalculus

section SymmetryAndGap

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Helper: `HasDerivAt` of `t ↦ J t u` when `J : ℝ → (V →L[ℝ] V)` is smooth. -/
lemma hasDerivAt_clm_apply {J : ℝ → (V →L[ℝ] V)} (hJ : ContDiff ℝ ⊤ J) (u : V) (t : ℝ) :
    HasDerivAt (fun x => J x u) (deriv J t u) t := by
  have hd : HasDerivAt J (deriv J t) t := (hJ.differentiable le_top t).hasDerivAt
  exact (ContinuousLinearMap.apply ℝ V u).hasFDerivAt.comp_hasDerivAt t hd

/-- Helper: `ContDiff ℝ ⊤` is preserved by `deriv`. -/
lemma contDiff_top_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ ⊤ f) : ContDiff ℝ ⊤ (deriv f) := by
  have h : deriv f = fun t => fderiv ℝ f t 1 := funext fun t => (fderiv_deriv (f := f) (x := t)).symm
  rw [h]
  exact (ContinuousLinearMap.apply ℝ E (1 : ℝ)).contDiff.comp (hf.fderiv_right (m := ⊤) le_top)

/-- Helper: `1`-periodicity of `deriv J`. -/
lemma deriv_periodic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E} (hper : ∀ t, F (t + 1) = F t) (t : ℝ) :
    deriv F (t + 1) = deriv F t := by
  have heq : (fun x : ℝ => F (x + 1)) = F := funext hper
  have h1 := deriv_comp_add_const F (1 : ℝ) t
  simpa [heq] using h1.symm

/-- From `L²`-symmetry of `AN.asymptoticOperator J Γ` on `AN.PeriodicSmooth` sections,
derive pointwise skew-symmetry of `J(t)` and the commutator identity relating `deriv J` and `J Γ`. -/
theorem asymptoticOperator_skew_and_comm
    {J Γ : ℝ → (V →L[ℝ] V)}
    (hJ_per : ∀ t, J (t + 1) = J t) (hΓ_per : ∀ t, Γ (t + 1) = Γ t)
    (hJ_cd : ContDiff ℝ ⊤ J) (hΓ_cd : ContDiff ℝ ⊤ Γ)
    (hsym : ∀ ξ η : ℝ → V, AN.PeriodicSmooth ξ → AN.PeriodicSmooth η →
      ∫ t in Icc (0 : ℝ) 1, ⟪AN.asymptoticOperator J Γ ξ t, η t⟫_ℝ =
        ∫ t in Icc (0 : ℝ) 1, ⟪ξ t, AN.asymptoticOperator J Γ η t⟫_ℝ) :
    (∀ t : ℝ, ∀ u v : V, ⟪J t u, v⟫_ℝ = -⟪u, J t v⟫_ℝ) ∧
    (∀ t : ℝ, ∀ u v : V, ⟪deriv J t u - J t (Γ t u), v⟫_ℝ = ⟪J t u, Γ t v⟫_ℝ) := by
  have hJ'_cd : ContDiff ℝ ⊤ (deriv J) := contDiff_top_deriv hJ_cd
  have hJ'_per : ∀ t, deriv J (t + 1) = deriv J t := deriv_periodic hJ_per
  -- Fundamental identity for scalar periodic smooth `α, β` and vectors `u, v`:
  have hkey : ∀ (α β : ℝ → ℝ) (hα_cd : ContDiff ℝ ⊤ α) (hα_per : ∀ t, α (t + 1) = α t)
      (hβ_cd : ContDiff ℝ ⊤ β) (hβ_per : ∀ t, β (t + 1) = β t) (u v : V),
      ∫ t in Icc (0 : ℝ) 1,
        (deriv α t * β t * (⟪J t u, v⟫_ℝ + ⟪u, J t v⟫_ℝ) +
         α t * β t * (⟪J t (Γ t u), v⟫_ℝ + ⟪u, deriv J t v⟫_ℝ - ⟪u, J t (Γ t v)⟫_ℝ)) = 0 := by
    intro α β hα_cd hα_per hβ_cd hβ_per u v
    let ξ : ℝ → V := fun t => α t • u
    let η : ℝ → V := fun t => β t • v
    have hξ_ps : AN.PeriodicSmooth ξ :=
      ⟨hα_cd.smul contDiff_const, fun t => by simp [ξ, hα_per]⟩
    have hη_ps : AN.PeriodicSmooth η :=
      ⟨hβ_cd.smul contDiff_const, fun t => by simp [η, hβ_per]⟩
    have hξ_d : ∀ t, deriv ξ t = deriv α t • u := fun t =>
      ((hα_cd.differentiable le_top t).hasDerivAt.smul_const u).deriv
    have hη_d : ∀ t, deriv η t = deriv β t • v := fun t =>
      ((hβ_cd.differentiable le_top t).hasDerivAt.smul_const v).deriv
    have hsym_uv := hsym ξ η hξ_ps hη_ps
    -- Integrate by parts on `t ↦ α t * β t * ⟪u, J t v⟫_ℝ`
    let P : ℝ → ℝ := fun t => α t * β t * ⟪u, J t v⟫_ℝ
    let P' : ℝ → ℝ := fun t =>
      deriv α t * β t * ⟪u, J t v⟫_ℝ + α t * deriv β t * ⟪u, J t v⟫_ℝ +
        α t * β t * ⟪u, deriv J t v⟫_ℝ
    have hP_d : ∀ t, HasDerivAt P (P' t) t := by
      intro t
      have ha : HasDerivAt α (deriv α t) t := (hα_cd.differentiable le_top t).hasDerivAt
      have hb : HasDerivAt β (deriv β t) t := (hβ_cd.differentiable le_top t).hasDerivAt
      have hJv : HasDerivAt (fun x => J x v) (deriv J t v) t := hasDerivAt_clm_apply hJ_cd v t
      have hin : HasDerivAt (fun x => ⟪u, J x v⟫_ℝ) ⟪u, deriv J t v⟫_ℝ t := by
        have := (hasDerivAt_const t u).inner ℝ hJv
        simpa [inner_zero_left] using this
      have hab : HasDerivAt (fun x => α x * β x) (deriv α t * β t + α t * deriv β t) t :=
        ha.mul hb
      convert hab.mul hin using 1
      dsimp only [P']
      ring
    have hP'_cont : Continuous P' := by
      have ha' : Continuous (deriv α) := (contDiff_top_deriv hα_cd).continuous
      have hb' : Continuous (deriv β) := (contDiff_top_deriv hβ_cd).continuous
      have h1 : Continuous fun t => ⟪u, J t v⟫_ℝ :=
        continuous_const.inner ((ContinuousLinearMap.apply ℝ V v).continuous.comp hJ_cd.continuous)
      have h2 : Continuous fun t => ⟪u, deriv J t v⟫_ℝ :=
        continuous_const.inner ((ContinuousLinearMap.apply ℝ V v).continuous.comp hJ'_cd.continuous)
      exact ((ha'.mul hβ_cd.continuous).mul h1).add
        ((hα_cd.continuous.mul hb').mul h1) |>.add ((hα_cd.continuous.mul hβ_cd.continuous).mul h2)
    have hP_per : P 1 = P 0 := by
      have h0 : (0 : ℝ) + 1 = 1 := by ring
      dsimp only [P]
      rw [← h0, hα_per, hβ_per, hJ_per]
    have hP_int : ∫ t in Icc (0 : ℝ) 1, P' t = 0 :=
      integral_Icc_zero_one_deriv_eq_zero (fun t _ => hP_d t) hP'_cont.continuousOn hP_per
    -- Rewrite LHS and RHS integrands
    have hLHS : ∀ t, ⟪AN.asymptoticOperator J Γ ξ t, η t⟫_ℝ =
        deriv α t * β t * ⟪J t u, v⟫_ℝ + α t * β t * ⟪J t (Γ t u), v⟫_ℝ := by
      intro t
      simp only [AN.asymptoticOperator, ξ, η, hξ_d, map_add, _root_.map_smul, inner_add_left,
        real_inner_smul_left, real_inner_smul_right]
      ring
    have hRHS : ∀ t, ⟪ξ t, AN.asymptoticOperator J Γ η t⟫_ℝ =
        α t * deriv β t * ⟪u, J t v⟫_ℝ + α t * β t * ⟪u, J t (Γ t v)⟫_ℝ := by
      intro t
      simp only [AN.asymptoticOperator, ξ, η, hη_d, map_add, _root_.map_smul, inner_add_right,
        real_inner_smul_left, real_inner_smul_right]
      ring
    have hsub_eq : ∀ t,
        (deriv α t * β t * (⟪J t u, v⟫_ℝ + ⟪u, J t v⟫_ℝ) +
         α t * β t * (⟪J t (Γ t u), v⟫_ℝ + ⟪u, deriv J t v⟫_ℝ - ⟪u, J t (Γ t v)⟫_ℝ)) =
        (⟪AN.asymptoticOperator J Γ ξ t, η t⟫_ℝ - ⟪ξ t, AN.asymptoticOperator J Γ η t⟫_ℝ) + P' t := by
      intro t
      rw [hLHS t, hRHS t]
      dsimp only [P']
      ring
    have hc_lhs : Continuous fun t => ⟪AN.asymptoticOperator J Γ ξ t, η t⟫_ℝ := by
      have ha' : Continuous (deriv α) := (contDiff_top_deriv hα_cd).continuous
      have h1 : Continuous fun t => ⟪J t u, v⟫_ℝ :=
        ((ContinuousLinearMap.apply ℝ V u).continuous.comp hJ_cd.continuous).inner continuous_const
      have h2 : Continuous fun t => ⟪J t (Γ t u), v⟫_ℝ :=
        ((hJ_cd.continuous.clm_apply
          ((ContinuousLinearMap.apply ℝ V u).continuous.comp hΓ_cd.continuous)).inner continuous_const)
      exact Continuous.congr (((ha'.mul hβ_cd.continuous).mul h1).add
        ((hα_cd.continuous.mul hβ_cd.continuous).mul h2)) (fun t => (hLHS t).symm)
    have hc_rhs : Continuous fun t => ⟪ξ t, AN.asymptoticOperator J Γ η t⟫_ℝ := by
      have hb' : Continuous (deriv β) := (contDiff_top_deriv hβ_cd).continuous
      have h1 : Continuous fun t => ⟪u, J t v⟫_ℝ :=
        continuous_const.inner ((ContinuousLinearMap.apply ℝ V v).continuous.comp hJ_cd.continuous)
      have h2 : Continuous fun t => ⟪u, J t (Γ t v)⟫_ℝ :=
        continuous_const.inner (hJ_cd.continuous.clm_apply
          ((ContinuousLinearMap.apply ℝ V v).continuous.comp hΓ_cd.continuous))
      exact Continuous.congr (((hα_cd.continuous.mul hb').mul h1).add
        ((hα_cd.continuous.mul hβ_cd.continuous).mul h2)) (fun t => (hRHS t).symm)
    have hi_lhs : IntegrableOn (fun t => ⟪AN.asymptoticOperator J Γ ξ t, η t⟫_ℝ) (Icc 0 1) volume :=
      hc_lhs.continuousOn.integrableOn_Icc
    have hi_rhs : IntegrableOn (fun t => ⟪ξ t, AN.asymptoticOperator J Γ η t⟫_ℝ) (Icc 0 1) volume :=
      hc_rhs.continuousOn.integrableOn_Icc
    have hi_P' : IntegrableOn P' (Icc 0 1) volume := hP'_cont.continuousOn.integrableOn_Icc
    have hi_sub : IntegrableOn
        (fun t => ⟪AN.asymptoticOperator J Γ ξ t, η t⟫_ℝ - ⟪ξ t, AN.asymptoticOperator J Γ η t⟫_ℝ)
        (Icc 0 1) volume := hi_lhs.sub hi_rhs
    calc ∫ t in Icc (0 : ℝ) 1,
          (deriv α t * β t * (⟪J t u, v⟫_ℝ + ⟪u, J t v⟫_ℝ) +
           α t * β t * (⟪J t (Γ t u), v⟫_ℝ + ⟪u, deriv J t v⟫_ℝ - ⟪u, J t (Γ t v)⟫_ℝ))
        = ∫ t in Icc (0 : ℝ) 1,
          ((⟪AN.asymptoticOperator J Γ ξ t, η t⟫_ℝ - ⟪ξ t, AN.asymptoticOperator J Γ η t⟫_ℝ) + P' t) := by
            congr 1; funext t; exact hsub_eq t
      _ = (∫ t in Icc (0 : ℝ) 1, ⟪AN.asymptoticOperator J Γ ξ t, η t⟫_ℝ) -
          (∫ t in Icc (0 : ℝ) 1, ⟪ξ t, AN.asymptoticOperator J Γ η t⟫_ℝ) +
          (∫ t in Icc (0 : ℝ) 1, P' t) := by
            rw [integral_add hi_sub hi_P', integral_sub hi_lhs hi_rhs]
      _ = 0 := by rw [hsym_uv, sub_self, zero_add, hP_int]
  -- Step 1: Take `α ≡ 1` and `β = h` to prove `⟪J t (Γ t u), v⟫ + ⟪u, deriv J t v⟫ - ⟪u, J t (Γ t v)⟫ = 0`
  have hcomm_raw : ∀ u v : V, ∀ t : ℝ,
      ⟪J t (Γ t u), v⟫_ℝ + ⟪u, deriv J t v⟫_ℝ - ⟪u, J t (Γ t v)⟫_ℝ = 0 := by
    intro u v
    let h : ℝ → ℝ := fun t => ⟪J t (Γ t u), v⟫_ℝ + ⟪u, deriv J t v⟫_ℝ - ⟪u, J t (Γ t v)⟫_ℝ
    have hh_cd : ContDiff ℝ ⊤ h := by
      have h1 : ContDiff ℝ ⊤ (fun t => J t (Γ t u)) :=
        hJ_cd.clm_apply ((ContinuousLinearMap.apply ℝ V u).contDiff.comp hΓ_cd)
      have h2 : ContDiff ℝ ⊤ (fun t => deriv J t v) :=
        (ContinuousLinearMap.apply ℝ V v).contDiff.comp hJ'_cd
      have h3 : ContDiff ℝ ⊤ (fun t => J t (Γ t v)) :=
        hJ_cd.clm_apply ((ContinuousLinearMap.apply ℝ V v).contDiff.comp hΓ_cd)
      exact (h1.inner ℝ contDiff_const).add (contDiff_const.inner ℝ h2) |>.sub
        (contDiff_const.inner ℝ h3)
    have hh_per : ∀ t, h (t + 1) = h t := fun t => by
      simp only [h, hJ_per, hΓ_per, hJ'_per]
    have hint := hkey (fun _ => 1) h contDiff_const (fun _ => rfl) hh_cd hh_per u v
    have hsimp : ∫ t in Icc (0 : ℝ) 1, h t ^ 2 = 0 := by
      convert hint using 1
      congr 1; funext t
      simp [h, sq]
    exact eq_zero_of_integral_Icc_sq_eq_zero hh_cd.continuous hh_per hsimp
  -- Step 2: Deduce `⟪J t u, v⟫ + ⟪u, J t v⟫ = 0` using `α = sin(2π t)` and `α = cos(2π t)`
  have hskew : ∀ t : ℝ, ∀ u v : V, ⟪J t u, v⟫_ℝ = -⟪u, J t v⟫_ℝ := by
    intro t u v
    let k : ℝ → ℝ := fun x => ⟪J x u, v⟫_ℝ + ⟪u, J x v⟫_ℝ
    have hk_cd : ContDiff ℝ ⊤ k := by
      have h1 : ContDiff ℝ ⊤ (fun x => J x u) :=
        (ContinuousLinearMap.apply ℝ V u).contDiff.comp hJ_cd
      have h2 : ContDiff ℝ ⊤ (fun x => J x v) :=
        (ContinuousLinearMap.apply ℝ V v).contDiff.comp hJ_cd
      exact (h1.inner ℝ contDiff_const).add (contDiff_const.inner ℝ h2)
    have hk_per : ∀ x, k (x + 1) = k x := fun x => by simp only [k, hJ_per]
    let c : ℝ → ℝ := fun x => Real.cos (2 * Real.pi * x)
    let s : ℝ → ℝ := fun x => Real.sin (2 * Real.pi * x)
    have hc_cd : ContDiff ℝ ⊤ c := Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
    have hs_cd : ContDiff ℝ ⊤ s := Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
    have hc_per : ∀ x, c (x + 1) = c x := fun x => by
      dsimp only [c]
      have : 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi := by ring
      rw [this, Real.cos_add_two_pi]
    have hs_per : ∀ x, s (x + 1) = s x := fun x => by
      dsimp only [s]
      have : 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi := by ring
      rw [this, Real.sin_add_two_pi]
    have hs_deriv : ∀ x, deriv s x = 2 * Real.pi * c x := by
      intro x
      have h1 : HasDerivAt (fun y : ℝ => 2 * Real.pi * y) (2 * Real.pi) x := by
        simpa using (hasDerivAt_id x).const_mul (2 * Real.pi)
      have h2 : HasDerivAt s (Real.cos (2 * Real.pi * x) * (2 * Real.pi)) x :=
        (Real.hasDerivAt_sin (2 * Real.pi * x)).comp x h1
      rw [h2.deriv]; dsimp only [c]; ring
    have hc_deriv : ∀ x, deriv c x = -(2 * Real.pi) * s x := by
      intro x
      have h1 : HasDerivAt (fun y : ℝ => 2 * Real.pi * y) (2 * Real.pi) x := by
        simpa using (hasDerivAt_id x).const_mul (2 * Real.pi)
      have h2 : HasDerivAt c (-Real.sin (2 * Real.pi * x) * (2 * Real.pi)) x :=
        (Real.hasDerivAt_cos (2 * Real.pi * x)).comp x h1
      rw [h2.deriv]; dsimp only [s]; ring
    have hint1 := hkey s (fun x => c x * k x) hs_cd hs_per (hc_cd.mul hk_cd)
      (fun x => by simp [hc_per, hk_per]) u v
    have hint2 := hkey c (fun x => s x * k x) hc_cd hc_per (hs_cd.mul hk_cd)
      (fun x => by simp [hs_per, hk_per]) u v
    have h1 : ∫ x in Icc (0 : ℝ) 1, c x ^ 2 * k x ^ 2 = 0 := by
      have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have hmul : (2 * Real.pi) * ∫ x in Icc (0 : ℝ) 1, c x ^ 2 * k x ^ 2 = 0 := by
        rw [← integral_mul_left]
        convert hint1 using 1
        congr 1; funext x
        rw [hcomm_raw u v x, mul_zero, add_zero, hs_deriv x]
        dsimp only [k]
        ring
      exact (mul_eq_zero.mp hmul).resolve_left hpi
    have h2 : ∫ x in Icc (0 : ℝ) 1, s x ^ 2 * k x ^ 2 = 0 := by
      have hpi : -(2 * Real.pi : ℝ) ≠ 0 := by
        have : (0 : ℝ) < 2 * Real.pi := by positivity
        linarith only [this]
      have hmul : -(2 * Real.pi) * ∫ x in Icc (0 : ℝ) 1, s x ^ 2 * k x ^ 2 = 0 := by
        rw [← integral_mul_left]
        convert hint2 using 1
        congr 1; funext x
        rw [hcomm_raw u v x, mul_zero, add_zero, hc_deriv x]
        dsimp only [k]
        ring
      exact (mul_eq_zero.mp hmul).resolve_left hpi
    have hsum : ∫ x in Icc (0 : ℝ) 1, k x ^ 2 = 0 := by
      have hi1 : IntegrableOn (fun x => c x ^ 2 * k x ^ 2) (Icc 0 1) volume :=
        ((hc_cd.continuous.pow 2).mul (hk_cd.continuous.pow 2)).continuousOn.integrableOn_Icc
      have hi2 : IntegrableOn (fun x => s x ^ 2 * k x ^ 2) (Icc 0 1) volume :=
        ((hs_cd.continuous.pow 2).mul (hk_cd.continuous.pow 2)).continuousOn.integrableOn_Icc
      have hadd : ∫ x in Icc (0 : ℝ) 1, (c x ^ 2 * k x ^ 2 + s x ^ 2 * k x ^ 2) = 0 := by
        rw [integral_add hi1 hi2, h1, h2, add_zero]
      convert hadd using 1
      congr 1; funext x
      have hcs : c x ^ 2 + s x ^ 2 = 1 := Real.cos_sq_add_sin_sq (2 * Real.pi * x)
      calc k x ^ 2 = (c x ^ 2 + s x ^ 2) * k x ^ 2 := by rw [hcs, one_mul]
        _ = c x ^ 2 * k x ^ 2 + s x ^ 2 * k x ^ 2 := by ring
    have hk0 : k t = 0 := eq_zero_of_integral_Icc_sq_eq_zero hk_cd.continuous hk_per hsum t
    dsimp only [k] at hk0
    linarith only [hk0]
  -- Step 3: Differentiate skew-symmetry to get `⟪deriv J t u, v⟫ = -⟪u, deriv J t v⟫`,
  -- and rewrite `hcomm_raw` into the commutator identity.
  have hskew_deriv : ∀ t : ℝ, ∀ u v : V, ⟪deriv J t u, v⟫_ℝ = -⟪u, deriv J t v⟫_ℝ := by
    intro t u v
    have h1 : HasDerivAt (fun x => ⟪J x u, v⟫_ℝ) ⟪deriv J t u, v⟫_ℝ t := by
      have := (hasDerivAt_clm_apply hJ_cd u t).inner ℝ (hasDerivAt_const t v)
      simpa [inner_zero_right] using this
    have h2 : HasDerivAt (fun x => -⟪u, J x v⟫_ℝ) (-⟪u, deriv J t v⟫_ℝ) t := by
      have := ((hasDerivAt_const t u).inner ℝ (hasDerivAt_clm_apply hJ_cd v t)).neg
      simpa [inner_zero_left] using this
    have heq : (fun x => ⟪J x u, v⟫_ℝ) = fun x => -⟪u, J x v⟫_ℝ := funext fun x => hskew x u v
    rw [heq] at h1
    exact h1.unique h2
  refine ⟨hskew, ?_⟩
  intro t u v
  have hr := hcomm_raw u v t
  have hs1 := hskew_deriv t u v
  have hs2 := hskew t u (Γ t v)
  rw [inner_sub_left]
  linarith only [hr, hs1, hs2]

/-- Unnormalized variational spectral gap inequality for any `PeriodicSmooth` section `ξ`. -/
theorem asymptoticGap_le_L2
    {J Γ : ℝ → (V →L[ℝ] V)}
    (hgap : 0 < AN.asymptoticGap J Γ)
    {ξ : ℝ → V} (hξ : AN.PeriodicSmooth ξ) :
    (AN.asymptoticGap J Γ) ^ 2 * ∫ t in Icc (0 : ℝ) 1, ‖ξ t‖ ^ 2 ≤
      ∫ t in Icc (0 : ℝ) 1, ‖AN.asymptoticOperator J Γ ξ t‖ ^ 2 := by
  have hnn_ξ : 0 ≤ ∫ t in Icc (0 : ℝ) 1, ‖ξ t‖ ^ 2 :=
    setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _
  have hnn_L : 0 ≤ ∫ t in Icc (0 : ℝ) 1, ‖AN.asymptoticOperator J Γ ξ t‖ ^ 2 :=
    setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _
  rcases eq_or_lt_of_le hnn_ξ with hzero | hpos
  · rw [← hzero, mul_zero]; exact hnn_L
  · let a : ℝ := AN.cylinderL2Norm ξ
    have ha : 0 < a := Real.sqrt_pos.mpr hpos
    let η : ℝ → V := fun t => a⁻¹ • ξ t
    have hη_ps : AN.PeriodicSmooth η :=
      ⟨contDiff_const.smul hξ.1, fun t => by simp [η, hξ.2]⟩
    have hη_norm : AN.cylinderL2Norm η = 1 := by
      dsimp only [AN.cylinderL2Norm, η]
      have hsq : ∫ t in Icc (0 : ℝ) 1, ‖a⁻¹ • ξ t‖ ^ 2 = (a⁻¹) ^ 2 * ∫ t in Icc (0 : ℝ) 1, ‖ξ t‖ ^ 2 := by
        rw [← integral_mul_left]
        congr 1; funext t
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le), mul_pow]
      rw [hsq]
      have ha2 : a ^ 2 = ∫ t in Icc (0 : ℝ) 1, ‖ξ t‖ ^ 2 := Real.sq_sqrt hnn_ξ
      rw [← ha2, inv_pow, inv_mul_cancel₀ (sq_pos_of_pos ha).ne', Real.sqrt_one]
    have hLη : ∀ t, AN.asymptoticOperator J Γ η t = a⁻¹ • AN.asymptoticOperator J Γ ξ t := by
      intro t
      have hd : deriv η t = a⁻¹ • deriv ξ t :=
        ((hξ.1.differentiable le_top t).hasDerivAt.const_smul a⁻¹).deriv
      simp only [AN.asymptoticOperator, η, hd, _root_.map_smul, map_add, smul_add]
    have hLη_norm : AN.cylinderL2Norm (AN.asymptoticOperator J Γ η) =
        a⁻¹ * AN.cylinderL2Norm (AN.asymptoticOperator J Γ ξ) := by
      dsimp only [AN.cylinderL2Norm]
      have hsq : ∫ t in Icc (0 : ℝ) 1, ‖AN.asymptoticOperator J Γ η t‖ ^ 2 =
          (a⁻¹) ^ 2 * ∫ t in Icc (0 : ℝ) 1, ‖AN.asymptoticOperator J Γ ξ t‖ ^ 2 := by
        rw [← integral_mul_left]
        congr 1; funext t
        rw [hLη t, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le), mul_pow]
      rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr ha.le)]
    have hbdd : BddBelow {c : ℝ | ∃ ζ : ℝ → V, AN.PeriodicSmooth ζ ∧
        AN.cylinderL2Norm ζ = 1 ∧ c = AN.cylinderL2Norm (AN.asymptoticOperator J Γ ζ)} :=
      ⟨0, by rintro _ ⟨_, _, _, rfl⟩; exact Real.sqrt_nonneg _⟩
    have hmem : AN.cylinderL2Norm (AN.asymptoticOperator J Γ η) ∈
        {c : ℝ | ∃ ζ : ℝ → V, AN.PeriodicSmooth ζ ∧
          AN.cylinderL2Norm ζ = 1 ∧ c = AN.cylinderL2Norm (AN.asymptoticOperator J Γ ζ)} :=
      ⟨η, hη_ps, hη_norm, rfl⟩
    have hle : AN.asymptoticGap J Γ ≤ a⁻¹ * AN.cylinderL2Norm (AN.asymptoticOperator J Γ ξ) := by
      rw [← hLη_norm]
      exact csInf_le hbdd hmem
    have hmul : AN.asymptoticGap J Γ * a ≤ AN.cylinderL2Norm (AN.asymptoticOperator J Γ ξ) := by
      have h := mul_le_mul_of_nonneg_left hle ha.le
      rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul] at h
      linarith only [h]
    have hsq := pow_le_pow_left₀ (mul_nonneg hgap.le ha.le) hmul 2
    dsimp only [a, AN.cylinderL2Norm] at hsq
    rw [mul_pow, Real.sq_sqrt hnn_ξ, Real.sq_sqrt hnn_L] at hsq
    exact hsq

/-- Gronwall upper bound on `‖J (t₀ + θ) (u (t₀ + θ))‖` for any smooth curve `u : ℝ → V`
with residual `r(t) = u'(t) + Γ(t) (u(t))` bounded by `R` on `[t₀ - |θ|, t₀ + |θ|]`. -/
lemma gronwall_J_curve
    {J Γ : ℝ → (V →L[ℝ] V)} {M_J M_Γ : ℝ}
    (hJ_cd : ContDiff ℝ ⊤ J)
    (hJ_bd : ∀ t, ‖J t‖ ≤ M_J) (hΓ_bd : ∀ t, ‖Γ t‖ ≤ M_Γ)
    (hM_J : 0 ≤ M_J) (hM_Γ : 0 ≤ M_Γ)
    (hcomm : ∀ t : ℝ, ∀ u v : V, ⟪deriv J t u - J t (Γ t u), v⟫_ℝ = ⟪J t u, Γ t v⟫_ℝ)
    {u u' : ℝ → V} (hu_d : ∀ t, HasDerivAt u (u' t) t)
    {t₀ θ R : ℝ} (hR : 0 ≤ R)
    (hr_bd : ∀ t, |t - t₀| ≤ |θ| → ‖u' t + Γ t (u t)‖ ≤ R) :
    ‖J (t₀ + θ) (u (t₀ + θ))‖ ≤
      Real.exp (M_Γ * |θ|) * (‖J t₀ (u t₀)‖ + |θ| * M_J * R) := by
  -- Prove for every `η > 0` via the smooth regularization `y(t) = √(‖J t (u t)‖² + η²)`
  have hreg : ∀ η : ℝ, 0 < η →
      ‖J (t₀ + θ) (u (t₀ + θ))‖ ≤
        Real.exp (M_Γ * |θ|) * (‖J t₀ (u t₀)‖ + |θ| * M_J * R) + Real.exp (M_Γ * |θ|) * η := by
    intro η hη
    let w : ℝ → V := fun t => J t (u t)
    let g : ℝ → ℝ := fun t => ‖w t‖ ^ 2 + η ^ 2
    let y : ℝ → ℝ := fun t => Real.sqrt (g t)
    have hg_pos : ∀ t, 0 < g t := fun t => by positivity
    have hy_pos : ∀ t, 0 < y t := fun t => Real.sqrt_pos.mpr (hg_pos t)
    have hw_le_y : ∀ t, ‖w t‖ ≤ y t := fun t => by
      rw [← Real.sqrt_sq (norm_nonneg (w t))]
      exact Real.sqrt_le_sqrt (by dsimp only [g]; linarith only [sq_nonneg η])
    have hw_d : ∀ t, HasDerivAt w (deriv J t (u t) + J t (u' t)) t := by
      intro t
      have hJ' : HasDerivAt J (deriv J t) t := (hJ_cd.differentiable le_top t).hasDerivAt
      exact hJ'.clm_apply (hu_d t)
    have hg_d : ∀ t, HasDerivAt g (2 * ⟪deriv J t (u t) + J t (u' t), w t⟫_ℝ) t := by
      intro t
      have hin := (hw_d t).inner ℝ (hw_d t)
      have hsq : HasDerivAt (fun x => ‖w x‖ ^ 2) (2 * ⟪deriv J t (u t) + J t (u' t), w t⟫_ℝ) t := by
        have heq : (fun x => ‖w x‖ ^ 2) = fun x => ⟪w x, w x⟫_ℝ :=
          funext fun x => (real_inner_self_eq_norm_sq (w x)).symm
        rw [heq]
        convert hin using 1
        rw [real_inner_comm (w t)]
        ring
      simpa [g] using hsq.add_const (η ^ 2)
    have hy_d : ∀ t, HasDerivAt y
        (⟪deriv J t (u t) + J t (u' t), w t⟫_ℝ / y t) t := by
      intro t
      have h1 := (hg_d t).sqrt (hg_pos t).ne'
      convert h1 using 1
      dsimp only [y]
      field_simp [(hy_pos t).ne']
      ring
    have hy'_bd : ∀ t, |t - t₀| ≤ |θ| →
        |⟪deriv J t (u t) + J t (u' t), w t⟫_ℝ / y t| ≤ M_Γ * y t + M_J * R := by
      intro t ht
      let r : V := u' t + Γ t (u t)
      have hrew : deriv J t (u t) + J t (u' t) = (deriv J t (u t) - J t (Γ t (u t))) + J t r := by
        dsimp only [r]
        rw [map_add]
        abel
      have hinner : ⟪deriv J t (u t) + J t (u' t), w t⟫_ℝ =
          ⟪w t, Γ t (w t)⟫_ℝ + ⟪J t r, w t⟫_ℝ := by
        rw [hrew, inner_add_left, hcomm t (u t) (w t)]
      have h1 : |⟪w t, Γ t (w t)⟫_ℝ| ≤ M_Γ * ‖w t‖ ^ 2 := by
        calc |⟪w t, Γ t (w t)⟫_ℝ|
            ≤ ‖w t‖ * ‖Γ t (w t)‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖w t‖ * (‖Γ t‖ * ‖w t‖) :=
              mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          _ ≤ ‖w t‖ * (M_Γ * ‖w t‖) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (hΓ_bd t) (norm_nonneg _)) (norm_nonneg _)
          _ = M_Γ * ‖w t‖ ^ 2 := by ring
      have h2 : |⟪J t r, w t⟫_ℝ| ≤ M_J * R * ‖w t‖ := by
        have hJr : ‖J t r‖ ≤ M_J * R := by
          calc ‖J t r‖ ≤ ‖J t‖ * ‖r‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ M_J * R := mul_le_mul (hJ_bd t) (hr_bd t ht) (norm_nonneg _) hM_J
        calc |⟪J t r, w t⟫_ℝ| ≤ ‖J t r‖ * ‖w t‖ := abs_real_inner_le_norm _ _
          _ ≤ M_J * R * ‖w t‖ := mul_le_mul_of_nonneg_right hJr (norm_nonneg _)
      have hnum : |⟪deriv J t (u t) + J t (u' t), w t⟫_ℝ| ≤ (M_Γ * y t + M_J * R) * y t := by
        rw [hinner]
        have hsq_le : ‖w t‖ ^ 2 ≤ y t * y t := by
          have := hw_le_y t
          nlinarith [norm_nonneg (w t), hy_pos t]
        have hw_le : ‖w t‖ ≤ y t := hw_le_y t
        have htri := abs_add_le ⟪w t, Γ t (w t)⟫_ℝ ⟪J t r, w t⟫_ℝ
        have hm1 : M_Γ * ‖w t‖ ^ 2 ≤ M_Γ * (y t * y t) := mul_le_mul_of_nonneg_left hsq_le hM_Γ
        have hm2 : M_J * R * ‖w t‖ ≤ M_J * R * y t :=
          mul_le_mul_of_nonneg_left hw_le (mul_nonneg hM_J hR)
        linarith only [htri, h1, h2, hm1, hm2]
      rw [abs_div, abs_of_pos (hy_pos t), div_le_iff₀ (hy_pos t)]
      exact hnum
    -- Case split on sign of `θ`
    have hy_final : y (t₀ + θ) ≤ Real.exp (M_Γ * |θ|) * (y t₀ + |θ| * (M_J * R)) := by
      rcases le_or_gt 0 θ with hθ | hθ
      · -- `θ ≥ 0`: consider `z(t) = exp(-M_Γ * (t - t₀)) * y(t) - M_J * R * (t - t₀)` on `[t₀, t₀ + θ]`
        let z : ℝ → ℝ := fun t => Real.exp (-(M_Γ * (t - t₀))) * y t - M_J * R * (t - t₀)
        have hz_d : ∀ t ∈ Icc t₀ (t₀ + θ),
            HasDerivAt z
              (Real.exp (-(M_Γ * (t - t₀))) *
                (⟪deriv J t (u t) + J t (u' t), w t⟫_ℝ / y t - M_Γ * y t) - M_J * R) t := by
          intro t _
          have he : HasDerivAt (fun x => Real.exp (-(M_Γ * (x - t₀))))
              (Real.exp (-(M_Γ * (t - t₀))) * (-M_Γ)) t := by
            have hlin : HasDerivAt (fun x => -(M_Γ * (x - t₀))) (-M_Γ) t := by
              have := (((hasDerivAt_id t).sub_const t₀).const_mul M_Γ).neg
              simpa using this
            exact hlin.exp
          have hmul := he.mul (hy_d t)
          have hlin2 : HasDerivAt (fun x => M_J * R * (x - t₀)) (M_J * R) t := by
            simpa using ((hasDerivAt_id t).sub_const t₀).const_mul (M_J * R)
          convert hmul.sub hlin2 using 1
          ring
        have hz_nonpos : ∀ t ∈ Icc t₀ (t₀ + θ),
            Real.exp (-(M_Γ * (t - t₀))) *
              (⟪deriv J t (u t) + J t (u' t), w t⟫_ℝ / y t - M_Γ * y t) - M_J * R ≤ 0 := by
          intro t ht
          have hdist : |t - t₀| ≤ |θ| := by
            rw [abs_of_nonneg (sub_nonneg.mpr ht.1), abs_of_nonneg hθ]
            linarith only [ht.2]
          have hbd := (abs_le.mp (hy'_bd t hdist)).2
          have hexp_le : Real.exp (-(M_Γ * (t - t₀))) ≤ 1 := by
            rw [Real.exp_le_one_iff]
            have : 0 ≤ M_Γ * (t - t₀) := mul_nonneg hM_Γ (sub_nonneg.mpr ht.1)
            linarith only [this]
          have hdiff : ⟪deriv J t (u t) + J t (u' t), w t⟫_ℝ / y t - M_Γ * y t ≤ M_J * R := by
            linarith only [hbd]
          have hprod : Real.exp (-(M_Γ * (t - t₀))) *
              (⟪deriv J t (u t) + J t (u' t), w t⟫_ℝ / y t - M_Γ * y t) ≤
              Real.exp (-(M_Γ * (t - t₀))) * (M_J * R) :=
            mul_le_mul_of_nonneg_left hdiff (Real.exp_pos _).le
          have hprod2 : Real.exp (-(M_Γ * (t - t₀))) * (M_J * R) ≤ 1 * (M_J * R) :=
            mul_le_mul_of_nonneg_right hexp_le (mul_nonneg hM_J hR)
          linarith only [hprod, hprod2]
        have hanti : AntitoneOn z (Icc t₀ (t₀ + θ)) :=
          antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
            (fun t ht => (hz_d t ht).continuousAt.continuousWithinAt)
            (fun t ht => (hz_d t (interior_subset ht)).hasDerivWithinAt)
            (fun t ht => hz_nonpos t (interior_subset ht))
        have hle := hanti ⟨le_rfl, by linarith only [hθ]⟩ ⟨by linarith only [hθ], le_rfl⟩
          (by linarith only [hθ])
        dsimp only [z] at hle
        rw [sub_self, mul_zero, neg_zero, Real.exp_zero, one_mul, mul_zero, sub_zero,
          add_sub_cancel_left] at hle
        rw [abs_of_nonneg hθ]
        have hmul_exp := mul_le_mul_of_nonneg_left (show Real.exp (-(M_Γ * θ)) * y (t₀ + θ) ≤
            y t₀ + M_J * R * θ by linarith only [hle]) (Real.exp_pos (M_Γ * θ)).le
        have hcancel : Real.exp (M_Γ * θ) * (Real.exp (-(M_Γ * θ)) * y (t₀ + θ)) = y (t₀ + θ) := by
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
        rw [hcancel] at hmul_exp
        linarith only [hmul_exp]
      · -- `θ < 0`: consider `z(t) = exp(M_Γ * (t - t₀)) * y(t) + M_J * R * (t - t₀)` on `[t₀ + θ, t₀]`
        let z : ℝ → ℝ := fun t => Real.exp (M_Γ * (t - t₀)) * y t + M_J * R * (t - t₀)
        have hz_d : ∀ t ∈ Icc (t₀ + θ) t₀,
            HasDerivAt z
              (Real.exp (M_Γ * (t - t₀)) *
                (⟪deriv J t (u t) + J t (u' t), w t⟫_ℝ / y t + M_Γ * y t) + M_J * R) t := by
          intro t _
          have he : HasDerivAt (fun x => Real.exp (M_Γ * (x - t₀)))
              (Real.exp (M_Γ * (t - t₀)) * M_Γ) t := by
            have hlin : HasDerivAt (fun x => M_Γ * (x - t₀)) M_Γ t := by
              simpa using ((hasDerivAt_id t).sub_const t₀).const_mul M_Γ
            exact hlin.exp
          have hmul := he.mul (hy_d t)
          have hlin2 : HasDerivAt (fun x => M_J * R * (x - t₀)) (M_J * R) t := by
            simpa using ((hasDerivAt_id t).sub_const t₀).const_mul (M_J * R)
          convert hmul.add hlin2 using 1
          ring
        have hz_nonneg : ∀ t ∈ Icc (t₀ + θ) t₀,
            0 ≤ Real.exp (M_Γ * (t - t₀)) *
              (⟪deriv J t (u t) + J t (u' t), w t⟫_ℝ / y t + M_Γ * y t) + M_J * R := by
          intro t ht
          have hdist : |t - t₀| ≤ |θ| := by
            rw [abs_of_nonpos (sub_nonpos.mpr ht.2), abs_of_neg hθ]
            linarith only [ht.1]
          have hbd := (abs_le.mp (hy'_bd t hdist)).1
          have hexp_le : Real.exp (M_Γ * (t - t₀)) ≤ 1 := by
            rw [Real.exp_le_one_iff]
            exact mul_nonpos_of_nonneg_of_nonpos hM_Γ (sub_nonpos.mpr ht.2)
          have hdiff : -(M_J * R) ≤ ⟪deriv J t (u t) + J t (u' t), w t⟫_ℝ / y t + M_Γ * y t := by
            linarith only [hbd]
          have hprod : Real.exp (M_Γ * (t - t₀)) * (-(M_J * R)) ≤
              Real.exp (M_Γ * (t - t₀)) *
                (⟪deriv J t (u t) + J t (u' t), w t⟫_ℝ / y t + M_Γ * y t) :=
            mul_le_mul_of_nonneg_left hdiff (Real.exp_pos _).le
          have hprod2 : -(M_J * R) ≤ Real.exp (M_Γ * (t - t₀)) * (-(M_J * R)) := by
            have := mul_le_mul_of_nonneg_right hexp_le (mul_nonneg hM_J hR)
            linarith only [this]
          linarith only [hprod, hprod2]
        have hmono : MonotoneOn z (Icc (t₀ + θ) t₀) :=
          monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
            (fun t ht => (hz_d t ht).continuousAt.continuousWithinAt)
            (fun t ht => (hz_d t (interior_subset ht)).hasDerivWithinAt)
            (fun t ht => hz_nonneg t (interior_subset ht))
        have hle := hmono ⟨le_rfl, by linarith only [hθ]⟩ ⟨by linarith only [hθ], le_rfl⟩
          (by linarith only [hθ])
        dsimp only [z] at hle
        rw [sub_self, mul_zero, Real.exp_zero, one_mul, mul_zero, add_zero,
          add_sub_cancel_left] at hle
        rw [abs_of_neg hθ]
        have hmul_exp := mul_le_mul_of_nonneg_left (show Real.exp (M_Γ * θ) * y (t₀ + θ) ≤
            y t₀ + (-θ) * (M_J * R) by linarith only [hle]) (Real.exp_pos (M_Γ * (-θ))).le
        have hcancel : Real.exp (M_Γ * (-θ)) * (Real.exp (M_Γ * θ) * y (t₀ + θ)) = y (t₀ + θ) := by
          rw [← mul_assoc, ← Real.exp_add]
          have : M_Γ * (-θ) + M_Γ * θ = 0 := by ring
          rw [this, Real.exp_zero, one_mul]
        rw [hcancel] at hmul_exp
        exact hmul_exp
    have hy0_le : y t₀ ≤ ‖J t₀ (u t₀)‖ + η := by
      have hsq : g t₀ ≤ (‖J t₀ (u t₀)‖ + η) ^ 2 := by
        dsimp only [g, w]
        nlinarith [norm_nonneg (J t₀ (u t₀)), hη]
      calc y t₀ = Real.sqrt (g t₀) := rfl
        _ ≤ Real.sqrt ((‖J t₀ (u t₀)‖ + η) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = ‖J t₀ (u t₀)‖ + η := Real.sqrt_sq (by positivity)
    calc ‖J (t₀ + θ) (u (t₀ + θ))‖
        ≤ y (t₀ + θ) := hw_le_y (t₀ + θ)
      _ ≤ Real.exp (M_Γ * |θ|) * (y t₀ + |θ| * (M_J * R)) := hy_final
      _ ≤ Real.exp (M_Γ * |θ|) * ((‖J t₀ (u t₀)‖ + η) + |θ| * (M_J * R)) :=
          mul_le_mul_of_nonneg_left (by linarith only [hy0_le]) (Real.exp_pos _).le
      _ = Real.exp (M_Γ * |θ|) * (‖J t₀ (u t₀)‖ + |θ| * M_J * R) +
            Real.exp (M_Γ * |θ|) * η := by ring
  apply le_of_forall_pos_le_add
  intro ε hε
  have hη : 0 < ε / Real.exp (M_Γ * |θ|) := div_pos hε (Real.exp_pos _)
  have h := hreg (ε / Real.exp (M_Γ * |θ|)) hη
  rw [mul_div_cancel₀ _ (Real.exp_pos _).ne'] at h
  exact h

/-- Elementary integral bound: `∫_{-1/2}^{1/2} θ² e^{-8 N θ²} dθ ≤ (1 / 8) * N^{-3/2}` for `N > 0`. -/
lemma integral_sq_exp_le {N : ℝ} (hN : 0 < N) :
    ∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), θ ^ 2 * Real.exp (-(8 * N * θ ^ 2)) ≤
      (1 / 8 : ℝ) / (N * Real.sqrt N) := by
  have hstep : ∀ θ : ℝ, 0 ≤ θ →
      θ ^ 2 * Real.exp (-(8 * N * θ ^ 2)) ≤
        (1 / (2 * Real.sqrt N)) * (θ * Real.exp (-(4 * N * θ ^ 2))) := by
    intro θ hθ
    have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
    -- Show `2 * √N * θ * exp(-4 N θ²) ≤ 1` via `exp(4 N θ²) ≥ 1 + 4 N θ² ≥ 2 √N θ`
    have h1 : 2 * Real.sqrt N * θ ≤ Real.exp (4 * N * θ ^ 2) := by
      have hexp := Real.add_one_le_exp (4 * N * θ ^ 2)
      have hsq : (2 * Real.sqrt N * θ - 1) ^ 2 ≥ 0 := sq_nonneg _
      have hsq_eq : (2 * Real.sqrt N * θ) ^ 2 = 4 * N * θ ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hN.le]; ring
      nlinarith only [hexp, hsq, hsq_eq]
    have h2 : θ * Real.exp (-(4 * N * θ ^ 2)) ≤ 1 / (2 * Real.sqrt N) := by
      rw [Real.exp_neg, le_div_iff₀ (by positivity)]
      have : θ * (Real.exp (4 * N * θ ^ 2))⁻¹ * (2 * Real.sqrt N) =
          (2 * Real.sqrt N * θ) / Real.exp (4 * N * θ ^ 2) := by ring
      rw [this, div_le_one (Real.exp_pos _)]
      exact h1
    have h3 : Real.exp (-(8 * N * θ ^ 2)) =
        Real.exp (-(4 * N * θ ^ 2)) * Real.exp (-(4 * N * θ ^ 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hnn : 0 ≤ θ * Real.exp (-(4 * N * θ ^ 2)) := mul_nonneg hθ (Real.exp_pos _).le
    calc θ ^ 2 * Real.exp (-(8 * N * θ ^ 2))
        = (θ * Real.exp (-(4 * N * θ ^ 2))) * (θ * Real.exp (-(4 * N * θ ^ 2))) := by
            rw [h3]; ring
      _ ≤ (1 / (2 * Real.sqrt N)) * (θ * Real.exp (-(4 * N * θ ^ 2))) :=
          mul_le_mul_of_nonneg_right h2 hnn
  -- Antiderivative of `θ * exp(-4 N θ²)` is `-(1 / (8 N)) * exp(-4 N θ²)`
  have hanti : ∫ θ in (0 : ℝ)..(1 / 2 : ℝ), θ * Real.exp (-(4 * N * θ ^ 2)) ≤ 1 / (8 * N) := by
    let F : ℝ → ℝ := fun θ => -(1 / (8 * N)) * Real.exp (-(4 * N * θ ^ 2))
    have hFd : ∀ θ, HasDerivAt F (θ * Real.exp (-(4 * N * θ ^ 2))) θ := by
      intro θ
      have h1 : HasDerivAt (fun x : ℝ => -(4 * N * x ^ 2)) (-(4 * N * (2 * θ))) θ := by
        have := (((hasDerivAt_pow 2 θ).const_mul (4 * N)).neg)
        simpa using this
      have h2 := (h1.exp).const_mul (-(1 / (8 * N)))
      convert h2 using 1
      field_simp [hN.ne']
      ring
    have hcont : Continuous fun θ => θ * Real.exp (-(4 * N * θ ^ 2)) :=
      continuous_id.mul (Real.continuous_exp.comp ((continuous_const.mul (continuous_pow 2)).neg))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hFd θ) (hcont.intervalIntegrable _ _)]
    dsimp only [F]
    have hpos : 0 < Real.exp (-(4 * N * (1 / 2 : ℝ) ^ 2)) := Real.exp_pos _
    have h0 : Real.exp (-(4 * N * (0 : ℝ) ^ 2)) = 1 := by simp
    rw [h0]
    have hmul : 0 ≤ (1 / (8 * N)) * Real.exp (-(4 * N * (1 / 2 : ℝ) ^ 2)) := by positivity
    linarith only [hmul]
  have hhalf : ∫ θ in (0 : ℝ)..(1 / 2 : ℝ), θ ^ 2 * Real.exp (-(8 * N * θ ^ 2)) ≤
      (1 / 16 : ℝ) / (N * Real.sqrt N) := by
    have hc1 : Continuous fun θ => θ ^ 2 * Real.exp (-(8 * N * θ ^ 2)) :=
      (continuous_pow 2).mul (Real.continuous_exp.comp ((continuous_const.mul (continuous_pow 2)).neg))
    have hc2 : Continuous fun θ => (1 / (2 * Real.sqrt N)) * (θ * Real.exp (-(4 * N * θ ^ 2))) :=
      continuous_const.mul (continuous_id.mul
        (Real.continuous_exp.comp ((continuous_const.mul (continuous_pow 2)).neg)))
    have hle := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (hc1.intervalIntegrable (μ := volume) _ _) (hc2.intervalIntegrable (μ := volume) _ _)
      (fun θ hθ => hstep θ hθ.1)
    rw [intervalIntegral.integral_const_mul] at hle
    have hmul := mul_le_mul_of_nonneg_left hanti (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.sqrt N))
    calc ∫ θ in (0 : ℝ)..(1 / 2 : ℝ), θ ^ 2 * Real.exp (-(8 * N * θ ^ 2))
        ≤ (1 / (2 * Real.sqrt N)) * (1 / (8 * N)) := le_trans hle hmul
      _ = (1 / 16 : ℝ) / (N * Real.sqrt N) := by ring
  have heven : ∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), θ ^ 2 * Real.exp (-(8 * N * θ ^ 2)) =
      2 * ∫ θ in (0 : ℝ)..(1 / 2 : ℝ), θ ^ 2 * Real.exp (-(8 * N * θ ^ 2)) := by
    have hc : Continuous fun θ => θ ^ 2 * Real.exp (-(8 * N * θ ^ 2)) :=
      (continuous_pow 2).mul (Real.continuous_exp.comp ((continuous_const.mul (continuous_pow 2)).neg))
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) (-1 / 2) 0)
      (hc.intervalIntegrable (μ := volume) 0 (1 / 2))]
    have hneg : ∫ θ in (-1 / 2 : ℝ)..(0 : ℝ), θ ^ 2 * Real.exp (-(8 * N * θ ^ 2)) =
        ∫ θ in (0 : ℝ)..(1 / 2 : ℝ), θ ^ 2 * Real.exp (-(8 * N * θ ^ 2)) := by
      have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := (1 / 2 : ℝ))
        (f := fun θ => θ ^ 2 * Real.exp (-(8 * N * θ ^ 2)))
      simp only [neg_zero, neg_sq] at h
      have h1 : -(1 / 2 : ℝ) = -1 / 2 := by ring
      rw [h1] at h
      exact h.symm
    rw [hneg]; ring
  rw [heven]
  calc 2 * ∫ θ in (0 : ℝ)..(1 / 2 : ℝ), θ ^ 2 * Real.exp (-(8 * N * θ ^ 2))
      ≤ 2 * ((1 / 16 : ℝ) / (N * Real.sqrt N)) := mul_le_mul_of_nonneg_left hhalf (by norm_num)
    _ = (1 / 8 : ℝ) / (N * Real.sqrt N) := by ring

/-- Elementary integral bound: `∫_{-1/2}^{1/2} θ⁶ e^{-8 N θ²} dθ ≤ (7 / 128) / (N^3 * √N)` for `N > 0`. -/
lemma integral_pow6_exp_le {N : ℝ} (hN : 0 < N) :
    ∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), θ ^ 6 * Real.exp (-(8 * N * θ ^ 2)) ≤
      (7 / 128 : ℝ) / (N ^ 3 * Real.sqrt N) := by
  have hstep : ∀ θ : ℝ, 0 ≤ θ →
      θ ^ 6 * Real.exp (-(8 * N * θ ^ 2)) ≤
        (7 / (32 * N ^ 2 * Real.sqrt N)) * (θ * Real.exp (-(4 * N * θ ^ 2))) := by
    intro θ hθ
    have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
    -- Let `y = 4 N θ² ≥ 0`. Show `y^{5/2} ≤ 1 + y^3` and `y^3 / 6 + 1 ≤ exp y`,
    -- actually `y^5 ≤ (1 + y^3)^2`? Simpler: `(4 N θ²)^2 * (2 √N θ) = 32 N^2 √N θ^5`
    -- and `(32 N^2 √N θ^5) ≤ 7 * exp(4 N θ²)`:
    -- Let `u = 2 √N θ ≥ 0`, so `u^2 = 4 N θ²` and `u^5 = 32 N^2 √N θ^5`.
    -- We have `u^5 ≤ 1 + u^6` and `1 + u^6 / 6 ≤ exp(u^2)`!
    let u : ℝ := 2 * Real.sqrt N * θ
    have hu0 : 0 ≤ u := by positivity
    have hu2 : u ^ 2 = 4 * N * θ ^ 2 := by
      dsimp only [u]; rw [mul_pow, mul_pow, Real.sq_sqrt hN.le]; ring
    have hu5 : u ^ 5 = 32 * N ^ 2 * Real.sqrt N * θ ^ 5 := by
      dsimp only [u]
      have hsq : Real.sqrt N ^ 2 = N := Real.sq_sqrt hN.le
      calc (2 * Real.sqrt N * θ) ^ 5
          = 32 * (Real.sqrt N ^ 2) ^ 2 * Real.sqrt N * θ ^ 5 := by ring
        _ = 32 * N ^ 2 * Real.sqrt N * θ ^ 5 := by rw [hsq]
    have hexp_ge : 1 + (u ^ 2) ^ 3 / 6 ≤ Real.exp (u ^ 2) := by
      have h3 := Real.sum_le_exp_of_nonneg (sq_nonneg u) 4
      simp [Finset.sum_range_succ, Nat.factorial] at h3
      have hnn1 : 0 ≤ u ^ 2 := sq_nonneg u
      have hnn2 : 0 ≤ (u ^ 2) ^ 2 / 2 := by positivity
      linarith only [h3, hnn1, hnn2]
    have hu5_le : u ^ 5 ≤ 7 * Real.exp (u ^ 2) := by
      have hpoly : u ^ 5 ≤ 1 + u ^ 6 := by
        rcases le_or_gt u 1 with hle1 | hgt1
        · have : u ^ 5 ≤ 1 := pow_le_one₀ hu0 hle1
          linarith only [this, pow_nonneg hu0 6]
        · have : u ^ 5 ≤ u ^ 6 := by
            have := mul_le_mul_of_nonneg_left hgt1.le (pow_nonneg hu0 5)
            simpa [pow_succ] using this
          linarith only [this]
      have hu6 : (u ^ 2) ^ 3 = u ^ 6 := by ring
      rw [hu6] at hexp_ge
      linarith only [hpoly, hexp_ge, Real.exp_pos (u ^ 2)]
    have h2 : θ ^ 5 * Real.exp (-(4 * N * θ ^ 2)) ≤ 7 / (32 * N ^ 2 * Real.sqrt N) := by
      rw [Real.exp_neg, le_div_iff₀ (by positivity)]
      have hrew : θ ^ 5 * (Real.exp (4 * N * θ ^ 2))⁻¹ * (32 * N ^ 2 * Real.sqrt N) =
          u ^ 5 / Real.exp (u ^ 2) := by
        rw [hu5, hu2]; ring
      rw [hrew, div_le_iff₀ (Real.exp_pos _)]
      exact hu5_le
    have h3 : Real.exp (-(8 * N * θ ^ 2)) =
        Real.exp (-(4 * N * θ ^ 2)) * Real.exp (-(4 * N * θ ^ 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hnn : 0 ≤ θ * Real.exp (-(4 * N * θ ^ 2)) := mul_nonneg hθ (Real.exp_pos _).le
    calc θ ^ 6 * Real.exp (-(8 * N * θ ^ 2))
        = (θ ^ 5 * Real.exp (-(4 * N * θ ^ 2))) * (θ * Real.exp (-(4 * N * θ ^ 2))) := by
            rw [h3]; ring
      _ ≤ (7 / (32 * N ^ 2 * Real.sqrt N)) * (θ * Real.exp (-(4 * N * θ ^ 2))) :=
          mul_le_mul_of_nonneg_right h2 hnn
  have hanti : ∫ θ in (0 : ℝ)..(1 / 2 : ℝ), θ * Real.exp (-(4 * N * θ ^ 2)) ≤ 1 / (8 * N) := by
    let F : ℝ → ℝ := fun θ => -(1 / (8 * N)) * Real.exp (-(4 * N * θ ^ 2))
    have hFd : ∀ θ, HasDerivAt F (θ * Real.exp (-(4 * N * θ ^ 2))) θ := by
      intro θ
      have h1 : HasDerivAt (fun x : ℝ => -(4 * N * x ^ 2)) (-(4 * N * (2 * θ))) θ := by
        have := (((hasDerivAt_pow 2 θ).const_mul (4 * N)).neg)
        simpa using this
      have h2 := (h1.exp).const_mul (-(1 / (8 * N)))
      convert h2 using 1
      field_simp [hN.ne']
      ring
    have hcont : Continuous fun θ => θ * Real.exp (-(4 * N * θ ^ 2)) :=
      continuous_id.mul (Real.continuous_exp.comp ((continuous_const.mul (continuous_pow 2)).neg))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hFd θ) (hcont.intervalIntegrable _ _)]
    dsimp only [F]
    have h0 : Real.exp (-(4 * N * (0 : ℝ) ^ 2)) = 1 := by simp
    rw [h0]
    have hmul : 0 ≤ (1 / (8 * N)) * Real.exp (-(4 * N * (1 / 2 : ℝ) ^ 2)) := by positivity
    linarith only [hmul]
  have hhalf : ∫ θ in (0 : ℝ)..(1 / 2 : ℝ), θ ^ 6 * Real.exp (-(8 * N * θ ^ 2)) ≤
      (7 / 256 : ℝ) / (N ^ 3 * Real.sqrt N) := by
    have hc1 : Continuous fun θ => θ ^ 6 * Real.exp (-(8 * N * θ ^ 2)) :=
      (continuous_pow 6).mul (Real.continuous_exp.comp ((continuous_const.mul (continuous_pow 2)).neg))
    have hc2 : Continuous fun θ => (7 / (32 * N ^ 2 * Real.sqrt N)) * (θ * Real.exp (-(4 * N * θ ^ 2))) :=
      continuous_const.mul (continuous_id.mul
        (Real.continuous_exp.comp ((continuous_const.mul (continuous_pow 2)).neg)))
    have hle := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (hc1.intervalIntegrable (μ := volume) _ _) (hc2.intervalIntegrable (μ := volume) _ _)
      (fun θ hθ => hstep θ hθ.1)
    rw [intervalIntegral.integral_const_mul] at hle
    have hmul := mul_le_mul_of_nonneg_left hanti (by positivity : (0 : ℝ) ≤ 7 / (32 * N ^ 2 * Real.sqrt N))
    calc ∫ θ in (0 : ℝ)..(1 / 2 : ℝ), θ ^ 6 * Real.exp (-(8 * N * θ ^ 2))
        ≤ (7 / (32 * N ^ 2 * Real.sqrt N)) * (1 / (8 * N)) := le_trans hle hmul
      _ = (7 / 256 : ℝ) / (N ^ 3 * Real.sqrt N) := by ring
  have heven : ∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), θ ^ 6 * Real.exp (-(8 * N * θ ^ 2)) =
      2 * ∫ θ in (0 : ℝ)..(1 / 2 : ℝ), θ ^ 6 * Real.exp (-(8 * N * θ ^ 2)) := by
    have hc : Continuous fun θ => θ ^ 6 * Real.exp (-(8 * N * θ ^ 2)) :=
      (continuous_pow 6).mul (Real.continuous_exp.comp ((continuous_const.mul (continuous_pow 2)).neg))
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) (-1 / 2) 0)
      (hc.intervalIntegrable (μ := volume) 0 (1 / 2))]
    have hneg : ∫ θ in (-1 / 2 : ℝ)..(0 : ℝ), θ ^ 6 * Real.exp (-(8 * N * θ ^ 2)) =
        ∫ θ in (0 : ℝ)..(1 / 2 : ℝ), θ ^ 6 * Real.exp (-(8 * N * θ ^ 2)) := by
      have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := (1 / 2 : ℝ))
        (f := fun θ => θ ^ 6 * Real.exp (-(8 * N * θ ^ 2)))
      have hpow6 : ∀ x : ℝ, (-x) ^ 6 = x ^ 6 := fun x => by ring
      simp only [neg_zero, neg_sq, hpow6] at h
      have h1 : -(1 / 2 : ℝ) = -1 / 2 := by ring
      rw [h1] at h
      exact h.symm
    rw [hneg]; ring
  rw [heven]
  calc 2 * ∫ θ in (0 : ℝ)..(1 / 2 : ℝ), θ ^ 6 * Real.exp (-(8 * N * θ ^ 2))
      ≤ 2 * ((7 / 256 : ℝ) / (N ^ 3 * Real.sqrt N)) := mul_le_mul_of_nonneg_left hhalf (by norm_num)
    _ = (7 / 128 : ℝ) / (N ^ 3 * Real.sqrt N) := by ring

/-- Jordan inequality in squared form on `[-1/2, 1/2]`:
`4 θ² ≤ sin²(π θ) ≤ π² θ²`. -/
lemma sin_pi_sq_bounds {θ : ℝ} (hθ : |θ| ≤ 1 / 2) :
    4 * θ ^ 2 ≤ Real.sin (Real.pi * θ) ^ 2 ∧ Real.sin (Real.pi * θ) ^ 2 ≤ Real.pi ^ 2 * θ ^ 2 := by
  have hlo : 2 * |θ| ≤ |Real.sin (Real.pi * θ)| := by
    have h1 : 0 ≤ Real.pi * |θ| := mul_nonneg Real.pi_pos.le (abs_nonneg _)
    have h2 : Real.pi * |θ| ≤ Real.pi / 2 := by nlinarith only [hθ, Real.pi_pos]
    have hj := Real.mul_le_sin h1 h2
    have hsin_nn : 0 ≤ Real.sin (Real.pi * |θ|) :=
      Real.sin_nonneg_of_nonneg_of_le_pi h1 (by linarith only [h2, Real.pi_pos])
    have habs_sin : |Real.sin (Real.pi * θ)| = Real.sin (Real.pi * |θ|) := by
      rcases le_or_gt 0 θ with h | h
      · rw [abs_of_nonneg h] at hsin_nn ⊢
        exact abs_of_nonneg hsin_nn
      · have hneg : Real.sin (Real.pi * θ) = -Real.sin (Real.pi * |θ|) := by
          rw [abs_of_neg h, mul_neg, Real.sin_neg, neg_neg]
        rw [hneg, abs_neg, abs_of_nonneg hsin_nn]
    rw [habs_sin]
    have hcancel : 2 / Real.pi * (Real.pi * |θ|) = 2 * |θ| := by
      field_simp [Real.pi_pos.ne']
      ring
    linarith only [hj, hcancel]
  have hhi : |Real.sin (Real.pi * θ)| ≤ Real.pi * |θ| := by
    calc |Real.sin (Real.pi * θ)| ≤ |Real.pi * θ| := Real.abs_sin_le_abs
      _ = Real.pi * |θ| := by rw [abs_mul, abs_of_pos Real.pi_pos]
  constructor
  · have hsq := pow_le_pow_left₀ (by positivity) hlo 2
    rw [sq_abs] at hsq
    calc 4 * θ ^ 2 = (2 * |θ|) ^ 2 := by rw [mul_pow, sq_abs]; norm_num
      _ ≤ Real.sin (Real.pi * θ) ^ 2 := hsq
  · have hsq := pow_le_pow_left₀ (abs_nonneg _) hhi 2
    rw [sq_abs] at hsq
    calc Real.sin (Real.pi * θ) ^ 2 ≤ (Real.pi * |θ|) ^ 2 := hsq
      _ = Real.pi ^ 2 * θ ^ 2 := by rw [mul_pow, sq_abs]

/-- Shift the `[0, 1]` integral of a continuous `1`-periodic function to `[-1/2, 1/2]` around `t₀`. -/
lemma periodic_integral_Icc_shift (t₀ : ℝ) {f : ℝ → ℝ}
    (hfp : ∀ t, f (t + 1) = f t) :
    ∫ t in Icc (0 : ℝ) 1, f t = ∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), f (t₀ + θ) := by
  rw [integral_Icc_zero_one_eq]
  have hper : Function.Periodic f 1 := hfp
  have h1 := hper.intervalIntegral_add_eq (t₀ - 1 / 2) 0
  simp only [zero_add] at h1
  have h2 : t₀ - 1 / 2 + 1 = t₀ + 1 / 2 := by ring
  rw [h2] at h1
  rw [← h1]
  have hcomp := intervalIntegral.integral_comp_add_left (f := f) (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) t₀
  have ha : t₀ + (-1 / 2 : ℝ) = t₀ - 1 / 2 := by ring
  rw [ha] at hcomp
  exact hcomp.symm

/-- Residual bound for the periodic parallel-transport approximation
`u(t) = v - (sin(2π(t - t₀)) / (2π)) • Γ t₀ v`. -/
lemma test_residual_bound
    {Γ : ℝ → (V →L[ℝ] V)} {M_Γ M_Γ' : ℝ}
    (hΓ_cd : ContDiff ℝ ⊤ Γ)
    (hM_Γ : 0 ≤ M_Γ)
    (hΓ_bd : ∀ t, ‖Γ t‖ ≤ M_Γ) (hΓ'_bd : ∀ t, ‖deriv Γ t‖ ≤ M_Γ')
    (t₀ : ℝ) (v : V) {t : ℝ} (ht : |t - t₀| ≤ 1 / 2) :
    ‖-(Real.cos (2 * Real.pi * (t - t₀))) • Γ t₀ v +
        Γ t (v - (Real.sin (2 * Real.pi * (t - t₀)) / (2 * Real.pi)) • Γ t₀ v)‖ ≤
      (M_Γ' + Real.pi ^ 2 * M_Γ + M_Γ ^ 2) * |t - t₀| * ‖v‖ := by
  let sfun : ℝ := Real.sin (2 * Real.pi * (t - t₀)) / (2 * Real.pi)
  have hrew : -(Real.cos (2 * Real.pi * (t - t₀))) • Γ t₀ v +
      Γ t (v - sfun • Γ t₀ v) =
      (Γ t - Γ t₀) v + (1 - Real.cos (2 * Real.pi * (t - t₀))) • Γ t₀ v -
        sfun • Γ t (Γ t₀ v) := by
    rw [map_sub, _root_.map_smul, ContinuousLinearMap.sub_apply, sub_smul, one_smul, neg_smul]
    abel
  rw [hrew]
  have hΓ_diff : ‖Γ t - Γ t₀‖ ≤ M_Γ' * |t - t₀| := by
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := Γ) (s := (univ : Set ℝ)) (C := M_Γ')
      (fun x _ => hΓ_cd.differentiable le_top x)
      (fun x _ => hΓ'_bd x)
      convex_univ (mem_univ t₀) (mem_univ t)
    simpa [Real.norm_eq_abs] using hmvt
  have h1 : ‖(Γ t - Γ t₀) v‖ ≤ M_Γ' * |t - t₀| * ‖v‖ :=
    le_trans (ContinuousLinearMap.le_opNorm _ _)
      (mul_le_mul_of_nonneg_right hΓ_diff (norm_nonneg v))
  have hcos : |1 - Real.cos (2 * Real.pi * (t - t₀))| ≤ Real.pi ^ 2 * |t - t₀| := by
    have htrig : 1 - Real.cos (2 * Real.pi * (t - t₀)) =
        2 * Real.sin (Real.pi * (t - t₀)) ^ 2 := by
      have harg : 2 * Real.pi * (t - t₀) = 2 * (Real.pi * (t - t₀)) := by ring
      rw [harg, Real.cos_two_mul']
      linarith only [Real.cos_sq_add_sin_sq (Real.pi * (t - t₀))]
    rw [htrig, abs_of_nonneg (by positivity)]
    have hsin : |Real.sin (Real.pi * (t - t₀))| ≤ Real.pi * |t - t₀| := by
      calc |Real.sin (Real.pi * (t - t₀))|
          ≤ |Real.pi * (t - t₀)| := Real.abs_sin_le_abs
        _ = Real.pi * |t - t₀| := by rw [abs_mul, abs_of_pos Real.pi_pos]
    have hsin2 : Real.sin (Real.pi * (t - t₀)) ^ 2 ≤ (Real.pi * |t - t₀|) ^ 2 := by
      rw [← sq_abs (Real.sin _)]
      exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
    have hhalf : 2 * |t - t₀| ^ 2 ≤ |t - t₀| := by
      have hnn := abs_nonneg (t - t₀)
      nlinarith only [ht, hnn]
    calc 2 * Real.sin (Real.pi * (t - t₀)) ^ 2
        ≤ 2 * (Real.pi * |t - t₀|) ^ 2 := by linarith only [hsin2]
      _ = Real.pi ^ 2 * (2 * |t - t₀| ^ 2) := by ring
      _ ≤ Real.pi ^ 2 * |t - t₀| := mul_le_mul_of_nonneg_left hhalf (sq_nonneg _)
  have h2 : ‖(1 - Real.cos (2 * Real.pi * (t - t₀))) • Γ t₀ v‖ ≤
      Real.pi ^ 2 * M_Γ * |t - t₀| * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hΓv : ‖Γ t₀ v‖ ≤ M_Γ * ‖v‖ :=
      le_trans (ContinuousLinearMap.le_opNorm _ _)
        (mul_le_mul_of_nonneg_right (hΓ_bd t₀) (norm_nonneg v))
    calc |1 - Real.cos (2 * Real.pi * (t - t₀))| * ‖Γ t₀ v‖
        ≤ (Real.pi ^ 2 * |t - t₀|) * (M_Γ * ‖v‖) :=
          mul_le_mul hcos hΓv (norm_nonneg _) (by positivity)
      _ = Real.pi ^ 2 * M_Γ * |t - t₀| * ‖v‖ := by ring
  have hsfun_bd : |sfun| ≤ |t - t₀| := by
    dsimp only [sfun]
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
      div_le_iff₀ (by positivity)]
    calc |Real.sin (2 * Real.pi * (t - t₀))|
        ≤ |2 * Real.pi * (t - t₀)| := Real.abs_sin_le_abs
      _ = |t - t₀| * (2 * Real.pi) := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]; ring
  have h3 : ‖sfun • Γ t (Γ t₀ v)‖ ≤ M_Γ ^ 2 * |t - t₀| * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hΓ2 : ‖Γ t (Γ t₀ v)‖ ≤ M_Γ ^ 2 * ‖v‖ := by
      calc ‖Γ t (Γ t₀ v)‖ ≤ ‖Γ t‖ * ‖Γ t₀ v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ M_Γ * (M_Γ * ‖v‖) :=
            mul_le_mul (hΓ_bd t)
              (le_trans (ContinuousLinearMap.le_opNorm _ _)
                (mul_le_mul_of_nonneg_right (hΓ_bd t₀) (norm_nonneg v)))
              (norm_nonneg _) hM_Γ
        _ = M_Γ ^ 2 * ‖v‖ := by ring
    calc |sfun| * ‖Γ t (Γ t₀ v)‖
        ≤ |t - t₀| * (M_Γ ^ 2 * ‖v‖) :=
          mul_le_mul hsfun_bd hΓ2 (norm_nonneg _) (abs_nonneg _)
      _ = M_Γ ^ 2 * |t - t₀| * ‖v‖ := by ring
  calc ‖(Γ t - Γ t₀) v + (1 - Real.cos (2 * Real.pi * (t - t₀))) • Γ t₀ v -
          sfun • Γ t (Γ t₀ v)‖
      ≤ ‖(Γ t - Γ t₀) v + (1 - Real.cos (2 * Real.pi * (t - t₀))) • Γ t₀ v‖ +
          ‖sfun • Γ t (Γ t₀ v)‖ := norm_sub_le _ _
    _ ≤ ‖(Γ t - Γ t₀) v‖ + ‖(1 - Real.cos (2 * Real.pi * (t - t₀))) • Γ t₀ v‖ +
          ‖sfun • Γ t (Γ t₀ v)‖ := add_le_add (norm_add_le _ _) le_rfl
    _ ≤ M_Γ' * |t - t₀| * ‖v‖ + Real.pi ^ 2 * M_Γ * |t - t₀| * ‖v‖ +
          M_Γ ^ 2 * |t - t₀| * ‖v‖ := by linarith only [h1, h2, h3]
    _ = (M_Γ' + Real.pi ^ 2 * M_Γ + M_Γ ^ 2) * |t - t₀| * ‖v‖ := by ring

/-- Lower bound on the `L²` norm squared of the localized analytic test section `ξ`. -/
lemma test_L2_lower_bound
    {Γ : ℝ → (V →L[ℝ] V)} {M_Γ N : ℝ}
    (hM_Γ : 0 ≤ M_Γ) (hΓ_bd : ∀ t, ‖Γ t‖ ≤ M_Γ)
    (hN_pos : 0 < N)
    (hinv_le1 : 1 / Real.sqrt N ≤ 1 / 4)
    (hinv_le2 : 1 / Real.sqrt N ≤ 1 / (2 * (M_Γ + 1)))
    (t₀ : ℝ) (v : V) :
    Real.exp (-(2 * Real.pi ^ 2)) / (4 * Real.sqrt N) * ‖v‖ ^ 2 ≤
      ∫ t in Icc (0 : ℝ) 1,
        ‖Real.exp (-(N * Real.sin (Real.pi * (t - t₀)) ^ 2)) •
          (v - (Real.sin (2 * Real.pi * (t - t₀)) / (2 * Real.pi)) • Γ t₀ v)‖ ^ 2 := by
  let φ : ℝ → ℝ := fun t => Real.exp (-(N * Real.sin (Real.pi * (t - t₀)) ^ 2))
  let sfun : ℝ → ℝ := fun t => Real.sin (2 * Real.pi * (t - t₀)) / (2 * Real.pi)
  let u : ℝ → V := fun t => v - sfun t • Γ t₀ v
  let ξ : ℝ → V := fun t => φ t • u t
  have hφ_per : ∀ t, φ (t + 1) = φ t := fun t => by
    dsimp only [φ]
    have : Real.pi * (t + 1 - t₀) = Real.pi * (t - t₀) + Real.pi := by ring
    rw [this, Real.sin_add_pi, neg_sq]
  have hsfun_per : ∀ t, sfun (t + 1) = sfun t := fun t => by
    dsimp only [sfun]
    have : 2 * Real.pi * (t + 1 - t₀) = 2 * Real.pi * (t - t₀) + 2 * Real.pi := by ring
    rw [this, Real.sin_add_two_pi]
  have hξ_per : ∀ t, ‖ξ (t + 1)‖ ^ 2 = ‖ξ t‖ ^ 2 := fun t => by
    simp only [ξ, u, hφ_per, hsfun_per]
  have hcont : Continuous fun t => ‖ξ t‖ ^ 2 := by
    have hφ_c : Continuous φ :=
      Real.continuous_exp.comp
        ((continuous_const.mul ((Real.continuous_sin.comp
          (continuous_const.mul (continuous_id.sub continuous_const))).pow 2)).neg)
    have hs_c : Continuous sfun :=
      (Real.continuous_sin.comp
        (continuous_const.mul (continuous_id.sub continuous_const))).div_const _
    exact ((hφ_c.smul (continuous_const.sub (hs_c.smul continuous_const))).norm).pow 2
  change Real.exp (-(2 * Real.pi ^ 2)) / (4 * Real.sqrt N) * ‖v‖ ^ 2 ≤
    ∫ t in Icc (0 : ℝ) 1, ‖ξ t‖ ^ 2
  rw [periodic_integral_Icc_shift t₀ hξ_per]
  let b : ℝ := 1 / Real.sqrt N
  have hb_pos : 0 < b := by positivity
  have hb_le : b ≤ 1 / 2 := le_trans hinv_le1 (by norm_num)
  have hc_shift : Continuous fun θ => ‖ξ (t₀ + θ)‖ ^ 2 :=
    hcont.comp (continuous_const.add continuous_id)
  have hsub_int : ∫ θ in (0 : ℝ)..b, ‖ξ (t₀ + θ)‖ ^ 2 ≤
      ∫ θ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖ξ (t₀ + θ)‖ ^ 2 := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hc_shift.intervalIntegrable (μ := volume) (-1 / 2) 0)
      (hc_shift.intervalIntegrable (μ := volume) 0 b)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hc_shift.intervalIntegrable (μ := volume) (-1 / 2) b)
      (hc_shift.intervalIntegrable (μ := volume) b (1 / 2))
    have hnn1 : 0 ≤ ∫ θ in (-1 / 2 : ℝ)..(0 : ℝ), ‖ξ (t₀ + θ)‖ ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _
    have hnn2 : 0 ≤ ∫ θ in b..(1 / 2 : ℝ), ‖ξ (t₀ + θ)‖ ^ 2 :=
      intervalIntegral.integral_nonneg hb_le fun _ _ => sq_nonneg _
    linarith only [h1, h2, hnn1, hnn2]
  have hpt : ∀ θ ∈ Icc (0 : ℝ) b,
      Real.exp (-(2 * Real.pi ^ 2)) / 4 * ‖v‖ ^ 2 ≤ ‖ξ (t₀ + θ)‖ ^ 2 := by
    intro θ hθ
    have hθ_abs : |θ| ≤ 1 / 2 := by rw [abs_of_nonneg hθ.1]; exact le_trans hθ.2 hb_le
    have hsfun_le : |sfun (t₀ + θ)| ≤ θ := by
      dsimp only [sfun]
      rw [add_sub_cancel_left, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
        div_le_iff₀ (by positivity)]
      calc |Real.sin (2 * Real.pi * θ)| ≤ |2 * Real.pi * θ| := Real.abs_sin_le_abs
        _ = θ * (2 * Real.pi) := by
            rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
              abs_of_nonneg hθ.1]; ring
    have hu_lo : (1 / 2 : ℝ) * ‖v‖ ≤ ‖u (t₀ + θ)‖ := by
      have hterm : ‖sfun (t₀ + θ) • Γ t₀ v‖ ≤ (1 / 2 : ℝ) * ‖v‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        have hΓv : ‖Γ t₀ v‖ ≤ M_Γ * ‖v‖ :=
          le_trans (ContinuousLinearMap.le_opNorm _ _)
            (mul_le_mul_of_nonneg_right (hΓ_bd t₀) (norm_nonneg v))
        have hθM : θ * M_Γ ≤ 1 / 2 := by
          have h1 : θ ≤ 1 / (2 * (M_Γ + 1)) := le_trans hθ.2 hinv_le2
          have h2 : M_Γ ≤ M_Γ + 1 := by linarith only []
          have h3 : θ * M_Γ ≤ (1 / (2 * (M_Γ + 1))) * (M_Γ + 1) :=
            mul_le_mul h1 h2 hM_Γ (by positivity)
          have h4 : (1 / (2 * (M_Γ + 1))) * (M_Γ + 1) = 1 / 2 := by
            have hne : M_Γ + 1 ≠ 0 := by positivity
            field_simp [hne]; ring
          linarith only [h3, h4]
        calc |sfun (t₀ + θ)| * ‖Γ t₀ v‖ ≤ θ * (M_Γ * ‖v‖) :=
              mul_le_mul hsfun_le hΓv (norm_nonneg _) hθ.1
          _ = (θ * M_Γ) * ‖v‖ := by ring
          _ ≤ (1 / 2 : ℝ) * ‖v‖ := mul_le_mul_of_nonneg_right hθM (norm_nonneg v)
      have htri := norm_sub_norm_le v (sfun (t₀ + θ) • Γ t₀ v)
      dsimp only [u]
      linarith only [htri, hterm]
    have hφ_lo : Real.exp (-(Real.pi ^ 2)) ≤ φ (t₀ + θ) := by
      dsimp only [φ]
      rw [add_sub_cancel_left]
      apply Real.exp_le_exp.mpr
      have hsin2 := (sin_pi_sq_bounds hθ_abs).2
      have hθ2 : θ ^ 2 ≤ 1 / N := by
        have := pow_le_pow_left₀ hθ.1 hθ.2 2
        rwa [div_pow, one_pow, Real.sq_sqrt hN_pos.le] at this
      have hNθ2 : N * θ ^ 2 ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hθ2 hN_pos.le
        rwa [mul_one_div_cancel hN_pos.ne'] at this
      have hprod : N * Real.sin (Real.pi * θ) ^ 2 ≤ N * (Real.pi ^ 2 * θ ^ 2) :=
        mul_le_mul_of_nonneg_left hsin2 hN_pos.le
      have hprod2 : N * (Real.pi ^ 2 * θ ^ 2) ≤ Real.pi ^ 2 := by
        have : N * (Real.pi ^ 2 * θ ^ 2) = Real.pi ^ 2 * (N * θ ^ 2) := by ring
        rw [this]
        exact mul_le_of_le_one_right (sq_nonneg _) hNθ2
      linarith only [hprod, hprod2]
    have hnorm_ξ : ‖ξ (t₀ + θ)‖ = φ (t₀ + θ) * ‖u (t₀ + θ)‖ := by
      dsimp only [ξ]
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [hnorm_ξ, mul_pow]
    have hφ2 : Real.exp (-(2 * Real.pi ^ 2)) ≤ φ (t₀ + θ) ^ 2 := by
      have := pow_le_pow_left₀ (Real.exp_pos _).le hφ_lo 2
      rw [← Real.exp_nat_mul] at this
      simpa [show (2 : ℕ) * -(Real.pi ^ 2) = -(2 * Real.pi ^ 2) by push_cast; ring] using this
    have hu2 : (1 / 4 : ℝ) * ‖v‖ ^ 2 ≤ ‖u (t₀ + θ)‖ ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hu_lo 2
      linarith only [this]
    calc Real.exp (-(2 * Real.pi ^ 2)) / 4 * ‖v‖ ^ 2
        = Real.exp (-(2 * Real.pi ^ 2)) * ((1 / 4 : ℝ) * ‖v‖ ^ 2) := by ring
      _ ≤ φ (t₀ + θ) ^ 2 * ‖u (t₀ + θ)‖ ^ 2 :=
          mul_le_mul hφ2 hu2 (by positivity) (sq_nonneg _)
  have hmono := intervalIntegral.integral_mono_on hb_pos.le
    intervalIntegrable_const (hc_shift.intervalIntegrable (μ := volume) 0 b) hpt
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
  have hrew : b * (Real.exp (-(2 * Real.pi ^ 2)) / 4 * ‖v‖ ^ 2) =
      Real.exp (-(2 * Real.pi ^ 2)) / (4 * Real.sqrt N) * ‖v‖ ^ 2 := by
    dsimp only [b]; ring
  rw [hrew] at hmono
  exact le_trans hmono hsub_int

/-- Pointwise upper bound on `‖A_γ ξ (t₀ + θ)‖²` for `|θ| ≤ 1/2`. -/
lemma test_op_pointwise_bound
    {J Γ : ℝ → (V →L[ℝ] V)} {M_J M_Γ M_Γ' N : ℝ}
    (hJ_cd : ContDiff ℝ ⊤ J) (hΓ_cd : ContDiff ℝ ⊤ Γ)
    (hM_J : 0 ≤ M_J) (hM_Γ : 0 ≤ M_Γ) (hM_Γ' : 0 ≤ M_Γ') (hN_pos : 0 < N)
    (hJ_bd : ∀ t, ‖J t‖ ≤ M_J) (hΓ_bd : ∀ t, ‖Γ t‖ ≤ M_Γ) (hΓ'_bd : ∀ t, ‖deriv Γ t‖ ≤ M_Γ')
    (hcomm : ∀ t : ℝ, ∀ u v : V, ⟪deriv J t u - J t (Γ t u), v⟫_ℝ = ⟪J t u, Γ t v⟫_ℝ)
    (t₀ : ℝ) (v : V) {θ : ℝ} (hθ_abs : |θ| ≤ 1 / 2) :
    let φ : ℝ → ℝ := fun t => Real.exp (-(N * Real.sin (Real.pi * (t - t₀)) ^ 2))
    let u : ℝ → V := fun t => v - (Real.sin (2 * Real.pi * (t - t₀)) / (2 * Real.pi)) • Γ t₀ v
    let ξ : ℝ → V := fun t => φ t • u t
    let C₁ : ℝ := M_Γ' + Real.pi ^ 2 * M_Γ + M_Γ ^ 2
    let E₀ : ℝ := Real.exp (M_Γ / 2)
    ‖AN.asymptoticOperator J Γ ξ (t₀ + θ)‖ ^ 2 ≤
      (4 * Real.pi ^ 4 * E₀ ^ 2 * 4 * N ^ 2 * ‖J t₀ v‖ ^ 2 + 2 * M_J ^ 2 * C₁ ^ 2 * ‖v‖ ^ 2) *
        (θ ^ 2 * Real.exp (-(8 * N * θ ^ 2))) +
      (4 * Real.pi ^ 4 * E₀ ^ 2 * 4 * N ^ 2 * M_J ^ 2 * C₁ ^ 2 * ‖v‖ ^ 2) *
        (θ ^ 6 * Real.exp (-(8 * N * θ ^ 2))) := by
  intro φ u ξ C₁ E₀
  have hC₁ : 0 ≤ C₁ := by positivity
  have hE₀ : 0 < E₀ := Real.exp_pos _
  let φ' : ℝ → ℝ := fun t => -(N * Real.pi * Real.sin (2 * Real.pi * (t - t₀))) * φ t
  let u' : ℝ → V := fun t => -(Real.cos (2 * Real.pi * (t - t₀))) • Γ t₀ v
  let r : ℝ → V := fun t => u' t + Γ t (u t)
  have hφ_d : ∀ t, HasDerivAt φ (φ' t) t := by
    intro t
    have h1 : HasDerivAt (fun x => Real.pi * (x - t₀)) Real.pi t := by
      simpa using ((hasDerivAt_id t).sub_const t₀).const_mul Real.pi
    have h2 : HasDerivAt (fun x => Real.sin (Real.pi * (x - t₀)))
        (Real.cos (Real.pi * (t - t₀)) * Real.pi) t :=
      (Real.hasDerivAt_sin _).comp t h1
    have h3 : HasDerivAt (fun x => Real.sin (Real.pi * (x - t₀)) ^ 2)
        (2 * Real.sin (Real.pi * (t - t₀)) * (Real.cos (Real.pi * (t - t₀)) * Real.pi)) t := by
      simpa [pow_one] using h2.pow 2
    convert ((h3.const_mul N).neg).exp using 1
    dsimp only [φ', φ]
    have h2sin : Real.sin (2 * Real.pi * (t - t₀)) =
        2 * Real.sin (Real.pi * (t - t₀)) * Real.cos (Real.pi * (t - t₀)) := by
      have : 2 * Real.pi * (t - t₀) = 2 * (Real.pi * (t - t₀)) := by ring
      rw [this, Real.sin_two_mul]
    rw [h2sin]; ring
  have hu_d : ∀ t, HasDerivAt u (u' t) t := by
    intro t
    have h1 : HasDerivAt (fun x => 2 * Real.pi * (x - t₀)) (2 * Real.pi) t := by
      simpa using ((hasDerivAt_id t).sub_const t₀).const_mul (2 * Real.pi)
    have h2 : HasDerivAt (fun x => Real.sin (2 * Real.pi * (x - t₀)) / (2 * Real.pi))
        (Real.cos (2 * Real.pi * (t - t₀))) t := by
      have h := ((Real.hasDerivAt_sin _).comp t h1).div_const (2 * Real.pi)
      convert h using 1
      have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      field_simp [hpi]
    have h3 := (hasDerivAt_const t v).sub (h2.smul_const (Γ t₀ v))
    convert h3 using 1
    dsimp only [u']; simp [neg_smul]
  have hξ_d : ∀ t, deriv ξ t = φ' t • u t + φ t • u' t := fun t =>
    ((hφ_d t).smul (hu_d t)).deriv.trans (add_comm _ _)
  have hL_eq : AN.asymptoticOperator J Γ ξ (t₀ + θ) =
      φ' (t₀ + θ) • J (t₀ + θ) (u (t₀ + θ)) + φ (t₀ + θ) • J (t₀ + θ) (r (t₀ + θ)) := by
    dsimp only [AN.asymptoticOperator, r]
    change J (t₀ + θ) (deriv ξ (t₀ + θ) + Γ (t₀ + θ) (φ (t₀ + θ) • u (t₀ + θ))) = _
    rw [hξ_d, _root_.map_smul (Γ (t₀ + θ)), add_assoc, ← smul_add (φ (t₀ + θ)),
      map_add, _root_.map_smul, _root_.map_smul]
  have hφ_hi : φ (t₀ + θ) ≤ Real.exp (-(4 * N * θ ^ 2)) := by
    dsimp only [φ]
    rw [add_sub_cancel_left]
    apply Real.exp_le_exp.mpr
    have h := (sin_pi_sq_bounds hθ_abs).1
    have := mul_le_mul_of_nonneg_left h hN_pos.le
    linarith only [this]
  have hφ'_hi : |φ' (t₀ + θ)| ≤ 2 * Real.pi ^ 2 * N * |θ| * Real.exp (-(4 * N * θ ^ 2)) := by
    dsimp only [φ']
    rw [add_sub_cancel_left, abs_mul, abs_neg, abs_mul, abs_mul,
      abs_of_pos hN_pos, abs_of_pos Real.pi_pos, abs_of_pos (Real.exp_pos _)]
    have hsin : |Real.sin (2 * Real.pi * θ)| ≤ 2 * Real.pi * |θ| := by
      calc |Real.sin (2 * Real.pi * θ)| ≤ |2 * Real.pi * θ| := Real.abs_sin_le_abs
        _ = 2 * Real.pi * |θ| := by
            rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    calc N * Real.pi * |Real.sin (2 * Real.pi * θ)| * φ (t₀ + θ)
        ≤ N * Real.pi * (2 * Real.pi * |θ|) * Real.exp (-(4 * N * θ ^ 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsin (by positivity))
            hφ_hi (Real.exp_pos _).le (by positivity)
      _ = 2 * Real.pi ^ 2 * N * |θ| * Real.exp (-(4 * N * θ ^ 2)) := by ring
  have hJu : ‖J (t₀ + θ) (u (t₀ + θ))‖ ≤ E₀ * (‖J t₀ v‖ + M_J * C₁ * θ ^ 2 * ‖v‖) := by
    have hu0 : u t₀ = v := by simp [u]
    have hg := gronwall_J_curve hJ_cd hJ_bd hΓ_bd hM_J hM_Γ hcomm hu_d
      (t₀ := t₀) (θ := θ) (R := C₁ * |θ| * ‖v‖) (by positivity)
      (fun t ht => by
        have h1 := test_residual_bound hΓ_cd hM_Γ hΓ_bd hΓ'_bd t₀ v (le_trans ht hθ_abs)
        have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hC₁) (norm_nonneg v)
        exact le_trans h1 h2)
    rw [hu0] at hg
    have hexp_le : Real.exp (M_Γ * |θ|) ≤ E₀ := by
      dsimp only [E₀]
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_left hθ_abs hM_Γ
      linarith only [this]
    have hsq_abs : |θ| * M_J * (C₁ * |θ| * ‖v‖) = M_J * C₁ * θ ^ 2 * ‖v‖ := by
      calc |θ| * M_J * (C₁ * |θ| * ‖v‖) = M_J * C₁ * |θ| ^ 2 * ‖v‖ := by ring
        _ = M_J * C₁ * θ ^ 2 * ‖v‖ := by rw [sq_abs]
    rw [hsq_abs] at hg
    exact le_trans hg (mul_le_mul_of_nonneg_right hexp_le (by positivity))
  have hJr : ‖J (t₀ + θ) (r (t₀ + θ))‖ ≤ M_J * C₁ * |θ| * ‖v‖ := by
    have hr_here : ‖r (t₀ + θ)‖ ≤ C₁ * |θ| * ‖v‖ := by
      simpa [r, u', u, add_sub_cancel_left] using
        test_residual_bound hΓ_cd hM_Γ hΓ_bd hΓ'_bd t₀ v (t := t₀ + θ)
          (by simpa [add_sub_cancel_left] using hθ_abs)
    calc ‖J (t₀ + θ) (r (t₀ + θ))‖
        ≤ ‖J (t₀ + θ)‖ * ‖r (t₀ + θ)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ M_J * (C₁ * |θ| * ‖v‖) := mul_le_mul (hJ_bd _) hr_here (norm_nonneg _) hM_J
      _ = M_J * C₁ * |θ| * ‖v‖ := by ring
  have hsum_sq : ∀ x y : V, ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := fun x y => by
    have h1 := norm_add_le x y
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
  rw [hL_eq]
  have hsq_main := hsum_sq (φ' (t₀ + θ) • J (t₀ + θ) (u (t₀ + θ)))
    (φ (t₀ + θ) • J (t₀ + θ) (r (t₀ + θ)))
  have hterm1 : ‖φ' (t₀ + θ) • J (t₀ + θ) (u (t₀ + θ))‖ ^ 2 ≤
      4 * Real.pi ^ 4 * N ^ 2 * θ ^ 2 * Real.exp (-(8 * N * θ ^ 2)) *
        (2 * E₀ ^ 2 * ‖J t₀ v‖ ^ 2 + 2 * E₀ ^ 2 * M_J ^ 2 * C₁ ^ 2 * θ ^ 4 * ‖v‖ ^ 2) := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow]
    have hφ'2 : |φ' (t₀ + θ)| ^ 2 ≤ 4 * Real.pi ^ 4 * N ^ 2 * θ ^ 2 * Real.exp (-(8 * N * θ ^ 2)) := by
      have h := pow_le_pow_left₀ (abs_nonneg _) hφ'_hi 2
      have hexp2 : Real.exp (-(4 * N * θ ^ 2)) ^ 2 = Real.exp (-(8 * N * θ ^ 2)) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      calc |φ' (t₀ + θ)| ^ 2
          ≤ (2 * Real.pi ^ 2 * N * |θ| * Real.exp (-(4 * N * θ ^ 2))) ^ 2 := h
        _ = 4 * Real.pi ^ 4 * N ^ 2 * |θ| ^ 2 * Real.exp (-(4 * N * θ ^ 2)) ^ 2 := by ring
        _ = 4 * Real.pi ^ 4 * N ^ 2 * θ ^ 2 * Real.exp (-(8 * N * θ ^ 2)) := by
            rw [sq_abs, hexp2]
    have hJu2 : ‖J (t₀ + θ) (u (t₀ + θ))‖ ^ 2 ≤
        2 * E₀ ^ 2 * ‖J t₀ v‖ ^ 2 + 2 * E₀ ^ 2 * M_J ^ 2 * C₁ ^ 2 * θ ^ 4 * ‖v‖ ^ 2 := by
      have h := pow_le_pow_left₀ (norm_nonneg _) hJu 2
      have h2 : (‖J t₀ v‖ + M_J * C₁ * θ ^ 2 * ‖v‖) ^ 2 ≤
          2 * ‖J t₀ v‖ ^ 2 + 2 * (M_J * C₁ * θ ^ 2 * ‖v‖) ^ 2 := by
        nlinarith [sq_nonneg (‖J t₀ v‖ - M_J * C₁ * θ ^ 2 * ‖v‖)]
      have h3 : (E₀ * (‖J t₀ v‖ + M_J * C₁ * θ ^ 2 * ‖v‖)) ^ 2 ≤
          E₀ ^ 2 * (2 * ‖J t₀ v‖ ^ 2 + 2 * (M_J * C₁ * θ ^ 2 * ‖v‖) ^ 2) := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_left h2 (sq_nonneg E₀)
      linarith only [h, h3]
    exact mul_le_mul hφ'2 hJu2 (sq_nonneg _) (by positivity)
  have hterm2 : ‖φ (t₀ + θ) • J (t₀ + θ) (r (t₀ + θ))‖ ^ 2 ≤
      M_J ^ 2 * C₁ ^ 2 * ‖v‖ ^ 2 * (θ ^ 2 * Real.exp (-(8 * N * θ ^ 2))) := by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow]
    have hφ2 : φ (t₀ + θ) ^ 2 ≤ Real.exp (-(8 * N * θ ^ 2)) := by
      have h := pow_le_pow_left₀ (Real.exp_pos _).le hφ_hi 2
      calc φ (t₀ + θ) ^ 2 ≤ Real.exp (-(4 * N * θ ^ 2)) ^ 2 := h
        _ = Real.exp (-(8 * N * θ ^ 2)) := by
            rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hJr2 : ‖J (t₀ + θ) (r (t₀ + θ))‖ ^ 2 ≤ M_J ^ 2 * C₁ ^ 2 * θ ^ 2 * ‖v‖ ^ 2 := by
      have h := pow_le_pow_left₀ (norm_nonneg _) hJr 2
      calc ‖J (t₀ + θ) (r (t₀ + θ))‖ ^ 2
          ≤ (M_J * C₁ * |θ| * ‖v‖) ^ 2 := h
        _ = M_J ^ 2 * C₁ ^ 2 * |θ| ^ 2 * ‖v‖ ^ 2 := by ring
        _ = M_J ^ 2 * C₁ ^ 2 * θ ^ 2 * ‖v‖ ^ 2 := by rw [sq_abs]
    calc φ (t₀ + θ) ^ 2 * ‖J (t₀ + θ) (r (t₀ + θ))‖ ^ 2
        ≤ Real.exp (-(8 * N * θ ^ 2)) * (M_J ^ 2 * C₁ ^ 2 * θ ^ 2 * ‖v‖ ^ 2) :=
          mul_le_mul hφ2 hJr2 (sq_nonneg _) (Real.exp_pos _).le
      _ = M_J ^ 2 * C₁ ^ 2 * ‖v‖ ^ 2 * (θ ^ 2 * Real.exp (-(8 * N * θ ^ 2))) := by ring
  linarith only [hsq_main, hterm1, hterm2]

/-- Uniform lower bound for `J(t)` in any real inner product space `V` (without
`[FiniteDimensional ℝ V]`, `[CompleteSpace V]`, or `J² = -1`), deduced from `L²`-symmetry of
`AN.asymptoticOperator J Γ` and positivity of `AN.asymptoticGap J Γ`. -/
theorem exists_lower_bound_J
    {J Γ : ℝ → (V →L[ℝ] V)}
    (hJ_per : ∀ t, J (t + 1) = J t) (hΓ_per : ∀ t, Γ (t + 1) = Γ t)
    (hJ_cd : ContDiff ℝ ⊤ J) (hΓ_cd : ContDiff ℝ ⊤ Γ)
    (hsym : ∀ ξ η : ℝ → V, AN.PeriodicSmooth ξ → AN.PeriodicSmooth η →
      ∫ t in Icc (0 : ℝ) 1, ⟪AN.asymptoticOperator J Γ ξ t, η t⟫_ℝ =
        ∫ t in Icc (0 : ℝ) 1, ⟪ξ t, AN.asymptoticOperator J Γ η t⟫_ℝ)
    (hgap : 0 < AN.asymptoticGap J Γ) :
    ∃ m : ℝ, 0 < m ∧ ∀ t : ℝ, ∀ v : V, m * ‖v‖ ≤ ‖J t v‖ := by
  have ⟨_, hcomm⟩ := asymptoticOperator_skew_and_comm hJ_per hΓ_per hJ_cd hΓ_cd hsym
  obtain ⟨M_J, hM_J, hJ_bd⟩ := exists_bound_of_continuous_periodic hJ_cd.continuous hJ_per
  obtain ⟨M_Γ, hM_Γ, hΓ_bd⟩ := exists_bound_of_continuous_periodic hΓ_cd.continuous hΓ_per
  have hΓ'_cd : ContDiff ℝ ⊤ (deriv Γ) := contDiff_top_deriv hΓ_cd
  obtain ⟨M_Γ', hM_Γ', hΓ'_bd⟩ :=
    exists_bound_of_continuous_periodic hΓ'_cd.continuous (deriv_periodic hΓ_per)
  let δ : ℝ := AN.asymptoticGap J Γ
  have hδ : 0 < δ := hgap
  let C₁ : ℝ := M_Γ' + Real.pi ^ 2 * M_Γ + M_Γ ^ 2
  let E₀ : ℝ := Real.exp (M_Γ / 2)
  let C_a : ℝ := 4 * Real.pi ^ 4 * E₀ ^ 2 * (1 / 2) + 1
  have hC_a : 0 < C_a := by positivity
  let C_b : ℝ := 4 * Real.pi ^ 4 * E₀ ^ 2 * M_J ^ 2 * C₁ ^ 2 * (7 / 32)
  let C_c : ℝ := M_J ^ 2 * C₁ ^ 2 * (1 / 4)
  let ρ₀ : ℝ := min (1 / 4 : ℝ) (1 / (2 * (M_Γ + 1)))
  have hρ₀ : 0 < ρ₀ := lt_min (by norm_num) (by positivity)
  let c₀ : ℝ := δ ^ 2 * Real.exp (-(2 * Real.pi ^ 2)) / 4
  have hc₀ : 0 < c₀ := by positivity
  let N : ℝ := max 4 (max (ρ₀⁻¹ ^ 2) (2 * (C_b + C_c) / c₀ + 1))
  have hN_ge4 : 4 ≤ N := le_max_left _ _
  have hN_pos : 0 < N := by linarith only [hN_ge4]
  have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have hinv_sqrt_le : 1 / Real.sqrt N ≤ ρ₀ := by
    have hN_rho : ρ₀⁻¹ ^ 2 ≤ N := le_trans (le_max_left _ _) (le_max_right _ _)
    have h1 : ρ₀⁻¹ ≤ Real.sqrt N := by
      rw [← Real.sqrt_sq (inv_nonneg.mpr hρ₀.le)]
      exact Real.sqrt_le_sqrt hN_rho
    rw [div_le_iff₀ hsqrt_pos]
    have := mul_le_mul_of_nonneg_left h1 hρ₀.le
    rwa [mul_inv_cancel₀ hρ₀.ne'] at this
  have hbc_le : (C_b + C_c) / N ≤ c₀ / 2 := by
    have hN_bc : 2 * (C_b + C_c) / c₀ + 1 ≤ N := le_trans (le_max_right _ _) (le_max_right _ _)
    have h1 : 2 * (C_b + C_c) / c₀ < N := by linarith only [hN_bc]
    have h2 : 2 * (C_b + C_c) < N * c₀ := (div_lt_iff₀ hc₀).mp h1
    rw [div_le_iff₀ hN_pos]
    linarith only [h2]
  let m : ℝ := Real.sqrt (c₀ / (2 * C_a * N))
  have hm_pos : 0 < m := Real.sqrt_pos.mpr (by positivity)
  refine ⟨m, hm_pos, ?_⟩
  intro t₀ v
  let φ : ℝ → ℝ := fun t => Real.exp (-(N * Real.sin (Real.pi * (t - t₀)) ^ 2))
  let u : ℝ → V := fun t => v - (Real.sin (2 * Real.pi * (t - t₀)) / (2 * Real.pi)) • Γ t₀ v
  let ξ : ℝ → V := fun t => φ t • u t
  have hφ_cd : ContDiff ℝ ⊤ φ :=
    Real.contDiff_exp.comp
      ((contDiff_const.mul ((Real.contDiff_sin.comp
        (contDiff_const.mul (contDiff_id.sub contDiff_const))).pow 2)).neg)
  have hu_cd : ContDiff ℝ ⊤ u :=
    contDiff_const.sub (((Real.contDiff_sin.comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const))).div_const _).smul contDiff_const)
  have hξ_cd : ContDiff ℝ ⊤ ξ := hφ_cd.smul hu_cd
  have hξ_per : ∀ t, ξ (t + 1) = ξ t := fun t => by
    dsimp only [ξ, φ, u]
    have h1 : Real.pi * (t + 1 - t₀) = Real.pi * (t - t₀) + Real.pi := by ring
    have h2 : 2 * Real.pi * (t + 1 - t₀) = 2 * Real.pi * (t - t₀) + 2 * Real.pi := by ring
    rw [h1, Real.sin_add_pi, neg_sq, h2, Real.sin_add_two_pi]
  have hξ_ps : AN.PeriodicSmooth ξ := ⟨hξ_cd, hξ_per⟩
  -- Lower bound on `∫ ‖ξ‖²`
  have hξ_lower : Real.exp (-(2 * Real.pi ^ 2)) / (4 * Real.sqrt N) * ‖v‖ ^ 2 ≤
      ∫ t in Icc (0 : ℝ) 1, ‖ξ t‖ ^ 2 :=
    test_L2_lower_bound hM_Γ hΓ_bd hN_pos
      (le_trans hinv_sqrt_le (min_le_left _ _))
      (le_trans hinv_sqrt_le (min_le_right _ _)) t₀ v
  -- Upper bound on `∫ ‖A_γ ξ‖²`
  have hL_upper : ∫ t in Icc (0 : ℝ) 1, ‖AN.asymptoticOperator J Γ ξ t‖ ^ 2 ≤
      C_a * Real.sqrt N * ‖J t₀ v‖ ^ 2 + (C_b + C_c) / (N * Real.sqrt N) * ‖v‖ ^ 2 := by
    have hL_per : ∀ t, ‖AN.asymptoticOperator J Γ ξ (t + 1)‖ ^ 2 =
        ‖AN.asymptoticOperator J Γ ξ t‖ ^ 2 := fun t => by
      have hξ'_per : deriv ξ (t + 1) = deriv ξ t := deriv_periodic hξ_per t
      simp only [AN.asymptoticOperator, hJ_per, hΓ_per, hξ_per, hξ'_per]
    have hL_cont : Continuous fun t => ‖AN.asymptoticOperator J Γ ξ t‖ ^ 2 := by
      have hξ'_cd : ContDiff ℝ ⊤ (deriv ξ) := contDiff_top_deriv hξ_cd
      exact ((hJ_cd.continuous.clm_apply
        (hξ'_cd.continuous.add (hΓ_cd.continuous.clm_apply hξ_cd.continuous))).norm).pow 2
    rw [periodic_integral_Icc_shift t₀ hL_per]
    let A1 : ℝ := 4 * Real.pi ^ 4 * E₀ ^ 2 * 4 * N ^ 2 * ‖J t₀ v‖ ^ 2 + 2 * M_J ^ 2 * C₁ ^ 2 * ‖v‖ ^ 2
    let A2 : ℝ := 4 * Real.pi ^ 4 * E₀ ^ 2 * 4 * N ^ 2 * M_J ^ 2 * C₁ ^ 2 * ‖v‖ ^ 2
    have hc_l : Continuous fun θ => ‖AN.asymptoticOperator J Γ ξ (t₀ + θ)‖ ^ 2 :=
      hL_cont.comp (continuous_const.add continuous_id)
    have hc_e2 : Continuous fun θ => θ ^ 2 * Real.exp (-(8 * N * θ ^ 2)) :=
      (continuous_pow 2).mul (Real.continuous_exp.comp ((continuous_const.mul (continuous_pow 2)).neg))
    have hc_e6 : Continuous fun θ => θ ^ 6 * Real.exp (-(8 * N * θ ^ 2)) :=
      (continuous_pow 6).mul (Real.continuous_exp.comp ((continuous_const.mul (continuous_pow 2)).neg))
    have hmono := intervalIntegral.integral_mono_on (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)
      (hc_l.intervalIntegrable (μ := volume) _ _)
      (((continuous_const.mul hc_e2).add (continuous_const.mul hc_e6)).intervalIntegrable (μ := volume) _ _)
      (fun θ hθ => test_op_pointwise_bound hJ_cd hΓ_cd hM_J hM_Γ hM_Γ' hN_pos hJ_bd hΓ_bd hΓ'_bd
        hcomm t₀ v (abs_le.mpr ⟨by linarith only [hθ.1], hθ.2⟩))
    rw [intervalIntegral.integral_add
        ((continuous_const.mul hc_e2).intervalIntegrable (μ := volume) _ _)
        ((continuous_const.mul hc_e6).intervalIntegrable (μ := volume) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
    have hbound1 := mul_le_mul_of_nonneg_left (integral_sq_exp_le hN_pos) (by positivity : 0 ≤ A1)
    have hbound2 := mul_le_mul_of_nonneg_left (integral_pow6_exp_le hN_pos) (by positivity : 0 ≤ A2)
    have hterm_eq : A1 * ((1 / 8 : ℝ) / (N * Real.sqrt N)) + A2 * ((7 / 128 : ℝ) / (N ^ 3 * Real.sqrt N)) ≤
        C_a * Real.sqrt N * ‖J t₀ v‖ ^ 2 + (C_b + C_c) / (N * Real.sqrt N) * ‖v‖ ^ 2 := by
      have hcombine_alg : ∀ a b c : ℝ,
          (a * 4 * N ^ 2 + 2 * c) * ((1 / 8 : ℝ) / (N * Real.sqrt N)) +
            (b * 4 * N ^ 2) * ((7 / 128 : ℝ) / (N ^ 3 * Real.sqrt N)) =
          a * (1 / 2) * Real.sqrt N + (b * (7 / 32) + c * (1 / 4)) / (N * Real.sqrt N) := by
        intro a b c
        have hsq : Real.sqrt N ^ 2 = N := Real.sq_sqrt hN_pos.le
        field_simp [hN_pos.ne', hsqrt_pos.ne']
        have h4 : Real.sqrt N ^ 4 = N ^ 2 := by
          calc Real.sqrt N ^ 4 = (Real.sqrt N ^ 2) ^ 2 := by ring
            _ = N ^ 2 := by rw [hsq]
        ring_nf
        rw [h4, hsq]
        ring
      have h1 : A1 * ((1 / 8 : ℝ) / (N * Real.sqrt N)) +
          A2 * ((7 / 128 : ℝ) / (N ^ 3 * Real.sqrt N)) =
          (4 * Real.pi ^ 4 * E₀ ^ 2 * (1 / 2)) * Real.sqrt N * ‖J t₀ v‖ ^ 2 +
          (C_b + C_c) / (N * Real.sqrt N) * ‖v‖ ^ 2 := by
        have hc := hcombine_alg (4 * Real.pi ^ 4 * E₀ ^ 2 * ‖J t₀ v‖ ^ 2)
          (4 * Real.pi ^ 4 * E₀ ^ 2 * M_J ^ 2 * C₁ ^ 2 * ‖v‖ ^ 2)
          (M_J ^ 2 * C₁ ^ 2 * ‖v‖ ^ 2)
        have hA1_eq : A1 = (4 * Real.pi ^ 4 * E₀ ^ 2 * ‖J t₀ v‖ ^ 2) * 4 * N ^ 2 +
            2 * (M_J ^ 2 * C₁ ^ 2 * ‖v‖ ^ 2) := by dsimp only [A1]; ring
        have hA2_eq : A2 = (4 * Real.pi ^ 4 * E₀ ^ 2 * M_J ^ 2 * C₁ ^ 2 * ‖v‖ ^ 2) * 4 * N ^ 2 := by
          dsimp only [A2]; ring
        rw [hA1_eq, hA2_eq, hc]
        dsimp only [C_b, C_c]
        ring
      rw [h1]
      have h2 : (4 * Real.pi ^ 4 * E₀ ^ 2 * (1 / 2)) * Real.sqrt N * ‖J t₀ v‖ ^ 2 ≤
          C_a * Real.sqrt N * ‖J t₀ v‖ ^ 2 := by
        have hle : 4 * Real.pi ^ 4 * E₀ ^ 2 * (1 / 2) ≤ C_a := by dsimp only [C_a]; linarith only []
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hsqrt_pos.le) (sq_nonneg _)
      linarith only [h2]
    exact le_trans hmono (le_trans (add_le_add hbound1 hbound2) hterm_eq)
  -- Combine spectral gap + lower bound + upper bound
  have hgap_ξ := asymptoticGap_le_L2 hgap hξ_ps
  have hcomb : c₀ / Real.sqrt N * ‖v‖ ^ 2 ≤
      C_a * Real.sqrt N * ‖J t₀ v‖ ^ 2 + (C_b + C_c) / (N * Real.sqrt N) * ‖v‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hξ_lower (sq_nonneg δ)
    have heq : δ ^ 2 * (Real.exp (-(2 * Real.pi ^ 2)) / (4 * Real.sqrt N) * ‖v‖ ^ 2) =
        c₀ / Real.sqrt N * ‖v‖ ^ 2 := by
      dsimp only [c₀]; ring
    rw [heq] at hmul
    exact le_trans hmul (le_trans hgap_ξ hL_upper)
  have hmul_sqrt := mul_le_mul_of_nonneg_left hcomb hsqrt_pos.le
  have hrew1 : Real.sqrt N * (c₀ / Real.sqrt N * ‖v‖ ^ 2) = c₀ * ‖v‖ ^ 2 := by
    field_simp [hsqrt_pos.ne']
  have hrew2 : Real.sqrt N * (C_a * Real.sqrt N * ‖J t₀ v‖ ^ 2 +
      (C_b + C_c) / (N * Real.sqrt N) * ‖v‖ ^ 2) =
      C_a * N * ‖J t₀ v‖ ^ 2 + (C_b + C_c) / N * ‖v‖ ^ 2 := by
    have hsq : Real.sqrt N ^ 2 = N := Real.sq_sqrt hN_pos.le
    have h3 : Real.sqrt N ^ 3 = N * Real.sqrt N := by
      calc Real.sqrt N ^ 3 = Real.sqrt N ^ 2 * Real.sqrt N := by ring
        _ = N * Real.sqrt N := by rw [hsq]
    field_simp [hN_pos.ne', hsqrt_pos.ne']
    ring_nf
    rw [h3]
    ring
  rw [hrew1, hrew2] at hmul_sqrt
  have htail : (C_b + C_c) / N * ‖v‖ ^ 2 ≤ c₀ / 2 * ‖v‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hbc_le (sq_nonneg ‖v‖)
  have hfinal_sq : (c₀ / (2 * C_a * N)) * ‖v‖ ^ 2 ≤ ‖J t₀ v‖ ^ 2 := by
    have hsub : c₀ / 2 * ‖v‖ ^ 2 ≤ C_a * N * ‖J t₀ v‖ ^ 2 := by linarith only [hmul_sqrt, htail]
    have hdiv := div_le_div_of_nonneg_right hsub (by positivity : (0 : ℝ) ≤ C_a * N)
    have h1 : c₀ / 2 * ‖v‖ ^ 2 / (C_a * N) = c₀ / (2 * C_a * N) * ‖v‖ ^ 2 := by
      have hdiv_alg : ∀ x y z w : ℝ, x / 2 * y / (z * w) = x / (2 * z * w) * y := fun x y z w => by
        rw [div_mul_eq_mul_div, div_div, div_mul_eq_mul_div, mul_assoc]
      exact hdiv_alg c₀ (‖v‖ ^ 2) C_a N
    have h2 : C_a * N * ‖J t₀ v‖ ^ 2 / (C_a * N) = ‖J t₀ v‖ ^ 2 := by
      have hne : C_a * N ≠ 0 := (mul_pos hC_a hN_pos).ne'
      field_simp [hne]
    rw [h1, h2] at hdiv
    exact hdiv
  have hm_sq : m ^ 2 = c₀ / (2 * C_a * N) := Real.sq_sqrt (by positivity)
  rw [← hm_sq, ← mul_pow] at hfinal_sq
  have hsqrt := Real.sqrt_le_sqrt hfinal_sq
  rwa [Real.sqrt_sq (mul_nonneg hm_pos.le (norm_nonneg v)), Real.sqrt_sq (norm_nonneg _)] at hsqrt

end SymmetryAndGap

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckCylL2
