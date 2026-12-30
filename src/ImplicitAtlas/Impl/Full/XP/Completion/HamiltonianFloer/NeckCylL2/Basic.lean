import ImplicitAtlas.Specs.Full.HF.NeckDecaySplit
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckCylL2.EnergyConvexity
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckCylL2.Comparison

/-!
# Connecting Cylinder `L²` Exponential Decay (`XT3_HF_NECK_CYL_L2`)

Proves `ImplicitAtlas.Full.HF.NeckDecaySplit.ConnectingCylinderL2Decay` for an arbitrary real
inner product space `[NormedAddCommGroup V] [NormedSpace ℝ V] [InnerProductSpace ℝ V]`
(without `[FiniteDimensional ℝ V]`, `[CompleteSpace V]`, or `J² = -1`), extending
Pardon Prop. C.11.1 (pp. 188–190) to the general platform hypotheses.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckCylL2.Basic

open MeasureTheory Filter Topology Set
open ImplicitAtlas.Full
open scoped InnerProductSpace

/-- Any two `NormedSpace ℝ V` structures on the same `NormedAddCommGroup V` coincide,
because scalar multiplication by `ℚ` is determined by the additive group structure and
extends uniquely to `ℝ` by continuity. -/
private lemma normedSpace_real_eq {V : Type*} [NormedAddCommGroup V]
    (h1 h2 : NormedSpace ℝ V) : h1 = h2 := by
  have hsmul : ∀ (r : ℝ) (v : V),
      @SMul.smul ℝ V h1.toModule.toSMul r v = @SMul.smul ℝ V h2.toModule.toSMul r v := by
    intro r v
    let f1 : ℝ → V := fun x => @SMul.smul ℝ V h1.toModule.toSMul x v
    let f2 : ℝ → V := fun x => @SMul.smul ℝ V h2.toModule.toSMul x v
    have hc1 : Continuous f1 := by
      letI : NormedSpace ℝ V := h1
      exact continuous_id.smul continuous_const
    have hc2 : Continuous f2 := by
      letI : NormedSpace ℝ V := h2
      exact continuous_id.smul continuous_const
    have hrat : ∀ q : ℚ, f1 (q : ℝ) = f2 (q : ℝ) := by
      intro q
      have hden_pos : (0 : ℝ) < (q.den : ℝ) := by positivity
      have hq_mul : (q.den : ℝ) * (q : ℝ) = (q.num : ℝ) := by
        have h : (q.den : ℚ) * q = q.num := by
          rw [mul_comm]; exact Rat.mul_den_eq_num q
        exact_mod_cast h
      have h1_mul : (q.den : ℕ) • f1 (q : ℝ) = q.num • v := by
        letI : NormedSpace ℝ V := h1
        change (q.den : ℕ) • ((q : ℝ) • v) = q.num • v
        rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, hq_mul, Int.cast_smul_eq_zsmul ℝ]
      have h2_mul : (q.den : ℕ) • f2 (q : ℝ) = q.num • v := by
        letI : NormedSpace ℝ V := h2
        change (q.den : ℕ) • ((q : ℝ) • v) = q.num • v
        rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, hq_mul, Int.cast_smul_eq_zsmul ℝ]
      have heq_n : (q.den : ℕ) • f1 (q : ℝ) = (q.den : ℕ) • f2 (q : ℝ) := h1_mul.trans h2_mul.symm
      letI : NormedSpace ℝ V := h1
      have hreal : (q.den : ℝ) • f1 (q : ℝ) = (q.den : ℝ) • f2 (q : ℝ) := by
        simpa [Nat.cast_smul_eq_nsmul ℝ] using heq_n
      exact smul_right_injective V hden_pos.ne' hreal
    have hfun : f1 = f2 := DenseRange.equalizer Rat.denseRange_cast hc1 hc2 (funext hrat)
    exact congr_fun hfun r
  have hmod : h1.toModule = h2.toModule := Module.ext (funext₂ hsmul)
  cases h1
  cases h2
  congr

/-- Proof of `ImplicitAtlas.Full.HF.NeckDecaySplit.ConnectingCylinderL2Decay`. -/
theorem proved : ImplicitAtlas.Full.HF.NeckDecaySplit.ConnectingCylinderL2Decay := by
  intro V _ hns hips J Γ hJ_per hΓ_per hJ_cd hΓ_cd hsym hgap A Q hAQ μ _ hμ1
  obtain rfl : hns = hips.toNormedSpace := normedSpace_real_eq hns hips.toNormedSpace
  -- Upgrade `μ ∈ [0, 1)` to `μ' = max μ (1/2) ∈ (0, 1)` so `λ = 2 μ' δ > 0`
  let μ' : ℝ := max μ (1 / 2)
  have hμ'_pos : 0 < μ' := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hμ'_lt1 : μ' < 1 := max_lt hμ1 (by norm_num)
  have hμ_le : μ ≤ μ' := le_max_left _ _
  let δ : ℝ := AN.asymptoticGap J Γ
  have hδ : 0 < δ := hgap
  let lam : ℝ := 2 * μ' * δ
  have hlam : 0 < lam := by positivity
  obtain ⟨ε, hε_pos, hconv⟩ :=
    exists_eps_energy_convexity hJ_per hΓ_per hJ_cd hΓ_cd hsym hgap hAQ hμ'_pos hμ'_lt1
  have hexp_mono : ∀ x : ℝ, 0 ≤ x →
      Real.exp (-(lam * x)) ≤ Real.exp (-(2 * μ * δ * x)) := by
    intro x hx
    apply Real.exp_le_exp.mpr
    dsimp only [lam]
    have h1 : 2 * μ * δ * x ≤ 2 * μ' * δ * x :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hμ_le (by norm_num)) hδ.le) hx
    linarith only [h1]
  have hslice_bdd : ∀ (ξ : ℝ × ℝ → V) (s : ℝ), ContDiff ℝ ⊤ ξ →
      (∀ t, ‖ξ (t, s)‖ < ε) → ∫ t in Icc (0 : ℝ) 1, ‖ξ (t, s)‖ ^ 2 ≤ ε ^ 2 := by
    intro ξ s hξ hsm
    have hcont : Continuous fun t => ‖ξ (t, s)‖ ^ 2 :=
      ((hξ.continuous.comp (continuous_id.prod_mk continuous_const)).norm).pow 2
    have hle := setIntegral_mono_on hcont.continuousOn.integrableOn_Icc
      (continuous_const.continuousOn.integrableOn_Icc : IntegrableOn (fun _ : ℝ => ε ^ 2) (Icc 0 1) volume)
      measurableSet_Icc
      (fun t _ => pow_le_pow_left₀ (norm_nonneg _) (hsm t).le 2)
    have hconst : ∫ _ in Icc (0 : ℝ) 1, ε ^ 2 = ε ^ 2 := by
      rw [integral_Icc_zero_one_eq, intervalIntegral.integral_const, sub_zero, one_smul]
    linarith only [hle, hconst]
  refine ⟨ε, hε_pos, ?_, ?_, ?_⟩
  · -- Part 1: Positive half-line `[0, ∞)`
    intro ξ hξ hper hsmall heq s hs
    let f : ℝ → ℝ := fun u => ∫ t in Icc (0 : ℝ) 1, ‖ξ (t, u)‖ ^ 2
    let f' : ℝ → ℝ := fun u => ∫ t in Icc (0 : ℝ) 1, 2 * ⟪fderiv ℝ ξ (t, u) (0, 1), ξ (t, u)⟫_ℝ
    let f'' : ℝ → ℝ := fun u =>
      ∫ t in Icc (0 : ℝ) 1,
        (2 * ‖fderiv ℝ ξ (t, u) (0, 1)‖ ^ 2 +
         2 * ⟪fderiv ℝ (fderiv ℝ ξ) (t, u) (0, 1) (0, 1), ξ (t, u)⟫_ℝ)
    have hcmp := comparison_halfLine_pos (f := f) (f' := f') (f'' := f'') (lam := lam) (B := ε ^ 2)
      hlam
      (fun u _ => setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _)
      (fun u hu => hslice_bdd ξ u hξ (fun t => hsmall t u hu))
      (energy_hasDerivAt_first hξ)
      (energy_hasDerivAt_second hξ)
      (fun u hu => by
        have h := hconv ξ hξ hper heq u (fun t => hsmall t u hu)
        have hlam2 : lam ^ 2 = 4 * (μ' * δ) ^ 2 := by dsimp only [lam]; ring
        rwa [hlam2])
      s hs
    have hf0 : 0 ≤ f 0 := setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _
    exact le_trans hcmp (mul_le_mul_of_nonneg_right (hexp_mono s hs) hf0)
  · -- Part 2: Negative half-line `(-∞, 0]`
    intro ξ hξ hper hsmall heq s hs
    let f : ℝ → ℝ := fun u => ∫ t in Icc (0 : ℝ) 1, ‖ξ (t, u)‖ ^ 2
    let f' : ℝ → ℝ := fun u => ∫ t in Icc (0 : ℝ) 1, 2 * ⟪fderiv ℝ ξ (t, u) (0, 1), ξ (t, u)⟫_ℝ
    let f'' : ℝ → ℝ := fun u =>
      ∫ t in Icc (0 : ℝ) 1,
        (2 * ‖fderiv ℝ ξ (t, u) (0, 1)‖ ^ 2 +
         2 * ⟪fderiv ℝ (fderiv ℝ ξ) (t, u) (0, 1) (0, 1), ξ (t, u)⟫_ℝ)
    have hcmp := comparison_halfLine_neg (f := f) (f' := f') (f'' := f'') (lam := lam) (B := ε ^ 2)
      hlam
      (fun u _ => setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _)
      (fun u hu => hslice_bdd ξ u hξ (fun t => hsmall t u hu))
      (energy_hasDerivAt_first hξ)
      (energy_hasDerivAt_second hξ)
      (fun u hu => by
        have h := hconv ξ hξ hper heq u (fun t => hsmall t u hu)
        have hlam2 : lam ^ 2 = 4 * (μ' * δ) ^ 2 := by dsimp only [lam]; ring
        rwa [hlam2])
      s hs
    have hf0 : 0 ≤ f 0 := setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _
    exact le_trans hcmp (mul_le_mul_of_nonneg_right (hexp_mono |s| (abs_nonneg s)) hf0)
  · -- Part 3: Finite interval `[0, N]`
    intro N hN ξ hξ hper hsmall heq s hs0 hsN
    let f : ℝ → ℝ := fun u => ∫ t in Icc (0 : ℝ) 1, ‖ξ (t, u)‖ ^ 2
    let f' : ℝ → ℝ := fun u => ∫ t in Icc (0 : ℝ) 1, 2 * ⟪fderiv ℝ ξ (t, u) (0, 1), ξ (t, u)⟫_ℝ
    let f'' : ℝ → ℝ := fun u =>
      ∫ t in Icc (0 : ℝ) 1,
        (2 * ‖fderiv ℝ ξ (t, u) (0, 1)‖ ^ 2 +
         2 * ⟪fderiv ℝ (fderiv ℝ ξ) (t, u) (0, 1) (0, 1), ξ (t, u)⟫_ℝ)
    have hf0 : 0 ≤ f 0 := setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _
    have hfN : 0 ≤ f N := setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _
    have hcmp := comparison_interval (f := f) (f' := f') (f'' := f'') (lam := lam) (N := N)
      hlam hN hf0 hfN
      (energy_hasDerivAt_first hξ)
      (energy_hasDerivAt_second hξ)
      (fun u hu0 huN => by
        have h := hconv ξ hξ hper heq u (fun t => hsmall t u hu0 huN)
        have hlam2 : lam ^ 2 = 4 * (μ' * δ) ^ 2 := by dsimp only [lam]; ring
        rwa [hlam2])
      s hs0 hsN
    have hm1 := mul_le_mul_of_nonneg_right (hexp_mono s hs0) hf0
    have hm2 := mul_le_mul_of_nonneg_right (hexp_mono (N - s) (sub_nonneg.mpr hsN)) hfN
    linarith only [hcmp, hm1, hm2]

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckCylL2.Basic
