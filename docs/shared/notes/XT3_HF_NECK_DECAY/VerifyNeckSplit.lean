import ImplicitAtlas.Specs.Full.AN.GluingGerm

/-!
Verification scratch for the 7-card flat split of `XT3_HF_NECK_DECAY`.
-/

noncomputable section

namespace ImplicitAtlas.Full.HF.NeckDecaySplit

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

/-- Child 1 (`XT3_HF_NECK_GAP`): Pardon Prop. C.11.1 (positive spectral gap for non-degenerate
asymptotic operator on a finite-dimensional nontrivial real inner product space). -/
noncomputable def AsymptoticGapStep : Prop :=
  AN.AsymptoticGapPositive

/-- Child 2 (`XT3_HF_NECK_GLOBAL`): Pardon Prop. B.11.1 for global bounded `J`-holomorphic necks
on `ℝ × S¹` (extending `Impl/Full/AN/NeckDecay/GuardsRegression.lean`). -/
noncomputable def GlobalNeckDecayStep : Prop :=
  ∀ n : ℕ, AN.NeckDecayStatement n

/-- Child 3 (`XT3_HF_NECK_BUBBLE_L2`): Pardon Lemma B.11.2 (`W^{1,2}` exponential energy decay
on finite `J`-holomorphic bubble necks `[-R, R] × S¹`). -/
noncomputable def BubbleNeckL2Decay : Prop :=
  ∀ (n : ℕ) (μ : ℝ), μ < 1 →
    ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, 0 < C ∧
      ∀ J : AN.NeckTarget n → AN.NeckTarget n →L[ℝ] AN.NeckTarget n,
        AN.BubbleStructureNear n J ε →
        ∀ R : ℝ, 1 ≤ R → ∀ u : ℝ × ℝ → AN.NeckTarget n,
          AN.HolomorphicOnBubbleNeck n J R u →
          ∀ r : ℝ, 0 ≤ r → r ≤ R →
            ∫ s in Set.Icc (-r) r, ∫ t in Set.Icc 0 1,
              (‖fderiv ℝ u (s, t) (1, 0)‖ ^ 2 + ‖fderiv ℝ u (s, t) (0, 1)‖ ^ 2) ≤
                C * Real.exp (2 * μ * (r - R)) * AN.neckBoundaryEnergy n u R

/-- Child 4 (`XT3_HF_NECK_BUBBLE_GRAD`): Pardon Lemma B.11.3 (`W^{1,2}` controls `W^{1,∞}` on
a unit square for small-energy `J`-holomorphic maps into `bubbleUnitBall n`). -/
noncomputable def BubbleNeckGradBound : Prop :=
  ∀ n : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, 0 < C ∧
    ∀ J : AN.NeckTarget n → AN.NeckTarget n →L[ℝ] AN.NeckTarget n,
      AN.BubbleStructureNear n J ε →
      ∀ u : ℝ × ℝ → AN.NeckTarget n,
        (∀ z ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1, ContDiffAt ℝ ⊤ u z) →
        (∀ s t : ℝ, |s| ≤ 1 → |t| ≤ 1 →
          u (s, t) ∈ AN.bubbleUnitBall n ∧
          fderiv ℝ u (s, t) (0, 1) = J (u (s, t)) (fderiv ℝ u (s, t) (1, 0))) →
        (∫ s in Set.Icc (-1 : ℝ) 1, ∫ t in Set.Icc (-1 : ℝ) 1,
          (‖fderiv ℝ u (s, t) (1, 0)‖ ^ 2 + ‖fderiv ℝ u (s, t) (0, 1)‖ ^ 2)) < ε →
        ∀ s t : ℝ, |s| ≤ 1 / 2 → |t| ≤ 1 / 2 →
          ‖fderiv ℝ u (s, t)‖ ≤
            C * Real.sqrt (∫ σ in Set.Icc (-1 : ℝ) 1, ∫ τ in Set.Icc (-1 : ℝ) 1,
              (‖fderiv ℝ u (σ, τ) (1, 0)‖ ^ 2 + ‖fderiv ℝ u (σ, τ) (0, 1)‖ ^ 2))

/-- Child 5 (`XT3_HF_NECK_BUBBLE_REG`): Pardon Lemma B.11.4 (`W^{1,∞}` controls `C^{k+1}` on
`[-1/2, 1/2]²` linearly in the gradient bound `M`, with `ε` independent of `k, B`). -/
noncomputable def BubbleNeckHigherReg : Prop :=
  ∀ n : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∀ (k : ℕ) (B : ℝ), 0 < B →
    ∃ C : ℝ, 0 < C ∧
      ∀ J : AN.NeckTarget n → AN.NeckTarget n →L[ℝ] AN.NeckTarget n,
        AN.BubbleStructureNear n J ε →
        (∀ j ≤ k + 1, ∀ x ∈ AN.bubbleUnitBall n, ‖iteratedFDeriv ℝ j J x‖ ≤ B) →
        ∀ u : ℝ × ℝ → AN.NeckTarget n,
          (∀ z ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2),
            ContDiffAt ℝ ⊤ u z) →
          (∀ s t : ℝ, |s| ≤ 1 / 2 → |t| ≤ 1 / 2 →
            u (s, t) ∈ AN.bubbleUnitBall n ∧
            fderiv ℝ u (s, t) (0, 1) = J (u (s, t)) (fderiv ℝ u (s, t) (1, 0))) →
          ∀ M : ℝ, 0 ≤ M → M ≤ ε →
            (∀ s t : ℝ, |s| ≤ 1 / 2 → |t| ≤ 1 / 2 → ‖fderiv ℝ u (s, t)‖ ≤ M) →
            ‖iteratedFDeriv ℝ (k + 1) u (0, 0)‖ ≤ C * M

/-- Child 6 (`XT3_HF_NECK_CYL_L2`): Pardon Prop. C.11.1 (`L²` exponential decay on `[0, ∞)`,
`(-∞, 0]`, and `[0, N]` via convexity `f'' ≥ 4 μ² δ² f` and maximum principle). -/
noncomputable def ConnectingCylinderL2Decay : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [InnerProductSpace ℝ V]
    (J Γ : ℝ → (V →L[ℝ] V)), (∀ t, J (t + 1) = J t) → (∀ t, Γ (t + 1) = Γ t) →
    ContDiff ℝ ⊤ J → ContDiff ℝ ⊤ Γ →
    (∀ ξ η : ℝ → V, AN.PeriodicSmooth ξ → AN.PeriodicSmooth η →
      ∫ t in Set.Icc 0 1, @inner ℝ _ _ (AN.asymptoticOperator J Γ ξ t) (η t) =
        ∫ t in Set.Icc 0 1, @inner ℝ _ _ (ξ t) (AN.asymptoticOperator J Γ η t)) →
    0 < AN.asymptoticGap J Γ →
    ∀ (A : ℝ → ℝ → V → (V →L[ℝ] V)) (Q : ℝ → ℝ → V → V), AN.ConnectingCylinderData A Q →
      ∀ μ : ℝ, 0 ≤ μ → μ < 1 →
        ∃ ε : ℝ, 0 < ε ∧
          (∀ ξ : ℝ × ℝ → V, ContDiff ℝ ⊤ ξ → (∀ t s, ξ (t + 1, s) = ξ (t, s)) →
            (∀ t s, 0 ≤ s → ‖ξ (t, s)‖ < ε) → AN.ConnectingCylinderEquation J Γ A Q ξ →
            ∀ s : ℝ, 0 ≤ s →
              (∫ t in Set.Icc 0 1, ‖ξ (t, s)‖ ^ 2) ≤
                Real.exp (-(2 * μ * AN.asymptoticGap J Γ * s)) *
                  (∫ t in Set.Icc 0 1, ‖ξ (t, 0)‖ ^ 2)) ∧
          (∀ ξ : ℝ × ℝ → V, ContDiff ℝ ⊤ ξ → (∀ t s, ξ (t + 1, s) = ξ (t, s)) →
            (∀ t s, s ≤ 0 → ‖ξ (t, s)‖ < ε) → AN.ConnectingCylinderEquation J Γ A Q ξ →
            ∀ s : ℝ, s ≤ 0 →
              (∫ t in Set.Icc 0 1, ‖ξ (t, s)‖ ^ 2) ≤
                Real.exp (-(2 * μ * AN.asymptoticGap J Γ * |s|)) *
                  (∫ t in Set.Icc 0 1, ‖ξ (t, 0)‖ ^ 2)) ∧
          (∀ N : ℝ, 0 ≤ N → ∀ ξ : ℝ × ℝ → V, ContDiff ℝ ⊤ ξ → (∀ t s, ξ (t + 1, s) = ξ (t, s)) →
            (∀ t s, 0 ≤ s → s ≤ N → ‖ξ (t, s)‖ < ε) → AN.ConnectingCylinderEquation J Γ A Q ξ →
            ∀ s : ℝ, 0 ≤ s → s ≤ N →
              (∫ t in Set.Icc 0 1, ‖ξ (t, s)‖ ^ 2) ≤
                Real.exp (-(2 * μ * AN.asymptoticGap J Γ * s)) *
                  (∫ t in Set.Icc 0 1, ‖ξ (t, 0)‖ ^ 2) +
                Real.exp (-(2 * μ * AN.asymptoticGap J Γ * (N - s))) *
                  (∫ t in Set.Icc 0 1, ‖ξ (t, N)‖ ^ 2))

/-- Child 7 (`XT3_HF_NECK_CYL_REG`): Pardon Lemma C.11.2 (interior `L² → C^k` elliptic bootstrap
on `S¹ × [-1, 1]` for small solutions of (C.11.4)). -/
noncomputable def ConnectingCylinderInteriorReg : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [InnerProductSpace ℝ V]
    (J Γ : ℝ → (V →L[ℝ] V)), (∀ t, J (t + 1) = J t) → (∀ t, Γ (t + 1) = Γ t) →
    ContDiff ℝ ⊤ J → ContDiff ℝ ⊤ Γ →
    (∀ ξ η : ℝ → V, AN.PeriodicSmooth ξ → AN.PeriodicSmooth η →
      ∫ t in Set.Icc 0 1, @inner ℝ _ _ (AN.asymptoticOperator J Γ ξ t) (η t) =
        ∫ t in Set.Icc 0 1, @inner ℝ _ _ (ξ t) (AN.asymptoticOperator J Γ η t)) →
    0 < AN.asymptoticGap J Γ →
    ∀ (A : ℝ → ℝ → V → (V →L[ℝ] V)) (Q : ℝ → ℝ → V → V), AN.ConnectingCylinderData A Q →
      ∃ ε : ℝ, 0 < ε ∧ ∃ c : ℕ → ℝ, (∀ k, 0 ≤ c k) ∧
        ∀ ξ : ℝ × ℝ → V, ContDiff ℝ ⊤ ξ → (∀ t s, ξ (t + 1, s) = ξ (t, s)) →
          (∀ t s, |s| ≤ 1 → ‖ξ (t, s)‖ < ε) → AN.ConnectingCylinderEquation J Γ A Q ξ →
          ∀ k : ℕ, ∀ t : ℝ,
            ‖iteratedFDeriv ℝ k ξ (t, 0)‖ ≤
              c k * Real.sqrt (∫ s in Set.Icc (-1 : ℝ) 1, ∫ t' in Set.Icc 0 1, ‖ξ (t', s)‖ ^ 2)

end ImplicitAtlas.Full.HF.NeckDecaySplit

namespace VerifyReduction

open MeasureTheory Filter Topology
open ImplicitAtlas.Full
open ImplicitAtlas.Full.HF.NeckDecaySplit
open scoped RealInnerProductSpace

private lemma bubbleStructureNear_mono {n : ℕ}
    {J : AN.NeckTarget n → AN.NeckTarget n →L[ℝ] AN.NeckTarget n} {ε₁ ε₂ : ℝ}
    (h : AN.BubbleStructureNear n J ε₁) (hle : ε₁ ≤ ε₂) :
    AN.BubbleStructureNear n J ε₂ := by
  refine ⟨h.1, fun x hx => ?_⟩
  obtain ⟨hJ2, h0, h1, h2⟩ := h.2 x hx
  exact ⟨hJ2, h0.trans hle, h1.trans hle, h2.trans hle⟩

private lemma fderiv_comp_add_left' {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (a x : E) :
    fderiv ℝ (fun y => f (a + y)) x = fderiv ℝ f (a + x) := by
  have h : (fun y => f (a + y)) = (fun y => f (y + a)) := funext fun y => by rw [add_comm]
  rw [h, fderiv_comp_add_right a, add_comm]

private lemma iteratedFDeriv_comp_add_left' {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) (f : E → F) (a x : E) :
    iteratedFDeriv ℝ k (fun y => f (a + y)) x = iteratedFDeriv ℝ k f (a + x) := by
  have h : (fun y => f (a + y)) = (fun y => f (y + a)) := funext fun y => by rw [add_comm]
  rw [h, iteratedFDeriv_comp_add_right (f := f) k a x, add_comm]

private lemma integral_Icc_periodic_two {g : ℝ → ℝ} (hg : Continuous g)
    (hper : Function.Periodic g 1) (t₀ : ℝ) :
    (∫ τ in Set.Icc (-1 : ℝ) 1, g (t₀ + τ)) = 2 * ∫ t in Set.Icc (0 : ℝ) 1, g t := by
  have h1 : (∫ τ in Set.Icc (-1 : ℝ) 1, g (t₀ + τ)) = ∫ τ in (-1 : ℝ)..1, g (t₀ + τ) := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have h2 : (∫ t in Set.Icc (0 : ℝ) 1, g t) = ∫ t in (0 : ℝ)..1, g t := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [h1, h2]
  have hcont : Continuous fun τ : ℝ => g (t₀ + τ) := hg.comp (continuous_const.add continuous_id)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (b := (0 : ℝ)) (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  have hp1 : ∫ τ in (-1 : ℝ)..0, g (t₀ + τ) = ∫ t in (0 : ℝ)..1, g t := by
    have hs := intervalIntegral.integral_comp_add_left g t₀ (a := (-1 : ℝ)) (b := 0)
    rw [hs]
    have hEq : t₀ + 0 = (t₀ + -1) + 1 := by ring
    rw [hEq]
    simpa using hper.intervalIntegral_add_eq (t₀ + -1) 0
  have hp2 : ∫ τ in (0 : ℝ)..1, g (t₀ + τ) = ∫ t in (0 : ℝ)..1, g t := by
    have hs := intervalIntegral.integral_comp_add_left g t₀ (a := (0 : ℝ)) (b := 1)
    rw [hs]
    have hEq : t₀ + 0 = t₀ := by ring
    rw [hEq]
    simpa using hper.intervalIntegral_add_eq t₀ 0
  rw [hp1, hp2]
  ring

private lemma integral_Icc_shift {f : ℝ → ℝ} (s₀ a b : ℝ) :
    (∫ σ in Set.Icc a b, f (s₀ + σ)) = ∫ s in Set.Icc (s₀ + a) (s₀ + b), f s := by
  have h := MeasureTheory.integral_add_left_eq_self
    (fun s => (Set.Icc (s₀ + a) (s₀ + b)).indicator f s) (μ := volume) s₀
  rw [← MeasureTheory.integral_indicator measurableSet_Icc,
    ← MeasureTheory.integral_indicator measurableSet_Icc, ← h]
  congr 1
  funext σ
  by_cases hσ : σ ∈ Set.Icc a b
  · have hσ' : s₀ + σ ∈ Set.Icc (s₀ + a) (s₀ + b) := ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
    simp [Set.indicator_of_mem hσ, Set.indicator_of_mem hσ']
  · have hσ' : s₀ + σ ∉ Set.Icc (s₀ + a) (s₀ + b) := by
      intro hm
      exact hσ ⟨by linarith [hm.1], by linarith [hm.2]⟩
    simp [Set.indicator_of_not_mem hσ, Set.indicator_of_not_mem hσ']

private lemma contDiffAt_top_continuousAt_fderiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x : E} (hf : ContDiffAt ℝ ⊤ f x) : ContinuousAt (fderiv ℝ f) x :=
  (hf.fderiv_right (m := 0) (by simp)).continuousAt

private lemma sqrt_add_sq_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a ^ 2 + b ^ 2) ≤ a + b := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  nlinarith

private lemma integrableOn_param_integral_Icc {g : ℝ → ℝ → ℝ} {a b : ℝ}
    (hg : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1)) :
    IntegrableOn (fun s => ∫ t in Set.Icc (0 : ℝ) 1, g s t) (Set.Icc a b) := by
  have hint : IntegrableOn (fun p : ℝ × ℝ => g p.1 p.2) (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1) :=
    hg.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hint
  exact hint.integral_prod_left

private lemma integral_Icc_neg_one_one_const (c : ℝ) :
    (∫ _s in Set.Icc (-1 : ℝ) 1, c) = 2 * c := by
  rw [MeasureTheory.setIntegral_const, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
  simp only [smul_eq_mul]
  ring

private lemma bubbleNeck_from_split
    (hL2 : BubbleNeckL2Decay) (hGrad : BubbleNeckGradBound) (hReg : BubbleNeckHigherReg)
    (n : ℕ) : AN.BubbleNeckEstimate n := by
  intro μ hμ
  set μ' : ℝ := max μ 0 with hμ'_def
  have hμ'_nonneg : 0 ≤ μ' := le_max_right μ 0
  have hμ_le_μ' : μ ≤ μ' := le_max_left μ 0
  have hμ'_lt : μ' < 1 := max_lt hμ zero_lt_one
  obtain ⟨ε₁, hε₁, C₁, hC₁, hL2n⟩ := hL2 n μ' hμ'_lt
  obtain ⟨ε₂, hε₂, C₂, hC₂, hGradn⟩ := hGrad n
  obtain ⟨ε₃, hε₃, hRegn⟩ := hReg n
  set ε : ℝ := min (min ε₁ (min ε₂ ε₃))
    (min (ε₂ / (2 * C₁ + 1)) (ε₃ ^ 2 / (2 * C₁ * C₂ ^ 2 + 1))) with hε_def
  have hε_pos : 0 < ε := by
    refine lt_min (lt_min hε₁ (lt_min hε₂ hε₃)) (lt_min ?_ ?_)
    · exact div_pos hε₂ (by positivity)
    · exact div_pos (sq_pos_of_pos hε₃) (by positivity)
  have hε_le₁ : ε ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hε_le₂ : ε ≤ ε₂ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε_le₃ : ε ≤ ε₃ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hε_e2 : 2 * C₁ * ε < ε₂ := by
    have h1 : ε ≤ ε₂ / (2 * C₁ + 1) := (min_le_right _ _).trans (min_le_left _ _)
    have hden : 0 < 2 * C₁ + 1 := by positivity
    have h2 : (2 * C₁ + 1) * ε ≤ ε₂ := by
      rwa [le_div_iff₀ hden, mul_comm] at h1
    nlinarith
  have hε_e3 : C₂ * Real.sqrt (2 * C₁ * ε) ≤ ε₃ := by
    have h1 : ε ≤ ε₃ ^ 2 / (2 * C₁ * C₂ ^ 2 + 1) := (min_le_right _ _).trans (min_le_right _ _)
    have hden : 0 < 2 * C₁ * C₂ ^ 2 + 1 := by positivity
    have h2 : (2 * C₁ * C₂ ^ 2 + 1) * ε ≤ ε₃ ^ 2 := by
      rwa [le_div_iff₀ hden, mul_comm] at h1
    have h3 : 2 * C₁ * ε * C₂ ^ 2 ≤ ε₃ ^ 2 := by nlinarith
    have h4 : (C₂ * Real.sqrt (2 * C₁ * ε)) ^ 2 ≤ ε₃ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      linarith
    nlinarith [Real.sqrt_nonneg (2 * C₁ * ε), hC₂, hε₃]
  refine ⟨ε, hε_pos, fun k B hB => ?_⟩
  obtain ⟨C₃, hC₃, hRegk⟩ := hRegn k B hB
  set c : ℝ := C₃ * C₂ * Real.sqrt (2 * C₁) * Real.exp μ' with hc_def
  have hc_pos : 0 < c := by positivity
  refine ⟨c, hc_pos, fun J hJ hJB R hR u hu hE s₀ t₀ hs₀ => ?_⟩
  have hJ₁ : AN.BubbleStructureNear n J ε₁ := bubbleStructureNear_mono hJ hε_le₁
  have hJ₂ : AN.BubbleStructureNear n J ε₂ := bubbleStructureNear_mono hJ hε_le₂
  have hJ₃ : AN.BubbleStructureNear n J ε₃ := bubbleStructureNear_mono hJ hε_le₃
  set v : ℝ × ℝ → AN.NeckTarget n := fun p => u ((s₀, t₀) + p) with hv_def
  have hv_cd : ∀ z ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1, ContDiffAt ℝ ⊤ v z := by
    intro z hz
    have hmem : (s₀, t₀) + z ∈ AN.bubbleNeckDomain R := by
      change |s₀ + z.1| ≤ R
      have hz1 : |z.1| ≤ 1 := abs_le.mpr hz.1
      calc |s₀ + z.1| ≤ |s₀| + |z.1| := abs_add_le _ _
        _ ≤ (R - 1) + 1 := add_le_add hs₀ hz1
        _ = R := by ring
    exact (hu.1 _ hmem).comp z (contDiffAt_const.add contDiffAt_id)
  have hv_fderiv : ∀ p : ℝ × ℝ, fderiv ℝ v p = fderiv ℝ u ((s₀, t₀) + p) :=
    fun p => fderiv_comp_add_left' u (s₀, t₀) p
  have hv_hol : ∀ σ τ : ℝ, |σ| ≤ 1 → |τ| ≤ 1 →
      v (σ, τ) ∈ AN.bubbleUnitBall n ∧
      fderiv ℝ v (σ, τ) (0, 1) = J (v (σ, τ)) (fderiv ℝ v (σ, τ) (1, 0)) := by
    intro σ τ hσ hτ
    have hdom : |s₀ + σ| ≤ R := by
      calc |s₀ + σ| ≤ |s₀| + |σ| := abs_add_le _ _
        _ ≤ (R - 1) + 1 := add_le_add hs₀ hσ
        _ = R := by ring
    have hpt := hu.2 (s₀ + σ) (t₀ + τ) hdom
    refine ⟨hpt.2.1, ?_⟩
    rw [hv_fderiv]
    exact hpt.2.2
  set r : ℝ := |s₀| + 1 with hr_def
  have hr0 : 0 ≤ r := by positivity
  have hrR : r ≤ R := by linarith
  have hE_nonneg : 0 ≤ AN.neckBoundaryEnergy n u R :=
    add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
  set g : ℝ → ℝ → ℝ := fun s t =>
    ‖fderiv ℝ u (s, t) (1, 0)‖ ^ 2 + ‖fderiv ℝ u (s, t) (0, 1)‖ ^ 2 with hg_def
  have hg_cont : ∀ s : ℝ, |s| ≤ R → Continuous (g s) := by
    intro s hs
    have hc : Continuous fun t : ℝ => fderiv ℝ u (s, t) := by
      rw [continuous_iff_continuousAt]
      intro t
      have hcd : ContinuousAt (fderiv ℝ u) (s, t) :=
        contDiffAt_top_continuousAt_fderiv (hu.1 (s, t) hs)
      have hmk : ContinuousAt (fun x : ℝ => (s, x)) t :=
        (continuous_const.prod_mk continuous_id).continuousAt
      exact hcd.comp hmk
    have h1 : Continuous fun t : ℝ => ‖fderiv ℝ u (s, t) (1, 0)‖ ^ 2 :=
      (((ContinuousLinearMap.apply ℝ (AN.NeckTarget n) (1, 0)).continuous.comp hc).norm).pow 2
    have h2 : Continuous fun t : ℝ => ‖fderiv ℝ u (s, t) (0, 1)‖ ^ 2 :=
      (((ContinuousLinearMap.apply ℝ (AN.NeckTarget n) (0, 1)).continuous.comp hc).norm).pow 2
    exact h1.add h2
  have hg_per : ∀ s : ℝ, |s| < R → Function.Periodic (g s) 1 := by
    intro s hs t
    have hloc : (fun p : ℝ × ℝ => u (p + (0, 1))) =ᶠ[𝓝 (s, t)] u := by
      have hopen : IsOpen (Set.Ioo (-R) R ×ˢ (Set.univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
      have hmem : (s, t) ∈ Set.Ioo (-R) R ×ˢ Set.univ := ⟨abs_lt.mp hs, Set.mem_univ t⟩
      filter_upwards [hopen.mem_nhds hmem] with p hp
      rcases p with ⟨s', t'⟩
      have hp1 : |s'| ≤ R := abs_le.mpr ⟨hp.1.1.le, hp.1.2.le⟩
      simpa [Prod.mk_add_mk] using (hu.2 s' t' hp1).1
    have hfd : fderiv ℝ u (s, t + 1) = fderiv ℝ u (s, t) := by
      have h1 : fderiv ℝ (fun p : ℝ × ℝ => u (p + (0, 1))) (s, t) = fderiv ℝ u (s, t) :=
        hloc.fderiv_eq
      have h2 : fderiv ℝ (fun p : ℝ × ℝ => u (p + (0, 1))) (s, t) =
          fderiv ℝ u ((s, t) + (0, 1)) := fderiv_comp_add_right (0, 1)
      simpa [Prod.mk_add_mk] using h2.symm.trans h1
    simp only [hg_def, hfd]
  set H : ℝ → ℝ := fun s => ∫ t in Set.Icc (0 : ℝ) 1, g s t with hH_def
  have hH_int : IntegrableOn H (Set.Icc (-r) r) := by
    refine integrableOn_param_integral_Icc ?_
    intro p hp
    have hp1 : |p.1| ≤ R := (abs_le.mpr hp.1).trans hrR
    have hcd : ContinuousAt (fderiv ℝ u) p :=
      contDiffAt_top_continuousAt_fderiv (hu.1 p hp1)
    have h1 : ContinuousAt (fun q : ℝ × ℝ => ‖fderiv ℝ u q (1, 0)‖ ^ 2) p :=
      ((((ContinuousLinearMap.apply ℝ (AN.NeckTarget n) (1, 0)).continuous.continuousAt).comp
        hcd).norm).pow 2
    have h2 : ContinuousAt (fun q : ℝ × ℝ => ‖fderiv ℝ u q (0, 1)‖ ^ 2) p :=
      ((((ContinuousLinearMap.apply ℝ (AN.NeckTarget n) (0, 1)).continuous.continuousAt).comp
        hcd).norm).pow 2
    exact (h1.add h2).continuousWithinAt
  set E_sq : ℝ := ∫ σ in Set.Icc (-1 : ℝ) 1, ∫ τ in Set.Icc (-1 : ℝ) 1,
    (‖fderiv ℝ v (σ, τ) (1, 0)‖ ^ 2 + ‖fderiv ℝ v (σ, τ) (0, 1)‖ ^ 2) with hE_sq_def
  have hE_sq_eq : E_sq = 2 * ∫ s in Set.Icc (s₀ - 1) (s₀ + 1), H s := by
    have hIoo : E_sq = ∫ σ in Set.Ioo (-1 : ℝ) 1, ∫ τ in Set.Icc (-1 : ℝ) 1,
        g (s₀ + σ) (t₀ + τ) := by
      rw [hE_sq_def, ← MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Icc]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun σ _ => ?_
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun τ _ => ?_
      simp only [hg_def, hv_fderiv, Prod.mk_add_mk]
    rw [hIoo]
    have hcongr : (∫ σ in Set.Ioo (-1 : ℝ) 1, ∫ τ in Set.Icc (-1 : ℝ) 1, g (s₀ + σ) (t₀ + τ)) =
        ∫ σ in Set.Ioo (-1 : ℝ) 1, 2 * H (s₀ + σ) := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun σ hσ => ?_
      have hσ_abs : |σ| < 1 := abs_lt.mpr hσ
      have hdom : |s₀ + σ| < R := by
        calc |s₀ + σ| ≤ |s₀| + |σ| := abs_add_le _ _
          _ < (R - 1) + 1 := add_lt_add_of_le_of_lt hs₀ hσ_abs
          _ = R := by ring
      exact integral_Icc_periodic_two (hg_cont (s₀ + σ) hdom.le) (hg_per (s₀ + σ) hdom) t₀
    rw [hcongr, integral_mul_left, MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Icc,
      integral_Icc_shift]
    have hsub : s₀ + -1 = s₀ - 1 := by ring
    rw [hsub]
  have hE_sq_le : E_sq ≤ 2 * (C₁ * Real.exp (2 * μ' * (r - R)) * AN.neckBoundaryEnergy n u R) := by
    rw [hE_sq_eq]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 2)
    have hsub : Set.Icc (s₀ - 1) (s₀ + 1) ⊆ Set.Icc (-r) r := by
      intro s hs
      have habs : -|s₀| ≤ s₀ ∧ s₀ ≤ |s₀| := ⟨neg_abs_le s₀, le_abs_self s₀⟩
      exact ⟨by linarith [hs.1, habs.1], by linarith [hs.2, habs.2]⟩
    have hmono : (∫ s in Set.Icc (s₀ - 1) (s₀ + 1), H s) ≤ ∫ s in Set.Icc (-r) r, H s := by
      refine MeasureTheory.setIntegral_mono_set hH_int ?_ (Eventually.of_forall hsub)
      exact Eventually.of_forall fun s => integral_nonneg fun _ => by positivity
    exact hmono.trans (hL2n J hJ₁ R hR u hu r hr0 hrR)
  have hexp_le_one : Real.exp (2 * μ' * (r - R)) ≤ 1 := by
    refine Real.exp_le_one_iff.mpr ?_
    have hrR' : r - R ≤ 0 := by linarith only [hrR]
    nlinarith only [hμ'_nonneg, hrR']
  have hE_sq_lt_e2 : E_sq < ε₂ := by
    have h1 : C₁ * Real.exp (2 * μ' * (r - R)) * AN.neckBoundaryEnergy n u R ≤
        C₁ * 1 * AN.neckBoundaryEnergy n u R :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le_one hC₁.le) hE_nonneg
    have h2 : 2 * C₁ * AN.neckBoundaryEnergy n u R < 2 * C₁ * ε :=
      mul_lt_mul_of_pos_left hE (by positivity)
    linarith only [hE_sq_le, h1, h2, hε_e2]
  have hgrad := hGradn J hJ₂ v hv_cd hv_hol hE_sq_lt_e2
  set M : ℝ := C₂ * Real.sqrt E_sq with hM_def
  have hM_nonneg : 0 ≤ M := by positivity
  have hM_le_e3 : M ≤ ε₃ := by
    have h1 : C₁ * Real.exp (2 * μ' * (r - R)) * AN.neckBoundaryEnergy n u R ≤
        C₁ * 1 * AN.neckBoundaryEnergy n u R :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le_one hC₁.le) hE_nonneg
    have hE_sq_le_eps : E_sq ≤ 2 * C₁ * ε := by
      have h2 : 2 * C₁ * AN.neckBoundaryEnergy n u R ≤ 2 * C₁ * ε :=
        mul_le_mul_of_nonneg_left hE.le (by positivity)
      linarith only [hE_sq_le, h1, h2]
    have hsq : C₂ * Real.sqrt E_sq ≤ C₂ * Real.sqrt (2 * C₁ * ε) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hE_sq_le_eps) hC₂.le
    exact hsq.trans hε_e3
  have hv_cd_half : ∀ z ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      ContDiffAt ℝ ⊤ v z := fun z hz =>
    hv_cd z ⟨⟨by linarith only [hz.1.1], by linarith only [hz.1.2]⟩,
      ⟨by linarith only [hz.2.1], by linarith only [hz.2.2]⟩⟩
  have hv_hol_half : ∀ σ τ : ℝ, |σ| ≤ 1 / 2 → |τ| ≤ 1 / 2 →
      v (σ, τ) ∈ AN.bubbleUnitBall n ∧
      fderiv ℝ v (σ, τ) (0, 1) = J (v (σ, τ)) (fderiv ℝ v (σ, τ) (1, 0)) :=
    fun σ τ hσ hτ => hv_hol σ τ (by linarith only [hσ]) (by linarith only [hτ])
  have hreg := hRegk J hJ₃ hJB v hv_cd_half hv_hol_half M hM_nonneg hM_le_e3 hgrad
  have hiter_eq : iteratedFDeriv ℝ (k + 1) v (0, 0) = iteratedFDeriv ℝ (k + 1) u (s₀, t₀) := by
    have h := iteratedFDeriv_comp_add_left' (k + 1) u (s₀, t₀) (0, 0)
    simpa [hv_def] using h
  rw [hiter_eq] at hreg
  have hsqrt_le : Real.sqrt E_sq ≤
      Real.sqrt (2 * C₁) * Real.exp μ' * Real.exp (μ' * (|s₀| - R)) *
        Real.sqrt (AN.neckBoundaryEnergy n u R) := by
    have h1 : Real.sqrt E_sq ≤
        Real.sqrt (2 * C₁ * Real.exp (2 * μ' * (r - R)) * AN.neckBoundaryEnergy n u R) := by
      refine Real.sqrt_le_sqrt ?_
      linarith only [hE_sq_le]
    refine h1.trans_eq ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    have hexp_sq : Real.exp (2 * μ' * (r - R)) =
        (Real.exp μ' * Real.exp (μ' * (|s₀| - R))) ^ 2 := by
      rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      rw [hr_def]
      ring
    rw [hexp_sq, Real.sqrt_sq (by positivity)]
    ring
  have hexp_mono : Real.exp (μ' * (|s₀| - R)) ≤ Real.exp (μ * (|s₀| - R)) := by
    refine Real.exp_le_exp.mpr ?_
    have hneg : |s₀| - R ≤ 0 := by linarith only [hs₀]
    nlinarith only [hμ_le_μ', hneg]
  have hstep1 : C₃ * (C₂ * Real.sqrt E_sq) ≤
      c * Real.exp (μ' * (|s₀| - R)) * Real.sqrt (AN.neckBoundaryEnergy n u R) := by
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt_le hC₂.le) hC₃.le
    refine hmul.trans_eq ?_
    rw [hc_def]; ring
  have hstep2 : c * Real.exp (μ' * (|s₀| - R)) * Real.sqrt (AN.neckBoundaryEnergy n u R) ≤
      c * Real.exp (μ * (|s₀| - R)) * Real.sqrt (AN.neckBoundaryEnergy n u R) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_mono hc_pos.le) (Real.sqrt_nonneg _)
  exact (hreg.trans hstep1).trans hstep2

section CylinderHelpers
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

private lemma cyl_shift_eq {J Γ : ℝ → (V →L[ℝ] V)} {A : ℝ → ℝ → V → (V →L[ℝ] V)}
    {Q : ℝ → ℝ → V → V} (hAQ : AN.ConnectingCylinderData A Q)
    {ξ : ℝ × ℝ → V} (s₀ : ℝ) (hξeq : AN.ConnectingCylinderEquation J Γ A Q ξ) :
    AN.ConnectingCylinderEquation J Γ A Q (fun p => ξ ((0, s₀) + p)) := by
  intro t' s'
  have hfd : fderiv ℝ (fun p : ℝ × ℝ => ξ ((0, s₀) + p)) (t', s') =
      fderiv ℝ ξ (t', s' + s₀) := by
    rw [fderiv_comp_add_left']
    simp [Prod.mk_add_mk, add_comm]
  have hpt : (0, s₀) + (t', s') = (t', s' + s₀) := by
    simp [Prod.mk_add_mk, add_comm]
  have hcov : AN.covariantDerivative Γ (fun p => ξ ((0, s₀) + p)) t' s' =
      AN.covariantDerivative Γ ξ t' (s' + s₀) := by
    simp only [AN.covariantDerivative, hfd, hpt]
  have hA : A t' s' = A t' (s' + s₀) := by
    rw [hAQ.2.2.2.2.2.2.2.1 t' s', hAQ.2.2.2.2.2.2.2.1 t' (s' + s₀)]
  have hQ : Q t' s' = Q t' (s' + s₀) := by
    rw [hAQ.2.2.2.2.2.2.2.2 t' s', hAQ.2.2.2.2.2.2.2.2 t' (s' + s₀)]
  dsimp only
  rw [hfd, hcov, hpt, hA, hQ]
  exact hξeq t' (s' + s₀)

private lemma cyl_integrableOn_shift {ξ : ℝ × ℝ → V} (s₀ : ℝ) (hξcd : ContDiff ℝ ⊤ ξ) :
    IntegrableOn (fun s => ∫ t' in Set.Icc (0 : ℝ) 1, ‖ξ (t', s + s₀)‖ ^ 2) (Set.Icc (-1 : ℝ) 1) := by
  refine integrableOn_param_integral_Icc ?_
  have hmap : Continuous fun p : ℝ × ℝ => (p.2, p.1 + s₀) :=
    continuous_snd.prod_mk (continuous_fst.add continuous_const)
  exact (((hξcd.continuous.comp hmap).norm).pow 2).continuousOn

private lemma cyl_shift_int_le {ξ : ℝ × ℝ → V} {s₀ B : ℝ} (hξcd : ContDiff ℝ ⊤ ξ)
    (hB : ∀ s ∈ Set.Icc (-1 : ℝ) 1, (∫ t' in Set.Icc (0 : ℝ) 1, ‖ξ (t', s + s₀)‖ ^ 2) ≤ B) :
    (∫ s in Set.Icc (-1 : ℝ) 1, ∫ t' in Set.Icc (0 : ℝ) 1, ‖ξ ((0, s₀) + (t', s))‖ ^ 2) ≤ 2 * B := by
  have hrew : (∫ s in Set.Icc (-1 : ℝ) 1, ∫ t' in Set.Icc (0 : ℝ) 1, ‖ξ ((0, s₀) + (t', s))‖ ^ 2) =
      ∫ s in Set.Icc (-1 : ℝ) 1, ∫ t' in Set.Icc (0 : ℝ) 1, ‖ξ (t', s + s₀)‖ ^ 2 := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun s _ => ?_
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun t' _ => ?_
    have hpt : (0, s₀) + (t', s) = (t', s + s₀) := by simp [Prod.mk_add_mk, add_comm]
    rw [hpt]
  rw [hrew]
  have h1 : (∫ s in Set.Icc (-1 : ℝ) 1, ∫ t' in Set.Icc (0 : ℝ) 1, ‖ξ (t', s + s₀)‖ ^ 2) ≤
      ∫ _s in Set.Icc (-1 : ℝ) 1, B :=
    MeasureTheory.setIntegral_mono_on (cyl_integrableOn_shift s₀ hξcd)
      (MeasureTheory.integrableOn_const.mpr (Or.inr measure_Icc_lt_top)) measurableSet_Icc hB
  exact h1.trans_eq (integral_Icc_neg_one_one_const B)

end CylinderHelpers

private lemma connectingCylinder_from_split
    (hCylL2 : ConnectingCylinderL2Decay) (hCylReg : ConnectingCylinderInteriorReg)
    (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [InnerProductSpace ℝ V] :
    AN.ConnectingCylinderDecay V := by
  intro J Γ hJper hΓper hJcd hΓcd hsym hgap A Q hAQ μ hμ
  set δ : ℝ := AN.asymptoticGap J Γ with hδ_def
  set μ' : ℝ := max μ 0 with hμ'_def
  have hμ'_nonneg : 0 ≤ μ' := le_max_right μ 0
  have hμ_le_μ' : μ ≤ μ' := le_max_left μ 0
  have hμ'_lt : μ' < 1 := max_lt hμ zero_lt_one
  obtain ⟨ε₁, hε₁, hPos, hNeg, hInt⟩ :=
    hCylL2 V J Γ hJper hΓper hJcd hΓcd hsym hgap A Q hAQ μ' hμ'_nonneg hμ'_lt
  obtain ⟨ε₂, hε₂, c₂, hc₂_nonneg, hReg⟩ :=
    hCylReg V J Γ hJper hΓper hJcd hΓcd hsym hgap A Q hAQ
  set ε : ℝ := min ε₁ ε₂ with hε_def
  have hε_pos : 0 < ε := lt_min hε₁ hε₂
  have hε_le₁ : ε ≤ ε₁ := min_le_left _ _
  have hε_le₂ : ε ≤ ε₂ := min_le_right _ _
  set c : ℕ → ℝ := fun k => c₂ k * Real.sqrt 2 * Real.exp (μ' * δ) with hc_def
  have hc_nn : ∀ k, 0 ≤ c k := fun k =>
    mul_nonneg (mul_nonneg (hc₂_nonneg k) (Real.sqrt_nonneg _)) (Real.exp_pos _).le
  refine ⟨ε, hε_pos, c, ?_, ?_, ?_⟩
  · -- Half-line [0, ∞)
    intro ξ hξcd hξper hξsmall hξeq k t s₀ hs₀
    set η : ℝ × ℝ → V := fun p => ξ ((0, s₀) + p) with hη_def
    have hη_app : ∀ t' s', η (t', s') = ξ (t', s' + s₀) := fun t' s' => by
      simp [hη_def, Prod.mk_add_mk, add_comm]
    have hreg := hReg η (hξcd.comp (contDiff_const.add contDiff_id))
      (fun t' s' => by rw [hη_app, hη_app]; exact hξper t' (s' + s₀))
      (fun t' s' hs' => by
        rw [hη_app]
        exact (hξsmall t' (s' + s₀) (by linarith [(abs_le.mp hs').1])).trans_le hε_le₂)
      (cyl_shift_eq hAQ s₀ hξeq) k t
    have hiter : iteratedFDeriv ℝ k η (t, 0) = iteratedFDeriv ℝ k ξ (t, s₀) := by
      rw [hη_def, iteratedFDeriv_comp_add_left']
      simp [Prod.mk_add_mk]
    rw [hiter] at hreg
    set f0 : ℝ := ∫ t' in Set.Icc (0 : ℝ) 1, ‖ξ (t', 0)‖ ^ 2 with hf0_def
    have hL2_s : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
        (∫ t' in Set.Icc (0 : ℝ) 1, ‖ξ (t', s + s₀)‖ ^ 2) ≤
          Real.exp (-(2 * μ' * δ * (s₀ - 1))) * f0 := by
      intro s hs
      have hdec := hPos ξ hξcd hξper (fun t' s' h' => (hξsmall t' s' h').trans_le hε_le₁)
        hξeq (s + s₀) (by linarith only [hs.1, hs₀])
      refine hdec.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
        (integral_nonneg fun _ => sq_nonneg _))
      have h2m : 0 ≤ 2 * μ' * δ := by positivity
      nlinarith only [hs.1, h2m]
    have hint_le := cyl_shift_int_le hξcd hL2_s
    have hsqrt_le : Real.sqrt (∫ s in Set.Icc (-1 : ℝ) 1, ∫ t' in Set.Icc (0 : ℝ) 1, ‖η (t', s)‖ ^ 2) ≤
        Real.sqrt 2 * Real.exp (μ' * δ) * Real.exp (-(μ' * δ * s₀)) *
          AN.cylinderL2Norm (fun t' => ξ (t', 0)) := by
      refine (Real.sqrt_le_sqrt hint_le).trans_eq ?_
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul (Real.exp_pos _).le]
      have hexp : Real.exp (-(2 * μ' * δ * (s₀ - 1))) =
          (Real.exp (μ' * δ) * Real.exp (-(μ' * δ * s₀))) ^ 2 := by
        rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
        congr 1; ring
      rw [hexp, Real.sqrt_sq (by positivity)]
      simp only [AN.cylinderL2Norm, hf0_def]
      ring
    have hexp_mono : Real.exp (-(μ' * δ * s₀)) ≤ Real.exp (-(μ * δ * s₀)) := by
      refine Real.exp_le_exp.mpr ?_
      have hpos : 0 ≤ δ * s₀ := by positivity
      nlinarith only [hμ_le_μ', hpos]
    have hstep1 : c₂ k * Real.sqrt (∫ s in Set.Icc (-1 : ℝ) 1, ∫ t' in Set.Icc (0 : ℝ) 1, ‖η (t', s)‖ ^ 2) ≤
        c k * Real.exp (-(μ' * δ * s₀)) * AN.cylinderL2Norm (fun t' => ξ (t', 0)) := by
      refine (mul_le_mul_of_nonneg_left hsqrt_le (hc₂_nonneg k)).trans_eq ?_
      rw [hc_def]; ring
    have hstep2 : c k * Real.exp (-(μ' * δ * s₀)) * AN.cylinderL2Norm (fun t' => ξ (t', 0)) ≤
        c k * Real.exp (-(μ * δ * s₀)) * AN.cylinderL2Norm (fun t' => ξ (t', 0)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_mono (hc_nn k)) (Real.sqrt_nonneg _)
    exact (hreg.trans hstep1).trans hstep2
  · -- Negative half-line (-∞, 0]
    intro ξ hξcd hξper hξsmall hξeq k t s₀ hs₀
    set η : ℝ × ℝ → V := fun p => ξ ((0, s₀) + p) with hη_def
    have hη_app : ∀ t' s', η (t', s') = ξ (t', s' + s₀) := fun t' s' => by
      simp [hη_def, Prod.mk_add_mk, add_comm]
    have hreg := hReg η (hξcd.comp (contDiff_const.add contDiff_id))
      (fun t' s' => by rw [hη_app, hη_app]; exact hξper t' (s' + s₀))
      (fun t' s' hs' => by
        rw [hη_app]
        exact (hξsmall t' (s' + s₀) (by linarith only [(abs_le.mp hs').2, hs₀])).trans_le hε_le₂)
      (cyl_shift_eq hAQ s₀ hξeq) k t
    have hiter : iteratedFDeriv ℝ k η (t, 0) = iteratedFDeriv ℝ k ξ (t, s₀) := by
      rw [hη_def, iteratedFDeriv_comp_add_left']
      simp [Prod.mk_add_mk]
    rw [hiter] at hreg
    set f0 : ℝ := ∫ t' in Set.Icc (0 : ℝ) 1, ‖ξ (t', 0)‖ ^ 2 with hf0_def
    have hL2_s : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
        (∫ t' in Set.Icc (0 : ℝ) 1, ‖ξ (t', s + s₀)‖ ^ 2) ≤
          Real.exp (-(2 * μ' * δ * (|s₀| - 1))) * f0 := by
      intro s hs
      have hle : s + s₀ ≤ 0 := by linarith only [hs.2, hs₀]
      have hdec := hNeg ξ hξcd hξper (fun t' s' h' => (hξsmall t' s' h').trans_le hε_le₁)
        hξeq (s + s₀) hle
      refine hdec.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
        (integral_nonneg fun _ => sq_nonneg _))
      have habs_s₀ : |s₀| = -s₀ := abs_of_nonpos (by linarith only [hs₀])
      have habs_ss₀ : |s + s₀| = -(s + s₀) := abs_of_nonpos hle
      have h2m : 0 ≤ 2 * μ' * δ := by positivity
      nlinarith only [hs.2, habs_s₀, habs_ss₀, h2m]
    have hint_le := cyl_shift_int_le hξcd hL2_s
    have hsqrt_le : Real.sqrt (∫ s in Set.Icc (-1 : ℝ) 1, ∫ t' in Set.Icc (0 : ℝ) 1, ‖η (t', s)‖ ^ 2) ≤
        Real.sqrt 2 * Real.exp (μ' * δ) * Real.exp (-(μ' * δ * |s₀|)) *
          AN.cylinderL2Norm (fun t' => ξ (t', 0)) := by
      refine (Real.sqrt_le_sqrt hint_le).trans_eq ?_
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul (Real.exp_pos _).le]
      have hexp : Real.exp (-(2 * μ' * δ * (|s₀| - 1))) =
          (Real.exp (μ' * δ) * Real.exp (-(μ' * δ * |s₀|))) ^ 2 := by
        rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
        congr 1; ring
      rw [hexp, Real.sqrt_sq (by positivity)]
      simp only [AN.cylinderL2Norm, hf0_def]
      ring
    have hexp_mono : Real.exp (-(μ' * δ * |s₀|)) ≤ Real.exp (-(μ * δ * |s₀|)) := by
      refine Real.exp_le_exp.mpr ?_
      have hpos : 0 ≤ δ * |s₀| := by positivity
      nlinarith only [hμ_le_μ', hpos]
    have hstep1 : c₂ k * Real.sqrt (∫ s in Set.Icc (-1 : ℝ) 1, ∫ t' in Set.Icc (0 : ℝ) 1, ‖η (t', s)‖ ^ 2) ≤
        c k * Real.exp (-(μ' * δ * |s₀|)) * AN.cylinderL2Norm (fun t' => ξ (t', 0)) := by
      refine (mul_le_mul_of_nonneg_left hsqrt_le (hc₂_nonneg k)).trans_eq ?_
      rw [hc_def]; ring
    have hstep2 : c k * Real.exp (-(μ' * δ * |s₀|)) * AN.cylinderL2Norm (fun t' => ξ (t', 0)) ≤
        c k * Real.exp (-(μ * δ * |s₀|)) * AN.cylinderL2Norm (fun t' => ξ (t', 0)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_mono (hc_nn k)) (Real.sqrt_nonneg _)
    exact (hreg.trans hstep1).trans hstep2
  · -- Finite interval [0, N]
    intro N ξ hξcd hξper hξsmall hξeq k t s₀ hs₀_lo hs₀_hi
    have hN_nonneg : 0 ≤ N := by linarith only [hs₀_lo, hs₀_hi]
    set η : ℝ × ℝ → V := fun p => ξ ((0, s₀) + p) with hη_def
    have hη_app : ∀ t' s', η (t', s') = ξ (t', s' + s₀) := fun t' s' => by
      simp [hη_def, Prod.mk_add_mk, add_comm]
    have hreg := hReg η (hξcd.comp (contDiff_const.add contDiff_id))
      (fun t' s' => by rw [hη_app, hη_app]; exact hξper t' (s' + s₀))
      (fun t' s' hs' => by
        rw [hη_app]
        exact (hξsmall t' (s' + s₀) (by linarith only [(abs_le.mp hs').1, hs₀_lo])
          (by linarith only [(abs_le.mp hs').2, hs₀_hi])).trans_le hε_le₂)
      (cyl_shift_eq hAQ s₀ hξeq) k t
    have hiter : iteratedFDeriv ℝ k η (t, 0) = iteratedFDeriv ℝ k ξ (t, s₀) := by
      rw [hη_def, iteratedFDeriv_comp_add_left']
      simp [Prod.mk_add_mk]
    rw [hiter] at hreg
    set f0 : ℝ := ∫ t' in Set.Icc (0 : ℝ) 1, ‖ξ (t', 0)‖ ^ 2 with hf0_def
    set fN : ℝ := ∫ t' in Set.Icc (0 : ℝ) 1, ‖ξ (t', N)‖ ^ 2 with hfN_def
    set B_bound : ℝ :=
      Real.exp (-(2 * μ' * δ * (s₀ - 1))) * f0 +
      Real.exp (-(2 * μ' * δ * (N - s₀ - 1))) * fN with hB_def
    have hL2_s : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
        (∫ t' in Set.Icc (0 : ℝ) 1, ‖ξ (t', s + s₀)‖ ^ 2) ≤ B_bound := by
      intro s hs
      have hdec := hInt N hN_nonneg ξ hξcd hξper
        (fun t' s' h'₁ h'₂ => (hξsmall t' s' h'₁ h'₂).trans_le hε_le₁)
        hξeq (s + s₀) (by linarith only [hs.1, hs₀_lo]) (by linarith only [hs.2, hs₀_hi])
      have h2m : 0 ≤ 2 * μ' * δ := by positivity
      refine hdec.trans (add_le_add ?_ ?_)
      · exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith only [hs.1, h2m]))
          (integral_nonneg fun _ => sq_nonneg _)
      · exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith only [hs.2, h2m]))
          (integral_nonneg fun _ => sq_nonneg _)
    have hint_le := cyl_shift_int_le hξcd hL2_s
    set a : ℝ := Real.exp (-(μ' * δ * s₀)) * AN.cylinderL2Norm (fun t' => ξ (t', 0)) with ha_def
    set b : ℝ := Real.exp (-(μ' * δ * (N - s₀))) * AN.cylinderL2Norm (fun t' => ξ (t', N)) with hb_def
    have ha_nn : 0 ≤ a := mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
    have hb_nn : 0 ≤ b := mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
    have hB_eq : B_bound = Real.exp (2 * μ' * δ) * (a ^ 2 + b ^ 2) := by
      have hf0_nn : 0 ≤ f0 := integral_nonneg fun _ => sq_nonneg _
      have hfN_nn : 0 ≤ fN := integral_nonneg fun _ => sq_nonneg _
      have ha2 : a ^ 2 = Real.exp (-(2 * μ' * δ * s₀)) * f0 := by
        rw [ha_def, mul_pow, ← Real.exp_nat_mul]
        simp only [AN.cylinderL2Norm, hf0_def]
        rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
        congr 2; ring
      have hb2 : b ^ 2 = Real.exp (-(2 * μ' * δ * (N - s₀))) * fN := by
        rw [hb_def, mul_pow, ← Real.exp_nat_mul]
        simp only [AN.cylinderL2Norm, hfN_def]
        rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
        congr 2; ring
      rw [hB_def, ha2, hb2, mul_add, ← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
      congr 2 <;> congr 1 <;> ring
    have hsqrt_le : Real.sqrt (∫ s in Set.Icc (-1 : ℝ) 1, ∫ t' in Set.Icc (0 : ℝ) 1, ‖η (t', s)‖ ^ 2) ≤
        Real.sqrt 2 * Real.exp (μ' * δ) * (a + b) := by
      refine (Real.sqrt_le_sqrt hint_le).trans ?_
      rw [hB_eq, Real.sqrt_mul (by norm_num), Real.sqrt_mul (Real.exp_pos _).le]
      have hexp_sq : Real.exp (2 * μ' * δ) = (Real.exp (μ' * δ)) ^ 2 := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hexp_sq, Real.sqrt_sq (Real.exp_pos _).le]
      have hmul : Real.sqrt 2 * (Real.exp (μ' * δ) * Real.sqrt (a ^ 2 + b ^ 2)) =
          Real.sqrt 2 * Real.exp (μ' * δ) * Real.sqrt (a ^ 2 + b ^ 2) := by ring
      rw [hmul]
      exact mul_le_mul_of_nonneg_left (sqrt_add_sq_le ha_nn hb_nn) (by positivity)
    have hab_le : a + b ≤
        AN.cylinderBound μ δ s₀ N (AN.cylinderL2Norm (fun t' => ξ (t', 0)))
          (AN.cylinderL2Norm (fun t' => ξ (t', N))) := by
      unfold AN.cylinderBound
      refine add_le_add ?_ ?_
      · refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg _)
        have hpos : 0 ≤ δ * s₀ := by positivity
        nlinarith only [hμ_le_μ', hpos]
      · refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg _)
        have hpos : 0 ≤ δ * (N - s₀) := mul_nonneg hgap.le (by linarith only [hs₀_hi])
        nlinarith only [hμ_le_μ', hpos]
    have hstep1 : c₂ k * Real.sqrt (∫ s in Set.Icc (-1 : ℝ) 1, ∫ t' in Set.Icc (0 : ℝ) 1, ‖η (t', s)‖ ^ 2) ≤
        c k * (a + b) := by
      refine (mul_le_mul_of_nonneg_left hsqrt_le (hc₂_nonneg k)).trans_eq ?_
      rw [hc_def]; ring
    exact (hreg.trans hstep1).trans (mul_le_mul_of_nonneg_left hab_le (hc_nn k))

theorem proved_from_split
    (hGap : AsymptoticGapStep)
    (hGlobal : GlobalNeckDecayStep)
    (hBubbleL2 : BubbleNeckL2Decay)
    (hBubbleGrad : BubbleNeckGradBound)
    (hBubbleReg : BubbleNeckHigherReg)
    (hCylL2 : ConnectingCylinderL2Decay)
    (hCylReg : ConnectingCylinderInteriorReg) :
    AN.AsymptoticGapPositive ∧
    (∀ n : ℕ, AN.NeckDecayStatement n ∧ AN.BubbleNeckEstimate n) ∧
    ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [InnerProductSpace ℝ V],
      AN.ConnectingCylinderDecay V :=
  ⟨hGap,
    fun n => ⟨hGlobal n, bubbleNeck_from_split hBubbleL2 hBubbleGrad hBubbleReg n⟩,
    fun V _ _ _ => connectingCylinder_from_split hCylL2 hCylReg V⟩

end VerifyReduction
