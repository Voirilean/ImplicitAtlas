import ImplicitAtlas.Specs.Full.AN.GluingGerm

/-!
# Flat split specification for `XT3_HF_NECK_DECAY`

Decomposes the remaining analytic obligations of `ImplicitAtlas.Full.HF.RevisedNeckAnalysis`
(after directly proving `∀ n, AN.NeckDecayStatement n` in `NeckDecay/Global.lean`) into six
mutually independent flat `PROOF` obligations with zero shared-witness quantifier inversion:

1. `AsymptoticGapStep` (`XT3_HF_NECK_GAP`): Pardon Prop. C.11.1 (p. 188), `AN.AsymptoticGapPositive`.
2. `BubbleNeckL2Decay` (`XT3_HF_NECK_BUBBLE_L2`): Pardon Lemma B.11.2 (pp. 159–160), `W^{1,2}`
   exponential energy decay on finite `J`-holomorphic bubble necks `[-R, R] × S¹`.
3. `BubbleNeckGradBound` (`XT3_HF_NECK_BUBBLE_GRAD`): Pardon Lemma B.11.3 (pp. 160–161),
   small-energy `W^{1,2} → W^{1,∞}` gradient estimate from `[-1, 1]²` to `[-1/2, 1/2]²`.
4. `BubbleNeckHigherReg` (`XT3_HF_NECK_BUBBLE_REG`): Pardon Lemma B.11.4 (pp. 161–162),
   linear-in-`M` interior `W^{1,∞} → C^{k+1}` regularity at `(0, 0)` on `[-1/2, 1/2]²`, with
   smallness threshold `ε` independent of `k, B` and constants depending on `sup_{j ≤ k+1} ‖D^j J‖ ≤ B`.
5. `ConnectingCylinderL2Decay` (`XT3_HF_NECK_CYL_L2`): motivated by Pardon Prop. C.11.1
   (pp. 188–190), `L²` exponential decay on `[0, ∞)`, `(-∞, 0]`, and `[0, N]` for `0 ≤ μ < 1`.
   Note: Pardon's paper works in a finite-dimensional geometric bundle with `J² = -1`; this
   obligation preserves the exact platform hypotheses `[NormedAddCommGroup V] [NormedSpace ℝ V]
   [InnerProductSpace ℝ V]` (without `[FiniteDimensional ℝ V]`, `[CompleteSpace V]`, or `J² = -1`),
   so deriving skew-adjointness and uniform lower bounds for `J(t)` from symmetry and
   `0 < asymptoticGap J Γ` is part of the child's functional-analytic obligation.
6. `ConnectingCylinderInteriorReg` (`XT3_HF_NECK_CYL_REG`): motivated by Pardon Lemma C.11.2
   (pp. 190–191), centered interior `L² → C^k` estimate at `s = 0` on `S¹ × [-1, 1]` (assembled
   to arbitrary slices `s₀` by `s`-translation in the parent reduction). Preserves the exact
   platform real inner product space hypotheses on `V` without extra finiteness/completeness/`J²=-1`
   assumptions.
-/

noncomputable section

namespace ImplicitAtlas.Full.HF.NeckDecaySplit

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

/-- Child 1 (`XT3_HF_NECK_GAP`): Pardon Prop. C.11.1 (p. 188), positivity of the variational
spectral gap `asymptoticGap J Γ` for a non-degenerate, symmetric, smooth periodic asymptotic
operator with `J² = -1` on a finite-dimensional nontrivial real inner product space. -/
noncomputable def AsymptoticGapStep : Prop :=
  AN.AsymptoticGapPositive

/-- Child 2 (`XT3_HF_NECK_BUBBLE_L2`): Pardon Lemma B.11.2 (pp. 159–160), `W^{1,2}` exponential
energy decay on finite `J`-holomorphic bubble necks `[-R, R] × S¹`. -/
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

/-- Child 3 (`XT3_HF_NECK_BUBBLE_GRAD`): Pardon Lemma B.11.3 (pp. 160–161), small-energy
`W^{1,2} → W^{1,∞}` gradient control from `[-1, 1]²` to `[-1/2, 1/2]²`. -/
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

/-- Child 4 (`XT3_HF_NECK_BUBBLE_REG`): Pardon Lemma B.11.4 (pp. 161–162), interior
`W^{1,∞} → C^{k+1}` regularity at `(0, 0)` on `[-1/2, 1/2]²`, linear in the gradient bound
`M ≤ ε` with `ε` independent of `k, B`. -/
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

/-- Child 5 (`XT3_HF_NECK_CYL_L2`): motivated by Pardon Prop. C.11.1 (pp. 188–190), `L²`
exponential decay on `[0, ∞)`, `(-∞, 0]`, and `[0, N]` for `0 ≤ μ < 1`. Preserves the exact
platform real inner product space hypotheses on `V` (without `[FiniteDimensional]`,
`[CompleteSpace]`, or `J² = -1`); deriving skew-adjointness and lower bounds of `J` from symmetry
and `0 < asymptoticGap J Γ` is an additional functional-analytic obligation beyond Pardon's
finite-dimensional geometric setting. -/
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

/-- Child 6 (`XT3_HF_NECK_CYL_REG`): motivated by Pardon Lemma C.11.2 (pp. 190–191), centered
interior `L² → C^k` estimate at the slice `s = 0` of `S¹ × [-1, 1]` for small solutions of (C.11.4).
Assembled to arbitrary slices `s₀` by `s`-translation in the parent reduction. Preserves the exact
platform real inner product space hypotheses on `V` (without `[FiniteDimensional]`,
`[CompleteSpace]`, or `J² = -1`); deriving skew-adjointness, lower bounds, and interior elliptic
coercivity purely from symmetry and `0 < asymptoticGap J Γ` is an additional functional-analytic
obligation beyond Pardon's finite-dimensional geometric setting. -/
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
