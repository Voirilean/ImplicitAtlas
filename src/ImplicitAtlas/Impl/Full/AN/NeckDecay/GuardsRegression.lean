import Mathlib
import ImplicitAtlas.Specs.Full.AN.NeckDecay
import ImplicitAtlas.Impl.Full.AN.NeckDecay.Basic

/-!
# Regression tests for `FIX_AN_NECK_DECAY_GUARDS`

This module verifies both sides of the two guard fixes in `ImplicitAtlas.Specs.Full.AN.NeckDecay`
(corresponding to Pardon Propositions B.11.1 and C.11.1):

1. **Defect 1 (`AN.NeckDecayStatement`, derivative order `k + 1 ≥ 1`)**:
   - *Negative regression*: `OldUnguardedNeckDecayStatement n` (quantifying over all `k : ℕ`,
     including `k = 0`) is provably false for every `n > 0` (`not_oldUnguardedNeckDecayStatement`),
     witnessed by the constant `J_std`-holomorphic neck `u ≡ x` with `‖x‖ = 1 / 2 < 1`, which has
     zero boundary energy while `‖iteratedFDeriv ℝ 0 u (0, 0)‖ = 1 / 2 > 0`.
   - *Positive regression*: for every constant map `u ≡ x` (`‖x‖ < 1`), all positive-order
     derivatives `iteratedFDeriv ℝ (k + 1) u` vanish, so the fixed estimate holds identically
     (`constNeck_satisfies_fixed_estimate`); moreover, the fixed `NeckDecayStatement 0` holds
     unconditionally (`neckDecayStatement_zero`).

2. **Defect 2 (`AN.AsymptoticGapPositive`, `[Nontrivial V]`)**:
   - *Negative regression*: `OldUnguardedAsymptoticGapPositive` (omitting `[Nontrivial V]`) is
     provably false (`not_oldUnguardedAsymptoticGapPositive`), witnessed by
     `V = EuclideanSpace ℝ (Fin 0)` with `J = Γ = 0`, where every hypothesis holds vacuously yet
     no section has `L²`-norm `1`, so `asymptoticGap J Γ = sInf ∅ = 0`.
   - *Positive regression*: `EuclideanSpace ℝ (Fin 0)` fails `Nontrivial`
     (`not_nontrivial_fin_zero`), excluding the degenerate counterexample; conversely, for every
     `[Nontrivial V]` there exists a unit-`L²` smooth `1`-periodic section
     (`exists_periodicSmooth_unitL2`), so the spectral-gap infimum set is nonempty and bounded below
     by `0` (`asymptoticGap_set_nonempty`, `asymptoticGap_nonneg`).
-/

noncomputable section
namespace ImplicitAtlas.Full.AN.GuardsRegression

open MeasureTheory
open scoped RealInnerProductSpace

/-! ## Part 1: `AN.NeckDecayStatement` (`k ≥ 1` guard) -/

/-- The pre-fix version of `NeckDecayStatement`, erroneously including `k = 0`. -/
def OldUnguardedNeckDecayStatement (n : ℕ) : Prop :=
  ∀ μ < 1, ∃ ε : ℝ, 0 < ε ∧
    ∀ J : NeckTarget n → (NeckTarget n →L[ℝ] NeckTarget n), ACStructureNear n J ε →
      ∃ c : ℕ → ℝ, ∀ R : ℝ, ∀ u : ℝ × ℝ → NeckTarget n, IsHolomorphicNeck n J u →
        neckBoundaryEnergy n u R < ε →
        ∀ k : ℕ, ∀ s t : ℝ, |s| ≤ R - 1 →
          ‖iteratedFDeriv ℝ k u (s, t)‖ ≤
            c k * Real.exp (μ * (|s| - R)) * Real.sqrt (neckBoundaryEnergy n u R)

/-- A nonzero point in the open unit ball of `NeckTarget n` for `n > 0`, of norm `1 / 2`. -/
def constNeckPoint (n : ℕ) (hn : 0 < n) : NeckTarget n :=
  ((1 / 2 : ℝ) • EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ), 0)

theorem norm_constNeckPoint (n : ℕ) (hn : 0 < n) : ‖constNeckPoint n hn‖ = 1 / 2 := by
  have hfst : ‖(1 / 2 : ℝ) • EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)‖ = 1 / 2 := by
    rw [norm_smul, EuclideanSpace.norm_single, Real.norm_of_nonneg (by positivity), norm_one, mul_one]
  rw [constNeckPoint, Prod.norm_def, hfst, norm_zero]
  exact max_eq_left (by norm_num)

/-- The constant standard complex structure `J ≡ J_std` satisfies `ACStructureNear n _ ε` for any `ε ≥ 0`. -/
theorem acStructureNear_const_Jstd (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    ACStructureNear n (fun _ => Jstd n) ε := by
  refine ⟨fun _ v => Jstd_comp_Jstd n v, contDiff_const, fun x _ => ⟨by simpa using hε, ?_, ?_⟩⟩
  · simp [iteratedFDeriv_const_of_ne (by decide : (1 : ℕ) ≠ 0), hε]
  · simp [iteratedFDeriv_const_of_ne (by decide : (2 : ℕ) ≠ 0), hε]

/-- Any constant map valued in the open unit ball is `J`-holomorphic on the neck. -/
theorem isHolomorphicNeck_const (n : ℕ)
    (J : NeckTarget n → (NeckTarget n →L[ℝ] NeckTarget n))
    {x : NeckTarget n} (hx : ‖x‖ < 1) :
    IsHolomorphicNeck n J (fun _ : ℝ × ℝ => x) := by
  refine ⟨contDiff_const, fun _ _ => rfl, fun _ _ => hx, fun s t => ?_⟩
  simp [fderiv_const]

/-- Any constant map has zero boundary energy. -/
@[simp] theorem neckBoundaryEnergy_const (n : ℕ) (x : NeckTarget n) (R : ℝ) :
    neckBoundaryEnergy n (fun _ : ℝ × ℝ => x) R = 0 := by
  simp [neckBoundaryEnergy, fderiv_const]

/-- Negative regression: the pre-fix `OldUnguardedNeckDecayStatement n` is false for every `n > 0`
(in particular `n = 1`), refuted at `k = 0` by the constant neck `u ≡ constNeckPoint n hn`. -/
theorem not_oldUnguardedNeckDecayStatement (n : ℕ) (hn : 0 < n) :
    ¬ OldUnguardedNeckDecayStatement n := by
  intro h
  obtain ⟨ε, hε, hJ⟩ := h 0 (by norm_num)
  obtain ⟨c, hc⟩ := hJ (fun _ => Jstd n) (acStructureNear_const_Jstd n hε.le)
  have hnorm : ‖constNeckPoint n hn‖ = 1 / 2 := norm_constNeckPoint n hn
  have hlt : ‖constNeckPoint n hn‖ < 1 := by linarith
  have hhol : IsHolomorphicNeck n (fun _ => Jstd n) (fun _ => constNeckPoint n hn) :=
    isHolomorphicNeck_const n (fun _ => Jstd n) hlt
  have henergy : neckBoundaryEnergy n (fun _ => constNeckPoint n hn) 1 < ε := by
    simpa using hε
  have hbound := hc 1 (fun _ => constNeckPoint n hn) hhol henergy 0 0 0 (by norm_num)
  rw [norm_iteratedFDeriv_zero, hnorm, neckBoundaryEnergy_const, Real.sqrt_zero, mul_zero] at hbound
  linarith

/-- Concrete specialization of the negative regression at `n = 1`. -/
theorem not_oldUnguardedNeckDecayStatement_one : ¬ OldUnguardedNeckDecayStatement 1 :=
  not_oldUnguardedNeckDecayStatement 1 Nat.one_pos

/-- Positive regression: every constant neck `u ≡ x` satisfies the fixed `k + 1` derivative decay
estimate with zero left-hand side for all `k : ℕ`, `c : ℕ → ℝ`, `μ`, `R`, `s`, `t`. -/
theorem constNeck_satisfies_fixed_estimate (n : ℕ) (x : NeckTarget n)
    (c : ℕ → ℝ) (μ R s t : ℝ) (k : ℕ) :
    ‖iteratedFDeriv ℝ (k + 1) (fun _ : ℝ × ℝ => x) (s, t)‖ ≤
      c k * Real.exp (μ * (|s| - R)) * Real.sqrt (neckBoundaryEnergy n (fun _ => x) R) := by
  simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]

private theorem fin0_eq (x y : EuclideanSpace ℝ (Fin 0)) : x = y := by
  ext i
  exact Fin.elim0 i

private theorem neckTarget0_eq (x y : NeckTarget 0) : x = y :=
  Prod.ext (fin0_eq x.1 y.1) (fin0_eq x.2 y.2)

/-- Positive regression: the fixed `NeckDecayStatement 0` holds unconditionally. -/
theorem neckDecayStatement_zero : NeckDecayStatement 0 := by
  intro μ _
  refine ⟨1, zero_lt_one, fun _ _ => ⟨fun _ => 0, fun R u _ _ k s t _ => ?_⟩⟩
  have hu : u = fun _ => (0 : NeckTarget 0) := funext fun p => neckTarget0_eq (u p) 0
  rw [hu]
  exact constNeck_satisfies_fixed_estimate 0 0 (fun _ => 0) μ R s t k

/-! ## Part 2: `AN.AsymptoticGapPositive` (`[Nontrivial V]` guard) -/

/-- The pre-fix version of `AsymptoticGapPositive`, omitting `[Nontrivial V]`. -/
def OldUnguardedAsymptoticGapPositive : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (J Γ : ℝ → (V →L[ℝ] V)), (∀ t v, J t (J t v) = -v) → ContDiff ℝ ⊤ J → ContDiff ℝ ⊤ Γ →
    (∀ t, J (t + 1) = J t) → (∀ t, Γ (t + 1) = Γ t) →
    (∀ ξ η : ℝ → V, PeriodicSmooth ξ → PeriodicSmooth η →
      ∫ t in Set.Icc 0 1, @inner ℝ _ _ (asymptoticOperator J Γ ξ t) (η t) =
        ∫ t in Set.Icc 0 1, @inner ℝ _ _ (ξ t) (asymptoticOperator J Γ η t)) →
    NonDegenerate J Γ → 0 < asymptoticGap J Γ

/-- Every section valued in `EuclideanSpace ℝ (Fin 0)` has zero `L²`-norm. -/
theorem cylinderL2Norm_fin_zero (ξ : ℝ → EuclideanSpace ℝ (Fin 0)) : cylinderL2Norm ξ = 0 := by
  have hξ : ∀ t, ξ t = 0 := fun t => fin0_eq (ξ t) 0
  simp [cylinderL2Norm, hξ]

/-- On `EuclideanSpace ℝ (Fin 0)`, the variational infimum `asymptoticGap J Γ` is `sInf ∅ = 0`. -/
theorem asymptoticGap_fin_zero (J Γ : ℝ → (EuclideanSpace ℝ (Fin 0) →L[ℝ] EuclideanSpace ℝ (Fin 0))) :
    asymptoticGap J Γ = 0 := by
  have hempty :
      {c : ℝ | ∃ ξ : ℝ → EuclideanSpace ℝ (Fin 0), PeriodicSmooth ξ ∧ cylinderL2Norm ξ = 1 ∧
        c = cylinderL2Norm (asymptoticOperator J Γ ξ)} = ∅ := by
    ext c
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_exists]
    intro ξ h
    have h0 := cylinderL2Norm_fin_zero ξ
    linarith [h.2.1]
  rw [asymptoticGap, hempty, Real.sInf_empty]

/-- Negative regression: the pre-fix `OldUnguardedAsymptoticGapPositive` is false, refuted by
`V = EuclideanSpace ℝ (Fin 0)` with `J = Γ = 0`. -/
theorem not_oldUnguardedAsymptoticGapPositive : ¬ OldUnguardedAsymptoticGapPositive := by
  intro h
  let V := EuclideanSpace ℝ (Fin 0)
  let Z : ℝ → (V →L[ℝ] V) := fun _ => 0
  have hpos : 0 < asymptoticGap Z Z :=
    h V Z Z
      (fun _ v => fin0_eq _ _)
      contDiff_const
      contDiff_const
      (fun _ => rfl)
      (fun _ => rfl)
      (fun ξ η _ _ => by simp [Z, asymptoticOperator])
      (fun ξ _ _ => funext fun t => fin0_eq (ξ t) 0)
  rw [asymptoticGap_fin_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Positive regression: `EuclideanSpace ℝ (Fin 0)` is excluded by the `[Nontrivial V]` guard. -/
theorem not_nontrivial_fin_zero : ¬ Nontrivial (EuclideanSpace ℝ (Fin 0)) := by
  rintro ⟨x, y, hxy⟩
  exact hxy (fin0_eq x y)

/-- Positive regression: on any nontrivial normed space `V`, there exists a smooth `1`-periodic
section with `L²(S¹)`-norm equal to `1`. -/
theorem exists_periodicSmooth_unitL2 (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Nontrivial V] :
    ∃ ξ : ℝ → V, PeriodicSmooth ξ ∧ cylinderL2Norm ξ = 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let ξ : ℝ → V := fun _ => (‖v‖⁻¹ : ℝ) • v
  have hnorm : ∀ t : ℝ, ‖ξ t‖ = 1 := fun _ => by
    have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    simp [ξ, norm_smul, abs_of_pos (inv_pos.mpr hvpos), inv_mul_cancel₀ hvpos.ne']
  refine ⟨ξ, ⟨contDiff_const, fun _ => rfl⟩, ?_⟩
  simp [cylinderL2Norm, hnorm, MeasureTheory.setIntegral_const, Real.volume_Icc]

/-- Positive regression: under `[Nontrivial V]`, the set defining `asymptoticGap J Γ` is nonempty
and bounded below by `0`, so `asymptoticGap J Γ` never degenerates to `sInf ∅ = 0`. -/
theorem asymptoticGap_set_nonempty {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Nontrivial V] (J Γ : ℝ → (V →L[ℝ] V)) :
    {c : ℝ | ∃ ξ : ℝ → V, PeriodicSmooth ξ ∧ cylinderL2Norm ξ = 1 ∧
      c = cylinderL2Norm (asymptoticOperator J Γ ξ)}.Nonempty := by
  obtain ⟨ξ, hper, hunit⟩ := exists_periodicSmooth_unitL2 V
  exact ⟨cylinderL2Norm (asymptoticOperator J Γ ξ), ξ, hper, hunit, rfl⟩

theorem asymptoticGap_nonneg {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Nontrivial V] (J Γ : ℝ → (V →L[ℝ] V)) :
    0 ≤ asymptoticGap J Γ := by
  apply Real.sInf_nonneg
  rintro c ⟨ξ, _, _, rfl⟩
  exact cylinderL2Norm_nonneg _

/-- Positive regression: `NeckTarget 1` is nontrivial and therefore admitted by the guard. -/
theorem nontrivial_neckTarget_one : Nontrivial (NeckTarget 1) :=
  ⟨constNeckPoint 1 Nat.one_pos, 0, by
    intro h
    have hnorm := norm_constNeckPoint 1 Nat.one_pos
    rw [h, norm_zero] at hnorm
    norm_num at hnorm⟩

end ImplicitAtlas.Full.AN.GuardsRegression
end
