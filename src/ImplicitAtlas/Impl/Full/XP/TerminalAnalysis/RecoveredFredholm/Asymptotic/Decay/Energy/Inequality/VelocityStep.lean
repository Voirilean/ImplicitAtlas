import Mathlib
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.Energy.Inequality.Taylor

/-! Velocity estimate (C.11.7) of Pardon, p.189, on one orbit period: the squared `L²` norm of the
velocity `g` is equivalent to that of `T f`, up to relative errors of order `ε`. -/

noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000
open MeasureTheory Set
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open scoped ContDiff Manifold RealInnerProductSpace

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.EnergyIneq

/-! ### `L²(orbitMeasure)` toolkit -/

section L2Toolkit

/-- The orbit measure is a probability measure. -/
private theorem orbitMeasure_prob : IsProbabilityMeasure orbitMeasure := ⟨by simp [orbitMeasure]⟩

/-- The open period carries the full orbit measure. -/
private theorem orbitMeasure_compl_Ioo : orbitMeasure (Ioo (0 : ℝ) 1)ᶜ = 0 := by
  simp only [orbitMeasure, Measure.restrict_apply (measurableSet_Ioo.compl)]
  refine measure_mono_null (μ := volume) (t := {1}) ?_ (by simp)
  intro t ht
  simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_Ioo, Set.mem_Ioc, Set.mem_singleton_iff] at ht ⊢
  have h1 : ¬ (t < 1) := fun h => ht.1 ⟨ht.2.1, h⟩
  linarith

/-- The half-open period carries the full orbit measure. -/
private theorem orbitMeasure_compl_Ioc : orbitMeasure (Ioc (0 : ℝ) 1)ᶜ = 0 := by
  simp [orbitMeasure, Measure.restrict_apply]

/-- A pointwise fact on the open period holds almost everywhere. -/
private theorem ae_of_Ioo {P : ℝ → Prop} (h : ∀ t ∈ Ioo (0 : ℝ) 1, P t) :
    ∀ᵐ t ∂orbitMeasure, P t := by
  rw [Filter.eventually_iff, MeasureTheory.mem_ae_iff]
  exact measure_mono_null (μ := orbitMeasure) (fun t ht ht' => ht (h t ht')) orbitMeasure_compl_Ioo

/-- A pointwise fact on the half-open period holds almost everywhere. -/
private theorem ae_of_Ioc {P : ℝ → Prop} (h : ∀ t ∈ Ioc (0 : ℝ) 1, P t) :
    ∀ᵐ t ∂orbitMeasure, P t := by
  rw [Filter.eventually_iff, MeasureTheory.mem_ae_iff]
  exact measure_mono_null (μ := orbitMeasure) (fun t ht ht' => ht (h t ht')) orbitMeasure_compl_Ioc

/-- Orbit energies are nonnegative. -/
private theorem orbitEnergy_nonneg {V : Type} [NormedAddCommGroup V] (u : ℝ → V) :
    0 ≤ orbitEnergy u :=
  integral_nonneg fun t => sq_nonneg _

/-- Continuous functions are integrable over the period. -/
private theorem integrable_period {E : Type} [NormedAddCommGroup E] {u : ℝ → E} (hu : Continuous u) :
    Integrable u orbitMeasure :=
  (hu.integrableOn_Icc (μ := volume) (a := 0) (b := 1)).mono_set fun t ht => ⟨ht.1.le, ht.2⟩

/-- A square-integrable real function on the period is integrable. -/
private theorem integrable_of_sq {a : ℝ → ℝ} (ha : AEStronglyMeasurable a orbitMeasure)
  (ha2 : Integrable (fun t => a t ^ 2) orbitMeasure) : Integrable a orbitMeasure :=
  have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) orbitMeasure := integrable_period continuous_const
  (h1.add ha2).mono ha (Filter.Eventually.of_forall fun t => by
    simp only [Real.norm_eq_abs, Pi.add_apply, Pi.pow_apply]
    rw [abs_of_nonneg (show 0 ≤ (1 : ℝ) + a t ^ 2 by positivity)]
    calc |a t| = Real.sqrt (|a t| ^ 2) := (Real.sqrt_sq (abs_nonneg (a t))).symm
      _ = Real.sqrt (a t ^ 2) := by rw [sq_abs]
      _ ≤ 1 + a t ^ 2 := by
          nlinarith [Real.sq_sqrt (show 0 ≤ a t ^ 2 by positivity),
            sq_nonneg (2 * Real.sqrt (a t ^ 2) - 1)])

/-- The product of two square-integrable real functions is integrable. -/
private theorem integrable_mul_of_sq {a b : ℝ → ℝ} (ha : AEStronglyMeasurable a orbitMeasure)
    (hb : AEStronglyMeasurable b orbitMeasure) (ha2 : Integrable (fun t => a t ^ 2) orbitMeasure)
    (hb2 : Integrable (fun t => b t ^ 2) orbitMeasure) :
    Integrable (fun t => a t * b t) orbitMeasure :=
  (ha2.add hb2).mono (ha.mul hb) (Filter.Eventually.of_forall fun t => by
    simp only [Pi.mul_apply, Real.norm_eq_abs, Pi.add_apply, abs_mul]
    rw [abs_of_nonneg (show 0 ≤ a t ^ 2 + b t ^ 2 by positivity)]
    nlinarith [sq_abs (a t), sq_abs (b t), mul_self_nonneg (|a t| - |b t|)])

/-- The square of a sum of square-integrable functions is integrable. -/
private theorem integrable_sq_add {a b : ℝ → ℝ} (ha : AEStronglyMeasurable a orbitMeasure)
    (hb : AEStronglyMeasurable b orbitMeasure) (ha2 : Integrable (fun t => a t ^ 2) orbitMeasure)
    (hb2 : Integrable (fun t => b t ^ 2) orbitMeasure) :
    Integrable (fun t => (a t + b t) ^ 2) orbitMeasure :=
  ((ha2.add hb2).add (ha2.add hb2)).mono ((ha.add hb).pow 2) (Filter.Eventually.of_forall fun t => by
    simp only [Pi.add_apply, Pi.pow_apply, Real.norm_eq_abs]
    rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (show 0 ≤ a t ^ 2 + b t ^ 2 + (a t ^ 2 + b t ^ 2) by positivity)]
    nlinarith [sq_nonneg (a t - b t)])

/-- Expansion of the squared `L²` norm of a sum. -/
private theorem integral_sq_add {a b : ℝ → ℝ} (ha : AEStronglyMeasurable a orbitMeasure)
    (hb : AEStronglyMeasurable b orbitMeasure) (ha2 : Integrable (fun t => a t ^ 2) orbitMeasure)
    (hb2 : Integrable (fun t => b t ^ 2) orbitMeasure) :
    ∫ t, (a t + b t) ^ 2 ∂orbitMeasure =
      (∫ t, a t ^ 2 ∂orbitMeasure) + 2 * ∫ t, a t * b t ∂orbitMeasure + ∫ t, b t ^ 2 ∂orbitMeasure := by
  have hab : Integrable (fun t => a t * b t) orbitMeasure := integrable_mul_of_sq ha hb ha2 hb2
  have h2 : Integrable (fun t => 2 * (a t * b t)) orbitMeasure := hab.const_mul 2
  have hexp : (fun t => (a t + b t) ^ 2) =
      fun t => (a t ^ 2 + 2 * (a t * b t)) + b t ^ 2 :=
    funext fun t => by ring
  have h3 : Integrable (fun t => a t ^ 2 + 2 * (a t * b t)) orbitMeasure :=
    (ha2.add h2).congr (Filter.Eventually.of_forall fun t => rfl)
  calc ∫ t, (a t + b t) ^ 2 ∂orbitMeasure
      = ∫ t, (a t ^ 2 + 2 * (a t * b t)) + b t ^ 2 ∂orbitMeasure := by rw [hexp]
    _ = (∫ t, a t ^ 2 + 2 * (a t * b t) ∂orbitMeasure) + ∫ t, b t ^ 2 ∂orbitMeasure :=
        integral_add h3 hb2
    _ = ((∫ t, a t ^ 2 ∂orbitMeasure) + ∫ t, 2 * (a t * b t) ∂orbitMeasure) +
        ∫ t, b t ^ 2 ∂orbitMeasure := by rw [integral_add ha2 h2]
    _ = _ := by rw [integral_mul_left]

/-- Cauchy–Schwarz on the orbit. -/
private theorem integral_mul_le_sqrt_mul_sqrt {a b : ℝ → ℝ}
    (ha : AEStronglyMeasurable a orbitMeasure) (hb : AEStronglyMeasurable b orbitMeasure)
    (ha2 : Integrable (fun t => a t ^ 2) orbitMeasure)
    (hb2 : Integrable (fun t => b t ^ 2) orbitMeasure) :
    ∫ t, a t * b t ∂orbitMeasure ≤
      Real.sqrt (∫ t, a t ^ 2 ∂orbitMeasure) * Real.sqrt (∫ t, b t ^ 2 ∂orbitMeasure) := by
  have hA0 : 0 ≤ ∫ t, a t ^ 2 ∂orbitMeasure := integral_nonneg fun t => sq_nonneg _
  have hB0 : 0 ≤ ∫ t, b t ^ 2 ∂orbitMeasure := integral_nonneg fun t => sq_nonneg _
  rcases eq_or_lt_of_le hA0 with hA | hA
  · have hz : ∀ᵐ t ∂orbitMeasure, a t = 0 := by
      have h1 : (fun t => a t ^ 2) =ᶠ[ae orbitMeasure] (0 : ℝ → ℝ) :=
        (MeasureTheory.integral_eq_zero_iff_of_nonneg (fun t => sq_nonneg (a t)) ha2).1 hA.symm
      apply Filter.Eventually.mono h1
      intro t ht
      simp only [Pi.zero_apply] at ht
      exact pow_eq_zero ht
    have hz' : (fun t => a t * b t) =ᶠ[ae orbitMeasure] (0 : ℝ → ℝ) := by
      apply Filter.Eventually.mono hz
      intro t ht
      simp only [Pi.mul_apply, Pi.zero_apply, ht, zero_mul]
    have hz0 : ∫ t, a t * b t ∂orbitMeasure = 0 := by
      rw [integral_congr_ae hz']
      simp
    rw [hz0]
    positivity
  · -- the quadratic form `lam ↦ ∫ (lam a + b)²` is nonnegative
    have hquad : ∀ lam : ℝ, 0 ≤ lam ^ 2 * (∫ t, a t ^ 2 ∂orbitMeasure)
        + 2 * lam * (∫ t, a t * b t ∂orbitMeasure) + ∫ t, b t ^ 2 ∂orbitMeasure := by
      intro lam
      have hla : AEStronglyMeasurable (fun t => lam * a t) orbitMeasure :=
        (measurable_const : Measurable (fun _ : ℝ => lam)).aestronglyMeasurable.mul ha
      have hla2 : Integrable (fun t => (lam * a t) ^ 2) orbitMeasure :=
        (ha2.const_mul (lam ^ 2)).congr (Filter.Eventually.of_forall fun t => by simp only [mul_pow])
      have hpos : 0 ≤ ∫ t, (lam * a t + b t) ^ 2 ∂orbitMeasure := integral_nonneg fun t => sq_nonneg _
      rw [integral_sq_add hla hb hla2 hb2] at hpos
      have h1 : (∫ t, (lam * a t) ^ 2 ∂orbitMeasure) = lam ^ 2 * ∫ t, a t ^ 2 ∂orbitMeasure := by
        rw [show (fun t => (lam * a t) ^ 2) = fun t => lam ^ 2 * a t ^ 2 from funext fun t => by ring]
        exact integral_mul_left _ _
      have h2 : (∫ t, (lam * a t) * b t ∂orbitMeasure) = lam * ∫ t, a t * b t ∂orbitMeasure := by
        rw [show (fun t => (lam * a t) * b t) = fun t => lam * (a t * b t) from funext fun t => by ring]
        exact integral_mul_left _ _
      rw [h1, h2] at hpos
      ring_nf at hpos ⊢
      exact hpos
    have hC2 : (∫ t, a t * b t ∂orbitMeasure) ^ 2 ≤
        (∫ t, a t ^ 2 ∂orbitMeasure) * (∫ t, b t ^ 2 ∂orbitMeasure) := by
      have hAne : (∫ t, a t ^ 2 ∂orbitMeasure) ≠ 0 := ne_of_gt hA
      have h := hquad (-(∫ t, a t * b t ∂orbitMeasure) / ∫ t, a t ^ 2 ∂orbitMeasure)
      have h1 : (-(∫ t, a t * b t ∂orbitMeasure) / ∫ t, a t ^ 2 ∂orbitMeasure) ^ 2 *
          (∫ t, a t ^ 2 ∂orbitMeasure) =
          (∫ t, a t * b t ∂orbitMeasure) ^ 2 / ∫ t, a t ^ 2 ∂orbitMeasure := by
        field_simp [hAne] <;> ring
      have h2 : 2 * (-(∫ t, a t * b t ∂orbitMeasure) / ∫ t, a t ^ 2 ∂orbitMeasure) *
          (∫ t, a t * b t ∂orbitMeasure) =
          -(2 * ((∫ t, a t * b t ∂orbitMeasure) ^ 2 / ∫ t, a t ^ 2 ∂orbitMeasure)) := by
        field_simp [hAne] <;> ring
      rw [h1, h2] at h
      have h4 : (∫ t, a t * b t ∂orbitMeasure) ^ 2 / ∫ t, a t ^ 2 ∂orbitMeasure ≤
          ∫ t, b t ^ 2 ∂orbitMeasure := by linarith
      rw [div_le_iff₀ hA] at h4
      nlinarith
    calc ∫ t, a t * b t ∂orbitMeasure ≤ |∫ t, a t * b t ∂orbitMeasure| := le_abs_self _
      _ = Real.sqrt ((∫ t, a t * b t ∂orbitMeasure) ^ 2) := by
          rw [← sq_abs, Real.sqrt_sq (abs_nonneg _)]
      _ ≤ Real.sqrt ((∫ t, a t ^ 2 ∂orbitMeasure) * (∫ t, b t ^ 2 ∂orbitMeasure)) :=
          Real.sqrt_le_sqrt hC2
      _ = Real.sqrt (∫ t, a t ^ 2 ∂orbitMeasure) * Real.sqrt (∫ t, b t ^ 2 ∂orbitMeasure) :=
        Real.sqrt_mul hA0 (∫ t, b t ^ 2 ∂orbitMeasure)

/-- Minkowski's inequality on the orbit, squared form. -/
private theorem integral_sq_add_le {a b : ℝ → ℝ} (ha : AEStronglyMeasurable a orbitMeasure)
    (hb : AEStronglyMeasurable b orbitMeasure) (ha2 : Integrable (fun t => a t ^ 2) orbitMeasure)
    (hb2 : Integrable (fun t => b t ^ 2) orbitMeasure) :
    ∫ t, (a t + b t) ^ 2 ∂orbitMeasure ≤
      (Real.sqrt (∫ t, a t ^ 2 ∂orbitMeasure) + Real.sqrt (∫ t, b t ^ 2 ∂orbitMeasure)) ^ 2 := by
  rw [integral_sq_add ha hb ha2 hb2]
  have hcs := integral_mul_le_sqrt_mul_sqrt ha hb ha2 hb2
  have hA0 : 0 ≤ ∫ t, a t ^ 2 ∂orbitMeasure := integral_nonneg fun t => sq_nonneg _
  have hB0 : 0 ≤ ∫ t, b t ^ 2 ∂orbitMeasure := integral_nonneg fun t => sq_nonneg _
  have h1 : Real.sqrt (∫ t, a t ^ 2 ∂orbitMeasure) ^ 2 = ∫ t, a t ^ 2 ∂orbitMeasure := Real.sq_sqrt hA0
  have h2 : Real.sqrt (∫ t, b t ^ 2 ∂orbitMeasure) ^ 2 = ∫ t, b t ^ 2 ∂orbitMeasure := Real.sq_sqrt hB0
  nlinarith

/-- Square roots of energies. -/
private theorem sqrt_le_of_sq_le {X a b : ℝ} (hX : 0 ≤ X) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : X ≤ (a + b) ^ 2) : Real.sqrt X ≤ a + b := by
  refine le_trans (Real.sqrt_le_sqrt h) ?_
  rw [Real.sqrt_sq (add_nonneg ha hb)]

end L2Toolkit

/-- (C.11.7) of Pardon, p.189: on one orbit period the velocity `g` and the operator `T f` have
equivalent squared `L²` norms, up to relative errors of order `ε`, with a constant depending only on
`c`, `gap` and the sup norm of `K`. -/
theorem c117_velocity {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (L K : ℝ → V →L[ℝ] V)
    (B : ℝ × V → V →L[ℝ] V) (Q : ℝ × V → V) (gap r₀ c : ℝ) (hg : 0 < gap)
    (hc : RemainderBounds B Q r₀ c) (hL : ∀ t : ℝ, ∀ v : V, ‖L t v‖ = ‖v‖)
    (hK : Continuous K)
    (hspec : ∀ f : ℝ → V, ContDiff ℝ ∞ f → Function.Periodic f 1 →
      gap ^ 2 * orbitEnergy f ≤ orbitEnergy (orbitT L K f)) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ r₀ / 2 → ∀ f g : ℝ → V,
      ContDiff ℝ ∞ f → Function.Periodic f 1 → ContDiff ℝ ∞ g → Function.Periodic g 1 →
      (∀ t : ℝ, g t + orbitT L K f t + B (t, f t) (deriv f t) + Q (t, f t) = 0) →
      (∀ t : ℝ, ‖f t‖ < ε) →
      orbitEnergy g ≤ (1 + κ * ε) ^ 2 * orbitEnergy (orbitT L K f) ∧
        (max 0 (1 - κ * ε)) ^ 2 * orbitEnergy (orbitT L K f) ≤ orbitEnergy g := by
  obtain ⟨C_K, hCK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (f := K) hK.continuousOn
  have hCK0 : 0 ≤ C_K := le_trans (norm_nonneg _) (hCK 0 (by simp))
  have hA0 : 0 ≤ 1 + C_K / gap + 1 / gap := by
    have h1 := div_nonneg hCK0 hg.le
    have h2 := div_nonneg (zero_le_one) hg.le
    linarith
  refine ⟨c * (1 + C_K / gap + 1 / gap), mul_nonneg hc.nonneg hA0, ?_⟩
  intro ε hε0 hε f g hfs hfp hgs hgp heq hfε
  have hfC : Continuous f := hfs.continuous
  have hgC : Continuous g := hgs.continuous
  have hderC : Continuous (deriv f) := by
    first
      | exact (hfs.continuous_deriv (m := 1) (by simp)).continuous
      | exact (contDiff_one_iff_deriv.mp (hfs.of_le (by simp))).2
      | exact (contDiff_infty_iff_deriv.mp hfs).2.continuous
  have hf'l : ∀ t : ℝ, ‖f t‖ ≤ r₀ / 2 := fun t => le_of_lt (lt_of_lt_of_le (hfε t) hε)
  have hIcc : ∀ t ∈ Ioc (0 : ℝ) 1, t ∈ Icc (0 : ℝ) 1 := fun t ht => ⟨ht.1.le, ht.2⟩
  -- the remainder is bounded by `c ε (‖f'‖ + ‖f‖)` on the period
  have hRb : ∀ t ∈ Ioc (0 : ℝ) 1,
      ‖B (t, f t) (deriv f t) + Q (t, f t)‖ ≤ c * ε * (‖deriv f t‖ + ‖f t‖) := by
    intro t ht
    have h3 : ‖B (t, f t)‖ ≤ c * ε :=
      ((hc.B_bound t (hIcc t ht) (f t) (hf'l t)).trans
        (mul_le_mul_of_nonneg_left (le_of_lt (hfε t)) hc.nonneg))
    have h4 : ‖Q (t, f t)‖ ≤ c * ε * ‖f t‖ :=
      le_trans (hc.Q_bound t (hIcc t ht) (f t) (hf'l t))
        (le_of_eq_of_le (by ring : c * ‖f t‖ ^ 2 = (c * ‖f t‖) * ‖f t‖)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_of_lt (hfε t)) hc.nonneg)
            (norm_nonneg _)))
    calc ‖B (t, f t) (deriv f t) + Q (t, f t)‖ ≤ ‖B (t, f t) (deriv f t)‖ + ‖Q (t, f t)‖ :=
        norm_add_le _ _
      _ ≤ ‖B (t, f t)‖ * ‖deriv f t‖ + c * ε * ‖f t‖ :=
        add_le_add (ContinuousLinearMap.le_opNorm _ _) h4
      _ ≤ c * ε * ‖deriv f t‖ + c * ε * ‖f t‖ :=
        add_le_add_right (mul_le_mul_of_nonneg_right h3 (norm_nonneg _)) _
      _ = c * ε * (‖deriv f t‖ + ‖f t‖) := by ring
  -- `‖f'‖ ≤ ‖T f‖ + C_K ‖f‖` on the period
  have hf'le : ∀ t ∈ Ioc (0 : ℝ) 1, ‖deriv f t‖ ≤ ‖orbitT L K f t‖ + C_K * ‖f t‖ := by
    intro t ht
    have hSt : L t (deriv f t) = orbitT L K f t - K t (f t) := by
      show L t (deriv f t) = (L t (deriv f t) + K t (f t)) - K t (f t)
      abel
    calc ‖deriv f t‖ = ‖L t (deriv f t)‖ := (hL t (deriv f t)).symm
      _ = ‖orbitT L K f t - K t (f t)‖ := by rw [hSt]
      _ ≤ ‖orbitT L K f t‖ + ‖K t (f t)‖ := norm_sub_le _ _
      _ ≤ ‖orbitT L K f t‖ + C_K * ‖f t‖ :=
          add_le_add_left (le_trans (ContinuousLinearMap.le_opNorm _ _)
            (mul_le_mul_of_nonneg_right (hCK t (hIcc t ht)) (norm_nonneg _))) _
  -- the spectral inequality in square-root form
  have hspec' := hspec f hfs hfp
  have hES0 : 0 ≤ orbitEnergy (orbitT L K f) := orbitEnergy_nonneg _
  have hEg0 : 0 ≤ orbitEnergy g := orbitEnergy_nonneg _
  have hEf0 : 0 ≤ orbitEnergy f := orbitEnergy_nonneg _
  have hEf'0 : 0 ≤ orbitEnergy (deriv f) := orbitEnergy_nonneg _
  have hofle : Real.sqrt (orbitEnergy f) ≤ Real.sqrt (orbitEnergy (orbitT L K f)) / gap := by
    apply (le_div_iff₀ hg).2
    have h1 : Real.sqrt (gap ^ 2 * orbitEnergy f) ≤ Real.sqrt (orbitEnergy (orbitT L K f)) :=
      Real.sqrt_le_sqrt hspec'
    rw [Real.sqrt_mul (sq_nonneg gap), Real.sqrt_sq hg.le] at h1
    simpa [mul_comm] using h1
  -- integrability data for the continuous coefficients
  have hNC : Continuous (fun t => c * ε * (‖deriv f t‖ + ‖f t‖)) :=
    continuous_const.mul (hderC.norm.add hfC.norm)
  have hNI : Integrable (fun t => c * ε * (‖deriv f t‖ + ‖f t‖)) orbitMeasure :=
    integrable_period hNC
  have hN2 : Integrable (fun t => (c * ε * (‖deriv f t‖ + ‖f t‖)) ^ 2) orbitMeasure :=
    integrable_period (hNC.pow 2)
  have hggI : Integrable (fun t => ‖g t‖) orbitMeasure := integrable_period hgC.norm
  have hgg2 : Integrable (fun t => ‖g t‖ ^ 2) orbitMeasure := integrable_period (hgC.norm.pow 2)
  have hCf : Continuous (fun t => C_K * ‖f t‖) := continuous_const.mul hfC.norm
  by_cases hFS : Integrable (fun t => ‖orbitT L K f t‖ ^ 2) orbitMeasure
  · -- generic case: `‖T f‖` is square-integrable
    have hw_ae : AEStronglyMeasurable (fun t => ‖orbitT L K f t‖) orbitMeasure := by
      obtain ⟨m, hm, hfm⟩ := hFS.aestronglyMeasurable
      refine ⟨fun t => Real.sqrt (m t), hm.measurable.sqrt.stronglyMeasurable, ?_⟩
      apply Filter.Eventually.mono hfm
      intro t ht
      have ht' : ‖orbitT L K f t‖ ^ 2 = m t := ht
      show ‖orbitT L K f t‖ = Real.sqrt (m t)
      rw [← Real.sqrt_sq (norm_nonneg _), ht']
    -- pointwise triangle inequalities, squared
    have hgN : ∀ t ∈ Ioc (0 : ℝ) 1,
        ‖g t‖ ^ 2 ≤ (‖orbitT L K f t‖ + c * ε * (‖deriv f t‖ + ‖f t‖)) ^ 2 := by
      intro t ht
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      have hgt : g t = -(orbitT L K f t + (B (t, f t) (deriv f t) + Q (t, f t))) := by
        have hac : g t + (orbitT L K f t + (B (t, f t) (deriv f t) + Q (t, f t))) =
            g t + orbitT L K f t + B (t, f t) (deriv f t) + Q (t, f t) := by ac_rfl
        rw [eq_neg_iff_add_eq_zero, hac]
        exact heq t
      rw [hgt, norm_neg]
      calc ‖orbitT L K f t + (B (t, f t) (deriv f t) + Q (t, f t))‖
          ≤ ‖orbitT L K f t‖ + ‖B (t, f t) (deriv f t) + Q (t, f t)‖ := norm_add_le _ _
        _ ≤ _ := add_le_add_left (hRb t ht) _
    have hEg_le : orbitEnergy g ≤
        ∫ t, (‖orbitT L K f t‖ + c * ε * (‖deriv f t‖ + ‖f t‖)) ^ 2 ∂orbitMeasure :=
      integral_mono_ae hgg2 (integrable_sq_add hw_ae hNI.aestronglyMeasurable hFS hN2) (ae_of_Ioc hgN)
    have hwgN : ∀ t ∈ Ioc (0 : ℝ) 1,
        ‖orbitT L K f t‖ ^ 2 ≤ (‖g t‖ + c * ε * (‖deriv f t‖ + ‖f t‖)) ^ 2 := by
      intro t ht
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      have hSt : orbitT L K f t = -(g t + (B (t, f t) (deriv f t) + Q (t, f t))) := by
        have hac : orbitT L K f t + (g t + (B (t, f t) (deriv f t) + Q (t, f t))) =
            g t + orbitT L K f t + B (t, f t) (deriv f t) + Q (t, f t) := by ac_rfl
        rw [eq_neg_iff_add_eq_zero, hac]
        exact heq t
      rw [hSt, norm_neg]
      calc ‖g t + (B (t, f t) (deriv f t) + Q (t, f t))‖
          ≤ ‖g t‖ + ‖B (t, f t) (deriv f t) + Q (t, f t)‖ := norm_add_le _ _
        _ ≤ _ := add_le_add_left (hRb t ht) _
    have hES_le : orbitEnergy (orbitT L K f) ≤
        ∫ t, (‖g t‖ + c * ε * (‖deriv f t‖ + ‖f t‖)) ^ 2 ∂orbitMeasure :=
      integral_mono_ae hFS
        (integrable_sq_add hggI.aestronglyMeasurable hNI.aestronglyMeasurable hgg2 hN2) (ae_of_Ioc hwgN)
    -- the energy of `f'` through that of `T f`
    have hCfI : Integrable (fun t => C_K * ‖f t‖) orbitMeasure := integrable_period hCf
    have hCf2 : Integrable (fun t => (C_K * ‖f t‖) ^ 2) orbitMeasure :=
      integrable_period (hCf.pow 2)
    have hEf'_le : orbitEnergy (deriv f) ≤
        ∫ t, (‖orbitT L K f t‖ + C_K * ‖f t‖) ^ 2 ∂orbitMeasure :=
      integral_mono_ae (integrable_period (hderC.norm.pow 2))
        (integrable_sq_add hw_ae hCfI.aestronglyMeasurable hFS hCf2)
        (ae_of_Ioc fun t ht => pow_le_pow_left₀ (norm_nonneg _) (hf'le t ht) 2)
    -- Minkowski (squared) for the three decompositions and for `(‖f'‖, ‖f‖)`
    have hcs1 := integral_sq_add_le hw_ae hNI.aestronglyMeasurable hFS hN2
    have hcs2 := integral_sq_add_le hggI.aestronglyMeasurable hNI.aestronglyMeasurable hgg2 hN2
    have hcs3 := integral_sq_add_le hw_ae hCfI.aestronglyMeasurable hFS hCf2
    have hcs4 := integral_sq_add_le (integrable_period hderC.norm).aestronglyMeasurable
      (integrable_period hfC.norm).aestronglyMeasurable
      (integrable_period (hderC.norm.pow 2)) (integrable_period (hfC.norm.pow 2))
    -- square roots
    have hoS0 : 0 ≤ Real.sqrt (orbitEnergy (orbitT L K f)) := Real.sqrt_nonneg _
    have hog0 : 0 ≤ Real.sqrt (orbitEnergy g) := Real.sqrt_nonneg _
    have hof0 : 0 ≤ Real.sqrt (orbitEnergy f) := Real.sqrt_nonneg _
    have hof'0 : 0 ≤ Real.sqrt (orbitEnergy (deriv f)) := Real.sqrt_nonneg _
    have hN0 : 0 ≤ c * ε := mul_nonneg hc.nonneg hε0.le
    have hCfE : ∫ t, (C_K * ‖f t‖) ^ 2 ∂orbitMeasure = (C_K * Real.sqrt (orbitEnergy f)) ^ 2 := by
      have he : (fun t => (C_K * ‖f t‖) ^ 2) = fun t => C_K ^ 2 * ‖f t‖ ^ 2 := funext fun t => by ring
      have hEfi : ∫ t, ‖f t‖ ^ 2 ∂orbitMeasure = orbitEnergy f := rfl
      rw [he, integral_mul_left, hEfi, mul_pow, Real.sq_sqrt hEf0]
    have hCf0 : 0 ≤ C_K * Real.sqrt (orbitEnergy f) := mul_nonneg hCK0 hof0
    -- (i) `‖f'‖₂ ≤ oS + C_K ‖f‖₂`
    have hstep1 : Real.sqrt (orbitEnergy (deriv f)) ≤
        Real.sqrt (orbitEnergy (orbitT L K f)) + C_K * Real.sqrt (orbitEnergy f) := by
      apply sqrt_le_of_sq_le hEf'0 hoS0 hCf0
      calc orbitEnergy (deriv f) ≤ ∫ t, (‖orbitT L K f t‖ + C_K * ‖f t‖) ^ 2 ∂orbitMeasure :=
          hEf'_le
        _ ≤ (Real.sqrt (orbitEnergy (orbitT L K f)) +
            Real.sqrt (∫ t, (C_K * ‖f t‖) ^ 2 ∂orbitMeasure)) ^ 2 := hcs3
        _ = _ := by rw [hCfE, Real.sqrt_sq hCf0]
    -- (ii) the `L²` norm of the remainder bound
    have hNeq : ∫ t, (c * ε * (‖deriv f t‖ + ‖f t‖)) ^ 2 ∂orbitMeasure =
        (c * ε) ^ 2 * ∫ t, (‖deriv f t‖ + ‖f t‖) ^ 2 ∂orbitMeasure := by
      rw [show (fun t => (c * ε * (‖deriv f t‖ + ‖f t‖)) ^ 2) =
        fun t => (c * ε) ^ 2 * (‖deriv f t‖ + ‖f t‖) ^ 2 from funext fun t => by ring]
      exact integral_mul_left _ _
    have hX0 : 0 ≤ ∫ t, (‖deriv f t‖ + ‖f t‖) ^ 2 ∂orbitMeasure := integral_nonneg fun t => sq_nonneg _
    have hstep2 : Real.sqrt (∫ t, (c * ε * (‖deriv f t‖ + ‖f t‖)) ^ 2 ∂orbitMeasure) ≤
        c * ε * (Real.sqrt (orbitEnergy (deriv f)) + Real.sqrt (orbitEnergy f)) := by
      rw [hNeq, Real.sqrt_mul (sq_nonneg (c * ε)), Real.sqrt_sq hN0]
      refine mul_le_mul_of_nonneg_left ?_ hN0
      apply sqrt_le_of_sq_le hX0 hof'0 hof0
      exact hcs4
    -- (iii) combine with the spectral gap
    have hstep3 : Real.sqrt (orbitEnergy (deriv f)) + Real.sqrt (orbitEnergy f) ≤
        (1 + C_K / gap + 1 / gap) * Real.sqrt (orbitEnergy (orbitT L K f)) := by
      have h2 : C_K * Real.sqrt (orbitEnergy f) ≤
          C_K * (Real.sqrt (orbitEnergy (orbitT L K f)) / gap) :=
        mul_le_mul_of_nonneg_left hofle hCK0
      calc Real.sqrt (orbitEnergy (deriv f)) + Real.sqrt (orbitEnergy f)
          ≤ (Real.sqrt (orbitEnergy (orbitT L K f)) + C_K * Real.sqrt (orbitEnergy f)) +
            Real.sqrt (orbitEnergy f) := add_le_add_right hstep1 _
        _ ≤ Real.sqrt (orbitEnergy (orbitT L K f)) +
            C_K * (Real.sqrt (orbitEnergy (orbitT L K f)) / gap) +
            Real.sqrt (orbitEnergy (orbitT L K f)) / gap :=
            add_le_add (add_le_add_left h2 _) hofle
        _ = _ := by ring
    have hlast : c * ε * ((1 + C_K / gap + 1 / gap) * Real.sqrt (orbitEnergy (orbitT L K f))) ≤
        c * (1 + C_K / gap + 1 / gap) * ε * Real.sqrt (orbitEnergy (orbitT L K f)) := le_of_eq (by ring)
    have hstep4 : Real.sqrt (∫ t, (c * ε * (‖deriv f t‖ + ‖f t‖)) ^ 2 ∂orbitMeasure) ≤
        c * (1 + C_K / gap + 1 / gap) * ε * Real.sqrt (orbitEnergy (orbitT L K f)) :=
      le_trans hstep2 (le_trans (mul_le_mul_of_nonneg_left hstep3 hN0) hlast)
    -- (U) upper bound
    have hog_le : Real.sqrt (orbitEnergy g) ≤ Real.sqrt (orbitEnergy (orbitT L K f)) +
        Real.sqrt (∫ t, (c * ε * (‖deriv f t‖ + ‖f t‖)) ^ 2 ∂orbitMeasure) :=
      sqrt_le_of_sq_le hEg0 hoS0 (Real.sqrt_nonneg _) (le_trans hEg_le hcs1)
    have hUp : orbitEnergy g ≤
        (1 + c * (1 + C_K / gap + 1 / gap) * ε) ^ 2 * orbitEnergy (orbitT L K f) := by
      have h1 : Real.sqrt (orbitEnergy g) ≤
          (1 + c * (1 + C_K / gap + 1 / gap) * ε) * Real.sqrt (orbitEnergy (orbitT L K f)) :=
        le_trans hog_le (by linarith [hstep4])
      calc orbitEnergy g = Real.sqrt (orbitEnergy g) ^ 2 := (Real.sq_sqrt hEg0).symm
        _ ≤ ((1 + c * (1 + C_K / gap + 1 / gap) * ε) *
            Real.sqrt (orbitEnergy (orbitT L K f))) ^ 2 := pow_le_pow_left₀ hog0 h1 2
        _ = _ := by rw [mul_pow, Real.sq_sqrt hES0]
    -- (L) lower bound
    have hoS_le : Real.sqrt (orbitEnergy (orbitT L K f)) ≤ Real.sqrt (orbitEnergy g) +
        Real.sqrt (∫ t, (c * ε * (‖deriv f t‖ + ‖f t‖)) ^ 2 ∂orbitMeasure) :=
      sqrt_le_of_sq_le hES0 hog0 (Real.sqrt_nonneg _) (le_trans hES_le hcs2)
    have hLow : (max 0 (1 - c * (1 + C_K / gap + 1 / gap) * ε)) ^ 2 *
        orbitEnergy (orbitT L K f) ≤ orbitEnergy g := by
      have h1 : (1 - c * (1 + C_K / gap + 1 / gap) * ε) *
          Real.sqrt (orbitEnergy (orbitT L K f)) ≤ Real.sqrt (orbitEnergy g) := by
        nlinarith [hoS_le, hstep4]
      have h2 : max 0 (1 - c * (1 + C_K / gap + 1 / gap) * ε) *
          Real.sqrt (orbitEnergy (orbitT L K f)) ≤ Real.sqrt (orbitEnergy g) := by
        rcases le_or_lt (1 - c * (1 + C_K / gap + 1 / gap) * ε) 0 with h | h
        · rw [max_eq_left h, zero_mul]
          exact hog0
        · rw [max_eq_right (le_of_lt h)]
          exact h1
      calc (max 0 (1 - c * (1 + C_K / gap + 1 / gap) * ε)) ^ 2 * orbitEnergy (orbitT L K f)
          = (max 0 (1 - c * (1 + C_K / gap + 1 / gap) * ε) *
            Real.sqrt (orbitEnergy (orbitT L K f))) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hES0]
        _ ≤ Real.sqrt (orbitEnergy g) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (le_max_left _ _) hoS0) h2 2
        _ = orbitEnergy g := Real.sq_sqrt hEg0
    exact ⟨hUp, hLow⟩
  · -- degenerate case: `‖T f‖²` is not integrable, so its integral vanishes
    have hESz : orbitEnergy (orbitT L K f) = 0 := MeasureTheory.integral_undef hFS
    have hEfz : orbitEnergy f = 0 := by
      have h1 := hspec f hfs hfp
      rw [hESz] at h1
      nlinarith [hEf0, sq_pos_of_pos hg]
    have hfI : Integrable (fun t => ‖f t‖ ^ 2) orbitMeasure :=
      integrable_period (hfC.norm.pow 2)
    have hz : ∀ᵐ t ∂orbitMeasure, ‖f t‖ ^ 2 = 0 := by
      have h1 : (fun t => ‖f t‖ ^ 2) =ᶠ[ae orbitMeasure] (0 : ℝ → ℝ) := by
        apply (MeasureTheory.integral_eq_zero_iff_of_nonneg (fun t => sq_nonneg (‖f t‖)) hfI).1
        unfold orbitEnergy at hEfz
        exact hEfz
      apply Filter.Eventually.mono h1
      intro t ht
      simp only [Pi.zero_apply] at ht
      exact ht
    -- hence `f` vanishes on the open period
    have hf0 : ∀ t ∈ Ioo (0 : ℝ) 1, f t = 0 := by
      have hUopen : IsOpen {t : ℝ | f t ≠ 0} := (isOpen_ne : IsOpen {y : V | y ≠ 0}).preimage hfC
      have hf0set : {t : ℝ | f t = 0} ∈ MeasureTheory.ae orbitMeasure := by
        apply Filter.Eventually.mono hz
        intro t ht
        exact norm_eq_zero.1 (pow_eq_zero ht)
      have hvol0 : orbitMeasure {t : ℝ | f t ≠ 0} = 0 := by
        have hset : {t : ℝ | f t = 0}ᶜ = {t : ℝ | f t ≠ 0} := by
          ext t; simp
        rw [← hset]
        exact MeasureTheory.mem_ae_iff.1 hf0set
      have hvol : volume ({t : ℝ | f t ≠ 0} ∩ Ioc (0 : ℝ) 1) = 0 := by
        have h1 : orbitMeasure {t : ℝ | f t ≠ 0} =
            volume ({t : ℝ | f t ≠ 0} ∩ Ioc (0 : ℝ) 1) := by
          simp only [orbitMeasure, Measure.restrict_apply hUopen.measurableSet, Set.inter_comm]
        rw [← h1, hvol0]
      have hU : {t : ℝ | f t ≠ 0} ∩ Ioo (0 : ℝ) 1 = ∅ := by
        by_contra hne
        obtain ⟨t₀, ht₀⟩ := Set.nonempty_iff_ne_empty.2 hne
        have hsub : {t : ℝ | f t ≠ 0} ∩ Ioo (0 : ℝ) 1 ⊆ {t : ℝ | f t ≠ 0} ∩ Ioc (0 : ℝ) 1 :=
          fun t ht => ⟨ht.1, ht.2.1, le_of_lt ht.2.2⟩
        have hpos := (hUopen.inter isOpen_Ioo).measure_pos (μ := volume) ⟨t₀, ht₀⟩
        exact ((ne_of_lt hpos) (measure_mono_null hsub hvol).symm).elim
      intro t ht
      by_contra h
      have hmem : t ∈ {t : ℝ | f t ≠ 0} ∩ Ioo (0 : ℝ) 1 := ⟨h, ht⟩
      rw [hU] at hmem
      exact hmem
    have hder0 : ∀ t ∈ Ioo (0 : ℝ) 1, deriv f t = 0 := by
      intro t ht
      have hd : HasDerivAt f (deriv f t) t := (hfs.differentiable (by simp) t).hasDerivAt
      have hev : f =ᶠ[nhds t] fun _ => (0 : V) :=
        (isOpen_Ioo.eventually_mem ht).mono fun s hs => hf0 s hs
      exact (hd.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const t (0 : V))
    -- everything vanishes on the open period, hence `g` has zero energy
    have hEgz : orbitEnergy g = 0 := by
      have hg0 : ∀ t ∈ Ioo (0 : ℝ) 1, g t = 0 := by
        intro t ht
        have hIoc : t ∈ Ioc (0 : ℝ) 1 := ⟨ht.1, le_of_lt ht.2⟩
        have hS0 : orbitT L K f t = 0 := by
          show L t (deriv f t) + K t (f t) = 0
          rw [hder0 t ht, hf0 t ht]; simp
        have hQ0 : Q (t, 0) = 0 := by
          have h1 : ‖Q (t, f t)‖ ≤ c * ‖f t‖ ^ 2 := hc.Q_bound t (hIcc t hIoc) (f t) (hf'l t)
          rw [hf0 t ht] at h1
          exact norm_le_zero_iff.1 (by simpa using h1)
        have h1 := heq t
        simp only [hS0, hder0 t ht, hf0 t ht, hQ0, map_zero, add_zero] at h1
        exact h1
      have hz' : (fun t => ‖g t‖ ^ 2) =ᶠ[ae orbitMeasure] (fun _ : ℝ => (0 : ℝ)) :=
        ae_of_Ioo (P := fun t => ‖g t‖ ^ 2 = 0) fun t ht => by simpa using hg0 t ht
      unfold orbitEnergy
      rw [integral_congr_ae hz']
      simp
    rw [hEgz, hESz]
    simp

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Decay.EnergyIneq
