import Mathlib.MeasureTheory.Integral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Pure-Mathlib Fubini + FTC Helper for Cylinder Variation Integrals

Kept in a minimal-import module so Lean's typeclass search for `MeasureTheory` / `ℝ`
instances runs without heavy downstream manifold imports.
-/

noncomputable section

open scoped Classical Topology ENNReal NNReal
open Set Filter MeasureTheory

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitMorse

theorem lintegral_prod_Ico_Icc_eq {f F : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_nn : ∀ s, 0 ≤ f s)
    {c d : ℝ} (hcd : c ≤ d) (hF : ∀ s, HasDerivAt F (f s) s) :
    ∫⁻ q in Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc c d,
      ENNReal.ofReal ((1 / (2 * Real.pi)) * f q.2) =
    ENNReal.ofReal (F d - F c) := by
  have hprod : ∫⁻ q in Set.Ico (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc c d,
      ENNReal.ofReal ((1 / (2 * Real.pi)) * f q.2) =
      ∫⁻ s in Set.Icc c d, ENNReal.ofReal (f s) := by
    have hmeas : Measurable (fun q : ℝ × ℝ => ENNReal.ofReal ((1 / (2 * Real.pi)) * f q.2)) :=
      (ENNReal.continuous_ofReal.comp
        (continuous_const.mul (hf_cont.comp continuous_snd))).measurable
    rw [show (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod (volume : Measure ℝ) from rfl,
      ← Measure.prod_restrict, MeasureTheory.lintegral_prod _ hmeas.aemeasurable]
    simp only [MeasureTheory.lintegral_const, Measure.restrict_apply_univ, Real.volume_Ico, sub_zero]
    have hmul : ∀ s, ENNReal.ofReal ((1 / (2 * Real.pi)) * f s) =
        ENNReal.ofReal (1 / (2 * Real.pi)) * ENNReal.ofReal (f s) :=
      fun s => ENNReal.ofReal_mul (by positivity)
    simp_rw [hmul]
    have hf_meas : Measurable (fun y : ℝ => ENNReal.ofReal (f y)) :=
      (ENNReal.continuous_ofReal.comp hf_cont).measurable
    rw [MeasureTheory.lintegral_const_mul (ENNReal.ofReal (1 / (2 * Real.pi))) hf_meas]
    rw [mul_comm (ENNReal.ofReal (1 / (2 * Real.pi))), mul_assoc,
      ← ENNReal.ofReal_mul (by positivity)]
    have h1 : (1 / (2 * Real.pi)) * (2 * Real.pi) = 1 := by
      field_simp [Real.pi_ne_zero]
    rw [h1, ENNReal.ofReal_one, mul_one]
  have hint : ∫⁻ s in Set.Icc c d, ENNReal.ofReal (f s) =
      ENNReal.ofReal (F d - F c) := by
    have hint_on : IntegrableOn f (Set.Icc c d) := hf_cont.continuousOn.integrableOn_Icc
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_on (ae_of_all _ hf_nn)]
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hcd]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hF s)
      (hf_cont.intervalIntegrable c d)]
  exact hprod.trans hint

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitMorse
end
