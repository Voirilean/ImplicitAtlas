import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral

/-!
# Fubini helpers for continuous functions on `[a, b) × [c, d]`

Isolated from `ImplicitAtlas` imports so `MeasureTheory` typeclass synthesis on `ℝ × ℝ`
stays instantaneous.
-/

noncomputable section

open scoped ENNReal
open Set MeasureTheory intervalIntegral

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.RectIntegral

theorem integrableOn_rect_of_continuous {a b c d : ℝ} {g : ℝ × ℝ → ℝ} (hg : Continuous g) :
    IntegrableOn g (Set.Ico a b ×ˢ Set.Icc c d) :=
  (hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Set.Ico_subset_Icc_self Subset.rfl)

theorem integral_rect_eq_iterated_symm {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {g : ℝ × ℝ → ℝ} (hg : Continuous g) :
    ∫ q in Set.Ico a b ×ˢ Set.Icc c d, g q = ∫ s in c..d, ∫ t in a..b, g (t, s) := by
  have hi : IntegrableOn g (Set.Ico a b ×ˢ Set.Icc c d) := integrableOn_rect_of_continuous hg
  have hprod : (volume : Measure (ℝ × ℝ)).restrict (Set.Ico a b ×ˢ Set.Icc c d) =
      ((volume : Measure ℝ).restrict (Set.Ico a b)).prod
        ((volume : Measure ℝ).restrict (Set.Icc c d)) := by
    rw [show (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod (volume : Measure ℝ) from rfl,
      ← Measure.prod_restrict]
  rw [hprod, MeasureTheory.integral_prod_symm _ (by rwa [← hprod])]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hcd]
  refine intervalIntegral.integral_congr fun s _ => ?_
  rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Ico_ae_eq_Ioc, ← intervalIntegral.integral_of_le hab]

theorem integral_rect_eq_iterated {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {g : ℝ × ℝ → ℝ} (hg : Continuous g) :
    ∫ q in Set.Ico a b ×ˢ Set.Icc c d, g q = ∫ t in a..b, ∫ s in c..d, g (t, s) := by
  have hi : IntegrableOn g (Set.Ico a b ×ˢ Set.Icc c d) := integrableOn_rect_of_continuous hg
  have hprod : (volume : Measure (ℝ × ℝ)).restrict (Set.Ico a b ×ˢ Set.Icc c d) =
      ((volume : Measure ℝ).restrict (Set.Ico a b)).prod
        ((volume : Measure ℝ).restrict (Set.Icc c d)) := by
    rw [show (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod (volume : Measure ℝ) from rfl,
      ← Measure.prod_restrict]
  rw [hprod, MeasureTheory.integral_prod _ (by rwa [← hprod])]
  rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Ico_ae_eq_Ioc, ← intervalIntegral.integral_of_le hab]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hcd]

theorem lintegral_prod_symm_Ico {a b : ℝ} {S : Set ℝ} {g : ℝ × ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ s in S, ∫⁻ t in Set.Ico a b, g (t, s) =
      ∫⁻ q in Set.Ico a b ×ˢ S, g q := by
  have hprod : (volume : Measure (ℝ × ℝ)).restrict (Set.Ico a b ×ˢ S) =
      ((volume : Measure ℝ).restrict (Set.Ico a b)).prod ((volume : Measure ℝ).restrict S) := by
    rw [show (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod (volume : Measure ℝ) from rfl,
      ← Measure.prod_restrict]
  rw [hprod, lintegral_prod_symm _ hg.aemeasurable]

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.RectIntegral
end
