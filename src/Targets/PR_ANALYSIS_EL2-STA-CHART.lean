import ImplicitAtlas.Specs.Full.EL.StabilizationCharts
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Chart.Basic

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Chart

open ImplicitAtlas.Full.EL DetFrame

theorem verify_PR_ANALYSIS_EL2_STA_CHART_choices {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F : Type} [AddCommGroup F] [Module ℝ F]
    [FiniteDimensional ℝ F] (D : W →L[ℝ] Y) (L : F →ₗ[ℝ] Y) (h : fredholmCondition D)
    (hs : Function.Surjective (stabilizedValue D L)) : chartChoices D L h hs :=
  chartChoices_spec D L h hs

theorem verify_PR_ANALYSIS_EL2_STA_CHART_permutation {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F : Type} [AddCommGroup F] [Module ℝ F]
    [FiniteDimensional ℝ F] (D : W →L[ℝ] Y) (L : F →ₗ[ℝ] Y) (h : fredholmCondition D)
    (hs : Function.Surjective (stabilizedValue D L)) : chartPermutation D L h hs :=
  chartPermutation_spec D L h hs

theorem verify_PR_ANALYSIS_EL2_STA_CHART_onto {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F : Type} [AddCommGroup F] [Module ℝ F]
    [FiniteDimensional ℝ F] (D : W →L[ℝ] Y) (L : F →ₗ[ℝ] Y) (h : fredholmCondition D)
    (hs : Function.Surjective (stabilizedValue D L)) : chartOnto D L h hs :=
  chartOnto_spec D L h hs

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Chart
