import ImplicitAtlas.Specs.Full.EL.StabilizationCharts
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Sum.Basic

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Sum

open ImplicitAtlas.Full.EL DetFrame

theorem verify_PR_ANALYSIS_EL2_STA_SUM_sum {W Y V Z U T : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup T] [NormedSpace ℝ T]
    {F G H : Type} [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F] [AddCommGroup G] [Module ℝ G]
    [FiniteDimensional ℝ G] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    (D : W →L[ℝ] Y) (L : F →ₗ[ℝ] Y) (h : fredholmCondition D) (hs : Function.Surjective (stabilizedValue D L))
    (D' : V →L[ℝ] Z) (M : G →ₗ[ℝ] Z) (h' : fredholmCondition D') (ht : Function.Surjective (stabilizedValue D' M))
    (D'' : U →L[ℝ] T) (N : H →ₗ[ℝ] T) (h'' : fredholmCondition D'')
    (hu : Function.Surjective (stabilizedValue D'' N)) : chartSum D L D' M D'' N h h' h'' hs ht hu :=
  chartSum_spec D L h hs D' M h' ht D'' N h'' hu

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Sum
