import ImplicitAtlas.Specs.Full.EL.StabilizationCharts
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Naturality.Basic

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Naturality

open ImplicitAtlas.Full.EL DetFrame

theorem verify_PR_ANALYSIS_EL2_STA_NAT_naturality {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F : Type} [AddCommGroup F] [Module ℝ F]
    [FiniteDimensional ℝ F] (D : W →L[ℝ] Y) (L : F →ₗ[ℝ] Y) (h : fredholmCondition D)
    (hs : Function.Surjective (stabilizedValue D L))
    {V Z : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {G : Type} [AddCommGroup G] [Module ℝ G] [FiniteDimensional ℝ G]
    (D' : V →L[ℝ] Z) (M : G →ₗ[ℝ] Z) (h' : fredholmCondition D')
    (ht : Function.Surjective (stabilizedValue D' M)) : chartNaturality D L D' M h h' hs ht :=
  chartNaturality_spec D L h hs D' M h' ht

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Naturality
