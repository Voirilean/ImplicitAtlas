import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Chart.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Compact.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Correction.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Transport.Basic

/-!
# The determinant family analysis (Pardon C.13.3, C.13.19–C.13.22)

Assembly of the interval, correction, chart, compact-perturbation and transport analyses into
`DeterminantFamilyAnalysis`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily

open ImplicitAtlas.Full.EL

theorem determinantFamilyAnalysis : DeterminantFamilyAnalysis := by
  have hchart := Chart.chartAnalysis Correction.correctionAnalysis
  obtain ⟨h, hl⟩ := Transport.transportAnalysis hchart Compact.compactAnalysis
  exact ⟨Correction.intervalAnalysis, Correction.correctionAnalysis, hchart,
    h, Compact.compactAnalysis, hl⟩

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily

end
