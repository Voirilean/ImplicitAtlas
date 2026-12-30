import ImplicitAtlas.Specs.Full.EL.FredholmDeterminant
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionBanach.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionAtlas.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionPoint.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionMoving.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.IntegralOrientation.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Coordinate.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Topology.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Norm.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.SectionExp.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerDerivative.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferAlgebra.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Basic

/-!
# Assembly of `ImplicitAtlas.Full.EL.FredholmAnalysis`

This module assembles the 18-way conjunction `ImplicitAtlas.Full.EL.FredholmAnalysis`
(Pardon, arXiv:1309.2370v6, Sections B.1, B.4–B.5, C.1, C.4–C.5, B.13, C.11, C.13.2–5,
together with [LM85] and [FH93]) from the completed analytic subpackages in
`RecoveredFredholm` and `Completion.FredholmAnalysis`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis

open ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis

/-- Assembly of the six-way Sobolev legality conjunction `SobolevLegalityAnalysis`
(Pardon B.1.5–8, B.4–5, C.1.6, C.1.8–9, C.3). -/
theorem sobolevLegality : SobolevLegalityAnalysis :=
  ⟨RecoveredFredholm.LocalChart.localChartAnalysis,
    RecoveredFredholm.SectionBanach.sectionBanachAnalysis,
    RecoveredFredholm.SectionAtlas.sectionAtlasAnalysis,
    RecoveredFredholm.SectionPoint.sectionPointAnalysis,
    SectionExp.proved,
    RecoveredFredholm.SectionMoving.sectionMovingAnalysis⟩

/-- Assembly of the nine-way elliptic Fredholm conjunction `EllipticFredholmAnalysis`
(Pardon B.5.2, C.4–C.5, [LM85]). -/
theorem ellipticFredholm : EllipticFredholmAnalysis := by
  obtain ⟨hComp, hPert, hExt, hRestr⟩ := CompactFredholm.proved
  obtain ⟨hCyl, hWeight, hLinPert, hCmp⟩ := Rows.proved
  exact ⟨RecoveredFredholm.Elliptic.Local.localEllipticAnalysis,
    hComp, hCyl, hWeight, hLinPert, hPert, hExt, hRestr, hCmp⟩

/-- Assembly of the seven-way Floer section model conjunction `FloerSectionAnalysis`
(Pardon B.4–B.5, C.1.6, C.4). -/
theorem floerSection : FloerSectionAnalysis := by
  obtain ⟨hChoice, hTrans⟩ := RecoveredFredholm.FloerConnectionSection.Norm.floerNormTransition
  obtain ⟨hSrc, hTgt, hSrcCmp, hTgtCmp⟩ := FloerModels.proved
  exact ⟨hChoice, hSrc, hTgt, hSrcCmp, hTgtCmp, hTrans, FloerBridge.proved⟩

/-- Assembly of the six-way Floer–Hofer orientation and kernel gluing conjunction
`FloerHoferAnalysis` (Pardon C.13.2, (C.13.5), (C.13.21)–(C.13.24), [FH93]). -/
theorem floerHofer : FloerHoferAnalysis := by
  obtain ⟨hLoc, hCoh⟩ := HoferLocal.proved
  obtain ⟨hFrame, hCrit⟩ := HoferAlgebra.proved
  obtain ⟨hGlue, hSys⟩ := HoferGluing.proved
  exact ⟨hLoc, hCoh, hFrame, hGlue, hSys, hCrit⟩

/-- **Main theorem**: the complete 18-way Fredholm analysis conjunction
`ImplicitAtlas.Full.EL.FredholmAnalysis`. -/
theorem proved : ImplicitAtlas.Full.EL.FredholmAnalysis :=
  ⟨sobolevLegality,
    RecoveredFredholm.Asymptotic.asymptoticAnalysis,
    ellipticFredholm,
    RecoveredFredholm.Stabilization.stabilizationAnalysis,
    RecoveredFredholm.IntegralOrientation.integralOrientationAnalysis,
    RecoveredFredholm.DeterminantFamily.determinantFamilyAnalysis,
    FloerLinearization.proved,
    FloerDerivative.proved,
    floerSection,
    RecoveredFredholm.FloerEndMap.floerEndMapAnalysis.1,
    RecoveredFredholm.FloerConnectionSection.Connection.floerConnectionAnalysis,
    RecoveredFredholm.FloerEndMap.floerCoordinateAnalysis,
    RecoveredFredholm.FloerEndMap.floerMapAnalysis,
    floerRelativeAnalysis,
    FloerThickening.proved,
    RecoveredFredholm.FloerEndMap.floerTopologyAnalysis,
    RecoveredFredholm.FloerEndMap.floerTubeAnalysis,
    floerHofer⟩

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis

end
