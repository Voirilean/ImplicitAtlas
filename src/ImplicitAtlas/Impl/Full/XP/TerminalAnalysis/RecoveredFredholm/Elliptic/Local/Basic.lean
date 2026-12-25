import ImplicitAtlas.Impl.Full.EL.EllipticLocal.Reduction
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Estimate.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Defect.Basic

/-!
# Local elliptic analysis on a chart

Assembly of interior regularity, the interior estimate and the two defect statements; removability
of a point singularity follows from them (Pardon, arXiv:1309.2370, Lemma B.5.2).
-/

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local

/-- The local elliptic analysis bundle of Pardon B.5.2. -/
theorem localEllipticAnalysis : ImplicitAtlas.Full.EL.LocalEllipticAnalysis :=
  ImplicitAtlas.Full.EL.localEllipticAnalysis_of_estimates chartInteriorRegularity
    chartInteriorEstimate chartDefectEstimate chartDefectVanishing

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local
