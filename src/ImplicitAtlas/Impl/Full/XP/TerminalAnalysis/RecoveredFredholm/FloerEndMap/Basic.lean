import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Frame.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Topology.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Coordinate.Basic

/-!
Pardon, arXiv:1309.2370, C.1.6, C.4.1 and C.13.4: periodic frames and spectral weights of the
ends, and the tube, topology and coordinate statements for weighted Floer cylinders.
-/

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap

open ImplicitAtlas.Full.EL

/-- Tube coordinates, the operator data topology and the finite jet test in coordinates. -/
theorem floerMapAnalysis : FloerMapAnalysis :=
  ⟨floerTubeAnalysis, floerTopologyAnalysis, floerCoordinateAnalysis⟩

/-- Pardon C.13.4: the end analysis together with the map analysis. -/
theorem floerEndMapAnalysis : FloerEndAnalysis ∧ FloerMapAnalysis :=
  ⟨floerEndAnalysis, floerMapAnalysis⟩

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
