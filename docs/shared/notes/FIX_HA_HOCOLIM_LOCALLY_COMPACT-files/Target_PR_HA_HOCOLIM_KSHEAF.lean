import ImplicitAtlas.Specs.Full.XP.ProjectStatement
import ImplicitAtlas.Specs.Full.HA.IntervalTotalization
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.DiagramGluing.KSheaf.Proof

open CategoryTheory
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.DR

namespace ImplicitAtlas.Full.XP

theorem verify_PR_HA_HOCOLIM_KSHEAF :
    ∀ (R : Type) [CommRing R] (X S : Type) [TopologicalSpace X] [PartialOrder S] [Fintype S]
      [T2Space X] [LocallyCompactSpace X] (F : KDiagram R X S),
      homKDiagram F → homK (totalKDiagram F) :=
  diagram_homotopy_ksheaf_proved

end ImplicitAtlas.Full.XP
