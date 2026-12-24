import Mathlib
import ImplicitAtlas.Specs.Full.XP.ProjectStatement
import ImplicitAtlas.Specs.Full.GA.VirtualOrientation
import ImplicitAtlas.Specs.SectionCompatibility
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.FootprintGeometry.Basic

theorem verify_pratlas_fp :
    ImplicitAtlas.Full.GA.FootprintGeometry
    := ImplicitAtlas.Impl.Full.XP.TerminalAtlas.FootprintGeometry.footprintGeometry
