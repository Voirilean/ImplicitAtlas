import Mathlib
import ImplicitAtlas.Specs.Full.XP.ProjectStatement
import ImplicitAtlas.Specs.Full.GA.VirtualOrientation
import ImplicitAtlas.Specs.SectionCompatibility
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.LabelsGeometry.Basic

theorem verify_pratlas_lab :
    ImplicitAtlas.Full.GA.LabelsGeometry
    := ImplicitAtlas.Impl.Full.XP.TerminalAtlas.LabelsGeometry.labelsGeometry
