import Mathlib
import ImplicitAtlas.Specs.Full.XP.ProjectStatement
import ImplicitAtlas.Specs.Full.GA.VirtualOrientation
import ImplicitAtlas.Specs.SectionCompatibility
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.BoundaryOrientation.Basic

theorem verify_pratlas_bdo :
    ∀ (ι : Type) [DecidableEq ι] (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (d : ℤ) (A : ImplicitAtlas.Full.GA.Atlas X ι d) (R : Type) [CommRing R] (h : ImplicitAtlas.Full.GA.BoundaryRestrictionValid A),
        ImplicitAtlas.Full.GA.OrientationExists A R → ImplicitAtlas.Full.GA.BoundaryOrientationExists A R h
    := ImplicitAtlas.Impl.Full.XP.TerminalAtlas.BoundaryOrientation.boundaryOrientationExists
