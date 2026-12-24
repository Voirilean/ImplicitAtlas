import Mathlib
import ImplicitAtlas.Specs.Full.XP.ProjectStatement
import ImplicitAtlas.Specs.Full.GA.VirtualOrientation
import ImplicitAtlas.Specs.SectionCompatibility
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationUniqueness.Basic

theorem verify_pratlas_oriu :
    ∀ (ι : Type) [DecidableEq ι] (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (d : ℤ) (A : ImplicitAtlas.Full.GA.Atlas X ι d) (R : Type) [CommRing R], ImplicitAtlas.Full.GA.OrientationUniqueIsomorphism A R
    := ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationUniqueness.orientationUniqueIsomorphism
