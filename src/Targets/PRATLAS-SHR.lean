import Mathlib
import ImplicitAtlas.Specs.Full.XP.ProjectStatement
import ImplicitAtlas.Specs.Full.GA.VirtualOrientation
import ImplicitAtlas.Specs.SectionCompatibility
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.Shrinking.Basic

/-- The original universal raw-shrinking validity assertion was false.
The full validity predicate is unchanged; the exact six remaining checks
characterize it. See FIX_GA_SHRINK_VALIDITY and Pardon Lemma 5.2.2. -/
theorem verify_pratlas_shr :
    ∀ (ι : Type) [DecidableEq ι] (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
      (d : ℤ) (A : ImplicitAtlas.Full.GA.Atlas X ι d) (Sh : ImplicitAtlas.Full.GA.Shrinking A),
      ImplicitAtlas.Full.GA.ShrinkValid Sh ↔ ImplicitAtlas.Full.GA.ShrinkAdmissible Sh
    := ImplicitAtlas.Impl.Full.XP.TerminalAtlas.Shrinking.shrinkValid
