import ImplicitAtlas.Impl.Full.GA.VirtualOrientation.ShrinkingCorrection

namespace ImplicitAtlas.Impl.Full.XP.TerminalAtlas.Shrinking
open ImplicitAtlas.Full.GA

theorem shrinkValid :
    ∀ (ι : Type) [DecidableEq ι] (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
      (d : ℤ) (A : ImplicitAtlas.Full.GA.Atlas X ι d) (Sh : ImplicitAtlas.Full.GA.Shrinking A),
      ShrinkValid Sh ↔ ShrinkAdmissible Sh :=
  fun _ _ _ _ _ _ _ A Sh => ShrinkingCorrection.valid_iff A Sh

end ImplicitAtlas.Impl.Full.XP.TerminalAtlas.Shrinking
