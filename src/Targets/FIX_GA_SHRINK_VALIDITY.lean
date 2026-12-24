import ImplicitAtlas.Impl.Full.GA.VirtualOrientation.ShrinkingCorrection

open ImplicitAtlas.Full.GA

theorem verify_shrink_validity_correction :
    ∀ {ι : Type} [DecidableEq ι] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
      {d : ℤ} (A : Atlas X ι d) (Sh : Shrinking A),
      (ShrinkValid Sh ↔ ShrinkAdmissible Sh) :=
    fun A Sh => ShrinkingCorrection.valid_iff A Sh
