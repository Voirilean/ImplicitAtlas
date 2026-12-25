import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.ComparisonComp

open ImplicitAtlas.Full.GA

theorem verify_PRATLAS_ORI_CMP_COMP :
    ∀ (ι : Type) [DecidableEq ι] (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
      (d : ℤ) (A : Atlas X ι d) (R : Type) [CommRing R],
      NormalComparisonComp A R :=
  ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.comparisonComp
