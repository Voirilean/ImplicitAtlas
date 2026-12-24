import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.ComparisonModel

open ImplicitAtlas.Full.GA

theorem verify_PRATLAS_ORI_CMP_MODEL :
    ∀ (ι : Type) [DecidableEq ι] (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
      (d : ℤ) (A : Atlas X ι d) (R : Type) [CommRing R],
      NormalComparisonIndependent A R ∧ NormalComparisonEquivariant A R ∧
        NormalComparisonId A R :=
  ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.comparisonModelFacts
