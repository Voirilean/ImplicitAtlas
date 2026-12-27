import ImplicitAtlas.Specs.Full.VA.VirtualFunctional
import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Comparison

open ImplicitAtlas.Full ImplicitAtlas.Full.VA

theorem verify_XT3_UNIVERSAL_FUNCTIONAL_ENLARGE_COMPARE :
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (ι : Type) [DecidableEq ι]
      [Fintype ι] (d : ℤ) (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)
      (O : GA.OrientationSystem X R), EnlargementComparisonStatement A R h O :=
  ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.enlargementComparison
