import ImplicitAtlas.Specs.Full.VA.OrientedComparison
import ImplicitAtlas.Impl.Full.VA.AbsoluteIdentification.Basic

open ImplicitAtlas.Full

theorem verify_XT3_VIRTUAL_CYCLE_COMPARE_ABS :
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (ι : Type) [DecidableEq ι]
      [Fintype ι] (d : ℤ) (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)
      (O : GA.OrientationSystem X R), GA.LocallyOrientable A →
      ∀ (u : GA.NormalProductLaws A R) (e : GA.OrientationIdentification A R O),
      GA.CompatibleIdentification A R O e →
        VA.AbsoluteGluingStatement A R h O u e ∧
        ∃! j, VA.IsAbsoluteOrientationIdentification A R h O u e j :=
  ImplicitAtlas.Impl.Full.VA.AbsoluteIdentification.proved
