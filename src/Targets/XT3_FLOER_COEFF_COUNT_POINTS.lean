import ImplicitAtlas.Specs.Full.VA.RegularPointCount
import ImplicitAtlas.Impl.Full.VA.RegularPointCount.Basic

theorem verify_XT3_FLOER_COEFF_COUNT_POINTS :
  ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : ImplicitAtlas.Full.GA.Atlas X ι d)
    (R : Type) [CommRing R] (h : ImplicitAtlas.Full.GA.UnitsAt A.lab R),
    ImplicitAtlas.Full.VA.RegularPointCountStatement A R h :=
  @ImplicitAtlas.Impl.Full.VA.RegularPointCount.proved
