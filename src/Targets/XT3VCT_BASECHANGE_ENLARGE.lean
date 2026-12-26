import ImplicitAtlas.Specs.Full.VA.VirtualBaseChangeParts
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Total.BaseChange.Enlarge.Basic

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA CategoryTheory

theorem verify_XT3VCT_BASECHANGE_ENLARGE :
    ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {ι : Type} [DecidableEq ι]
    [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)
    (T : Type) [CommRing T] [Algebra R T]
    (S : Set ι) [Fintype ↥S] (g : GA.RestrictionValid A S)
    (u : GA.UnitsAt (A.restrict S g).lab R) (b : VirtualComparison A R h T),
    ∃ b' : VirtualComparison (A.restrict S g) R u T,
      VirtualEnlargementCompatible A R h T S g u b b' :=
  ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Total.BaseChange.Enlarge.proved
