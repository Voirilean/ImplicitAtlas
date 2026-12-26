import ImplicitAtlas.Specs.Full.VA.VirtualCycleStatement
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Total.EnlargementPush.Basic

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal CategoryTheory

theorem verify_XT3VCT_ENLPUSH :
    ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {ι : Type} [DecidableEq ι]
    [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R),
    ∀ (S : Set ι) [Fintype ↥S] (g : GA.RestrictionValid A S)
      (u : GA.UnitsAt (A.restrict S g).lab R), EnlargementPushStatement A R S g h u :=
  ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Total.EnlargementPush.proved
