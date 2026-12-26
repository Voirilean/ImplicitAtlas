import ImplicitAtlas.Specs.Full.VA.VirtualCycleStatement
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Total.EnlargementFundamental.Basic

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal CategoryTheory

theorem verify_XT3VCT_ENLFUND :
    ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {ι : Type} [DecidableEq ι]
    [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R),
    ∀ (S : Set ι) [Fintype ↥S], GA.RestrictionValid A S →
      EnlargementFundamentalStatement R A.lab S :=
  ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Total.EnlargementFundamental.proved
