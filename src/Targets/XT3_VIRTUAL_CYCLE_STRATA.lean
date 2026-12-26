import ImplicitAtlas.Specs.Full.VA.VirtualCycleStatement
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Strata.Basic

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal CategoryTheory

theorem verify_XT3_VIRTUAL_CYCLE_STRATA :
    (∀ {M S : Type} [TopologicalSpace M] [PartialOrder S] (σ : Stratification M S) (n : ℤ),
    CellLikeBoundaryStatement σ n ∧ CellLikeLocalPropertiesStatement (σ := σ) (n := n) ∧
    ∀ s : S, CellLikeRestrictClosedStatement σ n s) ∧
    ∀ {X S : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PartialOrder S] [Fintype S]
    {ι : Type} [DecidableEq ι] {d : ℤ} (SA : StratifiedAtlas X S ι d),
    StratifiedAtlas.BoundaryStratifiedRestrictionStatement (SA := SA) ∧
    ∀ s : S, StratifiedAtlas.ClosedStratumRestrictionStatement (SA := SA) s :=
  ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Strata.proved
