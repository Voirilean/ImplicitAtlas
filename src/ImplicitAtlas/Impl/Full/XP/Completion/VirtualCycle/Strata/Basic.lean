import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Strata.Restriction

/-!
# Cell-like strata and restrictions (Pardon Def. 6.1.1–6.1.2, 6.1.6, Lemma 6.1.5)

Conjunct 10 of `ImplicitAtlas.Full.VA.VirtualCycle`.

* `Manifold`: charts of topological manifolds with boundary.
* `CellLike`: restrictions of cell-like stratifications and Lemma 6.1.5.
* `Orientation`: pull-back of orientation sheaves and preservation of local sections.
* `Restriction`: restriction of a stratified atlas to the boundary and to a closed stratum.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal
  CategoryTheory

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Strata

/-- Cell-like strata, Lemma 6.1.5, and the two restriction constructions of Def. 6.1.6. -/
theorem proved :
    (∀ {M S : Type} [TopologicalSpace M] [PartialOrder S] (σ : Stratification M S) (n : ℤ),
    CellLikeBoundaryStatement σ n ∧ CellLikeLocalPropertiesStatement (σ := σ) (n := n) ∧
    ∀ s : S, CellLikeRestrictClosedStatement σ n s) ∧
    ∀ {X S : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PartialOrder S] [Fintype S]
    {ι : Type} [DecidableEq ι] {d : ℤ} (SA : StratifiedAtlas X S ι d),
    StratifiedAtlas.BoundaryStratifiedRestrictionStatement (SA := SA) ∧
    ∀ s : S, StratifiedAtlas.ClosedStratumRestrictionStatement (SA := SA) s :=
  ⟨fun σ n => cellLike_all σ n,
    fun SA => ⟨boundary_restriction SA, fun s => closed_restriction SA s⟩⟩

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Strata

end
