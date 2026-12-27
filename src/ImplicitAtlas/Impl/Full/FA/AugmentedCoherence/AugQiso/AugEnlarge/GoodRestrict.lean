import ImplicitAtlas.Impl.Full.GA.Restriction.Subset

/-!
The regular images of a restricted atlas (Pardon, arXiv:1309.2370v6, 5.1.1 and 5.2.1): the chart
`I` of the restriction to `S` is the chart `upSet S I` of the atlas, with the same regular locus,
footprint and base homeomorphism.
-/

noncomputable section

open ImplicitAtlas.Full ImplicitAtlas.Full.GA

namespace ImplicitAtlas.Full.FA.AugmentedCoherence.AugQiso.GoodRestrict

theorem regularImage_restrict_iff {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
    (A : ImplicitAtlas.Full.GA.Atlas X ι d) (S : Set ι) [Fintype ↥S]
    (g : ImplicitAtlas.Full.GA.RestrictionValid A S) (x : X) (I : Finset ↥S) :
    x ∈ (A.restrict S g).regularImage I ↔
      x ∈ A.regularImage (ImplicitAtlas.Full.GA.upSet S I) :=
  exists_congr fun y => and_congr Iff.rfl (foot_restrict_iff A.transitions ∅ I y (A.base x))

end ImplicitAtlas.Full.FA.AugmentedCoherence.AugQiso.GoodRestrict

end
