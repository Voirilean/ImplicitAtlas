import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugQiso.AugEnlarge.GoodRestrict

noncomputable section

open CategoryTheory
open ImplicitAtlas.Full

theorem verify_XT3_FLOER_AUGQ_GOOD_RESTRICT :
  (∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
      {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
      (A : ImplicitAtlas.Full.GA.Atlas X ι d) (S : Set ι) [Fintype ↥S]
      (g : ImplicitAtlas.Full.GA.RestrictionValid A S) (x : X) (I : Finset ↥S),
      x ∈ (A.restrict S g).regularImage I ↔
        x ∈ A.regularImage (ImplicitAtlas.Full.GA.upSet S I)) :=
  @ImplicitAtlas.Full.FA.AugmentedCoherence.AugQiso.GoodRestrict.regularImage_restrict_iff

end
