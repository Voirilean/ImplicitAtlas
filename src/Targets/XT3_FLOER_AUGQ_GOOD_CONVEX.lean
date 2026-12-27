import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugQiso.AugEnlarge.GoodConvex

noncomputable section

open CategoryTheory
open ImplicitAtlas.Full

theorem verify_XT3_FLOER_AUGQ_GOOD_CONVEX :
  (∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
      {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
      (A : ImplicitAtlas.Full.GA.Atlas X ι d) {x : X} {I J K : Finset ι},
      I ⊆ J → J ⊆ K →
      ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Good A x I →
      ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Good A x K →
      ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Good A x J) :=
  @ImplicitAtlas.Full.FA.AugmentedCoherence.AugQiso.GoodConvex.good_convex

end
