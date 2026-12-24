import ImplicitAtlas.Impl.Full.DM.UniversalProjection.Comparison
import ImplicitAtlas.Impl.Full.DM.UniversalProjection.Reduction

/-! Pardon Def. 9.1.1: the pointed image of the forgotten marking in the stabilized curve does not
depend on the representative of the isomorphism class nor on the chosen stabilization. -/

noncomputable section
namespace ImplicitAtlas.Full.DM.Impl.UniversalProjection

/-- Isomorphic `(n+1)`-marked stable curves, with any stabilizations after forgetting the last
marking, give the same point of the universal curve modulo isomorphism. -/
theorem pointedImageCongr (g n : ℕ) (hg : stableRange g n) (A B : StableMarked g (n+1))
    (s : Stabilization (n := n) (r := 1) A.val) (t : Stabilization (n := n) (r := 1) B.val)
    (h : DMcoarsePoint _ A = DMcoarsePoint _ B) :
    Quotient.mk (UniversalCurve.setoid (markedRelation g n)) (lastImage A s) =
      Quotient.mk (UniversalCurve.setoid (markedRelation g n)) (lastImage B t) :=
  pointedCongr_of_reduction singleForgetReduction g n hg A B s t h

end ImplicitAtlas.Full.DM.Impl.UniversalProjection
