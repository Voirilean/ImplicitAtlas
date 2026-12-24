import ImplicitAtlas.Impl.Full.DM.UniversalProjection.Comparison

open ImplicitAtlas.Full.DM

theorem verify_PRC05W_COMPARE (H : SingleForgetReduction) (g n : ℕ) (hg : stableRange g n) (A B : StableMarked g (n+1))
    (s : Stabilization (n := n) (r := 1) A.val)
    (t : Stabilization (n := n) (r := 1) B.val)
    (h : DMcoarsePoint _ A = DMcoarsePoint _ B) :
    Quotient.mk (UniversalCurve.setoid (markedRelation g n)) (lastImage A s) =
      Quotient.mk (UniversalCurve.setoid (markedRelation g n)) (lastImage B t) :=
  ImplicitAtlas.Full.DM.Impl.UniversalProjection.pointedCongr_of_reduction H g n hg A B s t h
