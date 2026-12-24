import ImplicitAtlas.Impl.Full.DM.UniversalProjection.Injectivity

open ImplicitAtlas.Full.DM

theorem verify_PRC05I (g n : ℕ) (hg : stableRange g n) (A B : StableMarked g (n+1)) (s : Stabilization (n := n) (r := 1) A.val) (t : Stabilization (n := n) (r := 1) B.val)
    (h : Quotient.mk (UniversalCurve.setoid (markedRelation g n)) (lastImage A s) = Quotient.mk (UniversalCurve.setoid (markedRelation g n)) (lastImage B t)) :
    DMcoarsePoint _ A = DMcoarsePoint _ B :=
  ImplicitAtlas.Full.DM.Impl.UniversalProjection.pointedImageInjective g n hg A B s t h
