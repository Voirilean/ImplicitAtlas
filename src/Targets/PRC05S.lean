import ImplicitAtlas.Impl.Full.DM.UniversalProjection.Surjectivity

open ImplicitAtlas.Full.DM

theorem verify_PRC05S (g n : ℕ) (hg : stableRange g n) (z : UniversalCurve (markedRelation g n)) :
    ∃ (A : StableMarked g (n+1)) (s : Stabilization (n := n) (r := 1) A.val),
      Quotient.mk (UniversalCurve.setoid (markedRelation g n)) (lastImage A s) = Quotient.mk (UniversalCurve.setoid (markedRelation g n)) z :=
  ImplicitAtlas.Full.DM.Impl.UniversalProjection.pointedImageSurjective g n hg z
