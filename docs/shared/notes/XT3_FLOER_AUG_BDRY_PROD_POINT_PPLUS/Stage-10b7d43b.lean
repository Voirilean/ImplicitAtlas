import ImplicitAtlas.Impl.Full.FA.AugBoundaryProd.PointPPlus

open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValue
open ImplicitAtlas.Full.FA.AugBoundaryProd

theorem positive_check (h : CornerValueStatement) : ProdPointPositiveStatement :=
  Positive.from_corner h

#print axioms positive_check
#print axioms ImplicitAtlas.Full.FA.AugBoundaryProd.Positive.from_corner
