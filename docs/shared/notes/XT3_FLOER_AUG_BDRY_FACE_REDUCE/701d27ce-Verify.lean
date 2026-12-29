import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Defs
import ImplicitAtlas.Impl.Full.FA.AugBoundaryFace.Reduction.Main

example :
    ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValue.CornerValueStatement →
      ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass.FaceResidueStatement :=
  ImplicitAtlas.Full.FA.AugBoundaryFace.from_corner

#check ImplicitAtlas.Full.FA.AugBoundaryFace.from_corner
#print axioms ImplicitAtlas.Full.FA.AugBoundaryFace.from_corner
