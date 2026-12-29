import ImplicitAtlas.Impl.Full.FA.AugBoundaryFace.Top
import ImplicitAtlas.Impl.Full.FA.AugBoundaryStratum.Main
import ImplicitAtlas.Specs.Full.FA.AugBoundaryInputs

-- Check the exact result type of the reduction and list its kernel dependencies.
example (cv : ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValue.CornerValueStatement) :
    ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass.FaceResidueStatement :=
  ImplicitAtlas.Full.FA.AugBoundaryFace.from_corner cv

#print axioms ImplicitAtlas.Full.FA.AugBoundaryFace.from_corner
