import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Defs
import ImplicitAtlas.Impl.Full.FA.AugBoundaryFace.Reduction.Main

theorem verify_XT3_FLOER_AUG_BDRY_FACE_REDUCE :
    ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValue.CornerValueStatement →
      ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass.FaceResidueStatement :=
  ImplicitAtlas.Full.FA.AugBoundaryFace.from_corner
