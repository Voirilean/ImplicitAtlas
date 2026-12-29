import ImplicitAtlas.Specs.Full.FA.AugBoundaryInputs
import ImplicitAtlas.Impl.Full.FA.AugBoundaryFace.Main
import ImplicitAtlas.Impl.Full.FA.AugBoundaryStratum.Main
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Value.Main

theorem verify_XT3_FLOER_AUG_BDRY_FACE :
    ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass.FaceResidueStatement :=
  ImplicitAtlas.Full.FA.AugBoundaryFace.proved
