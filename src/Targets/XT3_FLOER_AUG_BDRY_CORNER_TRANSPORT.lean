import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Transport.Defs
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Transport.Main

open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerTransport

theorem verify_XT3_FLOER_AUG_BDRY_CORNER_TRANSPORT :
    FaceComponentValueStatement ∧
      ExtendMapValueStatement ∧
      FaceVirtualValueStatement ∧
      GeomReferenceStatement :=
  ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Transport.proved
