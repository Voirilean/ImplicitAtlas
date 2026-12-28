import ImplicitAtlas.Specs.Full.FA.AugCornerTransport
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.TransportInst.Main

open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerTransport

theorem verify_XT3_FLOER_AUG_BDRY_CORNER_TRANSPORT_INST :
    FaceComponentValueStatement →
    ExtendMapValueStatement ∧ FaceVirtualValueStatement ∧ GeomReferenceStatement :=
  ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.TransportInst.proved
