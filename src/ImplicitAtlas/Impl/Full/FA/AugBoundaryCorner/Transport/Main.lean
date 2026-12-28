import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Transport.Defs
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.TransportGeneral.Main
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.TransportInst.Main

open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerTransport

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Transport

theorem proved :
    FaceComponentValueStatement ∧ ExtendMapValueStatement ∧
      FaceVirtualValueStatement ∧ GeomReferenceStatement :=
  ⟨ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.TransportGeneral.proved,
    ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.TransportInst.proved
      ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.TransportGeneral.proved⟩

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Transport
