import ImplicitAtlas.Specs.Full.FA.AugBoundaryInputs
import ImplicitAtlas.Impl.Full.FA.AugBoundaryProd.Main
import ImplicitAtlas.Impl.Full.FA.AugBoundaryStratum.Main
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product.Main

theorem verify_XT3_FLOER_AUG_BDRY_PROD :
    ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass.ProdResidueStatement :=
  ImplicitAtlas.Full.FA.AugBoundaryProd.proved
