import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Defs
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Point.Main

theorem verify_XT3_FLOER_AUG_BDRY_CORNER_POINT :
    ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValue.RelValueUniqueStatement ∧
      ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValue.ExtendMapPointInjectiveStatement :=
  ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Point.proved
