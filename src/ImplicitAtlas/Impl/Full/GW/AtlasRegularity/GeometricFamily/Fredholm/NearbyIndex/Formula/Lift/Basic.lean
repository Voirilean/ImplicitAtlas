import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Lift.GlobalSobolev

/-!
# Entry Point for `XT3_GW_REG_FAMILY_FREDHOLM_INDEX_FORMULA_LIFT`

Instantiates `GlobalSobolev.proved_of_smooth` with `BundleData.e_smooth` to prove
`ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.FormulaParts.EllipticLift`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Lift.Basic

theorem proved :
    ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.FormulaParts.EllipticLift :=
  ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Lift.proved_of_smooth
    (fun B => B.e_smooth)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Lift.Basic
end
