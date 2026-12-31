import ImplicitAtlas.Specs.Full.GW.AtlasFamilyFibresPieces
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Target.Assemble.Basic

theorem verify_XT3_GW_REG_FAMILY_FIBRES_SPACES_TARGET_ASSEMBLE :
    ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces.Pieces →
    ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces.Cover →
    ImplicitAtlas.Full.GW.AtlasFamilyFibresSpaces.TargetSpacesExist :=
  @ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Target.Assemble.Basic.proved
