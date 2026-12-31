import ImplicitAtlas.Specs.Full.GW.AtlasFamilyFibresResidual
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Disks.Basic

theorem verify_XT3_GW_REG_FAMILY_FIBRES_RESIDUAL_DISKS :
    ImplicitAtlas.Full.GW.AtlasFamilyFibresResidual.Disks :=
  @ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Disks.Basic.proved
