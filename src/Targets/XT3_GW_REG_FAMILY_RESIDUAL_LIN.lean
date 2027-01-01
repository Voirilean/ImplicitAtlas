import ImplicitAtlas.Specs.Full.GW.AtlasFamilyResidual
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Basic

theorem verify_XT3_GW_REG_FAMILY_RESIDUAL_LIN : ImplicitAtlas.Full.GW.AtlasFamilyResidual.KernelLinearizedBound :=
  @ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Basic.proved
