import ImplicitAtlas.Specs.Full.GW.AtlasFamilyLinearNeckV2
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Neck.BandSupp.Basic

theorem verify_XT3_GW_REG_FAMILY_RESIDUAL_LIN_NECK_BAND_SUPP :
    ImplicitAtlas.Full.GW.AtlasFamilyLinearNeckV2.FiniteNeckBandSupport :=
  @ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Neck.BandSupp.Basic.proved
