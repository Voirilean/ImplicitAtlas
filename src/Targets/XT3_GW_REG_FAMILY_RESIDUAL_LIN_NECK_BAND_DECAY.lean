import ImplicitAtlas.Specs.Full.GW.AtlasFamilyLinearNeckV2
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Neck.BandDecay.Basic

theorem verify_XT3_GW_REG_FAMILY_RESIDUAL_LIN_NECK_BAND_DECAY :
    ImplicitAtlas.Full.GW.AtlasFamilyLinearNeckV2.FiniteNeckBandPointwiseDecay :=
  @ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Neck.BandDecay.Basic.proved
