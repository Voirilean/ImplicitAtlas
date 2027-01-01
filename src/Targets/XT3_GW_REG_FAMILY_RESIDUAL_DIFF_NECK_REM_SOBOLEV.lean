import ImplicitAtlas.Specs.Full.GW.AtlasFamilyResidualNeckRem
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Rem.Sobolev.Basic

theorem verify_XT3_GW_REG_FAMILY_RESIDUAL_DIFF_NECK_REM_SOBOLEV :
    ImplicitAtlas.Full.GW.AtlasFamilyResidualNeckRem.UniformNeckRemSobolev :=
  @ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Neck.Rem.Sobolev.Basic.proved
