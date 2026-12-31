import ImplicitAtlas.Specs.Full.GW.AtlasFamilyResidualDiff
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Pointwise.Basic

theorem verify_XT3_GW_REG_FAMILY_RESIDUAL_DIFF_POINTWISE :
    ImplicitAtlas.Full.GW.AtlasFamilyResidualDiff.UniformPointwiseDiff :=
  @ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Pointwise.Basic.proved
