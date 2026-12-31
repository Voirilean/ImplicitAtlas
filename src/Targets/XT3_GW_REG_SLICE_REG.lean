import ImplicitAtlas.Specs.Full.GW.SliceComparisonStages
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Reg.Basic

theorem verify_XT3_GW_REG_SLICE_REG :
    ImplicitAtlas.Full.GW.SliceComparisonStages.SliceRegular :=
  @ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Reg.Basic.proved
