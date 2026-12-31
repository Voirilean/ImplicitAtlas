import ImplicitAtlas.Specs.Full.GW.SliceComparisonStages
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Stab.Basic

theorem verify_XT3_GW_REG_SLICE_STAB :
    ImplicitAtlas.Full.GW.SliceComparisonStages.StabilizerExists :=
  @ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Stab.Basic.proved
