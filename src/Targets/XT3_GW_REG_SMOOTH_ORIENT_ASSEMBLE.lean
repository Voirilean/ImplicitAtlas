import ImplicitAtlas.Specs.Full.GW.SmoothOrientStages
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientAssemble.Main

theorem verify_XT3_GW_REG_SMOOTH_ORIENT_ASSEMBLE :
    ImplicitAtlas.Full.GW.SmoothOrient.ChartExistence →
    ImplicitAtlas.Full.GW.SmoothOrient.ChartTransition →
    ImplicitAtlas.Full.GW.SmoothOrient.ChartSign →
    ImplicitAtlas.Full.GW.AtlasRegularityStages.SmoothOrientation :=
  @ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientAssemble.Main.proved
