import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Triv.GlueSmooth

/-!
# Entry Point for `XT3_GW_REG_SMOOTH_ORIENT_CHART_BANACH_SOL_CORE_TRIV`

Proves `SmoothBanachCoreTriv` by assembling `SmoothFibreTriv setup` from `build_smoothFibreTriv`.
-/

noncomputable section
open ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.GW.SmoothOrient
open ImplicitAtlas.Full.GW.SmoothOrient.BanachCoreStages
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Triv

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Triv.Main

theorem proved : SmoothBanachCoreTriv := by
  unfold SmoothBanachCoreTriv Statement SmoothBanachCoreTrivAt AtRegular
  dsimp only
  intros
  rename_i setup
  exact build_smoothFibreTriv setup

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Triv.Main
