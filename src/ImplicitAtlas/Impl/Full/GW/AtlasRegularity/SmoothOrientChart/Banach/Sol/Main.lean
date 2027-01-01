import ImplicitAtlas.Specs.Full.GW.SmoothOrientBanachSolStages
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Main
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Fred.Main
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Readout.Main

/-!
# XT3_GW_REG_SMOOTH_ORIENT_CHART_BANACH_SOL 归约证明

由三张平铺子卡：
1. `SmoothBanachCoreExists`（`CORE`）：构造具体的 `SmoothBanachCore`；
2. `SmoothBanachFredholm`（`FRED`）：证明 `fderiv ℝ c.F 0` 满射且核有限维；
3. `SmoothBanachReadout`（`READOUT`）：组装 `BanachSlicePre`；
直接组合推出父卡目标 `BanachSlicePreExists`。
-/

noncomputable section

open ImplicitAtlas.Full.GW.SmoothOrient.BanachStages
open ImplicitAtlas.Full.GW.SmoothOrient.BanachSolStages

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Main

theorem proved : BanachSlicePreExists := by
  intro V X _ _ _ _ W atlas J β D g n hD hatlas Idx _ data hco hinc hgl c hc τ htop hT2 A
  dsimp only [ImplicitAtlas.Full.GW.SmoothOrient.AtRegular]
  intro hopen hlocm hlocE x hx
  obtain ⟨core⟩ :=
    ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Main.proved
      W atlas J β D g n hD hatlas Idx data hco hinc hgl c hc τ htop hT2 A hopen hlocm hlocE x hx
  obtain ⟨hsurj, hfin⟩ :=
    ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Fred.Main.proved
      W atlas J β D g n hD hatlas Idx data hco hinc hgl c hc τ htop hT2 A hopen hlocm hlocE x hx core
  exact
    ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Readout.Main.proved
      W atlas J β D g n hD hatlas Idx data hco hinc hgl c hc τ htop hT2 A hopen hlocm hlocE x hx core hsurj hfin

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Main
end
