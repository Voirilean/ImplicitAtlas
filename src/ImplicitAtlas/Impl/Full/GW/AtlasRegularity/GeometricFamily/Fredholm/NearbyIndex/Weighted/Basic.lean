import ImplicitAtlas.Specs.Full.GW.AtlasFredholmIndexParts
import ImplicitAtlas.Specs.Full.GW.AtlasFredholmWeightedParts
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Frozen.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Transfer.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Basic

noncomputable section

open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Basic

theorem proved : NearbyFredholm := by
  intro I g w hg hw
  filter_upwards
    [Frozen.Basic.proved I g w hg hw,
     Transfer.Basic.proved I g w hg hw,
     Model.Basic.proved I g w hg hw] with p hF hT hM
  exact hF (hT hM)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Basic
