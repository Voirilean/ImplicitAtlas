import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Operator.Chart.Realizes

/-!
# Assembly of `ChartStatement` for `modelWeightedAtlasData`

Proves `ChartStatement` for `modelWeightedAtlasData` by returning `modelOp` on every chart
`a : ModelChart g p` for every `p ∈ g.D.Ω`.
-/

noncomputable section
open Set Topology Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model.OperatorParts
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.Basic
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Operator.Chart

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Operator.Chart.Basic

/-- Target theorem: smooth elliptic chart operators realising the linearised residual exist on
`modelWeightedAtlasData hg hp` for all parameters `p` near `0`. -/
theorem proved :
    ChartStatement (fun _ _ hg _ hp => modelWeightedAtlasData hg hp) := by
  intro I _ g hg
  rcases hg.1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hΩ_open, h0_mem, _⟩
  filter_upwards [hΩ_open.mem_nhds h0_mem] with p _ hp pts hx _
  exact ⟨modelOp hg hp g.D.S.center.param pts hx,
    fun a => modelOp_smoothEllipticOn hg hp g.D.S.center.param pts hx a,
    modelOp_realizes hg hp g.D.S.center.param pts hx⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Operator.Chart.Basic
