import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Operator.Core.Natural
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Operator.Core.WeakEq

/-!
# Assembly of `CoreStatement` for `modelWeightedAtlasData`

Combines `modelOperator_isNatural` (`Natural.lean`) and `core_weak_equation` (`WeakEq.lean`)
to prove `CoreStatement` for the concrete weighted model atlas `modelWeightedAtlasData`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Filter
open ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model.OperatorParts
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.Basic

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Operator.Core.Basic

open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Operator.Core

/-- Target theorem: any smooth elliptic chart operator family realizing the linearized residual on
`modelWeightedAtlasData` is natural on the punctured core and satisfies the core weak equations. -/
theorem proved :
    CoreStatement (fun _ _ hg _ hp => modelWeightedAtlasData hg hp) := by
  intro I _ g w hg hw
  filter_upwards [hw.2.2.2.2.2] with p hp_good hp hlin hx op hop hreal
  exact ⟨modelOperator_isNatural hg hp hreal,
    fun ξ a => core_weak_equation hg hp hp_good.1 hlin hx hop hreal ξ a⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Operator.Core.Basic
