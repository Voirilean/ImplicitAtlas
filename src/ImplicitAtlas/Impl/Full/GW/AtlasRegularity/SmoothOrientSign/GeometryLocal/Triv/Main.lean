import ImplicitAtlas.Specs.Full.GW.SmoothOrientGeometryLocalStages
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientSign.GeometryLocal.Triv.ThreeMarkLift

/-!
# XT3_GW_REG_SMOOTH_ORIENT_SIGN_GEOMETRY_LOCAL_TRIV Main Entrypoint

Exports `proved : ThreeMarkTrivStage` by applying `exists_threeMarkChartFamily`
at every witness chart `e` and smooth regular point `x` satisfying `SmoothAt e x`.
-/

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientSign.GeometryLocal.Triv.Main

open ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.GW.SmoothOrient
open ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame.GeometryLocalStages
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientSign.GeometryLocal.Triv

theorem proved : ThreeMarkTrivStage := by
  dsimp only [ThreeMarkTrivStage, Statement, AtRegular]
  intros
  exact exists_threeMarkChartFamily _ _ ‹_›

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientSign.GeometryLocal.Triv.Main
