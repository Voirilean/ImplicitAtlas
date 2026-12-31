import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange.LinearizedEstimate

/-!
Closed range of the linearized vertical operator `fderiv ℝ f.F f.center` at the center of every
local chart `f : Chart M`, assembled from `Rellich.sourceCompactness`,
`LinearizedEstimate.linearizedEstimate`, and `PeetreRange.closedRange_of_estimate_and_compactness`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange.Basic

open ImplicitAtlas.Full.GW.AtlasRegularityChangeDown

/-- Target theorem for `XT3_GW_REG_CHANGE_DOWN_CLOSED`. -/
theorem proved : ClosedRange :=
  closedRange_of_estimate_and_compactness sourceCompactness linearizedEstimate

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange.Basic
