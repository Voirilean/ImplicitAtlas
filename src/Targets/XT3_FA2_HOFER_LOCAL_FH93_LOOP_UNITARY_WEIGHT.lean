import ImplicitAtlas.Specs.Full.XP.HoferLocalUnitaryReplacement
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.WeightLower.Basic

open ImplicitAtlas.Full.EL

theorem verify_XT3_FA2_HOFER_LOCAL_FH93_LOOP_UNITARY_WEIGHT :
    (∀ h : FamilyDet.PathLifting, FloerSameStageTransportEq h) → ∀ h : FamilyDet.PathLifting, FloerWeightLowerLoopEq h :=
  ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.WeightLower.proved
