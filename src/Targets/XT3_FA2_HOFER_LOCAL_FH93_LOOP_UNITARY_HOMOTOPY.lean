import ImplicitAtlas.Specs.Full.XP.HoferLocalUnitaryReplacement
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Homotopy.Basic

open ImplicitAtlas.Full.EL

theorem verify_XT3_FA2_HOFER_LOCAL_FH93_LOOP_UNITARY_HOMOTOPY :
    (∀ h : FamilyDet.PathLifting, FloerSameStageTransportEq h) → ∀ h : FamilyDet.PathLifting, FloerStageLoopHomotopyInvariance h :=
  ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Homotopy.proved
