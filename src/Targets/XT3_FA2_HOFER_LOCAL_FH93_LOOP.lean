import ImplicitAtlas.Specs.Full.EL.FloerPathIndependenceSplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.Basic

open ImplicitAtlas.Full.EL

theorem verify_XT3_FA2_HOFER_LOCAL_FH93_LOOP :
    ∀ h : FamilyDet.PathLifting, FloerLoopReducesToUnitary h :=
  ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.proved
