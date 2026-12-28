import ImplicitAtlas.Specs.Full.EL.FloerPathIndependenceSplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Basic

open ImplicitAtlas.Full.EL

theorem verify_XT3_FA2_HOFER_LOCAL_FH93_LOOP_UNITARY :
    ∀ (h : FamilyDet.PathLifting) (T : FloerTarget) (p q : FloerEnd T) (k : ℕ) (δ : ℝ)
    (m : FloerModelledDatum T p q k δ),
    FloerMapSmoothEndConstant m.stage.map →
    ∀ (t : FloerTransport m m),
      ∃ (L : FloerUnitaryLoop m), t.orientation h = L.toTransport.orientation h :=
  ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.proved
