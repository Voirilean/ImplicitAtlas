import ImplicitAtlas.Specs.Full.EL.FloerPathIndependenceSplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.SmoothReduction.Basic

open ImplicitAtlas.Full.EL

theorem verify_XT3_FA2_HOFER_LOCAL_FH93_LOOP_SMOOTH :
    ∀ (h : FamilyDet.PathLifting) (T : FloerTarget) (p q : FloerEnd T) (k : ℕ) (δ : ℝ)
    (m : FloerModelledDatum T p q k δ) (t : FloerTransport m m),
    ∃ (δ₀ : ℝ) (m₀ : FloerModelledDatum T p q k δ₀),
      FloerMapSmoothEndConstant m₀.stage.map ∧
      ∃ (t₀ : FloerTransport m₀ m₀) (e : m.orientation ≃ₗ[ℤ] m₀.orientation),
        t.orientation h = e.trans ((t₀.orientation h).trans e.symm) :=
  ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.SmoothReduction.proved
