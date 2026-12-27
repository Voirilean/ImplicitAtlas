import ImplicitAtlas.Specs.Full.GW.GromovAnalysis
import ImplicitAtlas.Impl.Full.GW.GromovLocal.Basic

open ImplicitAtlas.Full ImplicitAtlas.Full.GW

theorem verify_XT3_GROMOV_WITTEN_COMPACT_LOCAL :
    ∀ {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
      [ChartedSpace E X] (M : ClosedSymplectic E X) (J : TameJ M), LocalFacts J :=
  @ImplicitAtlas.Impl.Full.GW.GromovLocal.Basic.proved
