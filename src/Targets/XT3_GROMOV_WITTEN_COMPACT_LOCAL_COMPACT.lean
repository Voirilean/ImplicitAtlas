import ImplicitAtlas.Specs.Full.GW.GromovLocalFacts
import ImplicitAtlas.Impl.Full.GW.GromovLocal.Compact.Basic

open ImplicitAtlas.Full ImplicitAtlas.Full.GW

theorem verify_XT3_GROMOV_WITTEN_COMPACT_LOCAL_COMPACT :
    ∀ {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
      [ChartedSpace E X] (M : ClosedSymplectic E X) (J : TameJ M), GromovInteriorFacts J → GromovBoundedCompactness J :=
  @ImplicitAtlas.Impl.Full.GW.GromovLocal.Compact.Basic.proved
