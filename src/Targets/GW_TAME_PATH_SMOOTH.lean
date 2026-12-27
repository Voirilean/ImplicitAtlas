import ImplicitAtlas.Impl.Full.GW.TamePath.Smooth

theorem verify_GW_TAME_PATH_SMOOTH :
    ∀ {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
      [ChartedSpace E X] (M : ImplicitAtlas.Full.GW.ClosedSymplectic E X),
      ImplicitAtlas.Full.GW.TamePathStatement (M := M) :=
  ImplicitAtlas.Impl.Full.GW.TamePath.Smooth.proved
