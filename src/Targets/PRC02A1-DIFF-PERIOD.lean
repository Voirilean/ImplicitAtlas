import ImplicitAtlas.Impl.Full.DM.PeriodDual.Basic

noncomputable section
open ImplicitAtlas.Full.DM.Impl.RiemannPeriods VFC

theorem verify_PRC02A1_DIFF_PERIOD (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace ℂ M] (f : (CQ M).homology 1 →ₗ[ℚ] ℝ) :
    ∃ K : Cocycle M, ∀ c : (CQ M).cycles 1,
      period K ((CQ M).iCycles 1 c) = f ((CQ M).homologyπ 1 c) :=
  ImplicitAtlas.Full.DM.Impl.PeriodDual.exists_cocycle_period M f

end
