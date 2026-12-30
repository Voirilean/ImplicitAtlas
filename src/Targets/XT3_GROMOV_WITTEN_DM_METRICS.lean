import ImplicitAtlas.Specs.Full.GW.GromovWitten
import ImplicitAtlas.Impl.Full.GW.DMMetrics.Basic

open ImplicitAtlas.Full ImplicitAtlas.Full.GW

/-- Pardon Def. 9.1.1、(B.1.3) · 与 DM 拓扑相容的度量和全纯曲线图册（存在性） -/
theorem verify_XT3_GROMOV_WITTEN_DM_METRICS :
    ∃ D : DM.CurveMetrics,
      (∃ A : DM.CurveCharts, ∀ g k (h : DM.stableRange g k),
        (∀ x, CurvePatchHolomorphic (A g k h x)) ∧
        DM.atlasComparison D (A g k h) ∧
        DM.lastSectionComparison D g k ∧
        DM.rigidCurveComparison D g k) ∧
      ContinuousFibres D :=
  @ImplicitAtlas.Impl.Full.GW.DMMetrics.Basic.proved
