import ImplicitAtlas.Specs.Full.GW.TameGeometry
import ImplicitAtlas.Impl.Full.GW.FirstChernPairing.Basic

/-- Pardon (9.2.4)、Def. 10.2.3(ii) · 第一陈类在整系数 H₂ 上的配对唯一存在且与 J 无关 -/
theorem verify_GW_FIRST_CHERN :
    ∀ {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
      [ChartedSpace E X] (M : ImplicitAtlas.Full.GW.ClosedSymplectic E X),
      ImplicitAtlas.Full.GW.FirstChernStatement M :=
  @ImplicitAtlas.Impl.Full.GW.FirstChernPairing.Basic.proved
