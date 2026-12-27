import ImplicitAtlas.Specs.Full.GW.TameGeometry
import ImplicitAtlas.Impl.Full.GW.TamePath.Basic

/-- Pardon §9.1、Lemma 9.3.2 · 任意两个驯顺近复结构可用光滑路径相连 -/
theorem verify_GW_TAME_PATH :
    ∀ {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
      [ChartedSpace E X] (M : ImplicitAtlas.Full.GW.ClosedSymplectic E X),
      ImplicitAtlas.Full.GW.TamePathStatement (M := M) :=
  @ImplicitAtlas.Impl.Full.GW.TamePath.Basic.proved
