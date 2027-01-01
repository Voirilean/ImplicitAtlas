import ImplicitAtlas.Specs.Full.GW.AtlasCoverage
import ImplicitAtlas.Specs.Full.GW.GromovWitten
import ImplicitAtlas.Impl.Full.GW.ForgetBijection.Main

open ImplicitAtlas.Full ImplicitAtlas.Full.GW
open scoped Manifold ContDiff

/-- Pardon §9.2 · GW 图卡 · 忘却映射的轨道双射 -/
theorem verify_XT3_GW_ATLAS_FORGET_BIJ :
    ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {X : Type} [TopologicalSpace X]
      [ChartedSpace V X] (W : ClosedSymplectic V X) (atlas : ThickeningAtlas) (J : TameJ W)
      (β : H₂ X) (g n : ℕ) (Idx : Type) [DecidableEq Idx] (data : Idx → ThickeningDatum g n atlas J)
      (hst : ForgetStableStatement data β), ForgetBijection hst :=
  @ImplicitAtlas.Impl.Full.GW.ForgetBijection.Main.proved
