import ImplicitAtlas.Specs.Full.GW.AtlasCoverage
import ImplicitAtlas.Specs.Full.GW.GromovWitten
import ImplicitAtlas.Impl.Full.GW.CokernelComparison.Main

open ImplicitAtlas.Full ImplicitAtlas.Full.GW
open scoped Manifold ContDiff

/-- Pardon §9.2 · 线性化算子的 Fredholm 性与余核比较 -/
theorem verify_XT3_GW_ATLAS_COKERNEL :
    ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {X : Type} [TopologicalSpace X]
      [ChartedSpace V X] (W : ClosedSymplectic V X) (atlas : ThickeningAtlas) (J : TameJ W)
      (β : H₂ X) (g n : ℕ), atlas.Holomorphic →
      ∀ a : StableMap J β g n, CokernelComparison (unthickened (atlas := atlas) a) :=
  @ImplicitAtlas.Impl.Full.GW.CokernelComparison.Main.proved
