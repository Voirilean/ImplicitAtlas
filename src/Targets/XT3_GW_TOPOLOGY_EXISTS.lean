import ImplicitAtlas.Impl.Full.GW.AtlasCoverage.Atlas
import ImplicitAtlas.Specs.Full.GW.GromovWitten
import ImplicitAtlas.Impl.Full.GW.TopologyExists.Main

open ImplicitAtlas.Full ImplicitAtlas.Full.GW
open scoped Manifold ContDiff

/-- Pardon Def. 9.2.4 · 加厚模空间上的 `TopologyFor` 拓扑总存在 -/
theorem verify_XT3_GW_TOPOLOGY_EXISTS :
    ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {X : Type} [TopologicalSpace X]
      [ChartedSpace V X] (W : ClosedSymplectic V X) (D : GraphMetrics X), D.DMCompatible →
      ∀ (atlas : ThickeningAtlas) (J : TameJ W) (β : H₂ X) (g n : ℕ) (Idx : Type) [DecidableEq Idx]
        (data : Idx → ThickeningDatum g n atlas J) (I : Finset Idx),
        ∃ t : TopologicalSpace (GWSpace data β I), Vertical.TopologyFor D t :=
  @ImplicitAtlas.Impl.Full.GW.TopologyExists.Main.proved
