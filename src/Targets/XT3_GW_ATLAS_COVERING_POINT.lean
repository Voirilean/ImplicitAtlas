import ImplicitAtlas.Specs.Full.GW.AtlasCoverage
import ImplicitAtlas.Specs.Full.GW.GromovWitten
import ImplicitAtlas.Impl.Full.GW.CoveringPoint.Main

open ImplicitAtlas.Full ImplicitAtlas.Full.GW
open scoped Manifold ContDiff

/-- Pardon §9.2 · 逐点覆盖 -/
theorem verify_XT3_GW_ATLAS_COVERING_POINT :
    ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {X : Type} [TopologicalSpace X]
      [ChartedSpace V X] (W : ClosedSymplectic V X) (atlas : ThickeningAtlas) (J : TameJ W)
      (β : H₂ X) (g n : ℕ), atlas.Holomorphic →
      ∀ a : StableMap J β g n, CoveringPoint (atlas := atlas) a :=
  @ImplicitAtlas.Impl.Full.GW.CoveringPoint.Main.proved
