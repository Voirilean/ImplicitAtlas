import ImplicitAtlas.Specs.Full.GW.AtlasCoverage
import ImplicitAtlas.Specs.Full.GW.GromovWitten
import ImplicitAtlas.Impl.Full.GW.CoveringReduction.Main

open ImplicitAtlas.Full ImplicitAtlas.Full.GW
open scoped Manifold ContDiff

/-- Pardon §9.2 · 覆盖公理归约到逐点覆盖 -/
theorem verify_XT3_GW_ATLAS_COVERING_REDUCTION :
    ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {X : Type} [TopologicalSpace X]
      [ChartedSpace V X] (W : ClosedSymplectic V X) (atlas : ThickeningAtlas) (J : TameJ W)
      (β : H₂ X) (g n : ℕ),
      (∀ a : StableMap J β g n, CoveringPoint (atlas := atlas) a) → CoveringAxiom atlas J β g n :=
  @ImplicitAtlas.Impl.Full.GW.CoveringReduction.Main.proved
