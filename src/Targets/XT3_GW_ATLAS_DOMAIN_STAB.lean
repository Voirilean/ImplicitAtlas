import ImplicitAtlas.Specs.Full.GW.AtlasCoverage
import ImplicitAtlas.Specs.Full.GW.GromovWitten
import ImplicitAtlas.Impl.Full.GW.DomainStabilization.Main

open ImplicitAtlas.Full ImplicitAtlas.Full.GW
open scoped Manifold ContDiff

/-- Pardon Lemma 9.2.8 · 定义域稳定化 -/
theorem verify_XT3_GW_ATLAS_DOMAIN_STAB :
    ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {X : Type} [TopologicalSpace X]
      [ChartedSpace V X] (W : ClosedSymplectic V X) (J : TameJ W) (β : H₂ X) (g n : ℕ)
      (a : StableMap J β g n), DomainStabilization a :=
  @ImplicitAtlas.Impl.Full.GW.DomainStabilization.Main.proved
