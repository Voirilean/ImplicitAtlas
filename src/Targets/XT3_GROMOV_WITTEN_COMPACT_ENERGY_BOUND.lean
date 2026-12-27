import ImplicitAtlas.Specs.Full.GW.GromovAnalysis
import ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Basic

open scoped NNReal ENNReal
open ImplicitAtlas.Full ImplicitAtlas.Full.GW

/-- Gromov 紧性：固定同调类 β 的稳定映射能量一致有界（McDuff–Salamon Lemma 2.2.1）。 -/
theorem verify_XT3_GROMOV_WITTEN_COMPACT_ENERGY_BOUND :
    ∀ {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
      [ChartedSpace E X] (M : ClosedSymplectic E X) (J : TameJ M),
      ∀ (β : H₂ X) (g n : ℕ), ∃ C : ℝ≥0, ∀ a : StableMap J β g n,
        surfaceEnergy J a.domain.curve.surface (a.u ∘ a.domain.curve.ν) Set.univ ≤ C :=
  @ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Basic.proved
