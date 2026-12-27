import ImplicitAtlas.Specs.Full.GW.GromovLocalFacts
import ImplicitAtlas.Impl.Full.GW.GromovLocal.Regularity.Basic

open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW

theorem verify_XT3_GROMOV_WITTEN_COMPACT_LOCAL_REGULARITY :
    ∀ {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
    [ChartedSpace E X] (M : ClosedSymplectic E X) (J : TameJ M),
    GromovInteriorFacts J → GromovAnnulusDecay J →
    ∀ u : ℂ → X, ContinuousOn u (Metric.ball 0 1) → HolomorphicOn J u (Metric.ball 0 1 \ {0}) →
    (∃ K α ρ : ℝ, 0 < α ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ z : ℂ, z ≠ 0 → ‖z‖ < ρ → energyDensity J u z ≤ K * ‖z‖ ^ (α - 2)) →
    HolomorphicOn J u (Metric.ball 0 1) :=
  @ImplicitAtlas.Impl.Full.GW.GromovLocal.Regularity.Basic.proved
