import ImplicitAtlas.Specs.Full.GW.GromovAnalysis
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.Basic

open ImplicitAtlas.Full ImplicitAtlas.Full.GW

theorem verify_XT3_GROMOV_WITTEN_COMPACT_BUBBLE :
    ∀ {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
      [ChartedSpace E X] (M : ClosedSymplectic E X) (D : GraphMetrics X), D.DMCompatible →
    (∀ (g n r : ℕ) (σ : Equiv.Perm (Fin r)),
      letI := D.curves.curves g (n+r)
      Continuous (DM.reorderClass (g := g) (n := n) σ)) →
    ∀ (J : TameJ M) (β : H₂ X) (g n : ℕ), EnergyFacts J → LocalFacts J →
      ∀ a : ℕ → StableMap J β g n, ∃ (b : StableMap J β g n) (ρ : DM.Rigidification b.domain),
        ∀ ε : ℝ, 0 < ε → ∀ k, ∃ m, k ≤ m ∧ (a m).classOf ∈ forgottenBall D b ρ ε :=
  @ImplicitAtlas.Impl.Full.GW.GromovBubbling.Basic.proved
