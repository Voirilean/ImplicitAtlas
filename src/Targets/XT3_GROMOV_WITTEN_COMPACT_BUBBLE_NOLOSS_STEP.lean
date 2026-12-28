import ImplicitAtlas.Specs.Full.GW.GromovConcentration
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.Basic
open ImplicitAtlas.Full ImplicitAtlas.Full.GW
theorem verify_XT3_GROMOV_WITTEN_COMPACT_BUBBLE_NOLOSS_STEP :
    ∀ {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
      [ChartedSpace E X] (M : ClosedSymplectic E X) (D : GraphMetrics X), D.DMCompatible →
    (∀ (g n r : ℕ) (σ : Equiv.Perm (Fin r)),
      letI := D.curves.curves g (n+r)
      Continuous (DM.reorderClass (g := g) (n := n) σ)) →
    ∀ (J : TameJ M), EnergyFacts J → LocalFacts J →
      ∀ h : ℝ, 0 < h → Bubbling.Quantized D J h →
      ∀ (β : H₂ X) (g n : ℕ) (a : ℕ → StableMap J β g n) (S : Bubbling.Marked D a),
        ¬ S.NoConcentration → ∃ S' : Bubbling.Marked D a, S'.potential h < S.potential h :=
  @ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Step.Basic.proved
