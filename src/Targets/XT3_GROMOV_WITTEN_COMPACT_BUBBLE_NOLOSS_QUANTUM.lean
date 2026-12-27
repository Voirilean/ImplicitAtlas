import ImplicitAtlas.Specs.Full.GW.GromovConcentration
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Quantum.Basic
open ImplicitAtlas.Full ImplicitAtlas.Full.GW
theorem verify_XT3_GROMOV_WITTEN_COMPACT_BUBBLE_NOLOSS_QUANTUM :
    ∀ {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
      [ChartedSpace E X] (M : ClosedSymplectic E X) (D : GraphMetrics X), D.DMCompatible →
    (∀ (g n r : ℕ) (σ : Equiv.Perm (Fin r)),
      letI := D.curves.curves g (n+r)
      Continuous (DM.reorderClass (g := g) (n := n) σ)) →
    ∀ (J : TameJ M), EnergyFacts J → LocalFacts J →
      ∃ h : ℝ, 0 < h ∧ Bubbling.Quantized D J h :=
  @ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Quantum.Basic.proved
