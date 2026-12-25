import ImplicitAtlas.Specs.Full.MC.WehrheimStatements
import ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Simplex.Proof

open ImplicitAtlas.Full ImplicitAtlas.Full.MC

theorem verify_XT3_MORSE_COMPARISON_BROKENPAIR_SIMPLEX :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (X : Type) [TopologicalSpace X]
      [ChartedSpace E X] (M : GW.ClosedSymplectic E X) (J : CompatibleJ M) (f : X → ℝ) (F : GradientFlow J f), IsMorseSmale F →
      ∀ (n : ℕ), 2 ≤ n → ∀ (Λ : Type) (p q : X × Λ), trajectoryDimension E f n p.1 q.1 = 1 →
      ∀ x : MorseSpace J f n Λ p q,
      ∃ c : CornersChart (MorseSpace J f n Λ p q) 1, x ∈ c.e.source ∧
        ∀ y ∈ c.e.source, c.breaks y + 1 = y.pieces ∧ c.depth y = c.breaks y + y.faceDepth :=
  ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Simplex.proved
