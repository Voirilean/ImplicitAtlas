import ImplicitAtlas.Specs.Full.MC.WehrheimStatements
import ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Interior.Proof

open ImplicitAtlas.Full ImplicitAtlas.Full.MC

theorem verify_XT3_MORSE_COMPARISON_BROKENPAIR_INTERIOR :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (X : Type) [TopologicalSpace X]
      [ChartedSpace E X] (M : GW.ClosedSymplectic E X) (J : CompatibleJ M) (f : X → ℝ) (F : GradientFlow J f), IsMorseSmale F →
      ∀ (Λ : Type) (p q : X × Λ), trajectoryDimension E f 0 p.1 q.1 = 1 →
      ∀ x : MorseSpace J f 0 Λ p q, x.pieces = 1 →
      ∃ c : CornersChart (MorseSpace J f 0 Λ p q) 1, x ∈ c.e.source ∧
        ∀ y ∈ c.e.source, c.breaks y + 1 = y.pieces ∧ c.depth y = c.breaks y + y.faceDepth :=
  ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Interior.proved
