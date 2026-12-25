import ImplicitAtlas.Specs.Full.MC.WehrheimStatements
import ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Slice.Proof

open ImplicitAtlas.Full ImplicitAtlas.Full.MC

theorem verify_XT3_MORSE_COMPARISON_BROKENPAIR_SLICE :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (X : Type) [TopologicalSpace X]
      [ChartedSpace E X] (M : GW.ClosedSymplectic E X) (J : CompatibleJ M) (f : X → ℝ) (F : GradientFlow J f), IsMorseSmale F →
      ∀ c ∈ criticalLocus E f, ∀ d ∈ criticalLocus E f, ∀ x0 : X,
        x0 ∈ stable F c → x0 ∈ unstable F d → x0 ∉ criticalLocus E f →
        morseIndex E f d < morseIndex E f c ∧
        ∃ e : PartialHomeomorph {z : X // z ∈ stable F c ∧ z ∈ unstable F d ∧ f z = f x0}
            (Fin (morseIndex E f c - morseIndex E f d - 1) → ℝ),
          ∀ h : x0 ∈ stable F c ∧ x0 ∈ unstable F d ∧ f x0 = f x0, ⟨x0, h⟩ ∈ e.source :=
  ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Slice.proved
