import Mathlib
import ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Glue.Incline.Proof

open Set Filter Topology
open scoped NNReal

theorem verify_XT3_MORSE_COMPARISON_BROKENPAIR_GLUE_INCL :
    ∀ (E1 E2 : Type) [NormedAddCommGroup E1] [InnerProductSpace ℝ E1] [FiniteDimensional ℝ E1]
      [NormedAddCommGroup E2] [InnerProductSpace ℝ E2] [FiniteDimensional ℝ E2]
      (μ : ℝ), 0 < μ → ∀ (A1 : E1 →L[ℝ] E1) (A2 : E2 →L[ℝ] E2),
      (∀ v : E1, μ * ‖v‖ ^ 2 ≤ inner (𝕜 := ℝ) (A1 v) v) →
      (∀ w : E2, inner (𝕜 := ℝ) (A2 w) w ≤ -(μ * ‖w‖ ^ 2)) →
      ∀ B : ℝ → (E1 × E2 →L[ℝ] E1 × E2), Continuous B → Tendsto B atTop (𝓝 0) →
      ∀ P : Submodule ℝ (E1 × E2),
        (∀ w : ℝ → E1 × E2, (∀ t ∈ Ici (0 : ℝ),
            HasDerivWithinAt w ((A1 (w t).1, A2 (w t).2) + B t (w t)) (Ici 0) t) →
          w 0 ∈ P → Tendsto w atTop (𝓝 0) → w 0 = 0) →
      ∀ η : ℝ, 0 < η → ∃ t0 : ℝ, 0 ≤ t0 ∧
        ∀ w : ℝ → E1 × E2, (∀ t ∈ Ici (0 : ℝ),
            HasDerivWithinAt w ((A1 (w t).1, A2 (w t).2) + B t (w t)) (Ici 0) t) →
          w 0 ∈ P → ∀ t : ℝ, t0 ≤ t → ‖(w t).2‖ ≤ η * ‖(w t).1‖ :=
  ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Glue.Incline.proved
