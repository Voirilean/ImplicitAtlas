import Mathlib
import ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Glue.Graph.Proof

open Set Filter Topology
open scoped NNReal

theorem verify_XT3_MORSE_COMPARISON_BROKENPAIR_GLUE_GRAPH :
    ∀ (E1 E2 : Type) [NormedAddCommGroup E1] [InnerProductSpace ℝ E1] [FiniteDimensional ℝ E1]
      [NormedAddCommGroup E2] [InnerProductSpace ℝ E2] [FiniteDimensional ℝ E2]
      (A1 : E1 →L[ℝ] E1) (A2 : E2 →L[ℝ] E2) (μ : ℝ), 0 < μ →
      (∀ v, μ * ‖v‖ ^ 2 ≤ inner (𝕜 := ℝ) (A1 v) v) →
      (∀ w, inner (𝕜 := ℝ) (A2 w) w ≤ -(μ * ‖w‖ ^ 2)) →
      ∀ (g : E1 × E2 → E1 × E2), ContDiff ℝ 1 g → g 0 = 0 → fderiv ℝ g 0 = 0 →
        LipschitzWith (μ / 16).toNNReal g →
      ∀ (Φ : ℝ → E1 × E2 → E1 × E2), (∀ z, Φ 0 z = z) →
        (∀ z t, HasDerivAt (fun s => Φ s z)
          ((A1 (Φ t z).1, A2 (Φ t z).2) + g (Φ t z)) t) →
      ∀ (σ : E1 → E1 × E2) (U : Set E1), IsOpen U → (0 : E1) ∈ U → ContDiffOn ℝ 1 σ U →
        Tendsto (fun t => Φ t (σ 0)) atTop (𝓝 0) →
        (∀ (v : E1) (w : ℝ → E1 × E2), (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt w
            ((A1 (w t).1, A2 (w t).2) + fderiv ℝ g (Φ t (σ 0)) (w t)) (Ici 0) t) →
          w 0 = fderiv ℝ σ 0 v → Tendsto w atTop (𝓝 0) → v = 0) →
      ∀ ρ η κ : ℝ, 0 < η → 2 * η ≤ ρ → 0 < κ →
      ∃ (t κ' : ℝ) (G : E1 → E2), 0 ≤ t ∧ 0 < κ' ∧ κ' ≤ κ ∧ LipschitzWith 1 G ∧
        ‖Φ t (σ 0)‖ ≤ η ∧ ‖G 0‖ ≤ η ∧
        (∀ y : E1, ‖y‖ ≤ ρ → ∃ a ∈ U, ‖a‖ ≤ κ ∧ Φ t (σ a) = (y, G y)) ∧
        ∀ a : E1, ‖a‖ ≤ κ' → a ∈ U ∧ ‖(Φ t (σ a)).1‖ ≤ ρ ∧
          (Φ t (σ a)).2 = G (Φ t (σ a)).1 :=
  ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Glue.Graph.proved
