import Mathlib
import ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Glue.Local.Proof

open Set Filter Topology
open scoped NNReal

theorem verify_XT3_MORSE_COMPARISON_BROKENPAIR_GLUE_LOCAL :
    ∀ μ : ℝ, 0 < μ → ∃ (ε : ℝ≥0) (T0 : ℝ), 0 < ε ∧ 0 < T0 ∧
      ∀ (E1 E2 : Type) [NormedAddCommGroup E1] [InnerProductSpace ℝ E1] [FiniteDimensional ℝ E1]
        [NormedAddCommGroup E2] [InnerProductSpace ℝ E2] [FiniteDimensional ℝ E2]
        (A1 : E1 →L[ℝ] E1) (A2 : E2 →L[ℝ] E2),
        (∀ v : E1, μ * ‖v‖ ^ 2 ≤ inner (𝕜 := ℝ) (A1 v) v) →
        (∀ w : E2, inner (𝕜 := ℝ) (A2 w) w ≤ -(μ * ‖w‖ ^ 2)) →
      ∀ (g V : E1 × E2 → E1 × E2), LipschitzWith ε g → g 0 = 0 →
        (∀ y, V y = (A1 y.1, A2 y.2) + g y) →
      ∀ (G1 : E1 → E2) (G2 : E2 → E1), LipschitzWith 1 G1 → LipschitzWith 1 G2 →
      ∃ (α β : ℝ → E1 × E2) (z : ℝ → ℝ → E1 × E2),
        ((∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt α (V (α t)) (Ici 0) t) ∧
          (α 0).2 = G1 (α 0).1 ∧ Tendsto α atTop (𝓝 0) ∧
          ∀ x : ℝ → E1 × E2, (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (V (x t)) (Ici 0) t) →
            (x 0).2 = G1 (x 0).1 → Bornology.IsBounded (x '' Ici 0) → EqOn x α (Ici 0)) ∧
        ((∀ t ∈ Iic (0 : ℝ), HasDerivWithinAt β (V (β t)) (Iic 0) t) ∧
          (β 0).1 = G2 (β 0).2 ∧ Tendsto β atBot (𝓝 0) ∧
          ∀ x : ℝ → E1 × E2, (∀ t ∈ Iic (0 : ℝ), HasDerivWithinAt x (V (x t)) (Iic 0) t) →
            (x 0).1 = G2 (x 0).2 → Bornology.IsBounded (x '' Iic 0) → EqOn x β (Iic 0)) ∧
        (∀ T : ℝ, T0 ≤ T →
          (∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt (z T) (V (z T t)) (Icc 0 T) t) ∧
          (z T 0).2 = G1 (z T 0).1 ∧ (z T T).1 = G2 (z T T).2 ∧
          (∀ t ∈ Icc (0 : ℝ) T, ‖z T t‖ ≤ 4 * (‖G1 0‖ + ‖G2 0‖)) ∧
          ∀ x : ℝ → E1 × E2, (∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt x (V (x t)) (Icc 0 T) t) →
            (x 0).2 = G1 (x 0).1 → (x T).1 = G2 (x T).2 → EqOn x (z T) (Icc 0 T)) ∧
        ContinuousOn (fun T => z T 0) (Ici T0) ∧
        ∀ η : ℝ, 0 < η → ∃ T1 : ℝ, ∀ T : ℝ, T1 ≤ T → ∀ t ∈ Icc (0 : ℝ) (T / 2),
          ‖z T t - α t‖ ≤ η ∧ ‖z T (T - t) - β (-t)‖ ≤ η :=
  ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Glue.Local.proved
