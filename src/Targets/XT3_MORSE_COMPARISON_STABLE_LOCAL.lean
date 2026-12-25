import Mathlib
import ImplicitAtlas.Impl.Full.MC.StableLocal.Basic

open Filter Topology Set
open scoped ContDiff

theorem verify_XT3_MORSE_COMPARISON_STABLE_LOCAL :
  ∀ (k m : ℕ) (a : Fin k → ℝ) (b : Fin m → ℝ), (∀ i, 0 < a i) → (∀ j, 0 < b j) →
    ∀ R : (Fin k → ℝ) × (Fin m → ℝ) → (Fin k → ℝ) × (Fin m → ℝ),
      ContDiff ℝ ∞ R → R 0 = 0 → fderiv ℝ R 0 = 0 →
      ∀ V : (Fin k → ℝ) × (Fin m → ℝ) → (Fin k → ℝ) × (Fin m → ℝ),
        (∀ z, V z = ((fun i => -(a i) * z.1 i), (fun j => b j * z.2 j)) + R z) →
        ∃ r > (0 : ℝ), ∃ h : (Fin k → ℝ) → (Fin m → ℝ),
          ContDiff ℝ ∞ h ∧ h 0 = 0 ∧ fderiv ℝ h 0 = 0 ∧
          (∀ x : Fin k → ℝ, ‖x‖ < r → ∃ γ : ℝ → (Fin k → ℝ) × (Fin m → ℝ),
            γ 0 = (x, h x) ∧
            (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt γ (V (γ t)) (Ici 0) t) ∧
            (∀ t ∈ Ici (0 : ℝ), (γ t).2 = h (γ t).1 ∧ ‖(γ t).1‖ < r) ∧
            Tendsto γ atTop (𝓝 0)) ∧
          (∃ ε > (0 : ℝ), ∀ γ : ℝ → (Fin k → ℝ) × (Fin m → ℝ),
            (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt γ (V (γ t)) (Ici 0) t) →
            (∀ t ∈ Ici (0 : ℝ), ‖γ t‖ < ε) →
            ‖(γ 0).1‖ < r ∧ (γ 0).2 = h (γ 0).1) :=
  ImplicitAtlas.Impl.Full.MC.StableLocal.proved
