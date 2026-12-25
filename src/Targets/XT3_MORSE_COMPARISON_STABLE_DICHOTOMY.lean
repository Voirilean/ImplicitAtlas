import Mathlib
import ImplicitAtlas.Impl.Full.MC.Dichotomy.Basic

open Filter Topology Set
open scoped ContDiff

theorem verify_XT3_MORSE_COMPARISON_STABLE_DICHOTOMY :
  ∀ (k m : ℕ) (a : Fin k → ℝ) (b : Fin m → ℝ), (∀ i, 0 < a i) → (∀ j, 0 < b j) →
    ∀ B : ℝ → ((Fin k → ℝ) × (Fin m → ℝ)) →L[ℝ] ((Fin k → ℝ) × (Fin m → ℝ)),
      Continuous B →
      (∀ z, Tendsto (fun t => B t z) atTop
        (𝓝 ((fun i => -(a i) * z.1 i), (fun j => b j * z.2 j)))) →
      ∃ S : Submodule ℝ ((Fin k → ℝ) × (Fin m → ℝ)), Module.finrank ℝ S = k ∧
        ∀ v, v ∈ S ↔ ∃ w : ℝ → (Fin k → ℝ) × (Fin m → ℝ), w 0 = v ∧
          (∀ t, HasDerivAt w (B t (w t)) t) ∧ Tendsto w atTop (𝓝 0) :=
  ImplicitAtlas.Impl.Full.MC.Dichotomy.proved
