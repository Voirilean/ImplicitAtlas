import ImplicitAtlas.Specs.Full.MC.MorseSmale
import ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Glue.Cross.Proof

open Set Filter Topology
open scoped Manifold ContDiff Topology NNReal
open ImplicitAtlas.Full ImplicitAtlas.Full.MC

theorem verify_XT3_MORSE_COMPARISON_BROKENPAIR_GLUE_CROSS :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (X : Type) [TopologicalSpace X]
      [ChartedSpace E X] (M : GW.ClosedSymplectic E X) (J : CompatibleJ M) (f : X → ℝ)
      (F : GradientFlow J f),
      IsMorseSmale F →
      ∀ (k m : ℕ), k + m = Module.finrank ℝ E →
      ∀ (A1 : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k))
        (A2 : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) (μ : ℝ),
        0 < μ → (∀ v, μ * ‖v‖ ^ 2 ≤ inner (𝕜 := ℝ) (A1 v) v) →
        (∀ w, inner (𝕜 := ℝ) (A2 w) w ≤ -(μ * ‖w‖ ^ 2)) →
      ∀ (g : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) (δ : ℝ)
        (φ : PartialHomeomorph (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) X),
        0 < δ → ContDiff ℝ 1 g → g 0 = 0 → fderiv ℝ g 0 = 0 →
        LipschitzWith (μ / 16).toNNReal g → φ.source = Metric.ball 0 δ →
      ∀ r ∈ criticalLocus E f, morseIndex E f r = k → φ 0 = r →
        ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, E) ∞
          φ φ.source →
        ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) ∞
          φ.symm φ.target →
        (∀ (x : X) (T : ℝ), (∀ t ∈ Icc (0 : ℝ) T, F.act (-t) x ∈ φ.target) →
          ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt (fun s => φ.symm (F.act (-s) x))
            ((A1 (φ.symm (F.act (-t) x)).1, A2 (φ.symm (F.act (-t) x)).2)
              + g (φ.symm (F.act (-t) x))) (Icc 0 T) t) →
      (∀ p ∈ criticalLocus E f, morseIndex E f p = k + 1 →
        ∀ a0 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) δ,
        φ a0 ∈ stable F p → φ a0 ∈ unstable F r →
        (∀ t : ℝ, 0 ≤ t → F.act (-t) (φ a0) ∈ φ.target) →
        ∃ (σ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m))
          (U : Set (EuclideanSpace ℝ (Fin k))),
          IsOpen U ∧ (0 : EuclideanSpace ℝ (Fin k)) ∈ U ∧ ContDiffOn ℝ 1 σ U ∧ σ 0 = a0 ∧
          (∀ a ∈ U, σ a ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) δ ∧ φ (σ a) ∈ stable F p) ∧
          (∀ (v : EuclideanSpace ℝ (Fin k)) (w : ℝ → EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)),
            (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt w ((A1 (w t).1, A2 (w t).2)
              + fderiv ℝ g (φ.symm (F.act (-t) (φ a0))) (w t)) (Ici 0) t) →
            w 0 = fderiv ℝ σ 0 v → Tendsto w atTop (𝓝 0) → v = 0) ∧
          ∀ κ : ℝ, 0 < κ → ∃ W ∈ 𝓝 (φ a0), ∀ z ∈ W, z ∈ stable F p →
            ∃ s : ℝ, |s| ≤ κ ∧ ∃ a ∈ U, ‖a‖ ≤ κ ∧ z = F.act s (φ (σ a))) ∧
      ∀ q ∈ criticalLocus E f, morseIndex E f q + 1 = k →
        ∀ b0 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) δ,
        φ b0 ∈ unstable F q → φ b0 ∈ stable F r →
        (∀ t : ℝ, 0 ≤ t → F.act t (φ b0) ∈ φ.target) →
        ∃ (τ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m))
          (U : Set (EuclideanSpace ℝ (Fin m))),
          IsOpen U ∧ (0 : EuclideanSpace ℝ (Fin m)) ∈ U ∧ ContDiffOn ℝ 1 τ U ∧ τ 0 = b0 ∧
          (∀ a ∈ U, τ a ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) δ ∧ φ (τ a) ∈ unstable F q) ∧
          (∀ (v : EuclideanSpace ℝ (Fin m)) (w : ℝ → EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)),
            (∀ t ∈ Iic (0 : ℝ), HasDerivWithinAt w ((A1 (w t).1, A2 (w t).2)
              + fderiv ℝ g (φ.symm (F.act (-t) (φ b0))) (w t)) (Iic 0) t) →
            w 0 = fderiv ℝ τ 0 v → Tendsto w atBot (𝓝 0) → v = 0) ∧
          ∀ κ : ℝ, 0 < κ → ∃ W ∈ 𝓝 (φ b0), ∀ z ∈ W, z ∈ unstable F q →
            ∃ s : ℝ, |s| ≤ κ ∧ ∃ a ∈ U, ‖a‖ ≤ κ ∧ z = F.act s (φ (τ a)) :=
  ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Glue.Cross.proved
