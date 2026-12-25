import ImplicitAtlas.Specs.Full.MC.MorseSmale
import ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Glue.Coord.Proof

open Set Filter Topology
open scoped Manifold ContDiff Topology NNReal
open ImplicitAtlas.Full ImplicitAtlas.Full.MC

theorem verify_XT3_MORSE_COMPARISON_BROKENPAIR_GLUE_COORD :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (X : Type) [TopologicalSpace X]
      [ChartedSpace E X] (M : GW.ClosedSymplectic E X) (J : CompatibleJ M) (f : X → ℝ)
      (F : GradientFlow J f),
      IsMorse E f → ∀ r ∈ criticalLocus E f,
      ∃ k m : ℕ, morseIndex E f r = k ∧ k + m = Module.finrank ℝ E ∧
      ∃ (A1 : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k))
        (A2 : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) (μ : ℝ),
        0 < μ ∧ (∀ v, μ * ‖v‖ ^ 2 ≤ inner (𝕜 := ℝ) (A1 v) v) ∧
        (∀ w, inner (𝕜 := ℝ) (A2 w) w ≤ -(μ * ‖w‖ ^ 2)) ∧
        ∀ ε : ℝ≥0, 0 < ε →
        ∃ (g : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) (δ : ℝ)
          (φ : PartialHomeomorph (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) X),
          0 < δ ∧ ContDiff ℝ 1 g ∧ g 0 = 0 ∧ fderiv ℝ g 0 = 0 ∧ LipschitzWith ε g ∧
          φ.source = Metric.ball 0 δ ∧ φ 0 = r ∧
          ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, E) ∞
            φ φ.source ∧
          ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) ∞
            φ.symm φ.target ∧
          (∀ (z : ℝ → EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin m)) (T : ℝ),
            (∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt z
              ((A1 (z t).1, A2 (z t).2) + g (z t)) (Icc 0 T) t ∧ z t ∈ Metric.ball 0 δ) →
            ∀ t ∈ Icc (0 : ℝ) T, φ (z t) = F.act (-t) (φ (z 0))) ∧
          ∀ (x : X) (T : ℝ), (∀ t ∈ Icc (0 : ℝ) T, F.act (-t) x ∈ φ.target) →
            ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt (fun s => φ.symm (F.act (-s) x))
              ((A1 (φ.symm (F.act (-t) x)).1, A2 (φ.symm (F.act (-t) x)).2)
                + g (φ.symm (F.act (-t) x))) (Icc 0 T) t :=
  ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Glue.Coord.proved
