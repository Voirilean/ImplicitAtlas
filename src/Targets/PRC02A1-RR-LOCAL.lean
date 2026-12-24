import ImplicitAtlas.Impl.Full.DM.Deformation.RiemannRoch.Local.Basic

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full.DM

theorem verify_PRC02A1_RR_LOCAL (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
    [IsManifold 𝓘(ℂ, ℂ) ω M] (k : ℕ) (D E : M → ℤ) (p : M) (hp : E p = D p + 1)
    (hne : ∀ x, x ≠ p → E x = D x) :
    (FiniteDimensional ℂ (diffSpace M k D) ↔ FiniteDimensional ℂ (diffSpace M k E)) ∧
    (FiniteDimensional ℂ (diffSpace M k D) →
      ((∃ q ∈ diffSpace M k E, ¬ ∃ h : ℂ → ℂ, AnalyticAt ℂ h (chartAt ℂ p p) ∧
          ∀ᶠ z in 𝓝[≠] (chartAt ℂ p p),
            q ((chartAt ℂ p).symm z) * chartFactor M p z ^ k =
              (z - chartAt ℂ p p) ^ (-D p) * h z) →
        Module.finrank ℂ (diffSpace M k E) = Module.finrank ℂ (diffSpace M k D) + 1) ∧
      ((¬ ∃ q ∈ diffSpace M k E, ¬ ∃ h : ℂ → ℂ, AnalyticAt ℂ h (chartAt ℂ p p) ∧
          ∀ᶠ z in 𝓝[≠] (chartAt ℂ p p),
            q ((chartAt ℂ p).symm z) * chartFactor M p z ^ k =
              (z - chartAt ℂ p p) ^ (-D p) * h z) →
        Module.finrank ℂ (diffSpace M k E) = Module.finrank ℂ (diffSpace M k D))) :=
  ImplicitAtlas.Full.DM.Impl.Deformation.RiemannRoch.diffSpace_step M k D E p hp hne
