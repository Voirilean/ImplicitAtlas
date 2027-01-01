import ImplicitAtlas.Specs.Full.GW.AtlasCoverage
import ImplicitAtlas.Specs.Full.GW.GromovWitten
import ImplicitAtlas.Impl.Full.GW.PerturbationExists.Main

open ImplicitAtlas.Full ImplicitAtlas.Full.GW
open scoped Manifold ContDiff

/-- Pardon §9.2 · 有限点集外支撑的满扰动存在 -/
theorem verify_XT3_GW_ATLAS_PERT_EXISTS :
    ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {X : Type} [TopologicalSpace X]
      [ChartedSpace V X] (W : ClosedSymplectic V X) (atlas : ThickeningAtlas) (J : TameJ W)
      (β : H₂ X) (g n : ℕ) (a : StableMap J β g n) (S : Set a.domain.curve.C), S.Finite →
      CokernelComparison (unthickened (atlas := atlas) a) →
      ∃ (m : ℕ) (lam : (Fin m → ℝ) →ₗ[ℝ] NormalizedSections J a.domain a.u),
        IsPerturbation (unthickened (atlas := atlas) a) lam ∧
        (∃ O : Set a.domain.curve.N, IsOpen O ∧ a.domain.curve.ν ⁻¹' S ⊆ O ∧
          ∀ e, ∀ z ∈ O, lam e z = 0) ∧
        ∀ (k₀ : ℕ) (p₀ : ℝ) (M : Vertical.Model (unthickened (atlas := atlas) a) k₀ p₀)
          (c : Vertical.Coordinates M), HitsSmoothCokernel (a := unthickened a) c lam :=
  @ImplicitAtlas.Impl.Full.GW.PerturbationExists.Main.proved
