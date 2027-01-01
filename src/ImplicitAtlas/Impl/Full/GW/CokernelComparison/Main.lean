import ImplicitAtlas.Specs.Full.GW.AtlasCoverage
import ImplicitAtlas.Specs.Full.GW.GromovWitten
import ImplicitAtlas.Impl.Full.GW.CokernelComparison.BundleFredholm

/-!
# Pardon §9.2: Fredholm property and cokernel comparison (`XT3_GW_ATLAS_COKERNEL`)

Combines:
1. `exists_chart_unthickened` (existence of a vertical model and chart at `unthickened a`),
2. `finite_cokernel_k6` (Fredholm property of the linearized `∂̄`-operator at `(M.H, 6, 2)` via
   the pullback normalized Cauchy–Riemann bundle and compact perturbation stability), and
3. `cokernel_comparison_of_k6` (transfer of Fredholmness and `HitsSobolevCokernel ↔ HitsSmoothCokernel`
   to every cover `H` and every admissible Sobolev exponent `(k, p)` via elliptic regularity and
   smooth density)

to prove `CokernelComparison (unthickened (atlas := atlas) a)`.
-/

noncomputable section

open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW

namespace ImplicitAtlas.Impl.Full.GW.CokernelComparison.Main

/-- Pardon §9.2: Fredholm property of the linearized `∂̄`-operator and smooth-vs-Sobolev cokernel
comparison at every unthickened stable map `a`. -/
theorem proved :
    ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {X : Type} [TopologicalSpace X]
      [ChartedSpace V X] (W : ClosedSymplectic V X) (atlas : ThickeningAtlas) (J : TameJ W)
      (β : H₂ X) (g n : ℕ), atlas.Holomorphic →
      ∀ a : StableMap J β g n, CokernelComparison (unthickened (atlas := atlas) a) := by
  intro V _ _ X _ _ W atlas J β g n hHol a
  refine ⟨exists_chart_unthickened hHol a, fun k₀ p₀ M c H k p hadm => ?_⟩
  exact cokernel_comparison_of_k6 M c (finite_cokernel_k6 hHol a M c) H k p hadm

end ImplicitAtlas.Impl.Full.GW.CokernelComparison.Main

end
