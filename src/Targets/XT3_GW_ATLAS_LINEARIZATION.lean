import ImplicitAtlas.Specs.Full.GW.AtlasCoverage
import ImplicitAtlas.Specs.Full.GW.GromovWitten
import ImplicitAtlas.Impl.Full.GW.ChartLinearization.Main

open ImplicitAtlas.Full ImplicitAtlas.Full.GW
open scoped Manifold ContDiff

/-- Pardon §9.2 · 图卡导数与线性化 ∂̄ 算子的衔接 -/
theorem verify_XT3_GW_ATLAS_LINEARIZATION :
    (∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {X : Type} [TopologicalSpace X]
        [ChartedSpace V X] (W : ClosedSymplectic V X) (atlas : ThickeningAtlas) (J : TameJ W)
        (β : H₂ X) (g n : ℕ) (ι : Type) [Fintype ι]
        (α : ι → ThickeningDatum g n atlas J) (a : ThickenedMap J β α) (k : ℕ) (p : ℝ)
        (M : Vertical.Model a k p) (w : Vertical.Directions a),
        SmoothDirection a w → w ∈ Set.range M.ξ) ∧
    (∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {X : Type} [TopologicalSpace X]
        [ChartedSpace V X] (W : ClosedSymplectic V X) (atlas : ThickeningAtlas) (J : TameJ W)
        (β : H₂ X) (g n : ℕ) (ι : Type) [Fintype ι]
        (α : ι → ThickeningDatum g n atlas J) (a : ThickenedMap J β α), a.param = 0 →
        ∀ (k : ℕ) (p : ℝ) (M : Vertical.Model a k p) (b : Vertical.Chart M) (u : M.U),
          M.η (fderiv ℝ b.F b.center (u, 0)) = linearizedDbar b.toCoordinates (M.ξ u)) ∧
    (∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {X : Type} [TopologicalSpace X]
        [ChartedSpace V X] (W : ClosedSymplectic V X) (atlas : ThickeningAtlas) (J : TameJ W)
        (β : H₂ X) (g n : ℕ) (ι : Type) [Fintype ι]
        (α : ι → ThickeningDatum g n atlas J) (a : ThickenedMap J β α), a.param = 0 →
        ∀ (k : ℕ) (p : ℝ) (M : Vertical.Model a k p) (b : Vertical.Chart M) (e : M.E),
          M.η (fderiv ℝ b.F b.center (0, e))
            = ∑ i, (α i).pulled a.domain a.u (a.φ i) (M.coeff e i)) :=
  @ImplicitAtlas.Impl.Full.GW.ChartLinearization.Main.proved
