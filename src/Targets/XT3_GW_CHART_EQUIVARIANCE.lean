import ImplicitAtlas.Impl.Full.GW.AtlasCoverage.Atlas
import ImplicitAtlas.Specs.Full.GW.GromovWitten
import ImplicitAtlas.Impl.Full.GW.ChartEquivariance.Basic

open ImplicitAtlas.Full ImplicitAtlas.Full.GW
open scoped Manifold ContDiff

/-- Pardon Def. 9.2.4 · 图上的群作用、坐标连续性与正则点不变性 -/
theorem verify_XT3_GW_CHART_EQUIVARIANCE :
    ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {X : Type} [TopologicalSpace X]
      [ChartedSpace V X] (W : ClosedSymplectic V X) (D : GraphMetrics X) (atlas : ThickeningAtlas)
      (J : TameJ W) (β : H₂ X) (g n : ℕ) (Idx : Type) [DecidableEq Idx]
      (data : Idx → ThickeningDatum g n atlas J)
      (hs : ∀ I : Finset Idx, Small.{0} (GWSpace data β I))
      (τ : ∀ I : Finset Idx, TopologicalSpace (GWSpace data β I)),
      (∀ I, Vertical.TopologyFor D (τ I)) →
      (∀ (I : Finset Idx) (γ : GA.Gamma (gwLabels data) I),
        @Continuous _ _ (chartTop data β hs τ I) (chartTop data β hs τ I)
          (chartAct data β hs I γ)) ∧
      (∀ (I : Finset Idx) (a : ↥I), @Continuous _ _ (chartTop data β hs τ I)
        (inferInstanceAs (TopologicalSpace
          (EuclideanSpace ℝ (Fin (Module.finrank ℝ (data a.val).obstruction.E)))))
        (chartCoord data β hs I a)) ∧
      (∀ (I : Finset Idx) (γ : GA.Gamma (gwLabels data) I)
        (y : ChartSpace data β hs I), y ∈ chartReg data β hs I →
          chartAct data β hs I γ y ∈ chartReg data β hs I) :=
  @ImplicitAtlas.Impl.Full.GW.ChartEquivariance.Basic.proved
