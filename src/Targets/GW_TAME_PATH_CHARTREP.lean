import ImplicitAtlas.Impl.Full.GW.TamePath.ChartRep

open scoped Manifold ContDiff

theorem verify_GW_TAME_PATH_CHARTREP {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] :
    (∀ (P : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x),
        ContMDiff 𝓘(ℝ, E).tangent 𝓘(ℝ, E).tangent ∞
          (fun v : TangentBundle 𝓘(ℝ, E) X =>
            (⟨v.1, P v.1 v.2⟩ : TangentBundle 𝓘(ℝ, E) X)) →
        ∀ x₀ : X, ContDiffOn ℝ ∞ (ImplicitAtlas.Impl.Full.GW.TamePath.ChartRep.chartRep P x₀) (extChartAt 𝓘(ℝ, E) x₀).target) ∧
    (∀ (P : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (x₀ : X) {x : X},
        x ∈ (extChartAt 𝓘(ℝ, E) x₀).source → ∀ v : TangentSpace 𝓘(ℝ, E) x,
        ImplicitAtlas.Impl.Full.GW.TamePath.ChartRep.chartD x₀ x (show E from P x v) =
          ImplicitAtlas.Impl.Full.GW.TamePath.ChartRep.chartRep P x₀ (extChartAt 𝓘(ℝ, E) x₀ x) (ImplicitAtlas.Impl.Full.GW.TamePath.ChartRep.chartD x₀ x v)) :=
  ⟨ImplicitAtlas.Impl.Full.GW.TamePath.ChartRep.contDiffOn_chartRep, ImplicitAtlas.Impl.Full.GW.TamePath.ChartRep.chartRep_apply⟩
