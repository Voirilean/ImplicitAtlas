import ImplicitAtlas.Impl.Full.DM.Deformation.SchifferFamily.Points.Basic

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW

theorem verify_PRC02A1_SCHIFFER_POINTS (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M] (S : Finset M)
    (hS : 3 ≤ 2 * Module.finrank ℂ (diffSpace M 1 0) + S.card) :
    ∃ p : Fin (3 * Module.finrank ℂ (diffSpace M 1 0) + S.card - 3) → M,
      Function.Injective p ∧ (∀ i, p i ∉ S) ∧
      ∀ (v : Fin (3 * Module.finrank ℂ (diffSpace M 1 0) + S.card - 3) → ℂ)
        (ξ : M → ℂ),
        (∀ x, (∀ i, p i ≠ x) → ∃ h : ℂ → ℂ, AnalyticAt ℂ h (chartAt ℂ x x) ∧
          (∀ᶠ z in 𝓝 (chartAt ℂ x x), ξ ((chartAt ℂ x).symm z) / chartFactor M x z = h z) ∧
          (x ∈ S → h (chartAt ℂ x x) = 0)) →
        (∀ i, ∃ h : ℂ → ℂ, AnalyticAt ℂ h (chartAt ℂ (p i) (p i)) ∧
          ∀ᶠ z in 𝓝[≠] (chartAt ℂ (p i) (p i)),
            ξ ((chartAt ℂ (p i)).symm z) / chartFactor M (p i) z =
              v i / (z - chartAt ℂ (p i) (p i)) + h z) →
        v = 0 :=
  ImplicitAtlas.Full.DM.Impl.Deformation.exists_schiffer_points M S hS

end
