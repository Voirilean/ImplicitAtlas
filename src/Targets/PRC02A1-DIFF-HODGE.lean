import ImplicitAtlas.Impl.Full.DM.HodgeRep.Basic

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.DM.Impl.RiemannPeriods

theorem verify_PRC02A1_DIFF_HODGE (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M] (K : Cocycle M) :
    ∃ q ∈ diffSpace M 1 0, ∃ G : K.ι → M → ℝ,
      (∀ i, ∀ x ∈ K.U i, ∃ H : ℂ → ℂ, AnalyticAt ℂ H (chartAt ℂ x x) ∧
        ∀ᶠ z in 𝓝 (chartAt ℂ x x), deriv H z = q ((chartAt ℂ x).symm z) * chartFactor M x z ∧
          G i ((chartAt ℂ x).symm z) = (H z).re) ∧
      ∀ i j, ∀ x ∈ K.U i ∩ K.U j, G i x - G j x = K.b i j x :=
  ImplicitAtlas.Full.DM.Impl.HodgeRep.holomorphicRepresentative M K

end
