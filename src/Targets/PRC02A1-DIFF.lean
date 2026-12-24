import ImplicitAtlas.Impl.Full.DM.Deformation.Differentials.Basic

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW

theorem verify_PRC02A1_DIFF (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M] :
    FiniteDimensional ℂ (diffSpace M 1 0) ∧
      Module.finrank ℚ (VFC.HQ 1 M) = 2 * Module.finrank ℂ (diffSpace M 1 0) :=
  ImplicitAtlas.Full.DM.Impl.Deformation.holDiff_finrank M

end
