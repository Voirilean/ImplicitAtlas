import ImplicitAtlas.Impl.Full.DM.Deformation.RiemannRoch.Base.Basic

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full.DM

theorem verify_PRC02A1_RR_BASE (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M] :
    FiniteDimensional ℂ (diffSpace M 0 (0 : M → ℤ)) ∧
      Module.finrank ℂ (diffSpace M 0 (0 : M → ℤ)) = 1 ∧
      FiniteDimensional ℂ (diffSpace M 1 (0 : M → ℤ)) :=
  ImplicitAtlas.Full.DM.Impl.Deformation.RiemannRoch.riemannRoch_base M
