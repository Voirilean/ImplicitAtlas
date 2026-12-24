import ImplicitAtlas.Impl.Full.DM.Deformation.RiemannRoch.Basic

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW

theorem verify_PRC02A1_RR (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M] (D : M →₀ ℤ) :
    FiniteDimensional ℂ (diffSpace M 0 D) ∧ FiniteDimensional ℂ (diffSpace M 1 (fun p => -D p)) ∧
      FiniteDimensional ℂ (diffSpace M 1 0) ∧
      (Module.finrank ℂ (diffSpace M 0 D) : ℤ) - Module.finrank ℂ (diffSpace M 1 (fun p => -D p)) =
        D.sum (fun _ m => m) + 1 - Module.finrank ℂ (diffSpace M 1 0) :=
  ImplicitAtlas.Full.DM.Impl.Deformation.riemannRoch M D

end
