import ImplicitAtlas.Impl.Full.DM.HolomorphicFlowOrbit.SurfaceTopology.Basic

open scoped Manifold ContDiff Topology QuotientAddGroup

theorem verify_PRC05E_ORBIT_TOPO (K : Type) [TopologicalSpace K] [T2Space K] [CompactSpace K]
    [ConnectedSpace K] [ChartedSpace ℂ K] [IsManifold 𝓘(ℂ, ℂ) ω K] (F : Set K) (hF : F.Finite) :
    (((Fᶜ : Set K) ≃ₜ ℂ) → (∃ p : K, F = {p}) ∧ Module.finrank ℚ (VFC.HQ 1 K) = 0) ∧
    (((Fᶜ : Set K) ≃ₜ ℂˣ) → (∃ p q : K, p ≠ q ∧ F = {p, q}) ∧ Module.finrank ℚ (VFC.HQ 1 K) = 0) :=
  ⟨fun e => ImplicitAtlas.Full.DM.Impl.HolomorphicFlowOrbit.surface_plane_case K F hF e, fun e => ImplicitAtlas.Full.DM.Impl.HolomorphicFlowOrbit.surface_cylinder_case K F hF e⟩
