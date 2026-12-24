import ImplicitAtlas.Impl.Full.DM.HolomorphicFlowOrbit.ConnectedPuncture.Basic

open scoped Manifold ContDiff Topology QuotientAddGroup

theorem verify_PRC05E_ORBIT_CONN (K : Type) [TopologicalSpace K] [T2Space K] [CompactSpace K]
    [ConnectedSpace K] [Nonempty K] [ChartedSpace ℂ K] [IsManifold 𝓘(ℂ, ℂ) ω K]
    (F : Set K) (hF : F.Finite) : IsConnected (Fᶜ) :=
  ImplicitAtlas.Full.DM.Impl.HolomorphicFlowOrbit.isConnected_compl_finite K F hF
