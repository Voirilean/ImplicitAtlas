import ImplicitAtlas.Impl.Full.DM.HolomorphicFlowOrbit.ConnectedPuncture.LocalDisc

open scoped Manifold ContDiff Topology

theorem verify_PRC05E_ORBIT_CONN_DISC {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M]
    (p : M) (W : Set M) (hW : IsOpen W) (hpW : p ∈ W) :
    ∃ D : Set M, IsOpen D ∧ p ∈ D ∧ D ⊆ W ∧ IsConnected (D \ {p}) :=
  ImplicitAtlas.Full.DM.Impl.HolomorphicFlowOrbit.ConnectedPuncture.LocalDisc.exists_punctured_disc
    p W hW hpW
