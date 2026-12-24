import ImplicitAtlas.Impl.Full.DM.HolomorphicFlowOrbit.ConnectedPuncture.PunctureTopology

open scoped Topology

theorem verify_PRC05E_ORBIT_CONN_TOPO {X : Type} [TopologicalSpace X] [T1Space X]
    {Y D : Set X} {p : X} (hY : IsConnected Y) (hYopen : IsOpen Y) (hp : p ∈ Y) (hD : IsOpen D)
    (hpD : p ∈ D) (hsub : D \ {p} ⊆ Y) (hDp : IsConnected (D \ {p})) : IsConnected (Y \ {p}) :=
  ImplicitAtlas.Full.DM.Impl.HolomorphicFlowOrbit.ConnectedPuncture.PunctureTopology.isConnected_diff_singleton
    hY hYopen hp hD hpD hsub hDp
