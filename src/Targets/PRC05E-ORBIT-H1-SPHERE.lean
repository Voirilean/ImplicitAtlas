import ImplicitAtlas.Impl.Full.DM.HolomorphicFlowOrbit.H1Sphere.Basic

open scoped Manifold ContDiff Topology QuotientAddGroup

theorem verify_PRC05E_ORBIT_H1_SPHERE (X : Type) [TopologicalSpace X] (e : X ≃ₜ OnePoint ℂ) :
    Module.finrank ℚ (VFC.HQ 1 X) = 0 :=
  ImplicitAtlas.Full.DM.Impl.HolomorphicFlowOrbit.finrank_H1_onePoint X e
