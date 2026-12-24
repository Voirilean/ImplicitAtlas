import ImplicitAtlas.Impl.Full.DM.UniversalProjection.Surjectivity.SphereGenus.Basic

open scoped Manifold ContDiff Topology

theorem verify_PRC05S_GENUS :
    Module.finrank ℚ (VFC.HQ 1 ImplicitAtlas.Full.AN.RiemannSphere) = 0 :=
  ImplicitAtlas.Full.DM.Impl.UniversalProjection.SphereGenus.riemannSphere_genus_zero