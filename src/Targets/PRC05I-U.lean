import ImplicitAtlas.Specs.Full.GW.MarkedNodes
import ImplicitAtlas.Specs.Full.AN.Floer.CylinderTree
import ImplicitAtlas.Impl.Full.DM.Uniformization.Basic

open scoped Manifold ContDiff
open ImplicitAtlas.Full

theorem verify_PRC05I_U :
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
      [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M],
      Module.finrank ℚ (VFC.HQ 1 M) / 2 = 0 →
        Nonempty (M ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ AN.RiemannSphere) :=
  ImplicitAtlas.Full.DM.Impl.Uniformization.genusZeroUniformization
