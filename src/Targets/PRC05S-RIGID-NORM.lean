import ImplicitAtlas.Impl.Full.DM.UniversalProjection.Surjectivity.SphereRigidity.NormalizeInfinity

open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full.AN

namespace ImplicitAtlas.Full.DM.Impl.UniversalProjection.SphereRigidity

theorem verify_PRC05S_RIGID_NORM (a : RiemannSphere) :
    ∃ ψ : RiemannSphere ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ RiemannSphere, ψ a = OnePoint.infty :=
  sphere_move_to_infty a

end ImplicitAtlas.Full.DM.Impl.UniversalProjection.SphereRigidity
