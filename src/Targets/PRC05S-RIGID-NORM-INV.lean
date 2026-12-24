import ImplicitAtlas.Impl.Full.DM.UniversalProjection.Surjectivity.SphereRigidity.NormalizeInfinity.InvDiffeo

open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full.AN

namespace ImplicitAtlas.Full.DM.Impl.UniversalProjection.SphereRigidity

theorem verify_PRC05S_RIGID_NORM_INV :
    ∃ ψ : RiemannSphere ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ RiemannSphere,
      ψ (OnePoint.some 0) = OnePoint.infty ∧ ψ OnePoint.infty = OnePoint.some 0 :=
  ⟨invDiffeo, invDiffeo_zero, invDiffeo_infty⟩

end ImplicitAtlas.Full.DM.Impl.UniversalProjection.SphereRigidity
