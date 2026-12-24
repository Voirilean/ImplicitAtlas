import ImplicitAtlas.Impl.Full.DM.UniversalProjection.Surjectivity.SphereRigidity.NormalizeInfinity.TranslateDiffeo

open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full.AN

namespace ImplicitAtlas.Full.DM.Impl.UniversalProjection.SphereRigidity

theorem verify_PRC05S_RIGID_NORM_TRANS (t : ℂ) :
    ∃ ψ : RiemannSphere ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ RiemannSphere,
      ψ (OnePoint.some t) = OnePoint.some 0 ∧ ψ OnePoint.infty = OnePoint.infty :=
  ⟨translateDiffeo t, translateDiffeo_self t, translateDiffeo_infty t⟩

end ImplicitAtlas.Full.DM.Impl.UniversalProjection.SphereRigidity
