import ImplicitAtlas.Impl.Full.DM.UniversalProjection.Surjectivity.SphereRigidity.AffineClassification

open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full.AN

namespace ImplicitAtlas.Full.DM.Impl.UniversalProjection.SphereRigidity

theorem verify_PRC05S_RIGID_AFFINE (φ : RiemannSphere ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ RiemannSphere) (h_infty : φ OnePoint.infty = OnePoint.infty) :
    ∃ α β : ℂ, α ≠ 0 ∧ ∀ z : ℂ, φ (OnePoint.some z) = OnePoint.some (α * z + β) :=
  sphere_aut_fix_infty_affine φ h_infty

end ImplicitAtlas.Full.DM.Impl.UniversalProjection.SphereRigidity
