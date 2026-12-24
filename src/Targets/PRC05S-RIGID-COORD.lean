import ImplicitAtlas.Impl.Full.DM.UniversalProjection.Surjectivity.SphereRigidity.InfinityCoordinates

open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full.AN

namespace ImplicitAtlas.Full.DM.Impl.UniversalProjection.SphereRigidity

theorem verify_PRC05S_RIGID_COORD (φ : RiemannSphere ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ RiemannSphere) (h_infty : φ OnePoint.infty = OnePoint.infty) :
    Differentiable ℂ (fun z : ℂ => RiemannSphere.toC (φ (OnePoint.some z))) ∧
      ∃ d : ℂ, d ≠ 0 ∧ HasDerivAt
        (fun w : ℂ => RiemannSphere.chartInf (φ (RiemannSphere.chartInf.symm w))) d 0 :=
  sphere_aut_infinity_coordinates φ h_infty

end ImplicitAtlas.Full.DM.Impl.UniversalProjection.SphereRigidity
