import ImplicitAtlas.Impl.Full.DM.UniversalProjection.Surjectivity.SphereRigidity.NormalizeInfinity.Chartwise

open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full.AN

namespace ImplicitAtlas.Full.DM.Impl.UniversalProjection.SphereRigidity

theorem verify_PRC05S_RIGID_NORM_CHART {n : WithTop ℕ∞} {f : RiemannSphere → RiemannSphere} :
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) n f ↔
      Continuous f ∧
      (∀ w : ℂ, f (OnePoint.some w) ≠ OnePoint.infty →
        ContDiffAt ℂ n (fun w => RiemannSphere.toC (f (OnePoint.some w))) w) ∧
      (∀ w : ℂ, f (OnePoint.some w) ≠ OnePoint.some 0 →
        ContDiffAt ℂ n (fun w => RiemannSphere.toC (RiemannSphere.inv (f (OnePoint.some w)))) w) ∧
      (∀ w : ℂ, f (RiemannSphere.inv (OnePoint.some w)) ≠ OnePoint.infty →
        ContDiffAt ℂ n (fun w => RiemannSphere.toC (f (RiemannSphere.inv (OnePoint.some w)))) w) ∧
      (∀ w : ℂ, f (RiemannSphere.inv (OnePoint.some w)) ≠ OnePoint.some 0 →
        ContDiffAt ℂ n (fun w =>
          RiemannSphere.toC (RiemannSphere.inv (f (RiemannSphere.inv (OnePoint.some w))))) w) :=
  ImplicitAtlas.Full.DM.Impl.UniversalProjection.SphereRigidity.Chartwise.contMDiff_sphere_iff

end ImplicitAtlas.Full.DM.Impl.UniversalProjection.SphereRigidity
