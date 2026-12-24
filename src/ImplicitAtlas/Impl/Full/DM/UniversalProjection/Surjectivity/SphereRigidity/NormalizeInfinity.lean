import ImplicitAtlas.Impl.Full.DM.UniversalProjection.Surjectivity.SphereRigidity.NormalizeInfinity.InvDiffeo
import ImplicitAtlas.Impl.Full.DM.UniversalProjection.Surjectivity.SphereRigidity.NormalizeInfinity.TranslateDiffeo

/-!
# Moving an arbitrary point of the Riemann sphere to infinity

The identity if the point is already `∞`, and otherwise a translation to `0` followed by inversion
(Miranda, *Algebraic Curves and Riemann Surfaces*, Möbius automorphisms of the projective line).
-/

open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full.AN

namespace ImplicitAtlas.Full.DM.Impl.UniversalProjection.SphereRigidity

theorem sphere_move_to_infty (a : RiemannSphere) :
    ∃ ψ : RiemannSphere ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ RiemannSphere, ψ a = OnePoint.infty := by
  induction a using OnePoint.rec with
  | infty => exact ⟨Diffeomorph.refl 𝓘(ℂ, ℂ) RiemannSphere ω, rfl⟩
  | coe t =>
    refine ⟨(translateDiffeo t).trans invDiffeo, ?_⟩
    show invDiffeo (translateDiffeo t (OnePoint.some t)) = OnePoint.infty
    rw [translateDiffeo_self, invDiffeo_zero]

end ImplicitAtlas.Full.DM.Impl.UniversalProjection.SphereRigidity
