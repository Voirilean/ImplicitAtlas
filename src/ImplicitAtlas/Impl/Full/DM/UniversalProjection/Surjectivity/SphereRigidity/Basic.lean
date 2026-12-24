import ImplicitAtlas.Impl.Full.DM.UniversalProjection.Surjectivity.SphereRigidity.AffineClassification
import ImplicitAtlas.Impl.Full.DM.UniversalProjection.Surjectivity.SphereRigidity.NormalizeInfinity

/-!
# Three point rigidity of the Riemann sphere

A holomorphic automorphism of the Riemann sphere fixing three distinct points is the identity
(`Aut(ℙ¹) = PGL₂(ℂ)`; Forster, *Lectures on Riemann Surfaces*; Miranda, *Algebraic Curves and
Riemann Surfaces*).  Move one fixed point to `∞`; the automorphism becomes affine, and an affine
map of `ℂ` with two distinct fixed points is the identity.
-/

open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full.AN

namespace ImplicitAtlas.Full.DM.Impl.UniversalProjection.SphereRigidity

/-- A holomorphic automorphism of the Riemann sphere fixing three distinct points is the
identity. -/
theorem riemannSphere_aut_fix_three
    (φ : RiemannSphere ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ RiemannSphere)
    (a b c : RiemannSphere) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (ha : φ a = a) (hb : φ b = b) (hc : φ c = c) (z : RiemannSphere) :
    φ z = z := by
  obtain ⟨ψ, hψ⟩ := sphere_move_to_infty a
  set χ := (ψ.symm.trans φ).trans ψ with hχ
  have happ : ∀ x, χ (ψ x) = ψ (φ x) := fun x => by
    show ψ (φ (ψ.symm (ψ x))) = ψ (φ x)
    rw [ψ.symm_apply_apply]
  have hinf : χ OnePoint.infty = OnePoint.infty := by
    rw [← hψ, happ, ha]
  obtain ⟨α, β, _, hα⟩ := sphere_aut_fix_infty_affine χ hinf
  have hfin : ∀ x, x ≠ a → φ x = x → ∃ u : ℂ, ψ x = OnePoint.some u ∧ α * u + β = u := by
    intro x hx hfix
    have hne : ψ x ≠ OnePoint.infty := fun h => hx (ψ.injective (h.trans hψ.symm))
    obtain ⟨u, hu⟩ := OnePoint.ne_infty_iff_exists.1 hne
    refine ⟨u, hu.symm, ?_⟩
    have h1 := hα u
    rw [hu, happ, hfix] at h1
    exact OnePoint.coe_injective (h1.symm.trans hu.symm)
  obtain ⟨u, hu, hu'⟩ := hfin b hab.symm hb
  obtain ⟨v, hv, hv'⟩ := hfin c hac.symm hc
  have huv : u ≠ v := fun h =>
    hbc (ψ.injective (hu.trans ((congrArg OnePoint.some h).trans hv.symm)))
  have h1 : α = 1 := by
    have h : (α - 1) * (u - v) = 0 := by linear_combination hu' - hv'
    rcases mul_eq_zero.mp h with h | h
    · exact sub_eq_zero.mp h
    · exact absurd (sub_eq_zero.mp h) huv
  have h2 : β = 0 := by
    rw [h1] at hu'
    linear_combination hu'
  have hid : ∀ x, χ x = x := by
    intro x
    induction x using OnePoint.rec with
    | infty => exact hinf
    | coe w => rw [hα w, h1, h2, one_mul, add_zero]
  have h3 := happ z
  rw [hid] at h3
  exact (ψ.injective h3).symm

end ImplicitAtlas.Full.DM.Impl.UniversalProjection.SphereRigidity
