import ImplicitAtlas.Impl.Full.DM.UniversalProjection.Surjectivity.SphereRigidity.InfinityCoordinates

/-!
# Automorphisms of the Riemann sphere fixing infinity are affine

Forster, *Lectures on Riemann Surfaces*: the finite coordinate of such an automorphism is entire
with a simple pole at infinity, so its difference quotient at `0` is constant by Liouville.
-/

open scoped Manifold ContDiff Topology
open Filter
open ImplicitAtlas.Full.AN

namespace ImplicitAtlas.Full.DM.Impl.UniversalProjection.SphereRigidity

theorem sphere_aut_fix_infty_affine
    (φ : RiemannSphere ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ RiemannSphere)
    (h_infty : φ OnePoint.infty = OnePoint.infty) :
    ∃ α β : ℂ, α ≠ 0 ∧ ∀ z : ℂ, φ (OnePoint.some z) = OnePoint.some (α * z + β) := by
  obtain ⟨hf, d, hd, hder⟩ := sphere_aut_infinity_coordinates φ h_infty
  set f : ℂ → ℂ := fun z => RiemannSphere.toC (φ (OnePoint.some z)) with hfdef
  have val : ∀ z : ℂ, φ (OnePoint.some z) = OnePoint.some (f z) := by
    intro z
    have ne : φ (OnePoint.some z) ≠ OnePoint.infty := fun h =>
      OnePoint.coe_ne_infty z (φ.injective (h.trans h_infty.symm))
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 ne
    show _ = OnePoint.some (RiemannSphere.toC (φ (OnePoint.some z)))
    rw [← hw]
    rfl
  set h : ℂ → ℂ := fun w => RiemannSphere.chartInf (φ (RiemannSphere.chartInf.symm w)) with hhdef
  have h0 : h 0 = 0 := by
    have e : RiemannSphere.chartInf.symm 0 = OnePoint.infty := by
      rw [RiemannSphere.chartInf_symm_apply, RiemannSphere.inv_coe, if_pos rfl]
    show RiemannSphere.chartInf (φ (RiemannSphere.chartInf.symm 0)) = 0
    rw [e, h_infty, RiemannSphere.chartInf_apply, RiemannSphere.inv_infty, RiemannSphere.toC_coe]
  have hw : ∀ w : ℂ, w ≠ 0 → h w = (f w⁻¹)⁻¹ := by
    intro w hw
    show RiemannSphere.chartInf (φ (RiemannSphere.chartInf.symm w)) = _
    rw [RiemannSphere.chartInf_symm_apply, RiemannSphere.inv_coe, if_neg hw, val w⁻¹,
      RiemannSphere.chartInf_apply, RiemannSphere.inv_coe]
    split_ifs with h1
    · rw [h1, inv_zero]
      rfl
    · rfl
  have ne0 : ∀ᶠ z : ℂ in cocompact ℂ, z ≠ 0 := by
    rw [← Metric.cobounded_eq_cocompact]
    filter_upwards [Bornology.isBounded_singleton (x := (0:ℂ))] with z hz
    exact hz
  have inv0 : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · rw [← Metric.cobounded_eq_cocompact]
      exact tendsto_inv₀_cobounded
    · filter_upwards [ne0] with z hz
      exact inv_ne_zero hz
  have lim1 : Tendsto (fun z => z / f z) (cocompact ℂ) (𝓝 d) := by
    refine ((hasDerivAt_iff_tendsto_slope.1 hder).comp inv0).congr' ?_
    filter_upwards [ne0] with z hz
    show slope h 0 z⁻¹ = z / f z
    rw [slope_def_field, h0, sub_zero, sub_zero, hw _ (inv_ne_zero hz), inv_inv, inv_div_inv]
  have lim2 : Tendsto (fun z => f z / z) (cocompact ℂ) (𝓝 d⁻¹) :=
    (lim1.inv₀ hd).congr fun z => inv_div _ _
  have lim3 : Tendsto (dslope f 0) (cocompact ℂ) (𝓝 d⁻¹) := by
    have t : Tendsto (fun z => f z / z - f 0 * z⁻¹) (cocompact ℂ) (𝓝 (d⁻¹ - f 0 * 0)) :=
      lim2.sub ((inv0.mono_right nhdsWithin_le_nhds).const_mul _)
    rw [mul_zero, sub_zero] at t
    refine t.congr' ?_
    filter_upwards [ne0] with z hz
    rw [dslope_of_ne _ hz, slope_def_field, sub_zero, sub_div, div_eq_mul_inv (f 0)]
  have dg : Differentiable ℂ (dslope f 0) :=
    differentiableOn_univ.1 ((Complex.differentiableOn_dslope univ_mem).2 hf.differentiableOn)
  refine ⟨d⁻¹, f 0, inv_ne_zero hd, fun z => ?_⟩
  rw [val z]
  refine congrArg _ ?_
  have key := sub_smul_dslope f 0 z
  rw [dg.apply_eq_of_tendsto_cocompact z lim3, sub_zero, smul_eq_mul] at key
  linear_combination (-1 : ℂ) * key

end ImplicitAtlas.Full.DM.Impl.UniversalProjection.SphereRigidity
