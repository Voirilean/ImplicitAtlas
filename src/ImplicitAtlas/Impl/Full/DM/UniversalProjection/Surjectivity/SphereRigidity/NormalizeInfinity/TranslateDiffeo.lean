import ImplicitAtlas.Impl.Full.DM.UniversalProjection.Surjectivity.SphereRigidity.NormalizeInfinity.Chartwise

/-! Translations of the Riemann sphere fixing `∞` are analytic diffeomorphisms
(Miranda, *Algebraic Curves and Riemann Surfaces*, Möbius automorphisms of the projective line).
In the chart `1 / z` the translation by `t` reads `v ↦ v * (1 - t * v)⁻¹`. -/

open scoped Manifold ContDiff Topology
open Filter
open ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.AN.RiemannSphere
open ImplicitAtlas.Full.DM.Impl.UniversalProjection.SphereRigidity.Chartwise

namespace ImplicitAtlas.Full.DM.Impl.UniversalProjection.SphereRigidity

/-- The translation `z ↦ z - t` of the Riemann sphere, fixing `∞`. -/
noncomputable def sphereTranslate (t : ℂ) : RiemannSphere → RiemannSphere :=
  fun x => OnePoint.rec (C := fun _ => RiemannSphere) OnePoint.infty
    (fun z => OnePoint.some (z - t)) x

theorem sphereTranslate_infty (t : ℂ) : sphereTranslate t OnePoint.infty = OnePoint.infty := rfl

theorem sphereTranslate_coe (t z : ℂ) :
    sphereTranslate t (OnePoint.some z) = OnePoint.some (z - t) := rfl

theorem continuous_sphereTranslate (t : ℂ) : Continuous (sphereTranslate t) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  induction x using OnePoint.rec with
  | infty =>
    refine OnePoint.continuousAt_infty'.2 ?_
    have h : Tendsto (fun w : ℂ => w - t) (coclosedCompact ℂ) (coclosedCompact ℂ) := by
      rw [coclosedCompact_eq_cocompact]
      exact (Homeomorph.subRight t).map_cocompact.le
    exact OnePoint.tendsto_coe_infty.comp h
  | coe z =>
    refine OnePoint.continuousAt_coe.2 ?_
    exact (OnePoint.continuous_coe.comp (continuous_id.sub continuous_const)).continuousAt

theorem toC_inv_sphereTranslate_inv (t v : ℂ) :
    toC (inv (sphereTranslate t (inv (OnePoint.some v)))) = v * (1 - t * v)⁻¹ := by
  rw [toC_inv]
  by_cases hv : v = 0
  · subst hv
    rw [inv_coe, if_pos rfl, sphereTranslate_infty, zero_mul]
    show (0 : ℂ)⁻¹ = 0
    exact inv_zero
  · rw [inv_coe, if_neg hv, sphereTranslate_coe]
    show (v⁻¹ - t)⁻¹ = v * (1 - t * v)⁻¹
    have e : v⁻¹ - t = (1 - t * v) * v⁻¹ := by
      rw [sub_mul, one_mul, mul_assoc, mul_inv_cancel₀ hv, mul_one]
    rw [e, mul_inv_rev, _root_.inv_inv]

theorem contMDiff_sphereTranslate (t : ℂ) (n : WithTop ℕ∞) :
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) n (sphereTranslate t) := by
  refine contMDiff_sphere_iff.2 ⟨continuous_sphereTranslate t, ?_, ?_, ?_, ?_⟩
  · intro w _
    show ContDiffAt ℂ n (fun w : ℂ => w - t) w
    exact contDiffAt_id.sub contDiffAt_const
  · intro w hw
    have h : w - t ≠ 0 := fun h => hw (by rw [sphereTranslate_coe, h])
    simp only [toC_inv]
    show ContDiffAt ℂ n (fun w : ℂ => (w - t)⁻¹) w
    exact (contDiffAt_id.sub contDiffAt_const).inv h
  · intro w hw
    have h0 : w ≠ 0 := by
      intro h
      apply hw
      rw [inv_coe, if_pos h, sphereTranslate_infty]
    have e : (fun v : ℂ => toC (sphereTranslate t (inv (OnePoint.some v))))
        =ᶠ[𝓝 w] fun v => v⁻¹ - t := by
      filter_upwards [isOpen_compl_singleton.mem_nhds h0] with v hv
      rw [inv_coe, if_neg (show v ≠ 0 from hv), sphereTranslate_coe]
      rfl
    exact ((contDiffAt_inv ℂ h0).sub contDiffAt_const).congr_of_eventuallyEq e
  · intro w hw
    have h : 1 - t * w ≠ 0 := by
      intro h
      have h0 : w ≠ 0 := by
        intro h0
        rw [h0, mul_zero, sub_zero] at h
        exact one_ne_zero h
      have ht : w⁻¹ = t := by
        have h1 : t * w = 1 := (sub_eq_zero.1 h).symm
        exact inv_eq_of_mul_eq_one_left h1
      apply hw
      rw [inv_coe, if_neg h0, sphereTranslate_coe, ht, sub_self]
    simp only [toC_inv_sphereTranslate_inv]
    exact contDiffAt_id.mul ((contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)).inv h)

/-- Translation by `-t` as an analytic diffeomorphism of the Riemann sphere. -/
noncomputable def translateDiffeo (t : ℂ) :
    RiemannSphere ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ RiemannSphere where
  toFun := sphereTranslate t
  invFun := sphereTranslate (-t)
  left_inv x := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe z =>
      show OnePoint.some (z - t - -t) = OnePoint.some z
      rw [sub_neg_eq_add, sub_add_cancel]
  right_inv x := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe z =>
      show OnePoint.some (z - -t - t) = OnePoint.some z
      rw [sub_neg_eq_add, add_sub_cancel_right]
  contMDiff_toFun := contMDiff_sphereTranslate t ω
  contMDiff_invFun := contMDiff_sphereTranslate (-t) ω

theorem translateDiffeo_apply (t : ℂ) (x : RiemannSphere) :
    translateDiffeo t x = sphereTranslate t x := rfl

theorem translateDiffeo_coe (t z : ℂ) :
    translateDiffeo t (OnePoint.some z) = OnePoint.some (z - t) := rfl

theorem translateDiffeo_infty (t : ℂ) : translateDiffeo t OnePoint.infty = OnePoint.infty := rfl

theorem translateDiffeo_self (t : ℂ) :
    translateDiffeo t (OnePoint.some t) = OnePoint.some 0 := by
  rw [translateDiffeo_coe, sub_self]

end ImplicitAtlas.Full.DM.Impl.UniversalProjection.SphereRigidity
