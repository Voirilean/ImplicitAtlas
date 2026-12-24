import ImplicitAtlas.Impl.Full.DM.UniversalProjection.Surjectivity.SphereRigidity.NormalizeInfinity.Chartwise

/-! The inversion `z ↦ 1 / z` of the Riemann sphere is a holomorphic automorphism exchanging
`0` and `∞` (Miranda, *Algebraic Curves and Riemann Surfaces*, automorphisms of the projective
line). -/

open scoped Manifold ContDiff Topology
open Filter
open ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.AN.RiemannSphere

noncomputable section
namespace ImplicitAtlas.Full.DM.Impl.UniversalProjection.SphereRigidity

theorem contMDiff_inv (n : WithTop ℕ∞) :
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) n RiemannSphere.inv := by
  rw [Chartwise.contMDiff_sphere_iff]
  have hA : ∀ w : ℂ, w ≠ 0 →
      ContDiffAt ℂ n (fun w => toC (RiemannSphere.inv (OnePoint.some w))) w := by
    intro w hw
    refine (contDiffAt_inv ℂ hw).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hw] with v hv
    rw [RiemannSphere.inv_coe, if_neg (show v ≠ 0 from hv)]
    rfl
  have hid : ∀ w : ℂ, ContDiffAt ℂ n
      (fun w => toC (RiemannSphere.inv (RiemannSphere.inv (OnePoint.some w)))) w := by
    intro w
    simp only [RiemannSphere.inv_inv, toC_coe]
    exact contDiffAt_id
  refine ⟨RiemannSphere.continuous_inv, fun w hw => hA w ?_, fun w _ => hid w,
    fun w _ => hid w, fun w hw => ?_⟩
  · rintro rfl
    exact hw (by rw [RiemannSphere.inv_coe, if_pos rfl])
  · simp only [RiemannSphere.inv_inv]
    refine hA w ?_
    rintro rfl
    rw [RiemannSphere.inv_inv] at hw
    exact hw rfl

/-- The inversion of the sphere as a holomorphic diffeomorphism. -/
def invDiffeo : RiemannSphere ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ RiemannSphere where
  toEquiv := RiemannSphere.invHomeo.toEquiv
  contMDiff_toFun := contMDiff_inv ω
  contMDiff_invFun := contMDiff_inv ω

theorem invDiffeo_apply (x : RiemannSphere) : invDiffeo x = RiemannSphere.inv x := rfl

theorem invDiffeo_zero : invDiffeo (OnePoint.some 0) = OnePoint.infty := by
  rw [invDiffeo_apply, RiemannSphere.inv_coe, if_pos rfl]

theorem invDiffeo_infty : invDiffeo OnePoint.infty = OnePoint.some 0 := rfl

end ImplicitAtlas.Full.DM.Impl.UniversalProjection.SphereRigidity
