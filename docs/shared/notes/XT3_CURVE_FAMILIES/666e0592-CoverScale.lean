import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverRechart

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

namespace Rechart

def scale (z a : ℂ) (ha : a ≠ 0) : ℂ ≃ₜ ℂ where
  toFun w := (w-z) / a
  invFun w := w*a + z
  left_inv w := by dsimp only;rw [div_mul_cancel₀ _ ha,sub_add_cancel]
  right_inv w := by dsimp only;rw [add_sub_cancel_right,mul_div_cancel_right₀ _ ha]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

variable {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsManifold 𝓘(ℂ,ℂ) ω T]

theorem small_chart {U : Set T} {x : T} (hu : U ∈ 𝓝 x) {ρ : ℝ} (hr : 0 < ρ) :
    ∃ e : PartialHomeomorph T ℂ, compatible e ∧ x ∈ e.source ∧ e x = 0 ∧
      Metric.closedBall 0 ρ ⊆ e.target ∧ e.symm '' Metric.closedBall 0 ρ ⊆ U := by
  let c := chartAt ℂ x
  have hx : x ∈ c.source := mem_chart_source ℂ x
  have h0 := c.map_source hx
  have hv : c.target ∩ c.symm ⁻¹' U ∈ 𝓝 (c x) :=
    inter_mem (c.open_target.mem_nhds h0)
      ((c.continuousAt_symm h0).preimage_mem_nhds (by rw [c.left_inv hx];exact hu))
  obtain ⟨r,hr',hsub⟩ := Metric.mem_nhds_iff.mp hv
  let a : ℂ := ↑(r / (2*ρ))
  have ha : 0 < r / (2*ρ) := by positivity
  have hn : a ≠ 0 := by unfold a;exact_mod_cast ha.ne'
  let f := scale (c x) a hn
  let e := c.transHomeomorph f
  have hs : ∀ z ∈ Metric.closedBall (0 : ℂ) ρ, f.symm z ∈ c.target ∩ c.symm ⁻¹' U := by
    intro z hz
    apply hsub
    rw [Metric.mem_ball,dist_eq_norm]
    change ‖z*a + c x - c x‖ < r
    rw [add_sub_cancel_right,norm_mul,show ‖a‖ = r / (2*ρ) from
      (Complex.norm_real _).trans (Real.norm_of_nonneg ha.le)]
    refine (mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp hz) ha.le).trans_lt ?_
    have he : ρ * (r/(2*ρ)) = r/2 := by field_simp;ring
    linarith
  refine ⟨e,?_,hx,?_,fun z hz => (hs z hz).1,?_⟩
  · constructor
    · intro y hy
      have h : ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω f (c y) :=
        contMDiffAt_iff_contDiffAt.mpr (by
          change ContDiffAt ℂ ω (fun w : ℂ => (w - c x) / a) _
          simp only [div_eq_mul_inv]
          exact (contDiffAt_id.sub contDiffAt_const).mul contDiffAt_const)
      exact (h.comp y ((contMDiffOn_chart (I := 𝓘(ℂ,ℂ)) (n := ω) (x := x)).contMDiffAt
        (c.open_source.mem_nhds hy))).contMDiffWithinAt
    intro z hz
    have h : ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω f.symm z :=
      contMDiffAt_iff_contDiffAt.mpr ((contDiffAt_id.mul contDiffAt_const).add contDiffAt_const)
    have hh := (contMDiffOn_chart_symm (I := 𝓘(ℂ,ℂ)) (n := ω) (x := x)).contMDiffAt
      (c.open_target.mem_nhds (show f.symm z ∈ c.target from hz))
    exact (hh.comp z h).contMDiffWithinAt
  · change (c x - c x) / a = 0
    rw [sub_self,zero_div]
  rintro _ ⟨z,hz,rfl⟩
  exact (hs z hz).2

end Rechart

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
