import Mathlib

/-! A rational change of coordinates near a node.  Its two axis maps
are prescribed independently. Clearing denominators gives polynomial
equations in the branch fields for the Cousin iteration. -/
noncomputable section
open Set Metric Filter
open scoped Topology ContDiff
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BranchUnit

def X (A B : ℂ → ℂ) (x y : ℂ) : ℂ := x * ((1 - A x) * (1 - B 0) / (1 - B y))
def c (A B : ℂ → ℂ) : ℂ := (1 - A 0) * (1 - B 0)

theorem prod (A B : ℂ → ℂ) (x y : ℂ) (hx : A x ≠ 1) (hy : B y ≠ 1) :
    X A B x y * X B A y x = x*y*c A B := by
  unfold X c
  field_simp [sub_ne_zero.mpr hx.symm,sub_ne_zero.mpr hy.symm]
  ring

theorem zero (A B : ℂ → ℂ) (x y : ℂ)
    (ha : A x ≠ 1) (hb : B y ≠ 1) (h0 : B 0 ≠ 1) :
    X A B x y = 0 ↔ x = 0 := by
  simp [X, sub_ne_zero.mpr ha.symm, sub_ne_zero.mpr hb.symm, sub_ne_zero.mpr h0.symm]

theorem axis (A B : ℂ → ℂ) (x : ℂ) (h : B 0 ≠ 1) :
    X A B x 0 = x - x * A x := by
  unfold X
  rw [mul_div_cancel_right₀ _ (sub_ne_zero.mpr h.symm)]
  ring

theorem match_iff (A B : ℂ → ℂ) (x y w : ℂ) (h : B y ≠ 1) :
    w = X A B x y ↔
      (w - x + x * A x) * (1 - B 0) + w * (B 0 - B y) = 0 := by
  unfold X
  rw [← mul_div_assoc,eq_div_iff (sub_ne_zero.mpr h.symm),← sub_eq_zero]
  ring_nf

theorem recover_second (A B : ℂ → ℂ) (x y w z : ℂ)
    (ha : A x ≠ 1) (hb : B y ≠ 1) (h0 : B 0 ≠ 1)
    (hx : x ≠ 0) (hw : w = X A B x y) (hs : w*z = x*y*c A B) :
    z = X B A y x := by
  subst w
  exact mul_left_cancel₀ (mt (zero A B x y ha hb h0).mp hx) (hs.trans (prod A B x y ha hb).symm)

theorem factor (u : ℂ → ℂ) (hu : u 0 = 0) (x : ℂ) : x * dslope u 0 x = u x := by
  simpa [hu, smul_eq_mul] using sub_smul_dslope u 0 x

theorem slope_analytic {r : ℝ} (hr : 0 < r) {u : ℂ → ℂ}
    (hu : DifferentiableOn ℂ u (ball 0 r)) : AnalyticOnNhd ℂ (dslope u 0) (ball 0 r) := by
  intro x hx
  exact ((Complex.differentiableOn_dslope (ball_mem_nhds _ hr)).mpr hu).analyticAt
    (isOpen_ball.mem_nhds hx)

theorem axis_field (u : ℂ → ℂ) (hu : u 0 = 0) (B : ℂ → ℂ) (x t : ℂ) (h : B 0 ≠ 1) :
    X (fun z => t * dslope u 0 z) B x 0 = x - t * u x := by
  rw [axis _ _ _ h,mul_left_comm x t, factor u hu]

theorem in_family (u v : ℂ → ℂ) (hu : u 0 = 0) (x : ℂ) :
    HasDerivAt (fun t => X (fun z => t * dslope u 0 z) (fun z => t * dslope v 0 z) x 0)
      (-u x) 0 := by
  have h : HasDerivAt (fun t : ℂ => x - t * u x) (-u x) 0 := by
    simpa using ((hasDerivAt_id' (𝕜 := ℂ) (0 : ℂ)).mul_const (u x)).const_sub x
  apply h.congr_of_eventuallyEq
  have h0 : ∀ᶠ t in 𝓝 (0 : ℂ), t * dslope v 0 0 ≠ 1 :=
    (continuousAt_id.mul continuousAt_const).eventually_ne (by simp)
  exact h0.mono fun t ht => axis_field u hu _ x t ht

theorem slope_bound {r M : ℝ} {u : ℂ → ℂ} (hu : u 0 = 0)
    (hd : DifferentiableOn ℂ u (ball 0 r)) (hb : ∀ x ∈ ball (0 : ℂ) r, ‖u x‖ ≤ M)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) r) : ‖dslope u 0 z‖ ≤ M / r := by
  have hr := dist_nonneg.trans_lt (mem_ball.mp hz)
  apply le_of_forall_pos_le_add
  intro ε hε
  have hm : MapsTo u (ball 0 r) (ball (u 0) (M + ε * r)) := by
    intro x hx
    rw [mem_ball,hu,dist_zero_right]
    exact (hb _ hx).trans_lt (lt_add_of_pos_right _ (by positivity))
  simpa [add_div,mul_div_cancel_right₀ ε hr.ne'] using
    Complex.norm_dslope_le_div_of_mapsTo_ball hd hm hz

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BranchUnit
