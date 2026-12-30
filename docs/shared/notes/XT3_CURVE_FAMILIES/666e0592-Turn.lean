import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Bidisc

/-! The changed bidisc preserves the singular locus and covers exactly the intended fibres. -/
noncomputable section
open Set Metric Filter
open scoped Topology ContDiff
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Shrink

open Interpolation
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {A B : ℂ × V → ℂ} {R r s : ℝ} {v : V}

def factor (A B : ℂ × V → ℂ) (v : V) := (1-A (0,v))*(1-B (0,v))

theorem multiplier_ne (ha : unitOn s A v) (hb : unitOn s B v) (hs : 0 < s) :
    factor A B v ≠ 0 :=
  mul_ne_zero (sub_ne_zero.mpr (ha _ (mem_ball_self hs)).2.symm)
    (sub_ne_zero.mpr (hb _ (mem_ball_self hs)).2.symm)

theorem turn_product (ha : unitOn s A v) (hb : unitOn s B v) {x y : ℂ}
    (hx : ‖x‖ < s) (hy : ‖y‖ < s) :
    action A B x y v * action B A y x v = x*y*factor A B v :=
  BranchUnit.prod (fun z => A (z,v)) (fun z => B (z,v)) x y
    (ha x (mem_ball_zero_iff.mpr hx)).2 (hb y (mem_ball_zero_iff.mpr hy)).2

theorem action_zero (ha : unitOn s A v) (hb : unitOn s B v) (hs : 0 < s) {x y : ℂ}
    (hx : ‖x‖ < s) (hy : ‖y‖ < s) :
    action A B x y v = 0 ↔ x = 0 :=
  BranchUnit.zero (fun z => A (z,v)) (fun z => B (z,v)) x y
    (ha x (mem_ball_zero_iff.mpr hx)).2 (hb y (mem_ball_zero_iff.mpr hy)).2
    (hb 0 (mem_ball_self hs)).2

theorem usable.onto (h : usable r s A B v) (hs : 0 < s)
    {x y t : ℂ} (hx : ‖x‖ < r) (hy : ‖y‖ < r) (he : x*y = t*factor A B v) :
    ∃ u w : ℂ, ‖u‖ < s ∧ ‖w‖ < s ∧ u*w = t ∧ action A B u w v = x ∧ action B A w u v = y := by
  obtain ⟨⟨u,w⟩,hw,ht⟩ := h.2.2.2 (x,y) (ball_pair.mpr
    ⟨mem_ball_zero_iff.mpr hx,mem_ball_zero_iff.mpr hy⟩)
  obtain ⟨hu,hw⟩ := ball_pair.mp hw
  have hu' : ‖u‖ < s := mem_ball_zero_iff.mp hu
  have hw' : ‖w‖ < s := mem_ball_zero_iff.mp hw
  have hh : (action A B u w v,action B A w u v) = (x,y) := ht
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj hh
  refine ⟨u,w,hu',hw',mul_right_cancel₀ (multiplier_ne h.1 h.2.1 hs) ?_,h₁,h₂⟩
  rw [← turn_product h.1 h.2.1 hu' hw',h₁,h₂,he]

theorem usable.inj (h : usable r s A B v) {x y u w : ℂ}
    (hx : ‖x‖ < s) (hy : ‖y‖ < s) (hu : ‖u‖ < s) (hw : ‖w‖ < s)
    (h₁ : action A B x y v = action A B u w v)
    (h₂ : action B A y x v = action B A w u v) : x = u ∧ y = w := by
  have hxy : (x,y) ∈ ball (0 : ℂ × ℂ) s := ball_pair.mpr
    ⟨mem_ball_zero_iff.mpr hx,mem_ball_zero_iff.mpr hy⟩
  have huw : (u,w) ∈ ball (0 : ℂ × ℂ) s := ball_pair.mpr
    ⟨mem_ball_zero_iff.mpr hu,mem_ball_zero_iff.mpr hw⟩
  have he : (x,y) = (u,w) := h.2.2.1 hxy huw (Prod.ext h₁ h₂)
  exact Prod.mk.inj he

theorem action_fixed (ha : regular R A) (hb : regular R B) (hr : 0 < R)
    {x y : ℂ} (hx : ‖x‖ < R) (hy : ‖y‖ < R) : action A B x y 0 = x :=
  congrArg Prod.fst (fixed ha hb hr (p := (x,y))
    (ball_pair.mpr ⟨mem_ball_zero_iff.mpr hx,mem_ball_zero_iff.mpr hy⟩))

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Shrink
