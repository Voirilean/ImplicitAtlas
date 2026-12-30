import Mathlib

noncomputable section
open scoped Topology
open Set Filter TopologicalSpace

namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

namespace Punctures

open Metric
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {r : ℝ}

def shrink (r : ℝ) (x : E) := (r / (1 + ‖x‖)) • x

theorem shrink_cont (r : ℝ) : Continuous (shrink (E := E) r) :=
  (continuous_const.div (continuous_const.add continuous_id.norm)
    (fun x => (show (1:ℝ) + ‖x‖ ≠ 0 by positivity))).smul continuous_id

theorem shrink_mem (hr : 0 < r) (x : E) : shrink r x ∈ ball (0:E) r := by
  rw [mem_ball_zero_iff,shrink,norm_smul,Real.norm_of_nonneg (by positivity),div_mul_eq_mul_div,
    div_lt_iff₀ (by positivity)]
  linarith

theorem shrink_surj (hr : 0 < r) {y : E} (hy : y ∈ ball (0:E) r) :
    shrink r ((r - ‖y‖)⁻¹ • y) = y := by
  have hp := sub_pos.mpr (mem_ball_zero_iff.mp hy)
  rw [shrink,norm_smul,Real.norm_of_nonneg (by positivity),smul_smul]
  have h : r / (1 + (r - ‖y‖)⁻¹ * ‖y‖) * (r - ‖y‖)⁻¹ = 1 := by
    have hn : 0 < 1 + (r - ‖y‖)⁻¹ * ‖y‖ := by positivity
    field_simp
  rw [h,one_smul]

variable {m d : ℕ}
abbrev Coord (m d : ℕ) := (Fin m → ℂ) × (Fin d → ℂ)
def expLast (x : Coord m d) : Coord m d := (x.1,fun i => Complex.exp (x.2 i))

theorem connected (hr : 0 < r) :
    IsPreconnected {y : Coord m d | y ∈ ball 0 r ∧ ∀ i, y.2 i ≠ 0} := by
  have hc : Continuous (expLast (m := m) (d := d)) :=
    continuous_fst.prod_mk (continuous_pi fun i =>
      Complex.continuous_exp.comp ((continuous_apply i).comp continuous_snd))
  have he : {y : Coord m d | y ∈ ball 0 r ∧ ∀ i, y.2 i ≠ 0} =
      Set.range (shrink r ∘ expLast (m := m) (d := d)) := by
    ext y
    constructor
    · rintro ⟨hy,h⟩
      let x := (r - ‖y‖)⁻¹ • y
      have hp := sub_pos.mpr (mem_ball_zero_iff.mp hy)
      have hx : ∀ i, x.2 i ≠ 0 := fun i =>
        smul_ne_zero (inv_ne_zero hp.ne') (h i)
      refine ⟨(x.1,fun i => Complex.log (x.2 i)),?_⟩
      have ha : expLast (x.1,fun i => Complex.log (x.2 i)) = x :=
        Prod.ext rfl (funext fun i => Complex.exp_log (hx i))
      rw [Function.comp_apply,ha]
      exact shrink_surj hr hy
    rintro ⟨x,rfl⟩
    refine ⟨shrink_mem hr _,fun i => ?_⟩
    exact smul_ne_zero (show (r / (1 + ‖expLast x‖)) ≠ 0 by positivity)
      (Complex.exp_ne_zero (x.2 i))
  rw [he]
  exact isPreconnected_range ((shrink_cont r).comp hc)

end Punctures

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
