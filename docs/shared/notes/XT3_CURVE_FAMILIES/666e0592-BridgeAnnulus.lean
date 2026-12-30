import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Assembly.Fibres

/-! The coordinate on a neck and its reciprocal in the opposite branch.
Write z = a w in the part carried by the new sphere. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.Setup
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Bridge

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily
namespace Ann
variable {r : ℝ} {s z x y a b : ℂ}

def neck (r : ℝ) (s z : ℂ) : Prop := z ≠ 0 ∧ ‖z‖ < r ∧ ‖s / z‖ < r
def core (r : ℝ) (w : ℂ) : Prop := r / 2 < ‖w‖ ∧ r / 2 < ‖w⁻¹‖

theorem neck_iff (hr : 0 < r) :
    neck r s z ↔ ‖s‖ / r < ‖z‖ ∧ ‖z‖ < r := by
  constructor
  · rintro ⟨h0,h₁,h₂⟩
    rw [norm_div,div_lt_iff₀ (norm_pos_iff.mpr h0),mul_comm] at h₂
    exact ⟨(div_lt_iff₀ hr).mpr h₂,h₁⟩
  rintro ⟨h,h'⟩
  have hz : 0 < ‖z‖ := lt_of_le_of_lt (div_nonneg (norm_nonneg _) hr.le) h
  refine ⟨norm_pos_iff.mp hz,h',?_⟩
  rw [norm_div,div_lt_iff₀ hz,mul_comm]
  exact (div_lt_iff₀ hr).mp h

theorem core_ne (hr : 0 < r) (hz : core r z) : z ≠ 0 :=
  norm_pos_iff.mp (lt_trans (half_pos hr) hz.1)

theorem mul_small (hr : 0 < r) (ha : ‖a‖ < r ^ 2 / 4) (hz : r / 2 < ‖z⁻¹‖) :
    ‖a * z‖ < r / 2 := by
  rw [norm_mul]
  have h : 0 < ‖z‖ := norm_pos_iff.mpr (by
    intro e
    rw [e,inv_zero,norm_zero] at hz
    linarith)
  rw [norm_inv,← one_div,lt_div_iff₀ h] at hz
  calc
    _ < r ^ 2 / 4 * ‖z‖ := mul_lt_mul_of_pos_right ha h
    _ = (r / 2) * (r / 2 * ‖z‖) := by ring
    _ < r / 2 := mul_lt_of_lt_one_right (half_pos hr) hz

theorem core_to_neck (hr : 0 < r) (ha : ‖a‖ < r ^ 2 / 4) (hb : ‖b‖ < r ^ 2 / 4)
    (ha0 : a ≠ 0) (hz : core r z) : neck r (a*b) (a*z) := by
  have h₀ := core_ne hr hz
  refine ⟨mul_ne_zero ha0 h₀,lt_trans (mul_small hr ha hz.2) (half_lt_self hr),?_⟩
  rw [mul_div_mul_left _ _ ha0,div_eq_mul_inv]
  exact lt_trans (mul_small hr hb (by rw [inv_inv];exact hz.1)) (half_lt_self hr)

theorem left_to_neck (hr : 0 < r) (hr' : r < 1) (hb : ‖b‖ < r ^ 2 / 4)
    (hz : neck r a z) : neck r (a*b) z := by
  refine ⟨hz.1,hz.2.1,?_⟩
  have h : ‖b‖ < 1 := by nlinarith
  rw [mul_comm,mul_div_assoc,norm_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) h.le) hz.2.2

theorem right_to_neck (hr : 0 < r) (hr' : r < 1) (ha : ‖a‖ < r ^ 2 / 4)
    (ha0 : a ≠ 0) (hz : neck r b z) : neck r (a*b) (a*z) := by
  have h : ‖a‖ < 1 := by nlinarith
  refine ⟨mul_ne_zero ha0 hz.1,?_,?_⟩
  · rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) h.le) hz.2.1
  rw [mul_div_mul_left _ _ ha0]
  exact hz.2.2
end Ann

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Bridge

