import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverSwap

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {ρ r : ℝ} {t s z : ℂ} {e : ℕ}

theorem small_power (hr : r < 1) (h : ‖z‖ < r) (he : 0 < e) :
    ‖z ^ e‖ < r := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  rw [norm_pow,pow_succ]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
    (h.trans hr).le)).trans_lt h

theorem valid_annulus (hr : r < 1) (hρ : 0 < ρ) (hl : ρ < r) (he : 0 < e)
    (ht : t ^ e = s) (hz : ‖t‖ / ρ < ‖z‖) (hw : ‖z‖ < ρ) :
    z ∈ neckDomain s r e := by
  have h₀ := (div_nonneg (norm_nonneg _) hρ.le).trans_lt hz
  have h : ‖t / z‖ < ρ := by
    rw [norm_div,div_lt_iff₀ h₀,mul_comm]
    exact (div_lt_iff₀ hρ).mp hz
  rw [neck_mem (hρ.trans hl),← ht,← div_pow]
  exact ⟨norm_pos_iff.mp h₀,small_power hr (hw.trans hl) he,small_power hr (h.trans hl) he⟩

theorem valid_end (hr : r < 1) (hρ : 0 < ρ) (hl : ρ < r) (he : 0 < e)
    (ht : t ^ e = s) (ht' : ‖t‖ < ρ ^ 2 / 4) (hz : ρ/2 < ‖z‖)
    (hw : ‖z ^ e‖ < r) : z ∈ neckDomain s r e := by
  have h₀ := (half_pos hρ).trans hz
  have h : ‖t / z‖ < ρ := by
    rw [norm_div,div_lt_iff₀ h₀]
    nlinarith [mul_lt_mul_of_pos_left hz hρ]
  rw [neck_mem (hρ.trans hl),← ht,← div_pow]
  exact ⟨norm_pos_iff.mp h₀,hw,small_power hr (h.trans hl) he⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
