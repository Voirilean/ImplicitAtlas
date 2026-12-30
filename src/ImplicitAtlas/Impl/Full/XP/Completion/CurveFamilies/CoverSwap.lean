import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverCylinder

noncomputable section
open scoped Topology Real
open Set Filter TopologicalSpace
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {s t : ℂ} {r : ℝ} {e : ℕ}

def neckDomain (s : ℂ) (r : ℝ) (e : ℕ) : Set ℂ :=
  rootDomain e (ringDomain (‖s‖ / r) r)

theorem neck_mem {z : ℂ} (hr : 0 < r) :
    z ∈ neckDomain s r e ↔ z ≠ 0 ∧ ‖z ^ e‖ < r ∧ ‖s / (z ^ e)‖ < r := by
  have h : ∀ z : ℂ, z ≠ 0 → (‖s‖ / r < ‖z ^ e‖ ↔ ‖s / (z ^ e)‖ < r) := by
    intro w hw
    rw [norm_div,div_lt_iff₀ hr,div_lt_iff₀ (norm_pos_iff.mpr (pow_ne_zero e hw)),mul_comm]
  exact ⟨fun hz => ⟨hz.1,hz.2.2,(h z hz.1).mp hz.2.1⟩,
    fun hz => ⟨hz.1,(h z hz.1).mpr hz.2.2,hz.2.1⟩⟩

theorem neck_swap {z : ℂ} (hs : s ≠ 0) (hr : 0 < r) (he : 0 < e)
    (ht : t ^ e = s) (hz : z ∈ neckDomain s r e) : t/z ∈ neckDomain s r e := by
  obtain ⟨hz0,hz1,hz2⟩ := (neck_mem hr).mp hz
  have ht0 : t ≠ 0 := fun h => hs (ht.symm.trans (by rw [h,zero_pow he.ne']))
  rw [neck_mem hr,div_pow,ht,div_div_cancel₀ hs]
  exact ⟨div_ne_zero ht0 hz0,hz2,hz1⟩

theorem neck_root (he : 0 < e) (hs : s ≠ 0) :
    rootExp e (Complex.log s) ^ e = s :=
  (rootExp_pow he _).trans (Complex.exp_log hs)

theorem small_roots {α : Type*} {l : Filter α} {σ : α → ℂ}
    (hs : Tendsto σ l (𝓝 0)) :
    ∀ U ∈ 𝓝 (0 : ℂ), ∀ᶠ a in l, ∀ t : ℂ, t ^ e = σ a → t ∈ U := by
  intro U hu
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp hu
  filter_upwards [hs (Metric.ball_mem_nhds _ (pow_pos hr e))] with a ha t ht
  apply h
  rw [mem_ball_zero_iff]
  have hh := mem_ball_zero_iff.mp ha
  rw [← ht,norm_pow] at hh
  by_contra! hle
  exact (not_le_of_gt hh) (pow_le_pow_left₀ hr.le hle e)

theorem root_limit {α : Type*} {l : Filter α} {σ b : α → ℂ}
    (hs : Tendsto σ l (𝓝 0))
    (h : ∀ᶠ a in l, b a ^ e = σ a) : Tendsto b l (𝓝 0) := by
  intro U hu
  change b ⁻¹' U ∈ l
  filter_upwards [small_roots (e := e) hs U hu,h] with a ha hb
  exact ha _ hb

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
