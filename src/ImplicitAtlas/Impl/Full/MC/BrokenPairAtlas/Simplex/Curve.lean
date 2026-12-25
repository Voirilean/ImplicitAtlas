import ImplicitAtlas.Specs.Full.AN.Floer.MorseSimplex

/-!
# The one-parameter family of simplex flow lines in `Δ²`

The closures of the flow lines of `(10.1.2)` from vertex `0` to vertex `2`, including the broken
one through vertex `1`, are the curves `sin(πa/2) cos(πb/2) = r cos(πa/2) sin(πb/2)` with
`r ∈ [0,1]`.
-/

open Filter Topology Real

noncomputable section

namespace ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Simplex

/-- The profile of a flow coordinate. -/
def ψ (w : ℝ) : ℝ := 2 / π * arctan w

theorem psi_angle (w : ℝ) : π * ψ w / 2 = arctan w := by
  have : π ≠ 0 := pi_ne_zero
  unfold ψ
  field_simp

theorem psi_zero : ψ 0 = 0 := by simp [ψ]

theorem psi_one : ψ 1 = 1 / 2 := by
  have : π ≠ 0 := pi_ne_zero
  unfold ψ
  rw [arctan_one]
  field_simp
  ring

theorem psi_strictMono : StrictMono ψ := fun a b h =>
  mul_lt_mul_of_pos_left (arctan_strictMono h) (div_pos two_pos pi_pos)

theorem psi_nonneg {w : ℝ} (h : 0 ≤ w) : 0 ≤ ψ w := by
  rw [← psi_zero]
  exact psi_strictMono.monotone h

theorem psi_pos {w : ℝ} (h : 0 < w) : 0 < ψ w := by
  rw [← psi_zero]
  exact psi_strictMono h

theorem psi_lt_one (w : ℝ) : ψ w < 1 := by
  have h := arctan_lt_pi_div_two w
  have h2 : (0 : ℝ) < 2 / π := div_pos two_pos pi_pos
  have h3 := mul_lt_mul_of_pos_left h h2
  have h4 : (2 : ℝ) / π * (π / 2) = 1 := by
    have : π ≠ 0 := pi_ne_zero
    field_simp
  rw [h4] at h3
  exact h3

theorem continuous_psi : Continuous ψ := continuous_const.mul continuous_arctan

theorem psi_add_inv {w : ℝ} (hw : 0 < w) : ψ w + ψ w⁻¹ = 1 := by
  have : π ≠ 0 := pi_ne_zero
  unfold ψ
  rw [arctan_inv_of_pos hw]
  field_simp
  ring

theorem psi_tan {b : ℝ} (h0 : 0 ≤ b) (h1 : b < 1) : ψ (tan (π * b / 2)) = b := by
  have hπ := pi_pos
  have h2 : -(π / 2) < π * b / 2 := by
    have : 0 ≤ π * b / 2 := by positivity
    linarith
  have h3 : π * b / 2 < π / 2 := by
    have := mul_lt_mul_of_pos_left h1 hπ
    linarith
  unfold ψ
  rw [arctan_tan h2 h3]
  field_simp
  ring

theorem tendsto_psi_atTop : Tendsto ψ atTop (𝓝 1) := by
  have h := (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).const_mul (2 / π)
  have e : (2 : ℝ) / π * (π / 2) = 1 := by
    have : π ≠ 0 := pi_ne_zero
    field_simp
  rw [e] at h
  exact h

/-! ### The curve equation -/

/-- The equation of the closure of the flow line with parameter `r`. -/
def Fr (r a b : ℝ) : ℝ :=
  sin (π * a / 2) * cos (π * b / 2) - r * (cos (π * a / 2) * sin (π * b / 2))

theorem Fr_param (r w : ℝ) : Fr r (ψ (r * w)) (ψ w) = 0 := by
  unfold Fr
  rw [psi_angle, psi_angle, sin_arctan, sin_arctan, cos_arctan, cos_arctan]
  ring

theorem Fr_zero_zero (r : ℝ) : Fr r 0 0 = 0 := by simp [Fr]

theorem Fr_one_one (r : ℝ) : Fr r 1 1 = 0 := by simp [Fr]

theorem Fr_zero_left (b : ℝ) : Fr 0 0 b = 0 := by simp [Fr]

theorem Fr_zero_right (a : ℝ) : Fr 0 a 1 = 0 := by simp [Fr]

theorem Fr_shift (r t a b : ℝ) :
    Fr t a b = Fr r a b + (r - t) * (cos (π * a / 2) * sin (π * b / 2)) := by
  unfold Fr
  ring

theorem angle_bounds {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    0 < sin (π * a / 2) ∧ 0 < cos (π * a / 2) := by
  have hπ := pi_pos
  have h2 : 0 < π * a / 2 := by positivity
  have h3 : π * a / 2 < π / 2 := by
    have := mul_lt_mul_of_pos_left h1 hπ
    linarith
  exact ⟨sin_pos_of_pos_of_lt_pi h2 (by linarith), cos_pos_of_mem_Ioo ⟨by linarith, h3⟩⟩

/-- On the interior of the second coordinate the curve is a graph. -/
theorem Fr_interior {r a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 < b) (hb1 : b < 1)
    (h : Fr r a b = 0) :
    a < 1 ∧ a = ψ (r * tan (π * b / 2)) ∧ 0 < cos (π * a / 2) * sin (π * b / 2) := by
  obtain ⟨hs, hc⟩ := angle_bounds hb0 hb1
  have halt : a < 1 := by
    refine lt_of_le_of_ne ha1 fun e => ?_
    subst e
    unfold Fr at h
    rw [mul_one, sin_pi_div_two, cos_pi_div_two] at h
    simp at h
    linarith
  have hπ := pi_pos
  have hca : 0 < cos (π * a / 2) := by
    refine cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · have : 0 ≤ π * a / 2 := by positivity
      linarith
    · have := mul_lt_mul_of_pos_left halt hπ
      linarith
  refine ⟨halt, ?_, mul_pos hca hs⟩
  have ht : tan (π * a / 2) = r * tan (π * b / 2) := by
    rw [tan_eq_sin_div_cos, tan_eq_sin_div_cos]
    unfold Fr at h
    have hca' := hca.ne'
    have hc' := hc.ne'
    field_simp
    linear_combination h
  rw [← ht, psi_tan ha0 halt]

/-- The curve lies below the diagonal, so it lies in the simplex. -/
theorem Fr_le {r a b : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (h : Fr r a b = 0) : a ≤ b := by
  rcases eq_or_lt_of_le hb1 with rfl | hb1'
  · exact ha1
  rcases eq_or_lt_of_le hb0 with rfl | hb0'
  · unfold Fr at h
    simp at h
    rcases eq_or_lt_of_le ha0 with e | ha0'
    · rw [← e]
    exfalso
    have hπ := pi_pos
    have h2 : 0 < π * a / 2 := by positivity
    have h3 : π * a / 2 < π := by
      have := mul_le_mul_of_nonneg_left ha1 hπ.le
      linarith
    exact (sin_pos_of_pos_of_lt_pi h2 h3).ne' h
  obtain ⟨-, e, -⟩ := Fr_interior ha0 ha1 hb0' hb1' h
  have ht : 0 ≤ tan (π * b / 2) := by
    have hπ := pi_pos
    refine tan_nonneg_of_nonneg_of_le_pi_div_two (by positivity) ?_
    have := mul_le_mul_of_nonneg_left hb1 hπ.le
    linarith
  rw [e]
  refine (psi_strictMono.monotone (mul_le_of_le_one_left ht hr1)).trans_eq ?_
  exact psi_tan hb0 hb1'

theorem Fr_zero_b {r a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (h : Fr r a 0 = 0) : a = 0 := by
  unfold Fr at h
  simp at h
  rcases eq_or_lt_of_le ha0 with e | ha0'
  · exact e.symm
  exfalso
  have hπ := pi_pos
  have h2 : 0 < π * a / 2 := by positivity
  have h3 : π * a / 2 < π := by
    have := mul_le_mul_of_nonneg_left ha1 hπ.le
    linarith
  exact (sin_pos_of_pos_of_lt_pi h2 h3).ne' h

theorem Fr_one_b {r a : ℝ} (hr : 0 < r) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (h : Fr r a 1 = 0) :
    a = 1 := by
  unfold Fr at h
  simp at h
  rcases h with h | h
  · exact absurd h hr.ne'
  refine le_antisymm ha1 (not_lt.1 fun hlt => ?_)
  have hπ := pi_pos
  have h2 : -(π / 2) < π * a / 2 := by
    have : 0 ≤ π * a / 2 := by positivity
    linarith
  have h3 : π * a / 2 < π / 2 := by
    have := mul_lt_mul_of_pos_left hlt hπ
    linarith
  exact (cos_pos_of_mem_Ioo ⟨h2, h3⟩).ne' h

theorem Fr_r_zero {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (h : Fr 0 a b = 0) : a = 0 ∨ b = 1 := by
  rcases eq_or_lt_of_le hb1 with e | hb1'
  · exact Or.inr e
  refine Or.inl ?_
  rcases eq_or_lt_of_le hb0 with e | hb0'
  · rw [← e] at h
    exact Fr_zero_b ha0 ha1 h
  obtain ⟨-, e, -⟩ := Fr_interior ha0 ha1 hb0' hb1' h
  rw [e, zero_mul, psi_zero]

/-! ### The flow equation -/

theorem hasDerivAt_psi_exp (c s : ℝ) :
    HasDerivAt (fun t => ψ (c * exp (π ^ 2 * t)))
      (π * sin (π * ψ (c * exp (π ^ 2 * s)))) s := by
  have h1 : HasDerivAt (fun t : ℝ => π ^ 2 * t) (π ^ 2) s := by
    simpa using (hasDerivAt_id s).const_mul (π ^ 2)
  have h2 := h1.exp.const_mul c
  have h3 := h2.arctan.const_mul (2 / π)
  refine h3.congr_deriv ?_
  generalize hw : c * exp (π ^ 2 * s) = w
  have h4 : c * (exp (π ^ 2 * s) * π ^ 2) = w * π ^ 2 := by rw [← hw]; ring
  have h5 : π * ψ w = 2 * arctan w := by
    have := psi_angle w
    linarith
  rw [h4, h5, sin_two_mul, sin_arctan, cos_arctan]
  have hpos : (0 : ℝ) < 1 + w ^ 2 := by positivity
  have hsq : sqrt (1 + w ^ 2) * sqrt (1 + w ^ 2) = 1 + w ^ 2 := mul_self_sqrt hpos.le
  have hne : sqrt (1 + w ^ 2) ≠ 0 := (sqrt_pos.2 hpos).ne'
  have hπ : π ≠ 0 := pi_ne_zero
  have hR : π * (2 * (w / sqrt (1 + w ^ 2)) * (1 / sqrt (1 + w ^ 2))) =
      2 * π * w / (1 + w ^ 2) := by
    conv_rhs => rw [← hsq]
    field_simp
    ring
  rw [hR]
  field_simp
  ring

theorem lipschitz_field : LipschitzWith (Real.toNNReal (π ^ 2)) (fun y : ℝ => π * sin (π * y)) := by
  have h : ∀ y : ℝ, HasDerivAt (fun y : ℝ => π * sin (π * y)) (π * (cos (π * y) * π)) y := by
    intro y
    have h1 : HasDerivAt (fun y : ℝ => π * y) π y := by
      simpa using (hasDerivAt_id y).const_mul π
    exact h1.sin.const_mul π
  refine lipschitzWith_of_nnnorm_deriv_le (fun y => (h y).differentiableAt) fun y => ?_
  rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ (sq_nonneg _), (h y).deriv,
    Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos pi_pos]
  have hc := abs_cos_le_one (π * y)
  calc π * (|cos (π * y)| * π) ≤ π * (1 * π) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc pi_pos.le) pi_pos.le
    _ = π ^ 2 := by ring

theorem field_unique {x y : ℝ → ℝ} (hx : ∀ s, HasDerivAt x (π * sin (π * x s)) s)
    (hy : ∀ s, HasDerivAt y (π * sin (π * y s)) s) {t : ℝ} (h : x t = y t) : x = y := by
  funext u
  have h1 := abs_nonneg (u - t)
  have h2 := le_abs_self (u - t)
  have h3 := neg_abs_le (u - t)
  have ht : t ∈ Set.Ioo (t - (|u - t| + 1)) (t + (|u - t| + 1)) := ⟨by linarith, by linarith⟩
  have hu : u ∈ Set.Ioo (t - (|u - t| + 1)) (t + (|u - t| + 1)) := ⟨by linarith, by linarith⟩
  exact ODE_solution_unique_of_mem_Ioo (v := fun _ z => π * sin (π * z)) (s := fun _ => Set.univ)
    (K := Real.toNNReal (π ^ 2)) (t₀ := t) (fun _ _ => lipschitzOnWith_univ.2 lipschitz_field)
    ht (fun w _ => ⟨hx w, Set.mem_univ _⟩) (fun w _ => ⟨hy w, Set.mem_univ _⟩) h hu

theorem field_monotone {x : ℝ → ℝ} (hx : ∀ s, HasDerivAt x (π * sin (π * x s)) s)
    (h01 : ∀ s, 0 ≤ x s ∧ x s ≤ 1) : Monotone x := by
  refine monotone_of_deriv_nonneg (fun s => (hx s).differentiableAt) fun s => ?_
  rw [(hx s).deriv]
  refine mul_nonneg pi_pos.le (sin_nonneg_of_nonneg_of_le_pi ?_ ?_)
  · exact mul_nonneg pi_pos.le (h01 s).1
  · exact mul_le_of_le_one_right pi_pos.le (h01 s).2

/-- A flow coordinate with equal limits is constant. -/
theorem field_const {x : ℝ → ℝ} (hx : ∀ s, HasDerivAt x (π * sin (π * x s)) s)
    (h01 : ∀ s, 0 ≤ x s ∧ x s ≤ 1) {a : ℝ} (hbot : Tendsto x atBot (𝓝 a))
    (htop : Tendsto x atTop (𝓝 a)) (s : ℝ) : x s = a :=
  le_antisymm ((field_monotone hx h01).ge_of_tendsto htop s)
    ((field_monotone hx h01).le_of_tendsto hbot s)

/-- A flow coordinate from `0` to `1` is a translate of the profile. -/
theorem field_rising {x : ℝ → ℝ} (hx : ∀ s, HasDerivAt x (π * sin (π * x s)) s)
    (hbot : Tendsto x atBot (𝓝 0)) (htop : Tendsto x atTop (𝓝 1)) :
    ∃ t : ℝ, x = fun s => ψ (exp (π ^ 2 * (s - t))) := by
  obtain ⟨s1, h1⟩ : ∃ s, x s < 1 / 2 :=
    (hbot.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  obtain ⟨s2, h2⟩ : ∃ s, 1 / 2 < x s :=
    (htop.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).exists
  have hc : Continuous x := continuous_iff_continuousAt.2 fun s => (hx s).continuousAt
  obtain ⟨t, ht⟩ : (1 / 2 : ℝ) ∈ Set.range x :=
    mem_range_of_exists_le_of_exists_ge hc ⟨s1, h1.le⟩ ⟨s2, h2.le⟩
  refine ⟨t, ?_⟩
  have e : (fun s => ψ (exp (π ^ 2 * (s - t)))) =
      fun s => ψ (exp (-(π ^ 2 * t)) * exp (π ^ 2 * s)) := by
    funext s
    rw [← exp_add]
    congr 2
    ring
  rw [e]
  refine field_unique hx (fun s => hasDerivAt_psi_exp _ s) (t := t) ?_
  rw [ht, ← exp_add, neg_add_cancel, exp_zero, psi_one]

theorem tendsto_psi_exp_atBot (c : ℝ) :
    Tendsto (fun s => ψ (c * exp (π ^ 2 * s))) atBot (𝓝 0) := by
  have h1 : Tendsto (fun s : ℝ => π ^ 2 * s) atBot atBot :=
    Tendsto.const_mul_atBot (pow_pos pi_pos 2) tendsto_id
  have h2 := (tendsto_exp_atBot.comp h1).const_mul c
  rw [mul_zero] at h2
  have h3 := (continuous_psi.tendsto 0).comp h2
  rw [psi_zero] at h3
  exact h3

theorem tendsto_psi_exp_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun s => ψ (c * exp (π ^ 2 * s))) atTop (𝓝 1) := by
  have h1 : Tendsto (fun s : ℝ => π ^ 2 * s) atTop atTop :=
    Tendsto.const_mul_atTop (pow_pos pi_pos 2) tendsto_id
  exact tendsto_psi_atTop.comp (Tendsto.const_mul_atTop hc (tendsto_exp_atTop.comp h1))

theorem contDiff_psi_exp (c : ℝ) : ContDiff ℝ ⊤ (fun s => ψ (c * exp (π ^ 2 * s))) :=
  contDiff_const.mul
    (contDiff_arctan.comp (contDiff_const.mul (contDiff_exp.comp (contDiff_const.mul contDiff_id))))

end ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Simplex

end
