import ImplicitAtlas.Specs.Full.AN.Floer.MorseSimplex

/-!
# Explicit 1D and Simplex Morse Flow, Uniqueness, and Asymptotic Vertices

Provides the closed-form smooth Morse flow `morseFlow1D` / `morseFlow` solving
`d/ds x_j(s) = π sin(π x_j(s))` on `AN.FloerSimplex n`, ODE uniqueness, monotonicity,
asymptotic limits at `±∞`, and the coordinate-sum potential `coordSum`.
-/

set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1800000

noncomputable section

open scoped Classical Topology ContDiff
open Set Filter

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitMorse

open ImplicitAtlas.Full

/-! ### Explicit 1D Morse flow -/
/-- Explicit 1D smooth Morse flow solving `d/ds Φ_s(x) = π sin(π Φ_s(x))`, `Φ_0(x) = x`
for all `x ∈ [0, 1]` and `s ∈ ℝ`. -/
noncomputable def morseFlow1D (s x : ℝ) : ℝ :=
  if x < 1 / 2 then
    (2 / Real.pi) * Real.arctan (Real.exp (Real.pi ^ 2 * s) * Real.tan (Real.pi * x / 2))
  else
    1 - (2 / Real.pi) * Real.arctan (Real.exp (-(Real.pi ^ 2 * s)) * Real.tan (Real.pi * (1 - x) / 2))

private lemma tan_compl_eq_inv (x : ℝ) :
    Real.tan (Real.pi * (1 - x) / 2) = (Real.tan (Real.pi * x / 2))⁻¹ := by
  have harg : Real.pi * (1 - x) / 2 = Real.pi / 2 - Real.pi * x / 2 := by ring
  rw [harg, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos,
      Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub, inv_div]

theorem morseFlow1D_eq_left {s x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    morseFlow1D s x =
      (2 / Real.pi) * Real.arctan (Real.exp (Real.pi ^ 2 * s) * Real.tan (Real.pi * x / 2)) := by
  unfold morseFlow1D
  split_ifs with h
  · rfl
  · have hpi := Real.pi_pos
    have htan_pos : 0 < Real.tan (Real.pi * x / 2) :=
      Real.tan_pos_of_pos_of_lt_pi_div_two (by nlinarith) (by nlinarith)
    have hpos : 0 < Real.exp (Real.pi ^ 2 * s) * Real.tan (Real.pi * x / 2) :=
      mul_pos (Real.exp_pos _) htan_pos
    have hinv : Real.exp (-(Real.pi ^ 2 * s)) * Real.tan (Real.pi * (1 - x) / 2) =
        (Real.exp (Real.pi ^ 2 * s) * Real.tan (Real.pi * x / 2))⁻¹ := by
      rw [tan_compl_eq_inv, Real.exp_neg, mul_inv]
    rw [hinv, Real.arctan_inv_of_pos hpos]
    field_simp [Real.pi_ne_zero]
    ring

theorem morseFlow1D_eq_right {s x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    morseFlow1D s x =
      1 - (2 / Real.pi) * Real.arctan (Real.exp (-(Real.pi ^ 2 * s)) * Real.tan (Real.pi * (1 - x) / 2)) := by
  rw [morseFlow1D_eq_left hx0 hx1]
  have hpi := Real.pi_pos
  have htan_pos : 0 < Real.tan (Real.pi * x / 2) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by nlinarith) (by nlinarith)
  have hpos : 0 < Real.exp (Real.pi ^ 2 * s) * Real.tan (Real.pi * x / 2) :=
    mul_pos (Real.exp_pos _) htan_pos
  have hinv : Real.exp (-(Real.pi ^ 2 * s)) * Real.tan (Real.pi * (1 - x) / 2) =
      (Real.exp (Real.pi ^ 2 * s) * Real.tan (Real.pi * x / 2))⁻¹ := by
    rw [tan_compl_eq_inv, Real.exp_neg, mul_inv]
  rw [hinv, Real.arctan_inv_of_pos hpos]
  field_simp [Real.pi_ne_zero]
  ring

theorem morseFlow1D_zero_x (s : ℝ) : morseFlow1D s 0 = 0 := by
  unfold morseFlow1D
  rw [if_pos (by norm_num)]
  simp

theorem morseFlow1D_one_x (s : ℝ) : morseFlow1D s 1 = 1 := by
  unfold morseFlow1D
  rw [if_neg (by norm_num)]
  simp

theorem morseFlow1D_zero_s {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : morseFlow1D 0 x = x := by
  have hpi := Real.pi_pos
  unfold morseFlow1D
  split_ifs with h
  · simp only [mul_zero, Real.exp_zero, one_mul]
    rw [Real.arctan_tan (by nlinarith) (by nlinarith)]
    field_simp [Real.pi_ne_zero]
    ring
  · simp only [mul_zero, neg_zero, Real.exp_zero, one_mul]
    rw [Real.arctan_tan (by nlinarith) (by nlinarith)]
    field_simp [Real.pi_ne_zero]
    ring

theorem morseFlow1D_bounds {s x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ morseFlow1D s x ∧ morseFlow1D s x ≤ 1 := by
  have hpi := Real.pi_pos
  unfold morseFlow1D
  split_ifs with h
  · have htan : 0 ≤ Real.tan (Real.pi * x / 2) :=
      Real.tan_nonneg_of_nonneg_of_le_pi_div_two (by nlinarith) (by nlinarith)
    have harg : 0 ≤ Real.exp (Real.pi ^ 2 * s) * Real.tan (Real.pi * x / 2) :=
      mul_nonneg (Real.exp_pos _).le htan
    have ha0 : 0 ≤ Real.arctan (Real.exp (Real.pi ^ 2 * s) * Real.tan (Real.pi * x / 2)) := by
      simpa [Real.arctan_zero] using Real.arctan_strictMono.monotone harg
    have ha1 : Real.arctan (Real.exp (Real.pi ^ 2 * s) * Real.tan (Real.pi * x / 2)) < Real.pi / 2 :=
      Real.arctan_lt_pi_div_two _
    constructor
    · exact mul_nonneg (by positivity) ha0
    · have : (2 / Real.pi) * (Real.pi / 2) = 1 := by field_simp [Real.pi_ne_zero]
      nlinarith [mul_le_mul_of_nonneg_left ha1.le (show (0 : ℝ) ≤ 2 / Real.pi by positivity)]
  · have htan : 0 ≤ Real.tan (Real.pi * (1 - x) / 2) :=
      Real.tan_nonneg_of_nonneg_of_le_pi_div_two (by nlinarith) (by nlinarith)
    have harg : 0 ≤ Real.exp (-(Real.pi ^ 2 * s)) * Real.tan (Real.pi * (1 - x) / 2) :=
      mul_nonneg (Real.exp_pos _).le htan
    have ha0 : 0 ≤ Real.arctan (Real.exp (-(Real.pi ^ 2 * s)) * Real.tan (Real.pi * (1 - x) / 2)) := by
      simpa [Real.arctan_zero] using Real.arctan_strictMono.monotone harg
    have ha1 : Real.arctan (Real.exp (-(Real.pi ^ 2 * s)) * Real.tan (Real.pi * (1 - x) / 2)) < Real.pi / 2 :=
      Real.arctan_lt_pi_div_two _
    have h1 : (2 / Real.pi) * (Real.pi / 2) = 1 := by field_simp [Real.pi_ne_zero]
    have h2 : (2 / Real.pi) * Real.arctan (Real.exp (-(Real.pi ^ 2 * s)) * Real.tan (Real.pi * (1 - x) / 2)) ≤ 1 := by
      nlinarith [mul_le_mul_of_nonneg_left ha1.le (show (0 : ℝ) ≤ 2 / Real.pi by positivity)]
    constructor
    · linarith
    · nlinarith [mul_nonneg (show (0 : ℝ) ≤ 2 / Real.pi by positivity) ha0]

theorem morseFlow1D_mono (s : ℝ) {x y : ℝ} (hx0 : 0 ≤ x) (hy1 : y ≤ 1) (hxy : x ≤ y) :
    morseFlow1D s x ≤ morseFlow1D s y := by
  have hpi := Real.pi_pos
  by_cases hx0' : x = 0
  · subst hx0'; rw [morseFlow1D_zero_x]; exact (morseFlow1D_bounds (by linarith) hy1).1
  by_cases hy1' : y = 1
  · subst hy1'; rw [morseFlow1D_one_x]; exact (morseFlow1D_bounds hx0 (by linarith)).2
  have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx0')
  have hylt : y < 1 := lt_of_le_of_ne hy1 hy1'
  rw [morseFlow1D_eq_left hxpos (lt_of_le_of_lt hxy hylt),
      morseFlow1D_eq_left (lt_of_lt_of_le hxpos hxy) hylt]
  refine mul_le_mul_of_nonneg_left
    (Real.arctan_strictMono.monotone (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le))
    (by positivity)
  exact Real.strictMonoOn_tan.monotoneOn
    ⟨by nlinarith, by nlinarith⟩ ⟨by nlinarith, by nlinarith⟩ (by nlinarith)

theorem contDiffOn_morseFlow1D :
    ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ => morseFlow1D p.1 p.2) (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) := by
  intro ⟨s, x⟩ ⟨_, hx0, hx1⟩
  have hpi := Real.pi_pos
  by_cases hx : x < 3 / 4
  · have hcos : ∀ t : ℝ, t ∈ Ioo (-1 / 4 : ℝ) (3 / 4) → Real.cos (Real.pi * t / 2) ≠ 0 := by
      intro t ht
      exact (Real.cos_pos_of_mem_Ioo ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩).ne'
    have hcd : ContDiffAt ℝ ⊤
        (fun p : ℝ × ℝ =>
          (2 / Real.pi) * Real.arctan (Real.exp (Real.pi ^ 2 * p.1) * Real.tan (Real.pi * p.2 / 2)))
        (s, x) := by
      have htan : ContDiffAt ℝ ⊤ (fun p : ℝ × ℝ => Real.tan (Real.pi * p.2 / 2)) (s, x) := by
        have hsin : ContDiffAt ℝ ⊤ (fun p : ℝ × ℝ => Real.sin (Real.pi * p.2 / 2)) (s, x) :=
          Real.contDiff_sin.contDiffAt.comp (s, x)
            ((contDiffAt_const.mul contDiffAt_snd).div_const 2)
        have hcos' : ContDiffAt ℝ ⊤ (fun p : ℝ × ℝ => Real.cos (Real.pi * p.2 / 2)) (s, x) :=
          Real.contDiff_cos.contDiffAt.comp (s, x)
            ((contDiffAt_const.mul contDiffAt_snd).div_const 2)
        have hdiv := hsin.div hcos' (hcos x ⟨by linarith, hx⟩)
        refine hdiv.congr_of_eventuallyEq (Eventually.of_forall fun p => ?_)
        exact Real.tan_eq_sin_div_cos _
      have hexp : ContDiffAt ℝ ⊤ (fun p : ℝ × ℝ => Real.exp (Real.pi ^ 2 * p.1)) (s, x) :=
        Real.contDiff_exp.contDiffAt.comp (s, x) (contDiffAt_const.mul contDiffAt_fst)
      exact contDiffAt_const.mul (Real.contDiff_arctan.contDiffAt.comp (s, x) (hexp.mul htan))
    refine hcd.contDiffWithinAt.congr_of_eventuallyEq ?_ ?_
    · have hmem : (Set.univ ×ˢ Ioo (-1 / 4 : ℝ) (3 / 4)) ∈ 𝓝 (s, x) :=
        (isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, by linarith, hx⟩
      filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with ⟨s', x'⟩ h1 h2
      by_cases h0 : x' = 0
      · subst h0; rw [morseFlow1D_zero_x]; simp
      · exact morseFlow1D_eq_left (lt_of_le_of_ne h2.2.1 (Ne.symm h0)) (by linarith [h1.2.2])
    · by_cases h0 : x = 0
      · subst h0; rw [morseFlow1D_zero_x]; simp
      · exact morseFlow1D_eq_left (lt_of_le_of_ne hx0 (Ne.symm h0)) (by linarith)
  · have hgt : (1 / 4 : ℝ) < x := by linarith
    have hcos : ∀ t : ℝ, t ∈ Ioo (1 / 4 : ℝ) (5 / 4) → Real.cos (Real.pi * (1 - t) / 2) ≠ 0 := by
      intro t ht
      exact (Real.cos_pos_of_mem_Ioo ⟨by nlinarith [ht.2], by nlinarith [ht.1]⟩).ne'
    have hcd : ContDiffAt ℝ ⊤
        (fun p : ℝ × ℝ =>
          1 - (2 / Real.pi) * Real.arctan (Real.exp (-(Real.pi ^ 2 * p.1)) * Real.tan (Real.pi * (1 - p.2) / 2)))
        (s, x) := by
      have htan : ContDiffAt ℝ ⊤ (fun p : ℝ × ℝ => Real.tan (Real.pi * (1 - p.2) / 2)) (s, x) := by
        have harg : ContDiffAt ℝ ⊤ (fun p : ℝ × ℝ => Real.pi * (1 - p.2) / 2) (s, x) :=
          (contDiffAt_const.mul (contDiffAt_const.sub contDiffAt_snd)).div_const 2
        have hsin : ContDiffAt ℝ ⊤ (fun p : ℝ × ℝ => Real.sin (Real.pi * (1 - p.2) / 2)) (s, x) :=
          Real.contDiff_sin.contDiffAt.comp (s, x) harg
        have hcos' : ContDiffAt ℝ ⊤ (fun p : ℝ × ℝ => Real.cos (Real.pi * (1 - p.2) / 2)) (s, x) :=
          Real.contDiff_cos.contDiffAt.comp (s, x) harg
        have hdiv := hsin.div hcos' (hcos x ⟨hgt, by linarith⟩)
        refine hdiv.congr_of_eventuallyEq (Eventually.of_forall fun p => ?_)
        exact Real.tan_eq_sin_div_cos _
      have hexp : ContDiffAt ℝ ⊤ (fun p : ℝ × ℝ => Real.exp (-(Real.pi ^ 2 * p.1))) (s, x) :=
        Real.contDiff_exp.contDiffAt.comp (s, x) (contDiffAt_const.mul contDiffAt_fst).neg
      exact contDiffAt_const.sub (contDiffAt_const.mul (Real.contDiff_arctan.contDiffAt.comp (s, x) (hexp.mul htan)))
    refine hcd.contDiffWithinAt.congr_of_eventuallyEq ?_ ?_
    · have hmem : (Set.univ ×ˢ Ioo (1 / 4 : ℝ) (5 / 4)) ∈ 𝓝 (s, x) :=
        (isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, hgt, by linarith⟩
      filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with ⟨s', x'⟩ h1 h2
      by_cases h1' : x' = 1
      · subst h1'; rw [morseFlow1D_one_x]; simp
      · exact morseFlow1D_eq_right (by linarith [h1.2.1]) (lt_of_le_of_ne h2.2.2 h1')
    · by_cases h1' : x = 1
      · subst h1'; rw [morseFlow1D_one_x]; simp
      · exact morseFlow1D_eq_right (by linarith) (lt_of_le_of_ne hx1 h1')

theorem hasDerivAt_morseFlow1D {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (s : ℝ) :
    HasDerivAt (fun t => morseFlow1D t x) (Real.pi * Real.sin (Real.pi * morseFlow1D s x)) s := by
  by_cases h0 : x = 0
  · subst h0
    have heq : (fun t => morseFlow1D t 0) = fun _ => (0 : ℝ) := funext morseFlow1D_zero_x
    rw [morseFlow1D_zero_x, heq, mul_zero, Real.sin_zero, mul_zero]
    exact hasDerivAt_const s 0
  by_cases h1 : x = 1
  · subst h1
    have heq : (fun t => morseFlow1D t 1) = fun _ => (1 : ℝ) := funext morseFlow1D_one_x
    rw [morseFlow1D_one_x, heq, mul_one, Real.sin_pi, mul_zero]
    exact hasDerivAt_const s 1
  have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm h0)
  have hxlt : x < 1 := lt_of_le_of_ne hx1 h1
  have heq : (fun t => morseFlow1D t x) =
      fun t => (2 / Real.pi) * Real.arctan (Real.exp (Real.pi ^ 2 * t) * Real.tan (Real.pi * x / 2)) :=
    funext fun t => morseFlow1D_eq_left hxpos hxlt
  rw [heq]
  set c := Real.tan (Real.pi * x / 2)
  set y := Real.exp (Real.pi ^ 2 * s) * c
  have hd_arg : HasDerivAt (fun t => Real.exp (Real.pi ^ 2 * t) * c) (Real.pi ^ 2 * y) s := by
    have h1 := ((hasDerivAt_id s).const_mul (Real.pi ^ 2)).exp.mul_const c
    convert h1 using 1
    simp only [id_eq, mul_one, y]
    ring
  have hd_atan := (Real.hasDerivAt_arctan y).comp s hd_arg
  have hd := hd_atan.const_mul (2 / Real.pi)
  have hsin : Real.sin (Real.pi * ((2 / Real.pi) * Real.arctan y)) = 2 * y / (1 + y ^ 2) := by
    have harg : Real.pi * ((2 / Real.pi) * Real.arctan y) = 2 * Real.arctan y := by
      field_simp [Real.pi_ne_zero]
    rw [harg, Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
    have hpos : 0 < 1 + y ^ 2 := by positivity
    rw [mul_assoc, div_mul_div_comm, mul_one, Real.mul_self_sqrt hpos.le]
    ring
  rw [morseFlow1D_eq_left hxpos hxlt, hsin]
  convert hd using 1
  have hpos : (1 + y ^ 2) ≠ 0 := by positivity
  field_simp [Real.pi_ne_zero, hpos]
  ring

theorem morseFlow1D_mono_s {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Monotone (fun s => morseFlow1D s x) := by
  apply monotone_of_deriv_nonneg
  · exact fun s => (hasDerivAt_morseFlow1D hx0 hx1 s).differentiableAt
  · intro s
    rw [(hasDerivAt_morseFlow1D hx0 hx1 s).deriv]
    have hb := morseFlow1D_bounds (s := s) hx0 hx1
    exact mul_nonneg Real.pi_pos.le
      (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hb.1)
        (by nlinarith [Real.pi_pos, hb.2]))

theorem morseFlow1D_tendsto_atBot {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Tendsto (fun s => morseFlow1D s x) atBot (𝓝 0) := by
  by_cases h0 : x = 0
  · subst h0
    simpa only [morseFlow1D_zero_x] using tendsto_const_nhds
  have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm h0)
  have heq : (fun s => morseFlow1D s x) =
      fun s => (2 / Real.pi) * Real.arctan (Real.exp (Real.pi ^ 2 * s) * Real.tan (Real.pi * x / 2)) :=
    funext fun s => morseFlow1D_eq_left hxpos hx1
  rw [heq]
  have h1 : Tendsto (fun s => Real.pi ^ 2 * s) atBot atBot :=
    Tendsto.const_mul_atBot (sq_pos_of_pos Real.pi_pos) tendsto_id
  have h2 : Tendsto (fun s => Real.exp (Real.pi ^ 2 * s) * Real.tan (Real.pi * x / 2)) atBot (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp h1).mul_const (Real.tan (Real.pi * x / 2))
  have h3 : Tendsto (fun s => (2 / Real.pi) * Real.arctan (Real.exp (Real.pi ^ 2 * s) * Real.tan (Real.pi * x / 2)))
      atBot (𝓝 ((2 / Real.pi) * Real.arctan 0)) :=
    ((Real.continuous_arctan.tendsto 0).comp h2).const_mul (2 / Real.pi)
  simpa [Real.arctan_zero] using h3

theorem morseFlow1D_tendsto_atTop {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    Tendsto (fun s => morseFlow1D s x) atTop (𝓝 1) := by
  by_cases h1 : x = 1
  · subst h1
    simpa only [morseFlow1D_one_x] using tendsto_const_nhds
  have hxlt : x < 1 := lt_of_le_of_ne hx1 h1
  have heq : (fun s => morseFlow1D s x) =
      fun s => 1 - (2 / Real.pi) * Real.arctan (Real.exp (-(Real.pi ^ 2 * s)) * Real.tan (Real.pi * (1 - x) / 2)) :=
    funext fun s => morseFlow1D_eq_right hx0 hxlt
  rw [heq]
  have h1 : Tendsto (fun s => -(Real.pi ^ 2 * s)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop (sq_pos_of_pos Real.pi_pos) tendsto_id)
  have h2 : Tendsto (fun s => Real.exp (-(Real.pi ^ 2 * s)) * Real.tan (Real.pi * (1 - x) / 2)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp h1).mul_const (Real.tan (Real.pi * (1 - x) / 2))
  have h3 := (tendsto_const_nhds (x := (1 : ℝ))).sub (((Real.continuous_arctan.tendsto 0).comp h2).const_mul (2 / Real.pi))
  simpa [Real.arctan_zero] using h3

/-! ### ODE uniqueness for 1D Morse flow -/

private lemma scalar_ode_monotone {g : ℝ → ℝ}
    (hb : ∀ s, 0 ≤ g s ∧ g s ≤ 1)
    (hd : ∀ s, HasDerivAt g (Real.pi * Real.sin (Real.pi * g s)) s) :
    Monotone g := by
  apply monotone_of_deriv_nonneg
  · exact fun s => (hd s).differentiableAt
  · intro s
    rw [(hd s).deriv]
    exact mul_nonneg Real.pi_pos.le
      (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le (hb s).1)
        (by nlinarith [Real.pi_pos, (hb s).2]))

private lemma scalar_ode_eq_zero_of_zero {g : ℝ → ℝ}
    (hb : ∀ s, 0 ≤ g s ∧ g s ≤ 1)
    (hd : ∀ s, HasDerivAt g (Real.pi * Real.sin (Real.pi * g s)) s)
    (h0 : g 0 = 0) (s : ℝ) : g s = 0 := by
  have hmono := scalar_ode_monotone hb hd
  rcases le_or_gt s 0 with hs | hs
  · exact le_antisymm ((hmono hs).trans_eq h0) (hb s).1
  · let h : ℝ → ℝ := fun t => g t * Real.exp (-(Real.pi ^ 2 * t))
    have hhd : ∀ t, HasDerivAt h
        ((Real.pi * Real.sin (Real.pi * g t) - Real.pi ^ 2 * g t) *
          Real.exp (-(Real.pi ^ 2 * t))) t := by
      intro t
      have he : HasDerivAt (fun u => Real.exp (-(Real.pi ^ 2 * u)))
          (-(Real.pi ^ 2) * Real.exp (-(Real.pi ^ 2 * t))) t := by
        have h1 := ((hasDerivAt_id t).const_mul (Real.pi ^ 2)).neg.exp
        convert h1 using 1
        simp; ring
      convert (hd t).mul he using 1
      ring
    have hanti : Antitone h := by
      apply antitone_of_deriv_nonpos
      · exact fun t => (hhd t).differentiableAt
      · intro t
        rw [(hhd t).deriv]
        have hsin : Real.sin (Real.pi * g t) ≤ Real.pi * g t :=
          Real.sin_le (mul_nonneg Real.pi_pos.le (hb t).1)
        have hneg : Real.pi * Real.sin (Real.pi * g t) - Real.pi ^ 2 * g t ≤ 0 := by
          nlinarith [Real.pi_pos]
        exact mul_nonpos_of_nonpos_of_nonneg hneg (Real.exp_pos _).le
    have hle : h s ≤ h 0 := hanti hs.le
    have h0' : h 0 = 0 := by simp [h, h0]
    rw [h0'] at hle
    have hgs : g s ≤ 0 := by
      by_contra hpos
      push_neg at hpos
      dsimp only [h] at hle
      linarith [mul_pos hpos (Real.exp_pos (-(Real.pi ^ 2 * s)))]
    exact le_antisymm hgs (hb s).1

private lemma scalar_ode_eq_one_of_one {g : ℝ → ℝ}
    (hb : ∀ s, 0 ≤ g s ∧ g s ≤ 1)
    (hd : ∀ s, HasDerivAt g (Real.pi * Real.sin (Real.pi * g s)) s)
    (h1 : g 0 = 1) (s : ℝ) : g s = 1 := by
  let u : ℝ → ℝ := fun t => 1 - g (-t)
  have hub : ∀ t, 0 ≤ u t ∧ u t ≤ 1 := fun t => by
    dsimp only [u]
    constructor <;> linarith [(hb (-t)).1, (hb (-t)).2]
  have hud : ∀ t, HasDerivAt u (Real.pi * Real.sin (Real.pi * u t)) t := by
    intro t
    have hneg : HasDerivAt (fun r => -r) (-1) t := (hasDerivAt_id t).neg
    have hcomp := (hd (-t)).comp t hneg
    have hsub := (hasDerivAt_const t (1 : ℝ)).sub hcomp
    have hsin : Real.sin (Real.pi * (1 - g (-t))) = Real.sin (Real.pi * g (-t)) := by
      have : Real.pi * (1 - g (-t)) = Real.pi - Real.pi * g (-t) := by ring
      rw [this, Real.sin_pi_sub]
    convert hsub using 1
    simp only [u, hsin]
    ring
  have hu0 : u 0 = 0 := by simp [u, h1]
  have hus := scalar_ode_eq_zero_of_zero hub hud hu0 (-s)
  simp only [u, neg_neg] at hus
  linarith

theorem morseFlow1D_unique {f : ℝ → ℝ}
    (hb : ∀ s, 0 ≤ f s ∧ f s ≤ 1)
    (hd : ∀ s, HasDerivAt f (Real.pi * Real.sin (Real.pi * f s)) s)
    (s₀ s : ℝ) :
    f (s + s₀) = morseFlow1D s (f s₀) := by
  let g : ℝ → ℝ := fun t => f (t + s₀)
  have hgb : ∀ t, 0 ≤ g t ∧ g t ≤ 1 := fun t => hb (t + s₀)
  have hgd : ∀ t, HasDerivAt g (Real.pi * Real.sin (Real.pi * g t)) t := by
    intro t
    have hadd : HasDerivAt (fun u => u + s₀) 1 t := (hasDerivAt_id t).add_const s₀
    simpa [g] using (hd (t + s₀)).comp t hadd
  have hg0 : g 0 = f s₀ := by simp [g]
  rw [← hg0]
  change g s = morseFlow1D s (g 0)
  by_cases h0 : g 0 = 0
  · rw [h0, morseFlow1D_zero_x]
    exact scalar_ode_eq_zero_of_zero hgb hgd h0 s
  by_cases h1 : g 0 = 1
  · rw [h1, morseFlow1D_one_x]
    exact scalar_ode_eq_one_of_one hgb hgd h1 s
  have hg_strict : ∀ t, 0 < g t ∧ g t < 1 := by
    intro t
    constructor
    · refine lt_of_le_of_ne (hgb t).1 (fun ht => h0 ?_)
      have hshift := scalar_ode_eq_zero_of_zero
        (g := fun u => g (u + t)) (fun u => hgb (u + t))
        (fun u => by simpa using (hgd (u + t)).comp u ((hasDerivAt_id u).add_const t))
        (by simpa using ht.symm) (-t)
      simpa using hshift
    · refine lt_of_le_of_ne (hgb t).2 (fun ht => h1 ?_)
      have hshift := scalar_ode_eq_one_of_one
        (g := fun u => g (u + t)) (fun u => hgb (u + t))
        (fun u => by simpa using (hgd (u + t)).comp u ((hasDerivAt_id u).add_const t))
        (by simpa using ht) (-t)
      simpa using hshift
  let φ : ℝ → ℝ := fun t => Real.log (Real.tan (Real.pi * g t / 2)) - Real.pi ^ 2 * t
  have hpi := Real.pi_pos
  have hφd : ∀ t, HasDerivAt φ 0 t := by
    intro t
    have hgt := hg_strict t
    have hcos_pos : 0 < Real.cos (Real.pi * g t / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by nlinarith [hgt.1], by nlinarith [hgt.2]⟩
    have hsin_pos : 0 < Real.sin (Real.pi * g t / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by nlinarith [hgt.1]) (by nlinarith [hgt.2])
    have htan_pos : 0 < Real.tan (Real.pi * g t / 2) :=
      Real.tan_pos_of_pos_of_lt_pi_div_two (by nlinarith [hgt.1]) (by nlinarith [hgt.2])
    have harg : HasDerivAt (fun u => Real.pi * g u / 2)
        (Real.pi ^ 2 * Real.sin (Real.pi * g t) / 2) t := by
      convert ((hgd t).const_mul Real.pi).div_const 2 using 1
      ring
    have htan : HasDerivAt (fun u => Real.tan (Real.pi * g u / 2))
        ((Real.pi ^ 2 * Real.sin (Real.pi * g t) / 2) / Real.cos (Real.pi * g t / 2) ^ 2) t := by
      have ht1 := (Real.hasDerivAt_tan hcos_pos.ne').comp t harg
      convert ht1 using 1
      ring
    have hlog := htan.log htan_pos.ne'
    have hlin : HasDerivAt (fun u => Real.pi ^ 2 * u) (Real.pi ^ 2) t := by
      simpa using (hasDerivAt_id t).const_mul (Real.pi ^ 2)
    have hsub := hlog.sub hlin
    convert hsub using 1
    have hsin2 : Real.sin (Real.pi * g t) =
        2 * Real.sin (Real.pi * g t / 2) * Real.cos (Real.pi * g t / 2) := by
      have h2 : Real.pi * g t = 2 * (Real.pi * g t / 2) := by ring
      conv_lhs => rw [h2]
      rw [Real.sin_two_mul]
    rw [hsin2, Real.tan_eq_sin_div_cos]
    field_simp [hsin_pos.ne', hcos_pos.ne']
    ring
  have hconst : φ s = φ 0 :=
    is_const_of_deriv_eq_zero (fun t => (hφd t).differentiableAt) (fun t => (hφd t).deriv) s 0
  have htan_s_pos : 0 < Real.tan (Real.pi * g s / 2) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by nlinarith [(hg_strict s).1]) (by nlinarith [(hg_strict s).2])
  have htan_0_pos : 0 < Real.tan (Real.pi * g 0 / 2) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by nlinarith [(hg_strict 0).1]) (by nlinarith [(hg_strict 0).2])
  have hlog_eq : Real.log (Real.tan (Real.pi * g s / 2)) =
      Real.pi ^ 2 * s + Real.log (Real.tan (Real.pi * g 0 / 2)) := by
    simp only [φ, mul_zero, sub_zero] at hconst
    linarith
  have htan_eq : Real.tan (Real.pi * g s / 2) =
      Real.exp (Real.pi ^ 2 * s) * Real.tan (Real.pi * g 0 / 2) := by
    have := congrArg Real.exp hlog_eq
    rwa [Real.exp_log htan_s_pos, Real.exp_add, Real.exp_log htan_0_pos] at this
  rw [morseFlow1D_eq_left (hg_strict 0).1 (hg_strict 0).2, ← htan_eq]
  rw [Real.arctan_tan (by nlinarith [(hg_strict s).1]) (by nlinarith [(hg_strict s).2])]
  field_simp [Real.pi_ne_zero]
  ring

/-! ### Simplex Morse flow and asymptotic vertices -/

/-- Global smooth Morse flow on `AN.FloerSimplex n`. -/
noncomputable def morseFlow (n : ℕ) (s : ℝ) (p : AN.FloerSimplex n) : AN.FloerSimplex n :=
  ⟨fun j => morseFlow1D s (p.val j),
    ⟨fun i j hij => morseFlow1D_mono s (p.property.2 i).1 (p.property.2 j).2 (p.property.1 hij),
     fun j => morseFlow1D_bounds (p.property.2 j).1 (p.property.2 j).2⟩⟩

theorem contDiff_morseFlow {n : ℕ} (p : AN.FloerSimplex n) :
    ContDiff ℝ ⊤ (fun s => (morseFlow n s p).val) := by
  rw [contDiff_pi]
  intro j
  exact contDiffOn_morseFlow1D.comp_contDiff (contDiff_id.prod contDiff_const)
    fun s => ⟨Set.mem_univ s, p.property.2 j⟩

theorem hasDerivAt_morseFlow {n : ℕ} (p : AN.FloerSimplex n) (s : ℝ) (j : Fin n) :
    HasDerivAt (fun t => (morseFlow n t p).val j)
      (AN.FloerSimplex.velocity (morseFlow n s p).val j) s :=
  hasDerivAt_morseFlow1D (p.property.2 j).1 (p.property.2 j).2 s

theorem morseFlow_mono_s {n : ℕ} (p : AN.FloerSimplex n) {s t : ℝ} (hst : s ≤ t) (j : Fin n) :
    (morseFlow n s p).val j ≤ (morseFlow n t p).val j :=
  morseFlow1D_mono_s (p.property.2 j).1 (p.property.2 j).2 hst

private lemma fin_upward_iff_ge {n : ℕ} {P : Fin n → Prop} [DecidablePred P]
    (hmono : ∀ ⦃i j : Fin n⦄, i ≤ j → P i → P j) (j : Fin n) :
    P j ↔ n ≤ j.val + (Finset.univ.filter P).card := by
  constructor
  · intro hj
    have hsub : Finset.Ici j ⊆ Finset.univ.filter P := by
      intro k hk
      simp only [Finset.mem_Ici, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact hmono hk hj
    have hcard := Finset.card_le_card hsub
    rw [Fin.card_Ici] at hcard
    omega
  · intro hle
    by_contra hnj
    have hsub : Finset.univ.filter P ⊆ Finset.Ioi j := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi] at hk ⊢
      by_contra hkj
      exact hnj (hmono (le_of_not_gt hkj) hk)
    have hcard := Finset.card_le_card hsub
    rw [Fin.card_Ioi] at hcard
    omega

/-- Left (`s → -∞`) asymptotic vertex index of `morseFlow n · p`. -/
noncomputable def leftVertex {n : ℕ} (p : AN.FloerSimplex n) : Fin (n + 1) :=
  ⟨(Finset.univ.filter (fun j : Fin n => p.val j = 1)).card, by
    have := Finset.card_le_univ (Finset.univ.filter (fun j : Fin n => p.val j = 1))
    simp only [Fintype.card_fin] at this
    omega⟩

/-- Right (`s → +∞`) asymptotic vertex index of `morseFlow n · p`. -/
noncomputable def rightVertex {n : ℕ} (p : AN.FloerSimplex n) : Fin (n + 1) :=
  ⟨(Finset.univ.filter (fun j : Fin n => 0 < p.val j)).card, by
    have := Finset.card_le_univ (Finset.univ.filter (fun j : Fin n => 0 < p.val j))
    simp only [Fintype.card_fin] at this
    omega⟩

theorem leftVertex_iff {n : ℕ} (p : AN.FloerSimplex n) (j : Fin n) :
    p.val j = 1 ↔ n ≤ j.val + (leftVertex p).val :=
  fin_upward_iff_ge (fun _ _ h hij => le_antisymm (p.property.2 _).2 (hij ▸ p.property.1 h)) j

theorem rightVertex_iff {n : ℕ} (p : AN.FloerSimplex n) (j : Fin n) :
    0 < p.val j ↔ n ≤ j.val + (rightVertex p).val :=
  fin_upward_iff_ge (fun _ _ h hij => lt_of_lt_of_le hij (p.property.1 h)) j

theorem leftVertex_le_rightVertex {n : ℕ} (p : AN.FloerSimplex n) :
    leftVertex p ≤ rightVertex p := by
  change (Finset.univ.filter (fun j : Fin n => p.val j = 1)).card ≤
    (Finset.univ.filter (fun j : Fin n => 0 < p.val j)).card
  refine Finset.card_le_card fun j hj => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  linarith

theorem morseFlow_tendsto_atBot {n : ℕ} (p : AN.FloerSimplex n) :
    Tendsto (fun s => morseFlow n s p) atBot (𝓝 (AN.FloerSimplex.vertex (leftVertex p))) := by
  rw [tendsto_subtype_rng, tendsto_pi_nhds]
  intro j
  change Tendsto (fun s => morseFlow1D s (p.val j)) atBot
    (𝓝 (if n ≤ j.val + (leftVertex p).val then 1 else 0))
  by_cases h : p.val j = 1
  · rw [if_pos ((leftVertex_iff p j).mp h), h]
    simpa only [morseFlow1D_one_x] using tendsto_const_nhds
  · rw [if_neg (mt (leftVertex_iff p j).mpr h)]
    exact morseFlow1D_tendsto_atBot (p.property.2 j).1 (lt_of_le_of_ne (p.property.2 j).2 h)

theorem morseFlow_tendsto_atTop {n : ℕ} (p : AN.FloerSimplex n) :
    Tendsto (fun s => morseFlow n s p) atTop (𝓝 (AN.FloerSimplex.vertex (rightVertex p))) := by
  rw [tendsto_subtype_rng, tendsto_pi_nhds]
  intro j
  change Tendsto (fun s => morseFlow1D s (p.val j)) atTop
    (𝓝 (if n ≤ j.val + (rightVertex p).val then 1 else 0))
  by_cases h : 0 < p.val j
  · rw [if_pos ((rightVertex_iff p j).mp h)]
    exact morseFlow1D_tendsto_atTop h (p.property.2 j).2
  · rw [if_neg (mt (rightVertex_iff p j).mpr h)]
    have h0 : p.val j = 0 := le_antisymm (le_of_not_gt h) (p.property.2 j).1
    rw [h0]
    simpa only [morseFlow1D_zero_x] using tendsto_const_nhds

theorem vertex_left_le_morseFlow {n : ℕ} (p : AN.FloerSimplex n) (s : ℝ) (j : Fin n) :
    (AN.FloerSimplex.vertex (leftVertex p)).val j ≤ (morseFlow n s p).val j := by
  change (if n ≤ j.val + (leftVertex p).val then (1 : ℝ) else 0) ≤ morseFlow1D s (p.val j)
  split_ifs with h
  · rw [(leftVertex_iff p j).mpr h, morseFlow1D_one_x]
  · exact (morseFlow1D_bounds (p.property.2 j).1 (p.property.2 j).2).1

theorem morseFlow_le_vertex_right {n : ℕ} (p : AN.FloerSimplex n) (s : ℝ) (j : Fin n) :
    (morseFlow n s p).val j ≤ (AN.FloerSimplex.vertex (rightVertex p)).val j := by
  change morseFlow1D s (p.val j) ≤ (if n ≤ j.val + (rightVertex p).val then (1 : ℝ) else 0)
  split_ifs with h
  · exact (morseFlow1D_bounds (p.property.2 j).1 (p.property.2 j).2).2
  · have h0 : p.val j = 0 :=
      le_antisymm (le_of_not_gt (mt (rightVertex_iff p j).mp h)) (p.property.2 j).1
    rw [h0, morseFlow1D_zero_x]

/-! ### Coordinate sum potential and path monotonicity -/

/-- Sum of simplex coordinates `∑_j x_j`; equals `v.val` at `AN.FloerSimplex.vertex v`. -/
def coordSum {n : ℕ} (x : AN.FloerSimplex n) : ℝ := ∑ j : Fin n, x.val j

theorem coordSum_vertex {n : ℕ} (v : Fin (n + 1)) :
    coordSum (AN.FloerSimplex.vertex v) = (v.val : ℝ) := by
  unfold coordSum AN.FloerSimplex.vertex
  dsimp only
  rw [Finset.sum_boole]
  congr 1
  have hbij : Finset.univ.filter (fun j : Fin n => n ≤ j.val + v.val) =
      (Finset.Ico (n - v.val) n).attach.map
        ⟨fun x => ⟨x.1, (Finset.mem_Ico.mp x.2).2⟩, fun a b h => by
          ext; exact congrArg Fin.val h⟩ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Finset.mem_attach, Function.Embedding.coeFn_mk, Subtype.exists, Finset.mem_Ico]
    constructor
    · intro hj
      exact ⟨j.val, ⟨by omega, j.isLt⟩, Fin.ext rfl⟩
    · rintro ⟨a, ⟨ha1, ha2⟩, hja⟩
      have : j.val = a := congrArg Fin.val hja.symm
      omega
  rw [hbij, Finset.card_map, Finset.card_attach, Nat.card_Ico]
  omega

theorem coordSum_mono {n : ℕ} {x y : AN.FloerSimplex n} (h : ∀ j, x.val j ≤ y.val j) :
    coordSum x ≤ coordSum y :=
  Finset.sum_le_sum fun j _ => h j

theorem continuous_coordSum {n : ℕ} : Continuous (coordSum (n := n)) :=
  continuous_finset_sum _ fun j _ => (continuous_apply j).comp continuous_subtype_val

/-- Monotonicity of a `FloerMorsePath` along a single piece. -/
theorem floerMorsePath_mono_s {n k : ℕ} (L : AN.FloerMorsePath n k) (p : Fin k)
    {s t : ℝ} (hst : s ≤ t) (j : Fin n) :
    (L.line p s).val j ≤ (L.line p t).val j :=
  scalar_ode_monotone (fun u => (L.line p u).property.2 j) (fun u => L.flow p u j) hst

/-- A `FloerMorsePath` piece is always sandwiched between its left and right vertices. -/
theorem floerMorsePath_between_vertices {n k : ℕ} (L : AN.FloerMorsePath n k)
    (p : Fin k) (s : ℝ) (j : Fin n) :
    (AN.FloerSimplex.vertex (L.vertex p.castSucc)).val j ≤ (L.line p s).val j ∧
    (L.line p s).val j ≤ (AN.FloerSimplex.vertex (L.vertex p.succ)).val j := by
  constructor
  · have ht : Tendsto (fun t => (L.line p t).val j) atBot
        (𝓝 ((AN.FloerSimplex.vertex (L.vertex p.castSucc)).val j)) :=
      ((continuous_apply j).comp continuous_subtype_val).continuousAt.tendsto.comp (L.leftLimit p)
    exact le_of_tendsto ht ((eventually_le_atBot s).mono fun t hts => floerMorsePath_mono_s L p hts j)
  · have ht : Tendsto (fun t => (L.line p t).val j) atTop
        (𝓝 ((AN.FloerSimplex.vertex (L.vertex p.succ)).val j)) :=
      ((continuous_apply j).comp continuous_subtype_val).continuousAt.tendsto.comp (L.rightLimit p)
    exact ge_of_tendsto ht ((eventually_ge_atTop s).mono fun t hst => floerMorsePath_mono_s L p hst j)

/-- Vertex coordinates are monotone in the vertex index. -/
theorem vertex_mono {n : ℕ} {u v : Fin (n + 1)} (huv : u ≤ v) (j : Fin n) :
    (AN.FloerSimplex.vertex u).val j ≤ (AN.FloerSimplex.vertex v).val j := by
  change (if n ≤ j.val + u.val then (1 : ℝ) else 0) ≤ if n ≤ j.val + v.val then 1 else 0
  change u.val ≤ v.val at huv
  split_ifs with h1 h2
  · norm_num
  · omega
  · norm_num
  · norm_num

/-- Global monotonicity of a `FloerMorsePath` across pieces and `s`. -/
theorem floerMorsePath_mono_piece {n k : ℕ} (L : AN.FloerMorsePath n k)
    {p q : Fin k} {s t : ℝ} (hpq : p ≤ q) (h : p = q → s ≤ t) (j : Fin n) :
    (L.line p s).val j ≤ (L.line q t).val j := by
  rcases eq_or_lt_of_le hpq with rfl | hlt
  · exact floerMorsePath_mono_s L p (h rfl) j
  · have h1 := (floerMorsePath_between_vertices L p s j).2
    have h2 : L.vertex p.succ ≤ L.vertex q.castSucc :=
      L.ordered (show p.succ ≤ q.castSucc by
        change p.val + 1 ≤ q.val; exact hlt)
    have h3 := (floerMorsePath_between_vertices L q t j).1
    exact h1.trans ((vertex_mono h2 j).trans h3)

/-- Any `FloerMorsePath` piece is given by `morseFlow` from any shift point `s₀`. -/
theorem floerMorsePath_eq_morseFlow {n k : ℕ} (L : AN.FloerMorsePath n k)
    (p : Fin k) (s₀ s : ℝ) (j : Fin n) :
    (L.line p (s + s₀)).val j = (morseFlow n s (L.line p s₀)).val j :=
  morseFlow1D_unique (fun u => (L.line p u).property.2 j) (fun u => L.flow p u j) s₀ s

/-- `AN.floerSimplex n` is compact as a closed subset of `[0, 1]^n`. -/
theorem isCompact_floerSimplex (n : ℕ) : IsCompact (AN.floerSimplex n) := by
  have hbox : IsCompact (Set.pi Set.univ fun _ : Fin n => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hsub : AN.floerSimplex n ⊆ Set.pi Set.univ fun _ : Fin n => Set.Icc (0 : ℝ) 1 :=
    fun x hx j _ => hx.2 j
  have hclosed : IsClosed (AN.floerSimplex n) := by
    have heq : AN.floerSimplex n =
        (⋂ (i : Fin n) (j : Fin n) (_ : i ≤ j), {x : Fin n → ℝ | x i ≤ x j}) ∩
        (Set.pi Set.univ fun _ : Fin n => Set.Icc (0 : ℝ) 1) := by
      ext x
      simp only [AN.floerSimplex, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]
      exact ⟨fun ⟨hm, hb⟩ => ⟨fun i j hij => hm hij, hb⟩,
        fun ⟨hm, hb⟩ => ⟨fun i j hij => hm i j hij, hb⟩⟩
    rw [heq]
    refine IsClosed.inter ?_ (isClosed_set_pi fun _ _ => isClosed_Icc)
    refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_
    exact isClosed_le (continuous_apply i) (continuous_apply j)
  exact hbox.of_isClosed_subset hclosed hsub

/-- Subsequence extraction in the compact metrizable space `Fin k → AN.FloerSimplex n`. -/
theorem extract_simplex_subseq {n k : ℕ} (pSeq : ℕ → Fin k → AN.FloerSimplex n) :
    ∃ (p_lim : Fin k → AN.FloerSimplex n) (ψ : ℕ → ℕ),
      StrictMono ψ ∧ Tendsto (pSeq ∘ ψ) atTop (𝓝 p_lim) := by
  letI : CompactSpace (AN.FloerSimplex n) :=
    isCompact_iff_compactSpace.mp (isCompact_floerSimplex n)
  obtain ⟨p_lim, -, ψ, hψ, ht⟩ := isCompact_univ.tendsto_subseq
    (fun m => Set.mem_univ (pSeq m))
  exact ⟨p_lim, ψ, hψ, ht⟩

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitMorse
end
