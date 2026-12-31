import ImplicitAtlas.Specs.Full.HF.TrajCompactSplit

/-!
# Explicit Morse flow on `Δⁿ`, smooth periodic simplex surjection, and periodic coordinate bump

Provides three self-contained elementary ingredients for the Gromov graph lift of rescaled Floer
trajectories:
1. `morseFlow1`: the explicit `C^∞` flow of `x' = π sin(π x)` on `ℝ × (-1/2, 3/2)` preserving
   `[0, 1]` and order, together with ODE uniqueness for `IsRescaledMorsePath`.
2. `simplexCoord`: a `C^∞`, coordinatewise `1`-periodic map `(Fin n → ℝ) → (Fin n → ℝ)` landing in
   `AN.floerSimplex n` and surjecting onto `AN.FloerSimplex n`.
3. `bumpPeriod`: a `C^∞`, `1`-periodic function `ℝ → ℝ` equal to `2π u` on `[-1/4, 1/4]`.
-/

noncomputable section

open scoped Classical Manifold ContDiff Topology
open Set Filter

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocalGraph.MorseFlow

open ImplicitAtlas.Full ImplicitAtlas.Full.HF.TrajCompactSplit

/-! ### 1. Explicit 1D Morse flow `x' = π sin(π x)` -/

/-- Branch of the 1D Morse flow valid on `ℝ × (-1, 1)`. -/
def morseFlow1Low (τ x : ℝ) : ℝ :=
  (2 / Real.pi) * Real.arctan (Real.exp (Real.pi ^ 2 * τ) * Real.tan (Real.pi * x / 2))

/-- Branch of the 1D Morse flow valid on `ℝ × (0, 2)`. -/
def morseFlow1High (τ x : ℝ) : ℝ :=
  1 - (2 / Real.pi) * Real.arctan (Real.exp (-(Real.pi ^ 2 * τ)) * Real.tan (Real.pi * (1 - x) / 2))

/-- Global 1D Morse flow on `ℝ × [0, 1]`, smooth on `ℝ × (-1/2, 3/2)`. -/
def morseFlow1 (τ x : ℝ) : ℝ :=
  if x < 1 / 2 then morseFlow1Low τ x else morseFlow1High τ x

theorem morseFlow1Low_eq_high (τ : ℝ) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    morseFlow1Low τ x = morseFlow1High τ x := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have harg0 : 0 < Real.pi * x / 2 := by positivity
  have harg1 : Real.pi * x / 2 < Real.pi / 2 := by
    have : Real.pi * x < Real.pi * 1 := mul_lt_mul_of_pos_left hx1 hpi
    linarith only [this]
  have htan_pos : 0 < Real.tan (Real.pi * x / 2) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two harg0 harg1
  have htan_comp : Real.tan (Real.pi * (1 - x) / 2) = (Real.tan (Real.pi * x / 2))⁻¹ := by
    have hsub : Real.pi * (1 - x) / 2 = Real.pi / 2 - Real.pi * x / 2 := by ring
    rw [hsub, Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub,
      Real.tan_eq_sin_div_cos, inv_div]
  set u : ℝ := Real.exp (Real.pi ^ 2 * τ) * Real.tan (Real.pi * x / 2)
  have hu_pos : 0 < u := mul_pos (Real.exp_pos _) htan_pos
  have hinv : Real.exp (-(Real.pi ^ 2 * τ)) * Real.tan (Real.pi * (1 - x) / 2) = u⁻¹ := by
    rw [htan_comp, Real.exp_neg]
    dsimp only [u]
    rw [mul_inv]
  unfold morseFlow1Low morseFlow1High
  rw [hinv, Real.arctan_inv_of_pos hu_pos]
  have hpi_ne : Real.pi ≠ 0 := hpi.ne'
  field_simp [hpi_ne]
  ring

theorem morseFlow1_eq_low (τ : ℝ) {x : ℝ} (hx : x < 1) :
    morseFlow1 τ x = morseFlow1Low τ x := by
  unfold morseFlow1
  split_ifs with h
  · rfl
  · exact (morseFlow1Low_eq_high τ (by linarith only [h]) hx).symm

theorem morseFlow1_eq_high (τ : ℝ) {x : ℝ} (hx : 0 < x) :
    morseFlow1 τ x = morseFlow1High τ x := by
  unfold morseFlow1
  split_ifs with h
  · exact morseFlow1Low_eq_high τ hx (by linarith only [h])
  · rfl

theorem morseFlow1_zero (τ : ℝ) : morseFlow1 τ 0 = 0 := by
  rw [morseFlow1_eq_low τ zero_lt_one]
  simp [morseFlow1Low]

theorem morseFlow1_one (τ : ℝ) : morseFlow1 τ 1 = 1 := by
  rw [morseFlow1_eq_high τ zero_lt_one]
  simp [morseFlow1High]

theorem morseFlow1_zero_time {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    morseFlow1 0 x = x := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := hpi.ne'
  by_cases h : x < 1 / 2
  · rw [morseFlow1_eq_low 0 (by linarith only [h])]
    unfold morseFlow1Low
    simp only [mul_zero, Real.exp_zero, one_mul]
    have hlo : -(Real.pi / 2) < Real.pi * x / 2 := by nlinarith only [hpi, hx0]
    have hhi : Real.pi * x / 2 < Real.pi / 2 := by nlinarith only [hpi, h]
    rw [Real.arctan_tan hlo hhi]
    field_simp [hpi_ne]
    ring
  · rw [morseFlow1_eq_high 0 (by linarith only [h])]
    unfold morseFlow1High
    simp only [mul_zero, neg_zero, Real.exp_zero, one_mul]
    have hlo : -(Real.pi / 2) < Real.pi * (1 - x) / 2 := by nlinarith only [hpi, hx1]
    have hhi : Real.pi * (1 - x) / 2 < Real.pi / 2 := by nlinarith only [hpi, h]
    rw [Real.arctan_tan hlo hhi]
    field_simp [hpi_ne]
    ring

theorem morseFlow1_mem_Icc (τ : ℝ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ morseFlow1 τ x ∧ morseFlow1 τ x ≤ 1 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  by_cases h : x < 1 / 2
  · rw [morseFlow1_eq_low τ (by linarith only [h])]
    unfold morseFlow1Low
    have harg0 : 0 ≤ Real.pi * x / 2 := by positivity
    have harg1 : Real.pi * x / 2 < Real.pi / 2 := by nlinarith only [hpi, h]
    have htan : 0 ≤ Real.tan (Real.pi * x / 2) := by
      rcases eq_or_lt_of_le hx0 with rfl | hxpos
      · simp
      · exact (Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) harg1).le
    have hu : 0 ≤ Real.exp (Real.pi ^ 2 * τ) * Real.tan (Real.pi * x / 2) :=
      mul_nonneg (Real.exp_pos _).le htan
    have ha0 : 0 ≤ Real.arctan (Real.exp (Real.pi ^ 2 * τ) * Real.tan (Real.pi * x / 2)) := by
      simpa [Real.arctan_zero] using Real.arctan_le_arctan hu
    have ha1 : Real.arctan (Real.exp (Real.pi ^ 2 * τ) * Real.tan (Real.pi * x / 2)) < Real.pi / 2 :=
      Real.arctan_lt_pi_div_two _
    constructor
    · positivity
    · have h2 : (2 / Real.pi) * (Real.pi / 2) = 1 := by field_simp [hpi.ne']
      nlinarith only [h2, ha1, div_pos (show (0 : ℝ) < 2 by norm_num) hpi]
  · rw [morseFlow1_eq_high τ (by linarith only [h])]
    unfold morseFlow1High
    have harg1 : Real.pi * (1 - x) / 2 < Real.pi / 2 := by nlinarith only [hpi, h]
    have htan : 0 ≤ Real.tan (Real.pi * (1 - x) / 2) := by
      rcases eq_or_lt_of_le hx1 with rfl | hxlt
      · simp
      · exact (Real.tan_pos_of_pos_of_lt_pi_div_two (by nlinarith only [hpi, hxlt]) harg1).le
    have hu : 0 ≤ Real.exp (-(Real.pi ^ 2 * τ)) * Real.tan (Real.pi * (1 - x) / 2) :=
      mul_nonneg (Real.exp_pos _).le htan
    have ha0 : 0 ≤ Real.arctan (Real.exp (-(Real.pi ^ 2 * τ)) * Real.tan (Real.pi * (1 - x) / 2)) := by
      simpa [Real.arctan_zero] using Real.arctan_le_arctan hu
    have ha1 : Real.arctan (Real.exp (-(Real.pi ^ 2 * τ)) * Real.tan (Real.pi * (1 - x) / 2)) <
        Real.pi / 2 :=
      Real.arctan_lt_pi_div_two _
    have h2 : (2 / Real.pi) * (Real.pi / 2) = 1 := by field_simp [hpi.ne']
    have hpos : 0 < 2 / Real.pi := div_pos (by norm_num) hpi
    constructor <;> nlinarith only [h2, ha0, ha1, hpos]

theorem morseFlow1_mono (τ : ℝ) {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 1) :
    morseFlow1 τ x ≤ morseFlow1 τ y := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpos : 0 < 2 / Real.pi := div_pos (by norm_num) hpi
  by_cases hy : y < 1
  · rw [morseFlow1_eq_low τ (lt_of_le_of_lt hxy hy), morseFlow1_eq_low τ hy]
    unfold morseFlow1Low
    refine mul_le_mul_of_nonneg_left (Real.arctan_le_arctan ?_) hpos.le
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    refine Real.strictMonoOn_tan.monotoneOn ?_ ?_ (by nlinarith only [hpi, hxy])
    · exact ⟨by nlinarith only [hpi, hx0], by nlinarith only [hpi, hxy, hy]⟩
    · exact ⟨by nlinarith only [hpi, hx0, hxy], by nlinarith only [hpi, hy]⟩
  · have hy_eq : y = 1 := le_antisymm hy1 (not_lt.mp hy)
    rw [hy_eq, morseFlow1_one]
    exact (morseFlow1_mem_Icc τ hx0 (hxy.trans hy1)).2

theorem contDiffOn_morseFlow1Low :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => morseFlow1Low p.1 p.2) (Set.univ ×ˢ Set.Ioo (-1 / 2) (3 / 4)) := by
  intro p hp
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcos : Real.cos (Real.pi * p.2 / 2) ≠ 0 := by
    have hlo : -(Real.pi / 2) < Real.pi * p.2 / 2 := by nlinarith only [hpi, hp.2.1]
    have hhi : Real.pi * p.2 / 2 < Real.pi / 2 := by nlinarith only [hpi, hp.2.2]
    exact (Real.cos_pos_of_mem_Ioo ⟨hlo, hhi⟩).ne'
  have htan : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => Real.tan (Real.pi * q.2 / 2)) p := by
    have harg : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => Real.pi * q.2 / 2) p :=
      (contDiffAt_const.mul contDiffAt_snd).div_const 2
    have hsin : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => Real.sin (Real.pi * q.2 / 2)) p :=
      Real.contDiff_sin.contDiffAt.comp p harg
    have hcos_cd : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => Real.cos (Real.pi * q.2 / 2)) p :=
      Real.contDiff_cos.contDiffAt.comp p harg
    have hdiv : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => Real.sin (Real.pi * q.2 / 2) /
        Real.cos (Real.pi * q.2 / 2)) p := hsin.div hcos_cd hcos
    exact hdiv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => Real.tan_eq_sin_div_cos _)
  have hexp : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => Real.exp (Real.pi ^ 2 * q.1)) p := by fun_prop
  have hat : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => morseFlow1Low q.1 q.2) p := by
    unfold morseFlow1Low
    exact contDiffAt_const.mul (Real.contDiff_arctan.contDiffAt.comp p (hexp.mul htan))
  exact hat.contDiffWithinAt

theorem contDiffOn_morseFlow1High :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => morseFlow1High p.1 p.2) (Set.univ ×ˢ Set.Ioo (1 / 4) (3 / 2)) := by
  intro p hp
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcos : Real.cos (Real.pi * (1 - p.2) / 2) ≠ 0 := by
    have hlo : -(Real.pi / 2) < Real.pi * (1 - p.2) / 2 := by nlinarith only [hpi, hp.2.2]
    have hhi : Real.pi * (1 - p.2) / 2 < Real.pi / 2 := by nlinarith only [hpi, hp.2.1]
    exact (Real.cos_pos_of_mem_Ioo ⟨hlo, hhi⟩).ne'
  have htan : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => Real.tan (Real.pi * (1 - q.2) / 2)) p := by
    have harg : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => Real.pi * (1 - q.2) / 2) p :=
      (contDiffAt_const.mul (contDiffAt_const.sub contDiffAt_snd)).div_const 2
    have hsin : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => Real.sin (Real.pi * (1 - q.2) / 2)) p :=
      Real.contDiff_sin.contDiffAt.comp p harg
    have hcos_cd : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => Real.cos (Real.pi * (1 - q.2) / 2)) p :=
      Real.contDiff_cos.contDiffAt.comp p harg
    have hdiv : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => Real.sin (Real.pi * (1 - q.2) / 2) /
        Real.cos (Real.pi * (1 - q.2) / 2)) p := hsin.div hcos_cd hcos
    exact hdiv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => Real.tan_eq_sin_div_cos _)
  have hexp : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => Real.exp (-(Real.pi ^ 2 * q.1))) p := by fun_prop
  have hat : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => morseFlow1High q.1 q.2) p := by
    unfold morseFlow1High
    exact contDiffAt_const.sub (contDiffAt_const.mul (Real.contDiff_arctan.contDiffAt.comp p (hexp.mul htan)))
  exact hat.contDiffWithinAt

theorem contDiffOn_morseFlow1 :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => morseFlow1 p.1 p.2) (Set.univ ×ˢ Set.Ioo (-1 / 2) (3 / 2)) := by
  intro p hp
  by_cases h : p.2 < 3 / 4
  · have hmem : p ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioo (-1 / 2 : ℝ) (3 / 4) := ⟨trivial, hp.2.1, h⟩
    have hopen : IsOpen ((Set.univ : Set ℝ) ×ˢ Set.Ioo (-1 / 2 : ℝ) (3 / 4)) :=
      isOpen_univ.prod isOpen_Ioo
    have hcd : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => morseFlow1Low q.1 q.2) p :=
      contDiffOn_morseFlow1Low.contDiffAt (hopen.mem_nhds hmem)
    have hev : (fun q : ℝ × ℝ => morseFlow1 q.1 q.2) =ᶠ[𝓝 p]
        (fun q : ℝ × ℝ => morseFlow1Low q.1 q.2) := by
      filter_upwards [hopen.mem_nhds hmem] with q hq
      exact morseFlow1_eq_low q.1 (by linarith only [hq.2.2])
    exact (hcd.congr_of_eventuallyEq hev).contDiffWithinAt
  · have hmem : p ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioo (1 / 4 : ℝ) (3 / 2) :=
      ⟨trivial, by linarith only [h], hp.2.2⟩
    have hopen : IsOpen ((Set.univ : Set ℝ) ×ˢ Set.Ioo (1 / 4 : ℝ) (3 / 2)) :=
      isOpen_univ.prod isOpen_Ioo
    have hcd : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => morseFlow1High q.1 q.2) p :=
      contDiffOn_morseFlow1High.contDiffAt (hopen.mem_nhds hmem)
    have hev : (fun q : ℝ × ℝ => morseFlow1 q.1 q.2) =ᶠ[𝓝 p]
        (fun q : ℝ × ℝ => morseFlow1High q.1 q.2) := by
      filter_upwards [hopen.mem_nhds hmem] with q hq
      exact morseFlow1_eq_high q.1 (by linarith only [hq.2.1])
    exact (hcd.congr_of_eventuallyEq hev).contDiffWithinAt

private theorem sin_two_arctan (u : ℝ) :
    Real.sin (2 * Real.arctan u) = 2 * u / (1 + u ^ 2) := by
  rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  have hpos : 0 < 1 + u ^ 2 := by positivity
  have hsq : Real.sqrt (1 + u ^ 2) * Real.sqrt (1 + u ^ 2) = 1 + u ^ 2 :=
    Real.mul_self_sqrt hpos.le
  have hsqrt_ne : Real.sqrt (1 + u ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hsqrt_ne]

theorem hasDerivAt_morseFlow1 (τ : ℝ) {x : ℝ} (_hx0 : 0 ≤ x) (_hx1 : x ≤ 1) :
    HasDerivAt (fun s => morseFlow1 s x) (Real.pi * Real.sin (Real.pi * morseFlow1 τ x)) τ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi_ne : Real.pi ≠ 0 := hpi.ne'
  by_cases h : x < 1 / 2
  · have heq : (fun s => morseFlow1 s x) = fun s => morseFlow1Low s x :=
      funext fun s => morseFlow1_eq_low s (by linarith only [h])
    rw [heq]
    set c : ℝ := Real.tan (Real.pi * x / 2)
    set u : ℝ := Real.exp (Real.pi ^ 2 * τ) * c
    have hu_deriv : HasDerivAt (fun s => Real.exp (Real.pi ^ 2 * s) * c) (Real.pi ^ 2 * u) τ := by
      have h1 : HasDerivAt (fun s => Real.pi ^ 2 * s) (Real.pi ^ 2) τ := by
        simpa using (hasDerivAt_id τ).const_mul (Real.pi ^ 2)
      have h2 := h1.exp.mul_const c
      refine h2.congr_deriv ?_
      dsimp only [u]
      ring
    have hat := (hu_deriv.arctan).const_mul (2 / Real.pi)
    refine hat.congr_deriv ?_
    rw [morseFlow1_eq_low τ (by linarith only [h])]
    have harg : Real.pi * morseFlow1Low τ x = 2 * Real.arctan u := by
      unfold morseFlow1Low
      dsimp only [u, c]
      field_simp [hpi_ne]
    rw [harg, sin_two_arctan]
    change 2 / Real.pi * (1 / (1 + u ^ 2) * (Real.pi ^ 2 * u)) = Real.pi * (2 * u / (1 + u ^ 2))
    have hpos : (1 + u ^ 2 : ℝ) ≠ 0 := by positivity
    field_simp [hpi_ne, hpos]
    ring
  · have heq : (fun s => morseFlow1 s x) = fun s => morseFlow1High s x :=
      funext fun s => morseFlow1_eq_high s (by linarith only [h])
    rw [heq]
    set c : ℝ := Real.tan (Real.pi * (1 - x) / 2)
    set u : ℝ := Real.exp (-(Real.pi ^ 2 * τ)) * c
    have hu_deriv : HasDerivAt (fun s => Real.exp (-(Real.pi ^ 2 * s)) * c)
        (-(Real.pi ^ 2 * u)) τ := by
      have h1 : HasDerivAt (fun s => -(Real.pi ^ 2 * s)) (-(Real.pi ^ 2)) τ := by
        simpa using ((hasDerivAt_id τ).const_mul (Real.pi ^ 2)).neg
      have h2 := h1.exp.mul_const c
      refine h2.congr_deriv ?_
      dsimp only [u]
      ring
    have hat := (hasDerivAt_const τ (1 : ℝ)).sub ((hu_deriv.arctan).const_mul (2 / Real.pi))
    refine hat.congr_deriv ?_
    rw [morseFlow1_eq_high τ (by linarith only [h])]
    have harg : Real.pi * morseFlow1High τ x = Real.pi - 2 * Real.arctan u := by
      unfold morseFlow1High
      dsimp only [u, c]
      field_simp [hpi_ne]
    rw [harg, Real.sin_pi_sub, sin_two_arctan]
    change 0 - 2 / Real.pi * (1 / (1 + u ^ 2) * -(Real.pi ^ 2 * u)) = Real.pi * (2 * u / (1 + u ^ 2))
    have hpos : (1 + u ^ 2 : ℝ) ≠ 0 := by positivity
    field_simp [hpi_ne, hpos]
    ring

/-- The `n`-dimensional Morse flow on `AN.FloerSimplex n`. -/
def morseFlow {n : ℕ} (τ : ℝ) (p : AN.FloerSimplex n) : AN.FloerSimplex n :=
  ⟨fun j => morseFlow1 τ (p.val j), by
    refine ⟨?_, ?_⟩
    · intro j k hjk
      exact morseFlow1_mono τ (p.property.2 j).1 (p.property.1 hjk) (p.property.2 k).2
    · intro j
      exact morseFlow1_mem_Icc τ (p.property.2 j).1 (p.property.2 j).2⟩

private theorem abs_sin_sub_sin_le (a b : ℝ) : |Real.sin a - Real.sin b| ≤ |a - b| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := Real.sin) (C := 1)
    (fun x _ => Real.differentiableAt_sin)
    (fun x _ => by rw [Real.deriv_sin, Real.norm_eq_abs]; exact Real.abs_cos_le_one x)
    convex_univ (Set.mem_univ b) (Set.mem_univ a)
  simpa [Real.norm_eq_abs] using h

/-- Uniqueness for the 1D ODE `f'(s) = r * π * sin(π * f(s))` on all of `ℝ`. -/
theorem ode_unique_1d {r : ℝ} (hr : 0 ≤ r) {f g : ℝ → ℝ}
    (hf : ∀ s, HasDerivAt f (r * (Real.pi * Real.sin (Real.pi * f s))) s)
    (hg : ∀ s, HasDerivAt g (r * (Real.pi * Real.sin (Real.pi * g s))) s)
    (h0 : f 0 = g 0) (s : ℝ) : f s = g s := by
  set K : ℝ := r * Real.pi ^ 2
  have hK : 0 ≤ K := by positivity
  have hquad : ∀ a b : ℝ,
      |2 * (a - b) * (r * Real.pi * (Real.sin (Real.pi * a) - Real.sin (Real.pi * b)))| ≤
        2 * K * (a - b) ^ 2 := by
    intro a b
    have hlip : |Real.sin (Real.pi * a) - Real.sin (Real.pi * b)| ≤ Real.pi * |a - b| := by
      have h1 := abs_sin_sub_sin_le (Real.pi * a) (Real.pi * b)
      have h2 : |Real.pi * a - Real.pi * b| = Real.pi * |a - b| := by
        rw [← mul_sub, abs_mul, abs_of_pos Real.pi_pos]
      linarith only [h1, h2]
    have h3 : |2 * (a - b) * (r * Real.pi * (Real.sin (Real.pi * a) - Real.sin (Real.pi * b)))| =
        2 * r * Real.pi * |a - b| * |Real.sin (Real.pi * a) - Real.sin (Real.pi * b)| := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        abs_of_nonneg hr, abs_of_pos Real.pi_pos]
      ring
    rw [h3]
    calc 2 * r * Real.pi * |a - b| * |Real.sin (Real.pi * a) - Real.sin (Real.pi * b)|
        ≤ 2 * r * Real.pi * |a - b| * (Real.pi * |a - b|) :=
          mul_le_mul_of_nonneg_left hlip (by positivity)
      _ = 2 * K * (|a - b| ^ 2) := by dsimp only [K]; ring
      _ = 2 * K * (a - b) ^ 2 := by rw [sq_abs]
  have hstep : ∀ (f1 g1 : ℝ → ℝ) (sign : ℝ), (sign = 1 ∨ sign = -1) →
      (∀ t, HasDerivAt f1 (sign * (r * (Real.pi * Real.sin (Real.pi * f1 t)))) t) →
      (∀ t, HasDerivAt g1 (sign * (r * (Real.pi * Real.sin (Real.pi * g1 t)))) t) →
      f1 0 = g1 0 → ∀ b : ℝ, 0 ≤ b → f1 b = g1 b := by
    intro f1 g1 sign hsign hf1 hg1 h01 b hb
    let E : ℝ → ℝ := fun t => Real.exp (-(2 * K * t)) * (f1 t - g1 t) ^ 2
    have hE_deriv : ∀ t, HasDerivAt E
        (Real.exp (-(2 * K * t)) *
          (-(2 * K) * (f1 t - g1 t) ^ 2 +
            sign * (2 * (f1 t - g1 t) * (r * Real.pi * (Real.sin (Real.pi * f1 t) - Real.sin (Real.pi * g1 t)))))) t := by
      intro t
      have h1 : HasDerivAt (fun u => Real.exp (-(2 * K * u)))
          (Real.exp (-(2 * K * t)) * (-(2 * K))) t := by
        have ha1 : HasDerivAt (fun u => -(2 * K * u)) (-(2 * K)) t := by
          simpa using ((hasDerivAt_id t).const_mul (2 * K)).neg
        exact ha1.exp
      have h2 : HasDerivAt (fun u => (f1 u - g1 u) ^ 2)
          (2 * (f1 t - g1 t) * (sign * (r * (Real.pi * Real.sin (Real.pi * f1 t))) -
            sign * (r * (Real.pi * Real.sin (Real.pi * g1 t))))) t := by
        simpa [pow_one] using ((hf1 t).sub (hg1 t)).pow 2
      exact (h1.mul h2).congr_deriv (by ring)
    have hE_anti : Antitone E := by
      refine antitone_of_deriv_nonpos (fun t => (hE_deriv t).differentiableAt) fun t => ?_
      rw [(hE_deriv t).deriv]
      refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
      have hq := hquad (f1 t) (g1 t)
      rcases hsign with rfl | rfl
      · have hle := le_abs_self (2 * (f1 t - g1 t) * (r * Real.pi * (Real.sin (Real.pi * f1 t) - Real.sin (Real.pi * g1 t))))
        linarith only [hq, hle]
      · have hle := neg_le_abs (2 * (f1 t - g1 t) * (r * Real.pi * (Real.sin (Real.pi * f1 t) - Real.sin (Real.pi * g1 t))))
        linarith only [hq, hle]
    have hEb : E b ≤ 0 := by
      have hEa : E 0 = 0 := by simp [E, h01]
      exact (hE_anti hb).trans_eq hEa
    have hsq : (f1 b - g1 b) ^ 2 ≤ 0 := by
      have hpos := Real.exp_pos (-(2 * K * b))
      have hEb' : Real.exp (-(2 * K * b)) * (f1 b - g1 b) ^ 2 ≤ 0 := hEb
      nlinarith only [hEb', hpos]
    have h0' : f1 b - g1 b = 0 := sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
    linarith only [h0']
  rcases le_total 0 s with hs | hs
  · exact hstep f g 1 (Or.inl rfl) (fun t => by simpa using hf t) (fun t => by simpa using hg t) h0 s hs
  · have hrev := hstep (fun t => f (-t)) (fun t => g (-t)) (-1) (Or.inr rfl)
      (fun t => ((hf (-t)).comp t (hasDerivAt_neg t)).congr_deriv (by ring))
      (fun t => ((hg (-t)).comp t (hasDerivAt_neg t)).congr_deriv (by ring))
      (by simpa using h0) (-s) (neg_nonneg.mpr hs)
    simpa using hrev

theorem isRescaledMorsePath_eq_morseFlow {n : ℕ} {r : ℝ} {ℓ : ℝ → AN.FloerSimplex n}
    (hℓ : IsRescaledMorsePath r ℓ) (s₀ s : ℝ) :
    ℓ (s₀ + s) = morseFlow (r * s) (ℓ s₀) := by
  apply Subtype.ext
  funext j
  have hp := (ℓ s₀).property.2 j
  refine ode_unique_1d hℓ.1 (f := fun t => (ℓ (s₀ + t)).val j)
    (g := fun t => morseFlow1 (r * t) ((ℓ s₀).val j)) ?_ ?_ ?_ s
  · intro t
    have h1 := hℓ.2.2.2 (s₀ + t) j
    have h2 : HasDerivAt (fun u => s₀ + u) 1 t := by
      simpa using (hasDerivAt_id t).const_add s₀
    have h3 := h1.comp t h2
    refine h3.congr_deriv ?_
    simp [AN.FloerSimplex.velocity]
  · intro t
    have h1 := hasDerivAt_morseFlow1 (r * t) hp.1 hp.2
    have h2 : HasDerivAt (fun u => r * u) r t := by
      simpa using (hasDerivAt_id t).const_mul r
    have h3 := h1.comp t h2
    refine h3.congr_deriv ?_
    ring
  · simp [morseFlow1_zero_time hp.1 hp.2]


theorem morseFlow1_strictMono (τ : ℝ) {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x < y) (hy1 : y ≤ 1) :
    morseFlow1 τ x < morseFlow1 τ y := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpos : 0 < 2 / Real.pi := div_pos (by norm_num) hpi
  by_cases hy : y < 1
  · rw [morseFlow1_eq_low τ (hxy.trans hy), morseFlow1_eq_low τ hy]
    unfold morseFlow1Low
    refine mul_lt_mul_of_pos_left (Real.arctan_strictMono ?_) hpos
    refine mul_lt_mul_of_pos_left ?_ (Real.exp_pos _)
    refine Real.strictMonoOn_tan ?_ ?_ (by nlinarith only [hpi, hxy])
    · exact ⟨by nlinarith only [hpi, hx0], by nlinarith only [hpi, hxy, hy]⟩
    · exact ⟨by nlinarith only [hpi, hx0, hxy], by nlinarith only [hpi, hy]⟩
  · have hy_eq : y = 1 := le_antisymm hy1 (not_lt.mp hy)
    rw [hy_eq, morseFlow1_one, morseFlow1_eq_low τ (hy_eq ▸ hxy)]
    unfold morseFlow1Low
    have hlt : Real.arctan (Real.exp (Real.pi ^ 2 * τ) * Real.tan (Real.pi * x / 2)) < Real.pi / 2 :=
      Real.arctan_lt_pi_div_two _
    have h2 : (2 / Real.pi) * (Real.pi / 2) = 1 := by field_simp [hpi.ne']
    nlinarith only [h2, hlt, hpos]

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLocalGraph.MorseFlow
end
