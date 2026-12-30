import ImplicitAtlas.Specs.Full.HF.BrokenTrajectories
import ImplicitAtlas.Impl.Full.HF.SpecRegression.Statements
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Continuation.Simplex

/-!
# Shift lines, unbroken flow-line classification, and broken-trajectory equivalences

Proves for every `n : ℕ`:
* `ShiftLineLaws n`
* `LineClassificationStatement n`
* `TranslationEquivIsEquivalence n`
* `BrokenEquivIsEquivalence n`
* `BrokenEquivLaws n`
(Pardon, Definition 10.1.4, (10.1.2) and §C.13.1).
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Continuation

open Filter Topology ImplicitAtlas.Full ImplicitAtlas.Full.HF
open ImplicitAtlas.Impl.Full.HF.SpecRegression (waveLaws_holds)

section WaveHelpers

theorem flowWave_zero : flowWave 0 = 1 / 2 := waveLaws_holds.1
theorem flowWave_hasDerivAt (t : ℝ) :
    HasDerivAt flowWave (Real.pi * Real.sin (Real.pi * flowWave t)) t := waveLaws_holds.2.1 t
theorem flowWave_tendsto_atBot : Tendsto flowWave atBot (𝓝 0) := waveLaws_holds.2.2.1.1
theorem flowWave_tendsto_atTop : Tendsto flowWave atTop (𝓝 1) := waveLaws_holds.2.2.1.2
theorem flowWave_pos (t : ℝ) : 0 < flowWave t := (waveLaws_holds.2.2.2.1 t).1
theorem flowWave_lt_one (t : ℝ) : flowWave t < 1 := (waveLaws_holds.2.2.2.1 t).2
theorem flowWave_strictMono : StrictMono flowWave := waveLaws_holds.2.2.2.2

theorem flowWave_formula (t : ℝ) :
    flowWave t = (2 / Real.pi) * Real.arctan (Real.exp (Real.pi ^ 2 * t)) := by
  simp only [flowWave, wave]
  rw [show Real.pi * (Real.pi * t) = Real.pi ^ 2 * t by ring]

theorem flowWave_contDiff : ContDiff ℝ ⊤ flowWave := by
  have hf : flowWave = fun t => (2 / Real.pi) * Real.arctan (Real.exp (Real.pi ^ 2 * t)) :=
    funext flowWave_formula
  rw [hf]
  exact contDiff_const.mul (Real.contDiff_arctan.comp (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)))

theorem vertex_injective {n : ℕ} : Function.Injective (AN.FloerSimplex.vertex (n := n)) := by
  intro v w h
  apply Fin.ext
  by_contra hne
  have hv := v.isLt
  have hw := w.isLt
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · let j : Fin n := ⟨n - w.val, by omega⟩
    have hj := congrFun (congrArg Subtype.val h) j
    change (if n ≤ (n - w.val) + v.val then (1 : ℝ) else 0) =
      if n ≤ (n - w.val) + w.val then 1 else 0 at hj
    rw [if_neg (by omega), if_pos (by omega)] at hj
    norm_num at hj
  · let j : Fin n := ⟨n - v.val, by omega⟩
    have hj := congrFun (congrArg Subtype.val h) j
    change (if n ≤ (n - v.val) + v.val then (1 : ℝ) else 0) =
      if n ≤ (n - v.val) + w.val then 1 else 0 at hj
    rw [if_pos (by omega), if_neg (by omega)] at hj
    norm_num at hj

end WaveHelpers

section ShiftLaws

theorem shiftLine_mem {n : ℕ} (a : ShiftLine n) (t : ℝ) : a.line t ∈ AN.floerSimplex n := by
  refine ⟨fun i j hij => flowWave_strictMono.monotone (add_le_add_left (a.mono hij) t),
    fun i => ⟨(flowWave_pos _).le, (flowWave_lt_one _).le⟩⟩

theorem shiftLine_hasDerivAt {n : ℕ} (a : ShiftLine n) (t : ℝ) (i : Fin n) :
    HasDerivAt (fun s => a.line s i) (AN.FloerSimplex.velocity (a.line t) i) t := by
  have h1 : HasDerivAt (fun s : ℝ => s + a.shift i) 1 t := (hasDerivAt_id t).add_const (a.shift i)
  have h2 := (flowWave_hasDerivAt (t + a.shift i)).comp t h1
  simpa only [Function.comp_def, ShiftLine.line, AN.FloerSimplex.velocity, mul_one] using h2

theorem shiftLine_tendsto {n : ℕ} (a : ShiftLine n) (i : Fin n) :
    Tendsto (fun t => a.line t i) atBot (𝓝 0) ∧ Tendsto (fun t => a.line t i) atTop (𝓝 1) :=
  ⟨flowWave_tendsto_atBot.comp (tendsto_atBot_add_const_right _ (a.shift i) tendsto_id),
    flowWave_tendsto_atTop.comp (tendsto_atTop_add_const_right _ (a.shift i) tendsto_id)⟩

theorem faceWave_mem {n : ℕ} (v w : Fin (n + 1)) (_hvw : v.val ≤ w.val)
    (a : ShiftLine (w.val - v.val)) (t : ℝ) : faceWave v w a t ∈ AN.floerSimplex n := by
  have hv := v.isLt
  have hw := w.isLt
  constructor
  · intro i j hij
    change i.val ≤ j.val at hij
    unfold faceWave
    by_cases hi1 : i.val < n - w.val
    · rw [dif_pos hi1]
      split_ifs
      · exact le_rfl
      · exact zero_le_one
      · exact (flowWave_pos _).le
    · rw [dif_neg hi1]
      by_cases hi2 : n - v.val ≤ i.val
      · rw [dif_pos hi2]
        have hj1 : ¬ (j.val < n - w.val) := by omega
        have hj2 : n - v.val ≤ j.val := by omega
        rw [dif_neg hj1, dif_pos hj2]
      · rw [dif_neg hi2]
        have hj1 : ¬ (j.val < n - w.val) := by omega
        rw [dif_neg hj1]
        by_cases hj2 : n - v.val ≤ j.val
        · rw [dif_pos hj2]
          exact (flowWave_lt_one _).le
        · rw [dif_neg hj2]
          apply flowWave_strictMono.monotone
          apply add_le_add_left
          apply a.mono
          show i.val - (n - w.val) ≤ j.val - (n - w.val)
          omega
  · intro j
    unfold faceWave
    split_ifs
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨(flowWave_pos _).le, (flowWave_lt_one _).le⟩

theorem faceWave_hasDerivAt {n : ℕ} (v w : Fin (n + 1)) (hvw : v.val ≤ w.val)
    (a : ShiftLine (w.val - v.val)) (t : ℝ) (j : Fin n) :
    HasDerivAt (fun s => faceWave v w a s j) (AN.FloerSimplex.velocity (faceWave v w a t) j) t := by
  unfold faceWave AN.FloerSimplex.velocity
  by_cases hj1 : j.val < n - w.val
  · simp only [hj1, ↓reduceDIte, mul_zero, Real.sin_zero]
    exact hasDerivAt_const t (0 : ℝ)
  · by_cases hj2 : n - v.val ≤ j.val
    · simp only [hj1, hj2, ↓reduceDIte, mul_one, Real.sin_pi, mul_zero]
      exact hasDerivAt_const t (1 : ℝ)
    · simp only [hj1, hj2, ↓reduceDIte]
      have h1 : HasDerivAt (fun s : ℝ => s + a.shift ⟨j.val - (n - w.val), by
          have := j.isLt; have := v.isLt; have := w.isLt; omega⟩) 1 t :=
        (hasDerivAt_id t).add_const _
      have h2 := (flowWave_hasDerivAt _).comp t h1
      simpa only [Function.comp_def, mul_one] using h2

theorem faceWave_tendsto {n : ℕ} (v w : Fin (n + 1)) (hvw : v.val ≤ w.val)
    (a : ShiftLine (w.val - v.val)) (j : Fin n) :
    Tendsto (fun t => faceWave v w a t j) atBot (𝓝 (vertexPt v j)) ∧
    Tendsto (fun t => faceWave v w a t j) atTop (𝓝 (vertexPt w j)) := by
  have hj := j.isLt
  have hv := v.isLt
  have hw := w.isLt
  unfold faceWave vertexPt AN.FloerSimplex.vertex
  dsimp only
  by_cases hj1 : j.val < n - w.val
  · simp only [hj1, ↓reduceDIte]
    rw [if_neg (by omega), if_neg (by omega)]
    exact ⟨tendsto_const_nhds, tendsto_const_nhds⟩
  · by_cases hj2 : n - v.val ≤ j.val
    · simp only [hj1, hj2, ↓reduceDIte]
      rw [if_pos (by omega), if_pos (by omega)]
      exact ⟨tendsto_const_nhds, tendsto_const_nhds⟩
    · simp only [hj1, hj2, ↓reduceDIte]
      rw [if_neg (by omega), if_pos (by omega)]
      exact ⟨flowWave_tendsto_atBot.comp (tendsto_atBot_add_const_right _ _ tendsto_id),
        flowWave_tendsto_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_id)⟩

theorem shiftLineLaws_proved (n : ℕ) : ShiftLineLaws n :=
  ⟨shiftLine_mem, shiftLine_hasDerivAt, shiftLine_tendsto,
    faceWave_mem, faceWave_hasDerivAt, faceWave_tendsto⟩

end ShiftLaws

section Classification

/-- A scalar solution `x : ℝ → [0, 1]` of `x' = π sin(π x)` is monotone nondecreasing. -/
theorem scalar_flow_monotone {x : ℝ → ℝ}
    (hb : ∀ t, 0 ≤ x t ∧ x t ≤ 1)
    (hd : ∀ t, HasDerivAt x (Real.pi * Real.sin (Real.pi * x t)) t) :
    Monotone x := by
  apply monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt)
  intro t
  rw [(hd t).deriv]
  exact mul_nonneg Real.pi_pos.le
    (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le (hb t).1)
      (by nlinarith [Real.pi_pos, (hb t).2]))

/-- Any monotone function with limit `L` at `-∞` satisfies `L ≤ x t`. -/
theorem le_of_monotone_tendsto_atBot {x : ℝ → ℝ} {L : ℝ} (hm : Monotone x)
    (hL : Tendsto x atBot (𝓝 L)) (t : ℝ) : L ≤ x t := by
  apply le_of_tendsto hL
  filter_upwards [eventually_le_atBot t] with s hs
  exact hm hs

/-- Any monotone function with limit `R` at `+∞` satisfies `x t ≤ R`. -/
theorem le_of_monotone_tendsto_atTop {x : ℝ → ℝ} {R : ℝ} (hm : Monotone x)
    (hR : Tendsto x atTop (𝓝 R)) (t : ℝ) : x t ≤ R := by
  apply ge_of_tendsto hR
  filter_upwards [eventually_ge_atTop t] with s hs
  exact hm hs

/-- A scalar solution running from `0` to `1` stays strictly in `(0, 1)`. -/
theorem scalar_flow_strict_bounds {x : ℝ → ℝ}
    (hb : ∀ t, 0 ≤ x t ∧ x t ≤ 1)
    (hd : ∀ t, HasDerivAt x (Real.pi * Real.sin (Real.pi * x t)) t)
    (h0 : Tendsto x atBot (𝓝 0)) (h1 : Tendsto x atTop (𝓝 1)) (t₀ : ℝ) :
    0 < x t₀ ∧ x t₀ < 1 := by
  constructor
  · by_contra hle
    have hx0 : x t₀ = 0 := le_antisymm (not_lt.mp hle) (hb t₀).1
    let g : ℝ → ℝ := fun t => Real.exp (-(Real.pi ^ 2) * t) * x t
    have hgd : ∀ t, HasDerivAt g
        (Real.exp (-(Real.pi ^ 2) * t) *
          (Real.pi * Real.sin (Real.pi * x t) - Real.pi ^ 2 * x t)) t := by
      intro t
      have de : HasDerivAt (fun s : ℝ => Real.exp (-(Real.pi ^ 2) * s))
          (Real.exp (-(Real.pi ^ 2) * t) * (-(Real.pi ^ 2))) t := by
        simpa using ((hasDerivAt_id t).const_mul (-(Real.pi ^ 2))).exp
      convert de.mul (hd t) using 1
      ring
    have hganti : Antitone g := by
      apply antitone_of_deriv_nonpos (fun t => (hgd t).differentiableAt)
      intro t
      rw [(hgd t).deriv]
      apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      have hsin : Real.sin (Real.pi * x t) ≤ Real.pi * x t :=
        Real.sin_le (mul_nonneg Real.pi_pos.le (hb t).1)
      nlinarith [Real.pi_pos]
    have hzero : ∀ t, t₀ ≤ t → x t = 0 := by
      intro t ht
      have h1' : g t ≤ g t₀ := hganti ht
      have h2' : g t₀ = 0 := by simp [g, hx0]
      have h3' : 0 ≤ g t := mul_nonneg (Real.exp_pos _).le (hb t).1
      have h4' : g t = 0 := le_antisymm (h2' ▸ h1') h3'
      exact (mul_eq_zero.mp h4').resolve_left (Real.exp_pos _).ne'
    have hlim0 : Tendsto x atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (by filter_upwards [eventually_ge_atTop t₀] with t ht; exact (hzero t ht).symm)
    have : (1 : ℝ) = 0 := tendsto_nhds_unique h1 hlim0
    norm_num at this
  · by_contra hge
    have hx1 : x t₀ = 1 := le_antisymm (hb t₀).2 (not_lt.mp hge)
    let g : ℝ → ℝ := fun t => Real.exp (Real.pi ^ 2 * t) * (1 - x t)
    have hgd : ∀ t, HasDerivAt g
        (Real.exp (Real.pi ^ 2 * t) *
          (Real.pi ^ 2 * (1 - x t) - Real.pi * Real.sin (Real.pi * x t))) t := by
      intro t
      have de : HasDerivAt (fun s : ℝ => Real.exp (Real.pi ^ 2 * s))
          (Real.exp (Real.pi ^ 2 * t) * Real.pi ^ 2) t := by
        simpa using ((hasDerivAt_id t).const_mul (Real.pi ^ 2)).exp
      have dx : HasDerivAt (fun s : ℝ => 1 - x s) (-(Real.pi * Real.sin (Real.pi * x t))) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).sub (hd t)
      convert de.mul dx using 1
      ring
    have hgmono : Monotone g := by
      apply monotone_of_deriv_nonneg (fun t => (hgd t).differentiableAt)
      intro t
      rw [(hgd t).deriv]
      apply mul_nonneg (Real.exp_pos _).le
      have hsin_eq : Real.sin (Real.pi * x t) = Real.sin (Real.pi * (1 - x t)) := by
        rw [show Real.pi * (1 - x t) = Real.pi - Real.pi * x t by ring, Real.sin_pi_sub]
      rw [hsin_eq]
      have hsin : Real.sin (Real.pi * (1 - x t)) ≤ Real.pi * (1 - x t) :=
        Real.sin_le (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr (hb t).2))
      nlinarith [Real.pi_pos]
    have hone : ∀ t, t ≤ t₀ → x t = 1 := by
      intro t ht
      have h1' : g t ≤ g t₀ := hgmono ht
      have h2' : g t₀ = 0 := by simp [g, hx1]
      have h3' : 0 ≤ g t := mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (hb t).2)
      have h4' : g t = 0 := le_antisymm (h2' ▸ h1') h3'
      have hsub : 1 - x t = 0 := (mul_eq_zero.mp h4').resolve_left (Real.exp_pos _).ne'
      linarith
    have hlim1 : Tendsto x atBot (𝓝 1) :=
      tendsto_const_nhds.congr' (by filter_upwards [eventually_le_atBot t₀] with t ht; exact (hone t ht).symm)
    have : (0 : ℝ) = 1 := tendsto_nhds_unique h0 hlim1
    norm_num at this

/-- Every scalar flow line from `0` to `1` is a time-shift of `flowWave`. -/
theorem scalar_flow_eq_flowWave {x : ℝ → ℝ}
    (hb : ∀ t, 0 ≤ x t ∧ x t ≤ 1)
    (hd : ∀ t, HasDerivAt x (Real.pi * Real.sin (Real.pi * x t)) t)
    (h0 : Tendsto x atBot (𝓝 0)) (h1 : Tendsto x atTop (𝓝 1)) :
    ∃ a : ℝ, ∀ t, x t = flowWave (t + a) := by
  have hsb := scalar_flow_strict_bounds hb hd h0 h1
  let g : ℝ → ℝ := fun t => Real.log (Real.tan (Real.pi * x t / 2)) - Real.pi ^ 2 * t
  have hgd : ∀ t, HasDerivAt g 0 t := by
    intro t
    have hlt := hsb t
    have hu_pos : 0 < Real.pi * x t / 2 := by nlinarith [Real.pi_pos, hlt.1]
    have hu_lt : Real.pi * x t / 2 < Real.pi / 2 := by nlinarith [Real.pi_pos, hlt.2]
    have hcos_pos : 0 < Real.cos (Real.pi * x t / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hu_lt⟩
    have hsin_pos : 0 < Real.sin (Real.pi * x t / 2) :=
      Real.sin_pos_of_pos_of_lt_pi hu_pos (by linarith [Real.pi_pos])
    have htan_pos : 0 < Real.tan (Real.pi * x t / 2) := by
      rw [Real.tan_eq_sin_div_cos]
      exact div_pos hsin_pos hcos_pos
    have d1 : HasDerivAt (fun s => Real.pi * x s / 2)
        (Real.pi * (Real.pi * Real.sin (Real.pi * x t)) / 2) t :=
      ((hd t).const_mul Real.pi).div_const 2
    have d2 : HasDerivAt (fun s => Real.tan (Real.pi * x s / 2))
        (1 / Real.cos (Real.pi * x t / 2) ^ 2 *
          (Real.pi * (Real.pi * Real.sin (Real.pi * x t)) / 2)) t := by
      simpa only [Function.comp_def] using (Real.hasDerivAt_tan hcos_pos.ne').comp t d1
    have d3 := d2.log htan_pos.ne'
    have d4 : HasDerivAt (fun s : ℝ => Real.pi ^ 2 * s) (Real.pi ^ 2) t := by
      simpa using (hasDerivAt_id t).const_mul (Real.pi ^ 2)
    have d5 := d3.sub d4
    refine d5.congr_deriv ?_
    have hsin2 : Real.sin (Real.pi * x t) =
        2 * Real.sin (Real.pi * x t / 2) * Real.cos (Real.pi * x t / 2) := by
      conv_lhs => rw [show Real.pi * x t = 2 * (Real.pi * x t / 2) by ring]
      exact Real.sin_two_mul _
    rw [Real.tan_eq_sin_div_cos, hsin2]
    field_simp [hcos_pos.ne', hsin_pos.ne']
    ring
  have hgconst : ∀ t, g t = g 0 := fun t =>
    is_const_of_deriv_eq_zero (fun s => (hgd s).differentiableAt) (fun s => (hgd s).deriv) t 0
  refine ⟨g 0 / Real.pi ^ 2, fun t => ?_⟩
  have hlt := hsb t
  have hu_pos : 0 < Real.pi * x t / 2 := by nlinarith [Real.pi_pos, hlt.1]
  have hu_lt : Real.pi * x t / 2 < Real.pi / 2 := by nlinarith [Real.pi_pos, hlt.2]
  have hcos_pos : 0 < Real.cos (Real.pi * x t / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hu_lt⟩
  have hsin_pos : 0 < Real.sin (Real.pi * x t / 2) :=
    Real.sin_pos_of_pos_of_lt_pi hu_pos (by linarith [Real.pi_pos])
  have htan_pos : 0 < Real.tan (Real.pi * x t / 2) := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_pos hsin_pos hcos_pos
  have hlog : Real.log (Real.tan (Real.pi * x t / 2)) = Real.pi ^ 2 * (t + g 0 / Real.pi ^ 2) := by
    have hgt := hgconst t
    dsimp only [g] at hgt
    have hp2 : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
    field_simp [hp2]
    linarith
  have htan : Real.tan (Real.pi * x t / 2) = Real.exp (Real.pi ^ 2 * (t + g 0 / Real.pi ^ 2)) := by
    rw [← hlog, Real.exp_log htan_pos]
  rw [flowWave_formula, ← htan, Real.arctan_tan (by linarith [Real.pi_pos]) hu_lt]
  field_simp [Real.pi_ne_zero]
  ring

/-- Complete proof of `ImplicitAtlas.Full.HF.LineClassificationStatement`. -/
theorem lineClassification_proved (n : ℕ) : LineClassificationStatement n := by
  intro v w ℓ hderiv hbot htop
  have hmono : ∀ j : Fin n, Monotone (fun t => (ℓ t).val j) := fun j =>
    scalar_flow_monotone (fun t => (ℓ t).property.2 j) (fun t => hderiv t j)
  have hvw : v.val ≤ w.val := by
    by_contra hlt
    have hv := v.isLt
    have hw := w.isLt
    let j : Fin n := ⟨n - v.val, by omega⟩
    have hb := le_of_monotone_tendsto_atBot (hmono j) (hbot j) 0
    have ht := le_of_monotone_tendsto_atTop (hmono j) (htop j) 0
    have h1 : vertexPt v j = 1 := by
      simp only [vertexPt, AN.FloerSimplex.vertex, j]
      exact if_pos (by omega)
    have h0 : vertexPt w j = 0 := by
      simp only [vertexPt, AN.FloerSimplex.vertex, j]
      exact if_neg (by omega)
    rw [h1] at hb
    rw [h0] at ht
    linarith
  have hex : ∀ i : Fin (w.val - v.val), ∃ a : ℝ,
      ∀ t, (ℓ t).val ⟨n - w.val + i.val, by have := i.isLt; have := v.isLt; have := w.isLt; omega⟩ =
        flowWave (t + a) := by
    intro i
    let j : Fin n := ⟨n - w.val + i.val, by have := i.isLt; have := v.isLt; have := w.isLt; omega⟩
    have h0 : vertexPt v j = 0 := by
      simp only [vertexPt, AN.FloerSimplex.vertex, j]
      exact if_neg (by have := i.isLt; have := v.isLt; have := w.isLt; omega)
    have h1 : vertexPt w j = 1 := by
      simp only [vertexPt, AN.FloerSimplex.vertex, j]
      exact if_pos (by have := i.isLt; have := v.isLt; have := w.isLt; omega)
    exact scalar_flow_eq_flowWave (fun t => (ℓ t).property.2 j) (fun t => hderiv t j)
      (h0 ▸ hbot j) (h1 ▸ htop j)
  choose a ha using hex
  have ha_mono : Monotone a := by
    intro i₁ i₂ hle
    have h1 := ha i₁ 0
    have h2 := ha i₂ 0
    have hle' : (ℓ 0).val ⟨n - w.val + i₁.val, by have := i₁.isLt; have := v.isLt; have := w.isLt; omega⟩ ≤
        (ℓ 0).val ⟨n - w.val + i₂.val, by have := i₂.isLt; have := v.isLt; have := w.isLt; omega⟩ := by
      apply (ℓ 0).property.1
      change n - w.val + i₁.val ≤ n - w.val + i₂.val
      have : i₁.val ≤ i₂.val := hle
      omega
    rw [h1, h2, zero_add, zero_add] at hle'
    exact flowWave_strictMono.le_iff_le.mp hle'
  refine ⟨⟨⟨a, ha_mono⟩, fun t j => ?_⟩, fun a₁ a₂ heq => ⟨0, fun i => ?_⟩⟩
  · unfold faceWave
    have hj := j.isLt
    have hv := v.isLt
    have hw := w.isLt
    by_cases hj1 : j.val < n - w.val
    · rw [dif_pos hj1]
      have htop' : vertexPt w j = 0 := by
        simp only [vertexPt, AN.FloerSimplex.vertex]
        exact if_neg (by omega)
      exact le_antisymm (le_of_monotone_tendsto_atTop (hmono j) (htop' ▸ htop j) t)
        ((ℓ t).property.2 j).1
    · rw [dif_neg hj1]
      by_cases hj2 : n - v.val ≤ j.val
      · rw [dif_pos hj2]
        have hbot' : vertexPt v j = 1 := by
          simp only [vertexPt, AN.FloerSimplex.vertex]
          exact if_pos (by omega)
        exact le_antisymm ((ℓ t).property.2 j).2
          (le_of_monotone_tendsto_atBot (hmono j) (hbot' ▸ hbot j) t)
      · rw [dif_neg hj2]
        let i : Fin (w.val - v.val) := ⟨j.val - (n - w.val), by omega⟩
        have hj_eq : (⟨n - w.val + i.val, by omega⟩ : Fin n) = j := Fin.ext (by dsimp [i]; omega)
        simpa only [hj_eq] using ha i t
  · have hi := i.isLt
    have hv := v.isLt
    have hw := w.isLt
    let j : Fin n := ⟨n - w.val + i.val, by omega⟩
    have h0 := heq 0 j
    unfold faceWave at h0
    have hj1 : ¬ (j.val < n - w.val) := by dsimp [j]; omega
    have hj2 : ¬ (n - v.val ≤ j.val) := by dsimp [j]; omega
    rw [dif_neg hj1, dif_neg hj2, dif_neg hj1, dif_neg hj2] at h0
    have hi_eq : (⟨j.val - (n - w.val), by omega⟩ : Fin (w.val - v.val)) = i :=
      Fin.ext (by dsimp [j]; omega)
    rw [hi_eq, zero_add, zero_add] at h0
    rw [add_zero]
    exact flowWave_strictMono.injective h0

end Classification

section Equivalences

theorem translationEquivIsEquivalence_proved (n : ℕ) : TranslationEquivIsEquivalence n := by
  refine ⟨?_, ?_, ?_⟩
  · intro p
    exact ⟨rfl, fun _ => 0, fun i t => by simp⟩
  · intro p q ⟨h, c, hc⟩
    refine ⟨h.symm, fun i => -c (Fin.cast (congrArg (fun k => k + 1) h.symm) i), fun i t => ?_⟩
    have := hc (Fin.cast (congrArg (fun k => k + 1) h.symm) i) (t - c (Fin.cast (congrArg (fun k => k + 1) h.symm) i))
    simpa [sub_eq_add_neg] using this.symm
  · intro p q r ⟨h₁, c₁, hc₁⟩ ⟨h₂, c₂, hc₂⟩
    refine ⟨h₁.trans h₂, fun i => c₁ i + c₂ (Fin.cast (congrArg (fun k => k + 1) h₁) i), fun i t => ?_⟩
    have hstep2 := hc₂ (Fin.cast (congrArg (fun k => k + 1) h₁) i) t
    have hstep1 := hc₁ i (t + c₂ (Fin.cast (congrArg (fun k => k + 1) h₁) i))
    have hadd : t + c₂ (Fin.cast (congrArg (fun k => k + 1) h₁) i) + c₁ i =
        t + (c₁ i + c₂ (Fin.cast (congrArg (fun k => k + 1) h₁) i)) := by ring
    rw [hadd] at hstep1
    exact hstep2.trans hstep1

theorem brokenEquivIsEquivalence_proved (n : ℕ) : BrokenEquivIsEquivalence n := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro p
    exact ⟨OrderIso.refl _, fun _ => 0, fun i _ t => by simp⟩
  · intro p q ⟨e, c, hc⟩
    refine ⟨e.symm, fun j => if hj : j ∈ nonconstantPieces q then -c (e.symm ⟨j, hj⟩).val else 0,
      fun j hj t => ?_⟩
    simp only [hj, ↓reduceDIte]
    have h1 := hc (e.symm ⟨j, hj⟩).val (e.symm ⟨j, hj⟩).property (t - c (e.symm ⟨j, hj⟩).val)
    have h2 : (e (e.symm ⟨j, hj⟩)).val = j := congrArg Subtype.val (e.apply_symm_apply ⟨j, hj⟩)
    rw [h2] at h1
    simpa [sub_eq_add_neg] using h1.symm
  · intro p q r ⟨e₁, c₁, hc₁⟩ ⟨e₂, c₂, hc₂⟩
    refine ⟨e₁.trans e₂,
      fun i => if hi : i ∈ nonconstantPieces p then c₁ i + c₂ (e₁ ⟨i, hi⟩).val else 0,
      fun i hi t => ?_⟩
    simp only [hi, ↓reduceDIte]
    have h2 := hc₂ (e₁ ⟨i, hi⟩).val (e₁ ⟨i, hi⟩).property t
    have h1 := hc₁ i hi (t + c₂ (e₁ ⟨i, hi⟩).val)
    have hadd : t + c₂ (e₁ ⟨i, hi⟩).val + c₁ i = t + (c₁ i + c₂ (e₁ ⟨i, hi⟩).val) := by ring
    rw [hadd] at h1
    simpa only [OrderIso.trans_apply] using h2.trans h1

/-- If two pieces agree up to time translation, their left and right limit vertices agree. -/
theorem piece_vertices_eq_of_translate {n : ℕ} (p q : BrokenTrajectory n)
    (i : Fin (p.1 + 1)) (j : Fin (q.1 + 1)) (c : ℝ)
    (h : ∀ t, q.2.line j t = p.2.line i (t + c)) :
    q.2.vertex j.castSucc = p.2.vertex i.castSucc ∧
    q.2.vertex j.succ = p.2.vertex i.succ := by
  have hfun : q.2.line j = fun t => p.2.line i (t + c) := funext h
  have hleft : Tendsto (q.2.line j) atBot (𝓝 (AN.FloerSimplex.vertex (p.2.vertex i.castSucc))) := by
    rw [hfun]
    exact (p.2.leftLimit i).comp (tendsto_atBot_add_const_right _ c tendsto_id)
  have hright : Tendsto (q.2.line j) atTop (𝓝 (AN.FloerSimplex.vertex (p.2.vertex i.succ))) := by
    rw [hfun]
    exact (p.2.rightLimit i).comp (tendsto_atTop_add_const_right _ c tendsto_id)
  exact ⟨vertex_injective (tendsto_nhds_unique (q.2.leftLimit j) hleft),
    vertex_injective (tendsto_nhds_unique (q.2.rightLimit j) hright)⟩

/-- A constant piece `i ∉ nonconstantPieces p` stays constantly at its endpoint vertex. -/
theorem constant_piece_eq_vertex {n : ℕ} (p : BrokenTrajectory n) (i : Fin (p.1 + 1))
    (hi : i ∉ nonconstantPieces p) (t : ℝ) :
    p.2.line i t = AN.FloerSimplex.vertex (p.2.vertex i.castSucc) := by
  have heq : p.2.vertex i.castSucc = p.2.vertex i.succ := by
    unfold nonconstantPieces at hi
    simpa using hi
  apply Subtype.ext
  funext j
  have hmono : Monotone (fun s => (p.2.line i s).val j) :=
    scalar_flow_monotone (fun s => (p.2.line i s).property.2 j) (fun s => p.2.flow i s j)
  have hbot : Tendsto (fun s => (p.2.line i s).val j) atBot
      (𝓝 ((AN.FloerSimplex.vertex (p.2.vertex i.castSucc)).val j)) :=
    ((continuous_apply j).comp continuous_subtype_val).continuousAt.tendsto.comp (p.2.leftLimit i)
  have htop : Tendsto (fun s => (p.2.line i s).val j) atTop
      (𝓝 ((AN.FloerSimplex.vertex (p.2.vertex i.castSucc)).val j)) := by
    rw [heq]
    exact ((continuous_apply j).comp continuous_subtype_val).continuousAt.tendsto.comp (p.2.rightLimit i)
  exact le_antisymm (le_of_monotone_tendsto_atTop hmono htop t)
    (le_of_monotone_tendsto_atBot hmono hbot t)

/-- A middle vertex `k` (`1 ≤ k ≤ n - 1`) is a break of `p` iff some nonconstant piece ends at `k`. -/
theorem brokenAt_iff_nonconstant_succ {n : ℕ} (p : BrokenTrajectory n) (k : Fin (n + 1))
    (hk1 : 1 ≤ k.val) :
    BrokenAt p k ↔ ∃ i ∈ nonconstantPieces p, p.2.vertex i.succ = k := by
  constructor
  · rintro ⟨r, hr⟩
    classical
    let S : Finset (Fin (p.1 + 2)) := Finset.univ.filter fun m => p.2.vertex m = k
    have hS : S.Nonempty := ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩
    let m₀ : Fin (p.1 + 2) := S.min' hS
    have hm₀_eq : p.2.vertex m₀ = k := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
    have hm₀_ne : m₀.val ≠ 0 := by
      intro h0
      have hm0 : m₀ = 0 := Fin.ext h0
      rw [hm0, p.2.first] at hm₀_eq
      have := congrArg Fin.val hm₀_eq
      dsimp at this
      omega
    let i : Fin (p.1 + 1) := ⟨m₀.val - 1, by have := m₀.isLt; omega⟩
    have hi_succ : i.succ = m₀ := Fin.ext (by dsimp [i]; omega)
    have hlt : i.castSucc < m₀ := by
      change i.val < m₀.val
      dsimp [i]
      omega
    have hne : p.2.vertex i.castSucc ≠ k := by
      intro heq
      have hmem : i.castSucc ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
      have hle : m₀ ≤ i.castSucc := Finset.min'_le S _ hmem
      exact not_lt_of_ge hle hlt
    refine ⟨i, ?_, hi_succ ▸ hm₀_eq⟩
    show p.2.vertex i.castSucc ≠ p.2.vertex i.succ
    rw [hi_succ, hm₀_eq]
    exact hne
  · rintro ⟨i, _, hi⟩
    exact ⟨i.succ, hi⟩

/-- For a middle vertex `k`, `FactorsThrough p k` is determined solely by the nonconstant pieces. -/
theorem factorsThrough_iff_nonconstant {n : ℕ} (p : BrokenTrajectory n) (k : Fin (n + 1))
    (hk1 : 1 ≤ k.val) :
    FactorsThrough p k ↔ ∀ i ∈ nonconstantPieces p, ∀ t : ℝ, simplexBary (p.2.line i t).val k = 0 := by
  constructor
  · intro h i _ t
    exact h i t
  · intro h i t
    by_cases hi : i ∈ nonconstantPieces p
    · exact h i hi t
    · rw [constant_piece_eq_vertex p i hi t]
      change simplexBary (vertexPt (p.2.vertex i.castSucc)) k = 0
      rw [simplexBary_vertexPt]
      by_cases hkeq : k = p.2.vertex i.castSucc
      · exfalso
        have hbr : BrokenAt p k := ⟨i.castSucc, hkeq.symm⟩
        obtain ⟨j, hj_nc, hj_succ⟩ := (brokenAt_iff_nonconstant_succ p k hk1).mp hbr
        have hcont : Continuous (fun x : Fin n → ℝ => simplexBary x k) := by
          unfold simplexBary simplexExt
          apply Continuous.sub <;>
          · split_ifs
            · exact continuous_const
            · exact continuous_const
            · exact continuous_apply _
        have hlim : Tendsto (fun s => simplexBary (p.2.line j s).val k) atTop
            (𝓝 (simplexBary (vertexPt k) k)) := by
          have ht := (hcont.comp continuous_subtype_val).continuousAt.tendsto.comp (p.2.rightLimit j)
          simpa only [Function.comp_def, hj_succ, vertexPt] using ht
        have hlim0 : Tendsto (fun s => simplexBary (p.2.line j s).val k) atTop (𝓝 0) :=
          tendsto_const_nhds.congr (fun s => (h j hj_nc s).symm)
        have h10 : simplexBary (vertexPt k) k = 0 := tendsto_nhds_unique hlim hlim0
        rw [simplexBary_vertexPt, if_pos rfl] at h10
        norm_num at h10
      · rw [if_neg hkeq]

/-- Complete proof of `ImplicitAtlas.Full.HF.BrokenEquivLaws`. -/
theorem brokenEquivLaws_proved (n : ℕ) : BrokenEquivLaws n := by
  refine ⟨?_, ?_, ?_⟩
  · intro p q ⟨h, c, hc⟩
    have hmem : ∀ i : Fin (p.1 + 1),
        i ∈ nonconstantPieces p ↔
        Fin.cast (congrArg (fun k => k + 1) h) i ∈ nonconstantPieces q := by
      intro i
      have hv := piece_vertices_eq_of_translate p q i (Fin.cast (congrArg (fun k => k + 1) h) i)
        (c i) (hc i)
      unfold nonconstantPieces
      simp only [Set.mem_setOf_eq, hv.1, hv.2]
    let e : ↥(nonconstantPieces p) ≃o ↥(nonconstantPieces q) :=
      { toFun := fun x => ⟨Fin.cast (congrArg (fun k => k + 1) h) x.val, (hmem x.val).mp x.property⟩
        invFun := fun y => ⟨Fin.cast (congrArg (fun k => k + 1) h.symm) y.val, by
          have := (hmem (Fin.cast (congrArg (fun k => k + 1) h.symm) y.val)).mpr
          simpa using this y.property⟩
        left_inv := fun x => by ext; simp
        right_inv := fun y => by ext; simp
        map_rel_iff' := by intro x y; rfl }
    exact ⟨e, c, fun i hi t => hc i t⟩
  · intro p q ⟨e, c, hc⟩ k hk1 _
    rw [brokenAt_iff_nonconstant_succ p k hk1, brokenAt_iff_nonconstant_succ q k hk1]
    constructor
    · rintro ⟨i, hi, hisucc⟩
      have hv := piece_vertices_eq_of_translate p q i (e ⟨i, hi⟩).val (c i) (hc i hi)
      exact ⟨(e ⟨i, hi⟩).val, (e ⟨i, hi⟩).property, hv.2.trans hisucc⟩
    · rintro ⟨j, hj, hjsucc⟩
      let i := (e.symm ⟨j, hj⟩).val
      have hi : i ∈ nonconstantPieces p := (e.symm ⟨j, hj⟩).property
      have heij : (e ⟨i, hi⟩).val = j := congrArg Subtype.val (e.apply_symm_apply ⟨j, hj⟩)
      have hv := piece_vertices_eq_of_translate p q i j (c i) (by rw [← heij]; exact hc i hi)
      exact ⟨i, hi, hv.2.symm.trans hjsucc⟩
  · intro p q ⟨e, c, hc⟩ k hk1 _
    rw [factorsThrough_iff_nonconstant p k hk1, factorsThrough_iff_nonconstant q k hk1]
    constructor
    · intro h j hj t
      let i := (e.symm ⟨j, hj⟩).val
      have hi : i ∈ nonconstantPieces p := (e.symm ⟨j, hj⟩).property
      have heij : (e ⟨i, hi⟩).val = j := congrArg Subtype.val (e.apply_symm_apply ⟨j, hj⟩)
      have hline := hc i hi t
      rw [heij] at hline
      rw [hline]
      exact h i hi (t + c i)
    · intro h i hi t
      have hline := hc i hi (t - c i)
      rw [sub_add_cancel] at hline
      rw [← hline]
      exact h (e ⟨i, hi⟩).val (e ⟨i, hi⟩).property (t - c i)

end Equivalences

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Continuation
end

