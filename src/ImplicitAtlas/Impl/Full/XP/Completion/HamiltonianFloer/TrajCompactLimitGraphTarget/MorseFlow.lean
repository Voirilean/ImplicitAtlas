import ImplicitAtlas.Specs.Full.HF.TrajCompactSplit

/-!
# Smooth Morse flow on `AN.FloerSimplex n` and periodic torus parametrization

Adapts the explicit 1D/nD Morse flow `Φ_s(x)` solving `d/ds Φ_s(x) = π sin(π Φ_s(x))` and
proves ODE uniqueness so that `morseFlow n (s - s₀) (p.line i s₀) = p.line i s` for every
`p : AN.FloerMorsePath n k`.
-/

noncomputable section

open scoped Classical Manifold Topology ContDiff
open Set Filter

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitGraphTarget

open ImplicitAtlas.Full ImplicitAtlas.Full.HF

/-- Everywhere-monotone smooth surjection `ℝ^n → AN.floerSimplex n` with period `1` in every
coordinate: `x_j(α) = ∏_{k ≥ j} sin²(π α_k)`. -/
def simplexParamVal (n : ℕ) (α : Fin n → ℝ) (j : Fin n) : ℝ :=
  ∏ k ∈ Finset.univ.filter (fun k : Fin n => j ≤ k), (Real.sin (Real.pi * α k)) ^ 2

theorem simplexParamVal_mem (n : ℕ) (α : Fin n → ℝ) :
    simplexParamVal n α ∈ AN.floerSimplex n := by
  refine ⟨?_, ?_⟩
  · intro i j hij
    unfold simplexParamVal
    have hsub : Finset.univ.filter (fun k : Fin n => j ≤ k) ⊆
        Finset.univ.filter (fun k : Fin n => i ≤ k) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact hij.trans hk
    have hsplit := (Finset.prod_sdiff hsub (f := fun k : Fin n => (Real.sin (Real.pi * α k)) ^ 2)).symm
    rw [hsplit]
    have hle1 : ∏ k ∈ (Finset.univ.filter (fun k : Fin n => i ≤ k)) \
        (Finset.univ.filter (fun k : Fin n => j ≤ k)), (Real.sin (Real.pi * α k)) ^ 2 ≤ 1 := by
      refine Finset.prod_le_one (fun k _ => sq_nonneg _) (fun k _ => ?_)
      have h1 : |Real.sin (Real.pi * α k)| ≤ 1 := Real.abs_sin_le_one _
      nlinarith [abs_le.mp h1]
    have hnn : 0 ≤ ∏ k ∈ Finset.univ.filter (fun k : Fin n => j ≤ k),
        (Real.sin (Real.pi * α k)) ^ 2 :=
      Finset.prod_nonneg fun k _ => sq_nonneg _
    nlinarith
  · intro j
    unfold simplexParamVal
    refine ⟨Finset.prod_nonneg fun k _ => sq_nonneg _, ?_⟩
    refine Finset.prod_le_one (fun k _ => sq_nonneg _) (fun k _ => ?_)
    have h1 : |Real.sin (Real.pi * α k)| ≤ 1 := Real.abs_sin_le_one _
    nlinarith [abs_le.mp h1]

def simplexParam (n : ℕ) (α : Fin n → ℝ) : AN.FloerSimplex n :=
  ⟨simplexParamVal n α, simplexParamVal_mem n α⟩

theorem simplexParamVal_periodic (n : ℕ) (α β : Fin n → ℝ)
    (h : ∀ k, ∃ m : ℤ, β k = α k + m) :
    simplexParamVal n β = simplexParamVal n α := by
  funext j
  unfold simplexParamVal
  refine Finset.prod_congr rfl fun k _ => ?_
  obtain ⟨m, hm⟩ := h k
  have harg : Real.pi * β k = Real.pi * α k + (m : ℝ) * Real.pi := by rw [hm]; ring
  rw [harg, Real.sin_add_int_mul_pi, mul_pow]
  have hz : ((-1 : ℝ) ^ m) ^ 2 = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
    norm_num
  rw [hz, one_mul]

theorem contDiff_simplexParamVal (n : ℕ) : ContDiff ℝ ⊤ (simplexParamVal n) := by
  rw [contDiff_pi]
  intro j
  unfold simplexParamVal
  have hprod : ∀ s : Finset (Fin n),
      ContDiff ℝ ⊤ (fun α : Fin n → ℝ => ∏ k ∈ s, (Real.sin (Real.pi * α k)) ^ 2) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using (contDiff_const : ContDiff ℝ ⊤ (fun _ : Fin n → ℝ => (1 : ℝ)))
    | @insert a s ha ih =>
      simp only [Finset.prod_insert ha]
      exact ((Real.contDiff_sin.comp (contDiff_const.mul (contDiff_apply ℝ ℝ a))).pow 2).mul ih
  exact hprod _

theorem simplexParam_surjective (n : ℕ) : Function.Surjective (simplexParam n) := by
  intro y
  have exists_angle : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∃ a : ℝ, (Real.sin (Real.pi * a)) ^ 2 = t := by
    intro t ht0 ht1
    refine ⟨Real.arcsin (Real.sqrt t) / Real.pi, ?_⟩
    rw [mul_div_cancel₀ _ Real.pi_ne_zero]
    rw [Real.sin_arcsin]
    · exact Real.sq_sqrt ht0
    · linarith [Real.sqrt_nonneg t]
    · rw [Real.sqrt_le_one]
      exact ht1
  have hcoord : ∀ k : Fin n, ∃ a : ℝ,
      (Real.sin (Real.pi * a)) ^ 2 =
        if h : k.val + 1 < n then
          if y.val ⟨k.val + 1, h⟩ = 0 then 0 else y.val k / y.val ⟨k.val + 1, h⟩
        else y.val k := by
    intro k
    split_ifs with h1 h2
    · exact exists_angle 0 le_rfl zero_le_one
    · have hy0 : 0 ≤ y.val k := (y.property.2 k).1
      have hy1 : 0 < y.val ⟨k.val + 1, h1⟩ :=
        lt_of_le_of_ne (y.property.2 _).1 (Ne.symm h2)
      have hle : y.val k ≤ y.val ⟨k.val + 1, h1⟩ :=
        y.property.1 (show k ≤ ⟨k.val + 1, h1⟩ from Nat.le_succ k.val)
      exact exists_angle _ (div_nonneg hy0 hy1.le) ((div_le_one hy1).2 hle)
    · exact exists_angle _ (y.property.2 k).1 (y.property.2 k).2
  choose α hα using hcoord
  refine ⟨α, Subtype.ext ?_⟩
  funext j
  change simplexParamVal n α j = y.val j
  have key : ∀ d : ℕ, ∀ j : Fin n, n - 1 - j.val = d → simplexParamVal n α j = y.val j := by
    intro d
    induction d with
    | zero =>
      intro j hj
      have hjlast : ¬ j.val + 1 < n := by omega
      have hfilt : Finset.univ.filter (fun k : Fin n => j ≤ k) = {j} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hjk; ext; change j.val ≤ k.val at hjk; omega
        · rintro rfl; exact le_rfl
      unfold simplexParamVal
      rw [hfilt, Finset.prod_singleton, hα j, dif_neg hjlast]
    | succ d ih =>
      intro j hj
      have hjlt : j.val + 1 < n := by omega
      let j1 : Fin n := ⟨j.val + 1, hjlt⟩
      have hfilt : Finset.univ.filter (fun k : Fin n => j ≤ k) =
          insert j (Finset.univ.filter (fun k : Fin n => j1 ≤ k)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hjk
          change j.val ≤ k.val at hjk
          by_cases heq : k.val = j.val
          · exact Or.inl (Fin.ext heq)
          · exact Or.inr (show j.val + 1 ≤ k.val by omega)
        · rintro (rfl | hk)
          · exact le_rfl
          · exact le_trans (Nat.le_succ j.val) hk
      have hnotmem : j ∉ Finset.univ.filter (fun k : Fin n => j1 ≤ k) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro h; change j.val + 1 ≤ j.val at h; omega
      unfold simplexParamVal
      rw [hfilt, Finset.prod_insert hnotmem]
      have hih : ∏ k ∈ Finset.univ.filter (fun k : Fin n => j1 ≤ k),
          (Real.sin (Real.pi * α k)) ^ 2 = y.val j1 :=
        ih j1 (by dsimp [j1]; omega)
      rw [hih, hα j, dif_pos hjlt]
      by_cases hy0 : y.val j1 = 0
      · rw [if_pos hy0, hy0, mul_zero]
        have hle : y.val j ≤ y.val j1 := y.property.1 (show j ≤ j1 from Nat.le_succ j.val)
        linarith [(y.property.2 j).1]
      · rw [if_neg hy0]
        exact div_mul_cancel₀ _ hy0
  exact key (n - 1 - j.val) j rfl

/-- Explicit 1D smooth Morse flow `Φ_s(x)` solving `d/ds Φ_s(x) = π sin(π Φ_s(x))`, `Φ_0(x) = x`
for all `x ∈ [0, 1]` and `s ∈ ℝ`. -/
def morseFlow1D (s x : ℝ) : ℝ :=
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

private lemma gronwall_zero_nonneg {d : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hd0 : d 0 = 0)
    (hdiff : ∀ t : ℝ, ∃ d', HasDerivAt d d' t ∧ |d'| ≤ L * |d t|) :
    ∀ t : ℝ, 0 ≤ t → d t = 0 := by
  intro t ht
  let h : ℝ → ℝ := fun s => (d s) ^ 2 * Real.exp (-(2 * L) * s)
  have hderiv : ∀ s : ℝ, ∃ h', HasDerivAt h h' s ∧ h' ≤ 0 := by
    intro s
    obtain ⟨d', hd', hbound⟩ := hdiff s
    have hsq : HasDerivAt (fun r => (d r) ^ 2) (2 * d s * d') s := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using hd'.pow 2
    have hexp : HasDerivAt (fun r => Real.exp (-(2 * L) * r)) (-(2 * L) * Real.exp (-(2 * L) * s)) s := by
      have h1 := ((hasDerivAt_id s).const_mul (-(2 * L))).exp
      convert h1 using 1
      simp only [id_eq, mul_one]
      ring
    have hprod := hsq.mul hexp
    refine ⟨(2 * d s * d') * Real.exp (-(2 * L) * s) + (d s) ^ 2 * (-(2 * L) * Real.exp (-(2 * L) * s)), hprod, ?_⟩
    have hfactor :
        (2 * d s * d') * Real.exp (-(2 * L) * s) + (d s) ^ 2 * (-(2 * L) * Real.exp (-(2 * L) * s)) =
          2 * (d s * d' - L * (d s) ^ 2) * Real.exp (-(2 * L) * s) := by ring
    rw [hfactor]
    have h1 : d s * d' ≤ |d s| * |d'| := by
      rw [← abs_mul]
      exact le_abs_self _
    have h2 : |d s| * |d'| ≤ |d s| * (L * |d s|) :=
      mul_le_mul_of_nonneg_left hbound (abs_nonneg _)
    have h3 : |d s| * (L * |d s|) = L * (d s) ^ 2 := by
      rw [← mul_assoc, mul_comm |d s| L, mul_assoc, ← sq, sq_abs]
    have hle : d s * d' - L * (d s) ^ 2 ≤ 0 := by linarith
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
  have hanti : Antitone h := by
    refine antitone_of_deriv_nonpos (fun s => ?_) (fun s => ?_)
    · obtain ⟨_, hd', _⟩ := hderiv s
      exact hd'.differentiableAt
    · obtain ⟨h', hd', hle⟩ := hderiv s
      rw [hd'.deriv]
      exact hle
  have hle0 : h t ≤ h 0 := hanti ht
  have h0 : h 0 = 0 := by simp [h, hd0]
  have hnn : 0 ≤ h t := mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hzero : (d t) ^ 2 * Real.exp (-(2 * L) * t) = 0 := le_antisymm (h0 ▸ hle0) hnn
  have hdsq : (d t) ^ 2 = 0 := (mul_eq_zero.mp hzero).resolve_right (Real.exp_ne_zero _)
  exact sq_eq_zero_iff.mp hdsq

/-- Uniqueness for the 1D Morse ODE `f'(s) = π sin(π f(s))`. -/
theorem morseFlow1D_unique {f : ℝ → ℝ} {s₀ x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hinit : f s₀ = x)
    (hode : ∀ s, HasDerivAt f (Real.pi * Real.sin (Real.pi * f s)) s) :
    ∀ s, f s = morseFlow1D (s - s₀) x := by
  have hlip : ∀ a b : ℝ, |Real.pi * Real.sin (Real.pi * a) - Real.pi * Real.sin (Real.pi * b)| ≤
      Real.pi ^ 2 * |a - b| := by
    intro a b
    have hsin : |Real.sin (Real.pi * a) - Real.sin (Real.pi * b)| ≤ |Real.pi * a - Real.pi * b| := by
      rw [Real.sin_sub_sin, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h1 : |Real.sin ((Real.pi * a - Real.pi * b) / 2)| ≤ |(Real.pi * a - Real.pi * b) / 2| :=
        Real.abs_sin_le_abs
      have h2 : |Real.cos ((Real.pi * a + Real.pi * b) / 2)| ≤ 1 := Real.abs_cos_le_one _
      have h3 : 2 * |Real.sin ((Real.pi * a - Real.pi * b) / 2)| *
          |Real.cos ((Real.pi * a + Real.pi * b) / 2)| ≤
          2 * |(Real.pi * a - Real.pi * b) / 2| * 1 := by
        gcongr
      rw [mul_one, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_div_cancel₀ _ (by norm_num)] at h3
      exact h3
    calc |Real.pi * Real.sin (Real.pi * a) - Real.pi * Real.sin (Real.pi * b)|
        = |Real.pi * (Real.sin (Real.pi * a) - Real.sin (Real.pi * b))| := by ring_nf
      _ = Real.pi * |Real.sin (Real.pi * a) - Real.sin (Real.pi * b)| := by
          rw [abs_mul, abs_of_pos Real.pi_pos]
      _ ≤ Real.pi * |Real.pi * a - Real.pi * b| :=
          mul_le_mul_of_nonneg_left hsin Real.pi_pos.le
      _ = Real.pi ^ 2 * |a - b| := by
          rw [show Real.pi * a - Real.pi * b = Real.pi * (a - b) by ring, abs_mul,
              abs_of_pos Real.pi_pos, sq, mul_assoc]
  intro s
  by_cases hs : s₀ ≤ s
  · let d : ℝ → ℝ := fun t => f (s₀ + t) - morseFlow1D t x
    have hd0 : d 0 = 0 := by simp [d, hinit, morseFlow1D_zero_s hx0 hx1]
    have hdiff : ∀ t : ℝ, ∃ d', HasDerivAt d d' t ∧ |d'| ≤ Real.pi ^ 2 * |d t| := by
      intro t
      have hf : HasDerivAt (fun r => f (s₀ + r)) (Real.pi * Real.sin (Real.pi * f (s₀ + t))) t := by
        simpa using (hode (s₀ + t)).comp t ((hasDerivAt_const t s₀).add (hasDerivAt_id t))
      have hm := hasDerivAt_morseFlow1D hx0 hx1 t
      exact ⟨_, hf.sub hm, hlip (f (s₀ + t)) (morseFlow1D t x)⟩
    have hzero := gronwall_zero_nonneg (sq_nonneg Real.pi) hd0 hdiff (s - s₀) (sub_nonneg.mpr hs)
    dsimp [d] at hzero
    rw [add_sub_cancel] at hzero
    linarith
  · let d : ℝ → ℝ := fun t => f (s₀ - t) - morseFlow1D (-t) x
    have hd0 : d 0 = 0 := by simp [d, hinit, morseFlow1D_zero_s hx0 hx1]
    have hdiff : ∀ t : ℝ, ∃ d', HasDerivAt d d' t ∧ |d'| ≤ Real.pi ^ 2 * |d t| := by
      intro t
      have hf : HasDerivAt (fun r => f (s₀ - r)) (-(Real.pi * Real.sin (Real.pi * f (s₀ - t)))) t := by
        simpa using (hode (s₀ - t)).comp t ((hasDerivAt_const t s₀).sub (hasDerivAt_id t))
      have hm : HasDerivAt (fun r => morseFlow1D (-r) x) (-(Real.pi * Real.sin (Real.pi * morseFlow1D (-t) x))) t := by
        simpa using (hasDerivAt_morseFlow1D hx0 hx1 (-t)).comp t (hasDerivAt_id t).neg
      refine ⟨_, hf.sub hm, ?_⟩
      rw [show -(Real.pi * Real.sin (Real.pi * f (s₀ - t))) - -(Real.pi * Real.sin (Real.pi * morseFlow1D (-t) x)) =
          -(Real.pi * Real.sin (Real.pi * f (s₀ - t)) - Real.pi * Real.sin (Real.pi * morseFlow1D (-t) x)) by ring,
          abs_neg]
      exact hlip (f (s₀ - t)) (morseFlow1D (-t) x)
    have hzero := gronwall_zero_nonneg (sq_nonneg Real.pi) hd0 hdiff (s₀ - s) (by linarith)
    dsimp [d] at hzero
    rw [show s₀ - (s₀ - s) = s by ring, show -(s₀ - s) = s - s₀ by ring] at hzero
    linarith

/-- Global smooth Morse flow on `AN.FloerSimplex n`. -/
def morseFlow (n : ℕ) (s : ℝ) (p : AN.FloerSimplex n) : AN.FloerSimplex n :=
  ⟨fun j => morseFlow1D s (p.val j),
    ⟨fun i j hij => morseFlow1D_mono s (p.property.2 i).1 (p.property.2 j).2 (p.property.1 hij),
     fun j => morseFlow1D_bounds (p.property.2 j).1 (p.property.2 j).2⟩⟩

theorem contDiff_morseFlow_simplexParam (n : ℕ) :
    ContDiff ℝ ⊤ (fun q : ℝ × (Fin n → ℝ) => (morseFlow n q.1 (simplexParam n q.2)).val) := by
  rw [contDiff_pi]
  intro j
  have hinner : ContDiff ℝ ⊤ (fun q : ℝ × (Fin n → ℝ) => (q.1, simplexParamVal n q.2 j)) :=
    contDiff_fst.prod ((contDiff_apply ℝ ℝ j).comp ((contDiff_simplexParamVal n).comp contDiff_snd))
  exact contDiffOn_morseFlow1D.comp_contDiff hinner fun q =>
    ⟨Set.mem_univ _, (simplexParamVal_mem n q.2).2 j⟩

/-- Any piece of a `FloerMorsePath` is recovered from its value at `s₀` by `morseFlow`. -/
theorem morseFlow_eq_line {n k : ℕ} (p : AN.FloerMorsePath n k) (i : Fin k) (s₀ s : ℝ) :
    morseFlow n (s - s₀) (p.line i s₀) = p.line i s := by
  apply Subtype.ext
  funext j
  exact (morseFlow1D_unique ((p.line i s₀).property.2 j).1 ((p.line i s₀).property.2 j).2 rfl
    (fun t => p.flow i t j) s).symm

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitGraphTarget
end
