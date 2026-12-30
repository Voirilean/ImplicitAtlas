import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.CZLinear.Souriau

/-!
# Continuous phase lifts and the Cayley angle sum `Σ(U)` on `U(κ)`

This module develops two elementary analytical tools:
1. Unique continuous phase lifts `phaseLift` of `S¹`-valued paths on `[0, 1]`, with parameter
   continuity of the endpoint phase across homotopies `[0, 1] × [0, 1] → S¹`.
2. The Cayley angle sum
   `angleSum U = |κ| π + 2 ∫₀¹ Re tr (H (1 + s² H²)⁻¹) ds`,
   where `H = i (1 + U) (1 - U)⁻¹` is Hermitian for `U ∈ U(κ)` with `1 ∉ spec(U)`.
   We prove `angleSum` is continuous on `{U ∈ U(κ) | IsUnit (1 - U).det}`, invariant under
   unitary conjugation, evaluates to `∑ i, (π + 2 arctan μ_i)` in an eigenbasis of `H`,
   satisfies `exp (i · angleSum U) = det U`, and evaluates to `∑ i, φ i` on `diag(exp(i φ i))`
   with `φ i ∈ (0, 2π)`.
-/

noncomputable section

open scoped Topology ContDiff Matrix BigOperators
open Set Filter

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.CZLinear

/-! ### Continuous phase lifts on `[0, 1]` and `[0, 1]²` -/

theorem re_pos_of_norm_sub_one_lt_one {z : ℂ} (h : ‖z - 1‖ < 1) : 0 < z.re := by
  have hsq : (z.re - 1) ^ 2 ≤ ‖z - 1‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.one_re]
    nlinarith [sq_nonneg (z - 1).im]
  have h1 : |z.re - 1| ≤ ‖z - 1‖ := by
    nlinarith [sq_abs (z.re - 1), abs_nonneg (z.re - 1), norm_nonneg (z - 1)]
  have h2 : |z.re - 1| < 1 := lt_of_le_of_lt h1 h
  linarith [(abs_lt.mp h2).1]

theorem norm_div_sub_one_eq {z w : ℂ} (hw : ‖w‖ = 1) : ‖z / w - 1‖ = ‖z - w‖ := by
  have hw0 : w ≠ 0 := by intro h0; rw [h0, norm_zero] at hw; norm_num at hw
  have h : z / w - 1 = (z - w) / w := by field_simp [hw0]
  rw [h, norm_div, hw, div_one]

theorem exp_arg_mul_I_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    Complex.exp ((Complex.arg z : ℂ) * Complex.I) = z := by
  have h := Complex.abs_mul_exp_arg_mul_I z
  rw [← Complex.norm_eq_abs, hz, Complex.ofReal_one, one_mul] at h
  exact h

theorem continuousOn_arg_of_re_pos {X : Type*} [TopologicalSpace X] {f : X → ℂ} {s : Set X}
    (hf : ContinuousOn f s) (hre : ∀ x ∈ s, 0 < (f x).re) :
    ContinuousOn (fun x => Complex.arg (f x)) s := by
  intro x hx
  have hslit : f x ∈ Complex.slitPlane := Or.inl (hre x hx)
  exact (Complex.continuousAt_arg hslit).comp_continuousWithinAt (hf x hx)

/-- Uniqueness of continuous phase lifts on `[0, 1]`. -/
theorem phaseLift_unique {α β : ℝ → ℝ}
    (hα : ContinuousOn α (Set.Icc 0 1)) (hβ : ContinuousOn β (Set.Icc 0 1))
    (h0 : α 0 = β 0)
    (hexp : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Complex.exp ((α t : ℂ) * Complex.I) = Complex.exp ((β t : ℂ) * Complex.I)) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, α t = β t := by
  let g : ℝ → ℝ := fun t => (α t - β t) / (2 * Real.pi)
  have hg : ContinuousOn g (Set.Icc 0 1) :=
    (hα.sub hβ).div_const (2 * Real.pi)
  have hgint : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ m : ℤ, g t = m := by
    intro t ht
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp (hexp t ht)
    refine ⟨m, ?_⟩
    have him := congrArg Complex.im hm
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.add_im, Complex.intCast_re, Complex.intCast_im, Complex.ofReal_mul,
      Complex.ofReal_ofNat, mul_one, mul_zero, add_zero, zero_mul, zero_add] at him
    have h2pi_re : ((2 : ℂ) * (Real.pi : ℂ)).re = 2 * Real.pi := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [h2pi_re] at him
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    unfold g
    rw [div_eq_iff h2pi]
    linarith
  have hg0 : g 0 = 0 := by simp [g, h0]
  -- {t ∈ [0,1] | g t = 0} is clopen in [0,1], hence all of [0,1]
  let S : Set (Set.Icc (0 : ℝ) 1) := {t | g t.val = 0}
  have hS_open : IsOpen S := by
    have hEq : S = (fun t : Set.Icc (0 : ℝ) 1 => g t.val) ⁻¹' Set.Ioo (-(1/2 : ℝ)) (1/2) := by
      ext ⟨t, ht⟩
      simp only [S, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_Ioo]
      constructor
      · intro h; rw [h]; norm_num
      · rintro ⟨h1, h2⟩
        obtain ⟨m, hm⟩ := hgint t ht
        rw [hm] at h1 h2 ⊢
        have hm0 : m = 0 := by
          have h1' : (-1 : ℤ) < m := by
            have : ((-1 : ℤ) : ℝ) < (m : ℝ) := by push_cast; linarith
            exact_mod_cast this
          have h2' : m < (1 : ℤ) := by
            have : (m : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
            exact_mod_cast this
          omega
        simp [hm0]
    rw [hEq]
    exact isOpen_Ioo.preimage hg.restrict
  have hS_closed : IsClosed S :=
    isClosed_singleton.preimage hg.restrict
  have hS_ne : S.Nonempty := ⟨⟨0, Set.left_mem_Icc.mpr zero_le_one⟩, hg0⟩
  have hconn : IsPreconnected (Set.univ : Set (Set.Icc (0 : ℝ) 1)) :=
    isPreconnected_univ
  have hS_univ : S = Set.univ :=
    IsClopen.eq_univ ⟨hS_closed, hS_open⟩ hS_ne
  intro t ht
  have hgt : g t = 0 := by
    have hmem : (⟨t, ht⟩ : Set.Icc (0 : ℝ) 1) ∈ S := by rw [hS_univ]; trivial
    exact hmem
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hsub : α t - β t = 0 := (div_eq_zero_iff.mp hgt).resolve_right h2pi
  linarith

/-- Explicit step-by-step lift of an `S¹`-valued function on `[0, 1]` when mesh `1/N` has oscillation `< 1`. -/
theorem phaseLift_of_mesh {f : ℝ → ℂ} {N : ℕ} (hN : 0 < N)
    (hf : ContinuousOn f (Set.Icc 0 1))
    (hnorm : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f t‖ = 1)
    (hf0 : f 0 = 1)
    (hmesh : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |s - t| ≤ (1 : ℝ) / N → ‖f s - f t‖ < 1) :
    ∃ α : ℝ → ℝ, ContinuousOn α (Set.Icc 0 1) ∧ α 0 = 0 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, Complex.exp ((α t : ℂ) * Complex.I) = f t) ∧
      α 1 = ∑ j ∈ Finset.range N, Complex.arg (f (((j + 1 : ℕ) : ℝ) / N) / f ((j : ℝ) / N)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  -- Prove by induction on k ≤ N on the interval [0, k/N]
  suffices hstep : ∀ k ≤ N,
      ∃ α : ℝ → ℝ, ContinuousOn α (Set.Icc 0 ((k : ℝ) / N)) ∧ α 0 = 0 ∧
        (∀ t ∈ Set.Icc (0 : ℝ) ((k : ℝ) / N), Complex.exp ((α t : ℂ) * Complex.I) = f t) ∧
        α ((k : ℝ) / N) =
          ∑ j ∈ Finset.range k, Complex.arg (f (((j + 1 : ℕ) : ℝ) / N) / f ((j : ℝ) / N)) by
    obtain ⟨α, hαc, hα0, hαe, hα1⟩ := hstep N le_rfl
    rw [div_self hNpos.ne'] at hαc hαe hα1
    exact ⟨α, hαc, hα0, hαe, hα1⟩
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨fun _ => 0, continuousOn_const, rfl, ?_, by simp⟩
    intro t ht
    rw [Nat.cast_zero, zero_div] at ht
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    rw [ht0, hf0]
    simp
  | succ k ih =>
    intro hkN
    have hk_le : k ≤ N := Nat.le_of_succ_le hkN
    obtain ⟨α, hαc, hα0, hαe, hαk⟩ := ih hk_le
    let a : ℝ := (k : ℝ) / N
    let b : ℝ := ((k + 1 : ℕ) : ℝ) / N
    have ha0 : 0 ≤ a := div_nonneg (Nat.cast_nonneg k) hNpos.le
    have hab : a ≤ b := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hNpos.le
    have hb1 : b ≤ 1 := (div_le_one hNpos).mpr (by exact_mod_cast hkN)
    have ha1 : a ≤ 1 := hab.trans hb1
    have hba : b - a = 1 / N := by
      simp only [a, b, Nat.cast_add, Nat.cast_one]
      ring
    let β : ℝ → ℝ := fun t => if t ≤ a then α t else α a + Complex.arg (f t / f a)
    have hfa_norm : ‖f a‖ = 1 := hnorm a ⟨ha0, ha1⟩
    have hfa_ne : f a ≠ 0 := by intro h0; rw [h0, norm_zero] at hfa_norm; norm_num at hfa_norm
    have hre : ∀ t ∈ Set.Icc a b, 0 < (f t / f a).re := by
      intro t ht
      apply re_pos_of_norm_sub_one_lt_one
      rw [norm_div_sub_one_eq hfa_norm]
      refine hmesh t ⟨ha0.trans ht.1, ht.2.trans hb1⟩ a ⟨ha0, ha1⟩ ?_
      rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
      linarith [ht.2, hba]
    have hβ_left : ContinuousOn β (Set.Icc 0 a) :=
      hαc.congr fun t ht => by dsimp only [β]; rw [if_pos ht.2]
    have hβ_right : ContinuousOn β (Set.Icc a b) := by
      have hf_ab : ContinuousOn (fun t => f t / f a) (Set.Icc a b) :=
        (hf.mono fun t ht => ⟨ha0.trans ht.1, ht.2.trans hb1⟩).div_const (f a)
      have harg : ContinuousOn (fun t => α a + Complex.arg (f t / f a)) (Set.Icc a b) :=
        continuousOn_const.add (continuousOn_arg_of_re_pos hf_ab hre)
      refine harg.congr fun t ht => ?_
      by_cases hta : t ≤ a
      · have heq : t = a := le_antisymm hta ht.1
        subst heq
        simp [β, div_self hfa_ne]
      · simp [β, hta]
    have hβc : ContinuousOn β (Set.Icc 0 b) := by
      have hunion : Set.Icc 0 b = Set.Icc 0 a ∪ Set.Icc a b := (Set.Icc_union_Icc_eq_Icc ha0 hab).symm
      rw [hunion]
      exact continuousOn_union_of_isClosed hβ_left hβ_right isClosed_Icc isClosed_Icc
    have hβ0 : β 0 = 0 := by simp [β, ha0, hα0]
    have hβe : ∀ t ∈ Set.Icc (0 : ℝ) b, Complex.exp ((β t : ℂ) * Complex.I) = f t := by
      intro t ht
      by_cases hta : t ≤ a
      · simp only [β, hta, ↓reduceIte]
        exact hαe t ⟨ht.1, hta⟩
      · simp only [β, hta, ↓reduceIte]
        have hta' : a ≤ t := le_of_not_le hta
        have hft_norm : ‖f t‖ = 1 := hnorm t ⟨ht.1, ht.2.trans hb1⟩
        have hdiv_norm : ‖f t / f a‖ = 1 := by rw [norm_div, hft_norm, hfa_norm, div_one]
        rw [Complex.ofReal_add, add_mul, Complex.exp_add, hαe a ⟨ha0, le_rfl⟩,
          exp_arg_mul_I_of_norm_eq_one hdiv_norm, mul_div_cancel₀ _ hfa_ne]
    have hβb : β b = ∑ j ∈ Finset.range (k + 1),
        Complex.arg (f (((j + 1 : ℕ) : ℝ) / N) / f ((j : ℝ) / N)) := by
      rw [Finset.sum_range_succ, ← hαk]
      have hba_lt : a < b := by linarith [hba, div_pos (zero_lt_one : (0 : ℝ) < 1) hNpos]
      simp only [β, not_le.mpr hba_lt, ↓reduceIte]
      rfl
    exact ⟨β, hβc, hβ0, hβe, hβb⟩

/-- Existence and uniqueness of the continuous phase lift on `[0, 1]`. -/
theorem existsUnique_phaseLift {f : ℝ → ℂ}
    (hf : ContinuousOn f (Set.Icc 0 1))
    (hnorm : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f t‖ = 1)
    (hf0 : f 0 = 1) :
    ∃ α : ℝ → ℝ, ContinuousOn α (Set.Icc 0 1) ∧ α 0 = 0 ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, Complex.exp ((α t : ℂ) * Complex.I) = f t := by
  have hunif := isCompact_Icc.uniformContinuousOn_of_continuous hf
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨δ, hδpos, hδ⟩ := hunif 1 zero_lt_one
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hNpos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
    rw [hN0, Nat.cast_zero] at hN
    linarith [div_pos (zero_lt_one : (0 : ℝ) < 1) hδpos]
  have hmesh : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |s - t| ≤ (1 : ℝ) / N → ‖f s - f t‖ < 1 := by
    intro s hs t ht hst
    have h1N : (1 : ℝ) / N < δ := by
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hNpos)]
      have := (div_lt_iff₀ hδpos).mp hN
      linarith
    have hdist : dist s t < δ := by
      rw [Real.dist_eq]
      exact lt_of_le_of_lt hst h1N
    simpa only [dist_eq_norm] using hδ s hs t ht hdist
  obtain ⟨α, hαc, hα0, hαe, _⟩ := phaseLift_of_mesh hNpos hf hnorm hf0 hmesh
  exact ⟨α, hαc, hα0, hαe⟩

open Classical in
/-- The canonical endpoint phase `α(1)` of the unique continuous lift of `f : [0, 1] → S¹` with `α(0) = 0`. -/
def phaseLiftEnd (f : ℝ → ℂ) : ℝ :=
  if h : ContinuousOn f (Set.Icc 0 1) ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f t‖ = 1) ∧ f 0 = 1 then
    (existsUnique_phaseLift h.1 h.2.1 h.2.2).choose 1
  else 0

open Classical in
theorem phaseLiftEnd_eq_of_lift {f : ℝ → ℂ} {α : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1))
    (hnorm : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f t‖ = 1)
    (hf0 : f 0 = 1)
    (hα : ContinuousOn α (Set.Icc 0 1))
    (hexp : ∀ t ∈ Set.Icc (0 : ℝ) 1, Complex.exp ((α t : ℂ) * Complex.I) = f t) :
    phaseLiftEnd f = α 1 - α 0 := by
  have hcond : ContinuousOn f (Set.Icc 0 1) ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f t‖ = 1) ∧ f 0 = 1 :=
    ⟨hf, hnorm, hf0⟩
  unfold phaseLiftEnd
  rw [dif_pos hcond]
  set β := (existsUnique_phaseLift hf hnorm hf0).choose
  have hβ := (existsUnique_phaseLift hf hnorm hf0).choose_spec
  have hshift : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Complex.exp (((α t - α 0 : ℝ) : ℂ) * Complex.I) = f t := by
    intro t ht
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, hexp t ht,
      hexp 0 (Set.left_mem_Icc.mpr zero_le_one), hf0, div_one]
  exact phaseLift_unique hβ.1 (hα.sub continuousOn_const) (by simp [hβ.2.1])
    (fun t ht => (hβ.2.2 t ht).trans (hshift t ht).symm) 1 (Set.right_mem_Icc.mpr zero_le_one)

open Classical in
theorem exp_phaseLiftEnd {f : ℝ → ℂ}
    (hf : ContinuousOn f (Set.Icc 0 1))
    (hnorm : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f t‖ = 1)
    (hf0 : f 0 = 1) :
    Complex.exp ((phaseLiftEnd f : ℂ) * Complex.I) = f 1 := by
  have hcond : ContinuousOn f (Set.Icc 0 1) ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f t‖ = 1) ∧ f 0 = 1 :=
    ⟨hf, hnorm, hf0⟩
  unfold phaseLiftEnd
  rw [dif_pos hcond]
  exact (existsUnique_phaseLift hf hnorm hf0).choose_spec.2.2 1 (Set.right_mem_Icc.mpr zero_le_one)

theorem phaseLiftEnd_congr {f g : ℝ → ℂ}
    (hf : ContinuousOn f (Set.Icc 0 1))
    (hnorm : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖f t‖ = 1)
    (hf0 : f 0 = 1)
    (heq : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t = g t) :
    phaseLiftEnd f = phaseLiftEnd g := by
  have hg : ContinuousOn g (Set.Icc 0 1) := hf.congr fun t ht => (heq t ht).symm
  have hgnorm : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖g t‖ = 1 := fun t ht => by rw [← heq t ht]; exact hnorm t ht
  have hg0 : g 0 = 1 := by rw [← heq 0 (Set.left_mem_Icc.mpr zero_le_one)]; exact hf0
  obtain ⟨α, hαc, hα0, hαe⟩ := existsUnique_phaseLift hf hnorm hf0
  rw [phaseLiftEnd_eq_of_lift hf hnorm hf0 hαc hαe,
    phaseLiftEnd_eq_of_lift hg hgnorm hg0 hαc fun t ht => (hαe t ht).trans (heq t ht)]

/-- Endpoint phase `s ↦ phaseLiftEnd (F s)` is continuous across a homotopy `F : [0, 1]² → S¹`. -/
theorem continuousOn_phaseLiftEnd {F : ℝ → ℝ → ℂ}
    (hF : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Set.Icc 0 1 ×ˢ Set.Icc 0 1))
    (hnorm : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖F s t‖ = 1)
    (hF0 : ∀ s ∈ Set.Icc (0 : ℝ) 1, F s 0 = 1) :
    ContinuousOn (fun s => phaseLiftEnd (F s)) (Set.Icc 0 1) := by
  have hcomp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hunif := hcomp.uniformContinuousOn_of_continuous hF
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨δ, hδpos, hδ⟩ := hunif 1 zero_lt_one
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hNpos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
    rw [hN0, Nat.cast_zero] at hN
    linarith [div_pos (zero_lt_one : (0 : ℝ) < 1) hδpos]
  have h1N : (1 : ℝ) / N < δ := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hNpos)]
    have := (div_lt_iff₀ hδpos).mp hN
    linarith
  have hmesh : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t₁ ∈ Set.Icc (0 : ℝ) 1, ∀ t₂ ∈ Set.Icc (0 : ℝ) 1,
      |t₁ - t₂| ≤ (1 : ℝ) / N → ‖F s t₁ - F s t₂‖ < 1 := by
    intro s hs t₁ ht₁ t₂ ht₂ hst
    have hdist : dist (s, t₁) (s, t₂) < δ := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_right (abs_nonneg _)]
      exact lt_of_le_of_lt hst h1N
    simpa only [dist_eq_norm] using hδ (s, t₁) ⟨hs, ht₁⟩ (s, t₂) ⟨hs, ht₂⟩ hdist
  have hform : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      phaseLiftEnd (F s) =
        ∑ j ∈ Finset.range N, Complex.arg (F s (((j + 1 : ℕ) : ℝ) / N) / F s ((j : ℝ) / N)) := by
    intro s hs
    have hFs : ContinuousOn (F s) (Set.Icc 0 1) :=
      hF.comp (continuousOn_const.prod continuousOn_id) fun t ht => ⟨hs, ht⟩
    obtain ⟨α, hαc, hα0, hαe, hα1⟩ := phaseLift_of_mesh hNpos hFs (hnorm s hs) (hF0 s hs) (hmesh s hs)
    rw [phaseLiftEnd_eq_of_lift hFs (hnorm s hs) (hF0 s hs) hαc hαe, hα0, sub_zero, hα1]
  refine ContinuousOn.congr ?_ hform
  refine continuousOn_finset_sum _ fun j hj => ?_
  have hjN : j < N := Finset.mem_range.mp hj
  have hNposR : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  have ha_mem : ((j : ℝ) / N) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg j) hNposR.le, (div_le_one hNposR).mpr (by exact_mod_cast hjN.le)⟩
  have hb_mem : (((j + 1 : ℕ) : ℝ) / N) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) hNposR.le, (div_le_one hNposR).mpr (by exact_mod_cast hjN)⟩
  have hfa : ContinuousOn (fun s => F s ((j : ℝ) / N)) (Set.Icc 0 1) :=
    hF.comp (continuousOn_id.prod continuousOn_const) fun s hs => ⟨hs, ha_mem⟩
  have hfb : ContinuousOn (fun s => F s (((j + 1 : ℕ) : ℝ) / N)) (Set.Icc 0 1) :=
    hF.comp (continuousOn_id.prod continuousOn_const) fun s hs => ⟨hs, hb_mem⟩
  have hdiv : ContinuousOn (fun s => F s (((j + 1 : ℕ) : ℝ) / N) / F s ((j : ℝ) / N)) (Set.Icc 0 1) :=
    hfb.div hfa fun s hs h0 => by
      have hn := hnorm s hs _ ha_mem
      rw [h0, norm_zero] at hn
      norm_num at hn
  refine continuousOn_arg_of_re_pos hdiv fun s hs => ?_
  apply re_pos_of_norm_sub_one_lt_one
  rw [norm_div_sub_one_eq (hnorm s hs _ ha_mem)]
  refine hmesh s hs _ hb_mem _ ha_mem ?_
  have hdiff : (((j + 1 : ℕ) : ℝ) / N) - (j : ℝ) / N = (1 : ℝ) / N := by
    rw [Nat.cast_add, Nat.cast_one]; ring
  rw [hdiff, abs_of_nonneg (div_nonneg zero_le_one hNposR.le)]

/-! ### Cayley transform and angle sum on `U(κ)` -/

/-- Unitary Cayley transform `C(U) = i (1 + U) (1 - U)⁻¹`. -/
def unitaryCayley {κ : Type*} [Fintype κ] [DecidableEq κ] (U : Matrix κ κ ℂ) : Matrix κ κ ℂ :=
  Complex.I • ((1 + U) * (1 - U)⁻¹)

theorem unitaryCayley_isHermitian {κ : Type*} [Fintype κ] [DecidableEq κ]
    {U : Matrix κ κ ℂ} (hU : U ∈ Matrix.unitaryGroup κ ℂ) (hunit : IsUnit (1 - U).det) :
    (unitaryCayley U).IsHermitian := by
  have hUH : Uᴴ * U = 1 := hU.1
  have hHU : U * Uᴴ = 1 := hU.2
  have hinv_r : (1 - U) * (1 - U)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hunit
  have hinv_l : (1 - U)⁻¹ * (1 - U) = 1 := Matrix.nonsing_inv_mul _ hunit
  have hcomm : (1 + U) * (1 - U)⁻¹ = (1 - U)⁻¹ * (1 + U) := by
    have h1 : (1 - U) * (1 + U) = (1 + U) * (1 - U) := by noncomm_ring
    calc (1 + U) * (1 - U)⁻¹
        = (1 - U)⁻¹ * ((1 - U) * (1 + U)) * (1 - U)⁻¹ := by
          rw [← Matrix.mul_assoc, hinv_l, Matrix.one_mul]
      _ = (1 - U)⁻¹ * ((1 + U) * (1 - U)) * (1 - U)⁻¹ := by rw [h1]
      _ = (1 - U)⁻¹ * (1 + U) := by rw [Matrix.mul_assoc, Matrix.mul_assoc, hinv_r, Matrix.mul_one]
  have hsubH : (1 - U)ᴴ = -(Uᴴ * (1 - U)) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.mul_sub, Matrix.mul_one, hUH]
    noncomm_ring
  have haddH : (1 + U)ᴴ = Uᴴ * (1 + U) := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.mul_add, Matrix.mul_one, hUH]
    abel
  have hinvH : ((1 - U)⁻¹)ᴴ = -((1 - U)⁻¹ * U) := by
    have h1 : (1 - U)ᴴ * (-((1 - U)⁻¹ * U)) = 1 := by
      rw [hsubH, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc,
        ← Matrix.mul_assoc (1 - U), hinv_r, Matrix.one_mul, hUH]
    have hunitH : IsUnit (1 - U)ᴴ.det := by
      rw [Matrix.det_conjTranspose, isUnit_iff_ne_zero]
      exact star_ne_zero.mpr (isUnit_iff_ne_zero.mp hunit)
    have h2 : (1 - U)ᴴ * ((1 - U)⁻¹)ᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, hinv_l, Matrix.conjTranspose_one]
    have h3 := congrArg ((1 - U)ᴴ⁻¹ * ·) (h2.trans h1.symm)
    dsimp only at h3
    rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunitH,
      Matrix.one_mul, Matrix.one_mul] at h3
  unfold unitaryCayley Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I, Matrix.conjTranspose_mul,
    hinvH, haddH, Matrix.neg_mul, smul_neg, neg_smul, neg_neg, Matrix.mul_assoc,
    ← Matrix.mul_assoc U, hHU, Matrix.one_mul, ← hcomm]

theorem isUnit_one_add_sq_hermitian {κ : Type*} [Fintype κ] [DecidableEq κ]
    {H : Matrix κ κ ℂ} (hH : H.IsHermitian) (s : ℝ) :
    IsUnit (1 + ((s ^ 2 : ℝ) : ℂ) • (H * H)).det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv0, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hdp : dotProduct (star v) ((1 + ((s ^ 2 : ℝ) : ℂ) • (H * H)).mulVec v) = 0 := by
    rw [hMv, dotProduct_zero]
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec_assoc, dotProduct_add, dotProduct_smul,
    smul_eq_mul, ← Matrix.mulVec_mulVec] at hdp
  have hHH : dotProduct (star v) (H.mulVec (H.mulVec v)) = dotProduct (star (H.mulVec v)) (H.mulVec v) := by
    have h1 : star (H.mulVec v) = Matrix.vecMul (star v) H := by
      ext i
      simp only [Pi.star_apply, Matrix.mulVec, Matrix.vecMul, dotProduct, star_sum, star_mul']
      refine Finset.sum_congr rfl fun j _ => ?_
      have hHij : star (H i j) = H j i := congrFun (congrFun hH j) i
      rw [hHij, mul_comm]
    rw [h1, Matrix.dotProduct_mulVec]
  rw [hHH] at hdp
  have hre := congrArg Complex.re hdp
  have hnorm_ge : ∀ w : κ → ℂ, (dotProduct (star w) w).re = ∑ i : κ, Complex.normSq (w i) := by
    intro w
    unfold dotProduct
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.star_apply, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.normSq_apply]
    ring
  rw [Complex.zero_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, hnorm_ge v, hnorm_ge (H.mulVec v)] at hre
  have hsum_nn : 0 ≤ ∑ i : κ, Complex.normSq (H.mulVec v i) :=
    Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
  have hv_sum0 : ∑ i : κ, Complex.normSq (v i) = 0 := by
    have h1 : 0 ≤ ∑ i : κ, Complex.normSq (v i) :=
      Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
    have h2 : 0 ≤ s ^ 2 * ∑ i : κ, Complex.normSq (H.mulVec v i) :=
      mul_nonneg (sq_nonneg s) hsum_nn
    linarith
  apply hv0
  ext i
  have hi : Complex.normSq (v i) = 0 := by
    have hle := Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (v j)) (Finset.mem_univ i)
    linarith [Complex.normSq_nonneg (v i)]
  exact Complex.normSq_eq_zero.mp hi

/-- The Cayley angle sum `Σ(U) = |κ| π + 2 ∫₀¹ Re tr (H (1 + s² H²)⁻¹) ds` for `U ∈ U(κ)`. -/
def angleSum {κ : Type*} [Fintype κ] [DecidableEq κ] (U : Matrix κ κ ℂ) : ℝ :=
  let H := unitaryCayley U
  (Fintype.card κ : ℝ) * Real.pi +
    2 * ∫ s in (0 : ℝ)..1, (Matrix.trace (H * (1 + ((s ^ 2 : ℝ) : ℂ) • (H * H))⁻¹)).re

theorem inv_cayley_formula {κ : Type*} [Fintype κ] [DecidableEq κ]
    {U : Matrix κ κ ℂ} (_hU : U ∈ Matrix.unitaryGroup κ ℂ) (hunit : IsUnit (1 - U).det) :
    let H := unitaryCayley U
    IsUnit (H + Complex.I • (1 : Matrix κ κ ℂ)).det ∧
      U = (H - Complex.I • (1 : Matrix κ κ ℂ)) * (H + Complex.I • (1 : Matrix κ κ ℂ))⁻¹ := by
  intro H
  have hinv_r : (1 - U) * (1 - U)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hunit
  have hinv_l : (1 - U)⁻¹ * (1 - U) = 1 := Matrix.nonsing_inv_mul _ hunit
  have hplus : H + Complex.I • (1 : Matrix κ κ ℂ) = (2 * Complex.I) • (1 - U)⁻¹ := by
    have h1 : (1 + U) * (1 - U)⁻¹ + 1 = (2 : ℂ) • (1 - U)⁻¹ := by
      calc (1 + U) * (1 - U)⁻¹ + 1
          = (1 + U) * (1 - U)⁻¹ + (1 - U) * (1 - U)⁻¹ := by rw [hinv_r]
        _ = ((1 + U) + (1 - U)) * (1 - U)⁻¹ := by rw [← Matrix.add_mul]
        _ = ((2 : ℂ) • (1 : Matrix κ κ ℂ)) * (1 - U)⁻¹ := by
            congr 1; ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
              smul_eq_mul]; ring
        _ = (2 : ℂ) • (1 - U)⁻¹ := by rw [Matrix.smul_mul, Matrix.one_mul]
    calc H + Complex.I • 1
        = Complex.I • ((1 + U) * (1 - U)⁻¹ + 1) := by rw [smul_add]; rfl
      _ = Complex.I • ((2 : ℂ) • (1 - U)⁻¹) := by rw [h1]
      _ = (2 * Complex.I) • (1 - U)⁻¹ := by rw [smul_smul, mul_comm]
  have hminus : H - Complex.I • (1 : Matrix κ κ ℂ) = (2 * Complex.I) • (U * (1 - U)⁻¹) := by
    have h1 : (1 + U) * (1 - U)⁻¹ - 1 = (2 : ℂ) • (U * (1 - U)⁻¹) := by
      calc (1 + U) * (1 - U)⁻¹ - 1
          = (1 + U) * (1 - U)⁻¹ - (1 - U) * (1 - U)⁻¹ := by rw [hinv_r]
        _ = ((1 + U) - (1 - U)) * (1 - U)⁻¹ := by rw [← Matrix.sub_mul]
        _ = ((2 : ℂ) • U) * (1 - U)⁻¹ := by
            congr 1; ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
              smul_eq_mul]; ring
        _ = (2 : ℂ) • (U * (1 - U)⁻¹) := by rw [Matrix.smul_mul]
    calc H - Complex.I • 1
        = Complex.I • ((1 + U) * (1 - U)⁻¹ - 1) := by rw [smul_sub]; rfl
      _ = Complex.I • ((2 : ℂ) • (U * (1 - U)⁻¹)) := by rw [h1]
      _ = (2 * Complex.I) • (U * (1 - U)⁻¹) := by rw [smul_smul, mul_comm]
  have h2Ine : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  have hdet_inv : IsUnit ((1 - U)⁻¹).det := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', isUnit_iff_ne_zero]
    exact inv_ne_zero (isUnit_iff_ne_zero.mp hunit)
  have hunit_plus : IsUnit (H + Complex.I • (1 : Matrix κ κ ℂ)).det := by
    rw [hplus, Matrix.det_smul]
    exact (pow_ne_zero _ h2Ine).isUnit.mul hdet_inv
  refine ⟨hunit_plus, ?_⟩
  have hinv_plus : (H + Complex.I • (1 : Matrix κ κ ℂ))⁻¹ = ((2 * Complex.I)⁻¹ : ℂ) • (1 - U) := by
    rw [hplus]
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ h2Ine, one_smul, hinv_l]
  rw [hminus, hinv_plus, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ h2Ine,
    one_smul, Matrix.mul_assoc, hinv_l, Matrix.mul_one]

theorem integral_div_one_add_sq_mul (μ : ℝ) :
    ∫ s in (0 : ℝ)..1, μ / (1 + s ^ 2 * μ ^ 2) = Real.arctan μ := by
  have hder : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x => Real.arctan (x * μ)) (μ / (1 + s ^ 2 * μ ^ 2)) s := by
    intro s _
    have h1 : HasDerivAt (fun x : ℝ => x * μ) μ s := by
      simpa only [one_mul] using (hasDerivAt_id s).mul_const μ
    have h2 := h1.arctan
    refine h2.congr_deriv ?_
    ring
  have hint : IntervalIntegrable (fun s : ℝ => μ / (1 + s ^ 2 * μ ^ 2)) MeasureTheory.volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    refine continuous_const.div (continuous_const.add ((continuous_pow 2).mul continuous_const)) fun s => ?_
    nlinarith [sq_nonneg (s * μ)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint]
  simp

theorem exp_pi_add_two_arctan_mul_I (μ : ℝ) :
    Complex.exp (((Real.pi + 2 * Real.arctan μ : ℝ) : ℂ) * Complex.I) =
      ((μ : ℂ) - Complex.I) / ((μ : ℂ) + Complex.I) := by
  set θ := Real.arctan μ
  have hcos_pos : 0 < Real.cos θ := Real.cos_arctan_pos μ
  have hcos_ne : (Real.cos θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos_pos.ne'
  have hμ : μ = Real.sin θ / Real.cos θ := by
    rw [← Real.tan_eq_sin_div_cos, Real.tan_arctan]
  have hden_ne : ((μ : ℂ) + Complex.I) ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp at him
  have hexp : Complex.exp (((Real.pi + 2 * θ : ℝ) : ℂ) * Complex.I) =
      -(Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I)) := by
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I,
      Complex.ofReal_mul, Complex.ofReal_ofNat, mul_assoc, two_mul, Complex.exp_add]
    ring
  rw [hexp, Complex.exp_mul_I, hμ]
  push_cast
  have hcos_ne' : Complex.cos (θ : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_cos]; exact hcos_ne
  have hden_ne' : Complex.sin (θ : ℂ) / Complex.cos (θ : ℂ) + Complex.I ≠ 0 := by
    rw [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_div, ← hμ]
    exact hden_ne
  have hsc : Complex.sin (θ : ℂ) ^ 2 + Complex.cos (θ : ℂ) ^ 2 = 1 := Complex.sin_sq_add_cos_sq _
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have htrig : (Complex.sin (θ : ℂ) / Complex.cos (θ : ℂ) + Complex.I) *
      (-((Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I) *
        (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I))) =
      Complex.sin (θ : ℂ) / Complex.cos (θ : ℂ) - Complex.I := by
    have h1 : (Complex.sin (θ : ℂ) + Complex.I * Complex.cos (θ : ℂ)) *
        (-((Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I) *
          (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I))) =
        Complex.sin (θ : ℂ) - Complex.I * Complex.cos (θ : ℂ) := by
      linear_combination
        (-(Complex.sin (θ : ℂ) ^ 3) - 2 * Complex.cos (θ : ℂ) ^ 2 * Complex.sin (θ : ℂ) -
          Complex.cos (θ : ℂ) * Complex.sin (θ : ℂ) ^ 2 * Complex.I) * hI +
        (Complex.sin (θ : ℂ) - Complex.cos (θ : ℂ) * Complex.I) * hsc
    have h2 := congrArg (· / Complex.cos (θ : ℂ)) h1
    dsimp only at h2
    rw [mul_div_right_comm, add_div, mul_div_cancel_right₀ _ hcos_ne',
      sub_div, mul_div_cancel_right₀ _ hcos_ne'] at h2
    exact h2
  rw [eq_div_iff hden_ne', mul_comm]
  exact htrig

/-- Spectral evaluation of `angleSum U` in terms of the eigenvalues of `H = unitaryCayley U`. -/
theorem angleSum_eq_sum_eigenvalues {κ : Type*} [Fintype κ] [DecidableEq κ]
    {U : Matrix κ κ ℂ} (hU : U ∈ Matrix.unitaryGroup κ ℂ) (hunit : IsUnit (1 - U).det) :
    let hH := unitaryCayley_isHermitian hU hunit
    angleSum U = ∑ i : κ, (Real.pi + 2 * Real.arctan (hH.eigenvalues i)) := by
  intro hH
  set H := unitaryCayley U
  set V : Matrix κ κ ℂ := (hH.eigenvectorUnitary : Matrix κ κ ℂ)
  have hVH : Vᴴ * V = 1 := (Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2)
  have hHV : V * Vᴴ = 1 := (Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2)
  have hspec : H = V * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Vᴴ := by
    have h := hH.spectral_theorem
    simpa [Function.comp_def, Matrix.star_eq_conjTranspose, V] using h
  have htr : ∀ s : ℝ,
      (Matrix.trace (H * (1 + ((s ^ 2 : ℝ) : ℂ) • (H * H))⁻¹)).re =
        ∑ i : κ, hH.eigenvalues i / (1 + s ^ 2 * (hH.eigenvalues i) ^ 2) := by
    intro s
    let d : κ → ℂ := fun i => (hH.eigenvalues i : ℂ)
    let q : κ → ℂ := fun i => 1 + ((s ^ 2 : ℝ) : ℂ) * (d i * d i)
    have hq_ne : ∀ i, q i ≠ 0 := by
      intro i h0
      have hre := congrArg Complex.re h0
      simp only [q, d, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re] at hre
      nlinarith [sq_nonneg (s * hH.eigenvalues i)]
    have hHH : H * H = V * Matrix.diagonal (fun i => d i * d i) * Vᴴ := by
      rw [hspec]
      calc (V * Matrix.diagonal d * Vᴴ) * (V * Matrix.diagonal d * Vᴴ)
          = V * (Matrix.diagonal d * (Vᴴ * V) * Matrix.diagonal d) * Vᴴ := by
            simp only [Matrix.mul_assoc]
        _ = V * (Matrix.diagonal d * Matrix.diagonal d) * Vᴴ := by rw [hVH, Matrix.mul_one]
        _ = V * Matrix.diagonal (fun i => d i * d i) * Vᴴ := by rw [Matrix.diagonal_mul_diagonal]
    have hQ : 1 + ((s ^ 2 : ℝ) : ℂ) • (H * H) = V * Matrix.diagonal q * Vᴴ := by
      rw [hHH]
      have h1 : (1 : Matrix κ κ ℂ) = V * Matrix.diagonal (fun _ => (1 : ℂ)) * Vᴴ := by
        rw [Matrix.diagonal_one, Matrix.mul_one, hHV]
      rw [h1, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.add_mul, ← Matrix.mul_add]
      congr 2
      ext i j
      by_cases hij : i = j
      · subst hij; simp [q]
      · simp [hij]
    have hQinv : (1 + ((s ^ 2 : ℝ) : ℂ) • (H * H))⁻¹ = V * Matrix.diagonal (fun i => (q i)⁻¹) * Vᴴ := by
      rw [hQ]
      apply Matrix.inv_eq_right_inv
      calc (V * Matrix.diagonal q * Vᴴ) * (V * Matrix.diagonal (fun i => (q i)⁻¹) * Vᴴ)
          = V * (Matrix.diagonal q * (Vᴴ * V) * Matrix.diagonal (fun i => (q i)⁻¹)) * Vᴴ := by
            simp only [Matrix.mul_assoc]
        _ = V * Matrix.diagonal (fun i => q i * (q i)⁻¹) * Vᴴ := by
            rw [hVH, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
        _ = V * Matrix.diagonal (fun _ => (1 : ℂ)) * Vᴴ := by
            congr 2; ext i j; by_cases hij : i = j
            · subst hij; simp [mul_inv_cancel₀ (hq_ne i)]
            · simp [hij]
        _ = 1 := by rw [Matrix.diagonal_one, Matrix.mul_one, hHV]
    have hprod : H * (1 + ((s ^ 2 : ℝ) : ℂ) • (H * H))⁻¹ =
        V * Matrix.diagonal (fun i => d i * (q i)⁻¹) * Vᴴ := by
      rw [hQinv, hspec]
      calc (V * Matrix.diagonal d * Vᴴ) * (V * Matrix.diagonal (fun i => (q i)⁻¹) * Vᴴ)
          = V * (Matrix.diagonal d * (Vᴴ * V) * Matrix.diagonal (fun i => (q i)⁻¹)) * Vᴴ := by
            simp only [Matrix.mul_assoc]
        _ = V * Matrix.diagonal (fun i => d i * (q i)⁻¹) * Vᴴ := by
            rw [hVH, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
    rw [hprod, Matrix.trace_mul_cycle, hVH, Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hreal : d i * (q i)⁻¹ = ((hH.eigenvalues i / (1 + s ^ 2 * (hH.eigenvalues i) ^ 2) : ℝ) : ℂ) := by
      simp only [d, q, Complex.ofReal_div, Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_one,
        Complex.ofReal_mul, Complex.ofReal_pow, div_eq_mul_inv, sq]
    rw [hreal, Complex.ofReal_re]
  dsimp only [angleSum]
  change (Fintype.card κ : ℝ) * Real.pi +
      2 * ∫ s in (0 : ℝ)..1, (Matrix.trace (H * (1 + ((s ^ 2 : ℝ) : ℂ) • (H * H))⁻¹)).re = _
  simp_rw [htr]
  rw [intervalIntegral.integral_finset_sum]
  · simp_rw [integral_div_one_add_sq_mul]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
  · intro i _
    refine Continuous.intervalIntegrable ?_ 0 1
    refine continuous_const.div (continuous_const.add ((continuous_pow 2).mul continuous_const)) fun s => ?_
    nlinarith [sq_nonneg (s * hH.eigenvalues i)]

/-- **`exp (i · angleSum U) = det U`** for every unitary `U` with `1 ∉ spec(U)`. -/
theorem exp_angleSum_mul_I {κ : Type*} [Fintype κ] [DecidableEq κ]
    {U : Matrix κ κ ℂ} (hU : U ∈ Matrix.unitaryGroup κ ℂ) (hunit : IsUnit (1 - U).det) :
    Complex.exp ((angleSum U : ℂ) * Complex.I) = U.det := by
  have hH := unitaryCayley_isHermitian hU hunit
  rw [angleSum_eq_sum_eigenvalues hU hunit, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  simp_rw [exp_pi_add_two_arctan_mul_I]
  set H := unitaryCayley U
  set V : Matrix κ κ ℂ := (hH.eigenvectorUnitary : Matrix κ κ ℂ)
  have hVH : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  have hHV : V * Vᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
  have hspec : H = V * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Vᴴ := by
    simpa [Function.comp_def, Matrix.star_eq_conjTranspose, V] using hH.spectral_theorem
  have hUeq := (inv_cayley_formula hU hunit).2
  let dp : κ → ℂ := fun i => (hH.eigenvalues i : ℂ) + Complex.I
  let dm : κ → ℂ := fun i => (hH.eigenvalues i : ℂ) - Complex.I
  have hHplus : H + Complex.I • (1 : Matrix κ κ ℂ) = V * Matrix.diagonal dp * Vᴴ := by
    have h1 : Complex.I • (1 : Matrix κ κ ℂ) = V * Matrix.diagonal (fun _ => Complex.I) * Vᴴ := by
      have : Matrix.diagonal (fun _ : κ => Complex.I) = Complex.I • (1 : Matrix κ κ ℂ) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [this, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hHV]
    conv_lhs => rw [hspec, h1]
    rw [← Matrix.add_mul, ← Matrix.mul_add]
    congr 2; ext i j; by_cases hij : i = j <;> simp [hij, dp]
  have hHminus : H - Complex.I • (1 : Matrix κ κ ℂ) = V * Matrix.diagonal dm * Vᴴ := by
    have h1 : Complex.I • (1 : Matrix κ κ ℂ) = V * Matrix.diagonal (fun _ => Complex.I) * Vᴴ := by
      have : Matrix.diagonal (fun _ : κ => Complex.I) = Complex.I • (1 : Matrix κ κ ℂ) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [this, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hHV]
    conv_lhs => rw [hspec, h1]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext i j; by_cases hij : i = j <;> simp [hij, dm]
  have hden_ne : ∀ i, dp i ≠ 0 := by
    intro i h0; have := congrArg Complex.im h0; simp [dp] at this
  have hHplus_inv : (H + Complex.I • (1 : Matrix κ κ ℂ))⁻¹ =
      V * Matrix.diagonal (fun i => (dp i)⁻¹) * Vᴴ := by
    rw [hHplus]
    apply Matrix.inv_eq_right_inv
    calc (V * Matrix.diagonal dp * Vᴴ) * (V * Matrix.diagonal (fun i => (dp i)⁻¹) * Vᴴ)
        = V * (Matrix.diagonal dp * (Vᴴ * V) * Matrix.diagonal (fun i => (dp i)⁻¹)) * Vᴴ := by
          simp only [Matrix.mul_assoc]
      _ = V * Matrix.diagonal (fun i => dp i * (dp i)⁻¹) * Vᴴ := by
          rw [hVH, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
      _ = V * Matrix.diagonal (fun _ => (1 : ℂ)) * Vᴴ := by
          congr 2; ext i j; by_cases hij : i = j
          · subst hij; simp [mul_inv_cancel₀ (hden_ne i)]
          · simp [hij]
      _ = 1 := by rw [Matrix.diagonal_one, Matrix.mul_one, hHV]
  have hUdiag : U = V * Matrix.diagonal (fun i => dm i / dp i) * Vᴴ := by
    rw [hUeq]
    change (H - Complex.I • 1) * (H + Complex.I • 1)⁻¹ = _
    rw [hHminus, hHplus_inv]
    calc (V * Matrix.diagonal dm * Vᴴ) * (V * Matrix.diagonal (fun i => (dp i)⁻¹) * Vᴴ)
        = V * (Matrix.diagonal dm * (Vᴴ * V) * Matrix.diagonal (fun i => (dp i)⁻¹)) * Vᴴ := by
          simp only [Matrix.mul_assoc]
      _ = V * Matrix.diagonal (fun i => dm i / dp i) * Vᴴ := by
          rw [hVH, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          simp only [div_eq_mul_inv]
  have hdetVV : V.det * Vᴴ.det = 1 := by rw [← Matrix.det_mul, hHV, Matrix.det_one]
  conv_rhs => rw [hUdiag]
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  calc ∏ i : κ, ((hH.eigenvalues i : ℂ) - Complex.I) / ((hH.eigenvalues i : ℂ) + Complex.I)
      = (V.det * Vᴴ.det) * ∏ i : κ, dm i / dp i := by rw [hdetVV, one_mul]
    _ = V.det * (∏ i : κ, dm i / dp i) * Vᴴ.det := by ring

/-- Unitary conjugation invariance of `angleSum`. -/
theorem angleSum_conj_unitary {κ : Type*} [Fintype κ] [DecidableEq κ]
    {V U : Matrix κ κ ℂ} (hV : V ∈ Matrix.unitaryGroup κ ℂ) (hunit : IsUnit (1 - U).det) :
    angleSum (V * U * Vᴴ) = angleSum U := by
  have hVH : Vᴴ * V = 1 := hV.1
  have hHV : V * Vᴴ = 1 := hV.2
  have h1sub : 1 - V * U * Vᴴ = V * (1 - U) * Vᴴ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hHV]
  have h1add : 1 + V * U * Vᴴ = V * (1 + U) * Vᴴ := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hHV]
  have h1sub_inv : (1 - V * U * Vᴴ)⁻¹ = V * (1 - U)⁻¹ * Vᴴ := by
    rw [h1sub]
    apply Matrix.inv_eq_right_inv
    calc (V * (1 - U) * Vᴴ) * (V * (1 - U)⁻¹ * Vᴴ)
        = V * ((1 - U) * (Vᴴ * V) * (1 - U)⁻¹) * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = V * ((1 - U) * (1 - U)⁻¹) * Vᴴ := by rw [hVH, Matrix.mul_one]
      _ = 1 := by rw [Matrix.mul_nonsing_inv _ hunit, Matrix.mul_one, hHV]
  have hC : unitaryCayley (V * U * Vᴴ) = V * unitaryCayley U * Vᴴ := by
    unfold unitaryCayley
    rw [h1add, h1sub_inv, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    calc (V * (1 + U) * Vᴴ) * (V * (1 - U)⁻¹ * Vᴴ)
        = V * ((1 + U) * (Vᴴ * V) * (1 - U)⁻¹) * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = V * ((1 + U) * (1 - U)⁻¹) * Vᴴ := by rw [hVH, Matrix.mul_one]
  set H := unitaryCayley U
  dsimp only [angleSum]
  rw [hC]
  have hint :
      ∫ s in (0 : ℝ)..1,
        (Matrix.trace ((V * H * Vᴴ) *
          (1 + ((s ^ 2 : ℝ) : ℂ) • ((V * H * Vᴴ) * (V * H * Vᴴ)))⁻¹)).re =
      ∫ s in (0 : ℝ)..1,
        (Matrix.trace (H * (1 + ((s ^ 2 : ℝ) : ℂ) • (H * H))⁻¹)).re := by
    refine intervalIntegral.integral_congr fun s _ => ?_
    have hHH : (V * H * Vᴴ) * (V * H * Vᴴ) = V * (H * H) * Vᴴ := by
      calc (V * H * Vᴴ) * (V * H * Vᴴ)
          = V * (H * (Vᴴ * V) * H) * Vᴴ := by simp only [Matrix.mul_assoc]
        _ = V * (H * H) * Vᴴ := by rw [hVH, Matrix.mul_one]
    have hQ : 1 + ((s ^ 2 : ℝ) : ℂ) • ((V * H * Vᴴ) * (V * H * Vᴴ)) =
        V * (1 + ((s ^ 2 : ℝ) : ℂ) • (H * H)) * Vᴴ := by
      rw [hHH, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hHV, Matrix.mul_smul, Matrix.smul_mul]
    have hQinv : (1 + ((s ^ 2 : ℝ) : ℂ) • ((V * H * Vᴴ) * (V * H * Vᴴ)))⁻¹ =
        V * (1 + ((s ^ 2 : ℝ) : ℂ) • (H * H))⁻¹ * Vᴴ := by
      rw [hQ]
      by_cases hq : IsUnit (1 + ((s ^ 2 : ℝ) : ℂ) • (H * H)).det
      · apply Matrix.inv_eq_right_inv
        calc (V * (1 + ((s ^ 2 : ℝ) : ℂ) • (H * H)) * Vᴴ) *
              (V * (1 + ((s ^ 2 : ℝ) : ℂ) • (H * H))⁻¹ * Vᴴ)
            = V * ((1 + ((s ^ 2 : ℝ) : ℂ) • (H * H)) * (Vᴴ * V) *
                (1 + ((s ^ 2 : ℝ) : ℂ) • (H * H))⁻¹) * Vᴴ := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hVH, Matrix.mul_one, Matrix.mul_nonsing_inv _ hq, Matrix.mul_one, hHV]
      · have hq' : ¬ IsUnit (V * (1 + ((s ^ 2 : ℝ) : ℂ) • (H * H)) * Vᴴ).det := by
          intro hu
          apply hq
          have hdetVV : V.det * Vᴴ.det = 1 := by rw [← Matrix.det_mul, hHV, Matrix.det_one]
          rw [Matrix.det_mul, Matrix.det_mul] at hu
          have heq : V.det * (1 + ((s ^ 2 : ℝ) : ℂ) • (H * H)).det * Vᴴ.det =
              (1 + ((s ^ 2 : ℝ) : ℂ) • (H * H)).det := by
            calc V.det * (1 + ((s ^ 2 : ℝ) : ℂ) • (H * H)).det * Vᴴ.det
                = (V.det * Vᴴ.det) * (1 + ((s ^ 2 : ℝ) : ℂ) • (H * H)).det := by ring
              _ = (1 + ((s ^ 2 : ℝ) : ℂ) • (H * H)).det := by rw [hdetVV, one_mul]
          rwa [heq] at hu
        rw [Matrix.nonsing_inv_apply_not_isUnit _ hq, Matrix.nonsing_inv_apply_not_isUnit _ hq',
          Matrix.mul_zero, Matrix.zero_mul]
    rw [hQinv]
    have hprod : (V * H * Vᴴ) * (V * (1 + ((s ^ 2 : ℝ) : ℂ) • (H * H))⁻¹ * Vᴴ) =
        V * (H * (1 + ((s ^ 2 : ℝ) : ℂ) • (H * H))⁻¹) * Vᴴ := by
      calc (V * H * Vᴴ) * (V * (1 + ((s ^ 2 : ℝ) : ℂ) • (H * H))⁻¹ * Vᴴ)
          = V * (H * (Vᴴ * V) * (1 + ((s ^ 2 : ℝ) : ℂ) • (H * H))⁻¹) * Vᴴ := by
            simp only [Matrix.mul_assoc]
        _ = V * (H * (1 + ((s ^ 2 : ℝ) : ℂ) • (H * H))⁻¹) * Vᴴ := by rw [hVH, Matrix.mul_one]
    rw [hprod, Matrix.trace_mul_cycle, hVH, Matrix.one_mul]
  rw [hint]

/-- Continuity of `angleSum` on any family of unitaries avoiding eigenvalue `1`. -/
theorem continuousOn_angleSum {X : Type*} [TopologicalSpace X] {κ : Type*} [Fintype κ] [DecidableEq κ]
    {U : X → Matrix κ κ ℂ} {S : Set X}
    (hUcont : ContinuousOn U S)
    (hUunit : ∀ x ∈ S, U x ∈ Matrix.unitaryGroup κ ℂ)
    (hUinv : ∀ x ∈ S, IsUnit (1 - U x).det) :
    ContinuousOn (fun x => angleSum (U x)) S := by
  have hHcont : ContinuousOn (fun x => unitaryCayley (U x)) S := by
    unfold unitaryCayley
    have h1add : ContinuousOn (fun x => (1 : Matrix κ κ ℂ) + U x) S :=
      continuousOn_const.add hUcont
    have h1sub : ContinuousOn (fun x => (1 : Matrix κ κ ℂ) - U x) S :=
      continuousOn_const.sub hUcont
    have hinv : ContinuousOn (fun x => (1 - U x)⁻¹) S := fun x hx =>
      ContinuousAt.comp_continuousWithinAt (g := fun M : Matrix κ κ ℂ => M⁻¹)
        (continuousAt_matrix_inv (𝕜 := ℂ) _ (hUinv x hx)) (h1sub x hx)
    exact continuousOn_const.smul (h1add.mul hinv)
  let f : X × ℝ → ℝ := fun p =>
    let H := unitaryCayley (U p.1)
    (Matrix.trace (H * (1 + ((p.2 ^ 2 : ℝ) : ℂ) • (H * H))⁻¹)).re
  have hf_cont : ContinuousOn f (S ×ˢ Set.Icc (0 : ℝ) 1) := by
    have hH1 : ContinuousOn (fun p : X × ℝ => unitaryCayley (U p.1)) (S ×ˢ Set.Icc (0 : ℝ) 1) :=
      hHcont.comp continuousOn_fst fun p hp => hp.1
    have hQ : ContinuousOn (fun p : X × ℝ =>
        1 + ((p.2 ^ 2 : ℝ) : ℂ) • (unitaryCayley (U p.1) * unitaryCayley (U p.1)))
        (S ×ˢ Set.Icc (0 : ℝ) 1) :=
      continuousOn_const.add
        ((Complex.continuous_ofReal.comp ((continuous_pow 2).comp continuous_snd)).continuousOn.smul
          (hH1.mul hH1))
    have hQinv : ContinuousOn (fun p : X × ℝ =>
        (1 + ((p.2 ^ 2 : ℝ) : ℂ) • (unitaryCayley (U p.1) * unitaryCayley (U p.1)))⁻¹)
        (S ×ˢ Set.Icc (0 : ℝ) 1) := fun p hp =>
      ContinuousAt.comp_continuousWithinAt (g := fun M : Matrix κ κ ℂ => M⁻¹)
        (continuousAt_matrix_inv (𝕜 := ℂ) _
          (isUnit_one_add_sq_hermitian (unitaryCayley_isHermitian (hUunit p.1 hp.1) (hUinv p.1 hp.1)) p.2))
        (hQ p hp)
    have hprod := hH1.mul hQinv
    have htr : ContinuousOn (fun p : X × ℝ => Matrix.trace
        (unitaryCayley (U p.1) * (1 + ((p.2 ^ 2 : ℝ) : ℂ) • (unitaryCayley (U p.1) * unitaryCayley (U p.1)))⁻¹))
        (S ×ˢ Set.Icc (0 : ℝ) 1) := by
      simp only [Matrix.trace, Matrix.diag_apply]
      refine continuousOn_finset_sum _ fun i _ => ?_
      exact ((continuous_apply i).comp (continuous_apply (π := fun _ : κ => κ → ℂ) i)).comp_continuousOn hprod
    exact Complex.continuous_re.comp_continuousOn htr
  unfold angleSum
  refine continuousOn_const.add (continuousOn_const.mul ?_)
  intro x₀ hx₀
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  -- For each t ∈ [0, 1], get a product neighborhood where |f(x, s) - f(x₀, t)| < ε / 4
  have hloc : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∃ (V : Set X) (W : Set ℝ), V ∈ 𝓝[S] x₀ ∧ IsOpen W ∧ t ∈ W ∧
        ∀ x ∈ V, ∀ s ∈ W ∩ Set.Icc (0 : ℝ) 1, |f (x, s) - f (x₀, s)| < ε / 2 := by
    intro t ht
    have hc : ContinuousWithinAt f (S ×ˢ Set.Icc (0 : ℝ) 1) (x₀, t) := hf_cont (x₀, t) ⟨hx₀, ht⟩
    rw [ContinuousWithinAt, nhdsWithin_prod_eq, Metric.tendsto_nhds] at hc
    have hball := hc (ε / 4) (by linarith)
    rw [Filter.eventually_iff, Filter.mem_prod_iff] at hball
    obtain ⟨V, hV, W₀, hW₀, hsub⟩ := hball
    rw [mem_nhdsWithin] at hW₀
    obtain ⟨W, hWopen, htW, hWsub⟩ := hW₀
    refine ⟨V ∩ S, W, Filter.inter_mem hV self_mem_nhdsWithin, hWopen, htW, ?_⟩
    intro x hx s hs
    have hxs : |f (x, s) - f (x₀, t)| < ε / 4 := by
      have := hsub (Set.mk_mem_prod hx.1 (hWsub ⟨hs.1, hs.2⟩))
      simpa only [Set.mem_setOf_eq, Real.dist_eq] using this
    have hx0s : |f (x₀, s) - f (x₀, t)| < ε / 4 := by
      have hx₀V : x₀ ∈ V := mem_of_mem_nhdsWithin hx₀ hV
      have := hsub (Set.mk_mem_prod hx₀V (hWsub ⟨hs.1, hs.2⟩))
      simpa only [Set.mem_setOf_eq, Real.dist_eq] using this
    calc |f (x, s) - f (x₀, s)|
        = |(f (x, s) - f (x₀, t)) - (f (x₀, s) - f (x₀, t))| := by ring_nf
      _ ≤ |f (x, s) - f (x₀, t)| + |f (x₀, s) - f (x₀, t)| := abs_sub _ _
      _ < ε / 4 + ε / 4 := add_lt_add hxs hx0s
      _ = ε / 2 := by ring
  choose V W hV hWopen htW hbound using fun t : Set.Icc (0 : ℝ) 1 => hloc t.val t.property
  have hcov : Set.Icc (0 : ℝ) 1 ⊆ ⋃ t : Set.Icc (0 : ℝ) 1, W t := fun s hs =>
    Set.mem_iUnion.mpr ⟨⟨s, hs⟩, htW ⟨s, hs⟩⟩
  obtain ⟨F, hFcov⟩ := isCompact_Icc.elim_finite_subcover (fun t : Set.Icc (0 : ℝ) 1 => W t) hWopen hcov
  have hVinter : (⋂ t ∈ F, V t) ∩ S ∈ 𝓝[S] x₀ :=
    Filter.inter_mem ((Filter.biInter_finset_mem F).mpr fun t _ => hV t) self_mem_nhdsWithin
  refine Filter.mem_of_superset hVinter fun x hx => ?_
  have hx_int : ∀ s ∈ Set.Icc (0 : ℝ) 1, |f (x, s) - f (x₀, s)| ≤ ε / 2 := by
    intro s hs
    obtain ⟨t, htF, hsWt⟩ := Set.mem_iUnion₂.mp (hFcov hs)
    exact (hbound t x (Set.mem_iInter₂.mp hx.1 t htF) s ⟨hsWt, hs⟩).le
  have hint1 : IntervalIntegrable (fun s => f (x, s)) MeasureTheory.volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    exact hf_cont.comp (continuousOn_const.prod continuousOn_id) fun s hs => ⟨hx.2, hs⟩
  have hint2 : IntervalIntegrable (fun s => f (x₀, s)) MeasureTheory.volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    exact hf_cont.comp (continuousOn_const.prod continuousOn_id) fun s hs => ⟨hx₀, hs⟩
  rw [Set.mem_setOf_eq, Real.dist_eq, ← intervalIntegral.integral_sub hint1 hint2]
  have hle : ‖∫ s in (0 : ℝ)..1, (f (x, s) - f (x₀, s))‖ ≤ (ε / 2) * |1 - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
    rw [Set.uIoc_of_le zero_le_one] at hs
    simpa only [Real.norm_eq_abs] using hx_int s ⟨hs.1.le, hs.2⟩
  simp only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hle
  linarith

/-- Diagonal evaluation of `angleSum` for `U = diag (exp (i φ_j))` with `φ_j ∈ (0, 2π)`. -/
theorem angleSum_diagonal_exp {κ : Type*} [Fintype κ] [DecidableEq κ] (φ : κ → ℝ)
    (hφ : ∀ i, 0 < φ i ∧ φ i < 2 * Real.pi) :
    angleSum (Matrix.diagonal (fun i => Complex.exp ((φ i : ℂ) * Complex.I))) = ∑ i : κ, φ i := by
  let U := Matrix.diagonal (fun i => Complex.exp ((φ i : ℂ) * Complex.I))
  have h1sub_ne : ∀ i, (1 - Complex.exp ((φ i : ℂ) * Complex.I)) ≠ 0 := by
    intro i h0
    have hexp1 : Complex.exp ((φ i : ℂ) * Complex.I) = 1 := (sub_eq_zero.mp h0).symm
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp1
    have him := congrArg Complex.im hm
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.intCast_re, Complex.intCast_im, Complex.ofReal_mul, Complex.ofReal_ofNat,
      mul_one, mul_zero, add_zero, zero_mul] at him
    have h2pi_re : ((2 : ℂ) * (Real.pi : ℂ)).re = 2 * Real.pi := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [h2pi_re] at him
    have hlt := (hφ i).1
    have hgt := (hφ i).2
    have hm_pos : (0 : ℤ) < m := by
      have : (0 : ℝ) < (m : ℝ) := by nlinarith [Real.pi_pos]
      exact_mod_cast this
    have hm_lt : m < (1 : ℤ) := by
      have : (m : ℝ) < (1 : ℝ) := by nlinarith [Real.pi_pos]
      exact_mod_cast this
    omega
  have hcot : ∀ i, Complex.I * ((1 + Complex.exp ((φ i : ℂ) * Complex.I)) *
      (1 - Complex.exp ((φ i : ℂ) * Complex.I))⁻¹) =
      ((-(Real.cos (φ i / 2) / Real.sin (φ i / 2)) : ℝ) : ℂ) := by
    intro i
    set t := φ i / 2
    have hhalf0 : 0 < t := by dsimp only [t]; linarith [(hφ i).1]
    have hhalfpi : t < Real.pi := by dsimp only [t]; linarith [(hφ i).2]
    have hsin_ne : Complex.sin (t : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_sin]
      exact Complex.ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi hhalf0 hhalfpi).ne'
    have hne := h1sub_ne i
    rw [← div_eq_mul_inv, mul_div_assoc', div_eq_iff hne]
    have hexp_eq : Complex.exp ((φ i : ℂ) * Complex.I) =
        Complex.exp ((t : ℂ) * Complex.I) * Complex.exp ((t : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1; dsimp only [t]; push_cast; ring
    have hrhs : ((-(Real.cos t / Real.sin t) : ℝ) : ℂ) =
        -(Complex.cos (t : ℂ) / Complex.sin (t : ℂ)) := by
      rw [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_cos, Complex.ofReal_sin]
    rw [hexp_eq, Complex.exp_mul_I, hrhs]
    have hsc : Complex.sin (t : ℂ) ^ 2 + Complex.cos (t : ℂ) ^ 2 = 1 :=
      Complex.sin_sq_add_cos_sq _
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    have h1 : Complex.I * Complex.sin (t : ℂ) *
        (1 + (Complex.cos (t : ℂ) + Complex.sin (t : ℂ) * Complex.I) *
          (Complex.cos (t : ℂ) + Complex.sin (t : ℂ) * Complex.I)) =
        -Complex.cos (t : ℂ) *
        (1 - (Complex.cos (t : ℂ) + Complex.sin (t : ℂ) * Complex.I) *
          (Complex.cos (t : ℂ) + Complex.sin (t : ℂ) * Complex.I)) := by
      linear_combination
        (Complex.I * Complex.sin (t : ℂ) ^ 3 + Complex.cos (t : ℂ) * Complex.sin (t : ℂ) ^ 2) * hI +
        (-Complex.I * Complex.sin (t : ℂ) - Complex.cos (t : ℂ)) * hsc
    have h2 := congrArg (· / Complex.sin (t : ℂ)) h1
    dsimp only at h2
    rw [mul_div_right_comm, mul_div_cancel_right₀ _ hsin_ne,
      mul_div_right_comm, neg_div] at h2
    exact h2
  let μ : κ → ℝ := fun i => -(Real.cos (φ i / 2) / Real.sin (φ i / 2))
  have hC : unitaryCayley U = Matrix.diagonal (fun i => (μ i : ℂ)) := by
    unfold unitaryCayley
    have h1sub : 1 - U = Matrix.diagonal (fun i => 1 - Complex.exp ((φ i : ℂ) * Complex.I)) := by
      ext i j; by_cases hij : i = j <;> simp [U, hij]
    have h1add : 1 + U = Matrix.diagonal (fun i => 1 + Complex.exp ((φ i : ℂ) * Complex.I)) := by
      ext i j; by_cases hij : i = j <;> simp [U, hij]
    have hinv : (1 - U)⁻¹ = Matrix.diagonal (fun i => (1 - Complex.exp ((φ i : ℂ) * Complex.I))⁻¹) := by
      rw [h1sub]
      apply Matrix.inv_eq_right_inv
      rw [Matrix.diagonal_mul_diagonal]
      ext i j; by_cases hij : i = j
      · subst hij; simp [mul_inv_cancel₀ (h1sub_ne i)]
      · simp [hij]
    rw [h1add, hinv, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [μ, hcot i]
    · simp [hij]
  have harctan : ∀ i, Real.pi + 2 * Real.arctan (μ i) = φ i := by
    intro i
    have h1 : μ i = Real.tan ((φ i - Real.pi) / 2) := by
      have heq : (φ i - Real.pi) / 2 = φ i / 2 - Real.pi / 2 := by ring
      rw [heq, Real.tan_eq_sin_div_cos, Real.sin_sub_pi_div_two, Real.cos_sub_pi_div_two]
      simp [μ, neg_div]
    have hlo : -(Real.pi / 2) < (φ i - Real.pi) / 2 := by linarith [(hφ i).1]
    have hhi : (φ i - Real.pi) / 2 < Real.pi / 2 := by linarith [(hφ i).2]
    rw [h1, Real.arctan_tan hlo hhi]
    ring
  unfold angleSum
  rw [hC]
  have htr : ∀ s : ℝ,
      (Matrix.trace (Matrix.diagonal (fun i => (μ i : ℂ)) *
        (1 + ((s ^ 2 : ℝ) : ℂ) • (Matrix.diagonal (fun i => (μ i : ℂ)) *
          Matrix.diagonal (fun i => (μ i : ℂ))))⁻¹)).re =
      ∑ i : κ, μ i / (1 + s ^ 2 * (μ i) ^ 2) := by
    intro s
    have hq_ne : ∀ i, (1 + ((s ^ 2 : ℝ) : ℂ) * ((μ i : ℂ) * (μ i : ℂ))) ≠ 0 := by
      intro i h0
      have hre := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re] at hre
      nlinarith [sq_nonneg (s * μ i)]
    have hQ : 1 + ((s ^ 2 : ℝ) : ℂ) • (Matrix.diagonal (fun i => (μ i : ℂ)) *
        Matrix.diagonal (fun i => (μ i : ℂ))) =
        Matrix.diagonal (fun i => 1 + ((s ^ 2 : ℝ) : ℂ) * ((μ i : ℂ) * (μ i : ℂ))) := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j; by_cases hij : i = j <;> simp [hij]
    have hQinv : (1 + ((s ^ 2 : ℝ) : ℂ) • (Matrix.diagonal (fun i => (μ i : ℂ)) *
        Matrix.diagonal (fun i => (μ i : ℂ))))⁻¹ =
        Matrix.diagonal (fun i => (1 + ((s ^ 2 : ℝ) : ℂ) * ((μ i : ℂ) * (μ i : ℂ)))⁻¹) := by
      rw [hQ]
      apply Matrix.inv_eq_right_inv
      rw [Matrix.diagonal_mul_diagonal]
      ext i j; by_cases hij : i = j
      · subst hij; simp [mul_inv_cancel₀ (by simpa only [Complex.ofReal_pow] using hq_ne i)]
      · simp [hij]
    rw [hQinv, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hreal : (μ i : ℂ) * (1 + ((s ^ 2 : ℝ) : ℂ) * ((μ i : ℂ) * (μ i : ℂ)))⁻¹ =
        ((μ i / (1 + s ^ 2 * (μ i) ^ 2) : ℝ) : ℂ) := by
      simp only [Complex.ofReal_div, Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_one,
        Complex.ofReal_mul, Complex.ofReal_pow, div_eq_mul_inv, sq]
    rw [hreal, Complex.ofReal_re]
  simp_rw [htr]
  rw [intervalIntegral.integral_finset_sum]
  · simp_rw [integral_div_one_add_sq_mul]
    calc (Fintype.card κ : ℝ) * Real.pi + 2 * ∑ i : κ, Real.arctan (μ i)
        = ∑ i : κ, (Real.pi + 2 * Real.arctan (μ i)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            Finset.mul_sum]
      _ = ∑ i : κ, φ i := Finset.sum_congr rfl fun i _ => harctan i
  · intro i _
    refine Continuous.intervalIntegrable ?_ 0 1
    refine continuous_const.div (continuous_const.add ((continuous_pow 2).mul continuous_const)) fun s => ?_
    nlinarith [sq_nonneg (s * μ i)]

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.CZLinear
end
