import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckCylReg.BootstrapLow

/-!
# Higher-Order Elliptic Bootstrap (`H³ + C¹ → H⁴ + C² → H^k + C^{k-2}` for all `k ≥ 4`)

With `ε = ε3` fixed permanently by `bootstrap_H3_and_C1`:
1. `pdeRhs_R0_and_J_bound`: for any `k ≥ 3`, given `‖ξ p‖ < r₀`, `‖ξ p‖ ≤ 1`, and
   `derivSum ξ j p ≤ B` for `1 ≤ j ≤ k - 2`, both `pderiv a b R0 p` and the `J`-commutator
   are bounded pointwise linearly by `C * ∑_{j ≤ k} derivSum ξ j p`.
2. `pdeRhs_ord3_bound`: for `a + b = 3`, `‖pdeRhs S ξ a b p‖ ≤ K4 * (∑_{j ≤ 3} derivSum ξ j p + (derivSum ξ 2 p)^2)`.
3. `pdeRhs_linear_bound`: for `a + b = k ≥ 4`, `‖pdeRhs S ξ a b p‖ ≤ K * ∑_{j ≤ k} derivSum ξ j p`.
4. `bootstrap_H4_and_C2`: one-shot `H³(1/2) + C¹(3/8) → H⁴(1/4) + C²(3/16)` (no `iter_absorb`).
5. `bootstrap_all_orders`: linear induction on shrinking radii `r_rad n = 1/16 + 1/(8 * 2^n)`
   giving `orderL2Sq ξ j (r_rad n) ≤ C * cylL2Sq ξ` for all `j ≤ n + 4` and
   `derivSum ξ j (t, s) ≤ B` for `1 ≤ j ≤ n + 2` on `|s| ≤ r_rad n`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckCylReg

open MeasureTheory Filter Topology
open ImplicitAtlas.Full
open scoped RealInnerProductSpace

section BootstrapHigh
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-! ### Reusable general-order bounds for `Γ ξ`, `J (Γ ξ)`, and `pdeRhs` -/

private lemma sum_choose_prod_le_pow_four (a b k : ℕ) (hab : a + b ≤ k) :
    ∑ c ∈ Finset.range (a + 1), ∑ d ∈ Finset.range (b + 1),
      ((a.choose c * b.choose d : ℕ) : ℝ) ≤ (4 : ℝ) ^ k := by
  have hprod : ∑ c ∈ Finset.range (a + 1), ∑ d ∈ Finset.range (b + 1),
      ((a.choose c * b.choose d : ℕ) : ℝ) =
      (∑ c ∈ Finset.range (a + 1), (a.choose c : ℝ)) *
      (∑ d ∈ Finset.range (b + 1), (b.choose d : ℝ)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => by push_cast; ring
  rw [hprod,
    show ∑ c ∈ Finset.range (a + 1), (a.choose c : ℝ) = (2 : ℝ) ^ a by exact_mod_cast Nat.sum_range_choose a,
    show ∑ d ∈ Finset.range (b + 1), (b.choose d : ℝ) = (2 : ℝ) ^ b by exact_mod_cast Nat.sum_range_choose b,
    ← pow_add]
  calc (2 : ℝ) ^ (a + b) ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hab
    _ ≤ (4 : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k

private lemma norm_pderiv_Γ_ξ_le (k : ℕ) {J Γ A Q} (S : CylSetup V J Γ A Q) :
    ∃ C > 0, ∀ {ξ : ℝ × ℝ → V}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ →
      ∀ (p : ℝ × ℝ) {a b : ℕ}, a + b ≤ k →
        ‖pderiv a b (fun q => Γ q.1 (ξ q)) p‖ ≤
          C * ∑ j ∈ Finset.range (a + b + 1), derivSum ξ j p := by
  set M_Γ : ℝ := 1 + ∑ j ∈ Finset.range (k + 1), S.MΓ_iter j
  have hMΓ_pos : 0 < M_Γ := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun j _ => S.hMΓ_nn j)
  have hMΓ_le : ∀ j ≤ k, S.MΓ_iter j ≤ M_Γ := fun j hj => by
    have h1 := Finset.single_le_sum (s := Finset.range (k + 1)) (f := fun i => S.MΓ_iter i) (a := j)
      (fun i _ => S.hMΓ_nn i) (Finset.mem_range.mpr (by omega))
    simp only [M_Γ]; linarith only [h1]
  refine ⟨(2 : ℝ) ^ k * M_Γ, by positivity, fun {ξ} hξ p {a b} hab => ?_⟩
  set Tot := ∑ j ∈ Finset.range (a + b + 1), derivSum ξ j p
  have hTot_nn : 0 ≤ Tot := Finset.sum_nonneg fun j _ => derivSum_nonneg ξ j p
  have hb := norm_pderiv_clm_fst_le (contDiff_top_to_infty S.hΓcd) S.hMΓ_nn S.hMΓ hξ a b p
  calc ‖pderiv a b (fun q => Γ q.1 (ξ q)) p‖
      ≤ ∑ j ∈ Finset.range (a + 1), ((a.choose j : ℕ) : ℝ) * S.MΓ_iter j * ‖pderiv (a - j) b ξ p‖ := hb
    _ ≤ ∑ j ∈ Finset.range (a + 1), ((a.choose j : ℕ) : ℝ) * (M_Γ * Tot) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj' : j ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have h1 : S.MΓ_iter j ≤ M_Γ := hMΓ_le j (by omega)
        have h2 : ‖pderiv (a - j) b ξ p‖ ≤ Tot :=
          (norm_pderiv_le_derivSum ξ (a := a - j) (b := b) p).trans
            (Finset.single_le_sum (f := fun i => derivSum ξ i p)
              (fun i _ => derivSum_nonneg ξ i p) (Finset.mem_range.mpr (by omega)))
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (norm_nonneg _) hMΓ_pos.le) (Nat.cast_nonneg _)
    _ = (∑ j ∈ Finset.range (a + 1), ((a.choose j : ℕ) : ℝ)) * (M_Γ * Tot) := (Finset.sum_mul _ _ _).symm
    _ = (2 : ℝ) ^ a * (M_Γ * Tot) := by
        rw [show ∑ j ∈ Finset.range (a + 1), ((a.choose j : ℕ) : ℝ) = (2 : ℝ) ^ a by
          exact_mod_cast Nat.sum_range_choose a]
    _ ≤ (2 : ℝ) ^ k * (M_Γ * Tot) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (mul_nonneg hMΓ_pos.le hTot_nn)
    _ = ((2 : ℝ) ^ k * M_Γ) * Tot := by ring

private lemma norm_pderiv_J_Γ_ξ_le (k : ℕ) {J Γ A Q} (S : CylSetup V J Γ A Q) :
    ∃ C > 0, ∀ {ξ : ℝ × ℝ → V}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ →
      ∀ (p : ℝ × ℝ) {a b : ℕ}, a + b ≤ k →
        ‖pderiv a b (fun q => J q.1 (Γ q.1 (ξ q))) p‖ ≤
          C * ∑ j ∈ Finset.range (a + b + 1), derivSum ξ j p := by
  obtain ⟨CΓ, hCΓ_pos, hΓ⟩ := norm_pderiv_Γ_ξ_le k S
  set M_J : ℝ := 1 + ∑ j ∈ Finset.range (k + 1), S.MJ_iter j
  have hMJ_pos : 0 < M_J := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun j _ => S.hMJ_nn j)
  have hMJ_le : ∀ j ≤ k, S.MJ_iter j ≤ M_J := fun j hj => by
    have h1 := Finset.single_le_sum (s := Finset.range (k + 1)) (f := fun i => S.MJ_iter i) (a := j)
      (fun i _ => S.hMJ_nn i) (Finset.mem_range.mpr (by omega))
    simp only [M_J]; linarith only [h1]
  refine ⟨(2 : ℝ) ^ k * M_J * CΓ, by positivity, fun {ξ} hξ p {a b} hab => ?_⟩
  set Tot := ∑ j ∈ Finset.range (a + b + 1), derivSum ξ j p
  have hTot_nn : 0 ≤ Tot := Finset.sum_nonneg fun j _ => derivSum_nonneg ξ j p
  have hΓcd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q => Γ q.1 (ξ q)) :=
    ((contDiff_top_to_infty S.hΓcd).comp contDiff_fst).clm_apply hξ
  have hb := norm_pderiv_clm_fst_le (contDiff_top_to_infty S.hJcd) S.hMJ_nn S.hMJ hΓcd a b p
  calc ‖pderiv a b (fun q => J q.1 (Γ q.1 (ξ q))) p‖
      ≤ ∑ j ∈ Finset.range (a + 1), ((a.choose j : ℕ) : ℝ) * S.MJ_iter j *
          ‖pderiv (a - j) b (fun q => Γ q.1 (ξ q)) p‖ := hb
    _ ≤ ∑ j ∈ Finset.range (a + 1), ((a.choose j : ℕ) : ℝ) * (M_J * (CΓ * Tot)) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj' : j ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have h1 : S.MJ_iter j ≤ M_J := hMJ_le j (by omega)
        have hsub : ∑ i ∈ Finset.range ((a - j) + b + 1), derivSum ξ i p ≤ Tot :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
            (fun i _ _ => derivSum_nonneg ξ i p)
        have h2 : ‖pderiv (a - j) b (fun q => Γ q.1 (ξ q)) p‖ ≤ CΓ * Tot :=
          (hΓ hξ p (a := a - j) (b := b) (by omega)).trans (mul_le_mul_of_nonneg_left hsub hCΓ_pos.le)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (norm_nonneg _) hMJ_pos.le) (Nat.cast_nonneg _)
    _ = (∑ j ∈ Finset.range (a + 1), ((a.choose j : ℕ) : ℝ)) * (M_J * (CΓ * Tot)) := (Finset.sum_mul _ _ _).symm
    _ = (2 : ℝ) ^ a * (M_J * (CΓ * Tot)) := by
        rw [show ∑ j ∈ Finset.range (a + 1), ((a.choose j : ℕ) : ℝ) = (2 : ℝ) ^ a by
          exact_mod_cast Nat.sum_range_choose a]
    _ ≤ (2 : ℝ) ^ k * (M_J * (CΓ * Tot)) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
    _ = ((2 : ℝ) ^ k * M_J * CΓ) * Tot := by ring

/-- Unified linear bound on the `R0` term and `J`-commutator of `pdeRhs S ξ a b p` for any `k ≥ 3`. -/
private lemma pdeRhs_R0_and_J_bound (k : ℕ) (hk : 3 ≤ k) {J Γ A Q} (S : CylSetup V J Γ A Q)
    (B : ℝ) (hB : 1 ≤ B) :
    ∃ C > 0, ∀ {ξ : ℝ × ℝ → V}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ →
      ∀ {p : ℝ × ℝ}, ‖ξ p‖ < S.ub.r₀ → ‖ξ p‖ ≤ 1 →
      (∀ j, 1 ≤ j → j ≤ k - 2 → derivSum ξ j p ≤ B) →
      ∀ {a b : ℕ}, a + b = k →
        ‖pderiv a b (fun q => -(J q.1 (Γ q.1 (ξ q)) + S.A₀ (q.1, ξ q) (Γ q.1 (ξ q)) + S.Q₀ (q.1, ξ q))) p‖ +
        ‖∑ c ∈ Finset.range a, ((a.choose (c + 1) : ℕ) : ℝ) •
          (iteratedDeriv (c + 1) J p.1) (pderiv (a - (c + 1)) b (dt ξ) p)‖ ≤
          C * ∑ j ∈ Finset.range (k + 1), derivSum ξ j p := by
  obtain ⟨CΓ, hCΓ_pos, hΓ⟩ := norm_pderiv_Γ_ξ_le k S
  obtain ⟨CJΓ, hCJΓ_pos, hJΓ⟩ := norm_pderiv_J_Γ_ξ_le k S
  set M_J : ℝ := 1 + ∑ j ∈ Finset.range (k + 1), S.MJ_iter j
  set M_A : ℝ := 1 + ∑ j ∈ Finset.range (k + 2), S.ub.MA j
  set M_Q : ℝ := 1 + ∑ j ∈ Finset.range (k + 2), S.ub.MQ j
  have hMJ_pos : 0 < M_J := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun j _ => S.hMJ_nn j)
  have hMA_pos : 0 < M_A := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun j _ => S.ub.MA_nonneg j)
  have hMQ_pos : 0 < M_Q := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun j _ => S.ub.MQ_nonneg j)
  have hMJ_le : ∀ j ≤ k, S.MJ_iter j ≤ M_J := fun j hj => by
    have h1 := Finset.single_le_sum (s := Finset.range (k + 1)) (f := fun i => S.MJ_iter i) (a := j)
      (fun i _ => S.hMJ_nn i) (Finset.mem_range.mpr (by omega))
    simp only [M_J]; linarith only [h1]
  have hMA_le : ∀ j ≤ k + 1, S.ub.MA j ≤ M_A := fun j hj => by
    have h1 := Finset.single_le_sum (s := Finset.range (k + 2)) (f := fun i => S.ub.MA i) (a := j)
      (fun i _ => S.ub.MA_nonneg i) (Finset.mem_range.mpr (by omega))
    simp only [M_A]; linarith only [h1]
  have hMQ_le : ∀ j ≤ k + 1, S.ub.MQ j ≤ M_Q := fun j hj => by
    have h1 := Finset.single_le_sum (s := Finset.range (k + 2)) (f := fun i => S.ub.MQ i) (a := j)
      (fun i _ => S.ub.MQ_nonneg i) (Finset.mem_range.mpr (by omega))
    simp only [M_Q]; linarith only [h1]
  -- Uniform composition constants over all `n ≤ k`
  have hcomp_all : ∀ n ≤ k, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
        (F : ℝ × V → W) (_hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F)
        (M : ℝ) (_hMnn : 0 ≤ M)
        (_hM : ∀ j ≤ n, ∀ t v, ‖v‖ < S.ub.r₀ → ‖iteratedFDeriv ℝ j F (t, v)‖ ≤ M)
        (ξ : ℝ × ℝ → V) (_hξ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ)
        (p : ℝ × ℝ) (_hsmall : ‖ξ p‖ < S.ub.r₀)
        (_hLinf : ∀ j, 1 ≤ j → j ≤ k - 2 → derivSum ξ j p ≤ B)
        (a b : ℕ), a + b = n →
          (n ≤ k - 2 → ‖pderiv a b (fun q => F (q.1, ξ q)) p‖ ≤ C * M) ∧
          ‖pderiv a b (fun q => F (q.1, ξ q)) p‖ ≤
            C * M * (1 + ∑ j ∈ Finset.Icc (k - 1) n, derivSum ξ j p) :=
    fun n hn => pderiv_comp_higher_bound k hk S.ub.r₀ B S.ub.r₀_pos hB n hn
  have hcomp0_all : ∀ n ≤ k, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
        (F : ℝ × V → W) (_hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F)
        (_h0 : ∀ t, F (t, 0) = 0)
        (M : ℝ) (_hMnn : 0 ≤ M)
        (_hM : ∀ j ≤ n + 1, ∀ t v, ‖v‖ < S.ub.r₀ → ‖iteratedFDeriv ℝ j F (t, v)‖ ≤ M)
        (ξ : ℝ × ℝ → V) (_hξ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ)
        (p : ℝ × ℝ) (_hsmall : ‖ξ p‖ < S.ub.r₀)
        (_hLinf : ∀ j, 1 ≤ j → j ≤ k - 2 → derivSum ξ j p ≤ B)
        (a b : ℕ), a + b = n →
          ‖pderiv a b (fun q => F (q.1, ξ q)) p‖ ≤
            C * M * ∑ j ∈ Finset.range (n + 1), derivSum ξ j p :=
    fun n hn => pderiv_comp_higher_zero_bound k hk S.ub.r₀ B S.ub.r₀_pos hB n hn
  choose Cg hCg_nn hCg using hcomp_all
  choose C0 hC0_nn hC0 using hcomp0_all
  set K_comp : ℝ := 1 + ∑ m : Fin (k + 1), (Cg m.1 (Nat.lt_succ_iff.mp m.2) + C0 m.1 (Nat.lt_succ_iff.mp m.2))
  have hKc_pos : 0 < K_comp := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun m _ => add_nonneg (hCg_nn m.1 _) (hC0_nn m.1 _))
  have hCg_le : ∀ m (hm : m ≤ k), Cg m hm ≤ K_comp := fun m hm => by
    have h1 := Finset.single_le_sum (f := fun i : Fin (k + 1) =>
      Cg i.1 (Nat.lt_succ_iff.mp i.2) + C0 i.1 (Nat.lt_succ_iff.mp i.2))
      (fun i _ => add_nonneg (hCg_nn i.1 _) (hC0_nn i.1 _)) (Finset.mem_univ ⟨m, Nat.lt_succ_of_le hm⟩)
    have hnn := hC0_nn m hm
    dsimp only at h1; simp only [K_comp]; linarith only [h1, hnn]
  have hC0_le : ∀ m (hm : m ≤ k), C0 m hm ≤ K_comp := fun m hm => by
    have h1 := Finset.single_le_sum (f := fun i : Fin (k + 1) =>
      Cg i.1 (Nat.lt_succ_iff.mp i.2) + C0 i.1 (Nat.lt_succ_iff.mp i.2))
      (fun i _ => add_nonneg (hCg_nn i.1 _) (hC0_nn i.1 _)) (Finset.mem_univ ⟨m, Nat.lt_succ_of_le hm⟩)
    have hnn := hCg_nn m hm
    dsimp only at h1; simp only [K_comp]; linarith only [h1, hnn]
  set C_tot : ℝ := CJΓ + (4 : ℝ) ^ k * K_comp * M_A * CΓ * (1 + B) + K_comp * M_Q + (2 : ℝ) ^ k * M_J
  have hBnn : 0 ≤ B := by linarith only [hB]
  refine ⟨C_tot, by positivity, fun {ξ} hξ {p} hsmall hle1 hLinf {a b} hab => ?_⟩
  set Tot := ∑ j ∈ Finset.range (k + 1), derivSum ξ j p
  have hTot_nn : 0 ≤ Tot := Finset.sum_nonneg fun j _ => derivSum_nonneg ξ j p
  have hΓcd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q => Γ q.1 (ξ q)) :=
    ((contDiff_top_to_infty S.hΓcd).comp contDiff_fst).clm_apply hξ
  have hJΓcd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q => J q.1 (Γ q.1 (ξ q))) :=
    ((contDiff_top_to_infty S.hJcd).comp contDiff_fst).clm_apply hΓcd
  have hAξcd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q => S.A₀ (q.1, ξ q)) :=
    S.A₀_contDiff.comp (contDiff_fst.prod hξ)
  have hAΓcd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q => S.A₀ (q.1, ξ q) (Γ q.1 (ξ q))) :=
    hAξcd.clm_apply hΓcd
  have hQξcd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q => S.Q₀ (q.1, ξ q)) :=
    S.Q₀_contDiff.comp (contDiff_fst.prod hξ)
  -- 1. `pderiv a b (J (Γ ξ))`
  have hT1 : ‖pderiv a b (fun q => J q.1 (Γ q.1 (ξ q))) p‖ ≤ CJΓ * Tot := by
    have := hJΓ hξ p (a := a) (b := b) (by omega)
    rwa [hab] at this
  -- 2. `pderiv a b (A₀(ξ) (Γ ξ))`
  have hT2 : ‖pderiv a b (fun q => S.A₀ (q.1, ξ q) (Γ q.1 (ξ q))) p‖ ≤
      ((4 : ℝ) ^ k * K_comp * M_A * CΓ * (1 + B)) * Tot := by
    rw [pderiv_clm_apply hAξcd hΓcd a b p]
    have hM_A : ∀ j ≤ k + 1, ∀ t v, ‖v‖ < S.ub.r₀ → ‖iteratedFDeriv ℝ j S.A₀ (t, v)‖ ≤ M_A :=
      fun j hj t v hv => (S.ub.A_iter_le j t v hv).trans (hMA_le j hj)
    have hA0_zero : ∀ t, S.A₀ (t, 0) = 0 := fun t => S.hAQ.2.2.2.2.1 t 0
    calc ‖∑ c ∈ Finset.range (a + 1), ∑ d ∈ Finset.range (b + 1),
          ((a.choose c * b.choose d : ℕ) : ℝ) •
            (pderiv c d (fun q => S.A₀ (q.1, ξ q)) p) (pderiv (a - c) (b - d) (fun q => Γ q.1 (ξ q)) p)‖
        ≤ ∑ c ∈ Finset.range (a + 1), ∑ d ∈ Finset.range (b + 1),
            ((a.choose c * b.choose d : ℕ) : ℝ) * (K_comp * M_A * CΓ * (1 + B) * Tot) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c hc => ?_)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
          have hc' : c ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
          have hd' : d ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
          have hcd_le : c + d ≤ k := by omega
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          by_cases hlow : c + d ≤ k - 2
          · have hA1 := (hCg (c + d) hcd_le (V →L[ℝ] V) S.A₀ S.A₀_contDiff M_A hMA_pos.le
              (fun j hj => hM_A j (by omega)) ξ hξ p hsmall hLinf c d rfl).1 hlow
            have hA2 : ‖pderiv c d (fun q => S.A₀ (q.1, ξ q)) p‖ ≤ K_comp * M_A :=
              hA1.trans (mul_le_mul_of_nonneg_right (hCg_le (c + d) hcd_le) hMA_pos.le)
            have hsub : ∑ j ∈ Finset.range ((a - c) + (b - d) + 1), derivSum ξ j p ≤ Tot :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
                (fun j _ _ => derivSum_nonneg ξ j p)
            have hG : ‖pderiv (a - c) (b - d) (fun q => Γ q.1 (ξ q)) p‖ ≤ CΓ * Tot :=
              (hΓ hξ p (a := a - c) (b := b - d) (by omega)).trans (mul_le_mul_of_nonneg_left hsub hCΓ_pos.le)
            have hprod := (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul hA2 hG (norm_nonneg _) (mul_nonneg hKc_pos.le hMA_pos.le))
            have h1B : 1 ≤ 1 + B := by linarith only [hB]
            calc _ ≤ (K_comp * M_A) * (CΓ * Tot) := hprod
              _ = K_comp * M_A * CΓ * Tot := by ring
              _ ≤ K_comp * M_A * CΓ * (1 + B) * Tot := by
                have := mul_le_mul_of_nonneg_left h1B (by positivity : 0 ≤ K_comp * M_A * CΓ)
                exact (mul_le_mul_of_nonneg_right this hTot_nn).trans_eq' (by ring)
          · -- `c + d ≥ k - 1`, so `(a - c) + (b - d) ≤ 1`
            have hp2_le1 : (a - c) + (b - d) ≤ 1 := by omega
            have hA1 := hC0 (c + d) hcd_le (V →L[ℝ] V) S.A₀ S.A₀_contDiff hA0_zero M_A hMA_pos.le
              (fun j hj => hM_A j (by omega)) ξ hξ p hsmall hLinf c d rfl
            have hsubA : ∑ j ∈ Finset.range (c + d + 1), derivSum ξ j p ≤ Tot :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
                (fun j _ _ => derivSum_nonneg ξ j p)
            have hA2 : ‖pderiv c d (fun q => S.A₀ (q.1, ξ q)) p‖ ≤ K_comp * M_A * Tot :=
              hA1.trans (mul_le_mul (mul_le_mul_of_nonneg_right (hC0_le (c + d) hcd_le) hMA_pos.le)
                hsubA (Finset.sum_nonneg fun j _ => derivSum_nonneg ξ j p) (mul_nonneg hKc_pos.le hMA_pos.le))
            have hsubG : ∑ j ∈ Finset.range ((a - c) + (b - d) + 1), derivSum ξ j p ≤ 1 + B := by
              have h1 : ∑ j ∈ Finset.range ((a - c) + (b - d) + 1), derivSum ξ j p ≤
                  ∑ j ∈ Finset.range 2, derivSum ξ j p :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
                  (fun j _ _ => derivSum_nonneg ξ j p)
              have h2 : ∑ j ∈ Finset.range 2, derivSum ξ j p = derivSum ξ 0 p + derivSum ξ 1 p := by
                rw [Finset.sum_range_succ, Finset.sum_range_one]
              have hD0 : derivSum ξ 0 p = ‖ξ p‖ := by simp [derivSum, pderiv_zero_zero]
              have hD1 : derivSum ξ 1 p ≤ B := hLinf 1 le_rfl (by omega)
              linarith only [h1, h2, hD0, hle1, hD1]
            have hG : ‖pderiv (a - c) (b - d) (fun q => Γ q.1 (ξ q)) p‖ ≤ CΓ * (1 + B) :=
              (hΓ hξ p (a := a - c) (b := b - d) (by omega)).trans (mul_le_mul_of_nonneg_left hsubG hCΓ_pos.le)
            exact ((ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul hA2 hG (norm_nonneg _) (by positivity))).trans_eq (by ring)
      _ = (∑ c ∈ Finset.range (a + 1), ∑ d ∈ Finset.range (b + 1),
            ((a.choose c * b.choose d : ℕ) : ℝ)) * (K_comp * M_A * CΓ * (1 + B) * Tot) := by
          simp only [← Finset.sum_mul]
      _ ≤ (4 : ℝ) ^ k * (K_comp * M_A * CΓ * (1 + B) * Tot) :=
          mul_le_mul_of_nonneg_right (sum_choose_prod_le_pow_four a b k (by omega)) (by positivity)
      _ = ((4 : ℝ) ^ k * K_comp * M_A * CΓ * (1 + B)) * Tot := by ring
  -- 3. `pderiv a b (Q₀(ξ))`
  have hT3 : ‖pderiv a b (fun q => S.Q₀ (q.1, ξ q)) p‖ ≤ (K_comp * M_Q) * Tot := by
    have hM_Q : ∀ j ≤ k + 1, ∀ t v, ‖v‖ < S.ub.r₀ → ‖iteratedFDeriv ℝ j S.Q₀ (t, v)‖ ≤ M_Q :=
      fun j hj t v hv => (S.ub.Q_iter_le j t v hv).trans (hMQ_le j hj)
    have hQ0_zero : ∀ t, S.Q₀ (t, 0) = 0 := fun t => S.hAQ.2.2.2.2.2.1 t 0
    have h1 := hC0 k le_rfl V S.Q₀ S.Q₀_contDiff hQ0_zero M_Q hMQ_pos.le hM_Q ξ hξ p hsmall hLinf a b hab
    exact h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hC0_le k le_rfl) hMQ_pos.le) hTot_nn)
  -- 4. `J` commutator
  have hT4 : ‖∑ c ∈ Finset.range a, ((a.choose (c + 1) : ℕ) : ℝ) •
      (iteratedDeriv (c + 1) J p.1) (pderiv (a - (c + 1)) b (dt ξ) p)‖ ≤ ((2 : ℝ) ^ k * M_J) * Tot := by
    calc _ ≤ ∑ c ∈ Finset.range a, ((a.choose (c + 1) : ℕ) : ℝ) * (M_J * Tot) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c hc => ?_)
          have hc' : c < a := Finset.mem_range.mp hc
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          have hJ1 : ‖iteratedDeriv (c + 1) J p.1‖ ≤ M_J := (S.hMJ (c + 1) p.1).trans (hMJ_le (c + 1) (by omega))
          have hv : ‖pderiv (a - (c + 1)) b (dt ξ) p‖ ≤ Tot := by
            rw [pderiv_dt hξ]
            exact (norm_pderiv_le_derivSum ξ (a := a - (c + 1) + 1) (b := b) p).trans
              (Finset.single_le_sum (f := fun j => derivSum ξ j p)
                (fun j _ => derivSum_nonneg ξ j p) (Finset.mem_range.mpr (by omega)))
          exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hJ1 hv (norm_nonneg _) hMJ_pos.le)
      _ = (∑ c ∈ Finset.range a, ((a.choose (c + 1) : ℕ) : ℝ)) * (M_J * Tot) := (Finset.sum_mul _ _ _).symm
      _ ≤ (2 : ℝ) ^ k * (M_J * Tot) := by
          have hsum_le : ∑ c ∈ Finset.range a, ((a.choose (c + 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ a := by
            have h1 : ∑ c ∈ Finset.range (a + 1), ((a.choose c : ℕ) : ℝ) = (2 : ℝ) ^ a := by
              exact_mod_cast Nat.sum_range_choose a
            rw [Finset.sum_range_succ'] at h1
            linarith only [h1, show (0 : ℝ) ≤ ((a.choose 0 : ℕ) : ℝ) from Nat.cast_nonneg _]
          exact mul_le_mul_of_nonneg_right
            (hsum_le.trans (pow_le_pow_right₀ (by norm_num) (by omega))) (mul_nonneg hMJ_pos.le hTot_nn)
      _ = ((2 : ℝ) ^ k * M_J) * Tot := by ring
  -- Combine `pderiv a b R0` and `hT4`
  have hR0 : ‖pderiv a b (fun q => -(J q.1 (Γ q.1 (ξ q)) + S.A₀ (q.1, ξ q) (Γ q.1 (ξ q)) + S.Q₀ (q.1, ξ q))) p‖ ≤
      (CJΓ + (4 : ℝ) ^ k * K_comp * M_A * CΓ * (1 + B) + K_comp * M_Q) * Tot := by
    have h1 : pderiv a b (fun q => -(J q.1 (Γ q.1 (ξ q)) + S.A₀ (q.1, ξ q) (Γ q.1 (ξ q)) + S.Q₀ (q.1, ξ q))) p =
        -(pderiv a b (fun q => J q.1 (Γ q.1 (ξ q))) p +
          pderiv a b (fun q => S.A₀ (q.1, ξ q) (Γ q.1 (ξ q))) p +
          pderiv a b (fun q => S.Q₀ (q.1, ξ q)) p) := by
      have hneg := congrFun (pderiv_neg ((hJΓcd.add hAΓcd).add hQξcd) a b) p
      have ha1 := congrFun (pderiv_add (hJΓcd.add hAΓcd) hQξcd a b) p
      have ha2 := congrFun (pderiv_add hJΓcd hAΓcd a b) p
      rw [hneg, ha1, ha2]
    rw [h1, norm_neg]
    have ht1 := norm_add_le (pderiv a b (fun q => J q.1 (Γ q.1 (ξ q))) p +
      pderiv a b (fun q => S.A₀ (q.1, ξ q) (Γ q.1 (ξ q))) p) (pderiv a b (fun q => S.Q₀ (q.1, ξ q)) p)
    have ht2 := norm_add_le (pderiv a b (fun q => J q.1 (Γ q.1 (ξ q))) p)
      (pderiv a b (fun q => S.A₀ (q.1, ξ q) (Γ q.1 (ξ q))) p)
    have hrew : CJΓ * Tot + ((4 : ℝ) ^ k * K_comp * M_A * CΓ * (1 + B)) * Tot + (K_comp * M_Q) * Tot =
        (CJΓ + (4 : ℝ) ^ k * K_comp * M_A * CΓ * (1 + B) + K_comp * M_Q) * Tot := by ring
    linarith only [ht1, ht2, hT1, hT2, hT3, hrew]
  have hrew : (CJΓ + (4 : ℝ) ^ k * K_comp * M_A * CΓ * (1 + B) + K_comp * M_Q) * Tot + ((2 : ℝ) ^ k * M_J) * Tot =
      C_tot * Tot := by simp only [C_tot]; ring
  linarith only [hR0, hT4, hrew]

/-- Order-3 pointwise bound on `pdeRhs`: linear in `∑_{j ≤ 3} derivSum ξ j p` plus `(derivSum ξ 2 p)^2`. -/
lemma pdeRhs_ord3_bound {J Γ A Q} (S : CylSetup V J Γ A Q) (B1 : ℝ) (hB1 : 1 ≤ B1) :
    ∃ K4 > 0, ∀ {ξ : ℝ × ℝ → V}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ →
      ∀ {p : ℝ × ℝ}, ‖ξ p‖ < S.ub.r₀ → ‖ξ p‖ ≤ 1 → derivSum ξ 1 p ≤ B1 →
      ∀ {a b : ℕ}, a + b = 3 →
        ‖pdeRhs S ξ a b p‖ ≤
          K4 * ((∑ j ∈ Finset.range 4, derivSum ξ j p) + derivSum ξ 2 p ^ 2) := by
  obtain ⟨C0, hC0_pos, hRJ⟩ := pdeRhs_R0_and_J_bound 3 le_rfl S B1 hB1
  set M_A : ℝ := 1 + ∑ j ∈ Finset.range 5, S.ub.MA j
  have hMA_pos : 0 < M_A := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun j _ => S.ub.MA_nonneg j)
  have hMA_le : ∀ j ≤ 4, S.ub.MA j ≤ M_A := fun j hj => by
    have h1 := Finset.single_le_sum (s := Finset.range 5) (f := fun i => S.ub.MA i) (a := j)
      (fun i _ => S.ub.MA_nonneg i) (Finset.mem_range.mpr (by omega))
    simp only [M_A]; linarith only [h1]
  obtain ⟨Cg1, hCg1_nn, hCg1⟩ := pderiv_comp_higher_bound (V := V) 3 le_rfl S.ub.r₀ B1 S.ub.r₀_pos hB1 1 (by norm_num)
  obtain ⟨Cz2, hCz2_nn, hCz2⟩ := pderiv_comp_higher_zero_bound (V := V) 3 le_rfl S.ub.r₀ B1 S.ub.r₀_pos hB1 2 (by norm_num)
  obtain ⟨Cz3, hCz3_nn, hCz3⟩ := pderiv_comp_higher_zero_bound (V := V) 3 le_rfl S.ub.r₀ B1 S.ub.r₀_pos hB1 3 le_rfl
  set K_A : ℝ := max (Cg1 * M_A) (max (Cz2 * M_A * (1 + B1)) (Cz3 * M_A * B1))
  have hB1nn : 0 ≤ B1 := by linarith only [hB1]
  have hKA_nn : 0 ≤ K_A := le_trans (mul_nonneg hCg1_nn hMA_pos.le) (le_max_left _ _)
  set K4 : ℝ := C0 + 64 * K_A
  refine ⟨K4, by positivity, fun {ξ} hξ {p} hsmall hle1 hD1 {a b} hab => ?_⟩
  set Tot := ∑ j ∈ Finset.range 4, derivSum ξ j p
  have hTot_nn : 0 ≤ Tot := Finset.sum_nonneg fun j _ => derivSum_nonneg ξ j p
  have hLinf : ∀ j, 1 ≤ j → j ≤ 3 - 2 → derivSum ξ j p ≤ B1 := fun j hj1 hj2 => by
    have : j = 1 := by omega
    subst this; exact hD1
  have h1 := hRJ hξ hsmall hle1 hLinf hab
  have hM_A : ∀ j ≤ 4, ∀ t v, ‖v‖ < S.ub.r₀ → ‖iteratedFDeriv ℝ j S.A₀ (t, v)‖ ≤ M_A :=
    fun j hj t v hv => (S.ub.A_iter_le j t v hv).trans (hMA_le j hj)
  have hA0_zero : ∀ t, S.A₀ (t, 0) = 0 := fun t => S.hAQ.2.2.2.2.1 t 0
  have hcommA : ‖∑ c ∈ Finset.range (a + 1), ∑ d ∈ Finset.range (b + 1),
      if c = 0 ∧ d = 0 then (0 : V)
      else ((a.choose c * b.choose d : ℕ) : ℝ) •
        (pderiv c d (fun q => S.A₀ (q.1, ξ q)) p) (pderiv (a - c) (b - d) (dt ξ) p)‖ ≤
      (64 * K_A) * (Tot + derivSum ξ 2 p ^ 2) := by
    calc _ ≤ ∑ c ∈ Finset.range (a + 1), ∑ d ∈ Finset.range (b + 1),
          ((a.choose c * b.choose d : ℕ) : ℝ) * (K_A * (Tot + derivSum ξ 2 p ^ 2)) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c hc => ?_)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
          have hc' : c ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
          have hd' : d ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
          by_cases h00 : c = 0 ∧ d = 0
          · simp only [h00, and_self, ↓reduceIte, norm_zero]
            exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hKA_nn (add_nonneg hTot_nn (sq_nonneg _)))
          · simp only [h00, ↓reduceIte, norm_smul, Real.norm_eq_abs]
            rw [abs_of_nonneg (Nat.cast_nonneg _)]
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            have hcd_pos : 1 ≤ c + d := by omega
            have hcd_le3 : c + d ≤ 3 := by omega
            have hdt_ord : ‖pderiv (a - c) (b - d) (dt ξ) p‖ ≤ derivSum ξ ((a - c) + (b - d) + 1) p := by
              rw [pderiv_dt hξ]
              simpa [Nat.add_right_comm] using norm_pderiv_le_derivSum ξ (a := a - c + 1) (b := b - d) p
            rcases (by omega : c + d = 1 ∨ c + d = 2 ∨ c + d = 3) with hcd1 | hcd2 | hcd3
            · -- `c + d = 1`, `(a-c) + (b-d) + 1 = 3`
              have hA := (hCg1 (V →L[ℝ] V) S.A₀ S.A₀_contDiff M_A hMA_pos.le
                (fun j hj => hM_A j (by omega)) ξ hξ p hsmall hLinf c d hcd1).1 (by norm_num)
              have hv : ‖pderiv (a - c) (b - d) (dt ξ) p‖ ≤ Tot := by
                have h3 : (a - c) + (b - d) + 1 = 3 := by omega
                rw [h3] at hdt_ord
                exact hdt_ord.trans (Finset.single_le_sum (f := fun j => derivSum ξ j p)
                  (fun j _ => derivSum_nonneg ξ j p) (Finset.mem_range.mpr (by norm_num)))
              have hle_K : Cg1 * M_A ≤ K_A := le_max_left _ _
              have hprod := (ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul (hA.trans hle_K) hv (norm_nonneg _) hKA_nn)
              exact hprod.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) hKA_nn)
            · -- `c + d = 2`, `(a-c) + (b-d) + 1 = 2`
              have hA := hCz2 (V →L[ℝ] V) S.A₀ S.A₀_contDiff hA0_zero M_A hMA_pos.le
                (fun j hj => hM_A j (by omega)) ξ hξ p hsmall hLinf c d hcd2
              have hsum2 : ∑ j ∈ Finset.range 3, derivSum ξ j p ≤ (1 + B1) + derivSum ξ 2 p := by
                rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
                have hD0 : derivSum ξ 0 p = ‖ξ p‖ := by simp [derivSum, pderiv_zero_zero]
                linarith only [hD0, hle1, hD1]
              have hA' : ‖pderiv c d (fun q => S.A₀ (q.1, ξ q)) p‖ ≤
                  Cz2 * M_A * ((1 + B1) + derivSum ξ 2 p) :=
                hA.trans (mul_le_mul_of_nonneg_left hsum2 (mul_nonneg hCz2_nn hMA_pos.le))
              have hv : ‖pderiv (a - c) (b - d) (dt ξ) p‖ ≤ derivSum ξ 2 p := by
                have h2 : (a - c) + (b - d) + 1 = 2 := by omega
                rwa [h2] at hdt_ord
              have hD2_le : derivSum ξ 2 p ≤ Tot :=
                Finset.single_le_sum (f := fun j => derivSum ξ j p)
                  (fun j _ => derivSum_nonneg ξ j p) (Finset.mem_range.mpr (by norm_num))
              have hprod := (ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul hA' hv (norm_nonneg _)
                  (mul_nonneg (mul_nonneg hCz2_nn hMA_pos.le)
                    (add_nonneg (by linarith only [hB1]) (derivSum_nonneg ξ 2 p))))
              have halg : Cz2 * M_A * ((1 + B1) + derivSum ξ 2 p) * derivSum ξ 2 p ≤
                  Cz2 * M_A * (1 + B1) * (Tot + derivSum ξ 2 p ^ 2) := by
                have h1B : 1 ≤ 1 + B1 := by linarith only [hB1]
                have hinner : ((1 + B1) + derivSum ξ 2 p) * derivSum ξ 2 p ≤
                    (1 + B1) * (Tot + derivSum ξ 2 p ^ 2) := by
                  have h1 : (1 + B1) * derivSum ξ 2 p ≤ (1 + B1) * Tot :=
                    mul_le_mul_of_nonneg_left hD2_le (by linarith only [hB1])
                  have h2 : derivSum ξ 2 p ^ 2 ≤ (1 + B1) * derivSum ξ 2 p ^ 2 :=
                    le_mul_of_one_le_left (sq_nonneg _) h1B
                  nlinarith only [h1, h2]
                calc Cz2 * M_A * ((1 + B1) + derivSum ξ 2 p) * derivSum ξ 2 p
                    = (Cz2 * M_A) * (((1 + B1) + derivSum ξ 2 p) * derivSum ξ 2 p) := by ring
                  _ ≤ (Cz2 * M_A) * ((1 + B1) * (Tot + derivSum ξ 2 p ^ 2)) :=
                      mul_le_mul_of_nonneg_left hinner (mul_nonneg hCz2_nn hMA_pos.le)
                  _ = Cz2 * M_A * (1 + B1) * (Tot + derivSum ξ 2 p ^ 2) := by ring
              have hle_K : Cz2 * M_A * (1 + B1) ≤ K_A := (le_max_left _ _).trans (le_max_right _ _)
              exact (hprod.trans halg).trans
                (mul_le_mul_of_nonneg_right hle_K (add_nonneg hTot_nn (sq_nonneg _)))
            · -- `c + d = 3`, `(a-c) + (b-d) + 1 = 1`
              have hA := hCz3 (V →L[ℝ] V) S.A₀ S.A₀_contDiff hA0_zero M_A hMA_pos.le
                (fun j hj => hM_A j (by omega)) ξ hξ p hsmall hLinf c d hcd3
              have hv : ‖pderiv (a - c) (b - d) (dt ξ) p‖ ≤ B1 := by
                have h1' : (a - c) + (b - d) + 1 = 1 := by omega
                rw [h1'] at hdt_ord; exact hdt_ord.trans hD1
              have hprod := (ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul hA hv (norm_nonneg _) (by positivity))
              have hle_K : Cz3 * M_A * B1 ≤ K_A := (le_max_right _ _).trans (le_max_right _ _)
              calc _ ≤ (Cz3 * M_A * Tot) * B1 := hprod
                _ = (Cz3 * M_A * B1) * Tot := by ring
                _ ≤ K_A * Tot := mul_le_mul_of_nonneg_right hle_K hTot_nn
                _ ≤ K_A * (Tot + derivSum ξ 2 p ^ 2) :=
                  mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) hKA_nn
      _ = (∑ c ∈ Finset.range (a + 1), ∑ d ∈ Finset.range (b + 1),
            ((a.choose c * b.choose d : ℕ) : ℝ)) * (K_A * (Tot + derivSum ξ 2 p ^ 2)) := by
          simp only [← Finset.sum_mul]
      _ ≤ (4 : ℝ) ^ 3 * (K_A * (Tot + derivSum ξ 2 p ^ 2)) :=
          mul_le_mul_of_nonneg_right (sum_choose_prod_le_pow_four a b 3 (by omega))
            (mul_nonneg hKA_nn (add_nonneg hTot_nn (sq_nonneg _)))
      _ = (64 * K_A) * (Tot + derivSum ξ 2 p ^ 2) := by ring
  unfold pdeRhs
  have t1 := norm_sub_le
    (pderiv a b (fun q => -(J q.1 (Γ q.1 (ξ q)) + S.A₀ (q.1, ξ q) (Γ q.1 (ξ q)) + S.Q₀ (q.1, ξ q))) p -
      ∑ c ∈ Finset.range a, ((a.choose (c + 1) : ℕ) : ℝ) •
        (iteratedDeriv (c + 1) J p.1) (pderiv (a - (c + 1)) b (dt ξ) p))
    (∑ c ∈ Finset.range (a + 1), ∑ d ∈ Finset.range (b + 1),
      if c = 0 ∧ d = 0 then (0 : V)
      else ((a.choose c * b.choose d : ℕ) : ℝ) •
        (pderiv c d (fun q => S.A₀ (q.1, ξ q)) p) (pderiv (a - c) (b - d) (dt ξ) p))
  have t2 := norm_sub_le
    (pderiv a b (fun q => -(J q.1 (Γ q.1 (ξ q)) + S.A₀ (q.1, ξ q) (Γ q.1 (ξ q)) + S.Q₀ (q.1, ξ q))) p)
    (∑ c ∈ Finset.range a, ((a.choose (c + 1) : ℕ) : ℝ) •
      (iteratedDeriv (c + 1) J p.1) (pderiv (a - (c + 1)) b (dt ξ) p))
  have hC0_le : C0 * Tot ≤ C0 * (Tot + derivSum ξ 2 p ^ 2) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) hC0_pos.le
  have hrew : C0 * (Tot + derivSum ξ 2 p ^ 2) + (64 * K_A) * (Tot + derivSum ξ 2 p ^ 2) =
      K4 * (Tot + derivSum ξ 2 p ^ 2) := by simp only [K4]; ring
  linarith only [t1, t2, h1, hcommA, hC0_le, hrew]

/-- General order `k ≥ 4` purely linear pointwise bound on `pdeRhs S ξ a b p`. -/
lemma pdeRhs_linear_bound (k : ℕ) (hk : 4 ≤ k) {J Γ A Q} (S : CylSetup V J Γ A Q)
    (B : ℝ) (hB : 1 ≤ B) :
    ∃ K > 0, ∀ {ξ : ℝ × ℝ → V}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ →
      ∀ {p : ℝ × ℝ}, ‖ξ p‖ < S.ub.r₀ → ‖ξ p‖ ≤ 1 →
      (∀ j, 1 ≤ j → j ≤ k - 2 → derivSum ξ j p ≤ B) →
      ∀ {a b : ℕ}, a + b = k →
        ‖pdeRhs S ξ a b p‖ ≤ K * ∑ j ∈ Finset.range (k + 1), derivSum ξ j p := by
  have hk3 : 3 ≤ k := by omega
  obtain ⟨C0, hC0_pos, hRJ⟩ := pdeRhs_R0_and_J_bound k hk3 S B hB
  set M_A : ℝ := 1 + ∑ j ∈ Finset.range (k + 2), S.ub.MA j
  have hMA_pos : 0 < M_A := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun j _ => S.ub.MA_nonneg j)
  have hMA_le : ∀ j ≤ k + 1, S.ub.MA j ≤ M_A := fun j hj => by
    have h1 := Finset.single_le_sum (s := Finset.range (k + 2)) (f := fun i => S.ub.MA i) (a := j)
      (fun i _ => S.ub.MA_nonneg i) (Finset.mem_range.mpr (by omega))
    simp only [M_A]; linarith only [h1]
  have hcomp_all : ∀ n ≤ k, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
        (F : ℝ × V → W) (_hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F)
        (M : ℝ) (_hMnn : 0 ≤ M)
        (_hM : ∀ j ≤ n, ∀ t v, ‖v‖ < S.ub.r₀ → ‖iteratedFDeriv ℝ j F (t, v)‖ ≤ M)
        (ξ : ℝ × ℝ → V) (_hξ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ)
        (p : ℝ × ℝ) (_hsmall : ‖ξ p‖ < S.ub.r₀)
        (_hLinf : ∀ j, 1 ≤ j → j ≤ k - 2 → derivSum ξ j p ≤ B)
        (a b : ℕ), a + b = n →
          (n ≤ k - 2 → ‖pderiv a b (fun q => F (q.1, ξ q)) p‖ ≤ C * M) ∧
          ‖pderiv a b (fun q => F (q.1, ξ q)) p‖ ≤
            C * M * (1 + ∑ j ∈ Finset.Icc (k - 1) n, derivSum ξ j p) :=
    fun n hn => pderiv_comp_higher_bound k hk3 S.ub.r₀ B S.ub.r₀_pos hB n hn
  have hcomp0_all : ∀ n ≤ k, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
        (F : ℝ × V → W) (_hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F)
        (_h0 : ∀ t, F (t, 0) = 0)
        (M : ℝ) (_hMnn : 0 ≤ M)
        (_hM : ∀ j ≤ n + 1, ∀ t v, ‖v‖ < S.ub.r₀ → ‖iteratedFDeriv ℝ j F (t, v)‖ ≤ M)
        (ξ : ℝ × ℝ → V) (_hξ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ)
        (p : ℝ × ℝ) (_hsmall : ‖ξ p‖ < S.ub.r₀)
        (_hLinf : ∀ j, 1 ≤ j → j ≤ k - 2 → derivSum ξ j p ≤ B)
        (a b : ℕ), a + b = n →
          ‖pderiv a b (fun q => F (q.1, ξ q)) p‖ ≤
            C * M * ∑ j ∈ Finset.range (n + 1), derivSum ξ j p :=
    fun n hn => pderiv_comp_higher_zero_bound k hk3 S.ub.r₀ B S.ub.r₀_pos hB n hn
  choose Cg hCg_nn hCg using hcomp_all
  choose Cz hCz_nn hCz using hcomp0_all
  set K_comp : ℝ := 1 + ∑ m : Fin (k + 1), (Cg m.1 (Nat.lt_succ_iff.mp m.2) + Cz m.1 (Nat.lt_succ_iff.mp m.2))
  have hKc_pos : 0 < K_comp := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun m _ => add_nonneg (hCg_nn m.1 _) (hCz_nn m.1 _))
  have hCg_le : ∀ m (hm : m ≤ k), Cg m hm ≤ K_comp := fun m hm => by
    have h1 := Finset.single_le_sum (f := fun i : Fin (k + 1) =>
      Cg i.1 (Nat.lt_succ_iff.mp i.2) + Cz i.1 (Nat.lt_succ_iff.mp i.2))
      (fun i _ => add_nonneg (hCg_nn i.1 _) (hCz_nn i.1 _)) (Finset.mem_univ ⟨m, Nat.lt_succ_of_le hm⟩)
    have hnn := hCz_nn m hm
    dsimp only at h1; simp only [K_comp]; linarith only [h1, hnn]
  have hCz_le : ∀ m (hm : m ≤ k), Cz m hm ≤ K_comp := fun m hm => by
    have h1 := Finset.single_le_sum (f := fun i : Fin (k + 1) =>
      Cg i.1 (Nat.lt_succ_iff.mp i.2) + Cz i.1 (Nat.lt_succ_iff.mp i.2))
      (fun i _ => add_nonneg (hCg_nn i.1 _) (hCz_nn i.1 _)) (Finset.mem_univ ⟨m, Nat.lt_succ_of_le hm⟩)
    have hnn := hCg_nn m hm
    dsimp only at h1; simp only [K_comp]; linarith only [h1, hnn]
  have hBnn : 0 ≤ B := by linarith only [hB]
  set K : ℝ := C0 + (4 : ℝ) ^ k * K_comp * M_A * B
  refine ⟨K, by positivity, fun {ξ} hξ {p} hsmall hle1 hLinf {a b} hab => ?_⟩
  set Tot := ∑ j ∈ Finset.range (k + 1), derivSum ξ j p
  have hTot_nn : 0 ≤ Tot := Finset.sum_nonneg fun j _ => derivSum_nonneg ξ j p
  have h1 := hRJ hξ hsmall hle1 hLinf hab
  have hM_A : ∀ j ≤ k + 1, ∀ t v, ‖v‖ < S.ub.r₀ → ‖iteratedFDeriv ℝ j S.A₀ (t, v)‖ ≤ M_A :=
    fun j hj t v hv => (S.ub.A_iter_le j t v hv).trans (hMA_le j hj)
  have hA0_zero : ∀ t, S.A₀ (t, 0) = 0 := fun t => S.hAQ.2.2.2.2.1 t 0
  have hcommA : ‖∑ c ∈ Finset.range (a + 1), ∑ d ∈ Finset.range (b + 1),
      if c = 0 ∧ d = 0 then (0 : V)
      else ((a.choose c * b.choose d : ℕ) : ℝ) •
        (pderiv c d (fun q => S.A₀ (q.1, ξ q)) p) (pderiv (a - c) (b - d) (dt ξ) p)‖ ≤
      ((4 : ℝ) ^ k * K_comp * M_A * B) * Tot := by
    calc _ ≤ ∑ c ∈ Finset.range (a + 1), ∑ d ∈ Finset.range (b + 1),
          ((a.choose c * b.choose d : ℕ) : ℝ) * (K_comp * M_A * B * Tot) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c hc => ?_)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
          have hc' : c ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
          have hd' : d ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
          by_cases h00 : c = 0 ∧ d = 0
          · simp only [h00, and_self, ↓reduceIte, norm_zero]; positivity
          · simp only [h00, ↓reduceIte, norm_smul, Real.norm_eq_abs]
            rw [abs_of_nonneg (Nat.cast_nonneg _)]
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            have hcd_le : c + d ≤ k := by omega
            have hdt_ord : ‖pderiv (a - c) (b - d) (dt ξ) p‖ ≤ derivSum ξ ((a - c) + (b - d) + 1) p := by
              rw [pderiv_dt hξ]
              simpa [Nat.add_right_comm] using norm_pderiv_le_derivSum ξ (a := a - c + 1) (b := b - d) p
            by_cases hlow : c + d ≤ k - 2
            · have hA1 := (hCg (c + d) hcd_le (V →L[ℝ] V) S.A₀ S.A₀_contDiff M_A hMA_pos.le
                (fun j hj => hM_A j (by omega)) ξ hξ p hsmall hLinf c d rfl).1 hlow
              have hA2 : ‖pderiv c d (fun q => S.A₀ (q.1, ξ q)) p‖ ≤ K_comp * M_A :=
                hA1.trans (mul_le_mul_of_nonneg_right (hCg_le (c + d) hcd_le) hMA_pos.le)
              have hv : ‖pderiv (a - c) (b - d) (dt ξ) p‖ ≤ Tot :=
                hdt_ord.trans (Finset.single_le_sum (f := fun j => derivSum ξ j p)
                  (fun j _ => derivSum_nonneg ξ j p) (Finset.mem_range.mpr (by omega)))
              have hprod := (ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul hA2 hv (norm_nonneg _) (mul_nonneg hKc_pos.le hMA_pos.le))
              have hleB : K_comp * M_A * Tot ≤ K_comp * M_A * B * Tot := by
                have := le_mul_of_one_le_right (mul_nonneg hKc_pos.le hMA_pos.le) hB
                exact mul_le_mul_of_nonneg_right this hTot_nn
              exact hprod.trans hleB
            · -- `c + d ≥ k - 1`, so `(a - c) + (b - d) + 1 ≤ 2 ≤ k - 2` since `k ≥ 4`!
              have hA1 := hCz (c + d) hcd_le (V →L[ℝ] V) S.A₀ S.A₀_contDiff hA0_zero M_A hMA_pos.le
                (fun j hj => hM_A j (by omega)) ξ hξ p hsmall hLinf c d rfl
              have hsubA : ∑ j ∈ Finset.range (c + d + 1), derivSum ξ j p ≤ Tot :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
                  (fun j _ _ => derivSum_nonneg ξ j p)
              have hA2 : ‖pderiv c d (fun q => S.A₀ (q.1, ξ q)) p‖ ≤ K_comp * M_A * Tot :=
                hA1.trans (mul_le_mul (mul_le_mul_of_nonneg_right (hCz_le (c + d) hcd_le) hMA_pos.le)
                  hsubA (Finset.sum_nonneg fun j _ => derivSum_nonneg ξ j p) (mul_nonneg hKc_pos.le hMA_pos.le))
              have hv : ‖pderiv (a - c) (b - d) (dt ξ) p‖ ≤ B :=
                hdt_ord.trans (hLinf ((a - c) + (b - d) + 1) (by omega) (by omega))
              exact ((ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul hA2 hv (norm_nonneg _) (by positivity))).trans_eq (by ring)
      _ = (∑ c ∈ Finset.range (a + 1), ∑ d ∈ Finset.range (b + 1),
            ((a.choose c * b.choose d : ℕ) : ℝ)) * (K_comp * M_A * B * Tot) := by
          simp only [← Finset.sum_mul]
      _ ≤ (4 : ℝ) ^ k * (K_comp * M_A * B * Tot) :=
          mul_le_mul_of_nonneg_right (sum_choose_prod_le_pow_four a b k (by omega)) (by positivity)
      _ = ((4 : ℝ) ^ k * K_comp * M_A * B) * Tot := by ring
  unfold pdeRhs
  have t1 := norm_sub_le
    (pderiv a b (fun q => -(J q.1 (Γ q.1 (ξ q)) + S.A₀ (q.1, ξ q) (Γ q.1 (ξ q)) + S.Q₀ (q.1, ξ q))) p -
      ∑ c ∈ Finset.range a, ((a.choose (c + 1) : ℕ) : ℝ) •
        (iteratedDeriv (c + 1) J p.1) (pderiv (a - (c + 1)) b (dt ξ) p))
    (∑ c ∈ Finset.range (a + 1), ∑ d ∈ Finset.range (b + 1),
      if c = 0 ∧ d = 0 then (0 : V)
      else ((a.choose c * b.choose d : ℕ) : ℝ) •
        (pderiv c d (fun q => S.A₀ (q.1, ξ q)) p) (pderiv (a - c) (b - d) (dt ξ) p))
  have t2 := norm_sub_le
    (pderiv a b (fun q => -(J q.1 (Γ q.1 (ξ q)) + S.A₀ (q.1, ξ q) (Γ q.1 (ξ q)) + S.Q₀ (q.1, ξ q))) p)
    (∑ c ∈ Finset.range a, ((a.choose (c + 1) : ℕ) : ℝ) •
      (iteratedDeriv (c + 1) J p.1) (pderiv (a - (c + 1)) b (dt ξ) p))
  have hrew : C0 * Tot + ((4 : ℝ) ^ k * K_comp * M_A * B) * Tot = K * Tot := by simp only [K]; ring
  linarith only [t1, t2, h1, hcommA, hrew]

/-! ### Helper: `L²` integral of `(∑_{j ≤ k} derivSum ξ j)^2` -/

private lemma cylInt_sum_derivSum_sq_le {ξ : ℝ × ℝ → V} (hξ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ)
    (k : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ∫ s in (-r)..r, ∫ t in (0 : ℝ)..1, (∑ j ∈ Finset.range (k + 1), derivSum ξ j (t, s)) ^ 2 ≤
      ((k + 1 : ℕ) : ℝ) ^ 2 * ∑ j ∈ Finset.range (k + 1), orderL2Sq ξ j r := by
  have hcont_j : ∀ j : ℕ, Continuous (fun p : ℝ × ℝ => derivSum ξ j p ^ 2) := fun j =>
    (continuous_finset_sum _ fun a _ => (contDiff_pderiv hξ a (j - a)).continuous.norm).pow 2
  have hcont_lhs : Continuous (fun p : ℝ × ℝ => (∑ j ∈ Finset.range (k + 1), derivSum ξ j p) ^ 2) :=
    (continuous_finset_sum _ fun j _ =>
      continuous_finset_sum _ fun a _ => (contDiff_pderiv hξ a (j - a)).continuous.norm).pow 2
  have hcont_rhs : Continuous (fun p : ℝ × ℝ =>
      ((k + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range (k + 1), derivSum ξ j p ^ 2) :=
    continuous_const.mul (continuous_finset_sum _ fun j _ => hcont_j j)
  have hle1 : ∫ s in (-r)..r, ∫ t in (0 : ℝ)..1, (∑ j ∈ Finset.range (k + 1), derivSum ξ j (t, s)) ^ 2 ≤
      ∫ s in (-r)..r, ∫ t in (0 : ℝ)..1, ((k + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range (k + 1), derivSum ξ j (t, s) ^ 2 := by
    refine intervalIntegral.integral_mono_on (by linarith only [hr])
      ((continuous_param_integral hcont_lhs).intervalIntegrable _ _)
      ((continuous_param_integral hcont_rhs).intervalIntegrable _ _) fun s _ => ?_
    refine intervalIntegral.integral_mono_on zero_le_one
      ((hcont_lhs.comp (continuous_id.prod_mk continuous_const)).intervalIntegrable 0 1)
      ((hcont_rhs.comp (continuous_id.prod_mk continuous_const)).intervalIntegrable 0 1) fun t _ => ?_
    simpa only [Finset.card_range] using
      _root_.sq_sum_le_card_mul_sum_sq (s := Finset.range (k + 1)) (f := fun j => derivSum ξ j (t, s))
  have heq : ∫ s in (-r)..r, ∫ t in (0 : ℝ)..1, ((k + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range (k + 1), derivSum ξ j (t, s) ^ 2 =
      ((k + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range (k + 1), ∫ s in (-r)..r, ∫ t in (0 : ℝ)..1, derivSum ξ j (t, s) ^ 2 := by
    simp_rw [intervalIntegral.integral_const_mul]; congr 1
    have hinner : ∀ s, ∫ t in (0 : ℝ)..1, (∑ j ∈ Finset.range (k + 1), derivSum ξ j (t, s) ^ 2) =
        ∑ j ∈ Finset.range (k + 1), ∫ t in (0 : ℝ)..1, derivSum ξ j (t, s) ^ 2 := fun s =>
      intervalIntegral.integral_finset_sum fun j _ =>
        ((hcont_j j).comp (continuous_id.prod_mk continuous_const)).intervalIntegrable 0 1
    simp_rw [hinner]
    exact intervalIntegral.integral_finset_sum fun j _ =>
      (continuous_param_integral (hcont_j j)).intervalIntegrable (-r) r
  rw [heq] at hle1
  have hsum_le : ∑ j ∈ Finset.range (k + 1), ∫ s in (-r)..r, ∫ t in (0 : ℝ)..1, derivSum ξ j (t, s) ^ 2 ≤
      ((k + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range (k + 1), orderL2Sq ξ j r := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj' : j + 1 ≤ k + 1 := by have := Finset.mem_range.mp hj; omega
    exact (cylInt_derivSum_sq_le hξ j hr).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hj') (orderL2Sq_nonneg ξ j r))
  calc _ ≤ ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range (k + 1), orderL2Sq ξ j r) :=
        hle1.trans (mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg _))
    _ = ((k + 1 : ℕ) : ℝ) ^ 2 * ∑ j ∈ Finset.range (k + 1), orderL2Sq ξ j r := by ring

/-! ### Stage 4: One-shot `H³(1/2) + C¹(3/8) → H⁴(1/4) + C²(3/16)` -/

theorem bootstrap_H4_and_C2 {J Γ A Q} (S : CylSetup V J Γ A Q) :
    ∃ ε3 > 0, ε3 ≤ min S.ub.r₀ 1 ∧ 2 * (S.ub.MA 1 * ε3) ^ 2 ≤ (1 / 2) * S.m ^ 2 ∧
      ∃ C4 B2 : ℝ, 0 < C4 ∧ 1 ≤ B2 ∧
        ∀ {ξ : ℝ × ℝ → V}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ →
          (∀ t s, ξ (t + 1, s) = ξ (t, s)) →
          (∀ t s, |s| ≤ 1 → ‖ξ (t, s)‖ < ε3) →
          AN.ConnectingCylinderEquation J Γ A Q ξ →
          (∀ j ≤ 4, orderL2Sq ξ j (3 / 16) ≤ C4 * cylL2Sq ξ) ∧
          (∀ j, 1 ≤ j → j ≤ 2 → ∀ t s, |s| ≤ 3 / 16 → derivSum ξ j (t, s) ≤ B2) := by
  obtain ⟨K_ell, hK_pos, hEll⟩ := perturbed_elliptic_H1 S
  obtain ⟨ε3, hε3_pos, hε3_le, hε3_abs, C3, B1, hC3_pos, hB1_ge1, hH3⟩ := bootstrap_H3_and_C1 S
  obtain ⟨K4, hK4_pos, hRhs3⟩ := pdeRhs_ord3_bound S B1 hB1_ge1
  set K_cut2 : ℝ := 1 + 2 * (S.C_cut / (3 / 8 - 5 / 16)) ^ 2
  have hKcut2_pos : 0 < K_cut2 := by positivity
  set K_L4_D2 : ℝ := 12 * C3 * (K_cut2 * C3 + 3 * C3)
  have hKL4_nn : 0 ≤ K_L4_D2 := by positivity
  set C4_raw : ℝ := K_ell * ((1 / (5 / 16 - 1 / 4) ^ 2 + 1) * C3 +
    8 * K4 ^ 2 * (16 * (1 + 3 * C3) + 27 * K_L4_D2 * (2 * ε3 ^ 2)))
  set C4 : ℝ := max 1 (max C3 C4_raw)
  have hC4_pos : 0 < C4 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hC3_le_C4 : C3 ≤ C4 := (le_max_left _ _).trans (le_max_right _ _)
  have hC4raw_le : C4_raw ≤ C4 := (le_max_right _ _).trans (le_max_right _ _)
  set B2 : ℝ := max B1 (3 * Real.sqrt (4 * (1 + (S.C_cut / (1 / 4 - 3 / 16)) ^ 2) * (4 * C4 * (2 * ε3 ^ 2))))
  have hB2_ge1 : 1 ≤ B2 := hB1_ge1.trans (le_max_left _ _)
  refine ⟨ε3, hε3_pos, hε3_le, hε3_abs, C4, B2, hC4_pos, hB2_ge1, fun {ξ} hξ hper hsmall hξeq => ?_⟩
  obtain ⟨hE1_12, hE2_12, hE3_12, hC1_38⟩ := hH3 hξ hper hsmall hξeq
  set E0 := cylL2Sq ξ
  have hE0_nn : 0 ≤ E0 := cylIntSq_nonneg 1 ξ
  have hE0_le : E0 ≤ 2 * ε3 ^ 2 := cylL2Sq_le_two_mul_sq hξ.continuous hε3_pos.le hsmall
  have hE2_38 : orderL2Sq ξ 2 (3 / 8) ≤ C3 * E0 :=
    (orderL2Sq_mono hξ 2 (by norm_num) (by norm_num)).trans hE2_12
  have hE3_38 : orderL2Sq ξ 3 (3 / 8) ≤ C3 * E0 :=
    (orderL2Sq_mono hξ 3 (by norm_num) (by norm_num)).trans hE3_12
  -- Bound `∑_{i < 3} cylIntL4 (5/16) (pderiv i (2 - i) ξ)` via `cylIntL4_cutoff_le` on `[5/16, 3/8]`
  have hL4_D2 : ∑ i ∈ Finset.range 3, cylIntL4 (5 / 16) (pderiv i (2 - i) ξ) ≤ K_L4_D2 * E0 ^ 2 := by
    have hKcut2_eq : 1 + 2 * (S.C_cut / (3 / 8 - 5 / 16)) ^ 2 = K_cut2 := rfl
    have hterm : ∀ i ∈ Finset.range 3,
        cylIntL4 (5 / 16) (pderiv i (2 - i) ξ) ≤ 4 * (C3 * E0) * (K_cut2 * (C3 * E0) + 3 * (C3 * E0)) := by
      intro i hi
      have hi' : i ≤ 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have h1 := cylIntL4_cutoff_le (r₁ := 5 / 16) (r₂ := 3 / 8) (by norm_num) (by norm_num) (by norm_num)
        S.hC_cut_pos.le (S.hC_cut (by norm_num)) (contDiff_pderiv hξ i (2 - i)) (periodic_pderiv hξ hper i (2 - i))
      rw [hKcut2_eq] at h1
      have hw : cylIntSq (3 / 8) (pderiv i (2 - i) ξ) ≤ C3 * E0 := by
        have := cylIntSq_pderiv_le_orderL2Sq ξ (a := i) (b := 2 - i) (3 / 8)
        rw [show i + (2 - i) = 2 by omega] at this; exact this.trans hE2_38
      have hdt : cylIntSq (3 / 8) (dt (pderiv i (2 - i) ξ)) ≤ C3 * E0 := by
        rw [← pderiv_succ_left hξ i (2 - i)]
        have := cylIntSq_pderiv_le_orderL2Sq ξ (a := i + 1) (b := 2 - i) (3 / 8)
        rw [show i + 1 + (2 - i) = 3 by omega] at this; exact this.trans hE3_38
      have hds : cylIntSq (3 / 8) (ds (pderiv i (2 - i) ξ)) ≤ C3 * E0 := by
        change cylIntSq (3 / 8) (pderiv i (2 - i + 1) ξ) ≤ _
        have := cylIntSq_pderiv_le_orderL2Sq ξ (a := i) (b := 2 - i + 1) (3 / 8)
        rw [show i + (2 - i + 1) = 3 by omega] at this; exact this.trans hE3_38
      exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hw (by norm_num))
        (by nlinarith only [hw, hdt, hds, hKcut2_pos])
        (add_nonneg (add_nonneg (mul_nonneg hKcut2_pos.le (cylIntSq_nonneg _ _)) (cylIntSq_nonneg _ _))
          (mul_nonneg (by norm_num) (cylIntSq_nonneg _ _)))
        (by positivity))
    calc ∑ i ∈ Finset.range 3, cylIntL4 (5 / 16) (pderiv i (2 - i) ξ)
        ≤ ∑ _i ∈ Finset.range 3, 4 * (C3 * E0) * (K_cut2 * (C3 * E0) + 3 * (C3 * E0)) := Finset.sum_le_sum hterm
      _ = K_L4_D2 * E0 ^ 2 := by simp only [Finset.sum_const, Finset.card_range, K_L4_D2, nsmul_eq_mul]; ring
  -- Bound `cylIntSq (5/16) (pdeRhs S ξ a (3 - a))` for `a < 4`
  have hRhs_L2 : ∀ a ∈ Finset.range 4,
      cylIntSq (5 / 16) (pdeRhs S ξ a (3 - a)) ≤
        2 * K4 ^ 2 * (16 * (1 + 3 * C3) + 27 * K_L4_D2 * (2 * ε3 ^ 2)) * E0 := by
    intro a ha
    have ha' : a ≤ 3 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hab : a + (3 - a) = 3 := by omega
    have hpt : ∀ t s, |s| ≤ 5 / 16 →
        ‖pdeRhs S ξ a (3 - a) (t, s)‖ ^ 2 ≤
          2 * K4 ^ 2 * ((∑ j ∈ Finset.range 4, derivSum ξ j (t, s)) ^ 2 +
            27 * ∑ i ∈ Finset.range 3, ‖pderiv i (2 - i) ξ (t, s)‖ ^ 4) := by
      intro t s hs
      have hs38 : |s| ≤ 3 / 8 := by linarith only [hs]
      have hs1 : |s| ≤ 1 := by linarith only [hs]
      have hsm : ‖ξ (t, s)‖ < S.ub.r₀ := (hsmall t s hs1).trans_le (hε3_le.trans (min_le_left _ _))
      have hle1 : ‖ξ (t, s)‖ ≤ 1 := (hsmall t s hs1).le.trans (hε3_le.trans (min_le_right _ _))
      have hbd := hRhs3 hξ hsm hle1 (hC1_38 t s hs38) hab
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hbd 2
      rw [mul_pow] at hsq
      have h2sum : ((∑ j ∈ Finset.range 4, derivSum ξ j (t, s)) + derivSum ξ 2 (t, s) ^ 2) ^ 2 ≤
          2 * ((∑ j ∈ Finset.range 4, derivSum ξ j (t, s)) ^ 2 + derivSum ξ 2 (t, s) ^ 4) := by
        nlinarith only [sq_nonneg ((∑ j ∈ Finset.range 4, derivSum ξ j (t, s)) - derivSum ξ 2 (t, s) ^ 2)]
      have hx2_4 : derivSum ξ 2 (t, s) ^ 4 ≤ 27 * ∑ i ∈ Finset.range 3, ‖pderiv i (2 - i) ξ (t, s)‖ ^ 4 := by
        have hcs := _root_.sq_sum_le_card_mul_sum_sq (s := Finset.range 3)
          (f := fun i => ‖pderiv i (2 - i) ξ (t, s)‖)
        have hcs2 := _root_.sq_sum_le_card_mul_sum_sq (s := Finset.range 3)
          (f := fun i => ‖pderiv i (2 - i) ξ (t, s)‖ ^ 2)
        simp only [Finset.card_range, Nat.cast_ofNat] at hcs hcs2
        have hpow4 : ∑ i ∈ Finset.range 3, (‖pderiv i (2 - i) ξ (t, s)‖ ^ 2) ^ 2 =
            ∑ i ∈ Finset.range 3, ‖pderiv i (2 - i) ξ (t, s)‖ ^ 4 :=
          Finset.sum_congr rfl fun i _ => by ring
        rw [hpow4] at hcs2
        change derivSum ξ 2 (t, s) ^ 2 ≤ 3 * ∑ i ∈ Finset.range 3, ‖pderiv i (2 - i) ξ (t, s)‖ ^ 2 at hcs
        have hsq2 := pow_le_pow_left₀ (sq_nonneg _) hcs 2
        have hrew : (derivSum ξ 2 (t, s) ^ 2) ^ 2 = derivSum ξ 2 (t, s) ^ 4 := by ring
        nlinarith only [hsq2, hcs2, hrew]
      nlinarith only [hsq, h2sum, hx2_4, hK4_pos]
    have cS : Continuous (fun p : ℝ × ℝ => (∑ j ∈ Finset.range 4, derivSum ξ j p) ^ 2) :=
      (continuous_finset_sum _ fun j _ =>
        continuous_finset_sum _ fun i _ => (contDiff_pderiv hξ i (j - i)).continuous.norm).pow 2
    have cD : Continuous (fun p : ℝ × ℝ => ∑ i ∈ Finset.range 3, ‖pderiv i (2 - i) ξ p‖ ^ 4) :=
      continuous_finset_sum _ fun i _ => (contDiff_pderiv hξ i (2 - i)).continuous.norm.pow 4
    have hcont_g : Continuous (fun p : ℝ × ℝ =>
        2 * K4 ^ 2 * ((∑ j ∈ Finset.range 4, derivSum ξ j p) ^ 2 +
          27 * ∑ i ∈ Finset.range 3, ‖pderiv i (2 - i) ξ p‖ ^ 4)) :=
      continuous_const.mul (cS.add (continuous_const.mul cD))
    have hle := cylIntSq_le_of_pointwise (by norm_num : (0 : ℝ) ≤ 5 / 16)
      (contDiff_pdeRhs S hξ a (3 - a)).continuous hcont_g hpt
    have hsplit : ∫ s in (-(5 / 16) : ℝ)..(5 / 16), ∫ t in (0 : ℝ)..1,
          2 * K4 ^ 2 * ((∑ j ∈ Finset.range 4, derivSum ξ j (t, s)) ^ 2 +
            27 * ∑ i ∈ Finset.range 3, ‖pderiv i (2 - i) ξ (t, s)‖ ^ 4) =
        2 * K4 ^ 2 * ((∫ s in (-(5 / 16) : ℝ)..(5 / 16), ∫ t in (0 : ℝ)..1,
            (∑ j ∈ Finset.range 4, derivSum ξ j (t, s)) ^ 2) +
          27 * ∑ i ∈ Finset.range 3, cylIntL4 (5 / 16) (pderiv i (2 - i) ξ)) := by
      simp_rw [intervalIntegral.integral_const_mul]; congr 1
      have hinner : ∀ s, ∫ t in (0 : ℝ)..1,
            ((∑ j ∈ Finset.range 4, derivSum ξ j (t, s)) ^ 2 +
              27 * ∑ i ∈ Finset.range 3, ‖pderiv i (2 - i) ξ (t, s)‖ ^ 4) =
          (∫ t in (0 : ℝ)..1, (∑ j ∈ Finset.range 4, derivSum ξ j (t, s)) ^ 2) +
          27 * ∑ i ∈ Finset.range 3, ∫ t in (0 : ℝ)..1, ‖pderiv i (2 - i) ξ (t, s)‖ ^ 4 := fun s => by
        have iS : IntervalIntegrable (fun t => (∑ j ∈ Finset.range 4, derivSum ξ j (t, s)) ^ 2) volume 0 1 :=
          (cS.comp (continuous_id.prod_mk continuous_const)).intervalIntegrable 0 1
        have iD : IntervalIntegrable (fun t => ∑ i ∈ Finset.range 3, ‖pderiv i (2 - i) ξ (t, s)‖ ^ 4) volume 0 1 :=
          (cD.comp (continuous_id.prod_mk continuous_const)).intervalIntegrable 0 1
        have iDsum : ∀ i ∈ Finset.range 3, IntervalIntegrable (fun t => ‖pderiv i (2 - i) ξ (t, s)‖ ^ 4) volume 0 1 :=
          fun i _ => (((contDiff_pderiv hξ i (2 - i)).continuous.norm.pow 4).comp
            (continuous_id.prod_mk continuous_const)).intervalIntegrable 0 1
        rw [intervalIntegral.integral_add iS (iD.const_mul 27), intervalIntegral.integral_const_mul,
          intervalIntegral.integral_finset_sum iDsum]
      simp_rw [hinner]
      have oS := (continuous_param_integral (a := 0) (b := 1) cS).intervalIntegrable (μ := volume) (-(5 / 16)) (5 / 16)
      have oD : IntervalIntegrable (fun s => ∑ i ∈ Finset.range 3, ∫ t in (0 : ℝ)..1, ‖pderiv i (2 - i) ξ (t, s)‖ ^ 4)
          volume (-(5 / 16)) (5 / 16) :=
        (continuous_finset_sum _ fun i _ =>
          continuous_param_integral (a := 0) (b := 1) ((contDiff_pderiv hξ i (2 - i)).continuous.norm.pow 4)).intervalIntegrable _ _
      rw [intervalIntegral.integral_add oS (oD.const_mul 27), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_finset_sum fun i _ =>
          (continuous_param_integral (a := 0) (b := 1) ((contDiff_pderiv hξ i (2 - i)).continuous.norm.pow 4)).intervalIntegrable _ _]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun i _ => (cylIntL4_eq_interval (by norm_num) _).symm
    rw [hsplit] at hle
    have hS_bd : ∫ s in (-(5 / 16) : ℝ)..(5 / 16), ∫ t in (0 : ℝ)..1,
        (∑ j ∈ Finset.range 4, derivSum ξ j (t, s)) ^ 2 ≤ 16 * (1 + 3 * C3) * E0 := by
      have h1 := cylInt_sum_derivSum_sq_le hξ 3 (by norm_num : (0 : ℝ) ≤ 5 / 16)
      have hsum : ∑ j ∈ Finset.range 4, orderL2Sq ξ j (5 / 16) ≤ (1 + 3 * C3) * E0 := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
        have h0 : orderL2Sq ξ 0 (5 / 16) ≤ E0 := by
          rw [orderL2Sq_zero]; exact cylIntSq_mono (by norm_num) (by norm_num) hξ.continuous
        have h1' : orderL2Sq ξ 1 (5 / 16) ≤ C3 * E0 :=
          (orderL2Sq_mono hξ 1 (by norm_num) (by norm_num)).trans hE1_12
        have h2' : orderL2Sq ξ 2 (5 / 16) ≤ C3 * E0 :=
          (orderL2Sq_mono hξ 2 (by norm_num) (by norm_num)).trans hE2_12
        have h3' : orderL2Sq ξ 3 (5 / 16) ≤ C3 * E0 :=
          (orderL2Sq_mono hξ 3 (by norm_num) (by norm_num)).trans hE3_12
        linarith only [h0, h1', h2', h3']
      norm_num at h1
      exact h1.trans ((mul_le_mul_of_nonneg_left hsum (by norm_num)).trans_eq (by ring))
    have hE0sq : E0 ^ 2 ≤ (2 * ε3 ^ 2) * E0 := by nlinarith only [hE0_le, hE0_nn]
    have hD_bd : 27 * ∑ i ∈ Finset.range 3, cylIntL4 (5 / 16) (pderiv i (2 - i) ξ) ≤
        27 * K_L4_D2 * (2 * ε3 ^ 2) * E0 := by
      have h1 := mul_le_mul_of_nonneg_left hL4_D2 (by norm_num : (0 : ℝ) ≤ 27)
      have h2 := mul_le_mul_of_nonneg_left hE0sq (by positivity : 0 ≤ 27 * K_L4_D2)
      linarith only [h1, h2]
    exact hle.trans ((mul_le_mul_of_nonneg_left (add_le_add hS_bd hD_bd) (by positivity)).trans_eq (by ring))
  -- Apply `perturbed_elliptic_H1` on `[1/4, 5/16]` to each `pderiv a (3 - a) ξ`
  have hell_a : ∀ a ∈ Finset.range 4,
      cylIntSq (1 / 4) (ds (pderiv a (3 - a) ξ)) + cylIntSq (1 / 4) (dt (pderiv a (3 - a) ξ)) ≤
        K_ell * ((1 / (5 / 16 - 1 / 4) ^ 2 + 1) * cylIntSq (5 / 16) (pderiv a (3 - a) ξ) +
          cylIntSq (5 / 16) (pdeRhs S ξ a (3 - a))) := fun a _ =>
    hEll hε3_pos (hε3_le.trans (min_le_left _ _)) hε3_abs hξ (contDiff_pderiv hξ a (3 - a))
      (contDiff_pdeRhs S hξ a (3 - a)) (periodic_pderiv hξ hper a (3 - a)) hsmall
      (fun t s => pderiv_pde_identity S hξ hξeq a (3 - a) t s) (by norm_num) (by norm_num) (by norm_num)
  have hE4_14 : orderL2Sq ξ 4 (1 / 4) ≤ C4 * E0 := by
    have h1 := (orderL2Sq_succ_le hξ 3 (1 / 4)).trans (Finset.sum_le_sum hell_a)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at h1
    have hE3_516 : orderL2Sq ξ 3 (5 / 16) ≤ C3 * E0 :=
      (orderL2Sq_mono hξ 3 (by norm_num) (by norm_num)).trans hE3_12
    have ha : (1 / (5 / 16 - 1 / 4) ^ 2 + 1) * orderL2Sq ξ 3 (5 / 16) ≤
        (1 / (5 / 16 - 1 / 4) ^ 2 + 1) * (C3 * E0) :=
      mul_le_mul_of_nonneg_left hE3_516 (by positivity)
    have hb : ∑ a ∈ Finset.range 4, cylIntSq (5 / 16) (pdeRhs S ξ a (3 - a)) ≤
        8 * K4 ^ 2 * (16 * (1 + 3 * C3) + 27 * K_L4_D2 * (2 * ε3 ^ 2)) * E0 := by
      calc _ ≤ ∑ _a ∈ Finset.range 4,
            2 * K4 ^ 2 * (16 * (1 + 3 * C3) + 27 * K_L4_D2 * (2 * ε3 ^ 2)) * E0 :=
            Finset.sum_le_sum hRhs_L2
        _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    have hsum : (1 / (5 / 16 - 1 / 4) ^ 2 + 1) * orderL2Sq ξ 3 (5 / 16) +
        ∑ a ∈ Finset.range 4, cylIntSq (5 / 16) (pdeRhs S ξ a (3 - a)) ≤
        (1 / (5 / 16 - 1 / 4) ^ 2 + 1) * (C3 * E0) +
        8 * K4 ^ 2 * (16 * (1 + 3 * C3) + 27 * K_L4_D2 * (2 * ε3 ^ 2)) * E0 := by
      linarith only [ha, hb]
    have hstep : orderL2Sq ξ 4 (1 / 4) ≤ C4_raw * E0 :=
      h1.trans ((mul_le_mul_of_nonneg_left hsum hK_pos.le).trans_eq (by simp only [C4_raw]; ring))
    exact hstep.trans (mul_le_mul_of_nonneg_right hC4raw_le hE0_nn)
  -- Collect `orderL2Sq ξ j (1/4) ≤ C4 * E0` for all `j ≤ 4`
  have hE_14 : ∀ j ≤ 4, orderL2Sq ξ j (1 / 4) ≤ C4 * E0 := fun j hj => by
    interval_cases j
    · rw [orderL2Sq_zero]
      exact (cylIntSq_mono (by norm_num) (by norm_num) hξ.continuous).trans
        (le_mul_of_one_le_left hE0_nn (le_max_left _ _))
    · exact ((orderL2Sq_mono hξ 1 (by norm_num) (by norm_num)).trans hE1_12).trans
        (mul_le_mul_of_nonneg_right hC3_le_C4 hE0_nn)
    · exact ((orderL2Sq_mono hξ 2 (by norm_num) (by norm_num)).trans hE2_12).trans
        (mul_le_mul_of_nonneg_right hC3_le_C4 hE0_nn)
    · exact ((orderL2Sq_mono hξ 3 (by norm_num) (by norm_num)).trans hE3_12).trans
        (mul_le_mul_of_nonneg_right hC3_le_C4 hE0_nn)
    · exact hE4_14
  refine ⟨fun j hj => (orderL2Sq_mono hξ j (by norm_num) (by norm_num)).trans (hE_14 j hj), ?_⟩
  intro j hj1 hj2 t s hs
  interval_cases j
  · exact (hC1_38 t s (by linarith only [hs])).trans (le_max_left _ _)
  · -- `j = 2`: `L∞` bound on `derivSum ξ 2 (t, s)` via `cyl_Linf_cutoff_le` on `[3/16, 1/4]`
    have hterm : ∀ a ∈ Finset.range 3,
        ‖pderiv a (2 - a) ξ (t, s)‖ ≤
          Real.sqrt (4 * (1 + (S.C_cut / (1 / 4 - 3 / 16)) ^ 2) * (4 * C4 * (2 * ε3 ^ 2))) := by
      intro a ha
      have ha' : a ≤ 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have h1 := cyl_Linf_cutoff_le (r₁ := 3 / 16) (r₂ := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
        S.hC_cut_pos.le (S.hC_cut (by norm_num)) (contDiff_pderiv hξ a (2 - a)) (periodic_pderiv hξ hper a (2 - a)) (t := t) hs
      have hw0 : cylIntSq (1 / 4) (pderiv a (2 - a) ξ) ≤ C4 * E0 := by
        have := cylIntSq_pderiv_le_orderL2Sq ξ (a := a) (b := 2 - a) (1 / 4)
        rw [show a + (2 - a) = 2 by omega] at this; exact this.trans (hE_14 2 (by norm_num))
      have hwt : cylIntSq (1 / 4) (dt (pderiv a (2 - a) ξ)) ≤ C4 * E0 := by
        rw [← pderiv_succ_left hξ a (2 - a)]
        have := cylIntSq_pderiv_le_orderL2Sq ξ (a := a + 1) (b := 2 - a) (1 / 4)
        rw [show a + 1 + (2 - a) = 3 by omega] at this; exact this.trans (hE_14 3 (by norm_num))
      have hws : cylIntSq (1 / 4) (ds (pderiv a (2 - a) ξ)) ≤ C4 * E0 := by
        change cylIntSq (1 / 4) (pderiv a (2 - a + 1) ξ) ≤ _
        have := cylIntSq_pderiv_le_orderL2Sq ξ (a := a) (b := 2 - a + 1) (1 / 4)
        rw [show a + (2 - a + 1) = 3 by omega] at this; exact this.trans (hE_14 3 (by norm_num))
      have hwst : cylIntSq (1 / 4) (ds (dt (pderiv a (2 - a) ξ))) ≤ C4 * E0 := by
        rw [← pderiv_succ_left hξ a (2 - a)]
        change cylIntSq (1 / 4) (pderiv (a + 1) (2 - a + 1) ξ) ≤ _
        have := cylIntSq_pderiv_le_orderL2Sq ξ (a := a + 1) (b := 2 - a + 1) (1 / 4)
        rw [show a + 1 + (2 - a + 1) = 4 by omega] at this; exact this.trans (hE_14 4 le_rfl)
      have hsum : cylIntSq (1 / 4) (pderiv a (2 - a) ξ) + cylIntSq (1 / 4) (dt (pderiv a (2 - a) ξ)) +
          cylIntSq (1 / 4) (ds (pderiv a (2 - a) ξ)) + cylIntSq (1 / 4) (ds (dt (pderiv a (2 - a) ξ))) ≤
          4 * C4 * (2 * ε3 ^ 2) := by
        nlinarith only [hw0, hwt, hws, hwst, hE0_le, hC4_pos]
      have hsq := h1.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
      simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq
    unfold derivSum
    calc ∑ a ∈ Finset.range 3, ‖pderiv a (2 - a) ξ (t, s)‖
        ≤ ∑ _a ∈ Finset.range 3,
            Real.sqrt (4 * (1 + (S.C_cut / (1 / 4 - 3 / 16)) ^ 2) * (4 * C4 * (2 * ε3 ^ 2))) :=
          Finset.sum_le_sum hterm
      _ = 3 * Real.sqrt (4 * (1 + (S.C_cut / (1 / 4 - 3 / 16)) ^ 2) * (4 * C4 * (2 * ε3 ^ 2))) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ B2 := le_max_right _ _

/-! ### Stage 5: General linear induction for all orders `k = n + 4` -/

/-- Nested shrinking radii `r_rad n = 1/16 + 1/(8 * 2^n)` with `r_rad 0 = 3/16` and `r_rad n > 1/16`. -/
def r_rad (n : ℕ) : ℝ := 1 / 16 + 1 / (8 * (2 : ℝ) ^ n)

lemma r_rad_zero : r_rad 0 = 3 / 16 := by unfold r_rad; norm_num

lemma r_rad_gt (n : ℕ) : 1 / 16 < r_rad n := by
  unfold r_rad
  have : (0 : ℝ) < 1 / (8 * (2 : ℝ) ^ n) := by positivity
  linarith only [this]

lemma r_rad_le (n : ℕ) : r_rad n ≤ 3 / 16 := by
  unfold r_rad
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have h2 : 1 / (8 * (2 : ℝ) ^ n) ≤ 1 / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [h1]
  linarith only [h2]

lemma r_rad_succ_lt (n : ℕ) : r_rad (n + 1) < r_rad n := by
  unfold r_rad
  have h1 : (2 : ℝ) ^ n < (2 : ℝ) ^ (n + 1) := by
    rw [pow_succ]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    linarith only [hpos]
  have h2 : 1 / (8 * (2 : ℝ) ^ (n + 1)) < 1 / (8 * (2 : ℝ) ^ n) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith only [h1]
  linarith only [h2]

/-- All-order interior Sobolev & `C^{k-2}` bootstrap with a single `k`-independent smallness
threshold `ε3 > 0`. -/
theorem bootstrap_all_orders {J Γ A Q} (S : CylSetup V J Γ A Q) :
    ∃ ε3 > 0,
      ∀ n : ℕ, ∃ C B : ℝ, 0 < C ∧ 1 ≤ B ∧
        ∀ {ξ : ℝ × ℝ → V}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ →
          (∀ t s, ξ (t + 1, s) = ξ (t, s)) →
          (∀ t s, |s| ≤ 1 → ‖ξ (t, s)‖ < ε3) →
          AN.ConnectingCylinderEquation J Γ A Q ξ →
          (∀ j ≤ n + 4, orderL2Sq ξ j (r_rad n) ≤ C * cylL2Sq ξ) ∧
          (∀ j, 1 ≤ j → j ≤ n + 2 → ∀ t s, |s| ≤ r_rad n → derivSum ξ j (t, s) ≤ B) := by
  obtain ⟨K_ell, hK_pos, hEll⟩ := perturbed_elliptic_H1 S
  obtain ⟨ε3, hε3_pos, hε3_le, hε3_abs, C4, B2, hC4_pos, hB2_ge1, hH4⟩ := bootstrap_H4_and_C2 S
  refine ⟨ε3, hε3_pos, fun n => ?_⟩
  induction n with
  | zero =>
    refine ⟨C4, B2, hC4_pos, hB2_ge1, fun {ξ} hξ hper hsmall hξeq => ?_⟩
    simpa only [r_rad_zero, Nat.zero_add] using hH4 hξ hper hsmall hξeq
  | succ n ih =>
    obtain ⟨C, B, hC_pos, hB_ge1, hprev⟩ := ih
    set k : ℕ := n + 4
    have hk4 : 4 ≤ k := by omega
    obtain ⟨K, hK_rhs_pos, hRhs⟩ := pdeRhs_linear_bound k hk4 S B hB_ge1
    set r_hi : ℝ := r_rad n
    set r_lo : ℝ := r_rad (n + 1)
    set r_mid : ℝ := (r_hi + r_lo) / 2
    have hlt : r_lo < r_hi := r_rad_succ_lt n
    have hlo_mid : r_lo < r_mid := by simp only [r_mid]; linarith only [hlt]
    have hmid_hi : r_mid < r_hi := by simp only [r_mid]; linarith only [hlt]
    have hlo_pos : 0 ≤ r_lo := by have := r_rad_gt (n + 1); linarith only [this]
    have hmid_pos : 0 ≤ r_mid := by linarith only [hlo_pos, hlo_mid]
    have hhi_le1 : r_hi ≤ 1 := by have := r_rad_le n; linarith only [this]
    have hmid_le1 : r_mid ≤ 1 := by linarith only [hmid_hi, hhi_le1]
    set C_new_raw : ℝ := K_ell * ((1 / (r_hi - r_mid) ^ 2 + 1) * C +
      ((k + 1 : ℕ) : ℝ) * K ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) * C)
    set C_new : ℝ := max C C_new_raw
    have hCnew_pos : 0 < C_new := lt_of_lt_of_le hC_pos (le_max_left _ _)
    set B_new : ℝ := max B (((k : ℕ) : ℝ) *
      Real.sqrt (4 * (1 + (S.C_cut / (r_mid - r_lo)) ^ 2) * (4 * C_new * (2 * ε3 ^ 2))))
    refine ⟨C_new, B_new, hCnew_pos, hB_ge1.trans (le_max_left _ _), fun {ξ} hξ hper hsmall hξeq => ?_⟩
    obtain ⟨hE_hi, hC_hi⟩ := hprev hξ hper hsmall hξeq
    set E0 := cylL2Sq ξ
    have hE0_nn : 0 ≤ E0 := cylIntSq_nonneg 1 ξ
    have hE0_le : E0 ≤ 2 * ε3 ^ 2 := cylL2Sq_le_two_mul_sq hξ.continuous hε3_pos.le hsmall
    -- Bound `cylIntSq r_hi (pdeRhs S ξ a (k - a))` for `a < k + 1`
    have hRhs_L2 : ∀ a ∈ Finset.range (k + 1),
        cylIntSq r_hi (pdeRhs S ξ a (k - a)) ≤
          K ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) * C * E0 := by
      intro a ha
      have ha' : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have hab : a + (k - a) = k := by omega
      have hpt : ∀ t s, |s| ≤ r_hi →
          ‖pdeRhs S ξ a (k - a) (t, s)‖ ^ 2 ≤
            K ^ 2 * (∑ j ∈ Finset.range (k + 1), derivSum ξ j (t, s)) ^ 2 := by
        intro t s hs
        have hs1 : |s| ≤ 1 := hs.trans hhi_le1
        have hsm : ‖ξ (t, s)‖ < S.ub.r₀ := (hsmall t s hs1).trans_le (hε3_le.trans (min_le_left _ _))
        have hle1 : ‖ξ (t, s)‖ ≤ 1 := (hsmall t s hs1).le.trans (hε3_le.trans (min_le_right _ _))
        have hLinf : ∀ j, 1 ≤ j → j ≤ k - 2 → derivSum ξ j (t, s) ≤ B := fun j hj1 hj2 =>
          hC_hi j hj1 (by omega) t s hs
        have hbd := hRhs hξ hsm hle1 hLinf hab
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hbd 2
        rwa [mul_pow] at hsq
      have cS : Continuous (fun p : ℝ × ℝ => (∑ j ∈ Finset.range (k + 1), derivSum ξ j p) ^ 2) :=
        (continuous_finset_sum _ fun j _ =>
          continuous_finset_sum _ fun i _ => (contDiff_pderiv hξ i (j - i)).continuous.norm).pow 2
      have hle := cylIntSq_le_of_pointwise (by linarith only [hmid_pos, hmid_hi])
        (contDiff_pdeRhs S hξ a (k - a)).continuous (continuous_const.mul cS) hpt
      simp_rw [intervalIntegral.integral_const_mul] at hle
      have hsum_int := cylInt_sum_derivSum_sq_le hξ k (by linarith only [hmid_pos, hmid_hi] : 0 ≤ r_hi)
      have hsum_ord : ∑ j ∈ Finset.range (k + 1), orderL2Sq ξ j r_hi ≤ ((k + 1 : ℕ) : ℝ) * (C * E0) := by
        calc ∑ j ∈ Finset.range (k + 1), orderL2Sq ξ j r_hi
            ≤ ∑ _j ∈ Finset.range (k + 1), C * E0 :=
              Finset.sum_le_sum fun j hj => hE_hi j (by have := Finset.mem_range.mp hj; omega)
          _ = ((k + 1 : ℕ) : ℝ) * (C * E0) := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have h1 : ∫ s in (-r_hi)..r_hi, ∫ t in (0 : ℝ)..1,
          (∑ j ∈ Finset.range (k + 1), derivSum ξ j (t, s)) ^ 2 ≤
          ((k + 1 : ℕ) : ℝ) ^ 2 * (((k + 1 : ℕ) : ℝ) * (C * E0)) :=
        hsum_int.trans (mul_le_mul_of_nonneg_left hsum_ord (sq_nonneg _))
      exact hle.trans ((mul_le_mul_of_nonneg_left h1 (sq_nonneg K)).trans_eq (by ring))
    -- Apply `perturbed_elliptic_H1` on `[r_mid, r_hi]` to each `pderiv a (k - a) ξ`
    have hell_a : ∀ a ∈ Finset.range (k + 1),
        cylIntSq r_mid (ds (pderiv a (k - a) ξ)) + cylIntSq r_mid (dt (pderiv a (k - a) ξ)) ≤
          K_ell * ((1 / (r_hi - r_mid) ^ 2 + 1) * cylIntSq r_hi (pderiv a (k - a) ξ) +
            cylIntSq r_hi (pdeRhs S ξ a (k - a))) := fun a _ =>
      hEll hε3_pos (hε3_le.trans (min_le_left _ _)) hε3_abs hξ (contDiff_pderiv hξ a (k - a))
        (contDiff_pdeRhs S hξ a (k - a)) (periodic_pderiv hξ hper a (k - a)) hsmall
        (fun t s => pderiv_pde_identity S hξ hξeq a (k - a) t s) hmid_pos hmid_hi hhi_le1
    have hE_top : orderL2Sq ξ (k + 1) r_mid ≤ C_new * E0 := by
      have h1 := (orderL2Sq_succ_le hξ k r_mid).trans (Finset.sum_le_sum hell_a)
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at h1
      have ha : (1 / (r_hi - r_mid) ^ 2 + 1) * orderL2Sq ξ k r_hi ≤
          (1 / (r_hi - r_mid) ^ 2 + 1) * (C * E0) :=
        mul_le_mul_of_nonneg_left (hE_hi k le_rfl) (by positivity)
      have hb : ∑ a ∈ Finset.range (k + 1), cylIntSq r_hi (pdeRhs S ξ a (k - a)) ≤
          ((k + 1 : ℕ) : ℝ) * K ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) * C * E0 := by
        calc _ ≤ ∑ _a ∈ Finset.range (k + 1),
              K ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) * C * E0 := Finset.sum_le_sum hRhs_L2
          _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      have hsum : (1 / (r_hi - r_mid) ^ 2 + 1) * orderL2Sq ξ k r_hi +
          ∑ a ∈ Finset.range (k + 1), cylIntSq r_hi (pdeRhs S ξ a (k - a)) ≤
          (1 / (r_hi - r_mid) ^ 2 + 1) * (C * E0) +
          ((k + 1 : ℕ) : ℝ) * K ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * ((k + 1 : ℕ) : ℝ) * C * E0 := by
        linarith only [ha, hb]
      have hstep : orderL2Sq ξ (k + 1) r_mid ≤ C_new_raw * E0 :=
        h1.trans ((mul_le_mul_of_nonneg_left hsum hK_pos.le).trans_eq (by simp only [C_new_raw]; ring))
      exact hstep.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hE0_nn)
    -- `orderL2Sq ξ j r_mid ≤ C_new * E0` for all `j ≤ k + 1`
    have hE_mid : ∀ j ≤ k + 1, orderL2Sq ξ j r_mid ≤ C_new * E0 := fun j hj => by
      by_cases hjk : j ≤ k
      · exact ((orderL2Sq_mono hξ j hmid_pos hmid_hi.le).trans (hE_hi j hjk)).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hE0_nn)
      · have hjeq : j = k + 1 := by omega
        subst hjeq; exact hE_top
    refine ⟨fun j hj => (orderL2Sq_mono hξ j hlo_pos hlo_mid.le).trans (hE_mid j (by omega)), ?_⟩
    intro j hj1 hj2 t s hs
    by_cases hjold : j ≤ n + 2
    · exact (hC_hi j hj1 hjold t s (hs.trans hlt.le)).trans (le_max_left _ _)
    · -- `j = n + 3 = k - 1`: `L∞` bound via `cyl_Linf_cutoff_le` on `[r_lo, r_mid]`
      have hjeq : j = k - 1 := by omega
      subst hjeq
      have hterm : ∀ a ∈ Finset.range ((k - 1) + 1),
          ‖pderiv a ((k - 1) - a) ξ (t, s)‖ ≤
            Real.sqrt (4 * (1 + (S.C_cut / (r_mid - r_lo)) ^ 2) * (4 * C_new * (2 * ε3 ^ 2))) := by
        intro a ha
        have ha' : a ≤ k - 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        have h1 := cyl_Linf_cutoff_le hlo_pos hlo_mid hmid_le1 S.hC_cut_pos.le (S.hC_cut hlo_mid)
          (contDiff_pderiv hξ a ((k - 1) - a)) (periodic_pderiv hξ hper a ((k - 1) - a)) (t := t) hs
        have hw0 : cylIntSq r_mid (pderiv a ((k - 1) - a) ξ) ≤ C_new * E0 := by
          have := cylIntSq_pderiv_le_orderL2Sq ξ (a := a) (b := (k - 1) - a) r_mid
          rw [show a + ((k - 1) - a) = k - 1 by omega] at this
          exact this.trans (hE_mid (k - 1) (by omega))
        have hwt : cylIntSq r_mid (dt (pderiv a ((k - 1) - a) ξ)) ≤ C_new * E0 := by
          rw [← pderiv_succ_left hξ a ((k - 1) - a)]
          have := cylIntSq_pderiv_le_orderL2Sq ξ (a := a + 1) (b := (k - 1) - a) r_mid
          rw [show a + 1 + ((k - 1) - a) = k by omega] at this
          exact this.trans (hE_mid k (by omega))
        have hws : cylIntSq r_mid (ds (pderiv a ((k - 1) - a) ξ)) ≤ C_new * E0 := by
          change cylIntSq r_mid (pderiv a ((k - 1) - a + 1) ξ) ≤ _
          have := cylIntSq_pderiv_le_orderL2Sq ξ (a := a) (b := (k - 1) - a + 1) r_mid
          rw [show a + ((k - 1) - a + 1) = k by omega] at this
          exact this.trans (hE_mid k (by omega))
        have hwst : cylIntSq r_mid (ds (dt (pderiv a ((k - 1) - a) ξ))) ≤ C_new * E0 := by
          rw [← pderiv_succ_left hξ a ((k - 1) - a)]
          change cylIntSq r_mid (pderiv (a + 1) ((k - 1) - a + 1) ξ) ≤ _
          have := cylIntSq_pderiv_le_orderL2Sq ξ (a := a + 1) (b := (k - 1) - a + 1) r_mid
          rw [show a + 1 + ((k - 1) - a + 1) = k + 1 by omega] at this
          exact this.trans (hE_mid (k + 1) le_rfl)
        have hsum : cylIntSq r_mid (pderiv a ((k - 1) - a) ξ) +
            cylIntSq r_mid (dt (pderiv a ((k - 1) - a) ξ)) +
            cylIntSq r_mid (ds (pderiv a ((k - 1) - a) ξ)) +
            cylIntSq r_mid (ds (dt (pderiv a ((k - 1) - a) ξ))) ≤
            4 * C_new * (2 * ε3 ^ 2) := by
          nlinarith only [hw0, hwt, hws, hwst, hE0_le, hCnew_pos]
        have hsq := h1.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
        simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq
      unfold derivSum
      have hcard : (k - 1) + 1 = k := by omega
      calc ∑ a ∈ Finset.range ((k - 1) + 1), ‖pderiv a ((k - 1) - a) ξ (t, s)‖
          ≤ ∑ _a ∈ Finset.range ((k - 1) + 1),
              Real.sqrt (4 * (1 + (S.C_cut / (r_mid - r_lo)) ^ 2) * (4 * C_new * (2 * ε3 ^ 2))) :=
            Finset.sum_le_sum hterm
        _ = ((k : ℕ) : ℝ) *
              Real.sqrt (4 * (1 + (S.C_cut / (r_mid - r_lo)) ^ 2) * (4 * C_new * (2 * ε3 ^ 2))) := by
            simp only [Finset.sum_const, Finset.card_range, hcard, nsmul_eq_mul]
        _ ≤ B_new := le_max_right _ _

end BootstrapHigh

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckCylReg
