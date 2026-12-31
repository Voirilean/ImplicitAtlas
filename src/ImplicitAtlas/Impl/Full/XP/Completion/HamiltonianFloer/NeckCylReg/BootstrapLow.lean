import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckCylReg.SetupAndH1

/-!
# Low-Order Regularity Bootstrap: `H¹ → H²`, `H² → H³`, and `C¹` Bound on `[-3/8, 3/8]`

1. `orderL2Sq ξ k r`: sum of `cylIntSq r (pderiv a (k - a) ξ)` over `a ∈ range (k + 1)`.
2. `pderiv_pde_identity`: differentiates the connecting cylinder PDE `a` times in `t` and `b` times
   in `s`, showing `w = pderiv a b ξ` solves `∂_s w + J ∂_t w + A₀(t, ξ) ∂_t w = pdeRhs S ξ a b`.
3. `bootstrap_H2`: `H¹([-7/8, 7/8]) → H²([-3/4, 3/4])` via `perturbed_elliptic_H1`,
   `cylIntL4_cutoff_le`, and `iter_absorb`.
4. `bootstrap_H3`: `H²([-3/4, 3/4]) → H³([-1/2, 1/2])` via `perturbed_elliptic_H1`,
   `cylIntL4_cutoff_le`, `cylIntL6_cutoff_le`, and `iter_absorb`.
5. `bootstrap_C1_Linf`: `H³([-1/2, 1/2]) → L∞([-3/8, 3/8])` bound on `derivSum ξ 1`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckCylReg

open MeasureTheory Filter Topology
open ImplicitAtlas.Full
open scoped RealInnerProductSpace

section CommonTools
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Sum of `L²([-r, r])` squared norms of all order-`k` partial derivatives of `ξ`. -/
def orderL2Sq (ξ : ℝ × ℝ → V) (k : ℕ) (r : ℝ) : ℝ :=
  ∑ a ∈ Finset.range (k + 1), cylIntSq r (pderiv a (k - a) ξ)

lemma orderL2Sq_nonneg (ξ : ℝ × ℝ → V) (k : ℕ) (r : ℝ) : 0 ≤ orderL2Sq ξ k r :=
  Finset.sum_nonneg fun _ _ => cylIntSq_nonneg r _

lemma cylIntSq_pderiv_le_orderL2Sq (ξ : ℝ × ℝ → V) {a b : ℕ} (r : ℝ) :
    cylIntSq r (pderiv a b ξ) ≤ orderL2Sq ξ (a + b) r := by
  unfold orderL2Sq
  have hmem : a ∈ Finset.range (a + b + 1) := Finset.mem_range.mpr (by omega)
  have h1 := Finset.single_le_sum (f := fun i => cylIntSq r (pderiv i (a + b - i) ξ))
    (fun _ _ => cylIntSq_nonneg r _) hmem
  dsimp only at h1
  rwa [Nat.add_sub_cancel_left] at h1

lemma orderL2Sq_mono {ξ : ℝ × ℝ → V} (hξ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ)
    (k : ℕ) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h12 : r₁ ≤ r₂) :
    orderL2Sq ξ k r₁ ≤ orderL2Sq ξ k r₂ :=
  Finset.sum_le_sum fun a _ => cylIntSq_mono hr₁ h12 (contDiff_pderiv hξ a (k - a)).continuous

lemma pderiv_zero_zero (f : ℝ × ℝ → V) : pderiv 0 0 f = f := rfl
lemma pderiv_one_zero (f : ℝ × ℝ → V) : pderiv 1 0 f = dt f := rfl
lemma pderiv_zero_one (f : ℝ × ℝ → V) : pderiv 0 1 f = ds f := rfl

lemma derivSum_one_eq (ξ : ℝ × ℝ → V) (p : ℝ × ℝ) :
    derivSum ξ 1 p = ‖ds ξ p‖ + ‖dt ξ p‖ := by
  simp only [derivSum, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.sub_zero, Nat.sub_self, pderiv_zero_one, pderiv_one_zero]

lemma orderL2Sq_zero (ξ : ℝ × ℝ → V) (r : ℝ) : orderL2Sq ξ 0 r = cylIntSq r ξ := by
  simp only [orderL2Sq, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.sub_self, pderiv_zero_zero]

lemma orderL2Sq_one (ξ : ℝ × ℝ → V) (r : ℝ) :
    orderL2Sq ξ 1 r = cylIntSq r (ds ξ) + cylIntSq r (dt ξ) := by
  simp only [orderL2Sq, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.sub_zero, Nat.sub_self, pderiv_zero_one, pderiv_one_zero]

lemma orderL2Sq_succ_le {ξ : ℝ × ℝ → V} (hξ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ)
    (k : ℕ) (r : ℝ) :
    orderL2Sq ξ (k + 1) r ≤
      ∑ a ∈ Finset.range (k + 1),
        (cylIntSq r (ds (pderiv a (k - a) ξ)) + cylIntSq r (dt (pderiv a (k - a) ξ))) := by
  unfold orderL2Sq
  rw [Finset.sum_range_succ']
  simp only [Nat.sub_zero, Nat.add_sub_add_right]
  have h0 : cylIntSq r (pderiv 0 (k + 1) ξ) ≤
      ∑ a ∈ Finset.range (k + 1), cylIntSq r (ds (pderiv a (k - a) ξ)) := by
    have hmem : (0 : ℕ) ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.succ_pos k)
    have h1 := Finset.single_le_sum (f := fun a => cylIntSq r (ds (pderiv a (k - a) ξ)))
      (fun _ _ => cylIntSq_nonneg r _) hmem
    simpa [pderiv] using h1
  have hrest : ∑ a ∈ Finset.range (k + 1), cylIntSq r (pderiv (a + 1) (k - a) ξ) =
      ∑ a ∈ Finset.range (k + 1), cylIntSq r (dt (pderiv a (k - a) ξ)) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [pderiv_succ_left hξ a (k - a)]
  rw [Finset.sum_add_distrib, hrest]
  linarith only [h0]

lemma cylInt_derivSum_sq_le {ξ : ℝ × ℝ → V} (hξ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ)
    (k : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ∫ s in (-r)..r, ∫ t in (0 : ℝ)..1, derivSum ξ k (t, s) ^ 2 ≤
      ((k + 1 : ℕ) : ℝ) * orderL2Sq ξ k r := by
  have hpt : ∀ s ∈ Set.Icc (-r) r, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      derivSum ξ k (t, s) ^ 2 ≤
        ((k + 1 : ℕ) : ℝ) * ∑ a ∈ Finset.range (k + 1), ‖pderiv a (k - a) ξ (t, s)‖ ^ 2 := by
    intro s _ t _
    unfold derivSum
    simpa [Finset.card_range] using
      _root_.sq_sum_le_card_mul_sum_sq (s := Finset.range (k + 1)) (f := fun a => ‖pderiv a (k - a) ξ (t, s)‖)
  have hcontL : Continuous (fun p : ℝ × ℝ => derivSum ξ k p ^ 2) :=
    (continuous_finset_sum _ fun a _ => (contDiff_pderiv hξ a (k - a)).continuous.norm).pow 2
  have hcontR : Continuous (fun p : ℝ × ℝ =>
      ((k + 1 : ℕ) : ℝ) * ∑ a ∈ Finset.range (k + 1), ‖pderiv a (k - a) ξ p‖ ^ 2) :=
    continuous_const.mul (continuous_finset_sum _ fun a _ => (contDiff_pderiv hξ a (k - a)).continuous.norm.pow 2)
  have hmono : ∫ s in (-r)..r, ∫ t in (0 : ℝ)..1, derivSum ξ k (t, s) ^ 2 ≤
      ∫ s in (-r)..r, ∫ t in (0 : ℝ)..1,
        ((k + 1 : ℕ) : ℝ) * ∑ a ∈ Finset.range (k + 1), ‖pderiv a (k - a) ξ (t, s)‖ ^ 2 := by
    refine intervalIntegral.integral_mono_on (by linarith only [hr])
      ((continuous_param_integral hcontL).intervalIntegrable _ _)
      ((continuous_param_integral hcontR).intervalIntegrable _ _) fun s hs =>
      intervalIntegral.integral_mono_on zero_le_one
        ((hcontL.comp (continuous_id.prod_mk continuous_const)).intervalIntegrable 0 1)
        ((hcontR.comp (continuous_id.prod_mk continuous_const)).intervalIntegrable 0 1) fun t ht =>
        hpt s hs t ht
  refine hmono.trans_eq ?_
  simp_rw [intervalIntegral.integral_const_mul]
  congr 1
  have hinner : ∀ s : ℝ, ∫ t in (0 : ℝ)..1, ∑ a ∈ Finset.range (k + 1), ‖pderiv a (k - a) ξ (t, s)‖ ^ 2 =
      ∑ a ∈ Finset.range (k + 1), ∫ t in (0 : ℝ)..1, ‖pderiv a (k - a) ξ (t, s)‖ ^ 2 := fun s =>
    intervalIntegral.integral_finset_sum fun a _ =>
      (((contDiff_pderiv hξ a (k - a)).continuous.norm.pow 2).comp
        (continuous_id.prod_mk continuous_const)).intervalIntegrable 0 1
  simp_rw [hinner]
  rw [intervalIntegral.integral_finset_sum fun a _ =>
    (continuous_param_integral ((contDiff_pderiv hξ a (k - a)).continuous.norm.pow 2)).intervalIntegrable (-r) r]
  unfold orderL2Sq
  refine Finset.sum_congr rfl fun a _ => (cylIntSq_eq_interval hr _).symm

lemma cylL2Sq_le_two_mul_sq {ξ : ℝ × ℝ → V} (hξ : Continuous ξ) {ε : ℝ} (hε : 0 ≤ ε)
    (hsmall : ∀ t s, |s| ≤ 1 → ‖ξ (t, s)‖ < ε) :
    cylL2Sq ξ ≤ 2 * ε ^ 2 := by
  have hpt : ∀ t s, |s| ≤ 1 → ‖ξ (t, s)‖ ^ 2 ≤ ε ^ 2 := fun t s hs =>
    pow_le_pow_left₀ (norm_nonneg _) (hsmall t s hs).le 2
  have h1 := cylIntSq_le_of_pointwise zero_le_one hξ continuous_const hpt
  refine h1.trans_eq ?_
  simp only [intervalIntegral.integral_const, smul_eq_mul]; ring

/-! ### Differentiated PDE of arbitrary order `(a, b)` -/

/-- The right-hand side `R_{a,b}` obtained by applying `pderiv a b` to the connecting cylinder PDE
and moving all commutator terms (where `J` or `A₀(·, ξ)` is differentiated at least once) to the RHS. -/
def pdeRhs {J Γ A Q} (S : CylSetup V J Γ A Q) (ξ : ℝ × ℝ → V) (a b : ℕ) : ℝ × ℝ → V :=
  let R0 : ℝ × ℝ → V := fun p =>
    -(J p.1 (Γ p.1 (ξ p)) + S.A₀ (p.1, ξ p) (Γ p.1 (ξ p)) + S.Q₀ (p.1, ξ p))
  fun p =>
    pderiv a b R0 p
    - (∑ c ∈ Finset.range a,
        ((a.choose (c + 1) : ℕ) : ℝ) •
          (iteratedDeriv (c + 1) J p.1) (pderiv (a - (c + 1)) b (dt ξ) p))
    - (∑ c ∈ Finset.range (a + 1), ∑ d ∈ Finset.range (b + 1),
        if c = 0 ∧ d = 0 then (0 : V)
        else ((a.choose c * b.choose d : ℕ) : ℝ) •
          (pderiv c d (fun q => S.A₀ (q.1, ξ q)) p) (pderiv (a - c) (b - d) (dt ξ) p))

lemma contDiff_pdeRhs {J Γ A Q} (S : CylSetup V J Γ A Q) {ξ : ℝ × ℝ → V}
    (hξ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ) (a b : ℕ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (pdeRhs S ξ a b) := by
  unfold pdeRhs
  have hΓξ := ((contDiff_top_to_infty S.hΓcd).comp contDiff_fst).clm_apply hξ
  have hAξ := S.A₀_contDiff.comp (contDiff_fst.prod hξ)
  have hR0 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun p => -(J p.1 (Γ p.1 (ξ p)) + S.A₀ (p.1, ξ p) (Γ p.1 (ξ p)) + S.Q₀ (p.1, ξ p))) :=
    ((((contDiff_top_to_infty S.hJcd).comp contDiff_fst).clm_apply hΓξ).add
      (hAξ.clm_apply hΓξ)).add (S.Q₀_contDiff.comp (contDiff_fst.prod hξ)) |>.neg
  have h1 := contDiff_pderiv hR0 a b
  have h2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p => ∑ c ∈ Finset.range a,
      ((a.choose (c + 1) : ℕ) : ℝ) •
        (iteratedDeriv (c + 1) J p.1) (pderiv (a - (c + 1)) b (dt ξ) p)) :=
    ContDiff.sum fun c _ =>
      (((contDiff_iteratedDeriv_infty (contDiff_top_to_infty S.hJcd) (c + 1)).comp contDiff_fst).clm_apply
        (contDiff_pderiv (contDiff_dt hξ) (a - (c + 1)) b)).const_smul _
  have h3 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p => ∑ c ∈ Finset.range (a + 1),
      ∑ d ∈ Finset.range (b + 1),
        if c = 0 ∧ d = 0 then (0 : V)
        else ((a.choose c * b.choose d : ℕ) : ℝ) •
          (pderiv c d (fun q => S.A₀ (q.1, ξ q)) p) (pderiv (a - c) (b - d) (dt ξ) p)) :=
    ContDiff.sum fun c _ => ContDiff.sum fun d _ => by
      by_cases hcd : c = 0 ∧ d = 0
      · simp only [hcd, and_self, ↓reduceIte]; exact contDiff_const
      · simp only [hcd, ↓reduceIte]
        exact ((contDiff_pderiv hAξ c d).clm_apply
          (contDiff_pderiv (contDiff_dt hξ) (a - c) (b - d))).const_smul _
  exact (h1.sub h2).sub h3

theorem pderiv_pde_identity {J Γ A Q} (S : CylSetup V J Γ A Q) {ξ : ℝ × ℝ → V}
    (hξ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ)
    (hξeq : AN.ConnectingCylinderEquation J Γ A Q ξ) (a b : ℕ) (t s : ℝ) :
    ds (pderiv a b ξ) (t, s) + J t (dt (pderiv a b ξ) (t, s)) +
      A t 0 (ξ (t, s)) (dt (pderiv a b ξ) (t, s)) = pdeRhs S ξ a b (t, s) := by
  let R0 : ℝ × ℝ → V := fun p =>
    -(J p.1 (Γ p.1 (ξ p)) + S.A₀ (p.1, ξ p) (Γ p.1 (ξ p)) + S.Q₀ (p.1, ξ p))
  have hfun_eq : (fun p : ℝ × ℝ => ds ξ p + J p.1 (dt ξ p) + S.A₀ (p.1, ξ p) (dt ξ p)) = R0 := by
    ext ⟨t', s'⟩; exact pde_split S hξeq t' s'
  have hds_cd := contDiff_ds hξ
  have hdt_cd := contDiff_dt hξ
  have hJdt_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ => J p.1 (dt ξ p)) :=
    ((contDiff_top_to_infty S.hJcd).comp contDiff_fst).clm_apply hdt_cd
  have hAξ_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ => S.A₀ (p.1, ξ p)) :=
    S.A₀_contDiff.comp (contDiff_fst.prod hξ)
  have hAdt_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ => S.A₀ (p.1, ξ p) (dt ξ p)) :=
    hAξ_cd.clm_apply hdt_cd
  have hpd := congrArg (fun f => pderiv a b f (t, s)) hfun_eq
  dsimp only at hpd
  rw [pderiv_add (hds_cd.add hJdt_cd) hAdt_cd, pderiv_add hds_cd hJdt_cd] at hpd
  dsimp only at hpd
  -- Term 1: `pderiv a b (ds ξ) = ds (pderiv a b ξ)`
  have ht1 : pderiv a b (ds ξ) (t, s) = ds (pderiv a b ξ) (t, s) := by
    rw [pderiv_ds hξ a b]; rfl
  -- Term 2: `pderiv a b (J (dt ξ))`
  have ht2 : pderiv a b (fun p => J p.1 (dt ξ p)) (t, s) =
      J t (dt (pderiv a b ξ) (t, s)) +
      ∑ c ∈ Finset.range a, ((a.choose (c + 1) : ℕ) : ℝ) •
        (iteratedDeriv (c + 1) J t) (pderiv (a - (c + 1)) b (dt ξ) (t, s)) := by
    rw [pderiv_clm_fst_apply (contDiff_top_to_infty S.hJcd) hdt_cd a b (t, s),
      Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, one_smul, iteratedDeriv_zero, Nat.sub_zero,
      pderiv_dt hξ a b, pderiv_succ_left hξ a b, add_comm]
  -- Term 3: `pderiv a b (A₀(ξ) (dt ξ))`
  have ht3 : pderiv a b (fun p => S.A₀ (p.1, ξ p) (dt ξ p)) (t, s) =
      A t 0 (ξ (t, s)) (dt (pderiv a b ξ) (t, s)) +
      ∑ c ∈ Finset.range (a + 1), ∑ d ∈ Finset.range (b + 1),
        if c = 0 ∧ d = 0 then (0 : V)
        else ((a.choose c * b.choose d : ℕ) : ℝ) •
          (pderiv c d (fun q => S.A₀ (q.1, ξ q)) (t, s)) (pderiv (a - c) (b - d) (dt ξ) (t, s)) := by
    rw [pderiv_clm_apply hAξ_cd hdt_cd a b (t, s)]
    rw [Finset.sum_range_succ' (f := fun c => ∑ d ∈ Finset.range (b + 1),
      ((a.choose c * b.choose d : ℕ) : ℝ) •
        (pderiv c d (fun q => S.A₀ (q.1, ξ q)) (t, s)) (pderiv (a - c) (b - d) (dt ξ) (t, s)))]
    rw [Finset.sum_range_succ' (f := fun d =>
      ((a.choose 0 * b.choose d : ℕ) : ℝ) •
        (pderiv 0 d (fun q => S.A₀ (q.1, ξ q)) (t, s)) (pderiv (a - 0) (b - d) (dt ξ) (t, s)))]
    conv_rhs =>
      rw [Finset.sum_range_succ' (f := fun c => ∑ d ∈ Finset.range (b + 1),
        if c = 0 ∧ d = 0 then (0 : V)
        else ((a.choose c * b.choose d : ℕ) : ℝ) •
          (pderiv c d (fun q => S.A₀ (q.1, ξ q)) (t, s)) (pderiv (a - c) (b - d) (dt ξ) (t, s)))]
      rw [Finset.sum_range_succ' (f := fun d =>
        if (0 : ℕ) = 0 ∧ d = 0 then (0 : V)
        else ((a.choose 0 * b.choose d : ℕ) : ℝ) •
          (pderiv 0 d (fun q => S.A₀ (q.1, ξ q)) (t, s)) (pderiv (a - 0) (b - d) (dt ξ) (t, s)))]
    simp only [Nat.choose_zero_right, mul_one, Nat.cast_one, one_smul, Nat.sub_zero,
      Nat.succ_ne_zero, false_and, and_false, and_self, ↓reduceIte, add_zero, pderiv_dt hξ a b,
      pderiv_succ_left hξ a b, pderiv_zero_zero]
    simp only [CylSetup.A₀]
    abel
  rw [ht1, ht2, ht3] at hpd
  unfold pdeRhs
  rw [← hpd]
  abel

/-! ### Explicit low-order composition bounds (`a + b = 1` and `a + b = 2`) -/

lemma pderiv_comp_ord1 {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : ℝ × V → W} (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F)
    {r₀ M : ℝ} (hMnn : 0 ≤ M)
    (hM : ∀ t v, ‖v‖ < r₀ → ‖iteratedFDeriv ℝ 1 F (t, v)‖ ≤ M)
    {ξ : ℝ × ℝ → V} (hξ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ)
    {p : ℝ × ℝ} (hsmall : ‖ξ p‖ < r₀) {a b : ℕ} (hab : a + b = 1) :
    ‖pderiv a b (fun q => F (q.1, ξ q)) p‖ ≤ M * (1 + derivSum ξ 1 p) := by
  have h1 : ‖d1 F (p.1, ξ p)‖ ≤ M := by
    have h0 := norm_iteratedFDeriv_d1_le hF 0 (p.1, ξ p)
    rw [norm_iteratedFDeriv_zero] at h0
    exact h0.trans (hM p.1 (ξ p) hsmall)
  have h2 : ‖d2 F (p.1, ξ p)‖ ≤ M := by
    have h0 := norm_iteratedFDeriv_d2_le hF 0 (p.1, ξ p)
    rw [norm_iteratedFDeriv_zero] at h0
    exact h0.trans (hM p.1 (ξ p) hsmall)
  have hdt : ‖dt ξ p‖ ≤ derivSum ξ 1 p := by
    simpa [pderiv] using norm_pderiv_le_derivSum ξ (a := 1) (b := 0) p
  have hds : ‖ds ξ p‖ ≤ derivSum ξ 1 p := by
    simpa [pderiv] using norm_pderiv_le_derivSum ξ (a := 0) (b := 1) p
  have hcases : (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · change ‖dt (fun q => F (q.1, ξ q)) p‖ ≤ _
    rw [dt_comp_xi hF hξ p]
    have hb := (ContinuousLinearMap.le_opNorm (d2 F (p.1, ξ p)) (dt ξ p)).trans
      (mul_le_mul h2 hdt (norm_nonneg _) hMnn)
    exact (norm_add_le _ _).trans (by nlinarith only [h1, hb])
  · change ‖ds (fun q => F (q.1, ξ q)) p‖ ≤ _
    rw [ds_comp_xi hF hξ p]
    have hb := (ContinuousLinearMap.le_opNorm (d2 F (p.1, ξ p)) (ds ξ p)).trans
      (mul_le_mul h2 hds (norm_nonneg _) hMnn)
    exact hb.trans (by nlinarith only [hMnn])

lemma pderiv_comp_ord1_zero {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : ℝ × V → W} (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F)
    (h0 : ∀ t, F (t, 0) = 0)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hMnn : 0 ≤ M)
    (hM1 : ∀ t v, ‖v‖ < r₀ → ‖iteratedFDeriv ℝ 1 F (t, v)‖ ≤ M)
    (hM2 : ∀ t v, ‖v‖ < r₀ → ‖iteratedFDeriv ℝ 2 F (t, v)‖ ≤ M)
    {ξ : ℝ × ℝ → V} (hξ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ)
    {p : ℝ × ℝ} (hsmall : ‖ξ p‖ < r₀) {a b : ℕ} (hab : a + b = 1) :
    ‖pderiv a b (fun q => F (q.1, ξ q)) p‖ ≤ M * (‖ξ p‖ + derivSum ξ 1 p) := by
  have h1 : ‖d1 F (p.1, ξ p)‖ ≤ M * ‖ξ p‖ :=
    norm_F_le_of_zero (contDiff_d1 hF) (d1_zero_of_zero hF h0) hr₀
      (fun t v hv => (norm_iteratedFDeriv_d1_le hF 1 (t, v)).trans (hM2 t v hv)) p.1 hsmall
  have h2 : ‖d2 F (p.1, ξ p)‖ ≤ M := by
    have h0' := norm_iteratedFDeriv_d2_le hF 0 (p.1, ξ p)
    rw [norm_iteratedFDeriv_zero] at h0'
    exact h0'.trans (hM1 p.1 (ξ p) hsmall)
  have hdt : ‖dt ξ p‖ ≤ derivSum ξ 1 p := by
    simpa [pderiv] using norm_pderiv_le_derivSum ξ (a := 1) (b := 0) p
  have hds : ‖ds ξ p‖ ≤ derivSum ξ 1 p := by
    simpa [pderiv] using norm_pderiv_le_derivSum ξ (a := 0) (b := 1) p
  have hcases : (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · change ‖dt (fun q => F (q.1, ξ q)) p‖ ≤ _
    rw [dt_comp_xi hF hξ p]
    have hb := (ContinuousLinearMap.le_opNorm (d2 F (p.1, ξ p)) (dt ξ p)).trans
      (mul_le_mul h2 hdt (norm_nonneg _) hMnn)
    exact (norm_add_le _ _).trans (by nlinarith only [h1, hb])
  · change ‖ds (fun q => F (q.1, ξ q)) p‖ ≤ _
    rw [ds_comp_xi hF hξ p]
    have hb := (ContinuousLinearMap.le_opNorm (d2 F (p.1, ξ p)) (ds ξ p)).trans
      (mul_le_mul h2 hds (norm_nonneg _) hMnn)
    have hnn : 0 ≤ M * ‖ξ p‖ := mul_nonneg hMnn (norm_nonneg _)
    exact hb.trans (by nlinarith only [hnn])

lemma pderiv_comp_ord2 {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : ℝ × V → W} (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F)
    {r₀ M : ℝ} (hMnn : 0 ≤ M)
    (hM1 : ∀ t v, ‖v‖ < r₀ → ‖iteratedFDeriv ℝ 1 F (t, v)‖ ≤ M)
    (hM2 : ∀ t v, ‖v‖ < r₀ → ‖iteratedFDeriv ℝ 2 F (t, v)‖ ≤ M)
    {ξ : ℝ × ℝ → V} (hξ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ)
    {p : ℝ × ℝ} (hsmall : ‖ξ p‖ < r₀) {a b : ℕ} (hab : a + b = 2) :
    ‖pderiv a b (fun q => F (q.1, ξ q)) p‖ ≤
      2 * M * (1 + derivSum ξ 1 p + derivSum ξ 1 p ^ 2 + derivSum ξ 2 p) := by
  have hd2_le : ‖d2 F (p.1, ξ p)‖ ≤ M := by
    have h0 := norm_iteratedFDeriv_d2_le hF 0 (p.1, ξ p)
    rw [norm_iteratedFDeriv_zero] at h0
    exact h0.trans (hM1 p.1 (ξ p) hsmall)
  have hd1d1_le : ‖d1 (d1 F) (p.1, ξ p)‖ ≤ M := by
    have h0 := (norm_iteratedFDeriv_d1_le (contDiff_d1 hF) 0 (p.1, ξ p)).trans
      (norm_iteratedFDeriv_d1_le hF 1 (p.1, ξ p))
    rw [norm_iteratedFDeriv_zero] at h0
    exact h0.trans (hM2 p.1 (ξ p) hsmall)
  have hd2d1_le : ‖d2 (d1 F) (p.1, ξ p)‖ ≤ M := by
    have h0 := (norm_iteratedFDeriv_d2_le (contDiff_d1 hF) 0 (p.1, ξ p)).trans
      (norm_iteratedFDeriv_d1_le hF 1 (p.1, ξ p))
    rw [norm_iteratedFDeriv_zero] at h0
    exact h0.trans (hM2 p.1 (ξ p) hsmall)
  have hd1d2_le : ‖d1 (d2 F) (p.1, ξ p)‖ ≤ M := by
    have h0 := (norm_iteratedFDeriv_d1_le (contDiff_d2 hF) 0 (p.1, ξ p)).trans
      (norm_iteratedFDeriv_d2_le hF 1 (p.1, ξ p))
    rw [norm_iteratedFDeriv_zero] at h0
    exact h0.trans (hM2 p.1 (ξ p) hsmall)
  have hd2d2_le : ‖d2 (d2 F) (p.1, ξ p)‖ ≤ M := by
    have h0 := (norm_iteratedFDeriv_d2_le (contDiff_d2 hF) 0 (p.1, ξ p)).trans
      (norm_iteratedFDeriv_d2_le hF 1 (p.1, ξ p))
    rw [norm_iteratedFDeriv_zero] at h0
    exact h0.trans (hM2 p.1 (ξ p) hsmall)
  set D1 := derivSum ξ 1 p
  set D2 := derivSum ξ 2 p
  have hD1nn : 0 ≤ D1 := derivSum_nonneg ξ 1 p
  have hD2nn : 0 ≤ D2 := derivSum_nonneg ξ 2 p
  have hdt : ‖dt ξ p‖ ≤ D1 := by simpa [pderiv] using norm_pderiv_le_derivSum ξ (a := 1) (b := 0) p
  have hds : ‖ds ξ p‖ ≤ D1 := by simpa [pderiv] using norm_pderiv_le_derivSum ξ (a := 0) (b := 1) p
  have hdtt : ‖dt (dt ξ) p‖ ≤ D2 := by simpa [pderiv] using norm_pderiv_le_derivSum ξ (a := 2) (b := 0) p
  have hdst : ‖ds (dt ξ) p‖ ≤ D2 := by simpa [pderiv] using norm_pderiv_le_derivSum ξ (a := 1) (b := 1) p
  have hdss : ‖ds (ds ξ) p‖ ≤ D2 := by simpa [pderiv] using norm_pderiv_le_derivSum ξ (a := 0) (b := 2) p
  have hd1_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q => d1 F (q.1, ξ q)) :=
    (contDiff_d1 hF).comp (contDiff_fst.prod hξ)
  have hd2_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q => d2 F (q.1, ξ q)) :=
    (contDiff_d2 hF).comp (contDiff_fst.prod hξ)
  have hcases : (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 1) ∨ (a = 0 ∧ b = 2) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · change ‖dt (dt (fun q => F (q.1, ξ q))) p‖ ≤ _
    have hfun : dt (fun q => F (q.1, ξ q)) = fun q => d1 F (q.1, ξ q) + d2 F (q.1, ξ q) (dt ξ q) :=
      funext fun q => dt_comp_xi hF hξ q
    rw [hfun, dt_add hd1_cd (hd2_cd.clm_apply (contDiff_dt hξ)) p,
      dt_comp_xi (contDiff_d1 hF) hξ p, dt_clm_apply hd2_cd (contDiff_dt hξ) p,
      dt_comp_xi (contDiff_d2 hF) hξ p, ContinuousLinearMap.add_apply]
    have b1 : ‖d2 (d1 F) (p.1, ξ p) (dt ξ p)‖ ≤ M * D1 :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hd2d1_le hdt (norm_nonneg _) hMnn)
    have b2 : ‖d1 (d2 F) (p.1, ξ p) (dt ξ p)‖ ≤ M * D1 :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hd1d2_le hdt (norm_nonneg _) hMnn)
    have b3 : ‖(d2 (d2 F) (p.1, ξ p) (dt ξ p)) (dt ξ p)‖ ≤ M * D1 ^ 2 := by
      have h3a := (ContinuousLinearMap.le_opNorm (d2 (d2 F) (p.1, ξ p)) (dt ξ p)).trans
        (mul_le_mul hd2d2_le hdt (norm_nonneg _) hMnn)
      have h3b := (ContinuousLinearMap.le_opNorm _ (dt ξ p)).trans
        (mul_le_mul h3a hdt (norm_nonneg _) (mul_nonneg hMnn hD1nn))
      linarith only [h3b, show M * D1 * D1 = M * D1 ^ 2 by ring]
    have b4 : ‖d2 F (p.1, ξ p) (dt (dt ξ) p)‖ ≤ M * D2 :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hd2_le hdtt (norm_nonneg _) hMnn)
    have t1 := norm_add_le (d1 (d1 F) (p.1, ξ p) + d2 (d1 F) (p.1, ξ p) (dt ξ p))
      (d1 (d2 F) (p.1, ξ p) (dt ξ p) + (d2 (d2 F) (p.1, ξ p) (dt ξ p)) (dt ξ p) + d2 F (p.1, ξ p) (dt (dt ξ) p))
    have t2 := norm_add_le (d1 (d1 F) (p.1, ξ p)) (d2 (d1 F) (p.1, ξ p) (dt ξ p))
    have t3 := norm_add_le (d1 (d2 F) (p.1, ξ p) (dt ξ p) + (d2 (d2 F) (p.1, ξ p) (dt ξ p)) (dt ξ p))
      (d2 F (p.1, ξ p) (dt (dt ξ) p))
    have t4 := norm_add_le (d1 (d2 F) (p.1, ξ p) (dt ξ p)) ((d2 (d2 F) (p.1, ξ p) (dt ξ p)) (dt ξ p))
    nlinarith only [t1, t2, t3, t4, hd1d1_le, b1, b2, b3, b4, hMnn, hD1nn, hD2nn, sq_nonneg D1]
  · change ‖ds (dt (fun q => F (q.1, ξ q))) p‖ ≤ _
    have hfun : dt (fun q => F (q.1, ξ q)) = fun q => d1 F (q.1, ξ q) + d2 F (q.1, ξ q) (dt ξ q) :=
      funext fun q => dt_comp_xi hF hξ q
    rw [hfun, ds_add hd1_cd (hd2_cd.clm_apply (contDiff_dt hξ)) p,
      ds_comp_xi (contDiff_d1 hF) hξ p, ds_clm_apply hd2_cd (contDiff_dt hξ) p,
      ds_comp_xi (contDiff_d2 hF) hξ p]
    have b1 : ‖d2 (d1 F) (p.1, ξ p) (ds ξ p)‖ ≤ M * D1 :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hd2d1_le hds (norm_nonneg _) hMnn)
    have b2 : ‖(d2 (d2 F) (p.1, ξ p) (ds ξ p)) (dt ξ p)‖ ≤ M * D1 ^ 2 := by
      have h2a := (ContinuousLinearMap.le_opNorm (d2 (d2 F) (p.1, ξ p)) (ds ξ p)).trans
        (mul_le_mul hd2d2_le hds (norm_nonneg _) hMnn)
      have h2b := (ContinuousLinearMap.le_opNorm _ (dt ξ p)).trans
        (mul_le_mul h2a hdt (norm_nonneg _) (mul_nonneg hMnn hD1nn))
      linarith only [h2b, show M * D1 * D1 = M * D1 ^ 2 by ring]
    have b3 : ‖d2 F (p.1, ξ p) (ds (dt ξ) p)‖ ≤ M * D2 :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hd2_le hdst (norm_nonneg _) hMnn)
    have t1 := norm_add_le (d2 (d1 F) (p.1, ξ p) (ds ξ p))
      ((d2 (d2 F) (p.1, ξ p) (ds ξ p)) (dt ξ p) + d2 F (p.1, ξ p) (ds (dt ξ) p))
    have t2 := norm_add_le ((d2 (d2 F) (p.1, ξ p) (ds ξ p)) (dt ξ p)) (d2 F (p.1, ξ p) (ds (dt ξ) p))
    nlinarith only [t1, t2, b1, b2, b3, hMnn, hD1nn, hD2nn, sq_nonneg D1]
  · change ‖ds (ds (fun q => F (q.1, ξ q))) p‖ ≤ _
    have hfun : ds (fun q => F (q.1, ξ q)) = fun q => d2 F (q.1, ξ q) (ds ξ q) :=
      funext fun q => ds_comp_xi hF hξ q
    rw [hfun, ds_clm_apply hd2_cd (contDiff_ds hξ) p, ds_comp_xi (contDiff_d2 hF) hξ p]
    have b1 : ‖(d2 (d2 F) (p.1, ξ p) (ds ξ p)) (ds ξ p)‖ ≤ M * D1 ^ 2 := by
      have h1a := (ContinuousLinearMap.le_opNorm (d2 (d2 F) (p.1, ξ p)) (ds ξ p)).trans
        (mul_le_mul hd2d2_le hds (norm_nonneg _) hMnn)
      have h1b := (ContinuousLinearMap.le_opNorm _ (ds ξ p)).trans
        (mul_le_mul h1a hds (norm_nonneg _) (mul_nonneg hMnn hD1nn))
      linarith only [h1b, show M * D1 * D1 = M * D1 ^ 2 by ring]
    have b2 : ‖d2 F (p.1, ξ p) (ds (ds ξ) p)‖ ≤ M * D2 :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hd2_le hdss (norm_nonneg _) hMnn)
    have t1 := norm_add_le ((d2 (d2 F) (p.1, ξ p) (ds ξ p)) (ds ξ p)) (d2 F (p.1, ξ p) (ds (ds ξ) p))
    nlinarith only [t1, b1, b2, hMnn, hD1nn, hD2nn, sq_nonneg D1]

lemma pderiv_comp_ord2_zero {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : ℝ × V → W} (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F)
    (h0 : ∀ t, F (t, 0) = 0)
    {r₀ M : ℝ} (hr₀ : 0 < r₀) (hMnn : 0 ≤ M)
    (hM1 : ∀ t v, ‖v‖ < r₀ → ‖iteratedFDeriv ℝ 1 F (t, v)‖ ≤ M)
    (hM2 : ∀ t v, ‖v‖ < r₀ → ‖iteratedFDeriv ℝ 2 F (t, v)‖ ≤ M)
    (hM3 : ∀ t v, ‖v‖ < r₀ → ‖iteratedFDeriv ℝ 3 F (t, v)‖ ≤ M)
    {ξ : ℝ × ℝ → V} (hξ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ)
    {p : ℝ × ℝ} (hsmall : ‖ξ p‖ < r₀) {a b : ℕ} (hab : a + b = 2) :
    ‖pderiv a b (fun q => F (q.1, ξ q)) p‖ ≤
      2 * M * (‖ξ p‖ + derivSum ξ 1 p + derivSum ξ 1 p ^ 2 + derivSum ξ 2 p) := by
  have hd2_le : ‖d2 F (p.1, ξ p)‖ ≤ M := by
    have h0' := norm_iteratedFDeriv_d2_le hF 0 (p.1, ξ p)
    rw [norm_iteratedFDeriv_zero] at h0'
    exact h0'.trans (hM1 p.1 (ξ p) hsmall)
  have hd1d1_le : ‖d1 (d1 F) (p.1, ξ p)‖ ≤ M * ‖ξ p‖ :=
    norm_F_le_of_zero (contDiff_d1 (contDiff_d1 hF))
      (d1_zero_of_zero (contDiff_d1 hF) (d1_zero_of_zero hF h0)) hr₀
      (fun t v hv => ((norm_iteratedFDeriv_d1_le (contDiff_d1 hF) 1 (t, v)).trans
        (norm_iteratedFDeriv_d1_le hF 2 (t, v))).trans (hM3 t v hv)) p.1 hsmall
  have hd2d1_le : ‖d2 (d1 F) (p.1, ξ p)‖ ≤ M := by
    have h0' := (norm_iteratedFDeriv_d2_le (contDiff_d1 hF) 0 (p.1, ξ p)).trans
      (norm_iteratedFDeriv_d1_le hF 1 (p.1, ξ p))
    rw [norm_iteratedFDeriv_zero] at h0'
    exact h0'.trans (hM2 p.1 (ξ p) hsmall)
  have hd1d2_le : ‖d1 (d2 F) (p.1, ξ p)‖ ≤ M := by
    have h0' := (norm_iteratedFDeriv_d1_le (contDiff_d2 hF) 0 (p.1, ξ p)).trans
      (norm_iteratedFDeriv_d2_le hF 1 (p.1, ξ p))
    rw [norm_iteratedFDeriv_zero] at h0'
    exact h0'.trans (hM2 p.1 (ξ p) hsmall)
  have hd2d2_le : ‖d2 (d2 F) (p.1, ξ p)‖ ≤ M := by
    have h0' := (norm_iteratedFDeriv_d2_le (contDiff_d2 hF) 0 (p.1, ξ p)).trans
      (norm_iteratedFDeriv_d2_le hF 1 (p.1, ξ p))
    rw [norm_iteratedFDeriv_zero] at h0'
    exact h0'.trans (hM2 p.1 (ξ p) hsmall)
  set D1 := derivSum ξ 1 p
  set D2 := derivSum ξ 2 p
  have hD0nn : 0 ≤ ‖ξ p‖ := norm_nonneg _
  have hD1nn : 0 ≤ D1 := derivSum_nonneg ξ 1 p
  have hD2nn : 0 ≤ D2 := derivSum_nonneg ξ 2 p
  have hdt : ‖dt ξ p‖ ≤ D1 := by simpa [pderiv] using norm_pderiv_le_derivSum ξ (a := 1) (b := 0) p
  have hds : ‖ds ξ p‖ ≤ D1 := by simpa [pderiv] using norm_pderiv_le_derivSum ξ (a := 0) (b := 1) p
  have hdtt : ‖dt (dt ξ) p‖ ≤ D2 := by simpa [pderiv] using norm_pderiv_le_derivSum ξ (a := 2) (b := 0) p
  have hdst : ‖ds (dt ξ) p‖ ≤ D2 := by simpa [pderiv] using norm_pderiv_le_derivSum ξ (a := 1) (b := 1) p
  have hdss : ‖ds (ds ξ) p‖ ≤ D2 := by simpa [pderiv] using norm_pderiv_le_derivSum ξ (a := 0) (b := 2) p
  have hd1_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q => d1 F (q.1, ξ q)) :=
    (contDiff_d1 hF).comp (contDiff_fst.prod hξ)
  have hd2_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q => d2 F (q.1, ξ q)) :=
    (contDiff_d2 hF).comp (contDiff_fst.prod hξ)
  have hcases : (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 1) ∨ (a = 0 ∧ b = 2) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · change ‖dt (dt (fun q => F (q.1, ξ q))) p‖ ≤ _
    have hfun : dt (fun q => F (q.1, ξ q)) = fun q => d1 F (q.1, ξ q) + d2 F (q.1, ξ q) (dt ξ q) :=
      funext fun q => dt_comp_xi hF hξ q
    rw [hfun, dt_add hd1_cd (hd2_cd.clm_apply (contDiff_dt hξ)) p,
      dt_comp_xi (contDiff_d1 hF) hξ p, dt_clm_apply hd2_cd (contDiff_dt hξ) p,
      dt_comp_xi (contDiff_d2 hF) hξ p, ContinuousLinearMap.add_apply]
    have b1 : ‖d2 (d1 F) (p.1, ξ p) (dt ξ p)‖ ≤ M * D1 :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hd2d1_le hdt (norm_nonneg _) hMnn)
    have b2 : ‖d1 (d2 F) (p.1, ξ p) (dt ξ p)‖ ≤ M * D1 :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hd1d2_le hdt (norm_nonneg _) hMnn)
    have b3 : ‖(d2 (d2 F) (p.1, ξ p) (dt ξ p)) (dt ξ p)‖ ≤ M * D1 ^ 2 := by
      have h3a := (ContinuousLinearMap.le_opNorm (d2 (d2 F) (p.1, ξ p)) (dt ξ p)).trans
        (mul_le_mul hd2d2_le hdt (norm_nonneg _) hMnn)
      have h3b := (ContinuousLinearMap.le_opNorm _ (dt ξ p)).trans
        (mul_le_mul h3a hdt (norm_nonneg _) (mul_nonneg hMnn hD1nn))
      linarith only [h3b, show M * D1 * D1 = M * D1 ^ 2 by ring]
    have b4 : ‖d2 F (p.1, ξ p) (dt (dt ξ) p)‖ ≤ M * D2 :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hd2_le hdtt (norm_nonneg _) hMnn)
    have t1 := norm_add_le (d1 (d1 F) (p.1, ξ p) + d2 (d1 F) (p.1, ξ p) (dt ξ p))
      (d1 (d2 F) (p.1, ξ p) (dt ξ p) + (d2 (d2 F) (p.1, ξ p) (dt ξ p)) (dt ξ p) + d2 F (p.1, ξ p) (dt (dt ξ) p))
    have t2 := norm_add_le (d1 (d1 F) (p.1, ξ p)) (d2 (d1 F) (p.1, ξ p) (dt ξ p))
    have t3 := norm_add_le (d1 (d2 F) (p.1, ξ p) (dt ξ p) + (d2 (d2 F) (p.1, ξ p) (dt ξ p)) (dt ξ p))
      (d2 F (p.1, ξ p) (dt (dt ξ) p))
    have t4 := norm_add_le (d1 (d2 F) (p.1, ξ p) (dt ξ p)) ((d2 (d2 F) (p.1, ξ p) (dt ξ p)) (dt ξ p))
    nlinarith only [t1, t2, t3, t4, hd1d1_le, b1, b2, b3, b4, hMnn, hD0nn, hD1nn, hD2nn, sq_nonneg D1]
  · change ‖ds (dt (fun q => F (q.1, ξ q))) p‖ ≤ _
    have hfun : dt (fun q => F (q.1, ξ q)) = fun q => d1 F (q.1, ξ q) + d2 F (q.1, ξ q) (dt ξ q) :=
      funext fun q => dt_comp_xi hF hξ q
    rw [hfun, ds_add hd1_cd (hd2_cd.clm_apply (contDiff_dt hξ)) p,
      ds_comp_xi (contDiff_d1 hF) hξ p, ds_clm_apply hd2_cd (contDiff_dt hξ) p,
      ds_comp_xi (contDiff_d2 hF) hξ p]
    have b1 : ‖d2 (d1 F) (p.1, ξ p) (ds ξ p)‖ ≤ M * D1 :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hd2d1_le hds (norm_nonneg _) hMnn)
    have b2 : ‖(d2 (d2 F) (p.1, ξ p) (ds ξ p)) (dt ξ p)‖ ≤ M * D1 ^ 2 := by
      have h2a := (ContinuousLinearMap.le_opNorm (d2 (d2 F) (p.1, ξ p)) (ds ξ p)).trans
        (mul_le_mul hd2d2_le hds (norm_nonneg _) hMnn)
      have h2b := (ContinuousLinearMap.le_opNorm _ (dt ξ p)).trans
        (mul_le_mul h2a hdt (norm_nonneg _) (mul_nonneg hMnn hD1nn))
      linarith only [h2b, show M * D1 * D1 = M * D1 ^ 2 by ring]
    have b3 : ‖d2 F (p.1, ξ p) (ds (dt ξ) p)‖ ≤ M * D2 :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hd2_le hdst (norm_nonneg _) hMnn)
    have t1 := norm_add_le (d2 (d1 F) (p.1, ξ p) (ds ξ p))
      ((d2 (d2 F) (p.1, ξ p) (ds ξ p)) (dt ξ p) + d2 F (p.1, ξ p) (ds (dt ξ) p))
    have t2 := norm_add_le ((d2 (d2 F) (p.1, ξ p) (ds ξ p)) (dt ξ p)) (d2 F (p.1, ξ p) (ds (dt ξ) p))
    nlinarith only [t1, t2, b1, b2, b3, hMnn, hD0nn, hD1nn, hD2nn, sq_nonneg D1]
  · change ‖ds (ds (fun q => F (q.1, ξ q))) p‖ ≤ _
    have hfun : ds (fun q => F (q.1, ξ q)) = fun q => d2 F (q.1, ξ q) (ds ξ q) :=
      funext fun q => ds_comp_xi hF hξ q
    rw [hfun, ds_clm_apply hd2_cd (contDiff_ds hξ) p, ds_comp_xi (contDiff_d2 hF) hξ p]
    have b1 : ‖(d2 (d2 F) (p.1, ξ p) (ds ξ p)) (ds ξ p)‖ ≤ M * D1 ^ 2 := by
      have h1a := (ContinuousLinearMap.le_opNorm (d2 (d2 F) (p.1, ξ p)) (ds ξ p)).trans
        (mul_le_mul hd2d2_le hds (norm_nonneg _) hMnn)
      have h1b := (ContinuousLinearMap.le_opNorm _ (ds ξ p)).trans
        (mul_le_mul h1a hds (norm_nonneg _) (mul_nonneg hMnn hD1nn))
      linarith only [h1b, show M * D1 * D1 = M * D1 ^ 2 by ring]
    have b2 : ‖d2 F (p.1, ξ p) (ds (ds ξ) p)‖ ≤ M * D2 :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hd2_le hdss (norm_nonneg _) hMnn)
    have t1 := norm_add_le ((d2 (d2 F) (p.1, ξ p) (ds ξ p)) (ds ξ p)) (d2 F (p.1, ξ p) (ds (ds ξ) p))
    nlinarith only [t1, b1, b2, hMnn, hD0nn, hD1nn, hD2nn, sq_nonneg D1]

/-! ### Helper: `pderiv` bound for `B(t) (v(t, s))` -/

lemma norm_pderiv_clm_fst_le {B : ℝ → (V →L[ℝ] V)} {MB : ℕ → ℝ}
    (hB : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) B)
    (hMB_nn : ∀ k, 0 ≤ MB k) (hMB : ∀ k t, ‖iteratedDeriv k B t‖ ≤ MB k)
    {v : ℝ × ℝ → V} (hv : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) v)
    (a b : ℕ) (p : ℝ × ℝ) :
    ‖pderiv a b (fun q => B q.1 (v q)) p‖ ≤
      ∑ c ∈ Finset.range (a + 1),
        ((a.choose c : ℕ) : ℝ) * MB c * ‖pderiv (a - c) b v p‖ := by
  rw [pderiv_clm_fst_apply hB hv a b p]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (hMB c p.1) (norm_nonneg _))

/-! ### Stage 2: `H¹ → H²` on `[-3/4, 3/4]` -/

lemma pdeRhs_ord1_bound {J Γ A Q} (S : CylSetup V J Γ A Q) :
    ∃ K2 : ℝ, 0 < K2 ∧
      ∀ {ξ : ℝ × ℝ → V}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ →
        ∀ {p : ℝ × ℝ}, ‖ξ p‖ < S.ub.r₀ → ‖ξ p‖ ≤ 1 →
        ∀ {a b : ℕ}, a + b = 1 →
          ‖pdeRhs S ξ a b p‖ ≤ K2 * (‖ξ p‖ + derivSum ξ 1 p + derivSum ξ 1 p ^ 2) := by
  set M_J : ℝ := 1 + S.MJ_iter 0 + S.MJ_iter 1
  set M_Γ : ℝ := 1 + S.MΓ_iter 0 + S.MΓ_iter 1
  set M_A : ℝ := 1 + S.ub.MA 1
  set M_Q : ℝ := 1 + S.ub.MQ 1 + S.ub.MQ 2
  have hMJ_pos : 0 < M_J := by have := S.hMJ_nn 0; have := S.hMJ_nn 1; positivity
  have hMΓ_pos : 0 < M_Γ := by have := S.hMΓ_nn 0; have := S.hMΓ_nn 1; positivity
  have hMA_pos : 0 < M_A := by have := S.ub.MA_nonneg 1; positivity
  have hMQ_pos : 0 < M_Q := by have := S.ub.MQ_nonneg 1; have := S.ub.MQ_nonneg 2; positivity
  set K2 : ℝ := 4 * M_J * M_Γ + 4 * M_A * M_Γ + M_Q + M_J + 2 * M_A
  refine ⟨K2, by positivity, fun {ξ} hξ {p} hsmall hle1 {a b} hab => ?_⟩
  set D0 := ‖ξ p‖
  set D1 := derivSum ξ 1 p
  have hD0nn : 0 ≤ D0 := norm_nonneg _
  have hD1nn : 0 ≤ D1 := derivSum_nonneg ξ 1 p
  have hdt : ‖dt ξ p‖ ≤ D1 := by simpa only [pderiv_one_zero] using norm_pderiv_le_derivSum ξ (a := 1) (b := 0) p
  have hMJ0 : S.MJ_iter 0 ≤ M_J := by simp only [M_J]; have := S.hMJ_nn 1; linarith
  have hMJ1 : S.MJ_iter 1 ≤ M_J := by simp only [M_J]; have := S.hMJ_nn 0; linarith
  have hMΓ0 : S.MΓ_iter 0 ≤ M_Γ := by simp only [M_Γ]; have := S.hMΓ_nn 1; linarith
  have hMΓ1 : S.MΓ_iter 1 ≤ M_Γ := by simp only [M_Γ]; have := S.hMΓ_nn 0; linarith
  have hMA1 : S.ub.MA 1 ≤ M_A := by simp only [M_A]; linarith
  have hMQ1 : S.ub.MQ 1 ≤ M_Q := by simp only [M_Q]; have := S.ub.MQ_nonneg 2; linarith
  have hMQ2 : S.ub.MQ 2 ≤ M_Q := by simp only [M_Q]; have := S.ub.MQ_nonneg 1; linarith
  -- Step 1: bound `pderiv a b (Γ ξ)` for `a + b ≤ 1`
  have hΓξ_0 : ‖Γ p.1 (ξ p)‖ ≤ M_Γ * D0 := by
    have h0 : ‖Γ p.1‖ ≤ M_Γ := by
      have h := S.hMΓ 0 p.1; rw [iteratedDeriv_zero] at h
      exact h.trans hMΓ0
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right h0 hD0nn)
  have hΓξ_1 : ∀ c d, c + d = 1 → ‖pderiv c d (fun q => Γ q.1 (ξ q)) p‖ ≤ M_Γ * (D0 + D1) := by
    intro c d hcd
    have hb := norm_pderiv_clm_fst_le (contDiff_top_to_infty S.hΓcd) S.hMΓ_nn S.hMΓ hξ c d p
    have hcases : (c = 1 ∧ d = 0) ∨ (c = 0 ∧ d = 1) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero, Nat.sub_self,
        pderiv_zero_zero, pderiv_one_zero] at hb
      rw [pderiv_one_zero]
      have hξeq : ‖ξ p‖ = D0 := rfl
      nlinarith only [hb, hMΓ0, hMΓ1, hdt, hD0nn, hD1nn, S.hMΓ_nn 0, norm_nonneg (dt ξ p), hξeq]
    · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pderiv_zero_one] at hb
      have hds : ‖ds ξ p‖ ≤ D1 := by simpa only [pderiv_zero_one] using norm_pderiv_le_derivSum ξ (a := 0) (b := 1) p
      rw [pderiv_zero_one]
      nlinarith only [hb, hMΓ0, hds, hD0nn, hD1nn, hMΓ_pos, S.hMΓ_nn 0, norm_nonneg (ds ξ p)]
  -- Step 2: bound `pderiv a b (J (Γ ξ))`
  have hJΓξ : ‖pderiv a b (fun q => J q.1 (Γ q.1 (ξ q))) p‖ ≤ 4 * M_J * M_Γ * (D0 + D1) := by
    have hΓcd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q => Γ q.1 (ξ q)) :=
      ((contDiff_top_to_infty S.hΓcd).comp contDiff_fst).clm_apply hξ
    have hb := norm_pderiv_clm_fst_le (contDiff_top_to_infty S.hJcd) S.hMJ_nn S.hMJ hΓcd a b p
    have hcases : (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by omega
    have hMJΓ_nn : 0 ≤ M_J * M_Γ := mul_nonneg hMJ_pos.le hMΓ_pos.le
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero, Nat.sub_self] at hb
      have hp1 := hΓξ_1 1 0 rfl
      have hp0 : ‖pderiv 0 0 (fun q => Γ q.1 (ξ q)) p‖ ≤ M_Γ * D0 := hΓξ_0
      have hb1 : S.MJ_iter 0 * ‖pderiv 1 0 (fun q => Γ q.1 (ξ q)) p‖ ≤ M_J * M_Γ * (D0 + D1) :=
        (mul_le_mul hMJ0 hp1 (norm_nonneg _) hMJ_pos.le).trans_eq (by ring)
      have hb2 : S.MJ_iter 1 * ‖pderiv 0 0 (fun q => Γ q.1 (ξ q)) p‖ ≤ M_J * M_Γ * D0 :=
        (mul_le_mul hMJ1 hp0 (norm_nonneg _) hMJ_pos.le).trans_eq (by ring)
      linarith only [hb, hb1, hb2, mul_nonneg hMJΓ_nn hD0nn, mul_nonneg hMJΓ_nn hD1nn]
    · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self] at hb
      have hp1 := hΓξ_1 0 1 rfl
      have hb1 : S.MJ_iter 0 * ‖pderiv 0 1 (fun q => Γ q.1 (ξ q)) p‖ ≤ M_J * M_Γ * (D0 + D1) :=
        (mul_le_mul hMJ0 hp1 (norm_nonneg _) hMJ_pos.le).trans_eq (by ring)
      linarith only [hb, hb1, mul_nonneg hMJΓ_nn hD0nn, mul_nonneg hMJΓ_nn hD1nn]
  -- Step 3: bound `pderiv a b (A₀(ξ) (Γ ξ))`
  have hAξ_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q => S.A₀ (q.1, ξ q)) :=
    S.A₀_contDiff.comp (contDiff_fst.prod hξ)
  have hA0_le : ‖S.A₀ (p.1, ξ p)‖ ≤ M_A := by
    have h1 := (S.ub.A_norm_le p.1 (ξ p) hsmall).trans (mul_le_mul_of_nonneg_left hle1 (S.ub.MA_nonneg 1))
    rw [mul_one] at h1
    exact h1.trans hMA1
  have hA1_le : ∀ c d, c + d = 1 → ‖pderiv c d (fun q => S.A₀ (q.1, ξ q)) p‖ ≤ M_A * (1 + D1) := by
    intro c d hcd
    exact pderiv_comp_ord1 S.A₀_contDiff hMA_pos.le
      (fun t v hv => (S.ub.A_iter_le 1 t v hv).trans hMA1) hξ hsmall hcd
  have hAΓξ : ‖pderiv a b (fun q => S.A₀ (q.1, ξ q) (Γ q.1 (ξ q))) p‖ ≤ 4 * M_A * M_Γ * (D0 + D1) := by
    have hΓcd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q => Γ q.1 (ξ q)) :=
      ((contDiff_top_to_infty S.hΓcd).comp contDiff_fst).clm_apply hξ
    rw [pderiv_clm_apply hAξ_cd hΓcd a b p]
    have hcases : (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.choose_zero_right, Nat.choose_self, mul_one, Nat.cast_one, one_smul, Nat.sub_zero,
        Nat.sub_self]
      have b1 : ‖(pderiv 0 0 (fun q => S.A₀ (q.1, ξ q)) p) (pderiv 1 0 (fun q => Γ q.1 (ξ q)) p)‖ ≤
          M_A * (M_Γ * (D0 + D1)) :=
        (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hA0_le (hΓξ_1 1 0 rfl) (norm_nonneg _) hMA_pos.le)
      have b2 : ‖(pderiv 1 0 (fun q => S.A₀ (q.1, ξ q)) p) (pderiv 0 0 (fun q => Γ q.1 (ξ q)) p)‖ ≤
          M_A * (1 + D1) * (M_Γ * D0) :=
        (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hA1_le 1 0 rfl) hΓξ_0 (norm_nonneg _) (by positivity))
      have b2' : M_A * (1 + D1) * (M_Γ * D0) ≤ M_A * M_Γ * (D0 + D1) := by
        have hD1D0 : (1 + D1) * D0 ≤ D0 + D1 := by nlinarith only [hle1, hD1nn]
        have := mul_le_mul_of_nonneg_left hD1D0 (mul_nonneg hMA_pos.le hMΓ_pos.le)
        linarith only [this, show M_A * (1 + D1) * (M_Γ * D0) = M_A * M_Γ * ((1 + D1) * D0) by ring]
      have htot : ‖(pderiv 0 0 (fun q => S.A₀ (q.1, ξ q)) p) (pderiv 1 0 (fun q => Γ q.1 (ξ q)) p)‖ +
          ‖(pderiv 1 0 (fun q => S.A₀ (q.1, ξ q)) p) (pderiv 0 0 (fun q => Γ q.1 (ξ q)) p)‖ ≤
          4 * M_A * M_Γ * (D0 + D1) := by
        have hpos : 0 ≤ M_A * M_Γ * (D0 + D1) := by positivity
        linarith only [b1, b2, b2', hpos, show M_A * (M_Γ * (D0 + D1)) = M_A * M_Γ * (D0 + D1) by ring]
      exact (norm_add_le _ _).trans htot
    · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.choose_zero_right, Nat.choose_self, mul_one, one_mul, Nat.cast_one, one_smul,
        Nat.sub_zero, Nat.sub_self]
      have b1 : ‖(pderiv 0 0 (fun q => S.A₀ (q.1, ξ q)) p) (pderiv 0 1 (fun q => Γ q.1 (ξ q)) p)‖ ≤
          M_A * (M_Γ * (D0 + D1)) :=
        (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hA0_le (hΓξ_1 0 1 rfl) (norm_nonneg _) hMA_pos.le)
      have b2 : ‖(pderiv 0 1 (fun q => S.A₀ (q.1, ξ q)) p) (pderiv 0 0 (fun q => Γ q.1 (ξ q)) p)‖ ≤
          M_A * (1 + D1) * (M_Γ * D0) :=
        (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hA1_le 0 1 rfl) hΓξ_0 (norm_nonneg _) (by positivity))
      have b2' : M_A * (1 + D1) * (M_Γ * D0) ≤ M_A * M_Γ * (D0 + D1) := by
        have hD1D0 : (1 + D1) * D0 ≤ D0 + D1 := by nlinarith only [hle1, hD1nn]
        have := mul_le_mul_of_nonneg_left hD1D0 (mul_nonneg hMA_pos.le hMΓ_pos.le)
        linarith only [this, show M_A * (1 + D1) * (M_Γ * D0) = M_A * M_Γ * ((1 + D1) * D0) by ring]
      have htot : ‖(pderiv 0 0 (fun q => S.A₀ (q.1, ξ q)) p) (pderiv 0 1 (fun q => Γ q.1 (ξ q)) p)‖ +
          ‖(pderiv 0 1 (fun q => S.A₀ (q.1, ξ q)) p) (pderiv 0 0 (fun q => Γ q.1 (ξ q)) p)‖ ≤
          4 * M_A * M_Γ * (D0 + D1) := by
        have hpos : 0 ≤ M_A * M_Γ * (D0 + D1) := by positivity
        linarith only [b1, b2, b2', hpos, show M_A * (M_Γ * (D0 + D1)) = M_A * M_Γ * (D0 + D1) by ring]
      exact (norm_add_le _ _).trans htot
  -- Step 4: bound `pderiv a b (Q₀(ξ))`
  have hQξ : ‖pderiv a b (fun q => S.Q₀ (q.1, ξ q)) p‖ ≤ M_Q * (D0 + D1) :=
    pderiv_comp_ord1_zero S.Q₀_contDiff (fun t => S.hAQ.2.2.2.2.2.1 t 0) S.ub.r₀_pos hMQ_pos.le
      (fun t v hv => (S.ub.Q_iter_le 1 t v hv).trans hMQ1)
      (fun t v hv => (S.ub.Q_iter_le 2 t v hv).trans hMQ2)
      hξ hsmall hab
  -- Step 5: bound `pderiv a b R0`
  have hR0_bd : ‖pderiv a b (fun q => -(J q.1 (Γ q.1 (ξ q)) + S.A₀ (q.1, ξ q) (Γ q.1 (ξ q)) + S.Q₀ (q.1, ξ q))) p‖ ≤
      (4 * M_J * M_Γ + 4 * M_A * M_Γ + M_Q) * (D0 + D1) := by
    have hΓcd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q => Γ q.1 (ξ q)) :=
      ((contDiff_top_to_infty S.hΓcd).comp contDiff_fst).clm_apply hξ
    have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q => J q.1 (Γ q.1 (ξ q))) :=
      ((contDiff_top_to_infty S.hJcd).comp contDiff_fst).clm_apply hΓcd
    have h2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q => S.A₀ (q.1, ξ q) (Γ q.1 (ξ q))) :=
      hAξ_cd.clm_apply hΓcd
    have h3 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q => S.Q₀ (q.1, ξ q)) :=
      S.Q₀_contDiff.comp (contDiff_fst.prod hξ)
    rw [pderiv_neg ((h1.add h2).add h3), pderiv_add (h1.add h2) h3, pderiv_add h1 h2]
    dsimp only
    rw [norm_neg]
    have t1 := norm_add_le (pderiv a b (fun q => J q.1 (Γ q.1 (ξ q))) p +
        pderiv a b (fun q => S.A₀ (q.1, ξ q) (Γ q.1 (ξ q))) p) (pderiv a b (fun q => S.Q₀ (q.1, ξ q)) p)
    have t2 := norm_add_le (pderiv a b (fun q => J q.1 (Γ q.1 (ξ q))) p)
      (pderiv a b (fun q => S.A₀ (q.1, ξ q) (Γ q.1 (ξ q))) p)
    linarith only [t1, t2, hJΓξ, hAΓξ, hQξ]
  -- Step 6: bound the two commutator sums in `pdeRhs`
  have hcommJ : ‖∑ c ∈ Finset.range a, ((a.choose (c + 1) : ℕ) : ℝ) •
      (iteratedDeriv (c + 1) J p.1) (pderiv (a - (c + 1)) b (dt ξ) p)‖ ≤ M_J * D1 := by
    have hcases : (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [Finset.range_one, Finset.sum_singleton, Nat.choose_self, Nat.cast_one, one_smul,
        Nat.sub_self, pderiv_zero_zero]
      have h1 : ‖iteratedDeriv 1 J p.1‖ ≤ M_J := (S.hMJ 1 p.1).trans hMJ1
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul h1 hdt (norm_nonneg _) hMJ_pos.le)
    · simp only [Finset.range_zero, Finset.sum_empty, norm_zero]
      exact mul_nonneg hMJ_pos.le hD1nn
  have hcommA : ‖∑ c ∈ Finset.range (a + 1), ∑ d ∈ Finset.range (b + 1),
      if c = 0 ∧ d = 0 then (0 : V)
      else ((a.choose c * b.choose d : ℕ) : ℝ) •
        (pderiv c d (fun q => S.A₀ (q.1, ξ q)) p) (pderiv (a - c) (b - d) (dt ξ) p)‖ ≤
      M_A * (D1 + D1 ^ 2) := by
    have hcases : (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        and_self, ↓reduceIte, Nat.succ_ne_zero, false_and, Nat.choose_self, mul_one, Nat.cast_one,
        one_smul, Nat.sub_self, pderiv_zero_zero]
      have hb := (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (hA1_le 1 0 rfl) hdt (norm_nonneg _) (by positivity))
      linarith only [hb, show M_A * (1 + D1) * D1 = M_A * (D1 + D1 ^ 2) by ring]
    · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        and_self, ↓reduceIte, Nat.succ_ne_zero, and_false, Nat.choose_self, mul_one, Nat.cast_one,
        one_smul, Nat.sub_self, pderiv_zero_zero]
      have hb := (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (hA1_le 0 1 rfl) hdt (norm_nonneg _) (by positivity))
      linarith only [hb, show M_A * (1 + D1) * D1 = M_A * (D1 + D1 ^ 2) by ring]
  -- Combine all three parts
  unfold pdeRhs
  have t1 := norm_sub_le (pderiv a b (fun q => -(J q.1 (Γ q.1 (ξ q)) + S.A₀ (q.1, ξ q) (Γ q.1 (ξ q)) + S.Q₀ (q.1, ξ q))) p -
      ∑ c ∈ Finset.range a, ((a.choose (c + 1) : ℕ) : ℝ) •
        (iteratedDeriv (c + 1) J p.1) (pderiv (a - (c + 1)) b (dt ξ) p))
      (∑ c ∈ Finset.range (a + 1), ∑ d ∈ Finset.range (b + 1),
        if c = 0 ∧ d = 0 then (0 : V)
        else ((a.choose c * b.choose d : ℕ) : ℝ) •
          (pderiv c d (fun q => S.A₀ (q.1, ξ q)) p) (pderiv (a - c) (b - d) (dt ξ) p))
  have t2 := norm_sub_le (pderiv a b (fun q => -(J q.1 (Γ q.1 (ξ q)) + S.A₀ (q.1, ξ q) (Γ q.1 (ξ q)) + S.Q₀ (q.1, ξ q))) p)
      (∑ c ∈ Finset.range a, ((a.choose (c + 1) : ℕ) : ℝ) •
        (iteratedDeriv (c + 1) J p.1) (pderiv (a - (c + 1)) b (dt ξ) p))
  have hsq_nn : 0 ≤ D1 ^ 2 := sq_nonneg D1
  have hK2_def : K2 = 4 * M_J * M_Γ + 4 * M_A * M_Γ + M_Q + M_J + 2 * M_A := rfl
  rw [hK2_def]
  have hr1 : (4 * M_J * M_Γ + 4 * M_A * M_Γ + M_Q) * (D0 + D1) ≤
      (4 * M_J * M_Γ + 4 * M_A * M_Γ + M_Q) * (D0 + D1 + D1 ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith only [hsq_nn]) (by positivity)
  have hr2 : M_J * D1 ≤ M_J * (D0 + D1 + D1 ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith only [hD0nn, hsq_nn]) hMJ_pos.le
  have hr3 : M_A * (D1 + D1 ^ 2) ≤ 2 * M_A * (D0 + D1 + D1 ^ 2) := by
    have := mul_le_mul_of_nonneg_left (by linarith only [hD0nn, hD1nn, hsq_nn] : D1 + D1 ^ 2 ≤ 2 * (D0 + D1 + D1 ^ 2)) hMA_pos.le
    linarith only [this, show M_A * (2 * (D0 + D1 + D1 ^ 2)) = 2 * M_A * (D0 + D1 + D1 ^ 2) by ring]
  linarith only [t1, t2, hR0_bd, hcommJ, hcommA, hr1, hr2, hr3]

set_option maxHeartbeats 800000 in
/-- Stage 2: `H¹ → H²` on `[-3/4, 3/4]`. -/
theorem bootstrap_H2 {J Γ A Q} (S : CylSetup V J Γ A Q) :
    ∃ ε2 > 0, ε2 ≤ min S.ub.r₀ 1 ∧ 2 * (S.ub.MA 1 * ε2) ^ 2 ≤ (1 / 2) * S.m ^ 2 ∧
      ∃ C2 : ℝ, 0 < C2 ∧
        ∀ {ξ : ℝ × ℝ → V}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ →
          (∀ t s, ξ (t + 1, s) = ξ (t, s)) →
          (∀ t s, |s| ≤ 1 → ‖ξ (t, s)‖ < ε2) →
          AN.ConnectingCylinderEquation J Γ A Q ξ →
          orderL2Sq ξ 1 (7 / 8) ≤ C2 * cylL2Sq ξ ∧
          orderL2Sq ξ 2 (3 / 4) ≤ C2 * cylL2Sq ξ := by
  obtain ⟨K_ell, hK_pos, hEll⟩ := perturbed_elliptic_H1 S
  obtain ⟨C1, hC1_pos, hH1⟩ := bootstrap_H1 S
  obtain ⟨K2, hK2_pos, hRhs1⟩ := pdeRhs_ord1_bound S
  -- Compute the absorption coefficient on `Φ(ρ) = (7/8 - ρ)^2 * orderL2Sq ξ 2 ρ`
  set M_abs : ℝ := 10000 * K_ell * K2 ^ 2 * C1
  have hMabs_pos : 0 < M_abs := by positivity
  -- Pick `ε2` small enough for `perturbed_elliptic_H1` AND `M_abs * ε2^2 ≤ 1/2`
  set ε_ell : ℝ := S.m / (2 * (S.ub.MA 1 + 1))
  set ε_q : ℝ := 1 / (2 * Real.sqrt M_abs + 1)
  set ε2 : ℝ := min (min S.ub.r₀ 1) (min ε_ell ε_q)
  have hε_ell_pos : 0 < ε_ell := div_pos S.hm (by have := S.ub.MA_nonneg 1; positivity)
  have hε_q_pos : 0 < ε_q := div_pos zero_lt_one (by positivity)
  have hε2_pos : 0 < ε2 := lt_min (lt_min S.ub.r₀_pos zero_lt_one) (lt_min hε_ell_pos hε_q_pos)
  have hε2_le : ε2 ≤ min S.ub.r₀ 1 := min_le_left _ _
  have hε2_abs : 2 * (S.ub.MA 1 * ε2) ^ 2 ≤ (1 / 2) * S.m ^ 2 := by
    have h1 : ε2 ≤ ε_ell := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : S.ub.MA 1 * ε2 ≤ S.m / 2 := by
      have hMA_le : S.ub.MA 1 ≤ S.ub.MA 1 + 1 := by linarith
      have hden : 0 < 2 * (S.ub.MA 1 + 1) := by have := S.ub.MA_nonneg 1; positivity
      calc S.ub.MA 1 * ε2 ≤ (S.ub.MA 1 + 1) * ε_ell :=
            mul_le_mul hMA_le h1 hε2_pos.le (by have := S.ub.MA_nonneg 1; positivity)
        _ = S.m / 2 := by simp only [ε_ell]; field_simp; ring
    have hsq := pow_le_pow_left₀ (mul_nonneg (S.ub.MA_nonneg 1) hε2_pos.le) h2 2
    nlinarith only [hsq]
  have hε2_Mabs : M_abs * ε2 ^ 2 ≤ 1 / 2 := by
    have h1 : ε2 ≤ ε_q := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : Real.sqrt M_abs * ε2 ≤ 1 / 2 := by
      have hden : 0 < 2 * Real.sqrt M_abs + 1 := by positivity
      calc Real.sqrt M_abs * ε2 ≤ Real.sqrt M_abs * ε_q := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
        _ ≤ 1 / 2 := by
          simp only [ε_q]; rw [mul_one_div, div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
          linarith only
    have hsq := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) hε2_pos.le) h2 2
    rw [mul_pow, Real.sq_sqrt hMabs_pos.le] at hsq
    linarith only [hsq]
  set A_coeff : ℝ :=
    K_ell * (17 * C1 + 6 * K2 ^ 2 * (1 + 2 * C1 + 64 * C1 ^ 2 * (1 + 32 * S.C_cut ^ 2) * (2 * ε2 ^ 2)))
  have hAcoeff_pos : 0 < A_coeff := by positivity
  set C2 : ℝ := max C1 (128 * A_coeff)
  refine ⟨ε2, hε2_pos, hε2_le, hε2_abs, C2, lt_of_lt_of_le hC1_pos (le_max_left _ _),
    fun {ξ} hξ hper hsmall hξeq => ?_⟩
  have hH1_bd : orderL2Sq ξ 1 (7 / 8) ≤ C1 * cylL2Sq ξ := by
    rw [orderL2Sq_one]; exact hH1 hε2_pos hε2_le hε2_abs hξ hper hsmall hξeq
  refine ⟨hH1_bd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (cylIntSq_nonneg 1 ξ)), ?_⟩
  -- Apply `iter_absorb` to `Φ(ρ) = (7/8 - ρ)^2 * orderL2Sq ξ 2 ρ` on `0 ≤ ρ < 7/8`
  set R : ℝ := 7 / 8
  set E0 := cylL2Sq ξ
  have hE0_nn : 0 ≤ E0 := cylIntSq_nonneg 1 ξ
  have hE0_le : E0 ≤ 2 * ε2 ^ 2 := cylL2Sq_le_two_mul_sq hξ.continuous hε2_pos.le hsmall
  have hE1_bd : orderL2Sq ξ 1 R ≤ C1 * E0 := hH1_bd
  let Φ : ℝ → ℝ := fun ρ => (R - ρ) ^ 2 * orderL2Sq ξ 2 ρ
  have hR_le1 : R ≤ 1 := by norm_num [R]
  have hΦ_bd : ∀ ρ, 0 ≤ ρ → ρ < R → Φ ρ ≤ orderL2Sq ξ 2 R := fun ρ hρ0 hρR => by
    have hmono := orderL2Sq_mono hξ 2 hρ0 hρR.le
    have hsq1 : (R - ρ) ^ 2 ≤ 1 := by nlinarith only [hρ0, hρR, hR_le1]
    calc Φ ρ = (R - ρ) ^ 2 * orderL2Sq ξ 2 ρ := rfl
      _ ≤ 1 * orderL2Sq ξ 2 R := mul_le_mul hsq1 hmono (orderL2Sq_nonneg ξ 2 ρ) zero_le_one
      _ = orderL2Sq ξ 2 R := one_mul _
  have hΦ_step : ∀ ρ, 0 ≤ ρ → ρ < R → Φ ρ ≤ A_coeff * E0 + (1 / 2) * Φ ((R + ρ) / 2) := by
    intro ρ hρ0 hρR
    set r₂ : ℝ := (R + ρ) / 2
    set rm : ℝ := (R + 3 * ρ) / 4
    have hgap1 : rm - ρ = (R - ρ) / 4 := by simp only [rm]; ring
    have hgap2 : r₂ - rm = (R - ρ) / 4 := by simp only [r₂, rm]; ring
    have hgap3 : R - r₂ = (R - ρ) / 2 := by simp only [r₂]; ring
    have hρm : ρ < rm := by rw [← sub_pos, hgap1]; exact div_pos (sub_pos.mpr hρR) (by norm_num)
    have hmr2 : rm < r₂ := by rw [← sub_pos, hgap2]; exact div_pos (sub_pos.mpr hρR) (by norm_num)
    have hr2R : r₂ < R := by rw [← sub_pos, hgap3]; exact div_pos (sub_pos.mpr hρR) (by norm_num)
    have hrm0 : 0 ≤ rm := by linarith only [hρ0, hρm]
    have hr20 : 0 ≤ r₂ := by linarith only [hrm0, hmr2]
    have hrm1 : rm ≤ 1 := by linarith only [hmr2, hr2R, hR_le1]
    have hr21 : r₂ ≤ 1 := by linarith only [hr2R, hR_le1]
    -- Apply `perturbed_elliptic_H1` on `[ρ, rm]` to `w = dt ξ` and `w = ds ξ`
    have hell_dt := hEll hε2_pos (hε2_le.trans (min_le_left _ _)) hε2_abs hξ (contDiff_dt hξ)
      (contDiff_pdeRhs S hξ 1 0) (periodic_dt hξ hper) hsmall
      (fun t s => pderiv_pde_identity S hξ hξeq 1 0 t s) hρ0 hρm hrm1
    have hell_ds := hEll hε2_pos (hε2_le.trans (min_le_left _ _)) hε2_abs hξ (contDiff_ds hξ)
      (contDiff_pdeRhs S hξ 0 1) (periodic_ds hξ hper) hsmall
      (fun t s => pderiv_pde_identity S hξ hξeq 0 1 t s) hρ0 hρm hrm1
    -- Sum gives `orderL2Sq ξ 2 ρ`
    have hord2_le : orderL2Sq ξ 2 ρ ≤
        (cylIntSq ρ (ds (ds ξ)) + cylIntSq ρ (dt (ds ξ))) +
        (cylIntSq ρ (ds (dt ξ)) + cylIntSq ρ (dt (dt ξ))) := by
      have h0 := orderL2Sq_succ_le hξ 1 ρ
      simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
        Nat.sub_self, pderiv_zero_one, pderiv_one_zero] using h0
    -- Bound `cylIntSq rm (pdeRhs S ξ a b)` for `a + b = 1`
    have hRhs_L2 : ∀ a b, a + b = 1 →
        cylIntSq rm (pdeRhs S ξ a b) ≤
          3 * K2 ^ 2 * (E0 + 2 * orderL2Sq ξ 1 R + 8 * (cylIntL4 rm (dt ξ) + cylIntL4 rm (ds ξ))) := by
      intro a b hab
      have hpt : ∀ t s, |s| ≤ rm →
          ‖pdeRhs S ξ a b (t, s)‖ ^ 2 ≤
            3 * K2 ^ 2 * (‖ξ (t, s)‖ ^ 2 + derivSum ξ 1 (t, s) ^ 2 +
              8 * (‖dt ξ (t, s)‖ ^ 4 + ‖ds ξ (t, s)‖ ^ 4)) := by
        intro t s hs
        have hs1 : |s| ≤ 1 := hs.trans hrm1
        have hsm := hsmall t s hs1
        have hrb := hRhs1 hξ (hsm.trans_le (hε2_le.trans (min_le_left _ _)))
          (hsm.le.trans (hε2_le.trans (min_le_right _ _))) hab
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hrb 2
        have halg3 : ∀ x y z : ℝ, (x + y + z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := fun x y z => by
          nlinarith only [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]
        have h3 := halg3 ‖ξ (t, s)‖ (derivSum ξ 1 (t, s)) (derivSum ξ 1 (t, s) ^ 2)
        have hD1_eq := derivSum_one_eq ξ (t, s)
        have h4 : (derivSum ξ 1 (t, s) ^ 2) ^ 2 ≤ 8 * (‖dt ξ (t, s)‖ ^ 4 + ‖ds ξ (t, s)‖ ^ 4) := by
          rw [hD1_eq]
          have h2a : (‖ds ξ (t, s)‖ + ‖dt ξ (t, s)‖) ^ 2 ≤ 2 * (‖ds ξ (t, s)‖ ^ 2 + ‖dt ξ (t, s)‖ ^ 2) := by
            nlinarith only [sq_nonneg (‖ds ξ (t, s)‖ - ‖dt ξ (t, s)‖)]
          have h4a := pow_le_pow_left₀ (sq_nonneg _) h2a 2
          nlinarith only [sq_nonneg (‖ds ξ (t, s)‖ ^ 2 - ‖dt ξ (t, s)‖ ^ 2), h4a]
        rw [mul_pow] at hsq
        nlinarith only [hsq, h3, h4, hK2_pos]
      have hcont_g : Continuous (fun p : ℝ × ℝ =>
          3 * K2 ^ 2 * (‖ξ p‖ ^ 2 + derivSum ξ 1 p ^ 2 + 8 * (‖dt ξ p‖ ^ 4 + ‖ds ξ p‖ ^ 4))) :=
        continuous_const.mul (((hξ.continuous.norm.pow 2).add
          ((continuous_finset_sum _ fun i _ => (contDiff_pderiv hξ i (1 - i)).continuous.norm).pow 2)).add
          (continuous_const.mul (((contDiff_dt hξ).continuous.norm.pow 4).add
            ((contDiff_ds hξ).continuous.norm.pow 4))))
      have hle := cylIntSq_le_of_pointwise hrm0 (contDiff_pdeRhs S hξ a b).continuous hcont_g hpt
      -- Split the integral on the RHS
      have hsplit : ∫ s in (-rm)..rm, ∫ t in (0 : ℝ)..1,
            3 * K2 ^ 2 * (‖ξ (t, s)‖ ^ 2 + derivSum ξ 1 (t, s) ^ 2 + 8 * (‖dt ξ (t, s)‖ ^ 4 + ‖ds ξ (t, s)‖ ^ 4)) =
          3 * K2 ^ 2 * (cylIntSq rm ξ + (∫ s in (-rm)..rm, ∫ t in (0 : ℝ)..1, derivSum ξ 1 (t, s) ^ 2) +
            8 * (cylIntL4 rm (dt ξ) + cylIntL4 rm (ds ξ))) := by
        have c0 : Continuous (fun p : ℝ × ℝ => ‖ξ p‖ ^ 2) := hξ.continuous.norm.pow 2
        have c1 : Continuous (fun p : ℝ × ℝ => derivSum ξ 1 p ^ 2) :=
          (continuous_finset_sum _ fun i _ => (contDiff_pderiv hξ i (1 - i)).continuous.norm).pow 2
        have c2 : Continuous (fun p : ℝ × ℝ => ‖dt ξ p‖ ^ 4) := (contDiff_dt hξ).continuous.norm.pow 4
        have c3 : Continuous (fun p : ℝ × ℝ => ‖ds ξ p‖ ^ 4) := (contDiff_ds hξ).continuous.norm.pow 4
        simp_rw [intervalIntegral.integral_const_mul]; congr 1
        have hinner : ∀ s, ∫ t in (0 : ℝ)..1,
              (‖ξ (t, s)‖ ^ 2 + derivSum ξ 1 (t, s) ^ 2 + 8 * (‖dt ξ (t, s)‖ ^ 4 + ‖ds ξ (t, s)‖ ^ 4)) =
            (∫ t in (0 : ℝ)..1, ‖ξ (t, s)‖ ^ 2) + (∫ t in (0 : ℝ)..1, derivSum ξ 1 (t, s) ^ 2) +
            8 * ((∫ t in (0 : ℝ)..1, ‖dt ξ (t, s)‖ ^ 4) + (∫ t in (0 : ℝ)..1, ‖ds ξ (t, s)‖ ^ 4)) := fun s => by
          have i0 : IntervalIntegrable (fun t => ‖ξ (t, s)‖ ^ 2) volume 0 1 :=
            (c0.comp (continuous_id.prod_mk continuous_const)).intervalIntegrable 0 1
          have i1 : IntervalIntegrable (fun t => derivSum ξ 1 (t, s) ^ 2) volume 0 1 :=
            (c1.comp (continuous_id.prod_mk continuous_const)).intervalIntegrable 0 1
          have i2 : IntervalIntegrable (fun t => ‖dt ξ (t, s)‖ ^ 4) volume 0 1 :=
            (c2.comp (continuous_id.prod_mk continuous_const)).intervalIntegrable 0 1
          have i3 : IntervalIntegrable (fun t => ‖ds ξ (t, s)‖ ^ 4) volume 0 1 :=
            (c3.comp (continuous_id.prod_mk continuous_const)).intervalIntegrable 0 1
          rw [intervalIntegral.integral_add (i0.add i1) ((i2.add i3).const_mul 8),
            intervalIntegral.integral_add i0 i1, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_add i2 i3]
        simp_rw [hinner]
        have o0 := (continuous_param_integral (a := 0) (b := 1) c0).intervalIntegrable (μ := volume) (-rm) rm
        have o1 := (continuous_param_integral (a := 0) (b := 1) c1).intervalIntegrable (μ := volume) (-rm) rm
        have o2 := (continuous_param_integral (a := 0) (b := 1) c2).intervalIntegrable (μ := volume) (-rm) rm
        have o3 := (continuous_param_integral (a := 0) (b := 1) c3).intervalIntegrable (μ := volume) (-rm) rm
        rw [intervalIntegral.integral_add (o0.add o1) ((o2.add o3).const_mul 8),
          intervalIntegral.integral_add o0 o1, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add o2 o3, ← cylIntSq_eq_interval hrm0 ξ,
          ← cylIntL4_eq_interval hrm0 (dt ξ), ← cylIntL4_eq_interval hrm0 (ds ξ)]
      rw [hsplit] at hle
      have hξm : cylIntSq rm ξ ≤ E0 := cylIntSq_mono hrm0 hrm1 hξ.continuous
      have hD1m : ∫ s in (-rm)..rm, ∫ t in (0 : ℝ)..1, derivSum ξ 1 (t, s) ^ 2 ≤ 2 * orderL2Sq ξ 1 R := by
        have h1 := cylInt_derivSum_sq_le hξ 1 hrm0
        have h2 : orderL2Sq ξ 1 rm ≤ orderL2Sq ξ 1 R :=
          orderL2Sq_mono hξ 1 hrm0 (hmr2.le.trans hr2R.le)
        norm_num at h1; linarith only [h1, h2]
      exact hle.trans (mul_le_mul_of_nonneg_left (by linarith only [hξm, hD1m]) (by positivity))
    -- Bound `cylIntL4 rm (dt ξ) + cylIntL4 rm (ds ξ)` via `cylIntL4_cutoff_le` on `[rm, r₂]`
    have hL4_dt := cylIntL4_cutoff_le hrm0 hmr2 hr21 S.hC_cut_pos.le (S.hC_cut hmr2)
      (contDiff_dt hξ) (periodic_dt hξ hper)
    have hL4_ds := cylIntL4_cutoff_le hrm0 hmr2 hr21 S.hC_cut_pos.le (S.hC_cut hmr2)
      (contDiff_ds hξ) (periodic_ds hξ hper)
    have hdt_r2 : cylIntSq r₂ (dt ξ) ≤ C1 * E0 :=
      (cylIntSq_pderiv_le_orderL2Sq ξ (a := 1) (b := 0) r₂).trans
        ((orderL2Sq_mono hξ 1 hr20 hr2R.le).trans hE1_bd)
    have hds_r2 : cylIntSq r₂ (ds ξ) ≤ C1 * E0 :=
      (cylIntSq_pderiv_le_orderL2Sq ξ (a := 0) (b := 1) r₂).trans
        ((orderL2Sq_mono hξ 1 hr20 hr2R.le).trans hE1_bd)
    have hdtt_r2 : cylIntSq r₂ (dt (dt ξ)) ≤ orderL2Sq ξ 2 r₂ :=
      cylIntSq_pderiv_le_orderL2Sq ξ (a := 2) (b := 0) r₂
    have hdst_r2 : cylIntSq r₂ (ds (dt ξ)) ≤ orderL2Sq ξ 2 r₂ :=
      cylIntSq_pderiv_le_orderL2Sq ξ (a := 1) (b := 1) r₂
    have htds_r2 : cylIntSq r₂ (dt (ds ξ)) ≤ orderL2Sq ξ 2 r₂ := by
      have heq : dt (ds ξ) = pderiv 1 1 ξ := by
        ext p; exact (ds_dt_eq_dt_ds hξ p).symm
      rw [heq]; exact cylIntSq_pderiv_le_orderL2Sq ξ (a := 1) (b := 1) r₂
    have hdss_r2 : cylIntSq r₂ (ds (ds ξ)) ≤ orderL2Sq ξ 2 r₂ :=
      cylIntSq_pderiv_le_orderL2Sq ξ (a := 0) (b := 2) r₂
    have hL4_sum : cylIntL4 rm (dt ξ) + cylIntL4 rm (ds ξ) ≤
        8 * (C1 * E0) * ((1 + 32 * S.C_cut ^ 2 / (R - ρ) ^ 2) * (C1 * E0) + 3 * orderL2Sq ξ 2 r₂) := by
      have hcut : 2 * (S.C_cut / (r₂ - rm)) ^ 2 = 32 * S.C_cut ^ 2 / (R - ρ) ^ 2 := by
        rw [hgap2]; field_simp [sub_ne_zero.mpr hρR.ne']; ring
      rw [hcut] at hL4_dt hL4_ds
      have hK_nn : 0 ≤ 1 + 32 * S.C_cut ^ 2 / (R - ρ) ^ 2 := by positivity
      have h1 : cylIntL4 rm (dt ξ) ≤
          4 * (C1 * E0) * ((1 + 32 * S.C_cut ^ 2 / (R - ρ) ^ 2) * (C1 * E0) + 3 * orderL2Sq ξ 2 r₂) :=
        hL4_dt.trans (mul_le_mul (mul_le_mul_of_nonneg_left hdt_r2 (by norm_num))
          (by nlinarith only [hdt_r2, hdtt_r2, hdst_r2, hK_nn, orderL2Sq_nonneg ξ 2 r₂])
          (add_nonneg (add_nonneg (mul_nonneg hK_nn (cylIntSq_nonneg _ _)) (cylIntSq_nonneg _ _))
            (mul_nonneg (by norm_num) (cylIntSq_nonneg _ _)))
          (by positivity))
      have h2 : cylIntL4 rm (ds ξ) ≤
          4 * (C1 * E0) * ((1 + 32 * S.C_cut ^ 2 / (R - ρ) ^ 2) * (C1 * E0) + 3 * orderL2Sq ξ 2 r₂) :=
        hL4_ds.trans (mul_le_mul (mul_le_mul_of_nonneg_left hds_r2 (by norm_num))
          (by nlinarith only [hds_r2, htds_r2, hdss_r2, hK_nn, orderL2Sq_nonneg ξ 2 r₂])
          (add_nonneg (add_nonneg (mul_nonneg hK_nn (cylIntSq_nonneg _ _)) (cylIntSq_nonneg _ _))
            (mul_nonneg (by norm_num) (cylIntSq_nonneg _ _)))
          (by positivity))
      linarith only [h1, h2]
    -- Combine elliptic estimates + `hRhs_L2` + `hL4_sum`, then multiply by `(R - ρ)^2`
    have hE1_rm : cylIntSq rm (dt ξ) + cylIntSq rm (ds ξ) ≤ C1 * E0 := by
      rw [add_comm, ← orderL2Sq_one]; exact (orderL2Sq_mono hξ 1 hrm0 (hmr2.le.trans hr2R.le)).trans hE1_bd
    have hcomb : orderL2Sq ξ 2 ρ ≤
        K_ell * ((1 / (rm - ρ) ^ 2 + 1) * (C1 * E0) +
          6 * K2 ^ 2 * (E0 + 2 * (C1 * E0) +
            64 * (C1 * E0) * ((1 + 32 * S.C_cut ^ 2 / (R - ρ) ^ 2) * (C1 * E0) + 3 * orderL2Sq ξ 2 r₂))) := by
      have hR10 := hRhs_L2 1 0 rfl
      have hR01 := hRhs_L2 0 1 rfl
      have hsum_ell : orderL2Sq ξ 2 ρ ≤
          K_ell * ((1 / (rm - ρ) ^ 2 + 1) * (cylIntSq rm (dt ξ) + cylIntSq rm (ds ξ)) +
            cylIntSq rm (pdeRhs S ξ 1 0) + cylIntSq rm (pdeRhs S ξ 0 1)) := by
        linarith only [hord2_le, hell_dt, hell_ds]
      refine hsum_ell.trans (mul_le_mul_of_nonneg_left ?_ hK_pos.le)
      have hfac1 : (1 / (rm - ρ) ^ 2 + 1) * (cylIntSq rm (dt ξ) + cylIntSq rm (ds ξ)) ≤
          (1 / (rm - ρ) ^ 2 + 1) * (C1 * E0) :=
        mul_le_mul_of_nonneg_left hE1_rm (by positivity)
      have hfac2 : cylIntSq rm (pdeRhs S ξ 1 0) + cylIntSq rm (pdeRhs S ξ 0 1) ≤
          6 * K2 ^ 2 * (E0 + 2 * (C1 * E0) +
            64 * (C1 * E0) * ((1 + 32 * S.C_cut ^ 2 / (R - ρ) ^ 2) * (C1 * E0) + 3 * orderL2Sq ξ 2 r₂)) := by
        nlinarith only [hR10, hR01, hE1_bd, hL4_sum, hK2_pos]
      linarith only [hfac1, hfac2]
    -- Multiply both sides by `(R - ρ)^2`
    have hRρ_pos : 0 < R - ρ := sub_pos.mpr hρR
    have hRρ_le1 : (R - ρ) ^ 2 ≤ 1 := by nlinarith only [hρ0, hρR, hR_le1]
    have hmul := mul_le_mul_of_nonneg_left hcomb (sq_nonneg (R - ρ))
    have hterm1 : (R - ρ) ^ 2 * (1 / (rm - ρ) ^ 2 + 1) ≤ 17 := by
      rw [hgap1]
      have : (R - ρ) ^ 2 * (1 / ((R - ρ) / 4) ^ 2 + 1) = 16 + (R - ρ) ^ 2 := by
        field_simp [hRρ_pos.ne']; ring
      rw [this]; linarith only [hRρ_le1]
    have hterm2 : (R - ρ) ^ 2 * (1 + 32 * S.C_cut ^ 2 / (R - ρ) ^ 2) ≤ 1 + 32 * S.C_cut ^ 2 := by
      have : (R - ρ) ^ 2 * (1 + 32 * S.C_cut ^ 2 / (R - ρ) ^ 2) = (R - ρ) ^ 2 + 32 * S.C_cut ^ 2 := by
        field_simp [hRρ_pos.ne']
      rw [this]; linarith only [hRρ_le1]
    have hΦ_r2 : (R - ρ) ^ 2 * orderL2Sq ξ 2 r₂ = 4 * Φ r₂ := by
      simp only [Φ, hgap3]; ring
    -- Expand and bound
    have hexp : (R - ρ) ^ 2 * (K_ell * ((1 / (rm - ρ) ^ 2 + 1) * (C1 * E0) +
        6 * K2 ^ 2 * (E0 + 2 * (C1 * E0) +
          64 * (C1 * E0) * ((1 + 32 * S.C_cut ^ 2 / (R - ρ) ^ 2) * (C1 * E0) + 3 * orderL2Sq ξ 2 r₂)))) =
      K_ell * ((R - ρ) ^ 2 * (1 / (rm - ρ) ^ 2 + 1) * (C1 * E0) +
        6 * K2 ^ 2 * ((R - ρ) ^ 2 * (E0 + 2 * (C1 * E0)) +
          64 * C1 ^ 2 * ((R - ρ) ^ 2 * (1 + 32 * S.C_cut ^ 2 / (R - ρ) ^ 2)) * E0 ^ 2)) +
      (K_ell * (6 * K2 ^ 2 * 192 * C1 * E0)) * ((R - ρ) ^ 2 * orderL2Sq ξ 2 r₂) := by ring
    rw [hexp, hΦ_r2] at hmul
    have hpartA : K_ell * ((R - ρ) ^ 2 * (1 / (rm - ρ) ^ 2 + 1) * (C1 * E0) +
        6 * K2 ^ 2 * ((R - ρ) ^ 2 * (E0 + 2 * (C1 * E0)) +
          64 * C1 ^ 2 * ((R - ρ) ^ 2 * (1 + 32 * S.C_cut ^ 2 / (R - ρ) ^ 2)) * E0 ^ 2)) ≤ A_coeff * E0 := by
      have ha1 : (R - ρ) ^ 2 * (1 / (rm - ρ) ^ 2 + 1) * (C1 * E0) ≤ 17 * C1 * E0 :=
        (mul_le_mul_of_nonneg_right hterm1 (mul_nonneg hC1_pos.le hE0_nn)).trans_eq (by ring)
      have ha2 : (R - ρ) ^ 2 * (E0 + 2 * (C1 * E0)) ≤ (1 + 2 * C1) * E0 := by
        have hpos : 0 ≤ E0 + 2 * (C1 * E0) := by positivity
        exact (mul_le_mul_of_nonneg_right hRρ_le1 hpos).trans_eq (by ring)
      have ha3 : 64 * C1 ^ 2 * ((R - ρ) ^ 2 * (1 + 32 * S.C_cut ^ 2 / (R - ρ) ^ 2)) * E0 ^ 2 ≤
          64 * C1 ^ 2 * (1 + 32 * S.C_cut ^ 2) * (2 * ε2 ^ 2) * E0 := by
        have hE0sq : E0 ^ 2 ≤ (2 * ε2 ^ 2) * E0 := by nlinarith only [hE0_le, hE0_nn]
        have h1 := mul_le_mul_of_nonneg_left hterm2 (by positivity : 0 ≤ 64 * C1 ^ 2)
        have h2 := mul_le_mul h1 hE0sq (sq_nonneg E0) (by positivity)
        linarith only [h2]
      have hsum : (R - ρ) ^ 2 * (1 / (rm - ρ) ^ 2 + 1) * (C1 * E0) +
          6 * K2 ^ 2 * ((R - ρ) ^ 2 * (E0 + 2 * (C1 * E0)) +
            64 * C1 ^ 2 * ((R - ρ) ^ 2 * (1 + 32 * S.C_cut ^ 2 / (R - ρ) ^ 2)) * E0 ^ 2) ≤
          (17 * C1 + 6 * K2 ^ 2 * (1 + 2 * C1 + 64 * C1 ^ 2 * (1 + 32 * S.C_cut ^ 2) * (2 * ε2 ^ 2))) * E0 := by
        have hb := mul_le_mul_of_nonneg_left (add_le_add ha2 ha3) (by positivity : 0 ≤ 6 * K2 ^ 2)
        exact (add_le_add ha1 hb).trans_eq (by ring)
      exact (mul_le_mul_of_nonneg_left hsum hK_pos.le).trans_eq (by simp only [A_coeff]; ring)
    have hpartB : (K_ell * (6 * K2 ^ 2 * 192 * C1 * E0)) * (4 * Φ r₂) ≤ (1 / 2) * Φ r₂ := by
      have hΦ_nn : 0 ≤ Φ r₂ := mul_nonneg (sq_nonneg _) (orderL2Sq_nonneg ξ 2 r₂)
      have hcoeff : K_ell * (6 * K2 ^ 2 * 192 * C1 * E0) * 4 ≤ M_abs * ε2 ^ 2 := by
        have h1 : K_ell * (6 * K2 ^ 2 * 192 * C1 * E0) * 4 ≤
            K_ell * (6 * K2 ^ 2 * 192 * C1 * (2 * ε2 ^ 2)) * 4 := by
          have : 0 ≤ K_ell * (6 * K2 ^ 2 * 192 * C1) := by positivity
          nlinarith only [hE0_le, this]
        have h2 : K_ell * (6 * K2 ^ 2 * 192 * C1 * (2 * ε2 ^ 2)) * 4 ≤ M_abs * ε2 ^ 2 := by
          simp only [M_abs]
          have : 0 ≤ K_ell * K2 ^ 2 * C1 * ε2 ^ 2 := by positivity
          nlinarith only [this]
        exact h1.trans h2
      have hcoeff2 : K_ell * (6 * K2 ^ 2 * 192 * C1 * E0) * 4 ≤ 1 / 2 := hcoeff.trans hε2_Mabs
      nlinarith only [hcoeff2, hΦ_nn]
    exact hmul.trans (add_le_add hpartA hpartB)
  have habs := iter_absorb (mul_nonneg hAcoeff_pos.le hE0_nn) (orderL2Sq_nonneg ξ 2 R) Φ
    hΦ_bd hΦ_step (ρ := 3 / 4) (by norm_num) (by norm_num)
  have h64 : Φ (3 / 4) = (1 / 64) * orderL2Sq ξ 2 (3 / 4) := by simp only [Φ, R]; ring
  rw [h64] at habs
  have hle_C2 : 128 * A_coeff ≤ C2 := le_max_right _ _
  nlinarith only [habs, hle_C2, hE0_nn]

/-! ### Stage 3: `H² → H³` on `[-1/2, 1/2]` and `C¹` bound on `[-3/8, 3/8]` -/

lemma pdeRhs_ord2_bound {J Γ A Q} (S : CylSetup V J Γ A Q) :
    ∃ K3 : ℝ, 0 < K3 ∧
      ∀ {ξ : ℝ × ℝ → V}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ →
        ∀ {p : ℝ × ℝ}, ‖ξ p‖ < S.ub.r₀ → ‖ξ p‖ ≤ 1 →
        ∀ {a b : ℕ}, a + b = 2 →
          ‖pdeRhs S ξ a b p‖ ≤
            K3 * (‖ξ p‖ + derivSum ξ 1 p + derivSum ξ 1 p ^ 2 + derivSum ξ 1 p ^ 3 +
              derivSum ξ 2 p + derivSum ξ 1 p * derivSum ξ 2 p) := by
  set M_J : ℝ := 1 + S.MJ_iter 0 + S.MJ_iter 1 + S.MJ_iter 2
  set M_Γ : ℝ := 1 + S.MΓ_iter 0 + S.MΓ_iter 1 + S.MΓ_iter 2
  set M_A : ℝ := 1 + S.ub.MA 1 + S.ub.MA 2
  set M_Q : ℝ := 1 + S.ub.MQ 1 + S.ub.MQ 2 + S.ub.MQ 3
  have hMJ_pos : 0 < M_J := by
    have := S.hMJ_nn 0; have := S.hMJ_nn 1; have := S.hMJ_nn 2; positivity
  have hMΓ_pos : 0 < M_Γ := by
    have := S.hMΓ_nn 0; have := S.hMΓ_nn 1; have := S.hMΓ_nn 2; positivity
  have hMA_pos : 0 < M_A := by
    have := S.ub.MA_nonneg 1; have := S.ub.MA_nonneg 2; positivity
  have hMQ_pos : 0 < M_Q := by
    have := S.ub.MQ_nonneg 1; have := S.ub.MQ_nonneg 2; have := S.ub.MQ_nonneg 3; positivity
  set K3 : ℝ := 16 * M_J * M_Γ + 24 * M_A * M_Γ + 2 * M_Q + 4 * M_J + 8 * M_A
  refine ⟨K3, by positivity, fun {ξ} hξ {p} hsmall hle1 {a b} hab => ?_⟩
  set D0 := ‖ξ p‖
  set D1 := derivSum ξ 1 p
  set D2 := derivSum ξ 2 p
  have hD0nn : 0 ≤ D0 := norm_nonneg _
  have hD1nn : 0 ≤ D1 := derivSum_nonneg ξ 1 p
  have hD2nn : 0 ≤ D2 := derivSum_nonneg ξ 2 p
  have hdt : ‖dt ξ p‖ ≤ D1 := by simpa only [pderiv_one_zero] using norm_pderiv_le_derivSum ξ (a := 1) (b := 0) p
  -- Helper bounds on `iteratedDeriv j Γ p.1` and `iteratedDeriv j J p.1` for `j ≤ 2`
  have hMJ_le : ∀ j ≤ 2, S.MJ_iter j ≤ M_J := fun j hj => by
    have := S.hMJ_nn 0; have := S.hMJ_nn 1; have := S.hMJ_nn 2
    simp only [M_J]; interval_cases j <;> linarith
  have hMΓ_le : ∀ j ≤ 2, S.MΓ_iter j ≤ M_Γ := fun j hj => by
    have := S.hMΓ_nn 0; have := S.hMΓ_nn 1; have := S.hMΓ_nn 2
    simp only [M_Γ]; interval_cases j <;> linarith
  have hMA1 : S.ub.MA 1 ≤ M_A := by simp only [M_A]; have := S.ub.MA_nonneg 2; linarith
  have hMA2 : S.ub.MA 2 ≤ M_A := by simp only [M_A]; have := S.ub.MA_nonneg 1; linarith
  have hMQ1 : S.ub.MQ 1 ≤ M_Q := by simp only [M_Q]; have := S.ub.MQ_nonneg 2; have := S.ub.MQ_nonneg 3; linarith
  have hMQ2 : S.ub.MQ 2 ≤ M_Q := by simp only [M_Q]; have := S.ub.MQ_nonneg 1; have := S.ub.MQ_nonneg 3; linarith
  have hMQ3 : S.ub.MQ 3 ≤ M_Q := by simp only [M_Q]; have := S.ub.MQ_nonneg 1; have := S.ub.MQ_nonneg 2; linarith
  -- Bound `pderiv c d (Γ ξ)` for `c + d ≤ 2`
  have hΓξ_le : ∀ c d, c + d ≤ 2 →
      ‖pderiv c d (fun q => Γ q.1 (ξ q)) p‖ ≤
        if c + d = 0 then M_Γ * D0
        else if c + d = 1 then 2 * M_Γ * (D0 + D1)
        else 4 * M_Γ * (D0 + D1 + D2) := by
    intro c d hcd
    have hb := norm_pderiv_clm_fst_le (contDiff_top_to_infty S.hΓcd) S.hMΓ_nn S.hMΓ hξ c d p
    have hsum_le : ∑ j ∈ Finset.range (c + 1), ((c.choose j : ℕ) : ℝ) * S.MΓ_iter j * ‖pderiv (c - j) d ξ p‖ ≤
        ∑ j ∈ Finset.range (c + 1), ((c.choose j : ℕ) : ℝ) * M_Γ *
          (if c + d = 0 then D0 else if c + d = 1 then D0 + D1 else D0 + D1 + D2) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj' : j ≤ c := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hMj : S.MΓ_iter j ≤ M_Γ := hMΓ_le j (by omega)
      have hpd_le : ‖pderiv (c - j) d ξ p‖ ≤
          if c + d = 0 then D0 else if c + d = 1 then D0 + D1 else D0 + D1 + D2 := by
        have hord := norm_pderiv_le_derivSum ξ (a := c - j) (b := d) p
        have hsum_cd : (c - j) + d ≤ c + d := by omega
        split_ifs with h0 h1
        · have hcj : c - j = 0 := by omega
          have hd0 : d = 0 := by omega
          rw [hcj, hd0]; exact le_rfl
        · rcases (by omega : (c - j) + d = 0 ∨ (c - j) + d = 1) with heq | heq
          · have hcj : c - j = 0 := by omega
            have hd0 : d = 0 := by omega
            rw [hcj, hd0, pderiv_zero_zero]; linarith only [hD1nn]
          · rw [heq] at hord; linarith only [hord, hD0nn]
        · rcases (by omega : (c - j) + d = 0 ∨ (c - j) + d = 1 ∨ (c - j) + d = 2) with heq | heq | heq
          · have hcj : c - j = 0 := by omega
            have hd0 : d = 0 := by omega
            rw [hcj, hd0, pderiv_zero_zero]; linarith only [hD1nn, hD2nn]
          · rw [heq] at hord; linarith only [hord, hD0nn, hD2nn]
          · rw [heq] at hord; linarith only [hord, hD0nn, hD1nn]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hMj (Nat.cast_nonneg _)) hpd_le (norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) hMΓ_pos.le)
    have hbin : ∑ j ∈ Finset.range (c + 1), ((c.choose j : ℕ) : ℝ) = (2 : ℝ) ^ c := by
      exact_mod_cast Nat.sum_range_choose c
    have hfact : ∑ j ∈ Finset.range (c + 1), ((c.choose j : ℕ) : ℝ) * M_Γ *
        (if c + d = 0 then D0 else if c + d = 1 then D0 + D1 else D0 + D1 + D2) =
        (2 : ℝ) ^ c * M_Γ * (if c + d = 0 then D0 else if c + d = 1 then D0 + D1 else D0 + D1 + D2) := by
      simp_rw [← Finset.sum_mul, hbin]
    have htot := (hb.trans hsum_le).trans_eq hfact
    split_ifs with h0 h1
    · rw [if_pos h0] at htot
      have hc0 : c = 0 := by omega
      subst hc0; simpa using htot
    · rw [if_neg h0, if_pos h1] at htot
      have h2c : (2 : ℝ) ^ c ≤ 2 := by
        have hc1 : c ≤ 1 := by omega
        interval_cases c <;> norm_num
      exact htot.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2c hMΓ_pos.le) (by linarith only [hD0nn, hD1nn]))
    · rw [if_neg h0, if_neg h1] at htot
      have h2c : (2 : ℝ) ^ c ≤ 4 := by
        have hc2 : c ≤ 2 := by omega
        interval_cases c <;> norm_num
      exact htot.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2c hMΓ_pos.le) (by linarith only [hD0nn, hD1nn, hD2nn]))
  -- Bound `pderiv a b (J (Γ ξ))`
  have hΓcd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q => Γ q.1 (ξ q)) :=
    ((contDiff_top_to_infty S.hΓcd).comp contDiff_fst).clm_apply hξ
  have hJΓξ : ‖pderiv a b (fun q => J q.1 (Γ q.1 (ξ q))) p‖ ≤ 16 * M_J * M_Γ * (D0 + D1 + D2) := by
    have hb := norm_pderiv_clm_fst_le (contDiff_top_to_infty S.hJcd) S.hMJ_nn S.hMJ hΓcd a b p
    have hsum : ∑ c ∈ Finset.range (a + 1), ((a.choose c : ℕ) : ℝ) * S.MJ_iter c *
        ‖pderiv (a - c) b (fun q => Γ q.1 (ξ q)) p‖ ≤
        ∑ c ∈ Finset.range (a + 1), ((a.choose c : ℕ) : ℝ) * M_J * (4 * M_Γ * (D0 + D1 + D2)) := by
      refine Finset.sum_le_sum fun c hc => ?_
      have hc' : c ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
      have hMc := hMJ_le c (by omega)
      have hΓb := hΓξ_le (a - c) b (by omega)
      have hΓb' : ‖pderiv (a - c) b (fun q => Γ q.1 (ξ q)) p‖ ≤ 4 * M_Γ * (D0 + D1 + D2) := by
        split_ifs at hΓb <;> nlinarith only [hΓb, hMΓ_pos, hD0nn, hD1nn, hD2nn]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hMc (Nat.cast_nonneg _)) hΓb' (norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) hMJ_pos.le)
    have hbin : ∑ c ∈ Finset.range (a + 1), ((a.choose c : ℕ) : ℝ) = (2 : ℝ) ^ a := by
      exact_mod_cast Nat.sum_range_choose a
    have h2a : (2 : ℝ) ^ a ≤ 4 := by
      have ha2 : a ≤ 2 := by omega
      interval_cases a <;> norm_num
    have hfact : ∑ c ∈ Finset.range (a + 1), ((a.choose c : ℕ) : ℝ) * M_J * (4 * M_Γ * (D0 + D1 + D2)) =
        (2 : ℝ) ^ a * M_J * (4 * M_Γ * (D0 + D1 + D2)) := by
      simp_rw [← Finset.sum_mul, hbin]
    calc _ ≤ (2 : ℝ) ^ a * M_J * (4 * M_Γ * (D0 + D1 + D2)) := (hb.trans hsum).trans_eq hfact
      _ ≤ 4 * M_J * (4 * M_Γ * (D0 + D1 + D2)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2a hMJ_pos.le) (by positivity)
      _ = 16 * M_J * M_Γ * (D0 + D1 + D2) := by ring
  -- Bounds on `pderiv c d (A₀ ∘ ξ̃)` for `c + d ≤ 2`
  have hAξ_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q => S.A₀ (q.1, ξ q)) :=
    S.A₀_contDiff.comp (contDiff_fst.prod hξ)
  have hA0_le : ‖S.A₀ (p.1, ξ p)‖ ≤ M_A := by
    have h1 := (S.ub.A_norm_le p.1 (ξ p) hsmall).trans (mul_le_mul_of_nonneg_left hle1 (S.ub.MA_nonneg 1))
    rw [mul_one] at h1
    exact h1.trans hMA1
  have hA1_le : ∀ c d, c + d = 1 → ‖pderiv c d (fun q => S.A₀ (q.1, ξ q)) p‖ ≤ M_A * (1 + D1) := fun c d hcd =>
    pderiv_comp_ord1 S.A₀_contDiff hMA_pos.le
      (fun t v hv => (S.ub.A_iter_le 1 t v hv).trans hMA1)
      hξ hsmall hcd
  have hA2_le : ∀ c d, c + d = 2 →
      ‖pderiv c d (fun q => S.A₀ (q.1, ξ q)) p‖ ≤ 2 * M_A * (1 + D1 + D1 ^ 2 + D2) := fun c d hcd =>
    pderiv_comp_ord2 S.A₀_contDiff hMA_pos.le
      (fun t v hv => (S.ub.A_iter_le 1 t v hv).trans hMA1)
      (fun t v hv => (S.ub.A_iter_le 2 t v hv).trans hMA2)
      hξ hsmall hcd
  -- Bound `pderiv a b (A₀(ξ) (Γ ξ))`
  have hAΓξ : ‖pderiv a b (fun q => S.A₀ (q.1, ξ q) (Γ q.1 (ξ q))) p‖ ≤
      24 * M_A * M_Γ * (D0 + D1 + D1 ^ 2 + D2) := by
    rw [pderiv_clm_apply hAξ_cd hΓcd a b p]
    have hchoose : ∑ c ∈ Finset.range (a + 1), ∑ d ∈ Finset.range (b + 1),
        ((a.choose c * b.choose d : ℕ) : ℝ) = 4 := by
      have hprod : ∑ c ∈ Finset.range (a + 1), ∑ d ∈ Finset.range (b + 1),
          ((a.choose c * b.choose d : ℕ) : ℝ) =
          (∑ c ∈ Finset.range (a + 1), (a.choose c : ℝ)) *
          (∑ d ∈ Finset.range (b + 1), (b.choose d : ℝ)) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by push_cast; ring
      rw [hprod, show ∑ c ∈ Finset.range (a + 1), (a.choose c : ℝ) = (2 : ℝ) ^ a by exact_mod_cast Nat.sum_range_choose a,
        show ∑ d ∈ Finset.range (b + 1), (b.choose d : ℝ) = (2 : ℝ) ^ b by exact_mod_cast Nat.sum_range_choose b,
        ← pow_add, hab]; norm_num
    have hterm : ∀ c ∈ Finset.range (a + 1), ∀ d ∈ Finset.range (b + 1),
        ‖(pderiv c d (fun q => S.A₀ (q.1, ξ q)) p) (pderiv (a - c) (b - d) (fun q => Γ q.1 (ξ q)) p)‖ ≤
          6 * M_A * M_Γ * (D0 + D1 + D1 ^ 2 + D2) := by
      intro c hc d hd
      have hc' : c ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
      have hd' : d ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
      have hMAΓ_nn : 0 ≤ M_A * M_Γ := mul_nonneg hMA_pos.le hMΓ_pos.le
      rcases (by omega : c + d = 0 ∨ c + d = 1 ∨ c + d = 2) with hcd | hcd | hcd
      · have hc0 : c = 0 := by omega
        have hd0 : d = 0 := by omega
        subst hc0 hd0
        have hΓ := hΓξ_le a b (by omega)
        have hΓ' : ‖pderiv (a - 0) (b - 0) (fun q => Γ q.1 (ξ q)) p‖ ≤ 4 * M_Γ * (D0 + D1 + D2) := by
          simp only [Nat.sub_zero]; split_ifs at hΓ <;> nlinarith only [hΓ, hMΓ_pos, hD0nn, hD1nn, hD2nn]
        have h0 : ‖(pderiv 0 0 (fun q => S.A₀ (q.1, ξ q)) p) (pderiv (a - 0) (b - 0) (fun q => Γ q.1 (ξ q)) p)‖ ≤
            M_A * (4 * M_Γ * (D0 + D1 + D2)) :=
          (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hA0_le hΓ' (norm_nonneg _) hMA_pos.le)
        have h1 : 4 * (D0 + D1 + D2) ≤ 6 * (D0 + D1 + D1 ^ 2 + D2) := by
          nlinarith only [hD0nn, hD1nn, hD2nn, sq_nonneg D1]
        have h2 := mul_le_mul_of_nonneg_left h1 hMAΓ_nn
        linarith only [h0, h2, show M_A * (4 * M_Γ * (D0 + D1 + D2)) = M_A * M_Γ * (4 * (D0 + D1 + D2)) by ring,
          show M_A * M_Γ * (6 * (D0 + D1 + D1 ^ 2 + D2)) = 6 * M_A * M_Γ * (D0 + D1 + D1 ^ 2 + D2) by ring]
      · have hA1 := hA1_le c d hcd
        have hΓ := hΓξ_le (a - c) (b - d) (by omega)
        have hΓ' : ‖pderiv (a - c) (b - d) (fun q => Γ q.1 (ξ q)) p‖ ≤ 2 * M_Γ * (D0 + D1) := by
          have : (a - c) + (b - d) = 1 := by omega
          rw [this] at hΓ; norm_num at hΓ; exact hΓ
        have h0 := (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hA1 hΓ' (norm_nonneg _) (by positivity))
        have hD1D0 : D1 * D0 ≤ D1 := by nlinarith only [hle1, hD1nn]
        have h1 : 2 * (1 + D1) * (D0 + D1) ≤ 6 * (D0 + D1 + D1 ^ 2 + D2) := by
          nlinarith only [hD1D0, hD0nn, hD1nn, hD2nn, sq_nonneg D1]
        have h2 := mul_le_mul_of_nonneg_left h1 hMAΓ_nn
        linarith only [h0, h2, show M_A * (1 + D1) * (2 * M_Γ * (D0 + D1)) = M_A * M_Γ * (2 * (1 + D1) * (D0 + D1)) by ring,
          show M_A * M_Γ * (6 * (D0 + D1 + D1 ^ 2 + D2)) = 6 * M_A * M_Γ * (D0 + D1 + D1 ^ 2 + D2) by ring]
      · have hA2 := hA2_le c d hcd
        have hac : a - c = 0 := by omega
        have hbd : b - d = 0 := by omega
        rw [hac, hbd]
        have hΓ := hΓξ_le 0 0 (by omega)
        norm_num at hΓ
        have h0 := (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hA2 hΓ (norm_nonneg _) (by positivity))
        have h1 : 2 * (1 + D1 + D1 ^ 2 + D2) * D0 ≤ 6 * (D0 + D1 + D1 ^ 2 + D2) := by
          have : (D1 + D1 ^ 2 + D2) * D0 ≤ D1 + D1 ^ 2 + D2 := by nlinarith only [hle1, hD1nn, hD2nn, sq_nonneg D1]
          nlinarith only [this, hD0nn, hD1nn, hD2nn, sq_nonneg D1]
        have h2 := mul_le_mul_of_nonneg_left h1 hMAΓ_nn
        linarith only [h0, h2, show 2 * M_A * (1 + D1 + D1 ^ 2 + D2) * (M_Γ * D0) = M_A * M_Γ * (2 * (1 + D1 + D1 ^ 2 + D2) * D0) by ring,
          show M_A * M_Γ * (6 * (D0 + D1 + D1 ^ 2 + D2)) = 6 * M_A * M_Γ * (D0 + D1 + D1 ^ 2 + D2) by ring]
    calc _ ≤ ∑ c ∈ Finset.range (a + 1), ∑ d ∈ Finset.range (b + 1),
          ((a.choose c * b.choose d : ℕ) : ℝ) * (6 * M_A * M_Γ * (D0 + D1 + D1 ^ 2 + D2)) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c hc => ?_)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
          exact mul_le_mul_of_nonneg_left (hterm c hc d hd) (Nat.cast_nonneg _)
      _ = (∑ c ∈ Finset.range (a + 1), ∑ d ∈ Finset.range (b + 1),
            ((a.choose c * b.choose d : ℕ) : ℝ)) * (6 * M_A * M_Γ * (D0 + D1 + D1 ^ 2 + D2)) := by
          simp only [← Finset.sum_mul]
      _ = 24 * M_A * M_Γ * (D0 + D1 + D1 ^ 2 + D2) := by rw [hchoose]; ring
  -- Bound `pderiv a b (Q₀(ξ))`
  have hQξ : ‖pderiv a b (fun q => S.Q₀ (q.1, ξ q)) p‖ ≤ 2 * M_Q * (D0 + D1 + D1 ^ 2 + D2) :=
    pderiv_comp_ord2_zero S.Q₀_contDiff (fun t => S.hAQ.2.2.2.2.2.1 t 0) S.ub.r₀_pos hMQ_pos.le
      (fun t v hv => (S.ub.Q_iter_le 1 t v hv).trans hMQ1)
      (fun t v hv => (S.ub.Q_iter_le 2 t v hv).trans hMQ2)
      (fun t v hv => (S.ub.Q_iter_le 3 t v hv).trans hMQ3)
      hξ hsmall hab
  -- Bound `pderiv a b R0`
  have hR0_bd : ‖pderiv a b (fun q => -(J q.1 (Γ q.1 (ξ q)) + S.A₀ (q.1, ξ q) (Γ q.1 (ξ q)) + S.Q₀ (q.1, ξ q))) p‖ ≤
      (16 * M_J * M_Γ + 24 * M_A * M_Γ + 2 * M_Q) * (D0 + D1 + D1 ^ 2 + D2) := by
    have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q => J q.1 (Γ q.1 (ξ q))) :=
      ((contDiff_top_to_infty S.hJcd).comp contDiff_fst).clm_apply hΓcd
    have h2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q => S.A₀ (q.1, ξ q) (Γ q.1 (ξ q))) :=
      hAξ_cd.clm_apply hΓcd
    have h3 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q => S.Q₀ (q.1, ξ q)) :=
      S.Q₀_contDiff.comp (contDiff_fst.prod hξ)
    rw [pderiv_neg ((h1.add h2).add h3), pderiv_add (h1.add h2) h3, pderiv_add h1 h2]
    dsimp only; rw [norm_neg]
    have t1 := norm_add_le (pderiv a b (fun q => J q.1 (Γ q.1 (ξ q))) p +
        pderiv a b (fun q => S.A₀ (q.1, ξ q) (Γ q.1 (ξ q))) p) (pderiv a b (fun q => S.Q₀ (q.1, ξ q)) p)
    have t2 := norm_add_le (pderiv a b (fun q => J q.1 (Γ q.1 (ξ q))) p)
      (pderiv a b (fun q => S.A₀ (q.1, ξ q) (Γ q.1 (ξ q))) p)
    have hJΓξ' : 16 * M_J * M_Γ * (D0 + D1 + D2) ≤ 16 * M_J * M_Γ * (D0 + D1 + D1 ^ 2 + D2) := by
      have : 0 ≤ 16 * M_J * M_Γ := by positivity
      nlinarith only [this, sq_nonneg D1]
    linarith only [t1, t2, hJΓξ, hJΓξ', hAΓξ, hQξ]
  -- Bound commutator of `J`
  have hcommJ : ‖∑ c ∈ Finset.range a, ((a.choose (c + 1) : ℕ) : ℝ) •
      (iteratedDeriv (c + 1) J p.1) (pderiv (a - (c + 1)) b (dt ξ) p)‖ ≤ 4 * M_J * (D1 + D2) := by
    have hterm : ∀ c ∈ Finset.range a,
        ‖((a.choose (c + 1) : ℕ) : ℝ) • (iteratedDeriv (c + 1) J p.1) (pderiv (a - (c + 1)) b (dt ξ) p)‖ ≤
          ((a.choose (c + 1) : ℕ) : ℝ) * M_J * (D1 + D2) := by
      intro c hc
      have hc' : c + 1 ≤ a := Finset.mem_range.mp hc
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have hJc : ‖iteratedDeriv (c + 1) J p.1‖ ≤ M_J :=
        (S.hMJ (c + 1) p.1).trans (hMJ_le (c + 1) (by omega))
      have hdt_ord : ‖pderiv (a - (c + 1)) b (dt ξ) p‖ ≤ D1 + D2 := by
        rw [pderiv_dt hξ]
        have h1 := norm_pderiv_le_derivSum ξ (a := a - (c + 1) + 1) (b := b) p
        rcases (by omega : a - (c + 1) + 1 + b = 1 ∨ a - (c + 1) + 1 + b = 2) with heq | heq
        · rw [heq] at h1; linarith only [h1, hD2nn]
        · rw [heq] at h1; linarith only [h1, hD1nn]
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hJc hdt_ord (norm_nonneg _) hMJ_pos.le)
    have hsum_ch : ∑ c ∈ Finset.range a, ((a.choose (c + 1) : ℕ) : ℝ) ≤ 4 := by
      have ha2 : a ≤ 2 := by omega
      interval_cases a <;> norm_num [Finset.sum_range_succ]
    calc _ ≤ ∑ c ∈ Finset.range a, ((a.choose (c + 1) : ℕ) : ℝ) * M_J * (D1 + D2) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
      _ = (∑ c ∈ Finset.range a, ((a.choose (c + 1) : ℕ) : ℝ)) * M_J * (D1 + D2) := by
          simp only [← Finset.sum_mul]
      _ ≤ 4 * M_J * (D1 + D2) := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hsum_ch hMJ_pos.le) (by linarith only [hD1nn, hD2nn])
  -- Bound commutator of `A₀`
  have hcommA : ‖∑ c ∈ Finset.range (a + 1), ∑ d ∈ Finset.range (b + 1),
      if c = 0 ∧ d = 0 then (0 : V)
      else ((a.choose c * b.choose d : ℕ) : ℝ) •
        (pderiv c d (fun q => S.A₀ (q.1, ξ q)) p) (pderiv (a - c) (b - d) (dt ξ) p)‖ ≤
      8 * M_A * (D1 + D1 ^ 2 + D1 ^ 3 + D2 + D1 * D2) := by
    have hchoose : ∑ c ∈ Finset.range (a + 1), ∑ d ∈ Finset.range (b + 1),
        ((a.choose c * b.choose d : ℕ) : ℝ) = 4 := by
      have hprod : ∑ c ∈ Finset.range (a + 1), ∑ d ∈ Finset.range (b + 1),
          ((a.choose c * b.choose d : ℕ) : ℝ) =
          (∑ c ∈ Finset.range (a + 1), (a.choose c : ℝ)) *
          (∑ d ∈ Finset.range (b + 1), (b.choose d : ℝ)) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by push_cast; ring
      rw [hprod, show ∑ c ∈ Finset.range (a + 1), (a.choose c : ℝ) = (2 : ℝ) ^ a by exact_mod_cast Nat.sum_range_choose a,
        show ∑ d ∈ Finset.range (b + 1), (b.choose d : ℝ) = (2 : ℝ) ^ b by exact_mod_cast Nat.sum_range_choose b,
        ← pow_add, hab]; norm_num
    have hterm : ∀ c ∈ Finset.range (a + 1), ∀ d ∈ Finset.range (b + 1),
        ‖if c = 0 ∧ d = 0 then (0 : V)
          else ((a.choose c * b.choose d : ℕ) : ℝ) •
            (pderiv c d (fun q => S.A₀ (q.1, ξ q)) p) (pderiv (a - c) (b - d) (dt ξ) p)‖ ≤
          ((a.choose c * b.choose d : ℕ) : ℝ) * (2 * M_A * (D1 + D1 ^ 2 + D1 ^ 3 + D2 + D1 * D2)) := by
      intro c hc d hd
      have hc' : c ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
      have hd' : d ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
      split_ifs with h0
      · rw [norm_zero]; positivity
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        rcases (by omega : c + d = 1 ∨ c + d = 2) with hcd | hcd
        · have hA1 := hA1_le c d hcd
          have hdt2 : ‖pderiv (a - c) (b - d) (dt ξ) p‖ ≤ D2 := by
            rw [pderiv_dt hξ]
            have h1 := norm_pderiv_le_derivSum ξ (a := a - c + 1) (b := b - d) p
            have hord : a - c + 1 + (b - d) = 2 := by omega
            rwa [hord] at h1
          have h0 := (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hA1 hdt2 (norm_nonneg _) (by positivity))
          have hD1cb : 0 ≤ D1 ^ 3 := pow_nonneg hD1nn 3
          have hD1D2 : 0 ≤ D1 * D2 := mul_nonneg hD1nn hD2nn
          have h1 : (1 + D1) * D2 ≤ 2 * (D1 + D1 ^ 2 + D1 ^ 3 + D2 + D1 * D2) := by
            nlinarith only [hD1nn, hD2nn, sq_nonneg D1, hD1cb, hD1D2]
          have h2 := mul_le_mul_of_nonneg_left h1 hMA_pos.le
          linarith only [h0, h2, show M_A * (1 + D1) * D2 = M_A * ((1 + D1) * D2) by ring,
            show M_A * (2 * (D1 + D1 ^ 2 + D1 ^ 3 + D2 + D1 * D2)) = 2 * M_A * (D1 + D1 ^ 2 + D1 ^ 3 + D2 + D1 * D2) by ring]
        · have hA2 := hA2_le c d hcd
          have hac : a - c = 0 := by omega
          have hbd : b - d = 0 := by omega
          rw [hac, hbd, pderiv_zero_zero]
          have h0 := (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hA2 hdt (norm_nonneg _) (by positivity))
          have hrew : 2 * M_A * (1 + D1 + D1 ^ 2 + D2) * D1 =
              2 * M_A * (D1 + D1 ^ 2 + D1 ^ 3 + D1 * D2) := by ring
          nlinarith only [h0, hrew, hMA_pos, hD2nn]
    calc _ ≤ ∑ c ∈ Finset.range (a + 1), ∑ d ∈ Finset.range (b + 1),
          ((a.choose c * b.choose d : ℕ) : ℝ) * (2 * M_A * (D1 + D1 ^ 2 + D1 ^ 3 + D2 + D1 * D2)) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c hc => ?_)
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => hterm c hc d hd)
      _ = (∑ c ∈ Finset.range (a + 1), ∑ d ∈ Finset.range (b + 1),
            ((a.choose c * b.choose d : ℕ) : ℝ)) * (2 * M_A * (D1 + D1 ^ 2 + D1 ^ 3 + D2 + D1 * D2)) := by
          simp only [← Finset.sum_mul]
      _ = 8 * M_A * (D1 + D1 ^ 2 + D1 ^ 3 + D2 + D1 * D2) := by rw [hchoose]; ring
  -- Combine all three parts
  unfold pdeRhs
  have t1 := norm_sub_le (pderiv a b (fun q => -(J q.1 (Γ q.1 (ξ q)) + S.A₀ (q.1, ξ q) (Γ q.1 (ξ q)) + S.Q₀ (q.1, ξ q))) p -
      ∑ c ∈ Finset.range a, ((a.choose (c + 1) : ℕ) : ℝ) •
        (iteratedDeriv (c + 1) J p.1) (pderiv (a - (c + 1)) b (dt ξ) p))
      (∑ c ∈ Finset.range (a + 1), ∑ d ∈ Finset.range (b + 1),
        if c = 0 ∧ d = 0 then (0 : V)
        else ((a.choose c * b.choose d : ℕ) : ℝ) •
          (pderiv c d (fun q => S.A₀ (q.1, ξ q)) p) (pderiv (a - c) (b - d) (dt ξ) p))
  have t2 := norm_sub_le (pderiv a b (fun q => -(J q.1 (Γ q.1 (ξ q)) + S.A₀ (q.1, ξ q) (Γ q.1 (ξ q)) + S.Q₀ (q.1, ξ q))) p)
      (∑ c ∈ Finset.range a, ((a.choose (c + 1) : ℕ) : ℝ) •
        (iteratedDeriv (c + 1) J p.1) (pderiv (a - (c + 1)) b (dt ξ) p))
  have hD1sq := sq_nonneg D1
  have hD1cb : 0 ≤ D1 ^ 3 := pow_nonneg hD1nn 3
  have hD1D2 : 0 ≤ D1 * D2 := mul_nonneg hD1nn hD2nn
  have hK3_def : K3 = 16 * M_J * M_Γ + 24 * M_A * M_Γ + 2 * M_Q + 4 * M_J + 8 * M_A := rfl
  rw [hK3_def]
  have hr1 : (16 * M_J * M_Γ + 24 * M_A * M_Γ + 2 * M_Q) * (D0 + D1 + D1 ^ 2 + D2) ≤
      (16 * M_J * M_Γ + 24 * M_A * M_Γ + 2 * M_Q) * (D0 + D1 + D1 ^ 2 + D1 ^ 3 + D2 + D1 * D2) :=
    mul_le_mul_of_nonneg_left (by linarith only [hD1cb, hD1D2]) (by positivity)
  have hr2 : 4 * M_J * (D1 + D2) ≤ 4 * M_J * (D0 + D1 + D1 ^ 2 + D1 ^ 3 + D2 + D1 * D2) :=
    mul_le_mul_of_nonneg_left (by linarith only [hD0nn, hD1sq, hD1cb, hD1D2]) (by positivity)
  have hr3 : 8 * M_A * (D1 + D1 ^ 2 + D1 ^ 3 + D2 + D1 * D2) ≤
      8 * M_A * (D0 + D1 + D1 ^ 2 + D1 ^ 3 + D2 + D1 * D2) :=
    mul_le_mul_of_nonneg_left (by linarith only [hD0nn]) (by positivity)
  linarith only [t1, t2, hR0_bd, hcommJ, hcommA, hr1, hr2, hr3]

set_option maxHeartbeats 2400000 in
/-- Stage 3: `H² → H³` on `[-1/2, 1/2]` and `C¹` `L∞` bound on `[-3/8, 3/8]`. -/
theorem bootstrap_H3_and_C1 {J Γ A Q} (S : CylSetup V J Γ A Q) :
    ∃ ε3 > 0, ε3 ≤ min S.ub.r₀ 1 ∧ 2 * (S.ub.MA 1 * ε3) ^ 2 ≤ (1 / 2) * S.m ^ 2 ∧
      ∃ C3 B1 : ℝ, 0 < C3 ∧ 1 ≤ B1 ∧
        ∀ {ξ : ℝ × ℝ → V}, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ →
          (∀ t s, ξ (t + 1, s) = ξ (t, s)) →
          (∀ t s, |s| ≤ 1 → ‖ξ (t, s)‖ < ε3) →
          AN.ConnectingCylinderEquation J Γ A Q ξ →
          orderL2Sq ξ 1 (1 / 2) ≤ C3 * cylL2Sq ξ ∧
          orderL2Sq ξ 2 (1 / 2) ≤ C3 * cylL2Sq ξ ∧
          orderL2Sq ξ 3 (1 / 2) ≤ C3 * cylL2Sq ξ ∧
          (∀ t s, |s| ≤ 3 / 8 → derivSum ξ 1 (t, s) ≤ B1) := by
  obtain ⟨K_ell, hK_pos, hEll⟩ := perturbed_elliptic_H1 S
  obtain ⟨ε2, hε2_pos, hε2_le, hε2_abs, C2, hC2_pos, hH2⟩ := bootstrap_H2 S
  obtain ⟨K3, hK3_pos, hRhs2⟩ := pdeRhs_ord2_bound S
  -- Fixed L⁴ and L⁶ constants on `[-5/8, 5/8]` from `[5/8, 3/4]`
  set K_cut1 : ℝ := 1 + 2 * (S.C_cut / (3 / 4 - 5 / 8)) ^ 2
  have hKcut1_pos : 0 < K_cut1 := by positivity
  set K_L4_1 : ℝ := 8 * C2 * (K_cut1 * C2 + 3 * C2)
  set K_L6_1 : ℝ := 160 * (K_cut1 * C2 + 3 * C2) ^ 3
  have hKL4_1_nn : 0 ≤ K_L4_1 := by positivity
  have hKL6_1_nn : 0 ≤ K_L6_1 := by positivity
  -- Absorption constant for `Φ₃(ρ) = (5/8 - ρ)^2 * orderL2Sq ξ 3 ρ`
  set M_abs3 : ℝ := 300000 * K_ell * K3 ^ 2 * C2
  have hMabs3_pos : 0 < M_abs3 := by positivity
  set ε_q3 : ℝ := 1 / (2 * Real.sqrt M_abs3 + 1)
  set ε3 : ℝ := min ε2 ε_q3
  have hε_q3_pos : 0 < ε_q3 := div_pos zero_lt_one (by positivity)
  have hε3_pos : 0 < ε3 := lt_min hε2_pos hε_q3_pos
  have hε3_le2 : ε3 ≤ ε2 := min_le_left _ _
  have hε3_le : ε3 ≤ min S.ub.r₀ 1 := hε3_le2.trans hε2_le
  have hε3_abs : 2 * (S.ub.MA 1 * ε3) ^ 2 ≤ (1 / 2) * S.m ^ 2 := by
    have h1 := pow_le_pow_left₀ (mul_nonneg (S.ub.MA_nonneg 1) hε3_pos.le)
      (mul_le_mul_of_nonneg_left hε3_le2 (S.ub.MA_nonneg 1)) 2
    linarith only [h1, hε2_abs]
  have hε3_Mabs : M_abs3 * ε3 ^ 2 ≤ 1 / 2 := by
    have h1 : ε3 ≤ ε_q3 := min_le_right _ _
    have h2 : Real.sqrt M_abs3 * ε3 ≤ 1 / 2 := by
      have hden : 0 < 2 * Real.sqrt M_abs3 + 1 := by positivity
      calc Real.sqrt M_abs3 * ε3 ≤ Real.sqrt M_abs3 * ε_q3 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
        _ ≤ 1 / 2 := by
          simp only [ε_q3]; rw [mul_one_div, div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
          linarith only
    have hsq := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) hε3_pos.le) h2 2
    rw [mul_pow, Real.sq_sqrt hMabs3_pos.le] at hsq
    linarith only [hsq]
  set A3_coeff : ℝ :=
    K_ell * (17 * C2 + 36 * K3 ^ 2 * (1 + 2 * C2 + 3 * C2 +
      16 * K_L4_1 * (2 * ε3 ^ 2) + 32 * K_L6_1 * (2 * ε3 ^ 2) ^ 2 +
      324 * C2 ^ 2 * (1 + 32 * S.C_cut ^ 2) * (2 * ε3 ^ 2)))
  have hA3_pos : 0 < A3_coeff := by positivity
  set C3 : ℝ := max C2 (128 * A3_coeff)
  have hC3_pos : 0 < C3 := lt_of_lt_of_le hC2_pos (le_max_left _ _)
  set B1 : ℝ := max 1 (2 * Real.sqrt (4 * (1 + (S.C_cut / (1 / 2 - 3 / 8)) ^ 2) * (4 * C3 * (2 * ε3 ^ 2))))
  refine ⟨ε3, hε3_pos, hε3_le, hε3_abs, C3, B1, hC3_pos, le_max_left _ _,
    fun {ξ} hξ hper hsmall hξeq => ?_⟩
  have hsmall2 : ∀ t s, |s| ≤ 1 → ‖ξ (t, s)‖ < ε2 := fun t s hs => (hsmall t s hs).trans_le hε3_le2
  obtain ⟨hH1_bd, hH2_bd⟩ := hH2 hξ hper hsmall2 hξeq
  set E0 := cylL2Sq ξ
  have hE0_nn : 0 ≤ E0 := cylIntSq_nonneg 1 ξ
  have hE0_le : E0 ≤ 2 * ε3 ^ 2 := cylL2Sq_le_two_mul_sq hξ.continuous hε3_pos.le hsmall
  have hE1_34 : orderL2Sq ξ 1 (3 / 4) ≤ C2 * E0 :=
    (orderL2Sq_mono hξ 1 (by norm_num) (by norm_num)).trans hH1_bd
  -- Global `L⁴` and `L⁶` bounds on `[-5/8, 5/8]` for `dt ξ` and `ds ξ`
  have hdt_34 : cylIntSq (3 / 4) (dt ξ) ≤ C2 * E0 :=
    (cylIntSq_pderiv_le_orderL2Sq ξ (a := 1) (b := 0) (3 / 4)).trans hE1_34
  have hds_34 : cylIntSq (3 / 4) (ds ξ) ≤ C2 * E0 :=
    (cylIntSq_pderiv_le_orderL2Sq ξ (a := 0) (b := 1) (3 / 4)).trans hE1_34
  have hdtt_34 : cylIntSq (3 / 4) (dt (dt ξ)) ≤ C2 * E0 :=
    (cylIntSq_pderiv_le_orderL2Sq ξ (a := 2) (b := 0) (3 / 4)).trans hH2_bd
  have hdst_34 : cylIntSq (3 / 4) (ds (dt ξ)) ≤ C2 * E0 :=
    (cylIntSq_pderiv_le_orderL2Sq ξ (a := 1) (b := 1) (3 / 4)).trans hH2_bd
  have htds_34 : cylIntSq (3 / 4) (dt (ds ξ)) ≤ C2 * E0 := by
    have heq : dt (ds ξ) = pderiv 1 1 ξ := by ext p; exact (ds_dt_eq_dt_ds hξ p).symm
    rw [heq]; exact (cylIntSq_pderiv_le_orderL2Sq ξ (a := 1) (b := 1) (3 / 4)).trans hH2_bd
  have hdss_34 : cylIntSq (3 / 4) (ds (ds ξ)) ≤ C2 * E0 :=
    (cylIntSq_pderiv_le_orderL2Sq ξ (a := 0) (b := 2) (3 / 4)).trans hH2_bd
  have hL4_58 : cylIntL4 (5 / 8) (dt ξ) + cylIntL4 (5 / 8) (ds ξ) ≤ K_L4_1 * E0 ^ 2 := by
    have hKcut1_eq : 1 + 2 * (S.C_cut / (3 / 4 - 5 / 8)) ^ 2 = K_cut1 := rfl
    have h1 := cylIntL4_cutoff_le (r₁ := 5 / 8) (r₂ := 3 / 4) (by norm_num) (by norm_num) (by norm_num)
      S.hC_cut_pos.le (S.hC_cut (by norm_num)) (contDiff_dt hξ) (periodic_dt hξ hper)
    have h2 := cylIntL4_cutoff_le (r₁ := 5 / 8) (r₂ := 3 / 4) (by norm_num) (by norm_num) (by norm_num)
      S.hC_cut_pos.le (S.hC_cut (by norm_num)) (contDiff_ds hξ) (periodic_ds hξ hper)
    rw [hKcut1_eq] at h1 h2
    have h1' : cylIntL4 (5 / 8) (dt ξ) ≤ 4 * (C2 * E0) * (K_cut1 * (C2 * E0) + 3 * (C2 * E0)) :=
      h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hdt_34 (by norm_num))
        (by nlinarith only [hdt_34, hdtt_34, hdst_34, hKcut1_pos])
        (add_nonneg (add_nonneg (mul_nonneg hKcut1_pos.le (cylIntSq_nonneg _ _)) (cylIntSq_nonneg _ _))
          (mul_nonneg (by norm_num) (cylIntSq_nonneg _ _)))
        (by positivity))
    have h2' : cylIntL4 (5 / 8) (ds ξ) ≤ 4 * (C2 * E0) * (K_cut1 * (C2 * E0) + 3 * (C2 * E0)) :=
      h2.trans (mul_le_mul (mul_le_mul_of_nonneg_left hds_34 (by norm_num))
        (by nlinarith only [hds_34, htds_34, hdss_34, hKcut1_pos])
        (add_nonneg (add_nonneg (mul_nonneg hKcut1_pos.le (cylIntSq_nonneg _ _)) (cylIntSq_nonneg _ _))
          (mul_nonneg (by norm_num) (cylIntSq_nonneg _ _)))
        (by positivity))
    exact (add_le_add h1' h2').trans_eq (by simp only [K_L4_1]; ring)
  have hL6_58 : cylIntL6 (5 / 8) (dt ξ) + cylIntL6 (5 / 8) (ds ξ) ≤ K_L6_1 * E0 ^ 3 := by
    have hKcut1_eq : 1 + 2 * (S.C_cut / (3 / 4 - 5 / 8)) ^ 2 = K_cut1 := rfl
    have h1 := cylIntL6_cutoff_le (r₁ := 5 / 8) (r₂ := 3 / 4) (by norm_num) (by norm_num) (by norm_num)
      S.hC_cut_pos.le (S.hC_cut (by norm_num)) (contDiff_dt hξ) (periodic_dt hξ hper)
    have h2 := cylIntL6_cutoff_le (r₁ := 5 / 8) (r₂ := 3 / 4) (by norm_num) (by norm_num) (by norm_num)
      S.hC_cut_pos.le (S.hC_cut (by norm_num)) (contDiff_ds hξ) (periodic_ds hξ hper)
    rw [hKcut1_eq] at h1 h2
    have h1' : cylIntL6 (5 / 8) (dt ξ) ≤ 80 * ((K_cut1 * C2 + 3 * C2) * E0) ^ 3 :=
      h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (add_nonneg (add_nonneg (mul_nonneg hKcut1_pos.le (cylIntSq_nonneg _ _)) (cylIntSq_nonneg _ _))
          (mul_nonneg (by norm_num) (cylIntSq_nonneg _ _)))
        (by nlinarith only [hdt_34, hdtt_34, hdst_34, hKcut1_pos]) 3) (by norm_num))
    have h2' : cylIntL6 (5 / 8) (ds ξ) ≤ 80 * ((K_cut1 * C2 + 3 * C2) * E0) ^ 3 :=
      h2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (add_nonneg (add_nonneg (mul_nonneg hKcut1_pos.le (cylIntSq_nonneg _ _)) (cylIntSq_nonneg _ _))
          (mul_nonneg (by norm_num) (cylIntSq_nonneg _ _)))
        (by nlinarith only [hds_34, htds_34, hdss_34, hKcut1_pos]) 3) (by norm_num))
    exact (add_le_add h1' h2').trans_eq (by simp only [K_L6_1]; ring)
  -- Apply `iter_absorb` to `Φ(ρ) = (5/8 - ρ)^2 * orderL2Sq ξ 3 ρ` on `0 ≤ ρ < 5/8`
  set R : ℝ := 5 / 8
  have hR_le34 : R ≤ 3 / 4 := by norm_num [R]
  have hR_le1 : R ≤ 1 := by norm_num [R]
  let Φ : ℝ → ℝ := fun ρ => (R - ρ) ^ 2 * orderL2Sq ξ 3 ρ
  have hΦ_bd : ∀ ρ, 0 ≤ ρ → ρ < R → Φ ρ ≤ orderL2Sq ξ 3 R := fun ρ hρ0 hρR => by
    have hmono := orderL2Sq_mono hξ 3 hρ0 hρR.le
    have hsq1 : (R - ρ) ^ 2 ≤ 1 := by nlinarith only [hρ0, hρR, hR_le1]
    calc Φ ρ = (R - ρ) ^ 2 * orderL2Sq ξ 3 ρ := rfl
      _ ≤ 1 * orderL2Sq ξ 3 R := mul_le_mul hsq1 hmono (orderL2Sq_nonneg ξ 3 ρ) zero_le_one
      _ = orderL2Sq ξ 3 R := one_mul _
  have hΦ_step : ∀ ρ, 0 ≤ ρ → ρ < R → Φ ρ ≤ A3_coeff * E0 + (1 / 2) * Φ ((R + ρ) / 2) := by
    intro ρ hρ0 hρR
    set r₂ : ℝ := (R + ρ) / 2
    set rm : ℝ := (R + 3 * ρ) / 4
    have hgap1 : rm - ρ = (R - ρ) / 4 := by simp only [rm]; ring
    have hgap2 : r₂ - rm = (R - ρ) / 4 := by simp only [r₂, rm]; ring
    have hgap3 : R - r₂ = (R - ρ) / 2 := by simp only [r₂]; ring
    have hρm : ρ < rm := by rw [← sub_pos, hgap1]; exact div_pos (sub_pos.mpr hρR) (by norm_num)
    have hmr2 : rm < r₂ := by rw [← sub_pos, hgap2]; exact div_pos (sub_pos.mpr hρR) (by norm_num)
    have hr2R : r₂ < R := by rw [← sub_pos, hgap3]; exact div_pos (sub_pos.mpr hρR) (by norm_num)
    have hrm0 : 0 ≤ rm := by linarith only [hρ0, hρm]
    have hr20 : 0 ≤ r₂ := by linarith only [hrm0, hmr2]
    have hrm1 : rm ≤ 1 := by linarith only [hmr2, hr2R, hR_le1]
    have hr21 : r₂ ≤ 1 := by linarith only [hr2R, hR_le1]
    -- Apply `perturbed_elliptic_H1` on `[ρ, rm]` to each `pderiv a (2 - a) ξ`
    have hell_a : ∀ a ∈ Finset.range 3,
        cylIntSq ρ (ds (pderiv a (2 - a) ξ)) + cylIntSq ρ (dt (pderiv a (2 - a) ξ)) ≤
          K_ell * ((1 / (rm - ρ) ^ 2 + 1) * cylIntSq rm (pderiv a (2 - a) ξ) +
            cylIntSq rm (pdeRhs S ξ a (2 - a))) := fun a _ =>
      hEll hε3_pos (hε3_le.trans (min_le_left _ _)) hε3_abs hξ (contDiff_pderiv hξ a (2 - a))
        (contDiff_pdeRhs S hξ a (2 - a)) (periodic_pderiv hξ hper a (2 - a)) hsmall
        (fun t s => pderiv_pde_identity S hξ hξeq a (2 - a) t s) hρ0 hρm hrm1
    -- Bound `cylIntL4 rm` of `dt ξ, ds ξ` by their `[-5/8, 5/8]` values
    have hL4_mono : ∀ u : ℝ × ℝ → V, Continuous u → cylIntL4 rm u ≤ cylIntL4 R u := fun u hu => by
      unfold cylIntL4
      refine MeasureTheory.setIntegral_mono_set ?_ (Filter.Eventually.of_forall fun _ =>
        integral_nonneg fun _ => by positivity)
        (Filter.Eventually.of_forall (Set.Icc_subset_Icc (by linarith only [hmr2, hr2R]) (by linarith only [hmr2, hr2R])))
      have heq : (fun s => ∫ t in Set.Icc (0 : ℝ) 1, ‖u (t, s)‖ ^ 4) =
          fun s => ∫ t in (0 : ℝ)..1, ‖u (t, s)‖ ^ 4 := funext fun s => integral_Icc_eq_interval zero_le_one _
      rw [heq]; exact (continuous_param_integral (hu.norm.pow 4)).integrableOn_Icc
    have hL6_mono : ∀ u : ℝ × ℝ → V, Continuous u → cylIntL6 rm u ≤ cylIntL6 R u := fun u hu => by
      unfold cylIntL6
      refine MeasureTheory.setIntegral_mono_set ?_ (Filter.Eventually.of_forall fun _ =>
        integral_nonneg fun _ => by positivity)
        (Filter.Eventually.of_forall (Set.Icc_subset_Icc (by linarith only [hmr2, hr2R]) (by linarith only [hmr2, hr2R])))
      have heq : (fun s => ∫ t in Set.Icc (0 : ℝ) 1, ‖u (t, s)‖ ^ 6) =
          fun s => ∫ t in (0 : ℝ)..1, ‖u (t, s)‖ ^ 6 := funext fun s => integral_Icc_eq_interval zero_le_one _
      rw [heq]; exact (continuous_param_integral (hu.norm.pow 6)).integrableOn_Icc
    -- Bound `∑_{a < 3} cylIntL4 rm (pderiv a (2 - a) ξ)` via `cylIntL4_cutoff_le` on `[rm, r₂]`
    have hL4_D2 : ∑ a ∈ Finset.range 3, cylIntL4 rm (pderiv a (2 - a) ξ) ≤
        12 * (C2 * E0) * ((1 + 32 * S.C_cut ^ 2 / (R - ρ) ^ 2) * (C2 * E0) + 3 * orderL2Sq ξ 3 r₂) := by
      have hcut : 2 * (S.C_cut / (r₂ - rm)) ^ 2 = 32 * S.C_cut ^ 2 / (R - ρ) ^ 2 := by
        rw [hgap2]; field_simp [sub_ne_zero.mpr hρR.ne']; ring
      have hK_nn : 0 ≤ 1 + 32 * S.C_cut ^ 2 / (R - ρ) ^ 2 := by positivity
      have hterm : ∀ a ∈ Finset.range 3,
          cylIntL4 rm (pderiv a (2 - a) ξ) ≤
            4 * (C2 * E0) * ((1 + 32 * S.C_cut ^ 2 / (R - ρ) ^ 2) * (C2 * E0) + 3 * orderL2Sq ξ 3 r₂) := by
        intro a ha
        have ha' : a ≤ 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        have h1 := cylIntL4_cutoff_le hrm0 hmr2 hr21 S.hC_cut_pos.le (S.hC_cut hmr2)
          (contDiff_pderiv hξ a (2 - a)) (periodic_pderiv hξ hper a (2 - a))
        rw [hcut] at h1
        have hw_r2 : cylIntSq r₂ (pderiv a (2 - a) ξ) ≤ C2 * E0 := by
          have := cylIntSq_pderiv_le_orderL2Sq ξ (a := a) (b := 2 - a) r₂
          rw [show a + (2 - a) = 2 by omega] at this
          exact this.trans ((orderL2Sq_mono hξ 2 hr20 (hr2R.le.trans hR_le34)).trans hH2_bd)
        have hdt_w : cylIntSq r₂ (dt (pderiv a (2 - a) ξ)) ≤ orderL2Sq ξ 3 r₂ := by
          rw [← pderiv_succ_left hξ a (2 - a)]
          have := cylIntSq_pderiv_le_orderL2Sq ξ (a := a + 1) (b := 2 - a) r₂
          rwa [show a + 1 + (2 - a) = 3 by omega] at this
        have hds_w : cylIntSq r₂ (ds (pderiv a (2 - a) ξ)) ≤ orderL2Sq ξ 3 r₂ := by
          change cylIntSq r₂ (pderiv a (2 - a + 1) ξ) ≤ _
          have := cylIntSq_pderiv_le_orderL2Sq ξ (a := a) (b := 2 - a + 1) r₂
          rwa [show a + (2 - a + 1) = 3 by omega] at this
        exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hw_r2 (by norm_num))
          (by nlinarith only [hw_r2, hdt_w, hds_w, hK_nn, orderL2Sq_nonneg ξ 3 r₂])
          (add_nonneg (add_nonneg (mul_nonneg hK_nn (cylIntSq_nonneg _ _)) (cylIntSq_nonneg _ _))
            (mul_nonneg (by norm_num) (cylIntSq_nonneg _ _)))
          (by positivity))
      calc ∑ a ∈ Finset.range 3, cylIntL4 rm (pderiv a (2 - a) ξ)
          ≤ ∑ _a ∈ Finset.range 3,
              4 * (C2 * E0) * ((1 + 32 * S.C_cut ^ 2 / (R - ρ) ^ 2) * (C2 * E0) + 3 * orderL2Sq ξ 3 r₂) :=
            Finset.sum_le_sum hterm
        _ = _ := by simp [Finset.sum_const, Finset.card_range]; ring
    -- Bound `cylIntSq rm (pdeRhs S ξ a (2 - a))` for `a < 3`
    have hRhs_L2 : ∀ a ∈ Finset.range 3,
        cylIntSq rm (pdeRhs S ξ a (2 - a)) ≤
          12 * K3 ^ 2 * (E0 + 2 * C2 * E0 + 3 * C2 * E0 +
            16 * K_L4_1 * E0 ^ 2 + 32 * K_L6_1 * E0 ^ 3 +
            324 * (C2 * E0) * ((1 + 32 * S.C_cut ^ 2 / (R - ρ) ^ 2) * (C2 * E0) + 3 * orderL2Sq ξ 3 r₂)) := by
      intro a ha
      have ha' : a ≤ 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have hab : a + (2 - a) = 2 := by omega
      have hpt : ∀ t s, |s| ≤ rm →
          ‖pdeRhs S ξ a (2 - a) (t, s)‖ ^ 2 ≤
            12 * K3 ^ 2 * (‖ξ (t, s)‖ ^ 2 + derivSum ξ 1 (t, s) ^ 2 + derivSum ξ 2 (t, s) ^ 2 +
              16 * (‖dt ξ (t, s)‖ ^ 4 + ‖ds ξ (t, s)‖ ^ 4) +
              32 * (‖dt ξ (t, s)‖ ^ 6 + ‖ds ξ (t, s)‖ ^ 6) +
              27 * ∑ i ∈ Finset.range 3, ‖pderiv i (2 - i) ξ (t, s)‖ ^ 4) := by
        intro t s hs
        have hs1 : |s| ≤ 1 := hs.trans hrm1
        have hsm := hsmall t s hs1
        have hrb := hRhs2 hξ (hsm.trans_le (hε3_le.trans (min_le_left _ _)))
          (hsm.le.trans (hε3_le.trans (min_le_right _ _))) hab
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hrb 2
        rw [mul_pow] at hsq
        set x0 := ‖ξ (t, s)‖
        set x1 := derivSum ξ 1 (t, s)
        set x2 := derivSum ξ 2 (t, s)
        have h6sum : (x0 + x1 + x1 ^ 2 + x1 ^ 3 + x2 + x1 * x2) ^ 2 ≤
            6 * (x0 ^ 2 + x1 ^ 2 + x1 ^ 4 + x1 ^ 6 + x2 ^ 2 + x1 ^ 2 * x2 ^ 2) := by
          nlinarith only [sq_nonneg (x0 - x1), sq_nonneg (x0 - x1 ^ 2), sq_nonneg (x0 - x1 ^ 3),
            sq_nonneg (x0 - x2), sq_nonneg (x0 - x1 * x2),
            sq_nonneg (x1 - x1 ^ 2), sq_nonneg (x1 - x1 ^ 3), sq_nonneg (x1 - x2), sq_nonneg (x1 - x1 * x2),
            sq_nonneg (x1 ^ 2 - x1 ^ 3), sq_nonneg (x1 ^ 2 - x2), sq_nonneg (x1 ^ 2 - x1 * x2),
            sq_nonneg (x1 ^ 3 - x2), sq_nonneg (x1 ^ 3 - x1 * x2), sq_nonneg (x2 - x1 * x2)]
        have hprod : x1 ^ 2 * x2 ^ 2 ≤ x1 ^ 4 + x2 ^ 4 := by
          nlinarith only [sq_nonneg (x1 ^ 2 - x2 ^ 2)]
        have hx1_eq : x1 = ‖ds ξ (t, s)‖ + ‖dt ξ (t, s)‖ := derivSum_one_eq ξ (t, s)
        have hx1_4 : x1 ^ 4 ≤ 8 * (‖dt ξ (t, s)‖ ^ 4 + ‖ds ξ (t, s)‖ ^ 4) := by
          rw [hx1_eq]
          have h2a : (‖ds ξ (t, s)‖ + ‖dt ξ (t, s)‖) ^ 2 ≤ 2 * (‖ds ξ (t, s)‖ ^ 2 + ‖dt ξ (t, s)‖ ^ 2) := by
            nlinarith only [sq_nonneg (‖ds ξ (t, s)‖ - ‖dt ξ (t, s)‖)]
          have h4a := pow_le_pow_left₀ (sq_nonneg _) h2a 2
          nlinarith only [sq_nonneg (‖ds ξ (t, s)‖ ^ 2 - ‖dt ξ (t, s)‖ ^ 2), h4a]
        have hx1_6 : x1 ^ 6 ≤ 32 * (‖dt ξ (t, s)‖ ^ 6 + ‖ds ξ (t, s)‖ ^ 6) := by
          rw [hx1_eq]
          set u := ‖ds ξ (t, s)‖
          set v := ‖dt ξ (t, s)‖
          have hu : 0 ≤ u := norm_nonneg _
          have hv : 0 ≤ v := norm_nonneg _
          have h2a : (u + v) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by nlinarith only [sq_nonneg (u - v)]
          have h6a := pow_le_pow_left₀ (sq_nonneg _) h2a 3
          have h6b : (u ^ 2 + v ^ 2) ^ 3 ≤ 4 * (u ^ 6 + v ^ 6) := by
            nlinarith only [sq_nonneg (u ^ 2 - v ^ 2), sq_nonneg (u ^ 3 - v ^ 3), sq_nonneg u, sq_nonneg v]
          nlinarith only [h6a, h6b]
        have hx2_4 : x2 ^ 4 ≤ 27 * ∑ i ∈ Finset.range 3, ‖pderiv i (2 - i) ξ (t, s)‖ ^ 4 := by
          have hcs := _root_.sq_sum_le_card_mul_sum_sq (s := Finset.range 3)
            (f := fun i => ‖pderiv i (2 - i) ξ (t, s)‖)
          have hcs2 := _root_.sq_sum_le_card_mul_sum_sq (s := Finset.range 3)
            (f := fun i => ‖pderiv i (2 - i) ξ (t, s)‖ ^ 2)
          simp only [Finset.card_range, Nat.cast_ofNat] at hcs hcs2
          have hsq2 := pow_le_pow_left₀ (sq_nonneg _) hcs 2
          have hpow4 : ∑ i ∈ Finset.range 3, (‖pderiv i (2 - i) ξ (t, s)‖ ^ 2) ^ 2 =
              ∑ i ∈ Finset.range 3, ‖pderiv i (2 - i) ξ (t, s)‖ ^ 4 := by
            refine Finset.sum_congr rfl fun i _ => by ring
          rw [hpow4] at hcs2
          have hrew : (x2 ^ 2) ^ 2 = x2 ^ 4 := by ring
          change (∑ i ∈ Finset.range 3, ‖pderiv i (2 - i) ξ (t, s)‖) ^ 2 ≤ _ at hcs
          have hx2sq : x2 ^ 2 ≤ 3 * ∑ i ∈ Finset.range 3, ‖pderiv i (2 - i) ξ (t, s)‖ ^ 2 := hcs
          have hsq2' := pow_le_pow_left₀ (sq_nonneg _) hx2sq 2
          nlinarith only [hsq2', hcs2, hrew]
        have hcomb : x0 ^ 2 + x1 ^ 2 + x1 ^ 4 + x1 ^ 6 + x2 ^ 2 + x1 ^ 2 * x2 ^ 2 ≤
            x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + 16 * (‖dt ξ (t, s)‖ ^ 4 + ‖ds ξ (t, s)‖ ^ 4) +
            32 * (‖dt ξ (t, s)‖ ^ 6 + ‖ds ξ (t, s)‖ ^ 6) +
            27 * ∑ i ∈ Finset.range 3, ‖pderiv i (2 - i) ξ (t, s)‖ ^ 4 := by
          linarith only [hprod, hx1_4, hx1_6, hx2_4]
        nlinarith only [hsq, h6sum, hcomb, hK3_pos]
      have c0 : Continuous (fun p : ℝ × ℝ => ‖ξ p‖ ^ 2) := hξ.continuous.norm.pow 2
      have c1 : Continuous (fun p : ℝ × ℝ => derivSum ξ 1 p ^ 2) :=
        (continuous_finset_sum _ fun i _ => (contDiff_pderiv hξ i (1 - i)).continuous.norm).pow 2
      have c2 : Continuous (fun p : ℝ × ℝ => derivSum ξ 2 p ^ 2) :=
        (continuous_finset_sum _ fun i _ => (contDiff_pderiv hξ i (2 - i)).continuous.norm).pow 2
      have c4 : Continuous (fun p : ℝ × ℝ => ‖dt ξ p‖ ^ 4 + ‖ds ξ p‖ ^ 4) :=
        ((contDiff_dt hξ).continuous.norm.pow 4).add ((contDiff_ds hξ).continuous.norm.pow 4)
      have c6 : Continuous (fun p : ℝ × ℝ => ‖dt ξ p‖ ^ 6 + ‖ds ξ p‖ ^ 6) :=
        ((contDiff_dt hξ).continuous.norm.pow 6).add ((contDiff_ds hξ).continuous.norm.pow 6)
      have cD24 : Continuous (fun p : ℝ × ℝ => ∑ i ∈ Finset.range 3, ‖pderiv i (2 - i) ξ p‖ ^ 4) :=
        continuous_finset_sum _ fun i _ => (contDiff_pderiv hξ i (2 - i)).continuous.norm.pow 4
      have hcont_g : Continuous (fun p : ℝ × ℝ =>
          12 * K3 ^ 2 * (‖ξ p‖ ^ 2 + derivSum ξ 1 p ^ 2 + derivSum ξ 2 p ^ 2 +
            16 * (‖dt ξ p‖ ^ 4 + ‖ds ξ p‖ ^ 4) + 32 * (‖dt ξ p‖ ^ 6 + ‖ds ξ p‖ ^ 6) +
            27 * ∑ i ∈ Finset.range 3, ‖pderiv i (2 - i) ξ p‖ ^ 4)) :=
        continuous_const.mul (((((c0.add c1).add c2).add (continuous_const.mul c4)).add
          (continuous_const.mul c6)).add (continuous_const.mul cD24))
      have hle := cylIntSq_le_of_pointwise hrm0 (contDiff_pdeRhs S hξ a (2 - a)).continuous hcont_g hpt
      -- Split integral
      have hsplit : ∫ s in (-rm)..rm, ∫ t in (0 : ℝ)..1,
            12 * K3 ^ 2 * (‖ξ (t, s)‖ ^ 2 + derivSum ξ 1 (t, s) ^ 2 + derivSum ξ 2 (t, s) ^ 2 +
              16 * (‖dt ξ (t, s)‖ ^ 4 + ‖ds ξ (t, s)‖ ^ 4) + 32 * (‖dt ξ (t, s)‖ ^ 6 + ‖ds ξ (t, s)‖ ^ 6) +
              27 * ∑ i ∈ Finset.range 3, ‖pderiv i (2 - i) ξ (t, s)‖ ^ 4) =
          12 * K3 ^ 2 * (cylIntSq rm ξ +
            (∫ s in (-rm)..rm, ∫ t in (0 : ℝ)..1, derivSum ξ 1 (t, s) ^ 2) +
            (∫ s in (-rm)..rm, ∫ t in (0 : ℝ)..1, derivSum ξ 2 (t, s) ^ 2) +
            16 * (cylIntL4 rm (dt ξ) + cylIntL4 rm (ds ξ)) +
            32 * (cylIntL6 rm (dt ξ) + cylIntL6 rm (ds ξ)) +
            27 * ∑ i ∈ Finset.range 3, cylIntL4 rm (pderiv i (2 - i) ξ)) := by
        simp_rw [intervalIntegral.integral_const_mul]; congr 1
        have hinner : ∀ s, ∫ t in (0 : ℝ)..1,
              (‖ξ (t, s)‖ ^ 2 + derivSum ξ 1 (t, s) ^ 2 + derivSum ξ 2 (t, s) ^ 2 +
                16 * (‖dt ξ (t, s)‖ ^ 4 + ‖ds ξ (t, s)‖ ^ 4) + 32 * (‖dt ξ (t, s)‖ ^ 6 + ‖ds ξ (t, s)‖ ^ 6) +
                27 * ∑ i ∈ Finset.range 3, ‖pderiv i (2 - i) ξ (t, s)‖ ^ 4) =
            (∫ t in (0 : ℝ)..1, ‖ξ (t, s)‖ ^ 2) +
            (∫ t in (0 : ℝ)..1, derivSum ξ 1 (t, s) ^ 2) +
            (∫ t in (0 : ℝ)..1, derivSum ξ 2 (t, s) ^ 2) +
            16 * ((∫ t in (0 : ℝ)..1, ‖dt ξ (t, s)‖ ^ 4) + (∫ t in (0 : ℝ)..1, ‖ds ξ (t, s)‖ ^ 4)) +
            32 * ((∫ t in (0 : ℝ)..1, ‖dt ξ (t, s)‖ ^ 6) + (∫ t in (0 : ℝ)..1, ‖ds ξ (t, s)‖ ^ 6)) +
            27 * ∑ i ∈ Finset.range 3, ∫ t in (0 : ℝ)..1, ‖pderiv i (2 - i) ξ (t, s)‖ ^ 4 := fun s => by
          have i0 : IntervalIntegrable (fun t => ‖ξ (t, s)‖ ^ 2) volume 0 1 :=
            (c0.comp (continuous_id.prod_mk continuous_const)).intervalIntegrable 0 1
          have i1 : IntervalIntegrable (fun t => derivSum ξ 1 (t, s) ^ 2) volume 0 1 :=
            (c1.comp (continuous_id.prod_mk continuous_const)).intervalIntegrable 0 1
          have i2 : IntervalIntegrable (fun t => derivSum ξ 2 (t, s) ^ 2) volume 0 1 :=
            (c2.comp (continuous_id.prod_mk continuous_const)).intervalIntegrable 0 1
          have i4a : IntervalIntegrable (fun t => ‖dt ξ (t, s)‖ ^ 4) volume 0 1 :=
            (((contDiff_dt hξ).continuous.norm.pow 4).comp (continuous_id.prod_mk continuous_const)).intervalIntegrable 0 1
          have i4b : IntervalIntegrable (fun t => ‖ds ξ (t, s)‖ ^ 4) volume 0 1 :=
            (((contDiff_ds hξ).continuous.norm.pow 4).comp (continuous_id.prod_mk continuous_const)).intervalIntegrable 0 1
          have i6a : IntervalIntegrable (fun t => ‖dt ξ (t, s)‖ ^ 6) volume 0 1 :=
            (((contDiff_dt hξ).continuous.norm.pow 6).comp (continuous_id.prod_mk continuous_const)).intervalIntegrable 0 1
          have i6b : IntervalIntegrable (fun t => ‖ds ξ (t, s)‖ ^ 6) volume 0 1 :=
            (((contDiff_ds hξ).continuous.norm.pow 6).comp (continuous_id.prod_mk continuous_const)).intervalIntegrable 0 1
          have iD : IntervalIntegrable (fun t => ∑ i ∈ Finset.range 3, ‖pderiv i (2 - i) ξ (t, s)‖ ^ 4) volume 0 1 :=
            (cD24.comp (continuous_id.prod_mk continuous_const)).intervalIntegrable 0 1
          have iDsum : ∀ i ∈ Finset.range 3, IntervalIntegrable (fun t => ‖pderiv i (2 - i) ξ (t, s)‖ ^ 4) volume 0 1 :=
            fun i _ => (((contDiff_pderiv hξ i (2 - i)).continuous.norm.pow 4).comp
              (continuous_id.prod_mk continuous_const)).intervalIntegrable 0 1
          rw [intervalIntegral.integral_add ((((i0.add i1).add i2).add ((i4a.add i4b).const_mul 16)).add ((i6a.add i6b).const_mul 32)) (iD.const_mul 27),
            intervalIntegral.integral_add (((i0.add i1).add i2).add ((i4a.add i4b).const_mul 16)) ((i6a.add i6b).const_mul 32),
            intervalIntegral.integral_add ((i0.add i1).add i2) ((i4a.add i4b).const_mul 16),
            intervalIntegral.integral_add (i0.add i1) i2, intervalIntegral.integral_add i0 i1,
            intervalIntegral.integral_const_mul, intervalIntegral.integral_add i4a i4b,
            intervalIntegral.integral_const_mul, intervalIntegral.integral_add i6a i6b,
            intervalIntegral.integral_const_mul,
            intervalIntegral.integral_finset_sum iDsum]
        simp_rw [hinner]
        have o0 := (continuous_param_integral (a := 0) (b := 1) c0).intervalIntegrable (μ := volume) (-rm) rm
        have o1 := (continuous_param_integral (a := 0) (b := 1) c1).intervalIntegrable (μ := volume) (-rm) rm
        have o2 := (continuous_param_integral (a := 0) (b := 1) c2).intervalIntegrable (μ := volume) (-rm) rm
        have o4a := (continuous_param_integral (a := 0) (b := 1) ((contDiff_dt hξ).continuous.norm.pow 4)).intervalIntegrable (μ := volume) (-rm) rm
        have o4b := (continuous_param_integral (a := 0) (b := 1) ((contDiff_ds hξ).continuous.norm.pow 4)).intervalIntegrable (μ := volume) (-rm) rm
        have o6a := (continuous_param_integral (a := 0) (b := 1) ((contDiff_dt hξ).continuous.norm.pow 6)).intervalIntegrable (μ := volume) (-rm) rm
        have o6b := (continuous_param_integral (a := 0) (b := 1) ((contDiff_ds hξ).continuous.norm.pow 6)).intervalIntegrable (μ := volume) (-rm) rm
        have oD : IntervalIntegrable (fun s => ∑ i ∈ Finset.range 3, ∫ t in (0 : ℝ)..1, ‖pderiv i (2 - i) ξ (t, s)‖ ^ 4) volume (-rm) rm :=
          (continuous_finset_sum _ fun i _ =>
            continuous_param_integral (a := 0) (b := 1) ((contDiff_pderiv hξ i (2 - i)).continuous.norm.pow 4)).intervalIntegrable (-rm) rm
        rw [intervalIntegral.integral_add ((((o0.add o1).add o2).add ((o4a.add o4b).const_mul 16)).add ((o6a.add o6b).const_mul 32)) (oD.const_mul 27),
          intervalIntegral.integral_add (((o0.add o1).add o2).add ((o4a.add o4b).const_mul 16)) ((o6a.add o6b).const_mul 32),
          intervalIntegral.integral_add ((o0.add o1).add o2) ((o4a.add o4b).const_mul 16),
          intervalIntegral.integral_add (o0.add o1) o2, intervalIntegral.integral_add o0 o1,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_add o4a o4b,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_add o6a o6b,
          intervalIntegral.integral_const_mul,
          intervalIntegral.integral_finset_sum fun i _ =>
            (continuous_param_integral (a := 0) (b := 1) ((contDiff_pderiv hξ i (2 - i)).continuous.norm.pow 4)).intervalIntegrable (-rm) rm,
          ← cylIntSq_eq_interval hrm0 ξ, ← cylIntL4_eq_interval hrm0 (dt ξ), ← cylIntL4_eq_interval hrm0 (ds ξ),
          ← cylIntL6_eq_interval hrm0 (dt ξ), ← cylIntL6_eq_interval hrm0 (ds ξ)]
        congr 1; congr 1
        refine Finset.sum_congr rfl fun i _ => (cylIntL4_eq_interval hrm0 _).symm
      rw [hsplit] at hle
      have hξm : cylIntSq rm ξ ≤ E0 := cylIntSq_mono hrm0 hrm1 hξ.continuous
      have hrm_le34 : rm ≤ 3 / 4 := hmr2.le.trans (hr2R.le.trans hR_le34)
      have hD1m : ∫ s in (-rm)..rm, ∫ t in (0 : ℝ)..1, derivSum ξ 1 (t, s) ^ 2 ≤ 2 * C2 * E0 := by
        have h1 := cylInt_derivSum_sq_le hξ 1 hrm0
        have h2 := (orderL2Sq_mono hξ 1 hrm0 hrm_le34).trans hE1_34
        norm_num at h1; linarith only [h1, h2]
      have hD2m : ∫ s in (-rm)..rm, ∫ t in (0 : ℝ)..1, derivSum ξ 2 (t, s) ^ 2 ≤ 3 * C2 * E0 := by
        have h1 := cylInt_derivSum_sq_le hξ 2 hrm0
        have h2 := (orderL2Sq_mono hξ 2 hrm0 hrm_le34).trans hH2_bd
        norm_num at h1; linarith only [h1, h2]
      have hL4m : cylIntL4 rm (dt ξ) + cylIntL4 rm (ds ξ) ≤ K_L4_1 * E0 ^ 2 :=
        (add_le_add (hL4_mono (dt ξ) (contDiff_dt hξ).continuous)
          (hL4_mono (ds ξ) (contDiff_ds hξ).continuous)).trans hL4_58
      have hL6m : cylIntL6 rm (dt ξ) + cylIntL6 rm (ds ξ) ≤ K_L6_1 * E0 ^ 3 :=
        (add_le_add (hL6_mono (dt ξ) (contDiff_dt hξ).continuous)
          (hL6_mono (ds ξ) (contDiff_ds hξ).continuous)).trans hL6_58
      exact hle.trans (mul_le_mul_of_nonneg_left (by nlinarith only [hξm, hD1m, hD2m, hL4m, hL6m, hL4_D2]) (by positivity))
    -- Sum `hell_a` over `a ∈ range 3`
    have hE2_rm : orderL2Sq ξ 2 rm ≤ C2 * E0 :=
      (orderL2Sq_mono hξ 2 hrm0 (hmr2.le.trans (hr2R.le.trans hR_le34))).trans hH2_bd
    have hcomb : orderL2Sq ξ 3 ρ ≤
        K_ell * ((1 / (rm - ρ) ^ 2 + 1) * (C2 * E0) +
          36 * K3 ^ 2 * (E0 + 2 * C2 * E0 + 3 * C2 * E0 +
            16 * K_L4_1 * E0 ^ 2 + 32 * K_L6_1 * E0 ^ 3 +
            324 * (C2 * E0) * ((1 + 32 * S.C_cut ^ 2 / (R - ρ) ^ 2) * (C2 * E0) + 3 * orderL2Sq ξ 3 r₂))) := by
      have h1 := (orderL2Sq_succ_le hξ 2 ρ).trans (Finset.sum_le_sum hell_a)
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ hK_pos.le)
      have ha : (1 / (rm - ρ) ^ 2 + 1) * orderL2Sq ξ 2 rm ≤ (1 / (rm - ρ) ^ 2 + 1) * (C2 * E0) :=
        mul_le_mul_of_nonneg_left hE2_rm (by positivity)
      have hb : ∑ a ∈ Finset.range 3, cylIntSq rm (pdeRhs S ξ a (2 - a)) ≤
          36 * K3 ^ 2 * (E0 + 2 * C2 * E0 + 3 * C2 * E0 +
            16 * K_L4_1 * E0 ^ 2 + 32 * K_L6_1 * E0 ^ 3 +
            324 * (C2 * E0) * ((1 + 32 * S.C_cut ^ 2 / (R - ρ) ^ 2) * (C2 * E0) + 3 * orderL2Sq ξ 3 r₂)) := by
        calc _ ≤ ∑ _a ∈ Finset.range 3,
              12 * K3 ^ 2 * (E0 + 2 * C2 * E0 + 3 * C2 * E0 +
                16 * K_L4_1 * E0 ^ 2 + 32 * K_L6_1 * E0 ^ 3 +
                324 * (C2 * E0) * ((1 + 32 * S.C_cut ^ 2 / (R - ρ) ^ 2) * (C2 * E0) + 3 * orderL2Sq ξ 3 r₂)) :=
              Finset.sum_le_sum hRhs_L2
          _ = _ := by simp [Finset.sum_const, Finset.card_range]; ring
      change (1 / (rm - ρ) ^ 2 + 1) * orderL2Sq ξ 2 rm + _ ≤ _
      linarith only [ha, hb]
    -- Multiply by `(R - ρ)^2` and absorb
    have hRρ_pos : 0 < R - ρ := sub_pos.mpr hρR
    have hRρ_le1 : (R - ρ) ^ 2 ≤ 1 := by nlinarith only [hρ0, hρR, hR_le1]
    have hmul := mul_le_mul_of_nonneg_left hcomb (sq_nonneg (R - ρ))
    have hterm1 : (R - ρ) ^ 2 * (1 / (rm - ρ) ^ 2 + 1) ≤ 17 := by
      rw [hgap1]
      have : (R - ρ) ^ 2 * (1 / ((R - ρ) / 4) ^ 2 + 1) = 16 + (R - ρ) ^ 2 := by
        field_simp [hRρ_pos.ne']; ring
      rw [this]; linarith only [hRρ_le1]
    have hterm2 : (R - ρ) ^ 2 * (1 + 32 * S.C_cut ^ 2 / (R - ρ) ^ 2) ≤ 1 + 32 * S.C_cut ^ 2 := by
      have : (R - ρ) ^ 2 * (1 + 32 * S.C_cut ^ 2 / (R - ρ) ^ 2) = (R - ρ) ^ 2 + 32 * S.C_cut ^ 2 := by
        field_simp [hRρ_pos.ne']
      rw [this]; linarith only [hRρ_le1]
    have hΦ_r2 : (R - ρ) ^ 2 * orderL2Sq ξ 3 r₂ = 4 * Φ r₂ := by
      simp only [Φ, hgap3]; ring
    have hexp : (R - ρ) ^ 2 * (K_ell * ((1 / (rm - ρ) ^ 2 + 1) * (C2 * E0) +
        36 * K3 ^ 2 * (E0 + 2 * C2 * E0 + 3 * C2 * E0 +
          16 * K_L4_1 * E0 ^ 2 + 32 * K_L6_1 * E0 ^ 3 +
          324 * (C2 * E0) * ((1 + 32 * S.C_cut ^ 2 / (R - ρ) ^ 2) * (C2 * E0) + 3 * orderL2Sq ξ 3 r₂)))) =
      K_ell * ((R - ρ) ^ 2 * (1 / (rm - ρ) ^ 2 + 1) * (C2 * E0) +
        36 * K3 ^ 2 * ((R - ρ) ^ 2 * (E0 + 2 * C2 * E0 + 3 * C2 * E0 + 16 * K_L4_1 * E0 ^ 2 + 32 * K_L6_1 * E0 ^ 3) +
          324 * C2 ^ 2 * ((R - ρ) ^ 2 * (1 + 32 * S.C_cut ^ 2 / (R - ρ) ^ 2)) * E0 ^ 2)) +
      (K_ell * (36 * K3 ^ 2 * 972 * C2 * E0)) * ((R - ρ) ^ 2 * orderL2Sq ξ 3 r₂) := by ring
    rw [hexp, hΦ_r2] at hmul
    have hE0sq : E0 ^ 2 ≤ (2 * ε3 ^ 2) * E0 := by nlinarith only [hE0_le, hE0_nn]
    have hE0cb : E0 ^ 3 ≤ (2 * ε3 ^ 2) ^ 2 * E0 := by
      have h1 := pow_le_pow_left₀ hE0_nn hE0_le 2
      have h2 := mul_le_mul_of_nonneg_right h1 hE0_nn
      linarith only [h2, show E0 ^ 2 * E0 = E0 ^ 3 by ring]
    have hpartA : K_ell * ((R - ρ) ^ 2 * (1 / (rm - ρ) ^ 2 + 1) * (C2 * E0) +
        36 * K3 ^ 2 * ((R - ρ) ^ 2 * (E0 + 2 * C2 * E0 + 3 * C2 * E0 + 16 * K_L4_1 * E0 ^ 2 + 32 * K_L6_1 * E0 ^ 3) +
          324 * C2 ^ 2 * ((R - ρ) ^ 2 * (1 + 32 * S.C_cut ^ 2 / (R - ρ) ^ 2)) * E0 ^ 2)) ≤ A3_coeff * E0 := by
      have ha1 : (R - ρ) ^ 2 * (1 / (rm - ρ) ^ 2 + 1) * (C2 * E0) ≤ 17 * C2 * E0 :=
        (mul_le_mul_of_nonneg_right hterm1 (mul_nonneg hC2_pos.le hE0_nn)).trans_eq (by ring)
      have ha2 : (R - ρ) ^ 2 * (E0 + 2 * C2 * E0 + 3 * C2 * E0 + 16 * K_L4_1 * E0 ^ 2 + 32 * K_L6_1 * E0 ^ 3) ≤
          (1 + 2 * C2 + 3 * C2 + 16 * K_L4_1 * (2 * ε3 ^ 2) + 32 * K_L6_1 * (2 * ε3 ^ 2) ^ 2) * E0 := by
        have hpos : 0 ≤ E0 + 2 * C2 * E0 + 3 * C2 * E0 + 16 * K_L4_1 * E0 ^ 2 + 32 * K_L6_1 * E0 ^ 3 := by positivity
        have hstep1 : (R - ρ) ^ 2 * (E0 + 2 * C2 * E0 + 3 * C2 * E0 + 16 * K_L4_1 * E0 ^ 2 + 32 * K_L6_1 * E0 ^ 3) ≤
            E0 + 2 * C2 * E0 + 3 * C2 * E0 + 16 * K_L4_1 * E0 ^ 2 + 32 * K_L6_1 * E0 ^ 3 := by
          nlinarith only [hRρ_le1, hpos]
        nlinarith only [hstep1, hE0sq, hE0cb, hKL4_1_nn, hKL6_1_nn]
      have ha3 : 324 * C2 ^ 2 * ((R - ρ) ^ 2 * (1 + 32 * S.C_cut ^ 2 / (R - ρ) ^ 2)) * E0 ^ 2 ≤
          324 * C2 ^ 2 * (1 + 32 * S.C_cut ^ 2) * (2 * ε3 ^ 2) * E0 := by
        have h1 := mul_le_mul_of_nonneg_left hterm2 (by positivity : 0 ≤ 324 * C2 ^ 2)
        have h2 := mul_le_mul h1 hE0sq (sq_nonneg E0) (by positivity)
        linarith only [h2]
      have hsum : (R - ρ) ^ 2 * (1 / (rm - ρ) ^ 2 + 1) * (C2 * E0) +
          36 * K3 ^ 2 * ((R - ρ) ^ 2 * (E0 + 2 * C2 * E0 + 3 * C2 * E0 + 16 * K_L4_1 * E0 ^ 2 + 32 * K_L6_1 * E0 ^ 3) +
            324 * C2 ^ 2 * ((R - ρ) ^ 2 * (1 + 32 * S.C_cut ^ 2 / (R - ρ) ^ 2)) * E0 ^ 2) ≤
          (17 * C2 + 36 * K3 ^ 2 * (1 + 2 * C2 + 3 * C2 +
            16 * K_L4_1 * (2 * ε3 ^ 2) + 32 * K_L6_1 * (2 * ε3 ^ 2) ^ 2 +
            324 * C2 ^ 2 * (1 + 32 * S.C_cut ^ 2) * (2 * ε3 ^ 2))) * E0 := by
        have hb := mul_le_mul_of_nonneg_left (add_le_add ha2 ha3) (by positivity : 0 ≤ 36 * K3 ^ 2)
        exact (add_le_add ha1 hb).trans_eq (by ring)
      exact (mul_le_mul_of_nonneg_left hsum hK_pos.le).trans_eq (by simp only [A3_coeff]; ring)
    have hpartB : (K_ell * (36 * K3 ^ 2 * 972 * C2 * E0)) * (4 * Φ r₂) ≤ (1 / 2) * Φ r₂ := by
      have hΦ_nn : 0 ≤ Φ r₂ := mul_nonneg (sq_nonneg _) (orderL2Sq_nonneg ξ 3 r₂)
      have hcoeff : K_ell * (36 * K3 ^ 2 * 972 * C2 * E0) * 4 ≤ M_abs3 * ε3 ^ 2 := by
        have h1 : K_ell * (36 * K3 ^ 2 * 972 * C2 * E0) * 4 ≤
            K_ell * (36 * K3 ^ 2 * 972 * C2 * (2 * ε3 ^ 2)) * 4 := by
          have : 0 ≤ K_ell * (36 * K3 ^ 2 * 972 * C2) := by positivity
          nlinarith only [hE0_le, this]
        -- Note: `36 * 972 * 2 * 4 = 279936`, while `M_abs3 = 11664 * 16 = 186624`! Wait: check `36 * 972 * 8`!
        exact h1.trans (by
          simp only [M_abs3]
          have : 0 ≤ K_ell * K3 ^ 2 * C2 * ε3 ^ 2 := by positivity
          nlinarith only [this])
      have hcoeff2 : K_ell * (36 * K3 ^ 2 * 972 * C2 * E0) * 4 ≤ 1 / 2 := hcoeff.trans hε3_Mabs
      nlinarith only [hcoeff2, hΦ_nn]
    exact hmul.trans (add_le_add hpartA hpartB)
  have habs := iter_absorb (mul_nonneg hA3_pos.le hE0_nn) (orderL2Sq_nonneg ξ 3 R) Φ
    hΦ_bd hΦ_step (ρ := 1 / 2) (by norm_num) (by norm_num)
  have h64 : Φ (1 / 2) = (1 / 64) * orderL2Sq ξ 3 (1 / 2) := by simp only [Φ, R]; ring
  rw [h64] at habs
  have hE3_bd : orderL2Sq ξ 3 (1 / 2) ≤ C3 * E0 := by
    have hle : 128 * A3_coeff ≤ C3 := le_max_right _ _
    nlinarith only [habs, hle, hE0_nn]
  have hE1_12 : orderL2Sq ξ 1 (1 / 2) ≤ C3 * E0 :=
    ((orderL2Sq_mono hξ 1 (by norm_num) (by norm_num)).trans hH1_bd).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hE0_nn)
  have hE2_12 : orderL2Sq ξ 2 (1 / 2) ≤ C3 * E0 :=
    ((orderL2Sq_mono hξ 2 (by norm_num) (by norm_num)).trans hH2_bd).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hE0_nn)
  refine ⟨hE1_12, hE2_12, hE3_bd, fun t s hs => ?_⟩
  -- `L∞` bound on `derivSum ξ 1 (t, s) = ‖ds ξ (t, s)‖ + ‖dt ξ (t, s)‖` via `cyl_Linf_cutoff_le` on `[3/8, 1/2]`
  have hLinf_w : ∀ a b, a + b = 1 →
      ‖pderiv a b ξ (t, s)‖ ^ 2 ≤ 4 * (1 + (S.C_cut / (1 / 2 - 3 / 8)) ^ 2) * (4 * C3 * (2 * ε3 ^ 2)) := by
    intro a b hab
    have h1 := cyl_Linf_cutoff_le (r₁ := 3 / 8) (r₂ := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
      S.hC_cut_pos.le (S.hC_cut (by norm_num)) (contDiff_pderiv hξ a b) (periodic_pderiv hξ hper a b) (t := t) hs
    have hw0 : cylIntSq (1 / 2) (pderiv a b ξ) ≤ C3 * E0 := by
      have := cylIntSq_pderiv_le_orderL2Sq ξ (a := a) (b := b) (1 / 2)
      rw [hab] at this; exact this.trans hE1_12
    have hwt : cylIntSq (1 / 2) (dt (pderiv a b ξ)) ≤ C3 * E0 := by
      rw [← pderiv_succ_left hξ a b]
      have := cylIntSq_pderiv_le_orderL2Sq ξ (a := a + 1) (b := b) (1 / 2)
      rw [show a + 1 + b = 2 by omega] at this; exact this.trans hE2_12
    have hws : cylIntSq (1 / 2) (ds (pderiv a b ξ)) ≤ C3 * E0 := by
      change cylIntSq (1 / 2) (pderiv a (b + 1) ξ) ≤ _
      have := cylIntSq_pderiv_le_orderL2Sq ξ (a := a) (b := b + 1) (1 / 2)
      rw [show a + (b + 1) = 2 by omega] at this; exact this.trans hE2_12
    have hwst : cylIntSq (1 / 2) (ds (dt (pderiv a b ξ))) ≤ C3 * E0 := by
      rw [← pderiv_succ_left hξ a b]
      change cylIntSq (1 / 2) (pderiv (a + 1) (b + 1) ξ) ≤ _
      have := cylIntSq_pderiv_le_orderL2Sq ξ (a := a + 1) (b := b + 1) (1 / 2)
      rw [show a + 1 + (b + 1) = 3 by omega] at this; exact this.trans hE3_bd
    have hsum : cylIntSq (1 / 2) (pderiv a b ξ) + cylIntSq (1 / 2) (dt (pderiv a b ξ)) +
        cylIntSq (1 / 2) (ds (pderiv a b ξ)) + cylIntSq (1 / 2) (ds (dt (pderiv a b ξ))) ≤
        4 * C3 * (2 * ε3 ^ 2) := by
      nlinarith only [hw0, hwt, hws, hwst, hE0_le, hC3_pos]
    exact h1.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
  have hds_bd : ‖ds ξ (t, s)‖ ≤ Real.sqrt (4 * (1 + (S.C_cut / (1 / 2 - 3 / 8)) ^ 2) * (4 * C3 * (2 * ε3 ^ 2))) := by
    have := Real.sqrt_le_sqrt (hLinf_w 0 1 rfl)
    simpa only [pderiv_zero_one, Real.sqrt_sq (norm_nonneg _)] using this
  have hdt_bd : ‖dt ξ (t, s)‖ ≤ Real.sqrt (4 * (1 + (S.C_cut / (1 / 2 - 3 / 8)) ^ 2) * (4 * C3 * (2 * ε3 ^ 2))) := by
    have := Real.sqrt_le_sqrt (hLinf_w 1 0 rfl)
    simpa only [pderiv_one_zero, Real.sqrt_sq (norm_nonneg _)] using this
  have hD1_eq := derivSum_one_eq ξ (t, s)
  rw [hD1_eq]
  have hleB1 : 2 * Real.sqrt (4 * (1 + (S.C_cut / (1 / 2 - 3 / 8)) ^ 2) * (4 * C3 * (2 * ε3 ^ 2))) ≤ B1 :=
    le_max_right _ _
  linarith only [hds_bd, hdt_bd, hleB1]

end CommonTools

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckCylReg
