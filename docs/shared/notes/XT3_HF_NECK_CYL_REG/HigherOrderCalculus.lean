import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckCylReg.CylinderSobolev
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckCylReg.AnalyticBounds

/-!
# Higher-Order Partial Derivative Calculus, Leibniz Rule, and Composition Bounds

Develops the multivariable partial derivative algebra for `pderiv a b` on `ℝ × ℝ → E`:
1. Linearity (`pderiv_add`, `pderiv_sub`, `pderiv_neg`) and `s`-cutoff formulas (`dt_smul_s`, `ds_smul_s`).
2. Full 2D binomial Leibniz rule `pderiv_clm_apply` for `(T p) (v p)` and the `t`-only specialization
   `pderiv_clm_fst_apply` for `(B p.1) (v p)`.
3. Coordinate partial derivatives `d1 F` and `d2 F` of `F : ℝ × V → W` with norm bounds
   `‖iteratedFDeriv ℝ j (d1 F) q‖ ≤ ‖iteratedFDeriv ℝ (j + 1) F q‖` and similarly for `d2 F`.
4. Inductive pointwise bounds for `pderiv a b (fun p => F (p.1, ξ p))`:
   - low-order explicit bounds for `a + b ∈ {1, 2}` (used in `H¹ → H²` and `H² → H³`),
   - general order `k ≥ 3` linear-in-top-derivatives bounds given `L∞` control up to order `k - 2`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckCylReg

open MeasureTheory Filter Topology
open ImplicitAtlas.Full

/-! ### Linearity and cutoff differentiation -/

section Linearity
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma dt_add {u v : ℝ × ℝ → E} (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hv : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) v) (p : ℝ × ℝ) :
    dt (fun q => u q + v q) p = dt u p + dt v p := by
  have h1 := (hu.differentiable (by decide : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)) p).hasFDerivAt
  have h2 := (hv.differentiable (by decide : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)) p).hasFDerivAt
  simp only [dt, (h1.add h2).fderiv, ContinuousLinearMap.add_apply]

lemma ds_add {u v : ℝ × ℝ → E} (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hv : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) v) (p : ℝ × ℝ) :
    ds (fun q => u q + v q) p = ds u p + ds v p := by
  have h1 := (hu.differentiable (by decide : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)) p).hasFDerivAt
  have h2 := (hv.differentiable (by decide : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)) p).hasFDerivAt
  simp only [ds, (h1.add h2).fderiv, ContinuousLinearMap.add_apply]

lemma dt_neg {u : ℝ × ℝ → E} (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u) (p : ℝ × ℝ) :
    dt (fun q => -u q) p = -dt u p := by
  have h1 := (hu.differentiable (by decide : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)) p).hasFDerivAt
  simp only [dt, h1.neg.fderiv, ContinuousLinearMap.neg_apply]

lemma ds_neg {u : ℝ × ℝ → E} (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u) (p : ℝ × ℝ) :
    ds (fun q => -u q) p = -ds u p := by
  have h1 := (hu.differentiable (by decide : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)) p).hasFDerivAt
  simp only [ds, h1.neg.fderiv, ContinuousLinearMap.neg_apply]

lemma dt_const_smul {u : ℝ × ℝ → E} (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u) (c : ℝ) (p : ℝ × ℝ) :
    dt (fun q => c • u q) p = c • dt u p := by
  have h1 := (hu.differentiable (by decide : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)) p).hasFDerivAt
  simp only [dt, (h1.const_smul c).fderiv, ContinuousLinearMap.smul_apply]

lemma ds_const_smul {u : ℝ × ℝ → E} (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u) (c : ℝ) (p : ℝ × ℝ) :
    ds (fun q => c • u q) p = c • ds u p := by
  have h1 := (hu.differentiable (by decide : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)) p).hasFDerivAt
  simp only [ds, (h1.const_smul c).fderiv, ContinuousLinearMap.smul_apply]

lemma pderiv_add {u v : ℝ × ℝ → E} (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u)
    (hv : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) v) :
    ∀ a b : ℕ, pderiv a b (fun q => u q + v q) = fun q => pderiv a b u q + pderiv a b v q
  | 0, 0 => rfl
  | a + 1, 0 => by
    ext p
    change dt (pderiv a 0 (fun q => u q + v q)) p = dt (pderiv a 0 u) p + dt (pderiv a 0 v) p
    rw [pderiv_add hu hv a 0]
    exact dt_add (contDiff_pderiv hu a 0) (contDiff_pderiv hv a 0) p
  | a, b + 1 => by
    ext p
    change ds (pderiv a b (fun q => u q + v q)) p = ds (pderiv a b u) p + ds (pderiv a b v) p
    rw [pderiv_add hu hv a b]
    exact ds_add (contDiff_pderiv hu a b) (contDiff_pderiv hv a b) p

lemma pderiv_neg {u : ℝ × ℝ → E} (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u) :
    ∀ a b : ℕ, pderiv a b (fun q => -u q) = fun q => -pderiv a b u q
  | 0, 0 => rfl
  | a + 1, 0 => by
    ext p
    change dt (pderiv a 0 (fun q => -u q)) p = -dt (pderiv a 0 u) p
    rw [pderiv_neg hu a 0]
    exact dt_neg (contDiff_pderiv hu a 0) p
  | a, b + 1 => by
    ext p
    change ds (pderiv a b (fun q => -u q)) p = -ds (pderiv a b u) p
    rw [pderiv_neg hu a b]
    exact ds_neg (contDiff_pderiv hu a b) p

lemma pderiv_const_smul {u : ℝ × ℝ → E} (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u) (c : ℝ) :
    ∀ a b : ℕ, pderiv a b (fun q => c • u q) = fun q => c • pderiv a b u q
  | 0, 0 => rfl
  | a + 1, 0 => by
    ext p
    change dt (pderiv a 0 (fun q => c • u q)) p = c • dt (pderiv a 0 u) p
    rw [pderiv_const_smul hu c a 0]
    exact dt_const_smul (contDiff_pderiv hu a 0) c p
  | a, b + 1 => by
    ext p
    change ds (pderiv a b (fun q => c • u q)) p = c • ds (pderiv a b u) p
    rw [pderiv_const_smul hu c a b]
    exact ds_const_smul (contDiff_pderiv hu a b) c p

lemma pderiv_zero_fun : ∀ a b : ℕ, pderiv a b (fun _ : ℝ × ℝ => (0 : E)) = fun _ => 0
  | 0, 0 => rfl
  | a + 1, 0 => by
    ext p; change dt (pderiv a 0 (fun _ => (0 : E))) p = 0
    rw [pderiv_zero_fun a 0]; simp [dt]
  | a, b + 1 => by
    ext p; change ds (pderiv a b (fun _ => (0 : E))) p = 0
    rw [pderiv_zero_fun a b]; simp [ds]

lemma dt_smul_s {χ : ℝ → ℝ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ)
    {u : ℝ × ℝ → E} (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u) (p : ℝ × ℝ) :
    dt (fun q => χ q.2 • u q) p = χ p.2 • dt u p := by
  have h1 : HasDerivAt (fun τ => χ p.2 • u (τ, p.2)) (χ p.2 • dt u p) p.1 :=
    (hasDerivAt_t hu p.1 p.2).const_smul (χ p.2)
  have h2 := hasDerivAt_t ((hχ.comp contDiff_snd).smul hu) p.1 p.2
  exact h2.unique h1

lemma ds_smul_s {χ : ℝ → ℝ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ)
    {u : ℝ × ℝ → E} (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u) (p : ℝ × ℝ) :
    ds (fun q => χ q.2 • u q) p = deriv χ p.2 • u p + χ p.2 • ds u p := by
  have hχd : HasDerivAt χ (deriv χ p.2) p.2 :=
    (hχ.differentiable (by decide : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)) p.2).hasDerivAt
  have h1 : HasDerivAt (fun σ => χ σ • u (p.1, σ)) (deriv χ p.2 • u p + χ p.2 • ds u p) p.2 := by
    simpa [add_comm] using hχd.smul (hasDerivAt_s hu p.1 p.2)
  have h2 := hasDerivAt_s ((hχ.comp contDiff_snd).smul hu) p.1 p.2
  exact h2.unique h1

end Linearity

/-! ### Bilinear Leibniz rule for `pderiv a b (fun p => T p (v p))` -/

section Leibniz
variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

lemma dt_clm_apply {T : ℝ × ℝ → (E₁ →L[ℝ] E₂)} {v : ℝ × ℝ → E₁}
    (hT : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) T) (hv : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) v)
    (p : ℝ × ℝ) :
    dt (fun q => T q (v q)) p = dt T p (v p) + T p (dt v p) := by
  have h1 : HasDerivAt (fun τ => T (τ, p.2) (v (τ, p.2))) (dt T p (v p) + T p (dt v p)) p.1 :=
    (hasDerivAt_t hT p.1 p.2).clm_apply (hasDerivAt_t hv p.1 p.2)
  have h2 := hasDerivAt_t (hT.clm_apply hv) p.1 p.2
  exact h2.unique h1

lemma ds_clm_apply {T : ℝ × ℝ → (E₁ →L[ℝ] E₂)} {v : ℝ × ℝ → E₁}
    (hT : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) T) (hv : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) v)
    (p : ℝ × ℝ) :
    ds (fun q => T q (v q)) p = ds T p (v p) + T p (ds v p) := by
  have h1 : HasDerivAt (fun σ => T (p.1, σ) (v (p.1, σ))) (ds T p (v p) + T p (ds v p)) p.2 :=
    (hasDerivAt_s hT p.1 p.2).clm_apply (hasDerivAt_s hv p.1 p.2)
  have h2 := hasDerivAt_s (hT.clm_apply hv) p.1 p.2
  exact h2.unique h1

private lemma pderiv_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*}
    (s : Finset ι) (f : ι → ℝ × ℝ → E)
    (hf : ∀ i ∈ s, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f i)) (a b : ℕ) (p : ℝ × ℝ) :
    pderiv a b (fun q => ∑ i ∈ s, f i q) p = ∑ i ∈ s, pderiv a b (f i) p := by
  classical
  refine Finset.induction_on s ?_ ?_ hf
  · intro _; simp [pderiv_zero_fun]
  · intro x s hx ih hf'
    have hfx := hf' x (Finset.mem_insert_self x s)
    have hfs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q => ∑ i ∈ s, f i q) :=
      ContDiff.sum fun i hi => hf' i (Finset.mem_insert_of_mem hi)
    have heq : (fun q => ∑ i ∈ insert x s, f i q) = fun q => f x q + ∑ i ∈ s, f i q := by
      ext q; exact Finset.sum_insert hx
    rw [heq, pderiv_add hfx hfs, Finset.sum_insert hx]
    dsimp only
    rw [ih (fun i hi => hf' i (Finset.mem_insert_of_mem hi))]

lemma pderiv_clm_apply {T : ℝ × ℝ → (E₁ →L[ℝ] E₂)} {v : ℝ × ℝ → E₁}
    (hT : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) T) (hv : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) v) :
    ∀ (a b : ℕ) (p : ℝ × ℝ),
      pderiv a b (fun q => T q (v q)) p =
        ∑ c ∈ Finset.range (a + 1), ∑ d ∈ Finset.range (b + 1),
          ((a.choose c * b.choose d : ℕ) : ℝ) •
            (pderiv c d T p) (pderiv (a - c) (b - d) v p)
  | 0, 0, p => by simp; rfl
  | a + 1, 0, p => by
    change dt (pderiv a 0 (fun q => T q (v q))) p = _
    have hih : pderiv a 0 (fun q => T q (v q)) = fun q =>
        ∑ c ∈ Finset.range (a + 1), ((a.choose c : ℕ) : ℝ) • (pderiv c 0 T q) (pderiv (a - c) 0 v q) := by
      ext q; simpa using pderiv_clm_apply hT hv a 0 q
    rw [hih]
    have hcd_term : ∀ c ∈ Finset.range (a + 1),
        ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
          (fun q => ((a.choose c : ℕ) : ℝ) • (pderiv c 0 T q) (pderiv (a - c) 0 v q)) := fun c _ =>
      ((contDiff_pderiv hT c 0).clm_apply (contDiff_pderiv hv (a - c) 0)).const_smul _
    have hdt_sum : dt (fun q => ∑ c ∈ Finset.range (a + 1),
        ((a.choose c : ℕ) : ℝ) • (pderiv c 0 T q) (pderiv (a - c) 0 v q)) p =
        ∑ c ∈ Finset.range (a + 1),
          dt (fun q => ((a.choose c : ℕ) : ℝ) • (pderiv c 0 T q) (pderiv (a - c) 0 v q)) p :=
      pderiv_sum (Finset.range (a + 1)) _ hcd_term 1 0 p
    rw [hdt_sum]
    have hstep : ∀ c ∈ Finset.range (a + 1),
        dt (fun q => ((a.choose c : ℕ) : ℝ) • (pderiv c 0 T q) (pderiv (a - c) 0 v q)) p =
        ((a.choose c : ℕ) : ℝ) • (pderiv (c + 1) 0 T p) (pderiv (a - c) 0 v p) +
        ((a.choose c : ℕ) : ℝ) • (pderiv c 0 T p) (pderiv (a - c + 1) 0 v p) := fun c _ => by
      rw [dt_const_smul ((contDiff_pderiv hT c 0).clm_apply (contDiff_pderiv hv (a - c) 0)),
        dt_clm_apply (contDiff_pderiv hT c 0) (contDiff_pderiv hv (a - c) 0), smul_add]
      rfl
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_self, mul_one, Nat.sub_zero]
    rw [Finset.sum_range_succ' (fun c => ((a.choose c : ℕ) : ℝ) • (pderiv c 0 T p) (pderiv (a - c + 1) 0 v p)),
      Finset.sum_range_succ (fun c => ((a.choose c : ℕ) : ℝ) • (pderiv (c + 1) 0 T p) (pderiv (a - c) 0 v p))]
    rw [Finset.sum_range_succ' (fun c => (((a + 1).choose c : ℕ) : ℝ) • (pderiv c 0 T p) (pderiv (a + 1 - c) 0 v p)),
      Finset.sum_range_succ (fun c => (((a + 1).choose (c + 1) : ℕ) : ℝ) • (pderiv (c + 1) 0 T p) (pderiv (a + 1 - (c + 1)) 0 v p))]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.sub_self, Nat.add_sub_add_right]
    have hmid : ∑ k ∈ Finset.range a, (((a + 1).choose (k + 1) : ℕ) : ℝ) • (pderiv (k + 1) 0 T p) (pderiv (a - k) 0 v p) =
        (∑ k ∈ Finset.range a, ((a.choose k : ℕ) : ℝ) • (pderiv (k + 1) 0 T p) (pderiv (a - k) 0 v p)) +
        (∑ k ∈ Finset.range a, ((a.choose (k + 1) : ℕ) : ℝ) • (pderiv (k + 1) 0 T p) (pderiv (a - (k + 1) + 1) 0 v p)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k + 1 ≤ a := Finset.mem_range.mp hk
      rw [Nat.choose_succ_succ, Nat.cast_add, add_smul, show a - (k + 1) + 1 = a - k by omega]
    rw [hmid]; abel
  | a, b + 1, p => by
    change ds (pderiv a b (fun q => T q (v q))) p = _
    have hih : pderiv a b (fun q => T q (v q)) = fun q =>
        ∑ c ∈ Finset.range (a + 1), ∑ d ∈ Finset.range (b + 1),
          ((a.choose c * b.choose d : ℕ) : ℝ) • (pderiv c d T q) (pderiv (a - c) (b - d) v q) := by
      ext q; exact pderiv_clm_apply hT hv a b q
    rw [hih]
    have hcd_outer : ∀ c ∈ Finset.range (a + 1),
        ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q => ∑ d ∈ Finset.range (b + 1),
          ((a.choose c * b.choose d : ℕ) : ℝ) • (pderiv c d T q) (pderiv (a - c) (b - d) v q)) := fun c _ =>
      ContDiff.sum fun d _ =>
        ((contDiff_pderiv hT c d).clm_apply (contDiff_pderiv hv (a - c) (b - d))).const_smul _
    change pderiv 0 1 (fun q => ∑ c ∈ Finset.range (a + 1), ∑ d ∈ Finset.range (b + 1),
      ((a.choose c * b.choose d : ℕ) : ℝ) • (pderiv c d T q) (pderiv (a - c) (b - d) v q)) p = _
    rw [pderiv_sum (Finset.range (a + 1)) _ hcd_outer 0 1 p]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hcd_inner : ∀ d ∈ Finset.range (b + 1),
        ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
          (fun q => ((a.choose c * b.choose d : ℕ) : ℝ) • (pderiv c d T q) (pderiv (a - c) (b - d) v q)) := fun d _ =>
      ((contDiff_pderiv hT c d).clm_apply (contDiff_pderiv hv (a - c) (b - d))).const_smul _
    change pderiv 0 1 (fun q => ∑ d ∈ Finset.range (b + 1),
      ((a.choose c * b.choose d : ℕ) : ℝ) • (pderiv c d T q) (pderiv (a - c) (b - d) v q)) p = _
    rw [pderiv_sum (Finset.range (b + 1)) _ hcd_inner 0 1 p]
    have hstep : ∀ d ∈ Finset.range (b + 1),
        pderiv 0 1 (fun q => ((a.choose c * b.choose d : ℕ) : ℝ) • (pderiv c d T q) (pderiv (a - c) (b - d) v q)) p =
        ((a.choose c * b.choose d : ℕ) : ℝ) • (pderiv c (d + 1) T p) (pderiv (a - c) (b - d) v p) +
        ((a.choose c * b.choose d : ℕ) : ℝ) • (pderiv c d T p) (pderiv (a - c) (b - d + 1) v p) := fun d _ => by
      change ds (fun q => ((a.choose c * b.choose d : ℕ) : ℝ) • (pderiv c d T q) (pderiv (a - c) (b - d) v q)) p = _
      rw [ds_const_smul ((contDiff_pderiv hT c d).clm_apply (contDiff_pderiv hv (a - c) (b - d))),
        ds_clm_apply (contDiff_pderiv hT c d) (contDiff_pderiv hv (a - c) (b - d)), smul_add]
      rfl
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ' (fun d => ((a.choose c * b.choose d : ℕ) : ℝ) • (pderiv c d T p) (pderiv (a - c) (b - d + 1) v p)),
      Finset.sum_range_succ (fun d => ((a.choose c * b.choose d : ℕ) : ℝ) • (pderiv c (d + 1) T p) (pderiv (a - c) (b - d) v p))]
    rw [Finset.sum_range_succ' (fun d => ((a.choose c * (b + 1).choose d : ℕ) : ℝ) • (pderiv c d T p) (pderiv (a - c) (b + 1 - d) v p)),
      Finset.sum_range_succ (fun d => ((a.choose c * (b + 1).choose (d + 1) : ℕ) : ℝ) • (pderiv c (d + 1) T p) (pderiv (a - c) (b + 1 - (d + 1)) v p))]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.sub_self, Nat.add_sub_add_right]
    have hmid : ∑ k ∈ Finset.range b,
          ((a.choose c * (b + 1).choose (k + 1) : ℕ) : ℝ) • (pderiv c (k + 1) T p) (pderiv (a - c) (b - k) v p) =
        (∑ k ∈ Finset.range b, ((a.choose c * b.choose k : ℕ) : ℝ) • (pderiv c (k + 1) T p) (pderiv (a - c) (b - k) v p)) +
        (∑ k ∈ Finset.range b, ((a.choose c * b.choose (k + 1) : ℕ) : ℝ) • (pderiv c (k + 1) T p) (pderiv (a - c) (b - (k + 1) + 1) v p)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k + 1 ≤ b := Finset.mem_range.mp hk
      rw [Nat.choose_succ_succ, mul_add, Nat.cast_add, add_smul, show b - (k + 1) + 1 = b - k by omega]
    rw [hmid]; abel

lemma contDiff_iteratedDeriv_infty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : ℝ → E} (hB : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) B) :
    ∀ a : ℕ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (iteratedDeriv a B)
  | 0 => by simpa [iteratedDeriv_zero] using hB
  | a + 1 => by
    have hprev := contDiff_iteratedDeriv_infty hB a
    rw [iteratedDeriv_succ, contDiff_infty]
    intro n
    exact ((contDiff_succ_iff_deriv (n := n)).mp ((contDiff_infty.mp hprev) (n + 1))).2.2

/-- Specialization of `pderiv_clm_apply` when `T(t, s) = B(t)` depends only on `t`. -/
lemma pderiv_fst_only {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : ℝ → E} (hB : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) B) :
    ∀ (a b : ℕ) (p : ℝ × ℝ),
      pderiv a b (fun q : ℝ × ℝ => B q.1) p = if b = 0 then iteratedDeriv a B p.1 else 0
  | 0, 0, p => by simp; rfl
  | a + 1, 0, p => by
    simp only [↓reduceIte]
    change dt (pderiv a 0 (fun q : ℝ × ℝ => B q.1)) p = iteratedDeriv (a + 1) B p.1
    have hih : pderiv a 0 (fun q : ℝ × ℝ => B q.1) = fun q => iteratedDeriv a B q.1 := by
      ext q; simpa using pderiv_fst_only hB a 0 q
    rw [hih]
    have hcd_iter : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (iteratedDeriv a B) :=
      contDiff_iteratedDeriv_infty hB a
    have hcd_fst : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q : ℝ × ℝ => iteratedDeriv a B q.1) :=
      hcd_iter.comp contDiff_fst
    have hd1 := hasDerivAt_t hcd_fst p.1 p.2
    have hd2 : HasDerivAt (fun τ => iteratedDeriv a B τ) (deriv (iteratedDeriv a B) p.1) p.1 :=
      (hcd_iter.differentiable (by decide : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)) p.1).hasDerivAt
    rw [hd1.unique hd2, ← iteratedDeriv_succ]
  | a, b + 1, p => by
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    change ds (pderiv a b (fun q : ℝ × ℝ => B q.1)) p = 0
    have hih : pderiv a b (fun q : ℝ × ℝ => B q.1) = fun q => if b = 0 then iteratedDeriv a B q.1 else 0 := by
      ext q; exact pderiv_fst_only hB a b q
    rw [hih]
    by_cases hb : b = 0
    · simp only [hb, ↓reduceIte]
      have hcd_fst : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q : ℝ × ℝ => iteratedDeriv a B q.1) :=
        (contDiff_iteratedDeriv_infty hB a).comp contDiff_fst
      exact (hasDerivAt_s hcd_fst p.1 p.2).unique (hasDerivAt_const p.2 (iteratedDeriv a B p.1))
    · simp only [hb, ↓reduceIte, ds, fderiv_const]; rfl

lemma pderiv_clm_fst_apply {B : ℝ → (E₁ →L[ℝ] E₂)} {v : ℝ × ℝ → E₁}
    (hB : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) B) (hv : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) v)
    (a b : ℕ) (p : ℝ × ℝ) :
    pderiv a b (fun q => B q.1 (v q)) p =
      ∑ c ∈ Finset.range (a + 1),
        ((a.choose c : ℕ) : ℝ) • (iteratedDeriv c B p.1) (pderiv (a - c) b v p) := by
  have hBfst : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q : ℝ × ℝ => B q.1) := hB.comp contDiff_fst
  rw [pderiv_clm_apply hBfst hv a b p]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single 0]
  · simp [pderiv_fst_only hB c 0 p]
  · intro d _ hd0
    simp [pderiv_fst_only hB c d p, hd0]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos b)) h0

end Leibniz

/-! ### Coordinate derivatives `d1`, `d2` and inductive composition bounds -/

section CompositionBounds
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

def d1 {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (F : ℝ × V → W) : ℝ × V → W :=
  fun q => fderiv ℝ F q (1, 0)

def d2 {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (F : ℝ × V → W) : ℝ × V → (V →L[ℝ] W) :=
  fun q => (fderiv ℝ F q).comp (ContinuousLinearMap.inr ℝ ℝ V)

lemma contDiff_d1 {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : ℝ × V → W} (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (d1 F) := by
  have hfd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ F) := by
    rw [contDiff_infty] at hF ⊢
    intro n; exact (hF (n + 1)).fderiv_right (by norm_cast)
  exact hfd.clm_apply contDiff_const

lemma contDiff_d2 {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : ℝ × V → W} (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (d2 F) := by
  have hfd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ F) := by
    rw [contDiff_infty] at hF ⊢
    intro n; exact (hF (n + 1)).fderiv_right (by norm_cast)
  exact ((ContinuousLinearMap.compL ℝ V (ℝ × V) W).flip (ContinuousLinearMap.inr ℝ ℝ V)).contDiff.comp hfd

lemma norm_iteratedFDeriv_d1_le {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : ℝ × V → W} (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) (j : ℕ) (q : ℝ × V) :
    ‖iteratedFDeriv ℝ j (d1 F) q‖ ≤ ‖iteratedFDeriv ℝ (j + 1) F q‖ := by
  have hfd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ F) := by
    rw [contDiff_infty] at hF ⊢
    intro n; exact (hF (n + 1)).fderiv_right (by norm_cast)
  have hcomp := ContinuousLinearMap.iteratedFDeriv_comp_left
    (ContinuousLinearMap.apply ℝ W ((1 : ℝ), (0 : V)))
    (hfd.contDiffAt (x := q)) (i := j) (by exact_mod_cast le_top)
  refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v => ?_
  let w : Fin (j + 1) → ℝ × V := Fin.snoc v ((1 : ℝ), (0 : V))
  have heval : (iteratedFDeriv ℝ j (d1 F) q) v = (iteratedFDeriv ℝ (j + 1) F q) w := by
    have h1 := congrArg (fun L => L v) hcomp
    have h2 : (iteratedFDeriv ℝ (j + 1) F q) w =
        (iteratedFDeriv ℝ j (fderiv ℝ F) q v) ((1 : ℝ), (0 : V)) := by
      have h0 := iteratedFDeriv_succ_apply_right (𝕜 := ℝ) (f := F) (x := q) (m := w)
      simpa [w, Fin.init_snoc, Fin.snoc_last] using h0
    rw [h2]; exact h1
  rw [heval]
  calc ‖(iteratedFDeriv ℝ (j + 1) F q) w‖
      ≤ ‖iteratedFDeriv ℝ (j + 1) F q‖ * ∏ i : Fin (j + 1), ‖w i‖ :=
        ContinuousMultilinearMap.le_opNorm _ w
    _ = ‖iteratedFDeriv ℝ (j + 1) F q‖ * ∏ i : Fin j, ‖v i‖ := by
        rw [Fin.prod_univ_castSucc]
        simp [w, Fin.snoc_castSucc, Fin.snoc_last, Prod.norm_def]

lemma norm_iteratedFDeriv_d2_le {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : ℝ × V → W} (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) (j : ℕ) (q : ℝ × V) :
    ‖iteratedFDeriv ℝ j (d2 F) q‖ ≤ ‖iteratedFDeriv ℝ (j + 1) F q‖ := by
  have hfd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ F) := by
    rw [contDiff_infty] at hF ⊢
    intro n; exact (hF (n + 1)).fderiv_right (by norm_cast)
  let L := (ContinuousLinearMap.compL ℝ V (ℝ × V) W).flip (ContinuousLinearMap.inr ℝ ℝ V)
  have hcomp := ContinuousLinearMap.iteratedFDeriv_comp_left L
    (hfd.contDiffAt (x := q)) (i := j) (by exact_mod_cast le_top)
  refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)) fun x => ?_
  let w : Fin (j + 1) → ℝ × V := Fin.snoc v ((0 : ℝ), x)
  have heval : ((iteratedFDeriv ℝ j (d2 F) q) v) x = (iteratedFDeriv ℝ (j + 1) F q) w := by
    have h1 := congrArg (fun M => (M v) x) hcomp
    have h2 : (iteratedFDeriv ℝ (j + 1) F q) w =
        (iteratedFDeriv ℝ j (fderiv ℝ F) q v) ((0 : ℝ), x) := by
      have h0 := iteratedFDeriv_succ_apply_right (𝕜 := ℝ) (f := F) (x := q) (m := w)
      simpa [w, Fin.init_snoc, Fin.snoc_last] using h0
    rw [h2]; exact h1
  rw [heval]
  calc ‖(iteratedFDeriv ℝ (j + 1) F q) w‖
      ≤ ‖iteratedFDeriv ℝ (j + 1) F q‖ * ∏ i : Fin (j + 1), ‖w i‖ :=
        ContinuousMultilinearMap.le_opNorm _ w
    _ = ‖iteratedFDeriv ℝ (j + 1) F q‖ * ((∏ i : Fin j, ‖v i‖) * ‖x‖) := by
        rw [Fin.prod_univ_castSucc]
        simp [w, Fin.snoc_castSucc, Fin.snoc_last, Prod.norm_def]
    _ = (‖iteratedFDeriv ℝ (j + 1) F q‖ * ∏ i : Fin j, ‖v i‖) * ‖x‖ := by ring

lemma d1_zero_of_zero {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : ℝ × V → W} (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F)
    (h0 : ∀ t : ℝ, F (t, 0) = 0) (t : ℝ) : d1 F (t, 0) = 0 := by
  have h1 : HasDerivAt (fun τ => F (τ, (0 : V))) (d1 F (t, 0)) t :=
    (hF.differentiable (by decide : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)) (t, 0)).hasFDerivAt.comp_hasDerivAt
      t ((hasDerivAt_id t).prod (hasDerivAt_const t (0 : V)))
  have h2 : HasDerivAt (fun τ : ℝ => F (τ, (0 : V))) 0 t := by
    rw [show (fun τ : ℝ => F (τ, (0 : V))) = fun _ => 0 from funext h0]
    exact hasDerivAt_const t 0
  exact h1.unique h2

lemma dt_comp_xi {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : ℝ × V → W} (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F)
    {ξ : ℝ × ℝ → V} (hξ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ) (p : ℝ × ℝ) :
    dt (fun q => F (q.1, ξ q)) p = d1 F (p.1, ξ p) + d2 F (p.1, ξ p) (dt ξ p) := by
  have h1 : HasDerivAt (fun τ => F (τ, ξ (τ, p.2)))
      (fderiv ℝ F (p.1, ξ p) (1, dt ξ p)) p.1 :=
    (hF.differentiable (by decide : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)) (p.1, ξ p)).hasFDerivAt.comp_hasDerivAt
      p.1 ((hasDerivAt_id p.1).prod (hasDerivAt_t hξ p.1 p.2))
  have hcd_comp : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q : ℝ × ℝ => F (q.1, ξ q)) :=
    hF.comp (contDiff_fst.prod hξ)
  have h2 := hasDerivAt_t hcd_comp p.1 p.2
  rw [h2.unique h1]
  have hsplit : ((1 : ℝ), dt ξ p) = ((1 : ℝ), (0 : V)) + ((0 : ℝ), dt ξ p) := by ext <;> simp
  conv_lhs => rw [hsplit]
  rw [map_add]; rfl

lemma ds_comp_xi {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : ℝ × V → W} (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F)
    {ξ : ℝ × ℝ → V} (hξ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ) (p : ℝ × ℝ) :
    ds (fun q => F (q.1, ξ q)) p = d2 F (p.1, ξ p) (ds ξ p) := by
  have h1 : HasDerivAt (fun σ => F (p.1, ξ (p.1, σ)))
      (fderiv ℝ F (p.1, ξ p) (0, ds ξ p)) p.2 :=
    (hF.differentiable (by decide : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)) (p.1, ξ p)).hasFDerivAt.comp_hasDerivAt
      p.2 ((hasDerivAt_const p.2 p.1).prod (hasDerivAt_s hξ p.1 p.2))
  have h2 := hasDerivAt_s (hF.comp (contDiff_fst.prod hξ)) p.1 p.2
  exact h2.unique h1

/-- Pointwise sum of order-`j` partial derivative norms of `ξ` at `p`. -/
def derivSum (ξ : ℝ × ℝ → V) (j : ℕ) (p : ℝ × ℝ) : ℝ :=
  ∑ a ∈ Finset.range (j + 1), ‖pderiv a (j - a) ξ p‖

lemma derivSum_nonneg (ξ : ℝ × ℝ → V) (j : ℕ) (p : ℝ × ℝ) : 0 ≤ derivSum ξ j p :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

lemma norm_pderiv_le_derivSum (ξ : ℝ × ℝ → V) {a b : ℕ} (p : ℝ × ℝ) :
    ‖pderiv a b ξ p‖ ≤ derivSum ξ (a + b) p := by
  unfold derivSum
  have hmem : a ∈ Finset.range (a + b + 1) := Finset.mem_range.mpr (by omega)
  have h1 := Finset.single_le_sum (f := fun i => ‖pderiv i (a + b - i) ξ p‖)
    (fun _ _ => norm_nonneg _) hmem
  dsimp only at h1
  rwa [Nat.add_sub_cancel_left] at h1

lemma norm_F_le_of_zero {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : ℝ × V → W} (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F)
    (h0 : ∀ t, F (t, 0) = 0) {r₀ M : ℝ} (hr₀ : 0 < r₀)
    (hM : ∀ t v, ‖v‖ < r₀ → ‖iteratedFDeriv ℝ 1 F (t, v)‖ ≤ M)
    (t : ℝ) {v : V} (hv : ‖v‖ < r₀) :
    ‖F (t, v)‖ ≤ M * ‖v‖ := by
  have hfd_le : ∀ w ∈ Metric.ball (0 : V) r₀, ‖fderiv ℝ (fun u => F (t, u)) w‖ ≤ M := by
    intro w hw
    have hw' : ‖w‖ < r₀ := by simpa [Metric.mem_ball] using hw
    have hcomp : HasFDerivAt (fun u => F (t, u)) (d2 F (t, w)) w :=
      (hF.differentiable (by decide : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)) (t, w)).hasFDerivAt.comp w
        ((hasFDerivAt_const t w).prod (hasFDerivAt_id w))
    rw [hcomp.fderiv]
    have h0 := norm_iteratedFDeriv_d2_le hF 0 (t, w)
    rw [norm_iteratedFDeriv_zero] at h0
    exact h0.trans (hM t w hw')
  have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
    (f := fun u => F (t, u)) (s := Metric.ball (0 : V) r₀) (x := (0 : V)) (y := v)
    (fun w _ => (hF.comp (contDiff_const.prod contDiff_id)).differentiable
      (by decide : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)) w)
    hfd_le (convex_ball (0 : V) r₀) (Metric.mem_ball_self hr₀) (by simpa [Metric.mem_ball] using hv)
  simpa [h0 t] using hmvt

/-- General `k ≥ 3` inductive pointwise composition bound:
given `‖ξ p‖ < r₀` and `derivSum ξ j p ≤ B` for all `1 ≤ j ≤ k - 2` (with `B ≥ 1`),
for every `n ≤ k` and every `F : ℝ × V → W` with `‖iteratedFDeriv ℝ j F (t, v)‖ ≤ M` for `j ≤ n`,
all `n`-th partial derivatives of `F(p.1, ξ p)` are bounded:
1. If `n ≤ k - 2`: `‖pderiv a b (F ∘ ξ̃) p‖ ≤ C(n, B) * M`.
2. If `n ≤ k`: `‖pderiv a b (F ∘ ξ̃) p‖ ≤ C(n, B) * M * (1 + ∑_{j = k-1}^n derivSum ξ j p)`. -/
theorem pderiv_comp_higher_bound (k : ℕ) (hk : 3 ≤ k) (r₀ B : ℝ) (_hr₀ : 0 < r₀) (hB : 1 ≤ B) :
    ∀ n : ℕ, n ≤ k → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
        (F : ℝ × V → W) (_hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F)
        (M : ℝ) (_hMnn : 0 ≤ M)
        (_hM : ∀ j ≤ n, ∀ t v, ‖v‖ < r₀ → ‖iteratedFDeriv ℝ j F (t, v)‖ ≤ M)
        (ξ : ℝ × ℝ → V) (_hξ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ)
        (p : ℝ × ℝ) (_hsmall : ‖ξ p‖ < r₀)
        (_hLinf : ∀ j, 1 ≤ j → j ≤ k - 2 → derivSum ξ j p ≤ B)
        (a b : ℕ), a + b = n →
          (n ≤ k - 2 → ‖pderiv a b (fun q => F (q.1, ξ q)) p‖ ≤ C * M) ∧
          ‖pderiv a b (fun q => F (q.1, ξ q)) p‖ ≤
            C * M * (1 + ∑ j ∈ Finset.Icc (k - 1) n, derivSum ξ j p) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hnk
    rcases n with _ | n
    · refine ⟨1, zero_le_one, fun W _ _ F _ M _ hM ξ _ p hsmall _ a b hab => ?_⟩
      have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst ha hb
      have h0 : ‖F (p.1, ξ p)‖ ≤ M := by
        simpa [norm_iteratedFDeriv_zero] using hM 0 le_rfl p.1 (ξ p) hsmall
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.Icc (k - 1) 0, derivSum ξ j p :=
        Finset.sum_nonneg fun j _ => derivSum_nonneg ξ j p
      refine ⟨fun _ => by simpa [pderiv] using h0, ?_⟩
      simp only [pderiv, one_mul]
      exact h0.trans (le_mul_of_one_le_right (by linarith only [norm_nonneg (F (p.1, ξ p)), h0])
        (by linarith only [hsum_nn]))
    · -- Strong IH gives a constant `C_prev m` for every `m ≤ n`
      have hprev : ∀ m ≤ n, ∃ C : ℝ, 0 ≤ C ∧
          ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
            (F : ℝ × V → W) (_hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F)
            (M : ℝ) (_hMnn : 0 ≤ M)
            (_hM : ∀ j ≤ m, ∀ t v, ‖v‖ < r₀ → ‖iteratedFDeriv ℝ j F (t, v)‖ ≤ M)
            (ξ : ℝ × ℝ → V) (_hξ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ)
            (p : ℝ × ℝ) (_hsmall : ‖ξ p‖ < r₀)
            (_hLinf : ∀ j, 1 ≤ j → j ≤ k - 2 → derivSum ξ j p ≤ B)
            (a b : ℕ), a + b = m →
              (m ≤ k - 2 → ‖pderiv a b (fun q => F (q.1, ξ q)) p‖ ≤ C * M) ∧
              ‖pderiv a b (fun q => F (q.1, ξ q)) p‖ ≤
                C * M * (1 + ∑ j ∈ Finset.Icc (k - 1) m, derivSum ξ j p) :=
        fun m hm => ih m (Nat.lt_succ_of_le hm) (hm.trans (Nat.le_of_succ_le hnk))
      choose Cprev hCprev_nn hCprev using hprev
      set K : ℝ := 1 + ∑ m : Fin (n + 1), Cprev m.1 (Nat.lt_succ_iff.mp m.2)
      have hK_nn : 0 ≤ K := add_nonneg zero_le_one (Finset.sum_nonneg fun m _ => hCprev_nn m.1 _)
      have hCprev_le : ∀ m (hm : m ≤ n), Cprev m hm ≤ K := fun m hm => by
        have hmem : (⟨m, Nat.lt_succ_of_le hm⟩ : Fin (n + 1)) ∈ Finset.univ := Finset.mem_univ _
        have h1 := Finset.single_le_sum (f := fun i : Fin (n + 1) => Cprev i.1 (Nat.lt_succ_iff.mp i.2))
          (fun i _ => hCprev_nn i.1 _) hmem
        simp only [K]; linarith only [h1]
      set Cnew : ℝ := K + (4 : ℝ) ^ n * K * B
      have hCnew_nn : 0 ≤ Cnew := by positivity
      refine ⟨Cnew, hCnew_nn, fun W _ _ F hF M hMnn hM ξ hξ p hsmall hLinf a b hab => ?_⟩
      -- Helper to bound `pderiv a' b' (fun q => d2 F (q.1, ξ q) (w q))` when `a' + b' = n` and `w = dt ξ` or `ds ξ`
      have hleib_bound : ∀ (a' b' : ℕ) (w : ℝ × ℝ → V), a' + b' = n →
          (w = dt ξ ∨ w = ds ξ) →
          (n + 1 ≤ k - 2 → ‖pderiv a' b' (fun q => d2 F (q.1, ξ q) (w q)) p‖ ≤ ((4 : ℝ) ^ n * K * B) * M) ∧
          ‖pderiv a' b' (fun q => d2 F (q.1, ξ q) (w q)) p‖ ≤
            ((4 : ℝ) ^ n * K * B) * M * (1 + ∑ j ∈ Finset.Icc (k - 1) (n + 1), derivSum ξ j p) := by
        intro a' b' w hab' hw
        have hw_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) w := by
          rcases hw with rfl | rfl; exact contDiff_dt hξ; exact contDiff_ds hξ
        have hd2_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (d2 F) := contDiff_d2 hF
        have hM_d2 : ∀ j ≤ n, ∀ t v, ‖v‖ < r₀ → ‖iteratedFDeriv ℝ j (d2 F) (t, v)‖ ≤ M := fun j hj t v hv =>
          (norm_iteratedFDeriv_d2_le hF j (t, v)).trans (hM (j + 1) (by omega) t v hv)
        have hw_pderiv : ∀ c d : ℕ, ‖pderiv c d w p‖ ≤ derivSum ξ (c + d + 1) p := by
          intro c d
          rcases hw with rfl | rfl
          · rw [pderiv_dt hξ c d]; simpa [Nat.add_right_comm] using norm_pderiv_le_derivSum ξ (a := c + 1) (b := d) p
          · rw [pderiv_ds hξ c d]; exact norm_pderiv_le_derivSum ξ (a := c) (b := d + 1) p
        have hd2_ξ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q => d2 F (q.1, ξ q)) :=
          hd2_cd.comp (contDiff_fst.prod hξ)
        rw [pderiv_clm_apply hd2_ξ hw_cd a' b' p]
        have hchoose_sum : ∑ c ∈ Finset.range (a' + 1), ∑ d ∈ Finset.range (b' + 1),
            ((a'.choose c * b'.choose d : ℕ) : ℝ) ≤ (4 : ℝ) ^ n := by
          have hprod : ∑ c ∈ Finset.range (a' + 1), ∑ d ∈ Finset.range (b' + 1),
              ((a'.choose c * b'.choose d : ℕ) : ℝ) =
              (∑ c ∈ Finset.range (a' + 1), (a'.choose c : ℝ)) *
              (∑ d ∈ Finset.range (b' + 1), (b'.choose d : ℝ)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun d _ => by push_cast; ring
          rw [hprod]
          have ha_sum : ∑ c ∈ Finset.range (a' + 1), (a'.choose c : ℝ) = (2 : ℝ) ^ a' := by
            exact_mod_cast Nat.sum_range_choose a'
          have hb_sum : ∑ d ∈ Finset.range (b' + 1), (b'.choose d : ℝ) = (2 : ℝ) ^ b' := by
            exact_mod_cast Nat.sum_range_choose b'
          rw [ha_sum, hb_sum, ← pow_add, hab']
          exact pow_le_pow_left₀ (by positivity) (by norm_num : (2 : ℝ) ≤ 4) n
        constructor
        · intro hlow
          calc ‖∑ c ∈ Finset.range (a' + 1), ∑ d ∈ Finset.range (b' + 1),
                ((a'.choose c * b'.choose d : ℕ) : ℝ) •
                  (pderiv c d (fun q => d2 F (q.1, ξ q)) p) (pderiv (a' - c) (b' - d) w p)‖
              ≤ ∑ c ∈ Finset.range (a' + 1), ∑ d ∈ Finset.range (b' + 1),
                  ((a'.choose c * b'.choose d : ℕ) : ℝ) * (K * M * B) := by
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c hc => ?_)
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
                have hc' : c ≤ a' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
                have hd' : d ≤ b' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
                have hcd_le : c + d ≤ n := by omega
                rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
                refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
                have hT := (hCprev (c + d) hcd_le (V →L[ℝ] W) (d2 F) hd2_cd M hMnn
                  (fun j hj => hM_d2 j (hj.trans hcd_le)) ξ hξ p hsmall hLinf c d rfl).1 (by omega)
                have hT' : ‖pderiv c d (fun q => d2 F (q.1, ξ q)) p‖ ≤ K * M :=
                  hT.trans (mul_le_mul_of_nonneg_right (hCprev_le (c + d) hcd_le) hMnn)
                have hv_ord : (a' - c) + (b' - d) + 1 ≤ k - 2 := by omega
                have hv_bd : ‖pderiv (a' - c) (b' - d) w p‖ ≤ B :=
                  (hw_pderiv (a' - c) (b' - d)).trans (hLinf _ (by omega) hv_ord)
                exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hT' hv_bd (norm_nonneg _) (by positivity))
            _ = (∑ c ∈ Finset.range (a' + 1), ∑ d ∈ Finset.range (b' + 1),
                  ((a'.choose c * b'.choose d : ℕ) : ℝ)) * (K * M * B) := by
                simp only [← Finset.sum_mul]
            _ ≤ (4 : ℝ) ^ n * (K * M * B) := mul_le_mul_of_nonneg_right hchoose_sum (by positivity)
            _ = ((4 : ℝ) ^ n * K * B) * M := by ring
        · set S := 1 + ∑ j ∈ Finset.Icc (k - 1) (n + 1), derivSum ξ j p
          have hS_ge1 : 1 ≤ S := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => derivSum_nonneg ξ j p)
          calc ‖∑ c ∈ Finset.range (a' + 1), ∑ d ∈ Finset.range (b' + 1),
                ((a'.choose c * b'.choose d : ℕ) : ℝ) •
                  (pderiv c d (fun q => d2 F (q.1, ξ q)) p) (pderiv (a' - c) (b' - d) w p)‖
              ≤ ∑ c ∈ Finset.range (a' + 1), ∑ d ∈ Finset.range (b' + 1),
                  ((a'.choose c * b'.choose d : ℕ) : ℝ) * (K * M * B * S) := by
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c hc => ?_)
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
                have hc' : c ≤ a' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
                have hd' : d ≤ b' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
                have hcd_le : c + d ≤ n := by omega
                set p₁ := c + d
                set p₂ := (a' - c) + (b' - d) + 1
                have hp12 : p₁ + p₂ = n + 1 := by omega
                rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
                refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
                by_cases hp1 : p₁ ≤ k - 2
                · have hT := (hCprev p₁ hcd_le (V →L[ℝ] W) (d2 F) hd2_cd M hMnn
                    (fun j hj => hM_d2 j (hj.trans hcd_le)) ξ hξ p hsmall hLinf c d rfl).1 hp1
                  have hT' : ‖pderiv c d (fun q => d2 F (q.1, ξ q)) p‖ ≤ K * M :=
                    hT.trans (mul_le_mul_of_nonneg_right (hCprev_le p₁ hcd_le) hMnn)
                  have hv_bd : ‖pderiv (a' - c) (b' - d) w p‖ ≤ B * S := by
                    by_cases hp2 : p₂ ≤ k - 2
                    · exact ((hw_pderiv _ _).trans (hLinf p₂ (by omega) hp2)).trans
                        (le_mul_of_one_le_right (by linarith only [hB]) hS_ge1)
                    · have hp2_mem : p₂ ∈ Finset.Icc (k - 1) (n + 1) :=
                        Finset.mem_Icc.mpr ⟨by omega, by omega⟩
                      have hleS : derivSum ξ p₂ p ≤ S := by
                        have h1 := Finset.single_le_sum (f := fun j => derivSum ξ j p)
                          (fun j _ => derivSum_nonneg ξ j p) hp2_mem
                        simp only [S]; linarith only [h1]
                      exact ((hw_pderiv _ _).trans hleS).trans
                        (le_mul_of_one_le_left (by linarith only [hS_ge1]) hB)
                  have := (ContinuousLinearMap.le_opNorm _ _).trans
                    (mul_le_mul hT' hv_bd (norm_nonneg _) (by positivity))
                  linarith only [this, show K * M * (B * S) = K * M * B * S by ring]
                · -- Here `p₁ ≥ k - 1`, so since `p₁ + p₂ = n + 1 ≤ k`, we MUST have `p₂ = 1 ≤ k - 2`!
                  have hp2_eq : (a' - c) + (b' - d) + 1 = 1 := by omega
                  have hT := (hCprev p₁ hcd_le (V →L[ℝ] W) (d2 F) hd2_cd M hMnn
                    (fun j hj => hM_d2 j (hj.trans hcd_le)) ξ hξ p hsmall hLinf c d rfl).2
                  have hsub_sum : ∑ j ∈ Finset.Icc (k - 1) p₁, derivSum ξ j p ≤
                      ∑ j ∈ Finset.Icc (k - 1) (n + 1), derivSum ξ j p :=
                    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega))
                      (fun j _ _ => derivSum_nonneg ξ j p)
                  have hS1_nn : 0 ≤ 1 + ∑ j ∈ Finset.Icc (k - 1) p₁, derivSum ξ j p :=
                    add_nonneg zero_le_one (Finset.sum_nonneg fun j _ => derivSum_nonneg ξ j p)
                  have hT' : ‖pderiv c d (fun q => d2 F (q.1, ξ q)) p‖ ≤ K * M * S := by
                    calc _ ≤ Cprev p₁ hcd_le * M * (1 + ∑ j ∈ Finset.Icc (k - 1) p₁, derivSum ξ j p) := hT
                      _ ≤ K * M * S := mul_le_mul
                          (mul_le_mul_of_nonneg_right (hCprev_le p₁ hcd_le) hMnn)
                          (by simp only [S]; linarith only [hsub_sum]) hS1_nn (mul_nonneg hK_nn hMnn)
                  have hv_bd : ‖pderiv (a' - c) (b' - d) w p‖ ≤ B :=
                    (hw_pderiv _ _).trans (by rw [hp2_eq]; exact hLinf 1 le_rfl (by omega))
                  have := (ContinuousLinearMap.le_opNorm _ _).trans
                    (mul_le_mul hT' hv_bd (norm_nonneg _) (by positivity))
                  linarith only [this, show K * M * S * B = K * M * B * S by ring]
            _ = (∑ c ∈ Finset.range (a' + 1), ∑ d ∈ Finset.range (b' + 1),
                  ((a'.choose c * b'.choose d : ℕ) : ℝ)) * (K * M * B * S) := by
                simp only [← Finset.sum_mul]
            _ ≤ (4 : ℝ) ^ n * (K * M * B * S) := mul_le_mul_of_nonneg_right hchoose_sum (by positivity)
            _ = ((4 : ℝ) ^ n * K * B) * M * S := by ring
      -- Split on `b = 0` vs `b = b' + 1`
      have hFξ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q => F (q.1, ξ q)) :=
        hF.comp (contDiff_fst.prod hξ)
      cases b with
      | succ b' =>
        have hab' : a + b' = n := by omega
        have heq : pderiv a (b' + 1) (fun q => F (q.1, ξ q)) p =
            pderiv a b' (fun q => d2 F (q.1, ξ q) (ds ξ q)) p := by
          rw [← pderiv_ds hFξ a b']
          have hfun : ds (fun q => F (q.1, ξ q)) = fun q => d2 F (q.1, ξ q) (ds ξ q) :=
            funext fun q => ds_comp_xi hF hξ q
          rw [hfun]
        rw [heq]
        have hlb := hleib_bound a b' (ds ξ) hab' (Or.inr rfl)
        have hS_nn : 0 ≤ 1 + ∑ j ∈ Finset.Icc (k - 1) (n + 1), derivSum ξ j p :=
          add_nonneg zero_le_one (Finset.sum_nonneg fun j _ => derivSum_nonneg ξ j p)
        have hle_C : (4 : ℝ) ^ n * K * B ≤ Cnew := by simp only [Cnew]; linarith only [hK_nn]
        refine ⟨fun hlow => (hlb.1 hlow).trans (mul_le_mul_of_nonneg_right hle_C hMnn),
          hlb.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle_C hMnn) hS_nn)⟩
      | zero =>
        cases a with
        | zero => omega
        | succ a' =>
          have hab' : a' + 0 = n := by omega
          have heq : pderiv (a' + 1) 0 (fun q => F (q.1, ξ q)) p =
              pderiv a' 0 (fun q => d1 F (q.1, ξ q)) p +
              pderiv a' 0 (fun q => d2 F (q.1, ξ q) (dt ξ q)) p := by
            rw [← pderiv_dt hFξ a' 0]
            have hfun : dt (fun q => F (q.1, ξ q)) =
                fun q => d1 F (q.1, ξ q) + d2 F (q.1, ξ q) (dt ξ q) :=
              funext fun q => dt_comp_xi hF hξ q
            have hd1ξ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q => d1 F (q.1, ξ q)) :=
              (contDiff_d1 hF).comp (contDiff_fst.prod hξ)
            have hd2ξ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q => d2 F (q.1, ξ q) (dt ξ q)) :=
              ((contDiff_d2 hF).comp (contDiff_fst.prod hξ)).clm_apply (contDiff_dt hξ)
            rw [hfun, pderiv_add hd1ξ hd2ξ]
          rw [heq]
          have hM_d1 : ∀ j ≤ n, ∀ t v, ‖v‖ < r₀ → ‖iteratedFDeriv ℝ j (d1 F) (t, v)‖ ≤ M := fun j hj t v hv =>
            (norm_iteratedFDeriv_d1_le hF j (t, v)).trans (hM (j + 1) (by omega) t v hv)
          have hd1 := hCprev n le_rfl W (d1 F) (contDiff_d1 hF) M hMnn hM_d1 ξ hξ p hsmall hLinf a' 0 hab'
          have hlb := hleib_bound a' 0 (dt ξ) hab' (Or.inl rfl)
          have hsub_sum : ∑ j ∈ Finset.Icc (k - 1) n, derivSum ξ j p ≤
              ∑ j ∈ Finset.Icc (k - 1) (n + 1), derivSum ξ j p :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.le_succ n))
              (fun j _ _ => derivSum_nonneg ξ j p)
          have hS_nn : 0 ≤ 1 + ∑ j ∈ Finset.Icc (k - 1) (n + 1), derivSum ξ j p :=
            add_nonneg zero_le_one (Finset.sum_nonneg fun j _ => derivSum_nonneg ξ j p)
          have hS0_nn : 0 ≤ 1 + ∑ j ∈ Finset.Icc (k - 1) n, derivSum ξ j p :=
            add_nonneg zero_le_one (Finset.sum_nonneg fun j _ => derivSum_nonneg ξ j p)
          constructor
          · intro hlow
            have h1 := (hd1.1 (by omega)).trans (mul_le_mul_of_nonneg_right (hCprev_le n le_rfl) hMnn)
            have h2 := hlb.1 hlow
            exact (norm_add_le _ _).trans (by simp only [Cnew]; nlinarith only [h1, h2])
          · have h1 : ‖pderiv a' 0 (fun q => d1 F (q.1, ξ q)) p‖ ≤
                K * M * (1 + ∑ j ∈ Finset.Icc (k - 1) (n + 1), derivSum ξ j p) :=
              hd1.2.trans (mul_le_mul (mul_le_mul_of_nonneg_right (hCprev_le n le_rfl) hMnn)
                (by linarith only [hsub_sum]) hS0_nn (mul_nonneg hK_nn hMnn))
            have h2 := hlb.2
            exact (norm_add_le _ _).trans (by simp only [Cnew]; nlinarith only [h1, h2, hMnn, hS_nn])

/-- Zero-at-origin refinement of `pderiv_comp_higher_bound`: when `∀ t, F (t, 0) = 0`, every
`n`-th derivative (`n ≤ k`, `k ≥ 3`) is pointwise linear in `∑_{j ≤ n} derivSum ξ j p`
(no constant `O(1)` term). -/
theorem pderiv_comp_higher_zero_bound (k : ℕ) (hk : 3 ≤ k) (r₀ B : ℝ) (hr₀ : 0 < r₀) (hB : 1 ≤ B) :
    ∀ n : ℕ, n ≤ k → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
        (F : ℝ × V → W) (_hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F)
        (_h0 : ∀ t, F (t, 0) = 0)
        (M : ℝ) (_hMnn : 0 ≤ M)
        (_hM : ∀ j ≤ n + 1, ∀ t v, ‖v‖ < r₀ → ‖iteratedFDeriv ℝ j F (t, v)‖ ≤ M)
        (ξ : ℝ × ℝ → V) (_hξ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ)
        (p : ℝ × ℝ) (_hsmall : ‖ξ p‖ < r₀)
        (_hLinf : ∀ j, 1 ≤ j → j ≤ k - 2 → derivSum ξ j p ≤ B)
        (a b : ℕ), a + b = n →
          ‖pderiv a b (fun q => F (q.1, ξ q)) p‖ ≤
            C * M * ∑ j ∈ Finset.range (n + 1), derivSum ξ j p := by
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨1, zero_le_one, fun W _ _ F hF h0 M _ hM ξ _ p hsmall _ a b hab => ?_⟩
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha hb
    have h1 := norm_F_le_of_zero hF h0 hr₀ (hM 1 le_rfl) p.1 hsmall
    simpa [pderiv, derivSum] using h1
  | succ n ih =>
    intro hnk
    obtain ⟨C0, hC0_nn, hC0⟩ := ih (Nat.le_of_succ_le hnk)
    have hgen : ∀ m ≤ n, ∃ C : ℝ, 0 ≤ C ∧
        ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
          (F : ℝ × V → W) (_hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F)
          (M : ℝ) (_hMnn : 0 ≤ M)
          (_hM : ∀ j ≤ m, ∀ t v, ‖v‖ < r₀ → ‖iteratedFDeriv ℝ j F (t, v)‖ ≤ M)
          (ξ : ℝ × ℝ → V) (_hξ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ)
          (p : ℝ × ℝ) (_hsmall : ‖ξ p‖ < r₀)
          (_hLinf : ∀ j, 1 ≤ j → j ≤ k - 2 → derivSum ξ j p ≤ B)
          (a b : ℕ), a + b = m →
            (m ≤ k - 2 → ‖pderiv a b (fun q => F (q.1, ξ q)) p‖ ≤ C * M) ∧
            ‖pderiv a b (fun q => F (q.1, ξ q)) p‖ ≤
              C * M * (1 + ∑ j ∈ Finset.Icc (k - 1) m, derivSum ξ j p) :=
      fun m hm => pderiv_comp_higher_bound k hk r₀ B hr₀ hB m (hm.trans (Nat.le_of_succ_le hnk))
    choose Cg hCg_nn hCg using hgen
    set K : ℝ := 1 + ∑ m : Fin (n + 1), Cg m.1 (Nat.lt_succ_iff.mp m.2)
    have hK_nn : 0 ≤ K := add_nonneg zero_le_one (Finset.sum_nonneg fun m _ => hCg_nn m.1 _)
    have hCg_le : ∀ m (hm : m ≤ n), Cg m hm ≤ K := fun m hm => by
      have h1 := Finset.single_le_sum (f := fun i : Fin (n + 1) => Cg i.1 (Nat.lt_succ_iff.mp i.2))
        (fun i _ => hCg_nn i.1 _) (Finset.mem_univ ⟨m, Nat.lt_succ_of_le hm⟩)
      simp only [K]; linarith only [h1]
    set Cnew : ℝ := C0 + (4 : ℝ) ^ n * K * (1 + B)
    refine ⟨Cnew, by positivity, fun W _ _ F hF h0 M hMnn hM ξ hξ p hsmall hLinf a b hab => ?_⟩
    set Tot := ∑ j ∈ Finset.range (n + 2), derivSum ξ j p
    have hTot_nn : 0 ≤ Tot := Finset.sum_nonneg fun j _ => derivSum_nonneg ξ j p
    have hleib_zero : ∀ (a' b' : ℕ) (w : ℝ × ℝ → V), a' + b' = n → (w = dt ξ ∨ w = ds ξ) →
        ‖pderiv a' b' (fun q => d2 F (q.1, ξ q) (w q)) p‖ ≤ ((4 : ℝ) ^ n * K * (1 + B)) * M * Tot := by
      intro a' b' w hab' hw
      have hw_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) w := by
        rcases hw with rfl | rfl; exact contDiff_dt hξ; exact contDiff_ds hξ
      have hd2_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (d2 F) := contDiff_d2 hF
      have hM_d2 : ∀ j ≤ n, ∀ t v, ‖v‖ < r₀ → ‖iteratedFDeriv ℝ j (d2 F) (t, v)‖ ≤ M := fun j hj t v hv =>
        (norm_iteratedFDeriv_d2_le hF j (t, v)).trans (hM (j + 1) (by omega) t v hv)
      have hw_pderiv : ∀ c d : ℕ, ‖pderiv c d w p‖ ≤ derivSum ξ (c + d + 1) p := by
        intro c d
        rcases hw with rfl | rfl
        · rw [pderiv_dt hξ c d]; simpa [Nat.add_right_comm] using norm_pderiv_le_derivSum ξ (a := c + 1) (b := d) p
        · rw [pderiv_ds hξ c d]; exact norm_pderiv_le_derivSum ξ (a := c) (b := d + 1) p
      have hd2_ξ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q => d2 F (q.1, ξ q)) :=
        hd2_cd.comp (contDiff_fst.prod hξ)
      rw [pderiv_clm_apply hd2_ξ hw_cd a' b' p]
      have hchoose_sum : ∑ c ∈ Finset.range (a' + 1), ∑ d ∈ Finset.range (b' + 1),
          ((a'.choose c * b'.choose d : ℕ) : ℝ) ≤ (4 : ℝ) ^ n := by
        have hprod : ∑ c ∈ Finset.range (a' + 1), ∑ d ∈ Finset.range (b' + 1),
            ((a'.choose c * b'.choose d : ℕ) : ℝ) =
            (∑ c ∈ Finset.range (a' + 1), (a'.choose c : ℝ)) *
            (∑ d ∈ Finset.range (b' + 1), (b'.choose d : ℝ)) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by push_cast; ring
        rw [hprod, show ∑ c ∈ Finset.range (a' + 1), (a'.choose c : ℝ) = (2 : ℝ) ^ a' by exact_mod_cast Nat.sum_range_choose a',
          show ∑ d ∈ Finset.range (b' + 1), (b'.choose d : ℝ) = (2 : ℝ) ^ b' by exact_mod_cast Nat.sum_range_choose b',
          ← pow_add, hab']
        exact pow_le_pow_left₀ (by positivity) (by norm_num : (2 : ℝ) ≤ 4) n
      calc ‖∑ c ∈ Finset.range (a' + 1), ∑ d ∈ Finset.range (b' + 1),
            ((a'.choose c * b'.choose d : ℕ) : ℝ) •
              (pderiv c d (fun q => d2 F (q.1, ξ q)) p) (pderiv (a' - c) (b' - d) w p)‖
          ≤ ∑ c ∈ Finset.range (a' + 1), ∑ d ∈ Finset.range (b' + 1),
              ((a'.choose c * b'.choose d : ℕ) : ℝ) * (K * (1 + B) * M * Tot) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c hc => ?_)
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
            have hc' : c ≤ a' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
            have hd' : d ≤ b' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
            have hcd_le : c + d ≤ n := by omega
            set p₁ := c + d
            set p₂ := (a' - c) + (b' - d) + 1
            have hp12 : p₁ + p₂ = n + 1 := by omega
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            by_cases hp1 : p₁ ≤ k - 2
            · have hT := (hCg p₁ hcd_le (V →L[ℝ] W) (d2 F) hd2_cd M hMnn
                (fun j hj => hM_d2 j (hj.trans hcd_le)) ξ hξ p hsmall hLinf c d rfl).1 hp1
              have hT' : ‖pderiv c d (fun q => d2 F (q.1, ξ q)) p‖ ≤ K * M :=
                hT.trans (mul_le_mul_of_nonneg_right (hCg_le p₁ hcd_le) hMnn)
              have hv_le : ‖pderiv (a' - c) (b' - d) w p‖ ≤ Tot :=
                (hw_pderiv _ _).trans (Finset.single_le_sum (f := fun j => derivSum ξ j p)
                  (fun j _ => derivSum_nonneg ξ j p) (Finset.mem_range.mpr (by omega)))
              have := (ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul hT' hv_le (norm_nonneg _) (by positivity))
              have hBnn : 0 ≤ B := by linarith only [hB]
              have hrew : K * (1 + B) * M * Tot = K * M * Tot + K * B * M * Tot := by ring
              have hpos : 0 ≤ K * B * M * Tot := by positivity
              linarith only [this, hrew, hpos]
            · -- `p₁ ≥ k - 1`, so `p₂ = 1 ≤ k - 2`!
              have hp2_eq : (a' - c) + (b' - d) + 1 = 1 := by omega
              have hT := (hCg p₁ hcd_le (V →L[ℝ] W) (d2 F) hd2_cd M hMnn
                (fun j hj => hM_d2 j (hj.trans hcd_le)) ξ hξ p hsmall hLinf c d rfl).2
              have hsub : ∑ j ∈ Finset.Icc (k - 1) p₁, derivSum ξ j p ≤ Tot :=
                Finset.sum_le_sum_of_subset_of_nonneg
                  (fun j hj => Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hj).2; omega))
                  (fun j _ _ => derivSum_nonneg ξ j p)
              have hS1_nn : 0 ≤ 1 + ∑ j ∈ Finset.Icc (k - 1) p₁, derivSum ξ j p :=
                add_nonneg zero_le_one (Finset.sum_nonneg fun j _ => derivSum_nonneg ξ j p)
              have hT' : ‖pderiv c d (fun q => d2 F (q.1, ξ q)) p‖ ≤ K * M * (1 + Tot) :=
                hT.trans (mul_le_mul (mul_le_mul_of_nonneg_right (hCg_le p₁ hcd_le) hMnn)
                  (by linarith only [hsub]) hS1_nn (mul_nonneg hK_nn hMnn))
              have hv_le_Tot : ‖pderiv (a' - c) (b' - d) w p‖ ≤ Tot :=
                (hw_pderiv _ _).trans (Finset.single_le_sum (f := fun j => derivSum ξ j p)
                  (fun j _ => derivSum_nonneg ξ j p) (Finset.mem_range.mpr (by omega)))
              have hv_le_B : ‖pderiv (a' - c) (b' - d) w p‖ ≤ B :=
                (hw_pderiv _ _).trans (by rw [hp2_eq]; exact hLinf 1 le_rfl (by omega))
              have hprod : ‖pderiv c d (fun q => d2 F (q.1, ξ q)) p‖ * ‖pderiv (a' - c) (b' - d) w p‖ ≤
                  K * (1 + B) * M * Tot := by
                have h1 := mul_le_mul_of_nonneg_right hT' (norm_nonneg (pderiv (a' - c) (b' - d) w p))
                have h2 : K * M * (1 + Tot) * ‖pderiv (a' - c) (b' - d) w p‖ =
                    K * M * ‖pderiv (a' - c) (b' - d) w p‖ + K * M * Tot * ‖pderiv (a' - c) (b' - d) w p‖ := by ring
                have h3 : K * M * ‖pderiv (a' - c) (b' - d) w p‖ ≤ K * M * Tot :=
                  mul_le_mul_of_nonneg_left hv_le_Tot (by positivity)
                have h4 : K * M * Tot * ‖pderiv (a' - c) (b' - d) w p‖ ≤ K * M * Tot * B :=
                  mul_le_mul_of_nonneg_left hv_le_B (by positivity)
                linarith only [h1, h2, h3, h4, show K * M * Tot + K * M * Tot * B = K * (1 + B) * M * Tot by ring]
              exact (ContinuousLinearMap.le_opNorm _ _).trans hprod
        _ = (∑ c ∈ Finset.range (a' + 1), ∑ d ∈ Finset.range (b' + 1),
              ((a'.choose c * b'.choose d : ℕ) : ℝ)) * (K * (1 + B) * M * Tot) := by
            simp only [← Finset.sum_mul]
        _ ≤ (4 : ℝ) ^ n * (K * (1 + B) * M * Tot) := mul_le_mul_of_nonneg_right hchoose_sum (by positivity)
        _ = ((4 : ℝ) ^ n * K * (1 + B)) * M * Tot := by ring
    have hFξ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q => F (q.1, ξ q)) :=
      hF.comp (contDiff_fst.prod hξ)
    cases b with
    | succ b' =>
      have hab' : a + b' = n := by omega
      have heq : pderiv a (b' + 1) (fun q => F (q.1, ξ q)) p =
          pderiv a b' (fun q => d2 F (q.1, ξ q) (ds ξ q)) p := by
        rw [← pderiv_ds hFξ a b']
        rw [show ds (fun q => F (q.1, ξ q)) = fun q => d2 F (q.1, ξ q) (ds ξ q) from
          funext fun q => ds_comp_xi hF hξ q]
      rw [heq]
      have hle_C : (4 : ℝ) ^ n * K * (1 + B) ≤ Cnew := by simp only [Cnew]; linarith only [hC0_nn]
      exact (hleib_zero a b' (ds ξ) hab' (Or.inr rfl)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle_C hMnn) hTot_nn)
    | zero =>
      cases a with
      | zero => omega
      | succ a' =>
        have hab' : a' + 0 = n := by omega
        have heq : pderiv (a' + 1) 0 (fun q => F (q.1, ξ q)) p =
            pderiv a' 0 (fun q => d1 F (q.1, ξ q)) p +
            pderiv a' 0 (fun q => d2 F (q.1, ξ q) (dt ξ q)) p := by
          rw [← pderiv_dt hFξ a' 0]
          have hd1ξ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q => d1 F (q.1, ξ q)) :=
            (contDiff_d1 hF).comp (contDiff_fst.prod hξ)
          have hd2ξ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q => d2 F (q.1, ξ q) (dt ξ q)) :=
            ((contDiff_d2 hF).comp (contDiff_fst.prod hξ)).clm_apply (contDiff_dt hξ)
          rw [show dt (fun q => F (q.1, ξ q)) = fun q => d1 F (q.1, ξ q) + d2 F (q.1, ξ q) (dt ξ q) from
            funext fun q => dt_comp_xi hF hξ q, pderiv_add hd1ξ hd2ξ]
        rw [heq]
        have hM_d1 : ∀ j ≤ n + 1, ∀ t v, ‖v‖ < r₀ → ‖iteratedFDeriv ℝ j (d1 F) (t, v)‖ ≤ M := fun j hj t v hv =>
          (norm_iteratedFDeriv_d1_le hF j (t, v)).trans (hM (j + 1) (by omega) t v hv)
        have hd1 := hC0 W (d1 F) (contDiff_d1 hF) (d1_zero_of_zero hF h0) M hMnn hM_d1
          ξ hξ p hsmall hLinf a' 0 hab'
        have hsub : ∑ j ∈ Finset.range (n + 1), derivSum ξ j p ≤ Tot :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ _))
            (fun j _ _ => derivSum_nonneg ξ j p)
        have hd1' : ‖pderiv a' 0 (fun q => d1 F (q.1, ξ q)) p‖ ≤ C0 * M * Tot :=
          hd1.trans (mul_le_mul_of_nonneg_left hsub (by positivity))
        have h2 := hleib_zero a' 0 (dt ξ) hab' (Or.inl rfl)
        exact (norm_add_le _ _).trans (by simp only [Cnew]; nlinarith only [hd1', h2, hMnn, hTot_nn])

end CompositionBounds

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckCylReg
