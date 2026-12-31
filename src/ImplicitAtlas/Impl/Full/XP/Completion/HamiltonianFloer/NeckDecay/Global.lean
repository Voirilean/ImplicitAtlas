import ImplicitAtlas.Specs.Full.AN.NeckDecay
import ImplicitAtlas.Impl.Full.AN.NeckDecay.Basic

/-!
# Global Bounded Pseudo-Holomorphic Necks (`∀ n, AN.NeckDecayStatement n`)

For `ε = 1/4` and any `J` with `ACStructureNear n J (1/4)`, every globally bounded `J`-holomorphic
cylinder `u : ℝ × ℝ → NeckTarget n` satisfying `IsHolomorphicNeck n J u` is constant, hence every
derivative `iteratedFDeriv ℝ (k + 1) u` vanishes identically.

Proof: define the action `A(s) = (1/2) ∫_0^1 ⟨J_std u(s, t), u_t(s, t)⟩_E dt`.
1. By symmetry of mixed partials and `1`-periodicity in `t`,
   `A'(s) = ∫_0^1 ⟨J_std u_s(s, t), u_t(s, t)⟩_E dt ≥ (1/2) ∫_0^1 ‖u_s(s, t)‖_E^2 dt ≥ 0`.
2. Since `‖u(s, t)‖ < 1` and `‖u_t‖ ≤ (5/4) ‖u_s‖`, Cauchy–Schwarz yields `A(s)^2 ≤ 4 A'(s)`.
3. Any everywhere differentiable `A : ℝ → ℝ` with `A'(s) ≥ (1/4) A(s)^2` on all of `ℝ` must satisfy
   `A ≡ 0` (otherwise `-1 / A(s)` grows at rate `≥ 1/4` and blows up in finite time).
4. Hence `A' ≡ 0`, so `u_s ≡ 0`, `u_t = J(u) u_s ≡ 0`, `fderiv ℝ u ≡ 0`, and `u` is constant.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckDecay.Global

open MeasureTheory Filter Topology
open ImplicitAtlas.Full
open scoped RealInnerProductSpace

/-! ### Euclidean inner product on `NeckTarget n` -/

private noncomputable def eInner {n : ℕ} (x y : AN.NeckTarget n) : ℝ :=
  @inner ℝ _ _ x.1 y.1 + @inner ℝ _ _ x.2 y.2

private noncomputable def eNormSq {n : ℕ} (x : AN.NeckTarget n) : ℝ :=
  ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2

private lemma eNormSq_nonneg {n : ℕ} (x : AN.NeckTarget n) : 0 ≤ eNormSq x :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

private lemma norm_sq_le_eNormSq {n : ℕ} (x : AN.NeckTarget n) : ‖x‖ ^ 2 ≤ eNormSq x := by
  rw [Prod.norm_def, eNormSq]
  rcases max_cases ‖x.1‖ ‖x.2‖ with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]; linarith [sq_nonneg ‖x.2‖]
  · rw [h]; linarith [sq_nonneg ‖x.1‖]

private lemma eNormSq_le_two_norm_sq {n : ℕ} (x : AN.NeckTarget n) : eNormSq x ≤ 2 * ‖x‖ ^ 2 := by
  rw [Prod.norm_def, eNormSq]
  have h1 : ‖x.1‖ ^ 2 ≤ (max ‖x.1‖ ‖x.2‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) 2
  have h2 : ‖x.2‖ ^ 2 ≤ (max ‖x.1‖ ‖x.2‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) 2
  linarith only [h1, h2]

private lemma eInner_add_right {n : ℕ} (x y z : AN.NeckTarget n) :
    eInner x (y + z) = eInner x y + eInner x z := by
  simp only [eInner, Prod.fst_add, Prod.snd_add, inner_add_right]
  ring

private lemma eInner_Jstd_self {n : ℕ} (x : AN.NeckTarget n) :
    eInner (AN.Jstd n x) (AN.Jstd n x) = eNormSq x := by
  simp only [eInner, eNormSq, AN.Jstd_apply, inner_neg_left, inner_neg_right, neg_neg,
    real_inner_self_eq_norm_sq]
  ring

private lemma eNormSq_Jstd {n : ℕ} (x : AN.NeckTarget n) :
    eNormSq (AN.Jstd n x) = eNormSq x := by
  rw [← eInner_Jstd_self]
  simp only [eInner, eNormSq, AN.Jstd_apply, inner_neg_left, inner_neg_right, neg_neg,
    real_inner_self_eq_norm_sq]

private lemma eInner_Jstd_skew {n : ℕ} (x y : AN.NeckTarget n) :
    eInner (AN.Jstd n x) y = -eInner x (AN.Jstd n y) := by
  simp only [eInner, AN.Jstd_apply, inner_neg_left, inner_neg_right]
  ring

private lemma eInner_sq_le {n : ℕ} (x y : AN.NeckTarget n) :
    (eInner x y) ^ 2 ≤ eNormSq x * eNormSq y := by
  have h1 : |@inner ℝ _ _ x.1 y.1| ≤ ‖x.1‖ * ‖y.1‖ := abs_real_inner_le_norm x.1 y.1
  have h2 : |@inner ℝ _ _ x.2 y.2| ≤ ‖x.2‖ * ‖y.2‖ := abs_real_inner_le_norm x.2 y.2
  have habs : |eInner x y| ≤ ‖x.1‖ * ‖y.1‖ + ‖x.2‖ * ‖y.2‖ := by
    calc |eInner x y| ≤ |@inner ℝ _ _ x.1 y.1| + |@inner ℝ _ _ x.2 y.2| := abs_add_le _ _
      _ ≤ ‖x.1‖ * ‖y.1‖ + ‖x.2‖ * ‖y.2‖ := add_le_add h1 h2
  have hsq : (eInner x y) ^ 2 ≤ (‖x.1‖ * ‖y.1‖ + ‖x.2‖ * ‖y.2‖) ^ 2 := by
    rw [← sq_abs (eInner x y)]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hcs : (‖x.1‖ * ‖y.1‖ + ‖x.2‖ * ‖y.2‖) ^ 2 ≤ eNormSq x * eNormSq y := by
    rw [eNormSq, eNormSq]
    nlinarith [sq_nonneg (‖x.1‖ * ‖y.2‖ - ‖x.2‖ * ‖y.1‖)]
  exact hsq.trans hcs

private lemma abs_eInner_le {n : ℕ} (x y : AN.NeckTarget n) :
    |eInner x y| ≤ Real.sqrt (eNormSq x) * Real.sqrt (eNormSq y) := by
  rw [← Real.sqrt_mul (eNormSq_nonneg x), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (eInner_sq_le x y)

private lemma hasDerivAt_eInner {n : ℕ} {f g : ℝ → AN.NeckTarget n} {f' g' : AN.NeckTarget n}
    {t : ℝ} (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun x => eInner (f x) (g x)) (eInner f' (g t) + eInner (f t) g') t := by
  have hf1 : HasDerivAt (fun x => (f x).1) f'.1 t :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))).hasFDerivAt.comp_hasDerivAt t hf
  have hf2 : HasDerivAt (fun x => (f x).2) f'.2 t :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))).hasFDerivAt.comp_hasDerivAt t hf
  have hg1 : HasDerivAt (fun x => (g x).1) g'.1 t :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))).hasFDerivAt.comp_hasDerivAt t hg
  have hg2 : HasDerivAt (fun x => (g x).2) g'.2 t :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))).hasFDerivAt.comp_hasDerivAt t hg
  have h1 := (hf1.inner ℝ hg1).add (hf2.inner ℝ hg2)
  convert h1 using 1
  simp only [eInner, real_inner_comm]
  ring

/-! ### Riccati blowup lemma: `A' ≥ c A²` on all of `ℝ` forces `A ≡ 0` -/

private lemma riccati_global_zero {A : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hdiff : ∀ s : ℝ, DifferentiableAt ℝ A s)
    (hineq : ∀ s : ℝ, c * (A s) ^ 2 ≤ deriv A s) :
    ∀ s : ℝ, A s = 0 := by
  have hmono : Monotone A := by
    refine monotone_of_deriv_nonneg (fun s => hdiff s) (fun s => ?_)
    exact le_trans (mul_nonneg hc.le (sq_nonneg _)) (hineq s)
  intro s₀
  by_contra hne
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · set s₁ : ℝ := s₀ - (1 / (c * (-A s₀)) + 1) with hs₁_def
    have hs₁_lt : s₁ < s₀ := by
      have hpos1 : 0 < 1 / (c * (-A s₀)) := div_pos one_pos (mul_pos hc (by linarith only [hneg]))
      rw [hs₁_def]; linarith only [hpos1]
    have hA_neg : ∀ s ∈ Set.Icc s₁ s₀, A s < 0 := fun s hs =>
      lt_of_le_of_lt (hmono hs.2) hneg
    let g : ℝ → ℝ := fun s => -(A s)⁻¹ - c * s
    have hg_deriv : ∀ s ∈ Set.Icc s₁ s₀, HasDerivAt g (deriv A s / (A s) ^ 2 - c) s := by
      intro s hs
      have hne0 : A s ≠ 0 := (hA_neg s hs).ne
      have h1 : HasDerivAt (fun x => (A x)⁻¹) (-(deriv A s) / (A s) ^ 2) s :=
        (hdiff s).hasDerivAt.inv hne0
      have h2 : HasDerivAt (fun x => -(A x)⁻¹) (deriv A s / (A s) ^ 2) s := by
        simpa [neg_div] using h1.neg
      have h3 : HasDerivAt (fun x => c * x) c s := by
        simpa using (hasDerivAt_id s).const_mul c
      exact h2.sub h3
    have hg_mono : MonotoneOn g (Set.Icc s₁ s₀) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc s₁ s₀) ?_ ?_ ?_
      · exact fun s hs => (hg_deriv s hs).continuousAt.continuousWithinAt
      · exact fun s hs => (hg_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt
      · intro s hs
        have hmem := interior_subset hs
        rw [(hg_deriv s hmem).deriv]
        have hsq : 0 < (A s) ^ 2 := sq_pos_of_ne_zero (hA_neg s hmem).ne
        rw [sub_nonneg, le_div_iff₀ hsq]
        exact hineq s
    have hgle : g s₁ ≤ g s₀ := hg_mono (Set.left_mem_Icc.mpr hs₁_lt.le)
      (Set.right_mem_Icc.mpr hs₁_lt.le) hs₁_lt.le
    have hAs₁_neg : A s₁ < 0 := hA_neg s₁ (Set.left_mem_Icc.mpr hs₁_lt.le)
    have hinv₁_pos : 0 < -(A s₁)⁻¹ := neg_pos.mpr (inv_neg''.mpr hAs₁_neg)
    have hinv₀_eq : -(A s₀)⁻¹ = 1 / (-A s₀) := by
      rw [one_div, ← inv_neg]
    have hcs : c * (s₀ - s₁) = 1 / (-A s₀) + c := by
      rw [hs₁_def]
      have hne_c : c ≠ 0 := hc.ne'
      have hne_A : A s₀ ≠ 0 := hneg.ne
      field_simp [hne_c, hne_A]
      ring
    have hcontra : -(A s₁)⁻¹ + c * (s₀ - s₁) ≤ -(A s₀)⁻¹ := by
      dsimp only [g] at hgle
      linarith only [hgle]
    linarith only [hcontra, hinv₁_pos, hinv₀_eq, hcs, hc]
  · set s₁ : ℝ := s₀ + (1 / (c * A s₀) + 1) with hs₁_def
    have hs₀_lt : s₀ < s₁ := by
      have hpos1 : 0 < 1 / (c * A s₀) := div_pos one_pos (mul_pos hc hpos)
      rw [hs₁_def]; linarith only [hpos1]
    have hA_pos : ∀ s ∈ Set.Icc s₀ s₁, 0 < A s := fun s hs =>
      lt_of_lt_of_le hpos (hmono hs.1)
    let g : ℝ → ℝ := fun s => -(A s)⁻¹ - c * s
    have hg_deriv : ∀ s ∈ Set.Icc s₀ s₁, HasDerivAt g (deriv A s / (A s) ^ 2 - c) s := by
      intro s hs
      have hne0 : A s ≠ 0 := (hA_pos s hs).ne'
      have h1 : HasDerivAt (fun x => (A x)⁻¹) (-(deriv A s) / (A s) ^ 2) s :=
        (hdiff s).hasDerivAt.inv hne0
      have h2 : HasDerivAt (fun x => -(A x)⁻¹) (deriv A s / (A s) ^ 2) s := by
        simpa [neg_div] using h1.neg
      have h3 : HasDerivAt (fun x => c * x) c s := by
        simpa using (hasDerivAt_id s).const_mul c
      exact h2.sub h3
    have hg_mono : MonotoneOn g (Set.Icc s₀ s₁) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc s₀ s₁) ?_ ?_ ?_
      · exact fun s hs => (hg_deriv s hs).continuousAt.continuousWithinAt
      · exact fun s hs => (hg_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt
      · intro s hs
        have hmem := interior_subset hs
        rw [(hg_deriv s hmem).deriv]
        have hsq : 0 < (A s) ^ 2 := sq_pos_of_ne_zero (hA_pos s hmem).ne'
        rw [sub_nonneg, le_div_iff₀ hsq]
        exact hineq s
    have hgle : g s₀ ≤ g s₁ := hg_mono (Set.left_mem_Icc.mpr hs₀_lt.le)
      (Set.right_mem_Icc.mpr hs₀_lt.le) hs₀_lt.le
    have hAs₁_pos : 0 < A s₁ := hA_pos s₁ (Set.right_mem_Icc.mpr hs₀_lt.le)
    have hinv₁_pos : 0 < (A s₁)⁻¹ := inv_pos.mpr hAs₁_pos
    have hinv₀_eq : (A s₀)⁻¹ = 1 / A s₀ := (one_div (A s₀)).symm
    have hcs : c * (s₁ - s₀) = 1 / A s₀ + c := by
      rw [hs₁_def]
      have hne_c : c ≠ 0 := hc.ne'
      have hne_A : A s₀ ≠ 0 := hpos.ne'
      field_simp [hne_c, hne_A]
      ring
    have hcontra : c * (s₁ - s₀) + (A s₁)⁻¹ ≤ (A s₀)⁻¹ := by
      dsimp only [g] at hgle
      linarith only [hgle]
    linarith only [hcontra, hinv₁_pos, hinv₀_eq, hcs, hc]

/-! ### Partial derivatives and differentiation under the integral sign -/

private lemma hasDerivAt_slice_s {n : ℕ} {u : ℝ × ℝ → AN.NeckTarget n} (hu : ContDiff ℝ ⊤ u)
    (s t : ℝ) : HasDerivAt (fun σ => u (σ, t)) (fderiv ℝ u (s, t) (1, 0)) s := by
  have h1 : HasFDerivAt u (fderiv ℝ u (s, t)) (s, t) :=
    (hu.differentiable le_top (s, t)).hasFDerivAt
  have h2 : HasDerivAt (fun σ : ℝ => (σ, t)) (1, 0) s :=
    (hasDerivAt_id s).prod (hasDerivAt_const s t)
  exact h1.comp_hasDerivAt s h2

private lemma hasDerivAt_slice_t {n : ℕ} {u : ℝ × ℝ → AN.NeckTarget n} (hu : ContDiff ℝ ⊤ u)
    (s t : ℝ) : HasDerivAt (fun τ => u (s, τ)) (fderiv ℝ u (s, t) (0, 1)) t := by
  have h1 : HasFDerivAt u (fderiv ℝ u (s, t)) (s, t) :=
    (hu.differentiable le_top (s, t)).hasFDerivAt
  have h2 : HasDerivAt (fun τ : ℝ => (s, τ)) (0, 1) t :=
    (hasDerivAt_const t s).prod (hasDerivAt_id t)
  exact h1.comp_hasDerivAt t h2

private lemma hasDerivAt_fderiv_dir_s {n : ℕ} {u : ℝ × ℝ → AN.NeckTarget n}
    (hu : ContDiff ℝ ⊤ u) (v : ℝ × ℝ) (s t : ℝ) :
    HasDerivAt (fun σ => fderiv ℝ u (σ, t) v)
      (fderiv ℝ (fderiv ℝ u) (s, t) (1, 0) v) s := by
  have hfd : ContDiff ℝ ⊤ (fderiv ℝ u) := hu.fderiv_right le_top
  have h1 : HasFDerivAt (fun p => fderiv ℝ u p v)
      ((ContinuousLinearMap.apply ℝ (AN.NeckTarget n) v).comp (fderiv ℝ (fderiv ℝ u) (s, t)))
      (s, t) :=
    ((ContinuousLinearMap.apply ℝ (AN.NeckTarget n) v).hasFDerivAt).comp (s, t)
      (hfd.differentiable le_top (s, t)).hasFDerivAt
  have h2 : HasDerivAt (fun σ : ℝ => (σ, t)) (1, 0) s :=
    (hasDerivAt_id s).prod (hasDerivAt_const s t)
  exact h1.comp_hasDerivAt s h2

private lemma hasDerivAt_fderiv_dir_t {n : ℕ} {u : ℝ × ℝ → AN.NeckTarget n}
    (hu : ContDiff ℝ ⊤ u) (v : ℝ × ℝ) (s t : ℝ) :
    HasDerivAt (fun τ => fderiv ℝ u (s, τ) v)
      (fderiv ℝ (fderiv ℝ u) (s, t) (0, 1) v) t := by
  have hfd : ContDiff ℝ ⊤ (fderiv ℝ u) := hu.fderiv_right le_top
  have h1 : HasFDerivAt (fun p => fderiv ℝ u p v)
      ((ContinuousLinearMap.apply ℝ (AN.NeckTarget n) v).comp (fderiv ℝ (fderiv ℝ u) (s, t)))
      (s, t) :=
    ((ContinuousLinearMap.apply ℝ (AN.NeckTarget n) v).hasFDerivAt).comp (s, t)
      (hfd.differentiable le_top (s, t)).hasFDerivAt
  have h2 : HasDerivAt (fun τ : ℝ => (s, τ)) (0, 1) t :=
    (hasDerivAt_const t s).prod (hasDerivAt_id t)
  exact h1.comp_hasDerivAt t h2

private lemma mixed_partial_symm {n : ℕ} {u : ℝ × ℝ → AN.NeckTarget n}
    (hu : ContDiff ℝ ⊤ u) (s t : ℝ) :
    fderiv ℝ (fderiv ℝ u) (s, t) (1, 0) (0, 1) =
    fderiv ℝ (fderiv ℝ u) (s, t) (0, 1) (1, 0) := by
  have h2 : ContDiffAt ℝ 2 u (s, t) := (hu.of_le le_top).contDiffAt
  exact h2.isSymmSndFDerivAt (by norm_num) (1, 0) (0, 1)

private lemma fderiv_periodic_t {n : ℕ} {u : ℝ × ℝ → AN.NeckTarget n}
    (hper : ∀ s t, u (s, t + 1) = u (s, t)) (s t : ℝ) :
    fderiv ℝ u (s, t + 1) = fderiv ℝ u (s, t) := by
  have heq : (fun p : ℝ × ℝ => u (p + (0, 1))) = u := by
    funext ⟨s', t'⟩
    simpa [Prod.mk_add_mk] using hper s' t'
  have h1 := fderiv_comp_add_right (𝕜 := ℝ) (f := u) (0, 1) (x := (s, t))
  rw [heq] at h1
  simpa [Prod.mk_add_mk] using h1.symm

private lemma action_deriv {n : ℕ} {u : ℝ × ℝ → AN.NeckTarget n}
    (hu : ContDiff ℝ ⊤ u) (hper : ∀ s t, u (s, t + 1) = u (s, t)) (s₀ : ℝ) :
    HasDerivAt
      (fun s => (1 / 2 : ℝ) * ∫ t in Set.Icc (0 : ℝ) 1,
        eInner (AN.Jstd n (u (s, t))) (fderiv ℝ u (s, t) (0, 1)))
      (∫ t in Set.Icc (0 : ℝ) 1,
        eInner (AN.Jstd n (fderiv ℝ u (s₀, t) (1, 0))) (fderiv ℝ u (s₀, t) (0, 1)))
      s₀ := by
  let F : ℝ → ℝ → ℝ := fun s t =>
    eInner (AN.Jstd n (u (s, t))) (fderiv ℝ u (s, t) (0, 1))
  let F' : ℝ → ℝ → ℝ := fun s t =>
    eInner (AN.Jstd n (fderiv ℝ u (s, t) (1, 0))) (fderiv ℝ u (s, t) (0, 1)) +
      eInner (AN.Jstd n (u (s, t))) (fderiv ℝ (fderiv ℝ u) (s, t) (1, 0) (0, 1))
  have hF_deriv : ∀ s t : ℝ, HasDerivAt (fun σ => F σ t) (F' s t) s := by
    intro s t
    have h1 : HasDerivAt (fun σ => AN.Jstd n (u (σ, t)))
        (AN.Jstd n (fderiv ℝ u (s, t) (1, 0))) s :=
      (AN.Jstd n).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_slice_s hu s t)
    have h2 : HasDerivAt (fun σ => fderiv ℝ u (σ, t) (0, 1))
        (fderiv ℝ (fderiv ℝ u) (s, t) (1, 0) (0, 1)) s :=
      hasDerivAt_fderiv_dir_s hu (0, 1) s t
    exact hasDerivAt_eInner h1 h2
  have hu_c : Continuous u := hu.continuous
  have hfd_c : Continuous (fderiv ℝ u) := (hu.fderiv_right (m := 0) le_top).continuous
  have hfd2_c : Continuous (fderiv ℝ (fderiv ℝ u)) :=
    ((hu.fderiv_right (m := ⊤) le_top).fderiv_right (m := 0) le_top).continuous
  have hF_cont : Continuous (Function.uncurry F) := by
    have h1 : Continuous fun p : ℝ × ℝ => AN.Jstd n (u p) := (AN.Jstd n).continuous.comp hu_c
    have h2 : Continuous fun p : ℝ × ℝ => fderiv ℝ u p (0, 1) :=
      (ContinuousLinearMap.apply ℝ (AN.NeckTarget n) (0, 1)).continuous.comp hfd_c
    exact ((continuous_fst.comp h1).inner (continuous_fst.comp h2)).add
      ((continuous_snd.comp h1).inner (continuous_snd.comp h2))
  have hF'_cont : Continuous (Function.uncurry F') := by
    have h_us : Continuous fun p : ℝ × ℝ => AN.Jstd n (fderiv ℝ u p (1, 0)) :=
      (AN.Jstd n).continuous.comp
        ((ContinuousLinearMap.apply ℝ (AN.NeckTarget n) (1, 0)).continuous.comp hfd_c)
    have h_ut : Continuous fun p : ℝ × ℝ => fderiv ℝ u p (0, 1) :=
      (ContinuousLinearMap.apply ℝ (AN.NeckTarget n) (0, 1)).continuous.comp hfd_c
    have h_Ju : Continuous fun p : ℝ × ℝ => AN.Jstd n (u p) := (AN.Jstd n).continuous.comp hu_c
    have h_ust : Continuous fun p : ℝ × ℝ => fderiv ℝ (fderiv ℝ u) p (1, 0) (0, 1) :=
      (ContinuousLinearMap.apply ℝ (AN.NeckTarget n) (0, 1)).continuous.comp
        ((ContinuousLinearMap.apply ℝ (ℝ × ℝ →L[ℝ] AN.NeckTarget n) (1, 0)).continuous.comp hfd2_c)
    have ht1 : Continuous fun p : ℝ × ℝ => eInner (AN.Jstd n (fderiv ℝ u p (1, 0))) (fderiv ℝ u p (0, 1)) :=
      ((continuous_fst.comp h_us).inner (continuous_fst.comp h_ut)).add
        ((continuous_snd.comp h_us).inner (continuous_snd.comp h_ut))
    have ht2 : Continuous fun p : ℝ × ℝ => eInner (AN.Jstd n (u p)) (fderiv ℝ (fderiv ℝ u) p (1, 0) (0, 1)) :=
      ((continuous_fst.comp h_Ju).inner (continuous_fst.comp h_ust)).add
        ((continuous_snd.comp h_Ju).inner (continuous_snd.comp h_ust))
    exact ht1.add ht2
  have hcomp : IsCompact (Set.Icc (s₀ - 1) (s₀ + 1) ×ˢ Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hF'_cont.continuousOn
  have h_int_deriv : HasDerivAt (fun s => ∫ t in Set.Icc (0 : ℝ) 1, F s t)
      (∫ t in Set.Icc (0 : ℝ) 1, F' s₀ t) s₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
      (bound := fun _ => M) (ε := (1 : ℝ)) zero_lt_one
      (Eventually.of_forall fun s =>
        (hF_cont.comp (continuous_const.prod_mk continuous_id)).aestronglyMeasurable)
      ((hF_cont.comp (continuous_const.prod_mk continuous_id)).continuousOn.integrableOn_Icc)
      ((hF'_cont.comp (continuous_const.prod_mk continuous_id)).aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Icc).mono fun t ht s hs => by
        have hs' : s ∈ Set.Icc (s₀ - 1) (s₀ + 1) := by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
          exact ⟨by linarith only [hs.1], by linarith only [hs.2]⟩
        exact hM (s, t) ⟨hs', ht⟩)
      (MeasureTheory.integrableOn_const.mpr (Or.inr measure_Icc_lt_top))
      (Eventually.of_forall fun t => fun s _ => hF_deriv s t)).2
  have h_half := h_int_deriv.const_mul (1 / 2 : ℝ)
  -- Show (1/2) * ∫ F' s₀ t = ∫ eInner (Jstd u_s) u_t using periodicity in t
  let G : ℝ → ℝ := fun t => eInner (AN.Jstd n (u (s₀, t))) (fderiv ℝ u (s₀, t) (1, 0))
  let G' : ℝ → ℝ := fun t =>
    eInner (AN.Jstd n (fderiv ℝ u (s₀, t) (0, 1))) (fderiv ℝ u (s₀, t) (1, 0)) +
      eInner (AN.Jstd n (u (s₀, t))) (fderiv ℝ (fderiv ℝ u) (s₀, t) (0, 1) (1, 0))
  have hG_deriv : ∀ t : ℝ, HasDerivAt G (G' t) t := by
    intro t
    have h1 : HasDerivAt (fun τ => AN.Jstd n (u (s₀, τ)))
        (AN.Jstd n (fderiv ℝ u (s₀, t) (0, 1))) t :=
      (AN.Jstd n).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_slice_t hu s₀ t)
    have h2 : HasDerivAt (fun τ => fderiv ℝ u (s₀, τ) (1, 0))
        (fderiv ℝ (fderiv ℝ u) (s₀, t) (0, 1) (1, 0)) t :=
      hasDerivAt_fderiv_dir_t hu (1, 0) s₀ t
    exact hasDerivAt_eInner h1 h2
  have hG'_cont : Continuous G' := by
    have h1 : Continuous fun t => AN.Jstd n (fderiv ℝ u (s₀, t) (0, 1)) :=
      (AN.Jstd n).continuous.comp
        ((ContinuousLinearMap.apply ℝ (AN.NeckTarget n) (0, 1)).continuous.comp
          (hfd_c.comp (continuous_const.prod_mk continuous_id)))
    have h2 : Continuous fun t => fderiv ℝ u (s₀, t) (1, 0) :=
      (ContinuousLinearMap.apply ℝ (AN.NeckTarget n) (1, 0)).continuous.comp
        (hfd_c.comp (continuous_const.prod_mk continuous_id))
    have h3 : Continuous fun t => AN.Jstd n (u (s₀, t)) :=
      (AN.Jstd n).continuous.comp (hu_c.comp (continuous_const.prod_mk continuous_id))
    have h4 : Continuous fun t => fderiv ℝ (fderiv ℝ u) (s₀, t) (0, 1) (1, 0) :=
      (ContinuousLinearMap.apply ℝ (AN.NeckTarget n) (1, 0)).continuous.comp
        ((ContinuousLinearMap.apply ℝ (ℝ × ℝ →L[ℝ] AN.NeckTarget n) (0, 1)).continuous.comp
          (hfd2_c.comp (continuous_const.prod_mk continuous_id)))
    have ht1 : Continuous fun t => eInner (AN.Jstd n (fderiv ℝ u (s₀, t) (0, 1))) (fderiv ℝ u (s₀, t) (1, 0)) :=
      ((continuous_fst.comp h1).inner (continuous_fst.comp h2)).add
        ((continuous_snd.comp h1).inner (continuous_snd.comp h2))
    have ht2 : Continuous fun t => eInner (AN.Jstd n (u (s₀, t))) (fderiv ℝ (fderiv ℝ u) (s₀, t) (0, 1) (1, 0)) :=
      ((continuous_fst.comp h3).inner (continuous_fst.comp h4)).add
        ((continuous_snd.comp h3).inner (continuous_snd.comp h4))
    exact ht1.add ht2
  have hG_int_zero : (∫ t in Set.Icc (0 : ℝ) 1, G' t) = 0 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hG_deriv t)
      (hG'_cont.intervalIntegrable 0 1)]
    have hG1 : G 1 = G 0 := by
      simp only [G]
      have hu1 : u (s₀, 1) = u (s₀, 0) := by simpa using hper s₀ 0
      have hfd1 : fderiv ℝ u (s₀, 1) = fderiv ℝ u (s₀, 0) := by
        simpa using fderiv_periodic_t hper s₀ 0
      rw [hu1, hfd1]
    linarith only [hG1]
  have hdiff_eq : ∀ t : ℝ, F' s₀ t - G' t =
      2 * eInner (AN.Jstd n (fderiv ℝ u (s₀, t) (1, 0))) (fderiv ℝ u (s₀, t) (0, 1)) := by
    intro t
    simp only [F', G']
    rw [mixed_partial_symm hu s₀ t]
    have hskew : eInner (AN.Jstd n (fderiv ℝ u (s₀, t) (0, 1))) (fderiv ℝ u (s₀, t) (1, 0)) =
        -eInner (AN.Jstd n (fderiv ℝ u (s₀, t) (1, 0))) (fderiv ℝ u (s₀, t) (0, 1)) := by
      rw [eInner_Jstd_skew]
      simp only [eInner, real_inner_comm]
    linarith only [hskew]
  have hval : (1 / 2 : ℝ) * (∫ t in Set.Icc (0 : ℝ) 1, F' s₀ t) =
      ∫ t in Set.Icc (0 : ℝ) 1,
        eInner (AN.Jstd n (fderiv ℝ u (s₀, t) (1, 0))) (fderiv ℝ u (s₀, t) (0, 1)) := by
    have hsub : (∫ t in Set.Icc (0 : ℝ) 1, (F' s₀ t - G' t)) =
        (∫ t in Set.Icc (0 : ℝ) 1, F' s₀ t) - (∫ t in Set.Icc (0 : ℝ) 1, G' t) :=
      MeasureTheory.integral_sub
        ((hF'_cont.comp (continuous_const.prod_mk continuous_id)).continuousOn.integrableOn_Icc)
        (hG'_cont.continuousOn.integrableOn_Icc)
    have h2 : (∫ t in Set.Icc (0 : ℝ) 1, (F' s₀ t - G' t)) =
        2 * ∫ t in Set.Icc (0 : ℝ) 1,
          eInner (AN.Jstd n (fderiv ℝ u (s₀, t) (1, 0))) (fderiv ℝ u (s₀, t) (0, 1)) := by
      rw [← integral_mul_left]
      exact MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun t _ => hdiff_eq t
    linarith only [hsub, h2, hG_int_zero]
  rw [hval] at h_half
  exact h_half

/-! ### Main theorem: globally bounded `J`-holomorphic necks are constant -/

private lemma holomorphic_neck_const {n : ℕ}
    {J : AN.NeckTarget n → (AN.NeckTarget n →L[ℝ] AN.NeckTarget n)}
    (hJ : AN.ACStructureNear n J (1 / 4))
    {u : ℝ × ℝ → AN.NeckTarget n} (hu : AN.IsHolomorphicNeck n J u) :
    ∀ p : ℝ × ℝ, fderiv ℝ u p = 0 := by
  rcases hu with ⟨hu_cd, hu_per, hu_ball, hu_cr⟩
  let A : ℝ → ℝ := fun s =>
    (1 / 2 : ℝ) * ∫ t in Set.Icc (0 : ℝ) 1,
      eInner (AN.Jstd n (u (s, t))) (fderiv ℝ u (s, t) (0, 1))
  have hA_deriv : ∀ s, HasDerivAt A
      (∫ t in Set.Icc (0 : ℝ) 1,
        eInner (AN.Jstd n (fderiv ℝ u (s, t) (1, 0))) (fderiv ℝ u (s, t) (0, 1))) s :=
    fun s => action_deriv hu_cd hu_per s
  -- Pointwise bounds on energy density and u_t
  have hpt_coerc : ∀ s t : ℝ,
      (1 / 2 : ℝ) * eNormSq (fderiv ℝ u (s, t) (1, 0)) ≤
        eInner (AN.Jstd n (fderiv ℝ u (s, t) (1, 0))) (fderiv ℝ u (s, t) (0, 1)) := by
    intro s t
    set us := fderiv ℝ u (s, t) (1, 0)
    have hcr := hu_cr s t
    rw [hcr]
    have hsplit : J (u (s, t)) us = AN.Jstd n us + (J (u (s, t)) - AN.Jstd n) us := by
      simp [sub_add_cancel]
    rw [hsplit, eInner_add_right, eInner_Jstd_self]
    have hJdiff : ‖J (u (s, t)) - AN.Jstd n‖ ≤ 1 / 4 := (hJ.2.2 (u (s, t)) (hu_ball s t)).1
    have herr_norm : ‖(J (u (s, t)) - AN.Jstd n) us‖ ≤ (1 / 4) * ‖us‖ :=
      ((J (u (s, t)) - AN.Jstd n).le_opNorm us).trans
        (mul_le_mul_of_nonneg_right hJdiff (norm_nonneg us))
    have herr_e : eNormSq ((J (u (s, t)) - AN.Jstd n) us) ≤ (1 / 8) * eNormSq us := by
      have h1 := eNormSq_le_two_norm_sq ((J (u (s, t)) - AN.Jstd n) us)
      have h2 : ‖(J (u (s, t)) - AN.Jstd n) us‖ ^ 2 ≤ ((1 / 4) * ‖us‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) herr_norm 2
      have h3 := norm_sq_le_eNormSq us
      nlinarith only [h1, h2, h3]
    have habs : |eInner (AN.Jstd n us) ((J (u (s, t)) - AN.Jstd n) us)| ≤ (1 / 2) * eNormSq us := by
      have hcs := eInner_sq_le (AN.Jstd n us) ((J (u (s, t)) - AN.Jstd n) us)
      rw [eNormSq_Jstd] at hcs
      have hsq : (eInner (AN.Jstd n us) ((J (u (s, t)) - AN.Jstd n) us)) ^ 2 ≤
          ((1 / 2) * eNormSq us) ^ 2 := by
        nlinarith only [hcs, herr_e, eNormSq_nonneg us]
      have hnn : 0 ≤ (1 / 2 : ℝ) * eNormSq us := mul_nonneg (by norm_num) (eNormSq_nonneg us)
      nlinarith only [hsq, sq_abs (eInner (AN.Jstd n us) ((J (u (s, t)) - AN.Jstd n) us)), hnn,
        abs_nonneg (eInner (AN.Jstd n us) ((J (u (s, t)) - AN.Jstd n) us))]
    linarith only [(abs_le.mp habs).1]
  have hpt_ut : ∀ s t : ℝ,
      eNormSq (fderiv ℝ u (s, t) (0, 1)) ≤ 4 * eNormSq (fderiv ℝ u (s, t) (1, 0)) := by
    intro s t
    set us := fderiv ℝ u (s, t) (1, 0)
    rw [hu_cr s t]
    have hJdiff : ‖J (u (s, t)) - AN.Jstd n‖ ≤ 1 / 4 := (hJ.2.2 (u (s, t)) (hu_ball s t)).1
    have hnorm_ut : ‖J (u (s, t)) us‖ ≤ (5 / 4) * ‖us‖ := by
      have htri : ‖J (u (s, t)) us‖ ≤ ‖AN.Jstd n us‖ + ‖(J (u (s, t)) - AN.Jstd n) us‖ := by
        have hsplit : J (u (s, t)) us = AN.Jstd n us + (J (u (s, t)) - AN.Jstd n) us := by
          simp [sub_add_cancel]
        rw [hsplit]
        exact norm_add_le _ _
      have h2 : ‖(J (u (s, t)) - AN.Jstd n) us‖ ≤ (1 / 4) * ‖us‖ :=
        ((J (u (s, t)) - AN.Jstd n).le_opNorm us).trans
          (mul_le_mul_of_nonneg_right hJdiff (norm_nonneg us))
      rw [AN.Jstd_norm] at htri
      linarith only [htri, h2]
    have h1 := eNormSq_le_two_norm_sq (J (u (s, t)) us)
    have h2 : ‖J (u (s, t)) us‖ ^ 2 ≤ ((5 / 4) * ‖us‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm_ut 2
    have h3 := norm_sq_le_eNormSq us
    nlinarith only [h1, h2, h3]
  -- Riccati inequality: (1/4) * A(s)^2 ≤ deriv A s
  have hric : ∀ s : ℝ, (1 / 4 : ℝ) * (A s) ^ 2 ≤ deriv A s := by
    intro s
    rw [(hA_deriv s).deriv]
    have hu_c : Continuous fun t => u (s, t) :=
      hu_cd.continuous.comp (continuous_const.prod_mk continuous_id)
    have hfd_c : Continuous fun t => fderiv ℝ u (s, t) :=
      (hu_cd.fderiv_right (m := 0) le_top).continuous.comp (continuous_const.prod_mk continuous_id)
    have h_us_c : Continuous fun t => fderiv ℝ u (s, t) (1, 0) :=
      (ContinuousLinearMap.apply ℝ (AN.NeckTarget n) (1, 0)).continuous.comp hfd_c
    have h_ut_c : Continuous fun t => fderiv ℝ u (s, t) (0, 1) :=
      (ContinuousLinearMap.apply ℝ (AN.NeckTarget n) (0, 1)).continuous.comp hfd_c
    have h_eInner_c : Continuous fun t =>
        eInner (AN.Jstd n (u (s, t))) (fderiv ℝ u (s, t) (0, 1)) := by
      have h1 : Continuous fun t => AN.Jstd n (u (s, t)) := (AN.Jstd n).continuous.comp hu_c
      exact ((continuous_fst.comp h1).inner (continuous_fst.comp h_ut_c)).add
        ((continuous_snd.comp h1).inner (continuous_snd.comp h_ut_c))
    have h_dens_c : Continuous fun t =>
        eInner (AN.Jstd n (fderiv ℝ u (s, t) (1, 0))) (fderiv ℝ u (s, t) (0, 1)) := by
      have h1 : Continuous fun t => AN.Jstd n (fderiv ℝ u (s, t) (1, 0)) :=
        (AN.Jstd n).continuous.comp h_us_c
      exact ((continuous_fst.comp h1).inner (continuous_fst.comp h_ut_c)).add
        ((continuous_snd.comp h1).inner (continuous_snd.comp h_ut_c))
    have h_eNorm_us_c : Continuous fun t => eNormSq (fderiv ℝ u (s, t) (1, 0)) :=
      (((continuous_fst.comp h_us_c).norm).pow 2).add (((continuous_snd.comp h_us_c).norm).pow 2)
    -- Pointwise: (1/2 * eInner (Jstd u) u_t)^2 ≤ 4 * eInner (Jstd u_s) u_t
    -- Even better: by Jensen/Cauchy-Schwarz on [0, 1], (∫ g)^2 ≤ ∫ g^2!
    have hpt_sq : ∀ t : ℝ,
        ((1 / 2 : ℝ) * eInner (AN.Jstd n (u (s, t))) (fderiv ℝ u (s, t) (0, 1))) ^ 2 ≤
          4 * eInner (AN.Jstd n (fderiv ℝ u (s, t) (1, 0))) (fderiv ℝ u (s, t) (0, 1)) := by
      intro t
      have hcs := eInner_sq_le (AN.Jstd n (u (s, t))) (fderiv ℝ u (s, t) (0, 1))
      rw [eNormSq_Jstd] at hcs
      have hu_lt : eNormSq (u (s, t)) ≤ 2 := by
        have h1 := eNormSq_le_two_norm_sq (u (s, t))
        have h2 : ‖u (s, t)‖ ^ 2 ≤ 1 := by
          have hb := hu_ball s t
          nlinarith only [hb, norm_nonneg (u (s, t))]
        linarith only [h1, h2]
      have hco := hpt_coerc s t
      have hut := hpt_ut s t
      have he_nn := eNormSq_nonneg (fderiv ℝ u (s, t) (0, 1))
      nlinarith only [hcs, hu_lt, hco, hut, he_nn]
    -- Apply (∫_0^1 φ)^2 ≤ ∫_0^1 φ^2 via 0 ≤ ∫ (φ - m)^2
    let φ : ℝ → ℝ := fun t => (1 / 2 : ℝ) * eInner (AN.Jstd n (u (s, t))) (fderiv ℝ u (s, t) (0, 1))
    have hφ_c : Continuous φ := continuous_const.mul h_eInner_c
    have hA_eq : A s = ∫ t in Set.Icc (0 : ℝ) 1, φ t := by
      simp only [A, φ, integral_mul_left]
    have h_jensen : (A s) ^ 2 ≤ ∫ t in Set.Icc (0 : ℝ) 1, (φ t) ^ 2 := by
      have hnn : 0 ≤ ∫ t in Set.Icc (0 : ℝ) 1, (φ t - A s) ^ 2 :=
        integral_nonneg fun _ => sq_nonneg _
      have hexp : (∫ t in Set.Icc (0 : ℝ) 1, (φ t - A s) ^ 2) =
          (∫ t in Set.Icc (0 : ℝ) 1, (φ t) ^ 2) - 2 * A s * (∫ t in Set.Icc (0 : ℝ) 1, φ t) +
            (A s) ^ 2 := by
        have h1 : ∀ t, (φ t - A s) ^ 2 = (φ t) ^ 2 - (2 * A s) * φ t + (A s) ^ 2 := fun t => by ring
        simp_rw [h1]
        have hi1 : IntegrableOn (fun t => (φ t) ^ 2) (Set.Icc (0 : ℝ) 1) :=
          (hφ_c.pow 2).continuousOn.integrableOn_Icc
        have hi2 : IntegrableOn (fun t => (2 * A s) * φ t) (Set.Icc (0 : ℝ) 1) :=
          (continuous_const.mul hφ_c).continuousOn.integrableOn_Icc
        have hi12 : IntegrableOn (fun t => (φ t) ^ 2 - (2 * A s) * φ t) (Set.Icc (0 : ℝ) 1) :=
          hi1.sub hi2
        have hi3 : IntegrableOn (fun _ : ℝ => (A s) ^ 2) (Set.Icc (0 : ℝ) 1) :=
          MeasureTheory.integrableOn_const.mpr (Or.inr measure_Icc_lt_top)
        have hadd := MeasureTheory.integral_add hi12 hi3
        have hsub := MeasureTheory.integral_sub hi1 hi2
        have hmul : (∫ t in Set.Icc (0 : ℝ) 1, (2 * A s) * φ t) =
            (2 * A s) * ∫ t in Set.Icc (0 : ℝ) 1, φ t := integral_mul_left _ _
        have hcst : (∫ _t in Set.Icc (0 : ℝ) 1, (A s) ^ 2) = (A s) ^ 2 := by
          rw [MeasureTheory.setIntegral_const, Real.volume_Icc,
            ENNReal.toReal_ofReal (by norm_num)]
          simp only [sub_zero, one_smul]
        change (∫ t in Set.Icc (0 : ℝ) 1, ((φ t) ^ 2 - (2 * A s) * φ t) + (A s) ^ 2) = _
        rw [hadd, hsub, hmul, hcst]
      rw [← hA_eq] at hexp
      nlinarith only [hnn, hexp]
    have h_int_mono : (∫ t in Set.Icc (0 : ℝ) 1, (φ t) ^ 2) ≤
        4 * ∫ t in Set.Icc (0 : ℝ) 1,
          eInner (AN.Jstd n (fderiv ℝ u (s, t) (1, 0))) (fderiv ℝ u (s, t) (0, 1)) := by
      rw [← integral_mul_left]
      exact MeasureTheory.setIntegral_mono_on
        ((hφ_c.pow 2).continuousOn.integrableOn_Icc)
        ((continuous_const.mul h_dens_c).continuousOn.integrableOn_Icc)
        measurableSet_Icc (fun t _ => hpt_sq t)
    linarith only [h_jensen, h_int_mono]
  have hA_zero : ∀ s, A s = 0 :=
    riccati_global_zero (by norm_num : (0 : ℝ) < 1 / 4) (fun s => (hA_deriv s).differentiableAt) hric
  -- Therefore deriv A s = 0 for all s, so eNormSq u_s = 0 everywhere
  have hus_zero : ∀ s t : ℝ, fderiv ℝ u (s, t) (1, 0) = 0 := by
    intro s t
    have hderiv0 : (∫ τ in Set.Icc (0 : ℝ) 1,
        eInner (AN.Jstd n (fderiv ℝ u (s, τ) (1, 0))) (fderiv ℝ u (s, τ) (0, 1))) = 0 := by
      have h1 : deriv A s = 0 := by
        have hAe : A = fun _ => (0 : ℝ) := funext hA_zero
        rw [hAe, deriv_const]
      rw [← (hA_deriv s).deriv, h1]
    have hfd_c : Continuous fun τ => fderiv ℝ u (s, τ) :=
      (hu_cd.fderiv_right (m := 0) le_top).continuous.comp (continuous_const.prod_mk continuous_id)
    have h_us_c : Continuous fun τ => fderiv ℝ u (s, τ) (1, 0) :=
      (ContinuousLinearMap.apply ℝ (AN.NeckTarget n) (1, 0)).continuous.comp hfd_c
    have h_ut_c : Continuous fun τ => fderiv ℝ u (s, τ) (0, 1) :=
      (ContinuousLinearMap.apply ℝ (AN.NeckTarget n) (0, 1)).continuous.comp hfd_c
    have h_dens_c : Continuous fun τ =>
        eInner (AN.Jstd n (fderiv ℝ u (s, τ) (1, 0))) (fderiv ℝ u (s, τ) (0, 1)) := by
      have h1 : Continuous fun τ => AN.Jstd n (fderiv ℝ u (s, τ) (1, 0)) :=
        (AN.Jstd n).continuous.comp h_us_c
      exact ((continuous_fst.comp h1).inner (continuous_fst.comp h_ut_c)).add
        ((continuous_snd.comp h1).inner (continuous_snd.comp h_ut_c))
    have h_eNorm_c : Continuous fun τ => eNormSq (fderiv ℝ u (s, τ) (1, 0)) :=
      (((continuous_fst.comp h_us_c).norm).pow 2).add (((continuous_snd.comp h_us_c).norm).pow 2)
    have h_int_us0 : (∫ τ in Set.Icc (0 : ℝ) 1, eNormSq (fderiv ℝ u (s, τ) (1, 0))) = 0 := by
      have hge : 0 ≤ ∫ τ in Set.Icc (0 : ℝ) 1, eNormSq (fderiv ℝ u (s, τ) (1, 0)) :=
        integral_nonneg fun _ => eNormSq_nonneg _
      have hle : (1 / 2 : ℝ) * (∫ τ in Set.Icc (0 : ℝ) 1, eNormSq (fderiv ℝ u (s, τ) (1, 0))) ≤ 0 := by
        rw [← integral_mul_left]
        calc (∫ τ in Set.Icc (0 : ℝ) 1, (1 / 2 : ℝ) * eNormSq (fderiv ℝ u (s, τ) (1, 0)))
            ≤ ∫ τ in Set.Icc (0 : ℝ) 1,
                eInner (AN.Jstd n (fderiv ℝ u (s, τ) (1, 0))) (fderiv ℝ u (s, τ) (0, 1)) :=
              MeasureTheory.setIntegral_mono_on
                ((continuous_const.mul h_eNorm_c).continuousOn.integrableOn_Icc)
                (h_dens_c.continuousOn.integrableOn_Icc)
                measurableSet_Icc (fun τ _ => hpt_coerc s τ)
          _ = 0 := hderiv0
      linarith only [hge, hle]
    -- Reduce arbitrary t to t' ∈ [0, 1) by 1-periodicity
    have hper_eNorm : Function.Periodic (fun τ => eNormSq (fderiv ℝ u (s, τ) (1, 0))) 1 := fun τ => by
      dsimp only
      rw [fderiv_periodic_t hu_per s τ]
    obtain ⟨t', ht', hteq⟩ := hper_eNorm.exists_mem_Ico₀ one_pos t
    have hzero_on_Icc : ∀ τ ∈ Set.Icc (0 : ℝ) 1, eNormSq (fderiv ℝ u (s, τ) (1, 0)) = 0 := by
      intro τ hτ
      by_contra hne
      have hpos : 0 < eNormSq (fderiv ℝ u (s, τ) (1, 0)) :=
        lt_of_le_of_ne (eNormSq_nonneg _) (Ne.symm hne)
      obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.mp h_eNorm_c τ (eNormSq (fderiv ℝ u (s, τ) (1, 0)) / 2)
        (half_pos hpos)
      set ε_i : ℝ := min (δ / 2) (1 / 2)
      have hε_pos : 0 < ε_i := lt_min (half_pos hδ) (by norm_num)
      -- Pick a subinterval [a, b] ⊆ [0, 1] of length ε_i inside ball(τ, δ)
      set a : ℝ := if τ ≤ 1 / 2 then τ else τ - ε_i
      set b : ℝ := if τ ≤ 1 / 2 then τ + ε_i else τ
      have hab : a < b := by
        dsimp only [a, b]; split_ifs <;> linarith only [hε_pos]
      have hsub : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1 := by
        intro x hx
        dsimp only [a, b] at hx
        split_ifs at hx with hle
        · exact ⟨by linarith only [hx.1, hτ.1], by linarith only [hx.2, hle, min_le_right (δ / 2) (1 / 2)]⟩
        · exact ⟨by linarith only [hx.1, hle, min_le_right (δ / 2) (1 / 2)], by linarith only [hx.2, hτ.2]⟩
      have hge_half : ∀ x ∈ Set.Icc a b,
          eNormSq (fderiv ℝ u (s, τ) (1, 0)) / 2 ≤ eNormSq (fderiv ℝ u (s, x) (1, 0)) := by
        intro x hx
        have hdist : dist x τ < δ := by
          rw [Real.dist_eq, abs_lt]
          dsimp only [a, b] at hx
          split_ifs at hx with hle
          · exact ⟨by linarith only [hx.1, hδ], by linarith only [hx.2, min_le_left (δ / 2) (1 / 2), hδ]⟩
          · exact ⟨by linarith only [hx.1, min_le_left (δ / 2) (1 / 2), hδ], by linarith only [hx.2, hδ]⟩
        have hb := hball x hdist
        rw [Real.dist_eq, abs_lt] at hb
        linarith only [hb.1]
      have hmono1 : (∫ x in Set.Icc a b, eNormSq (fderiv ℝ u (s, x) (1, 0))) ≤
          ∫ x in Set.Icc (0 : ℝ) 1, eNormSq (fderiv ℝ u (s, x) (1, 0)) :=
        MeasureTheory.setIntegral_mono_set (h_eNorm_c.continuousOn.integrableOn_Icc)
          (Eventually.of_forall fun _ => eNormSq_nonneg _) (Eventually.of_forall hsub)
      have hmono2 : (b - a) * (eNormSq (fderiv ℝ u (s, τ) (1, 0)) / 2) ≤
          ∫ x in Set.Icc a b, eNormSq (fderiv ℝ u (s, x) (1, 0)) := by
        have hc : (∫ _x in Set.Icc a b, (eNormSq (fderiv ℝ u (s, τ) (1, 0)) / 2)) =
            (b - a) * (eNormSq (fderiv ℝ u (s, τ) (1, 0)) / 2) := by
          rw [MeasureTheory.setIntegral_const, Real.volume_Icc,
            ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le), smul_eq_mul]
        rw [← hc]
        exact MeasureTheory.setIntegral_mono_on
          (MeasureTheory.integrableOn_const.mpr (Or.inr measure_Icc_lt_top))
          (h_eNorm_c.continuousOn.integrableOn_Icc) measurableSet_Icc hge_half
      have hpos_prod : 0 < (b - a) * (eNormSq (fderiv ℝ u (s, τ) (1, 0)) / 2) :=
        mul_pos (sub_pos.mpr hab) (half_pos hpos)
      linarith only [hpos_prod, hmono2, hmono1, h_int_us0]
    have hzero_t : eNormSq (fderiv ℝ u (s, t) (1, 0)) = 0 := by
      rw [hteq]
      exact hzero_on_Icc t' ⟨ht'.1, ht'.2.le⟩
    have hnorm0 : ‖fderiv ℝ u (s, t) (1, 0)‖ ^ 2 ≤ 0 := by
      linarith only [norm_sq_le_eNormSq (fderiv ℝ u (s, t) (1, 0)), hzero_t]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm0 (sq_nonneg _)))
  intro ⟨s, t⟩
  apply ContinuousLinearMap.ext
  rintro ⟨a, b⟩
  have hv : (a, b) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hv, map_add, ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul,
    hus_zero s t, hu_cr s t, hus_zero s t]
  simp only [map_zero, smul_zero, add_zero, ContinuousLinearMap.zero_apply]

theorem proved : ∀ n : ℕ, AN.NeckDecayStatement n := by
  intro n μ _
  refine ⟨1 / 4, by norm_num, fun J hJ => ⟨fun _ => 0, fun R u hu _ k s t _ => ?_⟩⟩
  have hfd0 : ∀ p : ℝ × ℝ, fderiv ℝ u p = 0 := holomorphic_neck_const hJ hu
  have hconst : ∀ p : ℝ × ℝ, u p = u (0, 0) := fun p =>
    is_const_of_fderiv_eq_zero (hu.1.differentiable le_top) hfd0 p (0, 0)
  have hu_eq : u = fun _ => u (0, 0) := funext hconst
  rw [hu_eq, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]
  simp only [Pi.zero_apply, norm_zero, zero_mul, le_refl]

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckDecay.Global
