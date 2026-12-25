import Mathlib

/-!
# Gluing of half-trajectories near a hyperbolic zero

J. Weber, *The Morse–Witten complex via dynamical systems*, arXiv:math/0411465,
Theorem 3.9 (Steps 2–3), in the form of a Shilnikov boundary value problem for
`x' = (A₁ x₁, A₂ x₂) + g x` with `A₁` coercive, `A₂` negatively coercive and `g`
of small Lipschitz constant, between the disks `{x₂ = G₁ x₁}` and `{x₁ = G₂ x₂}`.

All estimates follow from one scalar comparison principle for `‖q‖` under the
one-sided inequality `⟪q, q'⟫ ≤ -μ ‖q‖² + f ‖q‖`; the half-line solutions are
limits of the finite ones.
-/

noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal RealInnerProductSpace

namespace ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Glue.Local

/-! ### A comparison principle -/

theorem norm_le_of_inner_le {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {q q' : ℝ → F} {B B' f : ℝ → ℝ} {a b μ : ℝ} (hμ : 0 < μ)
    (hq : ∀ t ∈ Icc a b, HasDerivWithinAt q (q' t) (Icc a b) t)
    (hinner : ∀ t ∈ Icc a b, ⟪q t, q' t⟫ ≤ -μ * ‖q t‖ ^ 2 + f t * ‖q t‖)
    (hB : ∀ t, HasDerivAt B (B' t) t) (hB0 : ∀ t ∈ Icc a b, 0 ≤ B t)
    (hBd : ∀ t ∈ Icc a b, -μ * B t + f t ≤ B' t) (ha : ‖q a‖ ≤ B a) :
    ∀ t ∈ Icc a b, ‖q t‖ ≤ B t := by
  intro t ht
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hmain : ‖q t‖ ^ 2 ≤ (B t + δ) ^ 2 := by
    refine image_le_of_deriv_right_lt_deriv_boundary (f := fun s => ‖q s‖ ^ 2)
      (f' := fun s => 2 * ⟪q s, q' s⟫) (B := fun s => (B s + δ) ^ 2)
      (B' := fun s => 2 * (B s + δ) * B' s) (a := a) (b := b)
      (fun s hs => (hq s hs).continuousWithinAt.norm.pow 2) (fun s hs => ?_) ?_ (fun s => ?_)
      (fun s hs heq => ?_) ht
    · exact ((hq s ⟨hs.1, hs.2.le⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hs)).norm_sq
    · exact pow_le_pow_left₀ (norm_nonneg _) (ha.trans (le_add_of_nonneg_right hδ.le)) 2
    · have h1 := ((hB s).add_const δ).pow 2
      simpa using h1
    · have hs' : s ∈ Icc a b := ⟨hs.1, hs.2.le⟩
      have hpos : 0 < B s + δ := add_pos_of_nonneg_of_pos (hB0 s hs') hδ
      change ‖q s‖ ^ 2 = (B s + δ) ^ 2 at heq
      have hqs : ‖q s‖ = B s + δ := by
        have h0 := congrArg Real.sqrt heq
        rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hpos.le] at h0
      have h1 := hinner s hs'
      have h2 := hBd s hs'
      rw [hqs] at h1
      change 2 * ⟪q s, q' s⟫ < 2 * (B s + δ) * B' s
      nlinarith [mul_pos hpos (mul_pos hμ hδ), mul_le_mul_of_nonneg_left h2 hpos.le]
  have h0 : 0 ≤ B t + δ := add_nonneg (hB0 t ht) hδ.le
  have h1 := Real.sqrt_le_sqrt hmain
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq h0] at h1

theorem hasDerivAt_expMul (c r a t : ℝ) :
    HasDerivAt (fun t => c * Real.exp (r * (t - a))) (c * r * Real.exp (r * (t - a))) t := by
  have h1 := (((hasDerivAt_id t).sub_const a).const_mul r).exp.const_mul c
  refine h1.congr_deriv ?_
  simp only [id_eq]
  ring

theorem tendsto_exp_shift {r : ℝ} (hr : 0 < r) (t : ℝ) :
    Tendsto (fun T => Real.exp (-r * (T - t))) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp
    ((tendsto_atTop_add_const_right atTop (-t) tendsto_id).const_mul_atTop_of_neg
      (neg_lt_zero.2 hr))

theorem exp_le_quarter {μ T : ℝ} (hμ : 0 < μ) (hT : 2 / μ ≤ T) :
    Real.exp (-μ * T) ≤ 1 / 4 := by
  have h1 : 2 ≤ μ * T := by
    have h := mul_le_mul_of_nonneg_left hT hμ.le
    rwa [mul_div_cancel₀ _ hμ.ne'] at h
  have h2 : (4 : ℝ) ≤ Real.exp 2 := by
    have h3 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    have h4 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    rw [h4]
    nlinarith
  calc Real.exp (-μ * T) ≤ Real.exp (-2) := Real.exp_le_exp.2 (by linarith)
    _ = (Real.exp 2)⁻¹ := Real.exp_neg 2
    _ ≤ 1 / 4 := by
      rw [one_div]
      exact inv_anti₀ (by norm_num) h2

theorem norm_swap {α β : Type*} [SeminormedAddCommGroup α] [SeminormedAddCommGroup β]
    (z : α × β) : ‖z.swap‖ = ‖z‖ := by
  simp only [Prod.norm_def, Prod.fst_swap, Prod.snd_swap, max_comm]

/-! ### The local model -/

/-- The data of the local model: linear part, perturbation and the two disks. -/
structure Sys (E1 E2 : Type) [NormedAddCommGroup E1] [InnerProductSpace ℝ E1]
    [NormedAddCommGroup E2] [InnerProductSpace ℝ E2] where
  A1 : E1 →L[ℝ] E1
  A2 : E2 →L[ℝ] E2
  g : E1 × E2 → E1 × E2
  G1 : E1 → E2
  G2 : E2 → E1

variable {E1 E2 : Type} [NormedAddCommGroup E1] [InnerProductSpace ℝ E1]
  [NormedAddCommGroup E2] [InnerProductSpace ℝ E2]

namespace Sys

/-- The vector field. -/
def V (S : Sys E1 E2) (y : E1 × E2) : E1 × E2 := (S.A1 y.1, S.A2 y.2) + S.g y

/-- The time-reversed system, with the two factors exchanged. -/
def swap (S : Sys E1 E2) : Sys E2 E1 where
  A1 := -S.A2
  A2 := -S.A1
  g := fun y => -(S.g y.swap).swap
  G1 := S.G2
  G2 := S.G1

/-- The uniform a priori bound. -/
def M (S : Sys E1 E2) : ℝ := 2 * (‖S.G1 0‖ + ‖S.G2 0‖)

structure Hyp (S : Sys E1 E2) (μ : ℝ) : Prop where
  pos : 0 < μ
  hA1 : ∀ v, μ * ‖v‖ ^ 2 ≤ ⟪S.A1 v, v⟫
  hA2 : ∀ w, ⟪S.A2 w, w⟫ ≤ -(μ * ‖w‖ ^ 2)
  hg : ∀ x y, ‖S.g x - S.g y‖ ≤ μ / 16 * ‖x - y‖
  hg0 : S.g 0 = 0
  hG1 : ∀ x y, ‖S.G1 x - S.G1 y‖ ≤ ‖x - y‖
  hG2 : ∀ x y, ‖S.G2 x - S.G2 y‖ ≤ ‖x - y‖

variable {S : Sys E1 E2} {μ : ℝ}

theorem swap_V (y : E2 × E1) : S.swap.V y = -(S.V y.swap).swap := by
  refine Prod.ext ?_ ?_
  · change (-S.A2) y.1 + -(S.g y.swap).2 = -(S.A2 y.1 + (S.g y.swap).2)
    rw [ContinuousLinearMap.neg_apply, neg_add]
  · change (-S.A1) y.2 + -(S.g y.swap).1 = -(S.A1 y.2 + (S.g y.swap).1)
    rw [ContinuousLinearMap.neg_apply, neg_add]

theorem swap_V' (y : E1 × E2) : S.V y = -(S.swap.V y.swap).swap := by
  rw [swap_V, Prod.swap_swap]
  refine Prod.ext ?_ ?_
  · exact (neg_neg _).symm
  · exact (neg_neg _).symm

theorem M_swap : S.swap.M = S.M := by
  unfold M
  rw [add_comm]
  rfl

theorem Hyp.swap (h : S.Hyp μ) : S.swap.Hyp μ where
  pos := h.pos
  hA1 w := by
    change μ * ‖w‖ ^ 2 ≤ ⟪(-S.A2) w, w⟫
    rw [ContinuousLinearMap.neg_apply, inner_neg_left]
    linarith [h.hA2 w]
  hA2 v := by
    change ⟪(-S.A1) v, v⟫ ≤ -(μ * ‖v‖ ^ 2)
    rw [ContinuousLinearMap.neg_apply, inner_neg_left]
    linarith [h.hA1 v]
  hg x y := by
    change ‖-(S.g x.swap).swap - -(S.g y.swap).swap‖ ≤ μ / 16 * ‖x - y‖
    rw [neg_sub_neg, norm_sub_rev]
    have h1 : (S.g x.swap).swap - (S.g y.swap).swap = (S.g x.swap - S.g y.swap).swap := rfl
    have h2 : x.swap - y.swap = (x - y).swap := rfl
    rw [h1, norm_swap]
    refine (h.hg _ _).trans_eq ?_
    rw [h2, norm_swap]
  hg0 := by
    change -(S.g (0 : E2 × E1).swap).swap = 0
    have h1 : (0 : E2 × E1).swap = 0 := rfl
    rw [h1, h.hg0]
    exact neg_zero
  hG1 := h.hG2
  hG2 := h.hG1

theorem Hyp.V_zero (h : S.Hyp μ) : S.V 0 = 0 := by
  unfold V
  rw [h.hg0, add_zero]
  exact Prod.ext (map_zero S.A1) (map_zero S.A2)

theorem Hyp.V_sub_le (h : S.Hyp μ) (x y : E1 × E2) :
    ‖S.V x - S.V y‖ ≤ (‖S.A1‖ + ‖S.A2‖ + μ / 16) * ‖x - y‖ := by
  have h1 : S.V x - S.V y = (S.A1 (x - y).1, S.A2 (x - y).2) + (S.g x - S.g y) := by
    have h2 : (S.A1 (x - y).1, S.A2 (x - y).2)
        = (S.A1 x.1, S.A2 x.2) - (S.A1 y.1, S.A2 y.2) :=
      Prod.ext (map_sub S.A1 _ _) (map_sub S.A2 _ _)
    rw [h2]
    unfold V
    abel
  have h3 : ‖(S.A1 (x - y).1, S.A2 (x - y).2)‖ ≤ (‖S.A1‖ + ‖S.A2‖) * ‖x - y‖ := by
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · refine (S.A1.le_opNorm _).trans ?_
      exact mul_le_mul (le_add_of_nonneg_right (norm_nonneg _)) (norm_fst_le _)
        (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))
    · refine (S.A2.le_opNorm _).trans ?_
      exact mul_le_mul (le_add_of_nonneg_left (norm_nonneg _)) (norm_snd_le _)
        (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [h1]
  refine (norm_add_le _ _).trans ?_
  rw [add_mul]
  exact add_le_add h3 (h.hg x y)

theorem Hyp.continuous_V (h : S.Hyp μ) : Continuous S.V := by
  have hK : 0 ≤ ‖S.A1‖ + ‖S.A2‖ + μ / 16 := by
    have := h.pos
    positivity
  refine (LipschitzWith.of_dist_le_mul
    (K := (‖S.A1‖ + ‖S.A2‖ + μ / 16).toNNReal) fun x y => ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hK]
  exact h.V_sub_le x y

theorem Hyp.continuous_g (h : S.Hyp μ) : Continuous S.g := by
  have hK : 0 ≤ μ / 16 := by
    have := h.pos
    positivity
  refine (LipschitzWith.of_dist_le_mul (K := (μ / 16).toNNReal) fun x y => ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hK]
  exact h.hg x y

theorem Hyp.continuous_G1 (h : S.Hyp μ) : Continuous S.G1 := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y => ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
  exact h.hG1 x y

/-- Solutions of the system on a set of times. -/
def Sol (S : Sys E1 E2) (x : ℝ → E1 × E2) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivWithinAt x (S.V (x t)) s t

/-- Solutions of the linear part with a forcing term. -/
def Forced (S : Sys E1 E2) (k y : ℝ → E1 × E2) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivWithinAt y ((S.A1 (y t).1, S.A2 (y t).2) + k t) s t

theorem Sol.mono {x : ℝ → E1 × E2} {s u : Set ℝ} (hx : S.Sol x s) (hu : u ⊆ s) : S.Sol x u :=
  fun t ht => (hx t (hu ht)).mono hu

theorem Sol.sub {x y : ℝ → E1 × E2} {s : Set ℝ} (hx : S.Sol x s) (hy : S.Sol y s) :
    S.Forced (fun t => S.g (x t) - S.g (y t)) (fun t => x t - y t) s := by
  intro t ht
  refine ((hx t ht).sub (hy t ht)).congr_deriv ?_
  have h2 : (S.A1 (x t - y t).1, S.A2 (x t - y t).2)
      = (S.A1 (x t).1, S.A2 (x t).2) - (S.A1 (y t).1, S.A2 (y t).2) :=
    Prod.ext (map_sub S.A1 _ _) (map_sub S.A2 _ _)
  rw [h2]
  unfold V
  abel

theorem reverse {S' : Sys E2 E1} (hrel : ∀ y, S'.V y = -(S.V y.swap).swap)
    {x : ℝ → E1 × E2} {s u : Set ℝ} (hx : S.Sol x s) (c : ℝ)
    (hmaps : MapsTo (fun t => c - t) u s) : S'.Sol (fun t => (x (c - t)).swap) u := by
  intro t ht
  have h1 := (hx (c - t) (hmaps ht)).scomp t ((hasDerivWithinAt_id t u).const_sub c) hmaps
  have h2 := ((ContinuousLinearMap.snd ℝ E1 E2).prod
    (ContinuousLinearMap.fst ℝ E1 E2)).hasFDerivAt.comp_hasDerivWithinAt t h1
  refine h2.congr_deriv ?_
  rw [hrel, Prod.swap_swap]
  refine Prod.ext ?_ ?_
  · change (-1 : ℝ) • (S.V (x (c - t))).2 = -(S.V (x (c - t))).2
    rw [neg_one_smul]
  · change (-1 : ℝ) • (S.V (x (c - t))).1 = -(S.V (x (c - t))).1
    rw [neg_one_smul]

/-! ### The two basic estimates -/

theorem stable_le (h : S.Hyp μ) {k y : ℝ → E1 × E2} {f B B' : ℝ → ℝ} {a b : ℝ}
    (hy : S.Forced k y (Icc a b)) (hk : ∀ t ∈ Icc a b, ‖k t‖ ≤ f t)
    (hB : ∀ t, HasDerivAt B (B' t) t) (hB0 : ∀ t ∈ Icc a b, 0 ≤ B t)
    (hBd : ∀ t ∈ Icc a b, -μ * B t + f t ≤ B' t) (ha : ‖(y a).2‖ ≤ B a) :
    ∀ t ∈ Icc a b, ‖(y t).2‖ ≤ B t := by
  refine norm_le_of_inner_le h.pos (q := fun t => (y t).2)
    (q' := fun t => S.A2 (y t).2 + (k t).2) (f := f)
    (fun t ht => ?_) (fun t ht => ?_) hB hB0 hBd ha
  · exact (ContinuousLinearMap.snd ℝ E1 E2).hasFDerivAt.comp_hasDerivWithinAt t (hy t ht)
  · rw [inner_add_right, real_inner_comm]
    have h1 : ⟪(y t).2, (k t).2⟫ ≤ f t * ‖(y t).2‖ := by
      refine (real_inner_le_norm _ _).trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right ((norm_snd_le _).trans (hk t ht)) (norm_nonneg _)
    linarith [h.hA2 (y t).2]

theorem unstable_le (h : S.Hyp μ) {k y : ℝ → E1 × E2} {f B B' : ℝ → ℝ} {a b : ℝ}
    (hy : S.Forced k y (Icc a b)) (hk : ∀ t ∈ Icc a b, ‖k t‖ ≤ f t)
    (hB : ∀ t, HasDerivAt B (B' t) t) (hB0 : ∀ s ∈ Icc a b, 0 ≤ B s)
    (hBd : ∀ s ∈ Icc a b, -μ * B s + f (a + b - s) ≤ B' s) (ha : ‖(y b).1‖ ≤ B a) :
    ∀ t ∈ Icc a b, ‖(y t).1‖ ≤ B (a + b - t) := by
  have hmaps : MapsTo (fun s => a + b - s) (Icc a b) (Icc a b) := fun s hs => by
    refine ⟨?_, ?_⟩
    · change a ≤ a + b - s
      linarith [hs.2]
    · change a + b - s ≤ b
      linarith [hs.1]
  have h1 : ∀ s ∈ Icc a b, ‖(y (a + b - s)).1‖ ≤ B s := by
    refine norm_le_of_inner_le h.pos (q := fun s => (y (a + b - s)).1)
      (q' := fun s => -(S.A1 (y (a + b - s)).1 + (k (a + b - s)).1))
      (f := fun s => f (a + b - s)) (fun s hs => ?_) (fun s hs => ?_) hB hB0 hBd ?_
    · have h2 := (ContinuousLinearMap.fst ℝ E1 E2).hasFDerivAt.comp_hasDerivWithinAt
        (a + b - s) (hy _ (hmaps hs))
      have h3 := h2.scomp s ((hasDerivWithinAt_id s (Icc a b)).const_sub (a + b)) hmaps
      refine h3.congr_deriv ?_
      rw [neg_one_smul]
      rfl
    · rw [inner_neg_right, inner_add_right, real_inner_comm]
      have h2 : -⟪(y (a + b - s)).1, (k (a + b - s)).1⟫
          ≤ f (a + b - s) * ‖(y (a + b - s)).1‖ := by
        refine (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans ?_)
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right ((norm_fst_le _).trans (hk _ (hmaps hs)))
          (norm_nonneg _)
      linarith [h.hA1 (y (a + b - s)).1]
    · change ‖(y (a + b - a)).1‖ ≤ B a
      rwa [add_sub_cancel_left]
  intro t ht
  have h2 := h1 (a + b - t) (hmaps ht)
  rwa [sub_sub_cancel] at h2

theorem stable_const (h : S.Hyp μ) {k y : ℝ → E1 × E2} {K a b : ℝ} (hK : 0 ≤ K)
    (hy : S.Forced k y (Icc a b)) (hk : ∀ t ∈ Icc a b, ‖k t‖ ≤ K) :
    ∀ t ∈ Icc a b, ‖(y t).2‖ ≤ ‖(y a).2‖ * Real.exp (-μ * (t - a)) + K / μ := by
  have hμ := h.pos
  refine stable_le h (f := fun _ => K)
    (B := fun t => ‖(y a).2‖ * Real.exp (-μ * (t - a)) + K / μ)
    (B' := fun t => ‖(y a).2‖ * (-μ) * Real.exp (-μ * (t - a))) hy hk
    (fun t => (hasDerivAt_expMul _ _ _ _).add_const _)
    (fun t _ => add_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
      (div_nonneg hK hμ.le)) (fun t _ => ?_) ?_
  · have h1 : μ * (K / μ) = K := mul_div_cancel₀ K hμ.ne'
    exact le_of_eq (by linear_combination -h1)
  · change ‖(y a).2‖ ≤ ‖(y a).2‖ * Real.exp (-μ * (a - a)) + K / μ
    rw [sub_self, mul_zero, Real.exp_zero, mul_one]
    exact le_add_of_nonneg_right (div_nonneg hK hμ.le)

theorem unstable_const (h : S.Hyp μ) {k y : ℝ → E1 × E2} {K a b : ℝ} (hK : 0 ≤ K)
    (hy : S.Forced k y (Icc a b)) (hk : ∀ t ∈ Icc a b, ‖k t‖ ≤ K) :
    ∀ t ∈ Icc a b, ‖(y t).1‖ ≤ ‖(y b).1‖ * Real.exp (-μ * (b - t)) + K / μ := by
  have hμ := h.pos
  have h0 := unstable_le h (f := fun _ => K)
    (B := fun s => ‖(y b).1‖ * Real.exp (-μ * (s - a)) + K / μ)
    (B' := fun s => ‖(y b).1‖ * (-μ) * Real.exp (-μ * (s - a))) hy hk
    (fun t => (hasDerivAt_expMul _ _ _ _).add_const _)
    (fun t _ => add_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
      (div_nonneg hK hμ.le)) (fun t _ => by
        have h1 : μ * (K / μ) = K := mul_div_cancel₀ K hμ.ne'
        exact le_of_eq (by linear_combination -h1)) (by
        change ‖(y b).1‖ ≤ ‖(y b).1‖ * Real.exp (-μ * (a - a)) + K / μ
        rw [sub_self, mul_zero, Real.exp_zero, mul_one]
        exact le_add_of_nonneg_right (div_nonneg hK hμ.le))
  intro t ht
  have h1 : ‖(y t).1‖ ≤ ‖(y b).1‖ * Real.exp (-μ * (a + b - t - a)) + K / μ := h0 t ht
  have h2 : a + b - t - a = b - t := by ring
  rwa [h2] at h1

/-! ### Stability of the boundary value problem -/

theorem two_point (h : S.Hyp μ) {T : ℝ} (hT : 2 / μ ≤ T) {x y : ℝ → E1 × E2}
    (hx : S.Sol x (Icc 0 T)) (hy : S.Sol y (Icc 0 T)) :
    ∀ t ∈ Icc 0 T, ‖x t - y t‖ ≤ 2 *
      (‖((x 0).2 - S.G1 (x 0).1) - ((y 0).2 - S.G1 (y 0).1)‖ +
        ‖((x T).1 - S.G2 (x T).2) - ((y T).1 - S.G2 (y T).2)‖) := by
  have hμ := h.pos
  have hT0 : 0 ≤ T := le_trans (div_nonneg zero_le_two hμ.le) hT
  have hc : ContinuousOn (fun t => ‖x t - y t‖) (Icc 0 T) := fun t ht =>
    ((hx t ht).continuousWithinAt.sub (hy t ht).continuousWithinAt).norm
  obtain ⟨tm, htm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hT0) hc
  set D := ‖x tm - y tm‖ with hDdef
  have hD : ∀ t ∈ Icc 0 T, ‖x t - y t‖ ≤ D := fun t ht => hmax ht
  have hD0 : 0 ≤ D := norm_nonneg _
  have hK : 0 ≤ μ / 16 * D := by positivity
  have hk : ∀ t ∈ Icc 0 T, ‖S.g (x t) - S.g (y t)‖ ≤ μ / 16 * D := fun t ht =>
    (h.hg _ _).trans (mul_le_mul_of_nonneg_left (hD t ht) (by positivity))
  have hw := hx.sub hy
  have hKμ : μ / 16 * D / μ = D / 16 := by
    have := hμ.ne'
    field_simp
    ring
  have hs := stable_const h hK hw hk
  have hu := unstable_const h hK hw hk
  rw [hKμ] at hs hu
  have h0T : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT0
  have hTT : T ∈ Icc 0 T := right_mem_Icc.2 hT0
  set θ := Real.exp (-μ * T) with hθdef
  have hθ : θ ≤ 1 / 4 := exp_le_quarter hμ hT
  set P := ‖(x T - y T).1‖ with hP
  set Q := ‖(x 0 - y 0).2‖ with hQ
  set δ0 := ‖((x 0).2 - S.G1 (x 0).1) - ((y 0).2 - S.G1 (y 0).1)‖ with hδ0
  set δ1 := ‖((x T).1 - S.G2 (x T).2) - ((y T).1 - S.G2 (y T).2)‖ with hδ1
  have hQ1 : Q ≤ ‖(x 0 - y 0).1‖ + δ0 := by
    have e : (x 0 - y 0).2 = (((x 0).2 - S.G1 (x 0).1) - ((y 0).2 - S.G1 (y 0).1))
        + (S.G1 (x 0).1 - S.G1 (y 0).1) := by
      rw [Prod.snd_sub]
      abel
    rw [hQ, e, add_comm ‖(x 0 - y 0).1‖]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (h.hG1 _ _))
  have hP1 : P ≤ ‖(x T - y T).2‖ + δ1 := by
    have e : (x T - y T).1 = (((x T).1 - S.G2 (x T).2) - ((y T).1 - S.G2 (y T).2))
        + (S.G2 (x T).2 - S.G2 (y T).2) := by
      rw [Prod.fst_sub]
      abel
    rw [hP, e, add_comm ‖(x T - y T).2‖]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (h.hG2 _ _))
  have hu0 : ‖(x 0 - y 0).1‖ ≤ P * θ + D / 16 := by
    have h1 := hu 0 h0T
    rwa [sub_zero] at h1
  have hsT : ‖(x T - y T).2‖ ≤ Q * θ + D / 16 := by
    have h1 := hs T hTT
    rwa [sub_zero] at h1
  have hP0 : 0 ≤ P := norm_nonneg _
  have hQ0 : 0 ≤ Q := norm_nonneg _
  have hexp : ∀ c : ℝ, 0 ≤ c → Real.exp (-μ * c) ≤ 1 := fun c hc =>
    Real.exp_le_one_iff.2 (by
      have := mul_nonneg hμ.le hc
      linarith)
  have hDle : D ≤ P + Q + D / 16 := by
    have h1 : ‖(x tm - y tm).1‖ ≤ P + D / 16 := by
      refine (hu tm htm).trans (add_le_add ?_ le_rfl)
      exact mul_le_of_le_one_right hP0 (hexp _ (sub_nonneg.2 htm.2))
    have h2 : ‖(x tm - y tm).2‖ ≤ Q + D / 16 := by
      refine (hs tm htm).trans (add_le_add ?_ le_rfl)
      rw [sub_zero]
      exact mul_le_of_le_one_right hQ0 (hexp _ htm.1)
    calc D = max ‖(x tm - y tm).1‖ ‖(x tm - y tm).2‖ := Prod.norm_def _
      _ ≤ P + Q + D / 16 := max_le (by linarith) (by linarith)
  have hPθ : P * θ ≤ P * (1 / 4) := mul_le_mul_of_nonneg_left hθ hP0
  have hQθ : Q * θ ≤ Q * (1 / 4) := mul_le_mul_of_nonneg_left hθ hQ0
  have hδ00 : 0 ≤ δ0 := norm_nonneg _
  have hδ10 : 0 ≤ δ1 := norm_nonneg _
  intro t ht
  refine (hD t ht).trans ?_
  linarith

theorem sol_zero (h : S.Hyp μ) (s : Set ℝ) : S.Sol (fun _ => 0) s := by
  intro t _
  rw [h.V_zero]
  exact hasDerivWithinAt_const t s 0

theorem bvp_bound (h : S.Hyp μ) {T : ℝ} (hT : 2 / μ ≤ T) {x : ℝ → E1 × E2}
    (hx : S.Sol x (Icc 0 T)) (h0 : (x 0).2 = S.G1 (x 0).1) (h1 : (x T).1 = S.G2 (x T).2) :
    ∀ t ∈ Icc 0 T, ‖x t‖ ≤ S.M := by
  intro t ht
  have h2 := two_point h hT hx (sol_zero h _) t ht
  have e0 : ((x 0).2 - S.G1 (x 0).1) -
      (((0 : E1 × E2)).2 - S.G1 (0 : E1 × E2).1) = S.G1 0 := by
    rw [h0, sub_self]
    change (0 : E2) - ((0 : E2) - S.G1 0) = S.G1 0
    abel
  have e1 : ((x T).1 - S.G2 (x T).2) -
      (((0 : E1 × E2)).1 - S.G2 (0 : E1 × E2).2) = S.G2 0 := by
    rw [h1, sub_self]
    change (0 : E1) - ((0 : E1) - S.G2 0) = S.G2 0
    abel
  rw [sub_zero, e0, e1] at h2
  exact h2

/-- Two solutions leaving the same disk separate at most like the exponential of the
remaining time. -/
theorem weighted (h : S.Hyp μ) {T : ℝ} (hT : 0 ≤ T) {x y : ℝ → E1 × E2}
    (hx : S.Sol x (Icc 0 T)) (hy : S.Sol y (Icc 0 T))
    (hx0 : (x 0).2 = S.G1 (x 0).1) (hy0 : (y 0).2 = S.G1 (y 0).1) :
    ∀ t ∈ Icc 0 T,
      ‖x t - y t‖ ≤ 2 * ‖(x T - y T).1‖ * Real.exp (-(μ / 2) * (T - t)) := by
  have hμ := h.pos
  have hc : ContinuousOn (fun t => ‖x t - y t‖ * Real.exp (μ / 2 * (T - t))) (Icc 0 T) := by
    refine ContinuousOn.mul (fun t ht =>
      ((hx t ht).continuousWithinAt.sub (hy t ht).continuousWithinAt).norm) ?_
    exact (by fun_prop : Continuous fun t : ℝ => Real.exp (μ / 2 * (T - t))).continuousOn
  obtain ⟨tm, htm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hT) hc
  set W := ‖x tm - y tm‖ * Real.exp (μ / 2 * (T - tm)) with hWdef
  have hW0 : 0 ≤ W := mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
  have hinv : ∀ a : ℝ, Real.exp (μ / 2 * a) * Real.exp (-(μ / 2) * a) = 1 := fun a => by
    rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
  have hD : ∀ t ∈ Icc 0 T, ‖x t - y t‖ ≤ W * Real.exp (-(μ / 2) * (T - t)) := by
    intro t ht
    have h1 : ‖x t - y t‖ * Real.exp (μ / 2 * (T - t)) ≤ W := hmax ht
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(μ / 2) * (T - t))).le
    rwa [mul_assoc, hinv, mul_one] at h2
  have hw := hx.sub hy
  have hk : ∀ t ∈ Icc 0 T, ‖S.g (x t) - S.g (y t)‖
      ≤ μ / 16 * W * Real.exp (-(μ / 2) * (T - t)) := fun t ht => by
    refine (h.hg _ _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hD t ht) (by positivity)
  set P := ‖(x T - y T).1‖ with hP
  set Q := ‖(x 0 - y 0).2‖ with hQ
  have hP0 : 0 ≤ P := norm_nonneg _
  have hQ0 : 0 ≤ Q := norm_nonneg _
  have h0T : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT
  have hu : ∀ t ∈ Icc 0 T, ‖(x t - y t).1‖ ≤
      P * Real.exp (-μ * (T - t)) + W / 8 * Real.exp (-(μ / 2) * (T - t)) := by
    have h0 := unstable_le h
      (B := fun s => P * Real.exp (-μ * (s - 0)) + W / 8 * Real.exp (-(μ / 2) * (s - 0)))
      (B' := fun s => P * (-μ) * Real.exp (-μ * (s - 0))
        + W / 8 * (-(μ / 2)) * Real.exp (-(μ / 2) * (s - 0))) hw hk
      (fun t => (hasDerivAt_expMul _ _ _ _).add (hasDerivAt_expMul _ _ _ _))
      (fun t _ => add_nonneg (mul_nonneg hP0 (Real.exp_pos _).le)
        (mul_nonneg (by positivity) (Real.exp_pos _).le))
      (fun s _ => by
        have e : T - (0 + T - s) = s - 0 := by ring
        rw [e]
        exact le_of_eq (by ring))
      (by
        change P ≤ P * Real.exp (-μ * (0 - 0)) + W / 8 * Real.exp (-(μ / 2) * (0 - 0))
        rw [sub_self, mul_zero, mul_zero, Real.exp_zero, mul_one, mul_one]
        exact le_add_of_nonneg_right (by positivity))
    intro t ht
    have h1 : ‖(x t - y t).1‖ ≤ P * Real.exp (-μ * (0 + T - t - 0))
        + W / 8 * Real.exp (-(μ / 2) * (0 + T - t - 0)) := h0 t ht
    have e : 0 + T - t - 0 = T - t := by ring
    rwa [e] at h1
  have hhalf : ∀ c : ℝ, 0 ≤ c → Real.exp (-μ * c) ≤ Real.exp (-(μ / 2) * c) := fun c hc =>
    Real.exp_le_exp.2 (by
      have := mul_nonneg hμ.le hc
      linarith)
  have hu' : ∀ t ∈ Icc 0 T, ‖(x t - y t).1‖ ≤
      (P + W / 8) * Real.exp (-(μ / 2) * (T - t)) := fun t ht => by
    refine (hu t ht).trans ?_
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hhalf _ (sub_nonneg.2 ht.2)) hP0) le_rfl
  have hQ1 : Q ≤ (P + W / 8) * Real.exp (-(μ / 2) * T) := by
    have h1 : Q ≤ ‖(x 0 - y 0).1‖ := by
      rw [hQ, Prod.snd_sub, Prod.fst_sub, hx0, hy0]
      exact h.hG1 _ _
    have h2 := hu' 0 h0T
    rw [sub_zero] at h2
    exact h1.trans h2
  have hs : ∀ t ∈ Icc 0 T, ‖(x t - y t).2‖ ≤
      Q * Real.exp (-μ * (t - 0)) + W / 24 * Real.exp (-(μ / 2) * (T - t)) := by
    have h0 := stable_le h
      (B := fun t => Q * Real.exp (-μ * (t - 0)) + W / 24 * Real.exp (μ / 2 * (t - T)))
      (B' := fun t => Q * (-μ) * Real.exp (-μ * (t - 0))
        + W / 24 * (μ / 2) * Real.exp (μ / 2 * (t - T))) hw hk
      (fun t => (hasDerivAt_expMul _ _ _ _).add (hasDerivAt_expMul _ _ _ _))
      (fun t _ => add_nonneg (mul_nonneg hQ0 (Real.exp_pos _).le)
        (mul_nonneg (by positivity) (Real.exp_pos _).le))
      (fun s _ => by
        have e : -(μ / 2) * (T - s) = μ / 2 * (s - T) := by ring
        rw [e]
        exact le_of_eq (by ring))
      (by
        change Q ≤ Q * Real.exp (-μ * (0 - 0)) + W / 24 * Real.exp (μ / 2 * (0 - T))
        rw [sub_self, mul_zero, Real.exp_zero, mul_one]
        exact le_add_of_nonneg_right (mul_nonneg (by positivity) (Real.exp_pos _).le))
    intro t ht
    have h1 : ‖(x t - y t).2‖ ≤ Q * Real.exp (-μ * (t - 0))
        + W / 24 * Real.exp (μ / 2 * (t - T)) := h0 t ht
    have e : μ / 2 * (t - T) = -(μ / 2) * (T - t) := by ring
    rwa [e] at h1
  have hs' : ∀ t ∈ Icc 0 T, ‖(x t - y t).2‖ ≤
      (P + W / 8 + W / 24) * Real.exp (-(μ / 2) * (T - t)) := fun t ht => by
    refine (hs t ht).trans ?_
    rw [add_mul (P + W / 8), sub_zero]
    refine add_le_add ?_ le_rfl
    refine (mul_le_mul_of_nonneg_right hQ1 (Real.exp_pos _).le).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have := mul_nonneg hμ.le ht.1
    nlinarith
  have hall : ∀ t ∈ Icc 0 T,
      ‖x t - y t‖ ≤ (P + W / 6) * Real.exp (-(μ / 2) * (T - t)) := fun t ht => by
    rw [Prod.norm_def]
    refine max_le ((hu' t ht).trans ?_) ((hs' t ht).trans ?_)
    · exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    · exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  have hWle : W ≤ P + W / 6 := by
    have h1 := mul_le_mul_of_nonneg_right (hall tm htm)
      (Real.exp_pos (μ / 2 * (T - tm))).le
    rwa [mul_assoc, mul_comm (Real.exp (-(μ / 2) * (T - tm))), hinv, mul_one] at h1
  intro t ht
  refine (hD t ht).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  linarith

/-! ### Existence for the boundary value problem -/

section Existence

variable [FiniteDimensional ℝ E1] [FiniteDimensional ℝ E2]

theorem continuous_expSmul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E) :
    Continuous fun s : ℝ => NormedSpace.exp ℝ (s • A) :=
  continuous_iff_continuousAt.2 fun s => (hasDerivAt_exp_smul_const' A s).continuousAt

theorem exp_smul_cancel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E) (t : ℝ) (v : E) :
    NormedSpace.exp ℝ (t • A) (NormedSpace.exp ℝ ((-t) • A) v) = v := by
  letI := NormedSpace.invertibleExp ℝ (t • A)
  have h1 : NormedSpace.exp ℝ (t • A) * NormedSpace.exp ℝ ((-t) • A) = 1 := by
    have h2 := mul_invOf_self (NormedSpace.exp ℝ (t • A))
    rw [NormedSpace.invOf_exp] at h2
    rw [neg_smul]
    exact h2
  exact congrArg (fun L : E →L[ℝ] E => L v) h1

theorem duhamel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : E →L[ℝ] E) {f : ℝ → E} (hf : Continuous f) (c : E) (a t : ℝ) :
    HasDerivAt (fun t => NormedSpace.exp ℝ (t • A)
        (c + ∫ s in a..t, NormedSpace.exp ℝ ((-s) • A) (f s)))
      (A (NormedSpace.exp ℝ (t • A)
        (c + ∫ s in a..t, NormedSpace.exp ℝ ((-s) • A) (f s))) + f t) t := by
  have hi : Continuous fun s : ℝ => NormedSpace.exp ℝ ((-s) • A) (f s) :=
    ((continuous_expSmul A).comp continuous_neg).clm_apply hf
  have h1 : HasDerivAt (fun t => c + ∫ s in a..t, NormedSpace.exp ℝ ((-s) • A) (f s))
      (NormedSpace.exp ℝ ((-t) • A) (f t)) t :=
    (hi.integral_hasStrictDerivAt a t).hasDerivAt.const_add c
  have h2 := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) A t).clm_apply h1
  refine h2.congr_deriv ?_
  rw [exp_smul_cancel]
  rfl

set_option maxHeartbeats 1600000 in
theorem exists_bvp (h : S.Hyp μ) {T : ℝ} (hT : 2 / μ ≤ T) :
    ∃ z : ℝ → E1 × E2, S.Sol z (Icc 0 T) ∧ (z 0).2 = S.G1 (z 0).1 ∧
      (z T).1 = S.G2 (z T).2 := by
  have hμ := h.pos
  have hT0 : 0 ≤ T := le_trans (div_nonneg zero_le_two hμ.le) hT
  haveI : CompleteSpace E1 := FiniteDimensional.complete ℝ E1
  haveI : CompleteSpace E2 := FiniteDimensional.complete ℝ E2
  set X : C(Icc (0 : ℝ) T, E1 × E2) → ℝ → E1 × E2 := fun x s => x (projIcc 0 T hT0 s) with hX
  have hXc : ∀ x, Continuous (X x) := fun x => x.continuous.comp continuous_projIcc
  set y : C(Icc (0 : ℝ) T, E1 × E2) → ℝ → E1 × E2 := fun x t =>
    (NormedSpace.exp ℝ (t • S.A1) (NormedSpace.exp ℝ ((-T) • S.A1) (S.G2 (X x T).2)
        + ∫ s in T..t, NormedSpace.exp ℝ ((-s) • S.A1) (S.g (X x s)).1),
     NormedSpace.exp ℝ (t • S.A2) (S.G1 (X x 0).1
        + ∫ s in (0 : ℝ)..t, NormedSpace.exp ℝ ((-s) • S.A2) (S.g (X x s)).2)) with hy
  have hyd : ∀ x t, HasDerivAt (y x)
      ((S.A1 (y x t).1, S.A2 (y x t).2) + S.g (X x t)) t := by
    intro x t
    have hg : Continuous fun s => S.g (X x s) := h.continuous_g.comp (hXc x)
    exact (duhamel S.A1 (continuous_fst.comp hg) _ T t).prod
      (duhamel S.A2 (continuous_snd.comp hg) _ 0 t)
  have hyc : ∀ x, Continuous (y x) := fun x =>
    continuous_iff_continuousAt.2 fun t => (hyd x t).continuousAt
  have hy1 : ∀ x, (y x T).1 = S.G2 (X x T).2 := by
    intro x
    change NormedSpace.exp ℝ (T • S.A1) (NormedSpace.exp ℝ ((-T) • S.A1) (S.G2 (X x T).2)
      + ∫ s in T..T, NormedSpace.exp ℝ ((-s) • S.A1) (S.g (X x s)).1) = _
    rw [intervalIntegral.integral_same, add_zero, exp_smul_cancel]
  have hy0 : ∀ x, (y x 0).2 = S.G1 (X x 0).1 := by
    intro x
    change NormedSpace.exp ℝ ((0 : ℝ) • S.A2) (S.G1 (X x 0).1
      + ∫ s in (0 : ℝ)..0, NormedSpace.exp ℝ ((-s) • S.A2) (S.g (X x s)).2) = _
    rw [intervalIntegral.integral_same, add_zero, zero_smul, NormedSpace.exp_zero]
    rfl
  set Φ : C(Icc (0 : ℝ) T, E1 × E2) → C(Icc (0 : ℝ) T, E1 × E2) := fun x =>
    ⟨fun t => y x t, (hyc x).comp continuous_subtype_val⟩ with hΦ
  have h0T : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT0
  have hTT : T ∈ Icc 0 T := right_mem_Icc.2 hT0
  have hXΦ : ∀ x, ∀ s ∈ Icc (0 : ℝ) T, X (Φ x) s = y x s := by
    intro x s hs
    change y x (projIcc 0 T hT0 s) = y x s
    rw [projIcc_of_mem hT0 hs]
  have hexp : ∀ c : ℝ, 0 ≤ c → Real.exp (-μ * c) ≤ 1 := fun c hc =>
    Real.exp_le_one_iff.2 (by
      have := mul_nonneg hμ.le hc
      linarith)
  have hθ : Real.exp (-μ * T) ≤ 1 / 4 := exp_le_quarter hμ hT
  -- the basic difference estimates
  have hest : ∀ (x x' : C(Icc (0 : ℝ) T, E1 × E2)) (D : ℝ), 0 ≤ D →
      (∀ s, ‖X x s - X x' s‖ ≤ D) → ∀ t ∈ Icc (0 : ℝ) T,
      ‖(y x t - y x' t).1‖ ≤ ‖(X x T - X x' T).2‖ * Real.exp (-μ * (T - t)) + D / 16 ∧
      ‖(y x t - y x' t).2‖ ≤ ‖(X x 0 - X x' 0).1‖ * Real.exp (-μ * t) + D / 16 := by
    intro x x' D hD0 hD t ht
    have hw : S.Forced (fun t => S.g (X x t) - S.g (X x' t)) (fun t => y x t - y x' t)
        (Icc 0 T) := by
      intro s _
      refine (((hyd x s).sub (hyd x' s)).congr_deriv ?_).hasDerivWithinAt
      have e : (S.A1 (y x s - y x' s).1, S.A2 (y x s - y x' s).2)
          = (S.A1 (y x s).1, S.A2 (y x s).2) - (S.A1 (y x' s).1, S.A2 (y x' s).2) :=
        Prod.ext (map_sub S.A1 _ _) (map_sub S.A2 _ _)
      rw [e]
      exact add_sub_add_comm _ _ _ _
    have hK : 0 ≤ μ / 16 * D := by positivity
    have hk : ∀ s ∈ Icc (0 : ℝ) T, ‖S.g (X x s) - S.g (X x' s)‖ ≤ μ / 16 * D := fun s _ =>
      (h.hg _ _).trans (mul_le_mul_of_nonneg_left (hD s) (by positivity))
    have hKμ : μ / 16 * D / μ = D / 16 := by
      have := hμ.ne'
      field_simp
      ring
    have hu := unstable_const h hK hw hk t ht
    have hs := stable_const h hK hw hk t ht
    rw [hKμ] at hu hs
    have b1 : ‖(y x T - y x' T).1‖ ≤ ‖(X x T - X x' T).2‖ := by
      rw [Prod.fst_sub, hy1, hy1, Prod.snd_sub]
      exact h.hG2 _ _
    have b0 : ‖(y x 0 - y x' 0).2‖ ≤ ‖(X x 0 - X x' 0).1‖ := by
      rw [Prod.snd_sub, hy0, hy0, Prod.fst_sub]
      exact h.hG1 _ _
    refine ⟨hu.trans (add_le_add (mul_le_mul_of_nonneg_right b1 (Real.exp_pos _).le) le_rfl),
      ?_⟩
    rw [sub_zero] at hs
    exact hs.trans (add_le_add (mul_le_mul_of_nonneg_right b0 (Real.exp_pos _).le) le_rfl)
  have hsup : ∀ x x' : C(Icc (0 : ℝ) T, E1 × E2), ∀ s, ‖X x s - X x' s‖ ≤ dist x x' :=
    fun x x' s => by
      rw [← dist_eq_norm]
      exact ContinuousMap.dist_apply_le_dist _
  have hstep : ∀ x x' : C(Icc (0 : ℝ) T, E1 × E2), ∀ t ∈ Icc (0 : ℝ) T,
      ‖y x t - y x' t‖ ≤ 17 / 16 * dist x x' := by
    intro x x' t ht
    have hD0 : 0 ≤ dist x x' := dist_nonneg
    obtain ⟨h1, h2⟩ := hest x x' _ hD0 (hsup x x') t ht
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · refine h1.trans ?_
      have h3 : ‖(X x T - X x' T).2‖ * Real.exp (-μ * (T - t)) ≤ dist x x' := by
        refine (mul_le_of_le_one_right (norm_nonneg _) (hexp _ (sub_nonneg.2 ht.2))).trans ?_
        exact (norm_snd_le _).trans (hsup x x' T)
      linarith
    · refine h2.trans ?_
      have h3 : ‖(X x 0 - X x' 0).1‖ * Real.exp (-μ * t) ≤ dist x x' := by
        refine (mul_le_of_le_one_right (norm_nonneg _) (hexp _ ht.1)).trans ?_
        exact (norm_fst_le _).trans (hsup x x' 0)
      linarith
  have hcontr : ∀ x x' : C(Icc (0 : ℝ) T, E1 × E2),
      dist (Φ (Φ x)) (Φ (Φ x')) ≤ 1 / 2 * dist x x' := by
    intro x x'
    have hD0 : 0 ≤ dist x x' := dist_nonneg
    refine (ContinuousMap.dist_le (by positivity)).2 fun t => ?_
    rw [dist_eq_norm]
    change ‖y (Φ x) t - y (Φ x') t‖ ≤ 1 / 2 * dist x x'
    have hD1 : ∀ s, ‖X (Φ x) s - X (Φ x') s‖ ≤ 17 / 16 * dist x x' := fun s =>
      hstep x x' _ (projIcc 0 T hT0 s).2
    obtain ⟨h1, h2⟩ := hest (Φ x) (Φ x') _ (by positivity) hD1 t t.2
    have a1 : ‖(X (Φ x) T - X (Φ x') T).2‖ ≤ 5 / 16 * dist x x' := by
      rw [hXΦ x T hTT, hXΦ x' T hTT]
      obtain ⟨-, h3⟩ := hest x x' _ hD0 (hsup x x') T hTT
      refine h3.trans ?_
      have h4 : ‖(X x 0 - X x' 0).1‖ * Real.exp (-μ * T) ≤ dist x x' * (1 / 4) :=
        mul_le_mul ((norm_fst_le _).trans (hsup x x' 0)) hθ (Real.exp_pos _).le hD0
      linarith
    have a0 : ‖(X (Φ x) 0 - X (Φ x') 0).1‖ ≤ 5 / 16 * dist x x' := by
      rw [hXΦ x 0 h0T, hXΦ x' 0 h0T]
      obtain ⟨h3, -⟩ := hest x x' _ hD0 (hsup x x') 0 h0T
      refine h3.trans ?_
      rw [sub_zero]
      have h4 : ‖(X x T - X x' T).2‖ * Real.exp (-μ * T) ≤ dist x x' * (1 / 4) :=
        mul_le_mul ((norm_snd_le _).trans (hsup x x' T)) hθ (Real.exp_pos _).le hD0
      linarith
    rw [Prod.norm_def]
    refine max_le (h1.trans ?_) (h2.trans ?_)
    · have h3 := mul_le_of_le_one_right (norm_nonneg (X (Φ x) T - X (Φ x') T).2)
        (hexp _ (sub_nonneg.2 t.2.2))
      linarith
    · have h3 := mul_le_of_le_one_right (norm_nonneg (X (Φ x) 0 - X (Φ x') 0).1)
        (hexp _ t.2.1)
      linarith
  have hC : ContractingWith (1 / 2 : ℝ≥0) (Φ ∘ Φ) := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num,
      LipschitzWith.of_dist_le_mul fun x x' => ?_⟩
    have e : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
    rw [e]
    exact hcontr x x'
  set xs := ContractingWith.fixedPoint (Φ ∘ Φ) hC with hxs
  have hfix : Φ xs = xs := by
    refine hC.fixedPoint_unique ?_
    change Φ (Φ (Φ xs)) = Φ xs
    exact congrArg Φ hC.fixedPoint_isFixedPt
  have hXy : ∀ s ∈ Icc (0 : ℝ) T, X xs s = y xs s := by
    intro s hs
    have h1 := hXΦ xs s hs
    rwa [hfix] at h1
  refine ⟨y xs, fun t ht => ?_, ?_, ?_⟩
  · refine ((hyd xs t).congr_deriv ?_).hasDerivWithinAt
    rw [hXy t ht]
    rfl
  · rw [hy0, hXy 0 h0T]
  · rw [hy1, hXy T hTT]

/-! ### The half line -/

set_option maxHeartbeats 1600000 in
theorem half_line (h : S.Hyp μ) :
    ∃ α : ℝ → E1 × E2, S.Sol α (Ici 0) ∧ (α 0).2 = S.G1 (α 0).1 ∧
      (∀ t ∈ Ici (0 : ℝ), ‖α t‖ ≤ S.M) ∧ Tendsto α atTop (𝓝 0) ∧
      ∀ x : ℝ → E1 × E2, S.Sol x (Ici 0) → (x 0).2 = S.G1 (x 0).1 →
        Bornology.IsBounded (x '' Ici 0) → EqOn x α (Ici 0) := by
  have hμ := h.pos
  haveI : CompleteSpace E1 := FiniteDimensional.complete ℝ E1
  haveI : CompleteSpace E2 := FiniteDimensional.complete ℝ E2
  have hM : 0 ≤ S.M := by
    unfold M
    positivity
  have hτ : 0 ≤ 2 / μ := div_nonneg zero_le_two hμ.le
  set T : ℕ → ℝ := fun n => 2 / μ + n with hTdef
  have hTge : ∀ n, 2 / μ ≤ T n := fun n => le_add_of_nonneg_right (Nat.cast_nonneg n)
  have hTtop : Tendsto T atTop atTop :=
    tendsto_atTop_add_const_left atTop _ tendsto_natCast_atTop_atTop
  choose z hz hz0 hz1 using fun n => exists_bvp h (hTge n)
  have hzb : ∀ n, ∀ t ∈ Icc (0 : ℝ) (T n), ‖z n t‖ ≤ S.M := fun n =>
    bvp_bound h (hTge n) (hz n) (hz0 n) (hz1 n)
  have hcmp : ∀ n m, T n ≤ T m → ∀ t ∈ Icc (0 : ℝ) (T n),
      ‖z m t - z n t‖ ≤ 4 * S.M * Real.exp (-(μ / 2) * (T n - t)) := by
    intro n m hnm t ht
    have hn0 : 0 ≤ T n := hτ.trans (hTge n)
    have h1 := weighted h hn0 ((hz m).mono (Icc_subset_Icc le_rfl hnm)) (hz n)
      (hz0 m) (hz0 n) t ht
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    have h2 : ‖(z m (T n) - z n (T n)).1‖ ≤ S.M + S.M :=
      (norm_fst_le _).trans ((norm_sub_le _ _).trans
        (add_le_add (hzb m _ ⟨hn0, hnm⟩) (hzb n _ (right_mem_Icc.2 hn0))))
    linarith
  have hb : ∀ t : ℝ, Tendsto (fun n => 4 * S.M * Real.exp (-(μ / 2) * (T n - t)))
      atTop (𝓝 0) := fun t => by
    have h1 := ((tendsto_exp_shift (half_pos hμ) t).comp hTtop).const_mul (4 * S.M)
    rwa [mul_zero] at h1
  have hcauchy : ∀ t : ℝ, 0 ≤ t → CauchySeq fun n => z n t := by
    intro t ht
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    have h1 : ∀ᶠ n in atTop, t ≤ T n ∧
        4 * S.M * Real.exp (-(μ / 2) * (T n - t)) < ε / 2 :=
      (hTtop.eventually_ge_atTop t).and ((hb t).eventually_lt_const (half_pos hε))
    obtain ⟨N, hN⟩ := eventually_atTop.1 h1
    refine ⟨N, fun m hm n hn => ?_⟩
    have hmono : ∀ k, N ≤ k → T N ≤ T k := fun k hk =>
      add_le_add le_rfl (Nat.cast_le.2 hk)
    have htN : t ∈ Icc (0 : ℝ) (T N) := ⟨ht, (hN N le_rfl).1⟩
    have h2 := hcmp N m (hmono m hm) t htN
    have h3 := hcmp N n (hmono n hn) t htN
    have h4 := (hN N le_rfl).2
    rw [dist_eq_norm]
    have e : z m t - z n t = (z m t - z N t) - (z n t - z N t) := by abel
    rw [e]
    refine (norm_sub_le _ _).trans_lt ?_
    linarith
  set α : ℝ → E1 × E2 := fun t => limUnder atTop fun n => z n t with hαdef
  have hlim : ∀ t : ℝ, 0 ≤ t → Tendsto (fun n => z n t) atTop (𝓝 (α t)) := fun t ht =>
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hcauchy t ht))
  have hαz : ∀ n, ∀ t ∈ Icc (0 : ℝ) (T n),
      ‖α t - z n t‖ ≤ 4 * S.M * Real.exp (-(μ / 2) * (T n - t)) := by
    intro n t ht
    refine le_of_tendsto ((hlim t ht.1).sub_const (z n t)).norm ?_
    filter_upwards [eventually_ge_atTop n] with m hm
    exact hcmp n m (add_le_add le_rfl (Nat.cast_le.2 hm)) t ht
  have hαb : ∀ t ∈ Ici (0 : ℝ), ‖α t‖ ≤ S.M := by
    intro t ht
    refine le_of_tendsto (hlim t ht).norm ?_
    filter_upwards [hTtop.eventually_ge_atTop t] with n hn
    exact hzb n t ⟨ht, hn⟩
  have hunif : ∀ b : ℝ, TendstoUniformlyOn z α atTop (Icc 0 b) := by
    intro b
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    filter_upwards [hTtop.eventually_ge_atTop b, (hb b).eventually_lt_const hε] with n hn hsmall
    intro t ht
    rw [dist_eq_norm]
    refine lt_of_le_of_lt ((hαz n t ⟨ht.1, ht.2.trans hn⟩).trans ?_) hsmall
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have := mul_le_mul_of_nonneg_left ht.2 (half_pos hμ).le
    nlinarith
  have hzc : ∀ n b, b ≤ T n → ContinuousOn (z n) (Icc 0 b) := fun n b hbn t ht =>
    ((hz n) t ⟨ht.1, ht.2.trans hbn⟩).continuousWithinAt.mono (Icc_subset_Icc le_rfl hbn)
  have hαc : ∀ b : ℝ, ContinuousOn α (Icc 0 b) := by
    intro b
    refine (hunif b).continuousOn ?_
    filter_upwards [hTtop.eventually_ge_atTop b] with n hn
    exact hzc n b hn
  have hint : ∀ t : ℝ, 0 ≤ t → α t = α 0 + ∫ s in (0 : ℝ)..t, S.V (α s) := by
    intro t ht
    have hVα : ContinuousOn (fun s => S.V (α s)) (Icc 0 t) :=
      h.continuous_V.comp_continuousOn (hαc t)
    have h1 : Tendsto (fun n => z n t - z n 0) atTop
        (𝓝 (∫ s in (0 : ℝ)..t, S.V (α s))) := by
      set K := ‖S.A1‖ + ‖S.A2‖ + μ / 16 with hK
      have hK0 : 0 ≤ K := by positivity
      refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
      have hbound : Tendsto (fun n => K * (4 * S.M * Real.exp (-(μ / 2) * (T n - t))) * t)
          atTop (𝓝 0) := by
        have h2 := ((hb t).const_mul K).mul_const t
        rwa [mul_zero, zero_mul] at h2
      refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hbound
      filter_upwards [hTtop.eventually_ge_atTop t] with n hn
      have hVz : ContinuousOn (fun s => S.V (z n s)) (Icc 0 t) :=
        h.continuous_V.comp_continuousOn (hzc n t hn)
      have hftc : ∫ s in (0 : ℝ)..t, S.V (z n s) = z n t - z n 0 := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht (hzc n t hn)
          (fun s hs => ?_) (hVz.intervalIntegrable_of_Icc ht)
        have h3 := (hz n) s ⟨hs.1.le, (hs.2.le).trans hn⟩
        exact h3.hasDerivAt (Icc_mem_nhds hs.1 (hs.2.trans_le hn))
      rw [← hftc, ← intervalIntegral.integral_sub (hVz.intervalIntegrable_of_Icc ht)
        (hVα.intervalIntegrable_of_Icc ht)]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := K * (4 * S.M * Real.exp (-(μ / 2) * (T n - t)))) fun s hs => ?_).trans_eq ?_
      · rw [uIoc_of_le ht] at hs
        refine (h.V_sub_le _ _).trans (mul_le_mul_of_nonneg_left ?_ hK0)
        rw [norm_sub_rev]
        refine (hαz n s ⟨hs.1.le, hs.2.trans hn⟩).trans ?_
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        have := mul_le_mul_of_nonneg_left hs.2 (half_pos hμ).le
        nlinarith
      · rw [sub_zero, abs_of_nonneg ht]
    have h2 := tendsto_nhds_unique ((hlim t ht).sub (hlim 0 le_rfl)) h1
    rw [← h2]
    abel
  have hsol : S.Sol α (Ici 0) := by
    intro t ht
    set β : ℝ → E1 × E2 := fun s => α (max s 0) with hβ
    have hβc : Continuous β := by
      refine continuous_iff_continuousAt.2 fun s => ?_
      have h1 : ContinuousOn β (Icc (s - 1) (s + 1)) := by
        refine (hαc (max (s + 1) 0)).comp
          (continuous_id.max continuous_const).continuousOn fun u hu => ?_
        exact ⟨le_max_right _ _, max_le_max hu.2 le_rfl⟩
      exact h1.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
    have hVβ : Continuous fun s => S.V (β s) := h.continuous_V.comp hβc
    have hF : HasDerivAt (fun u => α 0 + ∫ s in (0 : ℝ)..u, S.V (β s)) (S.V (β t)) t :=
      (hVβ.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add _
    have heq : ∀ u ∈ Ici (0 : ℝ), α u = α 0 + ∫ s in (0 : ℝ)..u, S.V (β s) := by
      intro u hu
      rw [hint u hu]
      congr 1
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le hu] at hs
      change S.V (α s) = S.V (α (max s 0))
      rw [max_eq_left hs.1]
    have e : β t = α t := by
      change α (max t 0) = α t
      rw [max_eq_left ht]
    rw [← e]
    refine hF.hasDerivWithinAt.congr (fun u hu => heq u hu) (heq t ht)
  have hbdry : (α 0).2 = S.G1 (α 0).1 := by
    have h1 := (hlim 0 le_rfl).snd_nhds
    have h2 := (h.continuous_G1.tendsto _).comp (hlim 0 le_rfl).fst_nhds
    refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
    exact (hz0 n).symm
  have hdecay : ∀ n : ℕ, ∀ t : ℝ, n * (2 / μ) ≤ t → ‖α t‖ ≤ S.M / 2 ^ n := by
    intro n
    induction n with
    | zero =>
      intro t ht
      rw [pow_zero, div_one]
      rw [Nat.cast_zero, zero_mul] at ht
      exact hαb t ht
    | succ n ih =>
      intro t ht
      set a : ℝ := n * (2 / μ) with ha
      have ha0 : 0 ≤ a := mul_nonneg (Nat.cast_nonneg n) hτ
      have hat : a + 2 / μ ≤ t := by
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul] at ht
        exact ht
      have hat' : a ≤ t := le_trans (le_add_of_nonneg_right hτ) hat
      set R := S.M / 2 ^ n with hR
      have hR0 : 0 ≤ R := div_nonneg hM (by positivity)
      have hK : 0 ≤ μ / 16 * R := by positivity
      have hKμ : μ / 16 * R / μ = R / 16 := by
        have := hμ.ne'
        field_simp
        ring
      have hforced : ∀ b c : ℝ, a ≤ b → S.Forced (fun s => S.g (α s)) α (Icc b c) :=
        fun b c hab => hsol.mono fun s hs => (ha0.trans hab).trans hs.1
      have hk : ∀ s : ℝ, a ≤ s → ‖S.g (α s)‖ ≤ μ / 16 * R := fun s hs => by
        have h1 := h.hg (α s) 0
        rw [h.hg0, sub_zero, sub_zero] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (ih s hs) (by positivity))
      have hs2 : ‖(α t).2‖ ≤ R * (1 / 4) + R / 16 := by
        have h1 := stable_const h hK (hforced a t le_rfl) (fun s hs => hk s hs.1) t
          (right_mem_Icc.2 hat')
        rw [hKμ] at h1
        refine h1.trans (add_le_add (mul_le_mul ((norm_snd_le _).trans (ih a le_rfl)) ?_
          (Real.exp_pos _).le hR0) le_rfl)
        refine le_trans (Real.exp_le_exp.2 ?_) (exp_le_quarter hμ (le_refl (2 / μ)))
        have h2 : 2 / μ ≤ t - a := by linarith
        have := mul_le_mul_of_nonneg_left h2 hμ.le
        linarith
      have hu1 : ‖(α t).1‖ ≤ R / 16 := by
        have h1 : ∀ᶠ c in atTop, ‖(α t).1‖ ≤ S.M * Real.exp (-μ * (c - t)) + R / 16 := by
          filter_upwards [eventually_ge_atTop t] with c hc
          have h2 := unstable_const h hK (hforced t c hat') (fun s hs => hk s (hat'.trans hs.1))
            t (left_mem_Icc.2 hc)
          rw [hKμ] at h2
          refine h2.trans (add_le_add (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) le_rfl)
          exact (norm_fst_le _).trans (hαb c ((ha0.trans hat').trans hc))
        have h3 : Tendsto (fun c => S.M * Real.exp (-μ * (c - t)) + R / 16) atTop
            (𝓝 (S.M * 0 + R / 16)) :=
          ((tendsto_exp_shift hμ t).const_mul _).add_const _
        rw [mul_zero, zero_add] at h3
        exact ge_of_tendsto h3 h1
      have e : S.M / 2 ^ (n + 1) = R / 2 := by
        rw [hR, pow_succ, div_div]
      rw [e, Prod.norm_def]
      exact max_le (by linarith) (by linarith)
  have htend : Tendsto α atTop (𝓝 0) := by
    refine Metric.tendsto_atTop.2 fun ε hε => ?_
    have h1 : Tendsto (fun n : ℕ => S.M / 2 ^ n) atTop (𝓝 0) := by
      have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).const_mul S.M
      rw [mul_zero] at h2
      refine h2.congr fun n => ?_
      rw [div_pow, one_pow, mul_one_div]
    obtain ⟨n, hn⟩ := (h1.eventually_lt_const hε).exists
    refine ⟨n * (2 / μ), fun t ht => ?_⟩
    rw [dist_zero_right]
    exact (hdecay n t ht).trans_lt hn
  refine ⟨α, hsol, hbdry, hαb, htend, fun x hx hx0 hxb t ht => ?_⟩
  obtain ⟨N, hN⟩ := isBounded_iff_forall_norm_le.1 hxb
  have h1 : ∀ᶠ c in atTop,
      ‖x t - α t‖ ≤ 2 * (N + S.M) * Real.exp (-(μ / 2) * (c - t)) := by
    filter_upwards [eventually_ge_atTop t] with c hc
    have hc0 : 0 ≤ c := le_trans ht hc
    have h2 := weighted h hc0 (hx.mono Icc_subset_Ici_self) (hsol.mono Icc_subset_Ici_self)
      hx0 hbdry t ⟨ht, hc⟩
    refine h2.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    have h3 : ‖(x c - α c).1‖ ≤ N + S.M :=
      (norm_fst_le _).trans ((norm_sub_le _ _).trans
        (add_le_add (hN _ (mem_image_of_mem x (show c ∈ Ici (0 : ℝ) from hc0)))
          (hαb c hc0)))
    linarith
  have h2 : Tendsto (fun c => 2 * (N + S.M) * Real.exp (-(μ / 2) * (c - t))) atTop (𝓝 0) := by
    have h3 := (tendsto_exp_shift (half_pos hμ) t).const_mul (2 * (N + S.M))
    rwa [mul_zero] at h3
  have h3 : ‖x t - α t‖ ≤ 0 := ge_of_tendsto h2 h1
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h3)

end Existence

end Sys

/-! ### The statement -/

open Sys in
set_option maxHeartbeats 800000 in
theorem proved :
    ∀ μ : ℝ, 0 < μ → ∃ (ε : ℝ≥0) (T0 : ℝ), 0 < ε ∧ 0 < T0 ∧
      ∀ (E1 E2 : Type) [NormedAddCommGroup E1] [InnerProductSpace ℝ E1] [FiniteDimensional ℝ E1]
        [NormedAddCommGroup E2] [InnerProductSpace ℝ E2] [FiniteDimensional ℝ E2]
        (A1 : E1 →L[ℝ] E1) (A2 : E2 →L[ℝ] E2),
        (∀ v : E1, μ * ‖v‖ ^ 2 ≤ inner (𝕜 := ℝ) (A1 v) v) →
        (∀ w : E2, inner (𝕜 := ℝ) (A2 w) w ≤ -(μ * ‖w‖ ^ 2)) →
      ∀ (g V : E1 × E2 → E1 × E2), LipschitzWith ε g → g 0 = 0 →
        (∀ y, V y = (A1 y.1, A2 y.2) + g y) →
      ∀ (G1 : E1 → E2) (G2 : E2 → E1), LipschitzWith 1 G1 → LipschitzWith 1 G2 →
      ∃ (α β : ℝ → E1 × E2) (z : ℝ → ℝ → E1 × E2),
        ((∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt α (V (α t)) (Ici 0) t) ∧
          (α 0).2 = G1 (α 0).1 ∧ Tendsto α atTop (𝓝 0) ∧
          ∀ x : ℝ → E1 × E2, (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (V (x t)) (Ici 0) t) →
            (x 0).2 = G1 (x 0).1 → Bornology.IsBounded (x '' Ici 0) → EqOn x α (Ici 0)) ∧
        ((∀ t ∈ Iic (0 : ℝ), HasDerivWithinAt β (V (β t)) (Iic 0) t) ∧
          (β 0).1 = G2 (β 0).2 ∧ Tendsto β atBot (𝓝 0) ∧
          ∀ x : ℝ → E1 × E2, (∀ t ∈ Iic (0 : ℝ), HasDerivWithinAt x (V (x t)) (Iic 0) t) →
            (x 0).1 = G2 (x 0).2 → Bornology.IsBounded (x '' Iic 0) → EqOn x β (Iic 0)) ∧
        (∀ T : ℝ, T0 ≤ T →
          (∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt (z T) (V (z T t)) (Icc 0 T) t) ∧
          (z T 0).2 = G1 (z T 0).1 ∧ (z T T).1 = G2 (z T T).2 ∧
          (∀ t ∈ Icc (0 : ℝ) T, ‖z T t‖ ≤ 4 * (‖G1 0‖ + ‖G2 0‖)) ∧
          ∀ x : ℝ → E1 × E2, (∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt x (V (x t)) (Icc 0 T) t) →
            (x 0).2 = G1 (x 0).1 → (x T).1 = G2 (x T).2 → EqOn x (z T) (Icc 0 T)) ∧
        ContinuousOn (fun T => z T 0) (Ici T0) ∧
        ∀ η : ℝ, 0 < η → ∃ T1 : ℝ, ∀ T : ℝ, T1 ≤ T → ∀ t ∈ Icc (0 : ℝ) (T / 2),
          ‖z T t - α t‖ ≤ η ∧ ‖z T (T - t) - β (-t)‖ ≤ η := by
  intro μ hμ
  refine ⟨(μ / 16).toNNReal, 2 / μ, Real.toNNReal_pos.2 (by positivity), by positivity, ?_⟩
  intro E1 E2 _ _ _ _ _ _ A1 A2 hA1 hA2 g V hg hg0 hV G1 G2 hG1 hG2
  set S : Sys E1 E2 := ⟨A1, A2, g, G1, G2⟩ with hS
  have hVS : V = S.V := funext hV
  have h : S.Hyp μ :=
    { pos := hμ
      hA1 := hA1
      hA2 := hA2
      hg := fun x y => by
        have h1 := hg.dist_le_mul x y
        rwa [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)] at h1
      hg0 := hg0
      hG1 := fun x y => by
        have h1 := hG1.dist_le_mul x y
        rwa [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul] at h1
      hG2 := fun x y => by
        have h1 := hG2.dist_le_mul x y
        rwa [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul] at h1 }
  have hM4 : S.M ≤ 4 * (‖G1 0‖ + ‖G2 0‖) := by
    change 2 * (‖G1 0‖ + ‖G2 0‖) ≤ 4 * (‖G1 0‖ + ‖G2 0‖)
    have : 0 ≤ ‖G1 0‖ + ‖G2 0‖ := by positivity
    linarith
  have hM : 0 ≤ S.M := by
    unfold Sys.M
    positivity
  obtain ⟨α, hα, hα0, hαb, hαt, hαu⟩ := half_line h
  obtain ⟨γ, hγ, hγ0, hγb, hγt, hγu⟩ := half_line h.swap
  have hex : ∀ T : ℝ, ∃ z : ℝ → E1 × E2, 2 / μ ≤ T → S.Sol z (Icc 0 T) ∧
      (z 0).2 = S.G1 (z 0).1 ∧ (z T).1 = S.G2 (z T).2 := by
    intro T
    by_cases hT : 2 / μ ≤ T
    · obtain ⟨z, hz⟩ := exists_bvp h hT
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun h' => absurd h' hT⟩
  choose z hz using hex
  set β : ℝ → E1 × E2 := fun t => (γ (0 - t)).swap with hβ
  have hτ : 0 ≤ 2 / μ := div_nonneg zero_le_two hμ.le
  rw [hVS]
  refine ⟨α, β, z, ⟨hα, hα0, hαt, fun x hx h0 hb => hαu x hx h0 hb⟩,
    ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · have hmaps : MapsTo (fun t => (0 : ℝ) - t) (Iic 0) (Ici 0) := fun t ht => by
      change (0 : ℝ) ≤ 0 - t
      have : t ≤ 0 := ht
      linarith
    exact reverse (S := S.swap) (S' := S) swap_V' hγ 0 hmaps
  · change (γ (0 - 0)).swap.1 = S.G2 (γ (0 - 0)).swap.2
    rw [sub_zero]
    exact hγ0
  · have h1 : Tendsto (fun t : ℝ => γ (0 - t)) atBot (𝓝 0) := by
      simp only [zero_sub]
      exact hγt.comp tendsto_neg_atBot_atTop
    have h2 := (continuous_swap.tendsto (0 : E2 × E1)).comp h1
    exact h2
  · intro x hx h0 hb t ht
    have hmaps : MapsTo (fun t => (0 : ℝ) - t) (Ici 0) (Iic 0) := fun t ht => by
      change (0 : ℝ) - t ≤ 0
      have : 0 ≤ t := ht
      linarith
    have hy := reverse (S := S) (S' := S.swap) swap_V (x := x) hx 0 hmaps
    have hy0 : ((x (0 - 0)).swap).2 = S.swap.G1 ((x (0 - 0)).swap).1 := by
      rw [sub_zero]
      exact h0
    have hyb : Bornology.IsBounded ((fun t => (x (0 - t)).swap) '' Ici 0) := by
      obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hb
      refine isBounded_iff_forall_norm_le.2 ⟨C, ?_⟩
      rintro _ ⟨s, hs, rfl⟩
      change ‖(x (0 - s)).swap‖ ≤ C
      rw [norm_swap]
      exact hC _ (mem_image_of_mem x (hmaps hs))
    have h1 := hγu _ hy hy0 hyb (show 0 - t ∈ Ici (0 : ℝ) from by
      change (0 : ℝ) ≤ 0 - t
      have : t ≤ 0 := ht
      linarith)
    have h2 : (x t).swap = γ (0 - t) := by
      have e : (0 : ℝ) - (0 - t) = t := by ring
      change (x (0 - (0 - t))).swap = γ (0 - t) at h1
      rwa [e] at h1
    change x t = (γ (0 - t)).swap
    rw [← h2, Prod.swap_swap]
  · intro T hT
    obtain ⟨h1, h2, h3⟩ := hz T hT
    refine ⟨h1, h2, h3, fun t ht => (bvp_bound h hT h1 h2 h3 t ht).trans hM4, ?_⟩
    intro x hx hx0 hx1 t ht
    have h4 := two_point h hT hx h1 t ht
    have e0 : ((x 0).2 - S.G1 (x 0).1) - ((z T 0).2 - S.G1 (z T 0).1) = 0 := by
      have a : (x 0).2 = S.G1 (x 0).1 := hx0
      rw [a, h2, sub_self, sub_self, sub_zero]
    have e1 : ((x T).1 - S.G2 (x T).2) - ((z T T).1 - S.G2 (z T T).2) = 0 := by
      have a : (x T).1 = S.G2 (x T).2 := hx1
      rw [a, h3, sub_self, sub_self, sub_zero]
    rw [e0, e1, norm_zero, norm_zero, add_zero, mul_zero] at h4
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h4)
  · set L := (‖A1‖ + ‖A2‖ + μ / 16) * S.M with hL
    have hL0 : 0 ≤ L := mul_nonneg (by positivity) hM
    have hkey : ∀ T T' : ℝ, 2 / μ ≤ T → T ≤ T' → ‖z T' 0 - z T 0‖ ≤ 4 * L * (T' - T) := by
      intro T T' hT hTT'
      have hT' : 2 / μ ≤ T' := hT.trans hTT'
      have hT0 : 0 ≤ T := hτ.trans hT
      obtain ⟨h1, h2, h3⟩ := hz T hT
      obtain ⟨k1, k2, k3⟩ := hz T' hT'
      have hb := bvp_bound h hT' k1 k2 k3
      have hlip : ‖z T' T' - z T' T‖ ≤ L * (T' - T) := by
        have hsub : Icc T T' ⊆ Icc 0 T' := Icc_subset_Icc hT0 le_rfl
        refine norm_image_sub_le_of_norm_deriv_le_segment' (f' := fun s => S.V (z T' s))
          (fun s hs => (k1 s (hsub hs)).mono hsub) (fun s hs => ?_) T' (right_mem_Icc.2 hTT')
        have h5 := h.V_sub_le (z T' s) 0
        rw [h.V_zero, sub_zero, sub_zero] at h5
        exact h5.trans (mul_le_mul_of_nonneg_left (hb s (hsub ⟨hs.1, hs.2.le⟩))
          (by positivity))
      have h4 := two_point h hT (k1.mono (Icc_subset_Icc le_rfl hTT')) h1 0
        (left_mem_Icc.2 hT0)
      have e0 : ((z T' 0).2 - S.G1 (z T' 0).1) - ((z T 0).2 - S.G1 (z T 0).1) = 0 := by
        rw [k2, h2, sub_self, sub_self, sub_zero]
      have e1 : ((z T' T).1 - S.G2 (z T' T).2) - ((z T T).1 - S.G2 (z T T).2)
          = (z T' T - z T' T').1 + (S.G2 (z T' T').2 - S.G2 (z T' T).2) := by
        rw [h3, sub_self, sub_zero, Prod.fst_sub, ← k3]
        abel
      have h6 : ‖(z T' T - z T' T').1 + (S.G2 (z T' T').2 - S.G2 (z T' T).2)‖
          ≤ 2 * (L * (T' - T)) := by
        have a1 : ‖(z T' T - z T' T').1‖ ≤ L * (T' - T) := by
          refine (norm_fst_le _).trans ?_
          rw [norm_sub_rev]
          exact hlip
        have a2 : ‖S.G2 (z T' T').2 - S.G2 (z T' T).2‖ ≤ L * (T' - T) := by
          refine (h.hG2 _ _).trans ?_
          rw [← Prod.snd_sub]
          exact (norm_snd_le _).trans hlip
        refine (norm_add_le _ _).trans ?_
        linarith
      rw [e0, e1, norm_zero, zero_add] at h4
      linarith
    refine LipschitzOnWith.continuousOn (K := (4 * L).toNNReal)
      (LipschitzOnWith.of_dist_le_mul fun T hT T' hT' => ?_)
    rw [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
    rcases le_total T T' with hle | hle
    · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle)]
      exact hkey T T' hT hle
    · rw [abs_of_nonneg (sub_nonneg.2 hle)]
      exact hkey T' T hT' hle
  · intro η hη
    have h1 : Tendsto (fun T : ℝ => 4 * S.M * Real.exp (-(μ / 4) * (T - 0))) atTop (𝓝 0) := by
      have h2 := (tendsto_exp_shift (r := μ / 4) (by positivity) 0).const_mul (4 * S.M)
      rwa [mul_zero] at h2
    obtain ⟨T1, hT1⟩ := eventually_atTop.1
      ((h1.eventually_lt_const hη).and (eventually_ge_atTop (2 / μ)))
    refine ⟨T1, fun T hTT t ht => ?_⟩
    obtain ⟨hsmall, hT⟩ := hT1 T hTT
    rw [sub_zero] at hsmall
    have hT0 : 0 ≤ T := hτ.trans hT
    have htT : t ∈ Icc (0 : ℝ) T := ⟨ht.1, ht.2.trans (by linarith)⟩
    obtain ⟨h2, h3, h4⟩ := hz T hT
    have hzb := bvp_bound h hT h2 h3 h4
    have hexp : Real.exp (-(μ / 2) * (T - t)) ≤ Real.exp (-(μ / 4) * T) := by
      refine Real.exp_le_exp.2 ?_
      have h5 : T / 2 ≤ T - t := by
        have := ht.2
        linarith
      have := mul_le_mul_of_nonneg_left h5 (half_pos hμ).le
      linarith
    have hfin : ∀ a : ℝ, a ≤ 2 * S.M →
        2 * a * Real.exp (-(μ / 2) * (T - t)) ≤ η := by
      intro a ha
      refine le_trans ?_ hsmall.le
      exact mul_le_mul (by linarith) hexp (Real.exp_pos _).le (by positivity)
    have h0T : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT0
    have hTm : T ∈ Icc (0 : ℝ) T := right_mem_Icc.2 hT0
    constructor
    · have h5 := weighted h hT0 h2 (hα.mono Icc_subset_Ici_self) h3 hα0 t htT
      refine h5.trans (hfin _ ?_)
      refine (norm_fst_le _).trans ((norm_sub_le _ _).trans ?_)
      have a1 := hzb T hTm
      have a2 := hαb T hT0
      linarith
    · have hmaps : MapsTo (fun s => T - s) (Icc 0 T) (Icc 0 T) := fun s hs =>
        ⟨sub_nonneg.2 hs.2, sub_le_self _ hs.1⟩
      have hy := reverse (S := S) (S' := S.swap) swap_V (x := z T) h2 T hmaps
      have hy0 : ((z T (T - 0)).swap).2 = S.swap.G1 ((z T (T - 0)).swap).1 := by
        rw [sub_zero]
        exact h4
      have h5 := weighted h.swap hT0 hy (hγ.mono Icc_subset_Ici_self) hy0 hγ0 t htT
      have e : z T (T - t) - β (-t) = ((z T (T - t)).swap - γ t).swap := by
        have e0 : (0 : ℝ) - -t = t := by ring
        change z T (T - t) - (γ (0 - -t)).swap = _
        rw [e0]
        rfl
      rw [e, norm_swap]
      refine h5.trans (hfin _ ?_)
      refine (norm_fst_le _).trans ((norm_sub_le _ _).trans ?_)
      have a1 : ‖(z T (T - T)).swap‖ ≤ S.M := by
        rw [norm_swap, sub_self]
        exact hzb 0 h0T
      have a2 : ‖γ T‖ ≤ S.M := (hγb T hT0).trans_eq M_swap
      linarith

end ImplicitAtlas.Impl.Full.MC.BrokenPairAtlas.Glue.Local
