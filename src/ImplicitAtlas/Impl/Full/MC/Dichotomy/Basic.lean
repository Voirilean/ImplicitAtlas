import Mathlib

/-!
# Decaying solutions of an asymptotically hyperbolic linear system

If `B t` tends to the diagonal hyperbolic operator with `k` stable and `m` unstable directions,
the initial values of the solutions of `w' = B t w` which tend to `0` form a subspace of
dimension `k`.

Global solutions are built by the Picard series.  The dimension count uses the cone argument:
far out, `|y|² - |x|²` is monotone along solutions, which bounds the dimension above, and a
compactness argument on solutions with `y (T + n) = 0` bounds it below (Coppel, *Dichotomies in
Stability Theory*, Lecture 4).
-/

open Set Filter Topology
open scoped NNReal

namespace ImplicitAtlas.Impl.Full.MC.Dichotomy

noncomputable section

/-! ### Global solutions of a linear system -/

section LinearODE

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (B : ℝ → E →L[ℝ] E)

/-- The terms of the Picard series. -/
def picard (v : E) : ℕ → ℝ → E
  | 0 => fun _ => v
  | n+1 => fun t => ∫ s in (0:ℝ)..t, B s (picard v n s)

/-- The solution with value `v` at time `0`. -/
def sol (v : E) (t : ℝ) : E := ∑' n, picard B v n t

variable {B} (hB : Continuous B)
include hB

theorem continuous_picard (v : E) (n : ℕ) : Continuous (picard B v n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have h : Continuous fun s => B s (picard B v n s) := hB.clm_apply ih
    exact intervalIntegral.continuous_primitive (fun a b => h.intervalIntegrable a b) 0

theorem bound_B (N : ℝ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℝ, |s| ≤ N → ‖B s‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -N) (b := N)).exists_bound_of_continuousOn
    hB.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun s hs => ?_⟩
  exact (hM s (abs_le.mp hs)).trans (le_max_left _ _)

theorem norm_picard_le (v : E) {M N : ℝ} (hM0 : 0 ≤ M) (hM : ∀ s : ℝ, |s| ≤ N → ‖B s‖ ≤ M) :
    ∀ (n : ℕ) (t : ℝ), |t| ≤ N → ‖picard B v n t‖ ≤ ‖v‖ * (M * |t|)^n / n.factorial := by
  intro n
  induction n with
  | zero => intro t _; simp [picard]
  | succ n ih =>
    intro t ht
    have key : ∀ T : ℝ, 0 ≤ T → ∀ f : ℝ → E,
        (∀ s : ℝ, 0 ≤ s → s ≤ T → ‖f s‖ ≤ M * (‖v‖ * (M * s)^n / n.factorial)) →
        ‖∫ s in (0:ℝ)..T, f s‖ ≤ ‖v‖ * (M * T)^(n+1) / (n+1).factorial := by
      intro T hT f hf
      have hg : Continuous fun s : ℝ => M * (‖v‖ * (M * s)^n / n.factorial) := by fun_prop
      have hint : (∫ s in (0:ℝ)..T, M * (‖v‖ * (M * s)^n / n.factorial)) =
          ‖v‖ * (M * T)^(n+1) / (n+1).factorial := by
        have e : (fun s : ℝ => M * (‖v‖ * (M * s)^n / n.factorial)) =
            fun s => (M * ‖v‖ * M^n / n.factorial) * s^n := by
          funext s; rw [mul_pow]; ring
        rw [e, intervalIntegral.integral_const_mul, integral_pow, Nat.factorial_succ,
          Nat.cast_mul, mul_pow, zero_pow (Nat.succ_ne_zero n), sub_zero]
        have h1 : ((n.factorial : ℕ) : ℝ) ≠ 0 := by positivity
        have h2 : ((n:ℝ) + 1) ≠ 0 := by positivity
        push_cast
        field_simp
        ring
      refine (intervalIntegral.norm_integral_le_of_norm_le ?_
        (hg.intervalIntegrable 0 T)).trans (le_of_eq ?_)
      · rw [Set.uIoc_of_le hT]
        exact (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr
          (Filter.Eventually.of_forall fun s hs => hf s hs.1.le hs.2)
      · rw [hint]
        exact abs_of_nonneg (by positivity)
    have hstep : ∀ s : ℝ, |s| ≤ |t| →
        ‖B s (picard B v n s)‖ ≤ M * (‖v‖ * (M * |s|)^n / n.factorial) := by
      intro s hs
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (hM s (hs.trans ht)) (ih s (hs.trans ht)) (norm_nonneg _) hM0)
    show ‖∫ s in (0:ℝ)..t, B s (picard B v n s)‖ ≤ _
    rcases le_total 0 t with h0 | h0
    · rw [abs_of_nonneg h0]
      refine key t h0 _ fun s hs0 hst => ?_
      have := hstep s (by rw [abs_of_nonneg hs0, abs_of_nonneg h0]; exact hst)
      rwa [abs_of_nonneg hs0] at this
    · rw [abs_of_nonpos h0]
      have e : (∫ u in (0:ℝ)..(-t), B (-u) (picard B v n (-u))) =
          ∫ s in t..(0:ℝ), B s (picard B v n s) := by
        rw [intervalIntegral.integral_comp_neg (fun s => B s (picard B v n s)), neg_neg, neg_zero]
      rw [intervalIntegral.integral_symm, norm_neg, ← e]
      refine key (-t) (neg_nonneg.mpr h0) _ fun s hs0 hst => ?_
      have := hstep (-s) (by rw [abs_neg, abs_of_nonneg hs0, abs_of_nonpos h0]; exact hst)
      rwa [abs_neg, abs_of_nonneg hs0] at this

theorem picard_bounds (v : E) (N : ℝ) : ∃ M : ℝ, 0 ≤ M ∧ (∀ s : ℝ, |s| ≤ N → ‖B s‖ ≤ M) ∧
    Summable (fun n : ℕ => ‖v‖ * (M * N)^n / n.factorial) ∧
    ∀ (n : ℕ) (t : ℝ), |t| ≤ N → ‖picard B v n t‖ ≤ ‖v‖ * (M * N)^n / n.factorial := by
  obtain ⟨M, hM0, hM⟩ := bound_B hB N
  refine ⟨M, hM0, hM, ?_, fun n t ht => (norm_picard_le hB v hM0 hM n t ht).trans ?_⟩
  · simpa only [mul_div_assoc] using (Real.summable_pow_div_factorial (M * N)).mul_left ‖v‖
  · gcongr

theorem summable_picard (v : E) (t : ℝ) : Summable fun n => picard B v n t := by
  obtain ⟨M, -, -, hs, hb⟩ := picard_bounds hB v |t|
  exact Summable.of_norm_bounded _ hs fun n => hb n t le_rfl

theorem continuous_sol (v : E) : Continuous (sol B v) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  obtain ⟨M, -, -, hs, hb⟩ := picard_bounds hB v (|t| + 1)
  have h : ContinuousOn (sol B v) (Icc (-(|t|+1)) (|t|+1)) :=
    continuousOn_tsum (fun n => (continuous_picard hB v n).continuousOn) hs
      fun n s hs' => hb n s (abs_le.mpr hs')
  refine h.continuousAt (Icc_mem_nhds ?_ ?_)
  · have := neg_abs_le t; linarith
  · have := le_abs_self t; linarith

theorem sol_integral (v : E) (t : ℝ) :
    sol B v t = v + ∫ s in (0:ℝ)..t, B s (sol B v s) := by
  obtain ⟨M, hM0, hM, hs, hb⟩ := picard_bounds hB v |t|
  have habs : ∀ s ∈ Set.uIoc (0:ℝ) t, |s| ≤ |t| := by
    intro s hs'
    rcases Set.mem_uIoc.mp hs' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_pos h1]; exact h2.trans (le_abs_self t)
    · rw [abs_of_nonpos h2, abs_of_nonpos (h1.le.trans h2)]; linarith
  have h : HasSum (fun n => ∫ s in (0:ℝ)..t, B s (picard B v n s))
      (∫ s in (0:ℝ)..t, B s (sol B v s)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n _ => M * (‖v‖ * (M * |t|)^n / n.factorial))
      (fun n => (hB.clm_apply (continuous_picard hB v n)).aestronglyMeasurable)
      (fun n => Filter.Eventually.of_forall fun s hs' => ?_)
      (Filter.Eventually.of_forall fun s _ => hs.mul_left M)
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun s _ => (summable_picard hB v s).hasSum.mapL (B s))
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (hM s (habs s hs')) (hb n s (habs s hs')) (norm_nonneg _) hM0)
  have e := tsum_eq_zero_add (summable_picard hB v t)
  rw [← h.tsum_eq]
  exact e

theorem sol_zero (v : E) : sol B v 0 = v := by
  rw [sol_integral hB v 0, intervalIntegral.integral_same, add_zero]

theorem hasDerivAt_sol (v : E) (t : ℝ) : HasDerivAt (sol B v) (B t (sol B v t)) t := by
  have h : Continuous fun s => B s (sol B v s) := hB.clm_apply (continuous_sol hB v)
  have e : sol B v = fun u => v + ∫ s in (0:ℝ)..u, B s (sol B v s) :=
    funext (sol_integral hB v)
  have d := ((h.integral_hasStrictDerivAt 0 t).hasDerivAt).const_add v
  rw [← e] at d
  exact d

theorem sol_unique {w z : ℝ → E} (hw : ∀ t, HasDerivAt w (B t (w t)) t)
    (hz : ∀ t, HasDerivAt z (B t (z t)) t) (t0 : ℝ) (h : w t0 = z t0) : w = z := by
  funext t
  set N := |t0| + |t| + 1 with hN
  obtain ⟨M, hM0, hM⟩ := bound_B hB N
  have h0 : t0 ∈ Ioo (-N) N := by
    have h1 := neg_abs_le t0
    have h2 := le_abs_self t0
    have h3 := abs_nonneg t
    constructor <;> linarith
  have ht : t ∈ Ioo (-N) N := by
    have h1 := neg_abs_le t
    have h2 := le_abs_self t
    have h3 := abs_nonneg t0
    constructor <;> linarith
  let K : ℝ≥0 := Real.toNNReal M
  let U : ℝ → Set E := fun s => {_x | |s| ≤ N}
  have hv : ∀ s : ℝ, LipschitzOnWith K (fun x => B s x) (U s) := by
    intro s x hx y _
    have hs : |s| ≤ N := hx
    refine (B s).lipschitz.weaken ?_ x y
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal M hM0]
    exact hM s hs
  have hU : ∀ s ∈ Ioo (-N) N, ∀ x : E, x ∈ U s := fun s hs _ => abs_le.mpr ⟨hs.1.le, hs.2.le⟩
  exact ODE_solution_unique_of_mem_Ioo (v := fun s x => B s x) (s := U) (K := K)
    (fun s _ => hv s) h0 (fun s hs => ⟨hw s, hU s hs _⟩) (fun s hs => ⟨hz s, hU s hs _⟩) h ht

theorem sol_add (v v' : E) (t : ℝ) : sol B (v + v') t = sol B v t + sol B v' t := by
  have h := sol_unique hB (w := sol B (v + v')) (z := fun s => sol B v s + sol B v' s)
    (hasDerivAt_sol hB _)
    (fun s => by
      rw [map_add]
      exact (hasDerivAt_sol hB v s).add (hasDerivAt_sol hB v' s))
    0 (by simp only [sol_zero hB])
  exact congrFun h t

theorem sol_smul (c : ℝ) (v : E) (t : ℝ) : sol B (c • v) t = c • sol B v t := by
  have h := sol_unique hB (w := sol B (c • v)) (z := fun s => c • sol B v s)
    (hasDerivAt_sol hB _)
    (fun s => by
      rw [map_smul]
      exact (hasDerivAt_sol hB v s).const_smul c)
    0 (by simp only [sol_zero hB])
  exact congrFun h t

/-- The time `t` map of the linear flow. -/
def flow (t : ℝ) : E →ₗ[ℝ] E where
  toFun v := sol B v t
  map_add' v v' := sol_add hB v v' t
  map_smul' c v := sol_smul hB c v t

theorem flow_injective (t : ℝ) : Function.Injective (flow hB t) := by
  refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
  have h := sol_unique hB (w := sol B v) (z := fun _ => (0:E)) (hasDerivAt_sol hB v)
    (fun s => by rw [map_zero]; exact hasDerivAt_const _ _) t hv
  have := congrFun h 0
  rwa [sol_zero hB] at this

end LinearODE

/-! ### The cone argument -/

section Cone

variable {k m : ℕ}

/-- Squared Euclidean norm of the stable component. -/
def Nx (z : (Fin k → ℝ) × (Fin m → ℝ)) : ℝ := ∑ i, z.1 i ^ 2

/-- Squared Euclidean norm of the unstable component. -/
def Ny (z : (Fin k → ℝ) × (Fin m → ℝ)) : ℝ := ∑ j, z.2 j ^ 2

theorem Nx_nonneg (z : (Fin k → ℝ) × (Fin m → ℝ)) : 0 ≤ Nx z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem Ny_nonneg (z : (Fin k → ℝ) × (Fin m → ℝ)) : 0 ≤ Ny z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem continuous_Nx : Continuous (Nx : (Fin k → ℝ) × (Fin m → ℝ) → ℝ) := by
  unfold Nx
  fun_prop

theorem continuous_Ny : Continuous (Ny : (Fin k → ℝ) × (Fin m → ℝ) → ℝ) := by
  unfold Ny
  fun_prop

theorem norm_sq_le (z : (Fin k → ℝ) × (Fin m → ℝ)) : ‖z‖ ^ 2 ≤ Nx z + Ny z := by
  have h1 : ‖z.1‖ ≤ Real.sqrt (Nx z) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i => z.1 i ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  have h2 : ‖z.2‖ ≤ Real.sqrt (Ny z) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun j => ?_
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j => z.2 j ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
  have h3 : ‖z.1‖ ^ 2 ≤ Nx z := by
    have := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rwa [Real.sq_sqrt (Nx_nonneg z)] at this
  have h4 : ‖z.2‖ ^ 2 ≤ Ny z := by
    have := pow_le_pow_left₀ (norm_nonneg _) h2 2
    rwa [Real.sq_sqrt (Ny_nonneg z)] at this
  have hx := Nx_nonneg z
  have hy := Ny_nonneg z
  rw [Prod.norm_def]
  rcases le_total ‖z.1‖ ‖z.2‖ with h | h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; linarith

theorem Ny_eq_zero {y : Fin m → ℝ} (h : Ny ((0 : Fin k → ℝ), y) ≤ 0) : y = 0 := by
  have h0 : Ny ((0 : Fin k → ℝ), y) = 0 := le_antisymm h (Ny_nonneg _)
  funext j
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (y j))).mp h0 j
    (Finset.mem_univ j)
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this

theorem hasDerivAt_Nx {w : ℝ → (Fin k → ℝ) × (Fin m → ℝ)} {w' : (Fin k → ℝ) × (Fin m → ℝ)}
    {t : ℝ} (hw : HasDerivAt w w' t) :
    HasDerivAt (fun s => Nx (w s)) (∑ i, 2 * (w t).1 i * w'.1 i) t := by
  have h1 : HasDerivAt (fun s => (w s).1) w'.1 t :=
    (ContinuousLinearMap.fst ℝ (Fin k → ℝ) (Fin m → ℝ)).hasFDerivAt.comp_hasDerivAt t hw
  refine HasDerivAt.sum fun i _ => ?_
  have := (hasDerivAt_pi.mp h1 i).pow 2
  simpa using this

theorem hasDerivAt_Ny {w : ℝ → (Fin k → ℝ) × (Fin m → ℝ)} {w' : (Fin k → ℝ) × (Fin m → ℝ)}
    {t : ℝ} (hw : HasDerivAt w w' t) :
    HasDerivAt (fun s => Ny (w s)) (∑ j, 2 * (w t).2 j * w'.2 j) t := by
  have h1 : HasDerivAt (fun s => (w s).2) w'.2 t :=
    (ContinuousLinearMap.snd ℝ (Fin k → ℝ) (Fin m → ℝ)).hasFDerivAt.comp_hasDerivAt t hw
  refine HasDerivAt.sum fun j _ => ?_
  have := (hasDerivAt_pi.mp h1 j).pow 2
  simpa using this

/-- The estimates of the two energies for a small perturbation of the diagonal system. -/
theorem energy_bounds (a : Fin k → ℝ) (b : Fin m → ℝ) {μ ε : ℝ} (ha : ∀ i, μ ≤ a i)
    (hb : ∀ j, μ ≤ b j) (hε : 0 ≤ ε) (z w' : (Fin k → ℝ) × (Fin m → ℝ))
    (herr : ‖w' - ((fun i => -(a i) * z.1 i), (fun j => b j * z.2 j))‖ ≤ ε * ‖z‖) :
    ∑ i, 2 * z.1 i * w'.1 i ≤ -(2 * μ) * Nx z + 2 * k * ε * (Nx z + Ny z) ∧
      2 * μ * Ny z - 2 * m * ε * (Nx z + Ny z) ≤ ∑ j, 2 * z.2 j * w'.2 j := by
  set r := w' - ((fun i => -(a i) * z.1 i), (fun j => b j * z.2 j)) with hr
  have hz2 := norm_sq_le z
  have hr1 : ∀ i, |r.1 i| ≤ ε * ‖z‖ := fun i => by
    rw [← Real.norm_eq_abs]
    exact ((norm_le_pi_norm r.1 i).trans (norm_fst_le r)).trans herr
  have hr2 : ∀ j, |r.2 j| ≤ ε * ‖z‖ := fun j => by
    rw [← Real.norm_eq_abs]
    exact ((norm_le_pi_norm r.2 j).trans (norm_snd_le r)).trans herr
  have hx1 : ∀ i, |z.1 i| ≤ ‖z‖ := fun i => by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm z.1 i).trans (norm_fst_le z)
  have hy1 : ∀ j, |z.2 j| ≤ ‖z‖ := fun j => by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm z.2 j).trans (norm_snd_le z)
  have hprod : ∀ u v : ℝ, |u| ≤ ‖z‖ → |v| ≤ ε * ‖z‖ → |u * v| ≤ ε * (Nx z + Ny z) := by
    intro u v hu hv
    rw [abs_mul]
    refine (mul_le_mul hu hv (abs_nonneg _) (norm_nonneg _)).trans ?_
    have e : ‖z‖ * (ε * ‖z‖) = ε * ‖z‖ ^ 2 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hz2 hε
  have hw1 : ∀ i, w'.1 i = -(a i) * z.1 i + r.1 i := fun i => by
    rw [hr]; simp
  have hw2 : ∀ j, w'.2 j = b j * z.2 j + r.2 j := fun j => by
    rw [hr]; simp
  constructor
  · have h : ∀ i, 2 * z.1 i * w'.1 i ≤
        -(2 * μ) * z.1 i ^ 2 + 2 * (ε * (Nx z + Ny z)) := by
      intro i
      have h1 := (le_abs_self _).trans (hprod _ _ (hx1 i) (hr1 i))
      have h2 : μ * z.1 i ^ 2 ≤ a i * z.1 i ^ 2 :=
        mul_le_mul_of_nonneg_right (ha i) (sq_nonneg _)
      rw [hw1]
      nlinarith
    refine (Finset.sum_le_sum fun i _ => h i).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold Nx
    ring
  · have h : ∀ j, 2 * μ * z.2 j ^ 2 - 2 * (ε * (Nx z + Ny z)) ≤ 2 * z.2 j * w'.2 j := by
      intro j
      have h1 := (neg_le_abs _).trans (hprod _ _ (hy1 j) (hr2 j))
      have h2 : μ * z.2 j ^ 2 ≤ b j * z.2 j ^ 2 :=
        mul_le_mul_of_nonneg_right (hb j) (sq_nonneg _)
      rw [hw2]
      nlinarith
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun j _ => h j)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold Ny
    ring

end Cone

theorem exists_gap {k m : ℕ} (a : Fin k → ℝ) (b : Fin m → ℝ) (ha : ∀ i, 0 < a i)
    (hb : ∀ j, 0 < b j) : ∃ μ : ℝ, 0 < μ ∧ (∀ i, μ ≤ a i) ∧ ∀ j, μ ≤ b j := by
  classical
  let s : Finset ℝ := insert 1 (Finset.univ.image a ∪ Finset.univ.image b)
  have hs : s.Nonempty := Finset.insert_nonempty _ _
  refine ⟨s.min' hs, ?_, fun i => ?_, fun j => ?_⟩
  · refine (Finset.lt_min'_iff s hs).mpr fun x hx => ?_
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact one_pos
    · rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx; exact ha i
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx; exact hb j
  · exact Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image_of_mem a (Finset.mem_univ i))))
  · exact Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image_of_mem b (Finset.mem_univ j))))

/-- Far out, `B t` is uniformly close to the limit. -/
theorem exists_time {k m : ℕ} (A : ((Fin k → ℝ) × (Fin m → ℝ)) →ₗ[ℝ]
      ((Fin k → ℝ) × (Fin m → ℝ)))
    (B : ℝ → ((Fin k → ℝ) × (Fin m → ℝ)) →L[ℝ] ((Fin k → ℝ) × (Fin m → ℝ)))
    (hlim : ∀ z, Tendsto (fun t => B t z) atTop (𝓝 (A z))) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, ∀ t, T ≤ t → ∀ z, ‖B t z - A z‖ ≤ ε * ‖z‖ := by
  let e1 : Fin k → (Fin k → ℝ) × (Fin m → ℝ) := fun i => (Pi.single i 1, 0)
  let e2 : Fin m → (Fin k → ℝ) × (Fin m → ℝ) := fun j => (0, Pi.single j 1)
  let δ : ℝ → ℝ := fun t => (∑ i, ‖B t (e1 i) - A (e1 i)‖) + ∑ j, ‖B t (e2 j) - A (e2 j)‖
  have h0 : ∀ u, Tendsto (fun t => ‖B t u - A u‖) atTop (𝓝 0) := fun u =>
    tendsto_iff_norm_sub_tendsto_zero.mp (hlim u)
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have h := (tendsto_finset_sum Finset.univ fun i _ => h0 (e1 i)).add
      (tendsto_finset_sum Finset.univ fun j _ => h0 (e2 j))
    simpa only [Finset.sum_const_zero, add_zero] using h
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hδ.eventually (gt_mem_nhds hε))
  refine ⟨T, fun t ht z => ?_⟩
  have hz : z = (∑ i, z.1 i • e1 i) + ∑ j, z.2 j • e2 j := by
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · simp [e1, e2, Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
    · simp [e1, e2, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  let D : ((Fin k → ℝ) × (Fin m → ℝ)) →ₗ[ℝ] ((Fin k → ℝ) × (Fin m → ℝ)) :=
    (B t).toLinearMap - A
  have hD : ∀ u, D u = B t u - A u := fun _ => rfl
  have h1 : D z = (∑ i, z.1 i • D (e1 i)) + ∑ j, z.2 j • D (e2 j) := by
    conv_lhs => rw [hz]
    rw [map_add, map_sum, map_sum]
    simp only [map_smul]
  have hx : ∀ i, ‖z.1 i‖ ≤ ‖z‖ := fun i => (norm_le_pi_norm z.1 i).trans (norm_fst_le z)
  have hy : ∀ j, ‖z.2 j‖ ≤ ‖z‖ := fun j => (norm_le_pi_norm z.2 j).trans (norm_snd_le z)
  have h2 : ‖D z‖ ≤ ‖z‖ * δ t := by
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    have e : ‖z‖ * δ t = (∑ i, ‖z‖ * ‖D (e1 i)‖) + ∑ j, ‖z‖ * ‖D (e2 j)‖ := by
      simp only [δ, hD, mul_add, Finset.mul_sum]
    rw [e]
    refine add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_))
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hx i) (norm_nonneg _)
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hy j) (norm_nonneg _)
  rw [← hD, mul_comm ε]
  exact h2.trans (mul_le_mul_of_nonneg_left (hT t ht).le (norm_nonneg _))

theorem proved :
    ∀ (k m : ℕ) (a : Fin k → ℝ) (b : Fin m → ℝ), (∀ i, 0 < a i) → (∀ j, 0 < b j) →
      ∀ B : ℝ → ((Fin k → ℝ) × (Fin m → ℝ)) →L[ℝ] ((Fin k → ℝ) × (Fin m → ℝ)),
        Continuous B →
        (∀ z, Tendsto (fun t => B t z) atTop
          (𝓝 ((fun i => -(a i) * z.1 i), (fun j => b j * z.2 j)))) →
        ∃ S : Submodule ℝ ((Fin k → ℝ) × (Fin m → ℝ)), Module.finrank ℝ S = k ∧
          ∀ v, v ∈ S ↔ ∃ w : ℝ → (Fin k → ℝ) × (Fin m → ℝ), w 0 = v ∧
            (∀ t, HasDerivAt w (B t (w t)) t) ∧ Tendsto w atTop (𝓝 0) := by
  intro k m a b ha hb B hB hlim
  obtain ⟨μ, hμ, haμ, hbμ⟩ := exists_gap a b ha hb
  let A : ((Fin k → ℝ) × (Fin m → ℝ)) →ₗ[ℝ] ((Fin k → ℝ) × (Fin m → ℝ)) :=
    { toFun := fun z => ((fun i => -(a i) * z.1 i), (fun j => b j * z.2 j))
      map_add' := fun z z' => by
        refine Prod.ext (funext fun i => ?_) (funext fun j => ?_) <;>
          simp [mul_add]
      map_smul' := fun c z => by
        refine Prod.ext (funext fun i => ?_) (funext fun j => ?_) <;>
          simp [mul_left_comm] }
  set ε : ℝ := μ / (4 * ((k:ℝ) + m + 1)) with hεdef
  have hden : (0:ℝ) < 4 * ((k:ℝ) + m + 1) := by positivity
  have hε : 0 < ε := div_pos hμ hden
  have hεμ : 4 * ((k:ℝ) + m + 1) * ε = μ := by
    rw [hεdef]
    field_simp
  obtain ⟨T, hT⟩ := exists_time A B hlim hε
  -- the flow, and solutions with prescribed value at time `T`
  let Φ := LinearEquiv.ofInjectiveEndo (flow hB T) (flow_injective hB T)
  let ψ : ℝ → ((Fin k → ℝ) × (Fin m → ℝ)) →ₗ[ℝ] ((Fin k → ℝ) × (Fin m → ℝ)) :=
    fun t => (flow hB t).comp Φ.symm.toLinearMap
  have hψd : ∀ u t, HasDerivAt (fun s => ψ s u) (B t (ψ t u)) t :=
    fun u t => hasDerivAt_sol hB (Φ.symm u) t
  have hψT : ∀ u, ψ T u = u := fun u => Φ.apply_symm_apply u
  have herr : ∀ u t, T ≤ t → _ := fun u t ht =>
    energy_bounds a b haμ hbμ hε.le (ψ t u) (B t (ψ t u)) (hT t ht (ψ t u))
  have hkε : 4 * (k:ℝ) * ε ≤ μ := by
    have h : 0 ≤ 4 * ((m:ℝ) + 1) * ε := by positivity
    nlinarith
  have hkm : ((k:ℝ) + m) * ε ≤ μ := by
    have h1 : 0 ≤ (k:ℝ) * ε := by positivity
    have h2 : 0 ≤ (m:ℝ) * ε := by positivity
    nlinarith
  have hPd : ∀ u t, HasDerivAt (fun s => Ny (ψ s u) - Nx (ψ s u))
      ((∑ j, 2 * (ψ t u).2 j * (B t (ψ t u)).2 j) -
        ∑ i, 2 * (ψ t u).1 i * (B t (ψ t u)).1 i) t :=
    fun u t => (hasDerivAt_Ny (hψd u t)).sub (hasDerivAt_Nx (hψd u t))
  have hmono : ∀ u, MonotoneOn (fun s => Ny (ψ s u) - Nx (ψ s u)) (Ici T) := by
    intro u
    refine monotoneOn_of_deriv_nonneg (convex_Ici T)
      (fun t _ => (hPd u t).continuousAt.continuousWithinAt)
      (fun t _ => (hPd u t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [interior_Ici] at ht
    rw [(hPd u t).deriv]
    obtain ⟨h1, h2⟩ := herr u t ht.le
    have h3 := Nx_nonneg (ψ t u)
    have h4 := Ny_nonneg (ψ t u)
    have h5 : 0 ≤ (μ - ((k:ℝ) + m) * ε) * (Nx (ψ t u) + Ny (ψ t u)) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  -- solutions remaining in the cone `Ny ≤ Nx` decay
  have hdecay : ∀ u, (∀ t, T ≤ t → Ny (ψ t u) ≤ Nx (ψ t u)) →
      Tendsto (fun t => ψ t u) atTop (𝓝 0) := by
    intro u hcone
    have hg : ∀ t, HasDerivAt (fun s => Nx (ψ s u) * Real.exp (μ * s))
        ((∑ i, 2 * (ψ t u).1 i * (B t (ψ t u)).1 i) * Real.exp (μ * t) +
          Nx (ψ t u) * (Real.exp (μ * t) * μ)) t := by
      intro t
      have he : HasDerivAt (fun s => Real.exp (μ * s)) (Real.exp (μ * t) * μ) t := by
        have := (hasDerivAt_id t).const_mul μ
        simpa using this.exp
      exact (hasDerivAt_Nx (hψd u t)).mul he
    have hanti : AntitoneOn (fun s => Nx (ψ s u) * Real.exp (μ * s)) (Ici T) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici T)
        (fun t _ => (hg t).continuousAt.continuousWithinAt)
        (fun t _ => (hg t).differentiableAt.differentiableWithinAt) fun t ht => ?_
      rw [interior_Ici] at ht
      rw [(hg t).deriv]
      have h1 := (herr u t ht.le).1
      have h2 := hcone t ht.le
      have h3 := Nx_nonneg (ψ t u)
      have h6 : 2 * (k:ℝ) * ε * (Nx (ψ t u) + Ny (ψ t u)) ≤ μ * Nx (ψ t u) := by
        have h7 : 2 * (k:ℝ) * ε * (Nx (ψ t u) + Ny (ψ t u)) ≤
            2 * (k:ℝ) * ε * (2 * Nx (ψ t u)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have h8 : (4 * (k:ℝ) * ε) * Nx (ψ t u) ≤ μ * Nx (ψ t u) :=
          mul_le_mul_of_nonneg_right hkε h3
        nlinarith
      have h9 : (∑ i, 2 * (ψ t u).1 i * (B t (ψ t u)).1 i) + Nx (ψ t u) * μ ≤ 0 := by
        nlinarith
      have h10 := mul_nonpos_of_nonpos_of_nonneg h9 (Real.exp_pos (μ * t)).le
      nlinarith
    have hNx : Tendsto (fun t => Nx (ψ t u)) atTop (𝓝 0) := by
      have hlim0 : Tendsto (fun t => Nx (ψ T u) * Real.exp (μ * T) * Real.exp (-(μ * t)))
          atTop (𝓝 0) := by
        have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (tendsto_id.const_mul_atTop hμ)
        simpa using h.const_mul (Nx (ψ T u) * Real.exp (μ * T))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim0
        (Filter.Eventually.of_forall fun t => Nx_nonneg _) ?_
      filter_upwards [eventually_ge_atTop T] with t ht
      have h := hanti left_mem_Ici ht ht
      have h' := mul_le_mul_of_nonneg_right h (Real.exp_pos (-(μ * t))).le
      have e : Real.exp (μ * t) * Real.exp (-(μ * t)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      rwa [mul_assoc, e, mul_one] at h'
    have hsum : Tendsto (fun t => Real.sqrt (2 * Nx (ψ t u))) atTop (𝓝 0) := by
      have h := (hNx.const_mul 2).sqrt
      simpa using h
    refine squeeze_zero_norm' ?_ hsum
    filter_upwards [eventually_ge_atTop T] with t ht
    refine Real.le_sqrt_of_sq_le ((norm_sq_le _).trans ?_)
    have := hcone t ht
    linarith
  -- the decaying solutions, as values at time `0`
  let S : Submodule ℝ ((Fin k → ℝ) × (Fin m → ℝ)) :=
    { carrier := {v | Tendsto (fun t => flow hB t v) atTop (𝓝 0)}
      zero_mem' := by
        show Tendsto (fun t => flow hB t 0) atTop (𝓝 0)
        simp only [map_zero]
        exact tendsto_const_nhds
      add_mem' := by
        intro v v' hv hv'
        show Tendsto (fun t => flow hB t (v + v')) atTop (𝓝 0)
        simp only [map_add]
        simpa using Filter.Tendsto.add hv hv'
      smul_mem' := by
        intro c v hv
        show Tendsto (fun t => flow hB t (c • v)) atTop (𝓝 0)
        simp only [map_smul]
        simpa using Filter.Tendsto.const_smul hv c }
  refine ⟨S, ?_, fun v => ?_⟩
  swap
  · constructor
    · intro hv
      exact ⟨sol B v, sol_zero hB v, hasDerivAt_sol hB v, hv⟩
    · rintro ⟨w, hw0, hw, hwt⟩
      have h := sol_unique hB (w := sol B v) (z := w) (hasDerivAt_sol hB v) hw 0
        (by rw [sol_zero hB, hw0])
      show Tendsto (sol B v) atTop (𝓝 0)
      rw [h]
      exact hwt
  let ST : Submodule ℝ ((Fin k → ℝ) × (Fin m → ℝ)) := S.map Φ.toLinearMap
  have hST : ∀ u, u ∈ ST ↔ Tendsto (fun t => ψ t u) atTop (𝓝 0) := by
    intro u
    exact Submodule.mem_map_equiv S
  let π : ST →ₗ[ℝ] (Fin k → ℝ) :=
    (LinearMap.fst ℝ (Fin k → ℝ) (Fin m → ℝ)).comp ST.subtype
  have hinj : Function.Injective π := by
    refine (injective_iff_map_eq_zero _).mpr fun u hu => ?_
    obtain ⟨⟨x, y⟩, hmem⟩ := u
    have hx : x = 0 := hu
    subst hx
    have htend := (hST _).mp hmem
    have hP : Tendsto (fun s => Ny (ψ s (0, y)) - Nx (ψ s (0, y))) atTop (𝓝 (Ny (0 : (Fin k → ℝ) × (Fin m → ℝ)) - Nx (0 : (Fin k → ℝ) × (Fin m → ℝ)))) :=
      ((continuous_Ny.tendsto _).comp htend).sub ((continuous_Nx.tendsto _).comp htend)
    have h0 : Ny (0 : (Fin k → ℝ) × (Fin m → ℝ)) - Nx (0 : (Fin k → ℝ) × (Fin m → ℝ)) = 0 := by
      simp [Nx, Ny]
    rw [h0] at hP
    have hle : Ny (ψ T (0, y)) - Nx (ψ T (0, y)) ≤ 0 := by
      refine ge_of_tendsto hP ?_
      filter_upwards [eventually_ge_atTop T] with t ht
      exact hmono _ left_mem_Ici ht ht
    rw [hψT] at hle
    have hN0 : Nx ((0 : Fin k → ℝ), y) = 0 := by simp [Nx]
    rw [hN0, sub_zero] at hle
    have hy := Ny_eq_zero hle
    subst hy
    rfl
  have hsurj : Function.Surjective π := by
    intro x0
    have hy : ∀ n : ℕ, ∃ y : Fin m → ℝ, (ψ (T + n) (x0, y)).2 = 0 := by
      intro n
      let L : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
        (LinearMap.snd ℝ (Fin k → ℝ) (Fin m → ℝ)).comp
          ((ψ (T + n)).comp (LinearMap.inr ℝ (Fin k → ℝ) (Fin m → ℝ)))
      have hL : Function.Injective L := by
        refine (injective_iff_map_eq_zero _).mpr fun y hy => ?_
        have hTn : T ≤ T + n := le_add_of_nonneg_right (Nat.cast_nonneg n)
        have h := hmono (0, y) left_mem_Ici hTn hTn
        simp only [hψT] at h
        have hy' : (ψ (T + n) (0, y)).2 = 0 := hy
        have h1 : Ny (ψ (T + n) (0, y)) = 0 := by simp [Ny, hy']
        have h2 := Nx_nonneg (ψ (T + n) (0, y))
        have h3 : Nx ((0 : Fin k → ℝ), y) = 0 := by simp [Nx]
        exact Ny_eq_zero (k := k) (by linarith)
      obtain ⟨y, hy⟩ := LinearMap.surjective_of_injective hL (-(ψ (T + n) (x0, 0)).2)
      refine ⟨y, ?_⟩
      have e : ((x0, y) : (Fin k → ℝ) × (Fin m → ℝ)) = (x0, 0) + (0, y) := by simp
      have hy' : (ψ (T + n) (0, y)).2 = -(ψ (T + n) (x0, 0)).2 := hy
      rw [e, map_add, Prod.snd_add, hy', add_neg_cancel]
    choose y hy using hy
    have hcone : ∀ (n : ℕ) (t : ℝ), T ≤ t → t ≤ T + n →
        Ny (ψ t (x0, y n)) - Nx (ψ t (x0, y n)) ≤ 0 := by
      intro n t ht htn
      refine (hmono (x0, y n) ht (ht.trans htn) htn).trans ?_
      have h1 : Ny (ψ (T + n) (x0, y n)) = 0 := by simp [Ny, hy n]
      have h2 := Nx_nonneg (ψ (T + n) (x0, y n))
      show Ny (ψ (T + n) (x0, y n)) - Nx (ψ (T + n) (x0, y n)) ≤ 0
      linarith
    have hbdd : ∀ n, y n ∈ Metric.closedBall (0 : Fin m → ℝ)
        (Real.sqrt (Nx ((x0, 0) : (Fin k → ℝ) × (Fin m → ℝ)))) := by
      intro n
      have h := hcone n T le_rfl (le_add_of_nonneg_right (Nat.cast_nonneg n))
      rw [hψT] at h
      have h1 : Nx ((x0, y n) : (Fin k → ℝ) × (Fin m → ℝ)) =
          Nx ((x0, 0) : (Fin k → ℝ) × (Fin m → ℝ)) := rfl
      rw [mem_closedBall_zero_iff]
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun j => ?_
      rw [Real.norm_eq_abs]
      refine Real.abs_le_sqrt ?_
      have h2 : y n j ^ 2 ≤ Ny ((x0, y n) : (Fin k → ℝ) × (Fin m → ℝ)) :=
        Finset.single_le_sum (f := fun j => y n j ^ 2) (fun _ _ => sq_nonneg _)
          (Finset.mem_univ j)
      linarith
    obtain ⟨ys, -, φ, hφ, hlimy⟩ :=
      (isCompact_closedBall (0 : Fin m → ℝ) _).tendsto_subseq hbdd
    have hcone' : ∀ t, T ≤ t → Ny (ψ t (x0, ys)) ≤ Nx (ψ t (x0, ys)) := by
      intro t ht
      have hcont : Continuous fun z : Fin m → ℝ => ψ t (x0, z) :=
        (ψ t).continuous_of_finiteDimensional.comp (continuous_const.prod_mk continuous_id)
      have h1 := (hcont.tendsto ys).comp hlimy
      have h2 := ((continuous_Ny.tendsto _).comp h1).sub ((continuous_Nx.tendsto _).comp h1)
      have h3 : Ny (ψ t (x0, ys)) - Nx (ψ t (x0, ys)) ≤ 0 := by
        refine le_of_tendsto h2 ?_
        obtain ⟨j0, hj0⟩ := exists_nat_ge (t - T)
        filter_upwards [eventually_ge_atTop j0] with j hj
        have hφj : (j0 : ℝ) ≤ (φ j : ℝ) := Nat.cast_le.mpr (hj.trans (hφ.id_le j))
        exact hcone (φ j) t ht (by linarith)
      linarith
    have hmem : ((x0, ys) : (Fin k → ℝ) × (Fin m → ℝ)) ∈ ST :=
      (hST _).mpr (hdecay _ hcone')
    exact ⟨⟨(x0, ys), hmem⟩, rfl⟩
  have h1 : Module.finrank ℝ ST = k := by
    rw [LinearEquiv.finrank_eq (LinearEquiv.ofBijective π ⟨hinj, hsurj⟩), Module.finrank_fin_fun]
  have h2 : Module.finrank ℝ ST = Module.finrank ℝ S := LinearEquiv.finrank_map_eq Φ S
  rw [← h2, h1]

end

end ImplicitAtlas.Impl.Full.MC.Dichotomy
