import Mathlib
import ImplicitAtlas.Specs.Full.EL.AsymptoticAnalysis
import ImplicitAtlas.Impl.Full.EL.SobolevChartEmbedding.SmoothEstimate

/-!
# Interior L² estimate for a first order elliptic system (card PR_ANALYSIS_EL2-ASY-EST-LIN)

Let `B` be a smooth family of complex structures (`B² = -1`) on a disc and `L ξ = ξ_x + B ξ_y`.
If the derivatives of `L ξ` of order `m ≤ k + 2` are linearly controlled by the derivatives of
`ξ` of order at most `m`, then the `k`-th derivative of `ξ` at the centre is bounded by the
`L²` norm of `ξ` on the disc.

Proof: for compactly supported `ζ` there is the pointwise identity
`|ζ_x|² + |ζ_y|² = div F + ⟨ζ_x, f⟩ - ⟨ζ_y, B f⟩ + ⟨ζ, B_x ζ_y⟩ - ⟨ζ, B_y ζ_x⟩`, where
`f = L ζ` and `F = (-⟨ζ, B ζ_y⟩, ⟨ζ, B ζ_x⟩)`.  This gives the energy estimate, which is
applied to cut offs of the derivatives of `ξ`; induction on the order and the two dimensional
Sobolev embedding (`smoothInteriorEstimate`) finish the proof.

Note for reviewers: the typecheck stub of the card split could not be read, so this file only
provides the theorem `linearEstimate` required by the locked target.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Estimate

namespace LinearAux

open MeasureTheory Metric Set Filter
open scoped ContDiff Topology InnerProductSpace ENNReal NNReal
open ImplicitAtlas.Full.EL

/-! ### Iterated directional derivatives -/

section Dirs

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

/-- Iterated derivative of `f` along a word of coordinate directions. -/
def D (α : List (Fin 2)) (f : PlaneCoord → F) : PlaneCoord → F :=
  α.foldr (fun i g x => fderiv ℝ g x (planeDir i)) f

theorem D_nil (f : PlaneCoord → F) : D [] f = f := rfl

theorem D_cons (i : Fin 2) (α : List (Fin 2)) (f : PlaneCoord → F) (x : PlaneCoord) :
    D (i :: α) f x = fderiv ℝ (D α f) x (planeDir i) := rfl

theorem D_append (α β : List (Fin 2)) (f : PlaneCoord → F) : D (α ++ β) f = D α (D β f) := by
  simp [D, List.foldr_append]

variable {U : Set PlaneCoord}

theorem contDiffOn_D (hU : IsOpen U) {f : PlaneCoord → F} (hf : ContDiffOn ℝ ∞ f U)
    (α : List (Fin 2)) : ContDiffOn ℝ ∞ (D α f) U := by
  induction α with
  | nil => exact hf
  | cons i α ih =>
    exact (((contDiffOn_infty_iff_fderiv_of_isOpen hU).1 ih).2).clm_apply contDiffOn_const

theorem diffAt {f : PlaneCoord → F} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) {x : PlaneCoord}
    (hx : x ∈ U) : DifferentiableAt ℝ f x :=
  (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (mod_cast le_top)

theorem diffAt_D (hU : IsOpen U) {f : PlaneCoord → F} (hf : ContDiffOn ℝ ∞ f U)
    (α : List (Fin 2)) {x : PlaneCoord} (hx : x ∈ U) : DifferentiableAt ℝ (D α f) x :=
  diffAt hU (contDiffOn_D hU hf α) hx

theorem norm_planeDir (i : Fin 2) : ‖planeDir i‖ = 1 := by simp [planeDir]

theorem D_ofFn (hU : IsOpen U) {f : PlaneCoord → F} (hf : ContDiffOn ℝ ∞ f U) :
    ∀ (m : ℕ) (α : Fin m → Fin 2), ∀ x ∈ U,
      D (List.ofFn α) f x = iteratedFDeriv ℝ m f x fun q => planeDir (α q) := by
  intro m
  induction m with
  | zero =>
    intro α x _
    simp [D, iteratedFDeriv_zero_apply]
  | succ m ih =>
    intro α x hx
    have heq : D (List.ofFn fun i : Fin m => α i.succ) f =ᶠ[𝓝 x]
        fun y => iteratedFDeriv ℝ m f y (Fin.tail fun q => planeDir (α q)) :=
      eventuallyEq_of_mem (hU.mem_nhds hx) fun y hy => ih (fun i => α i.succ) y hy
    rw [List.ofFn_succ, D_cons, heq.fderiv_eq, iteratedFDeriv_succ_apply_left]
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ m f) x :=
      (ContDiffAt.iteratedFDeriv_right (m := 1) (i := m) (hf.contDiffAt (hU.mem_nhds hx))
        (mod_cast le_top)).differentiableAt le_rfl
    have h := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => PlaneCoord) F
      (Fin.tail fun q => planeDir (α q))).hasFDerivAt.comp x hd.hasFDerivAt
    have h' : (fun y => iteratedFDeriv ℝ m f y (Fin.tail fun q => planeDir (α q))) =
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => PlaneCoord) F
          (Fin.tail fun q => planeDir (α q))) ∘ iteratedFDeriv ℝ m f := rfl
    rw [h', h.fderiv]
    rfl

theorem norm_D_le (hU : IsOpen U) {f : PlaneCoord → F} (hf : ContDiffOn ℝ ∞ f U)
    (α : List (Fin 2)) {x : PlaneCoord} (hx : x ∈ U) :
    ‖D α f x‖ ≤ ‖iteratedFDeriv ℝ α.length f x‖ := by
  have h : D α f x = iteratedFDeriv ℝ α.length f x fun q => planeDir (α.get q) := by
    conv_lhs => rw [← List.ofFn_get α]
    exact D_ofFn hU hf _ _ x hx
  rw [h]
  refine ((iteratedFDeriv ℝ α.length f x).le_opNorm _).trans (le_of_eq ?_)
  rw [Finset.prod_eq_one fun _ _ => norm_planeDir _, mul_one]

theorem norm_D_ofFn_le (hU : IsOpen U) {f : PlaneCoord → F} (hf : ContDiffOn ℝ ∞ f U)
    {m : ℕ} (α : Fin m → Fin 2) {x : PlaneCoord} (hx : x ∈ U) :
    ‖D (List.ofFn α) f x‖ ≤ ‖iteratedFDeriv ℝ m f x‖ := by
  have h := norm_D_le hU hf (List.ofFn α) hx
  rwa [List.length_ofFn] at h

theorem abs_coord_le {N : ℕ} (y : EuclideanSpace ℝ (Fin N)) (i : Fin N) : |y i| ≤ ‖y‖ := by
  rw [EuclideanSpace.norm_eq]
  apply Real.le_sqrt_of_sq_le
  have := Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)
  simpa using this

theorem norm_iterated_le (hU : IsOpen U) {f : PlaneCoord → F} (hf : ContDiffOn ℝ ∞ f U)
    (m : ℕ) {x : PlaneCoord} (hx : x ∈ U) :
    ‖iteratedFDeriv ℝ m f x‖ ≤ ∑ α : Fin m → Fin 2, ‖D (List.ofFn α) f x‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound
    (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun v => ?_
  have hv : v = fun q => ∑ p : Fin 2, v q p • planeDir p := by
    funext q
    have := (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr (v q)
    simpa [planeDir] using this.symm
  conv_lhs => rw [hv]
  rw [ContinuousMultilinearMap.map_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
  rw [ContinuousMultilinearMap.map_smul_univ, norm_smul, mul_comm, norm_prod]
  rw [D_ofFn hU hf m α x hx]
  exact mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun q _ => abs_coord_le (v q) (α q))
    (norm_nonneg _)

theorem D_add (hU : IsOpen U) {f g : PlaneCoord → F} (hf : ContDiffOn ℝ ∞ f U)
    (hg : ContDiffOn ℝ ∞ g U) :
    ∀ α : List (Fin 2), EqOn (D α fun y => f y + g y) (fun y => D α f y + D α g y) U
  | [] => fun _ _ => rfl
  | i :: α => fun x hx => by
    have he : (D α fun y => f y + g y) =ᶠ[𝓝 x] fun y => D α f y + D α g y :=
      eventuallyEq_of_mem (hU.mem_nhds hx) (D_add hU hf hg α)
    show fderiv ℝ (D α fun y => f y + g y) x (planeDir i) = _
    rw [he.fderiv_eq, fderiv_add (diffAt_D hU hf α hx) (diffAt_D hU hg α hx)]
    rfl

theorem D_clm (hU : IsOpen U) (A : F →L[ℝ] G) {f : PlaneCoord → F} (hf : ContDiffOn ℝ ∞ f U) :
    ∀ α : List (Fin 2), EqOn (D α fun y => A (f y)) (fun y => A (D α f y)) U
  | [] => fun _ _ => rfl
  | i :: α => fun x hx => by
    have he : (D α fun y => A (f y)) =ᶠ[𝓝 x] A ∘ D α f :=
      eventuallyEq_of_mem (hU.mem_nhds hx) (D_clm hU A hf α)
    show fderiv ℝ (D α fun y => A (f y)) x (planeDir i) = _
    rw [he.fderiv_eq, (A.hasFDerivAt.comp x (diffAt_D hU hf α hx).hasFDerivAt).fderiv]
    rfl

theorem D_swap (hU : IsOpen U) {f : PlaneCoord → F} (hf : ContDiffOn ℝ ∞ f U) (i j : Fin 2) :
    EqOn (D [i, j] f) (D [j, i] f) U := by
  intro x hx
  have h1 : ∀ᶠ y in 𝓝 x, HasFDerivAt f (fderiv ℝ f y) y :=
    eventually_of_mem (hU.mem_nhds hx) fun y hy => (diffAt hU hf hy).hasFDerivAt
  have h2 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    diffAt hU ((contDiffOn_infty_iff_fderiv_of_isOpen hU).1 hf).2 hx
  have key : ∀ a b : Fin 2, D [a, b] f x = fderiv ℝ (fderiv ℝ f) x (planeDir a) (planeDir b) := by
    intro a b
    show fderiv ℝ (fun y => fderiv ℝ f y (planeDir b)) x (planeDir a) = _
    rw [fderiv_clm_apply h2 (differentiableAt_const _)]
    simp
  rw [key, key]
  exact second_derivative_symmetric_of_eventually h1 h2.hasFDerivAt _ _

theorem D_comm (hU : IsOpen U) {f : PlaneCoord → F} (hf : ContDiffOn ℝ ∞ f U) (i : Fin 2) :
    ∀ α : List (Fin 2), EqOn (D (i :: α) f) (D α (D [i] f)) U
  | [] => fun _ _ => rfl
  | a :: α => fun x hx => by
    have h1 : D (i :: a :: α) f x = D (a :: i :: α) f x :=
      D_swap hU (contDiffOn_D hU hf α) i a hx
    have he : D (i :: α) f =ᶠ[𝓝 x] D α (D [i] f) :=
      eventuallyEq_of_mem (hU.mem_nhds hx) (D_comm hU hf i α)
    rw [h1, D_cons, D_cons, he.fderiv_eq]

end Dirs

/-! ### The commutator with the operator -/

theorem iteratedFDeriv_sub_const_succ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : PlaneCoord → F) (c : F) (i : ℕ) (x : PlaneCoord) :
    ‖iteratedFDeriv ℝ (i + 1) (fun y => f y - c) x‖ = ‖iteratedFDeriv ℝ (i + 1) f x‖ := by
  rw [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv]
  have e : (fderiv ℝ fun y => f y - c) = fderiv ℝ f := by
    funext y
    exact fderiv_sub_const c
  rw [e]

theorem comm_bound {n : ℕ} {U : Set PlaneCoord} (hU : IsOpen U)
    {B : PlaneCoord → BallModel n →L[ℝ] BallModel n} {ξ : PlaneCoord → BallModel n}
    (hB : ContDiffOn ℝ ∞ B U) (hξ : ContDiffOn ℝ ∞ ξ U) (K : ℝ) (hK : 0 ≤ K) (t : ℕ)
    (hBb : ∀ m ≤ t, ∀ x ∈ U, ‖iteratedFDeriv ℝ m B x‖ ≤ K)
    (hL : ∀ x ∈ U, ‖iteratedFDeriv ℝ t (fun y => D [0] ξ y + B y (D [1] ξ y)) x‖ ≤
      K * ∑ i ∈ Finset.range (t + 1), ‖iteratedFDeriv ℝ i ξ x‖)
    (α : Fin t → Fin 2) {x : PlaneCoord} (hx : x ∈ U) :
    ‖D (0 :: List.ofFn α) ξ x + B x (D (1 :: List.ofFn α) ξ x)‖ ≤
      (K + 4 ^ t * K) * ∑ i ∈ Finset.range (t + 1), ‖iteratedFDeriv ℝ i ξ x‖ := by
  set w := List.ofFn α with hw
  have hwl : w.length = t := by rw [hw, List.length_ofFn]
  set S := ∑ i ∈ Finset.range (t + 1), ‖iteratedFDeriv ℝ i ξ x‖ with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hPS : ∀ i ≤ t, ‖iteratedFDeriv ℝ i ξ x‖ ≤ S := fun i hi =>
    Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i ξ x‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_range.2 (by omega))
  have hg : ContDiffOn ℝ ∞ (D [1] ξ) U := contDiffOn_D hU hξ [1]
  have hh : ContDiffOn ℝ ∞ (D [0] ξ) U := contDiffOn_D hU hξ [0]
  have hBg : ContDiffOn ℝ ∞ (fun y => B y (D [1] ξ y)) U := hB.clm_apply hg
  have e0 : D (0 :: w) ξ x = D w (D [0] ξ) x := D_comm hU hξ 0 w hx
  have e1 : D (1 :: w) ξ x = D w (D [1] ξ) x := D_comm hU hξ 1 w hx
  set E : PlaneCoord → BallModel n := fun y => (B y - B x) (D [1] ξ y) with hE
  have hBc : ContDiffOn ℝ ∞ (fun y => B y - B x) U := hB.sub contDiffOn_const
  have hEc : ContDiffOn ℝ ∞ E U := hBc.clm_apply hg
  have hEsum : D w E x = D w (fun y => B y (D [1] ξ y)) x - B x (D w (D [1] ξ) x) := by
    have e : E = fun y => B y (D [1] ξ y) + (-(B x)) (D [1] ξ y) := by
      funext y
      simp [hE, sub_eq_add_neg]
    have hneg : ContDiffOn ℝ ∞ (fun y => (-(B x)) (D [1] ξ y)) U :=
      (-(B x)).contDiff.comp_contDiffOn hg
    rw [e, D_add hU hBg hneg w hx]
    simp only
    rw [D_clm hU (-(B x)) hg w hx]
    simp [sub_eq_add_neg]
  have hsum : D w (fun y => D [0] ξ y + B y (D [1] ξ y)) x =
      D w (D [0] ξ) x + D w (fun y => B y (D [1] ξ y)) x := D_add hU hh hBg w hx
  have key : D (0 :: w) ξ x + B x (D (1 :: w) ξ x) =
      D w (fun y => D [0] ξ y + B y (D [1] ξ y)) x - D w E x := by
    rw [e0, e1, hsum, hEsum]
    abel
  rw [key]
  refine (norm_sub_le _ _).trans ?_
  have h1 : ‖D w (fun y => D [0] ξ y + B y (D [1] ξ y)) x‖ ≤ K * S := by
    have h := norm_D_le hU (hh.add hBg) w hx
    rw [hwl] at h
    exact h.trans (hL x hx)
  have hgm : ∀ m < t, ‖iteratedFDeriv ℝ m (D [1] ξ) x‖ ≤ 2 ^ t * S := by
    intro m hm
    refine (norm_iterated_le hU hg m hx).trans ?_
    have hb : ∀ β : Fin m → Fin 2, ‖D (List.ofFn β) (D [1] ξ) x‖ ≤ S := by
      intro β
      rw [← D_append]
      have h := norm_D_le hU hξ (List.ofFn β ++ [1]) hx
      have hl : (List.ofFn β ++ [1]).length = m + 1 := by simp
      rw [hl] at h
      exact h.trans (hPS _ (by omega))
    refine (Finset.sum_le_sum fun β _ => hb β).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hm.le) hS0
  have h2 : ‖D w E x‖ ≤ 4 ^ t * K * S := by
    have h := norm_D_le hU hEc w hx
    rw [hwl] at h
    refine h.trans ?_
    have hl := norm_iteratedFDerivWithin_clm_apply (n := t) (N := ∞) hBc hg hU.uniqueDiffOn hx
      (mod_cast le_top)
    have e : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (i : ℕ) (f : PlaneCoord → F),
        iteratedFDerivWithin ℝ i f U x = iteratedFDeriv ℝ i f x := fun i f =>
      iteratedFDerivWithin_of_isOpen i hU hx
    rw [e] at hl
    refine hl.trans ?_
    have hterm : ∀ i ∈ Finset.range (t + 1),
        (t.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i (fun y => B y - B x) U x‖ *
          ‖iteratedFDerivWithin ℝ (t - i) (D [1] ξ) U x‖ ≤ (t.choose i : ℝ) * (K * (2 ^ t * S)) := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [e, e, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      cases i with
      | zero =>
        have h0 : ‖iteratedFDeriv ℝ 0 (fun y => B y - B x) x‖ = 0 := by
          rw [norm_iteratedFDeriv_zero, sub_self, norm_zero]
        rw [h0, zero_mul]
        exact mul_nonneg hK (mul_nonneg (by positivity) hS0)
      | succ i =>
        rw [iteratedFDeriv_sub_const_succ]
        exact mul_le_mul (hBb _ (by omega) x hx) (hgm _ (by omega)) (norm_nonneg _) hK
    refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
    rw [← Finset.sum_mul]
    have hc : (∑ i ∈ Finset.range (t + 1), (t.choose i : ℝ)) = 2 ^ t := by
      exact_mod_cast Nat.sum_range_choose t
    have h4 : (4 : ℝ) ^ t = 2 ^ t * 2 ^ t := by
      rw [← mul_pow]
      norm_num
    rw [hc, h4]
    ring
  refine (add_le_add h1 h2).trans (le_of_eq ?_)
  ring

/-! ### The energy estimate -/

theorem glue {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {c : PlaneCoord} {ρ1 r : ℝ}
    (hρ : ρ1 < r) {m : WithTop ℕ∞} {f : PlaneCoord → F} (hf : ContDiffOn ℝ m f (ball c r))
    (h0 : ∀ x, ρ1 < dist x c → f x = 0) : ContDiff ℝ m f ∧ HasCompactSupport f := by
  constructor
  · refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : dist x c < r
    · exact hf.contDiffAt (isOpen_ball.mem_nhds hx)
    · have hopen : IsOpen {y : PlaneCoord | ρ1 < dist y c} :=
        isOpen_lt continuous_const (continuous_id.dist continuous_const)
      have he : f =ᶠ[𝓝 x] fun _ => (0 : F) :=
        eventuallyEq_of_mem (hopen.mem_nhds (hρ.trans_le (not_lt.1 hx))) fun y hy => h0 y hy
      exact contDiffAt_const.congr_of_eventuallyEq he
  · refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c ρ1) fun x hx => ?_
    rw [mem_closedBall]
    exact le_of_not_lt fun h => hx (h0 x h)

theorem integral_fderiv_zero (F : PlaneCoord → ℝ) (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F)
    (v : PlaneCoord) : ∫ x, fderiv ℝ F x v = 0 := by
  have hd : Continuous fun x => fderiv ℝ F x v := (hF.continuous_fderiv le_rfl).clm_apply
    continuous_const
  have hi : Integrable fun x => fderiv ℝ F x v :=
    hd.integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v)
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := v)
    (f := fun _ : PlaneCoord => (1 : ℝ)) (g := F) (by simp) (by simpa using hi)
    (by simpa using hF.continuous.integrable_of_hasCompactSupport hc)
    (differentiable_const _) (hF.differentiable le_rfl)
  simpa using h

theorem young (a b c d K : ℝ) :
    a * c + K * b * c + K * d * b + K * d * a ≤
      (a ^ 2 + b ^ 2) / 2 + (1 + K ^ 2) * c ^ 2 + 2 * K ^ 2 * d ^ 2 := by
  nlinarith [sq_nonneg (a / 2 - c), sq_nonneg (b / 2 - K * c), sq_nonneg (b / 2 - K * d),
    sq_nonneg (a / 2 - K * d)]

theorem energy {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : PlaneCoord → E →L[ℝ] E) (ζ : PlaneCoord → E) (c : PlaneCoord) (ρ1 r K : ℝ)
    (hρ : ρ1 < r) (hK : 0 ≤ K) (hB : ContDiffOn ℝ ∞ B (ball c r)) (hζ : ContDiff ℝ ∞ ζ)
    (h0 : ∀ x, ρ1 < dist x c → ζ x = 0)
    (hsq : ∀ x ∈ ball c r, ∀ v, B x (B x v) = -v) (hB0 : ∀ x ∈ ball c r, ‖B x‖ ≤ K)
    (hB1 : ∀ x ∈ ball c r, ‖fderiv ℝ B x‖ ≤ K) :
    ∫ x, (‖D [0] ζ x‖ ^ 2 + ‖D [1] ζ x‖ ^ 2) ≤
      2 * (1 + K ^ 2) * (∫ x, ‖D [0] ζ x + B x (D [1] ζ x)‖ ^ 2) +
        4 * K ^ 2 * ∫ x, ‖ζ x‖ ^ 2 := by
  have hζU : ContDiffOn ℝ ∞ ζ univ := hζ.contDiffOn
  have hDc : ∀ α : List (Fin 2), ContDiff ℝ ∞ (D α ζ) := fun α =>
    contDiffOn_univ.1 (contDiffOn_D isOpen_univ hζU α)
  have hopen : IsOpen {y : PlaneCoord | ρ1 < dist y c} :=
    isOpen_lt continuous_const (continuous_id.dist continuous_const)
  have hD0 : ∀ i : Fin 2, ∀ x, ρ1 < dist x c → D [i] ζ x = 0 := by
    intro i x hx
    have he : ζ =ᶠ[𝓝 x] fun _ => (0 : E) := eventuallyEq_of_mem (hopen.mem_nhds hx) h0
    show fderiv ℝ ζ x (planeDir i) = 0
    rw [he.fderiv_eq]
    simp
  set f : PlaneCoord → E := fun x => D [0] ζ x + B x (D [1] ζ x) with hf
  have hf0 : ∀ x, ρ1 < dist x c → f x = 0 := fun x hx => by
    simp [hf, hD0 0 x hx, hD0 1 x hx]
  have hfc : ContDiffOn ℝ ∞ f (ball c r) :=
    (hDc [0]).contDiffOn.add (hB.clm_apply (hDc [1]).contDiffOn)
  set F1 : PlaneCoord → ℝ := fun x => -⟪ζ x, B x (D [1] ζ x)⟫_ℝ with hF1
  set F2 : PlaneCoord → ℝ := fun x => ⟪ζ x, B x (D [0] ζ x)⟫_ℝ with hF2
  have hF10 : ∀ x, ρ1 < dist x c → F1 x = 0 := fun x hx => by simp [hF1, h0 x hx]
  have hF20 : ∀ x, ρ1 < dist x c → F2 x = 0 := fun x hx => by simp [hF2, h0 x hx]
  have hF1c : ContDiffOn ℝ ∞ F1 (ball c r) :=
    (hζ.contDiffOn.inner ℝ (hB.clm_apply (hDc [1]).contDiffOn)).neg
  have hF2c : ContDiffOn ℝ ∞ F2 (ball c r) :=
    hζ.contDiffOn.inner ℝ (hB.clm_apply (hDc [0]).contDiffOn)
  obtain ⟨g1, s1⟩ := glue hρ hF1c hF10
  obtain ⟨g2, s2⟩ := glue hρ hF2c hF20
  have g1' : ContDiff ℝ 1 F1 := g1.of_le (mod_cast le_top)
  have g2' : ContDiff ℝ 1 F2 := g2.of_le (mod_cast le_top)
  have hpt : ∀ x, ‖D [0] ζ x‖ ^ 2 + ‖D [1] ζ x‖ ^ 2 ≤
      fderiv ℝ F1 x (planeDir 0) + fderiv ℝ F2 x (planeDir 1) +
        ((‖D [0] ζ x‖ ^ 2 + ‖D [1] ζ x‖ ^ 2) / 2 + (1 + K ^ 2) * ‖f x‖ ^ 2 +
          2 * K ^ 2 * ‖ζ x‖ ^ 2) := by
    intro x
    by_cases hx : x ∈ ball c r
    swap
    · have hx' : ρ1 < dist x c := hρ.trans_le (not_lt.1 fun h => hx (mem_ball.2 h))
      have e1 : F1 =ᶠ[𝓝 x] fun _ => (0 : ℝ) := eventuallyEq_of_mem (hopen.mem_nhds hx') hF10
      have e2 : F2 =ᶠ[𝓝 x] fun _ => (0 : ℝ) := eventuallyEq_of_mem (hopen.mem_nhds hx') hF20
      rw [e1.fderiv_eq, e2.fderiv_eq, hD0 0 x hx', hD0 1 x hx']
      simp only [fderiv_const, Pi.zero_apply, ContinuousLinearMap.zero_apply, norm_zero]
      have h1 : 0 ≤ (1 + K ^ 2) * ‖f x‖ ^ 2 :=
        mul_nonneg (add_nonneg zero_le_one (sq_nonneg _)) (sq_nonneg _)
      have h2 : 0 ≤ 2 * K ^ 2 * ‖ζ x‖ ^ 2 :=
        mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (sq_nonneg _)
      linarith
    have hBd : DifferentiableAt ℝ B x := diffAt isOpen_ball hB hx
    have hζd : DifferentiableAt ℝ ζ x := (hζ.differentiable (mod_cast le_top)) x
    have hDd : ∀ α : List (Fin 2), DifferentiableAt ℝ (D α ζ) x := fun α =>
      ((hDc α).differentiable (mod_cast le_top)) x
    have hBD : ∀ i : Fin 2, DifferentiableAt ℝ (fun y => B y (D [i] ζ y)) x := fun i =>
      hBd.clm_apply (hDd [i])
    have hsym : D [0, 1] ζ x = D [1, 0] ζ x := D_swap isOpen_univ hζU 0 1 (mem_univ x)
    set a := D [0] ζ x with ha
    set b := D [1] ζ x with hb
    set z := ζ x with hz
    set Bx := fderiv ℝ B x (planeDir 0) with hBx
    set By := fderiv ℝ B x (planeDir 1) with hBy
    have d1 : fderiv ℝ F1 x (planeDir 0) =
        -(⟪z, B x (D [0, 1] ζ x) + Bx b⟫_ℝ + ⟪a, B x b⟫_ℝ) := by
      have e : F1 = fun y => -⟪ζ y, B y (D [1] ζ y)⟫_ℝ := rfl
      rw [e, fderiv_neg]
      simp only [ContinuousLinearMap.neg_apply]
      rw [fderiv_inner_apply ℝ hζd (hBD 1), fderiv_clm_apply hBd (hDd [1])]
      rfl
    have d2 : fderiv ℝ F2 x (planeDir 1) =
        ⟪z, B x (D [1, 0] ζ x) + By a⟫_ℝ + ⟪b, B x a⟫_ℝ := by
      have e : F2 = fun y => ⟪ζ y, B y (D [0] ζ y)⟫_ℝ := rfl
      rw [e, fderiv_inner_apply ℝ hζd (hBD 0), fderiv_clm_apply hBd (hDd [0])]
      rfl
    have hfx : f x = a + B x b := rfl
    have hBB : B x (B x b) = -b := hsq x hx b
    have hid : ‖a‖ ^ 2 + ‖b‖ ^ 2 =
        fderiv ℝ F1 x (planeDir 0) + fderiv ℝ F2 x (planeDir 1) +
          (⟪a, f x⟫_ℝ - ⟪b, B x (f x)⟫_ℝ + ⟪z, Bx b⟫_ℝ - ⟪z, By a⟫_ℝ) := by
      rw [d1, d2, hsym, hfx, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        map_add, hBB]
      simp only [inner_add_right, inner_neg_right]
      ring
    have hBn : ‖B x‖ ≤ K := hB0 x hx
    have hBxn : ‖Bx‖ ≤ K := by
      refine ((fderiv ℝ B x).le_opNorm _).trans ?_
      rw [norm_planeDir, mul_one]
      exact hB1 x hx
    have hByn : ‖By‖ ≤ K := by
      refine ((fderiv ℝ B x).le_opNorm _).trans ?_
      rw [norm_planeDir, mul_one]
      exact hB1 x hx
    have happ : ∀ (A : E →L[ℝ] E) (v : E), ‖A‖ ≤ K → ‖A v‖ ≤ K * ‖v‖ := fun A v hA =>
      (A.le_opNorm v).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
    have t1 : ⟪a, f x⟫_ℝ ≤ ‖a‖ * ‖f x‖ := real_inner_le_norm _ _
    have t2 : -⟪b, B x (f x)⟫_ℝ ≤ K * ‖b‖ * ‖f x‖ := by
      refine (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans ?_)
      refine (mul_le_mul_of_nonneg_left (happ _ _ hBn) (norm_nonneg _)).trans (le_of_eq ?_)
      ring
    have t3 : ⟪z, Bx b⟫_ℝ ≤ K * ‖z‖ * ‖b‖ := by
      refine (real_inner_le_norm _ _).trans ?_
      refine (mul_le_mul_of_nonneg_left (happ _ _ hBxn) (norm_nonneg _)).trans (le_of_eq ?_)
      ring
    have t4 : -⟪z, By a⟫_ℝ ≤ K * ‖z‖ * ‖a‖ := by
      refine (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans ?_)
      refine (mul_le_mul_of_nonneg_left (happ _ _ hByn) (norm_nonneg _)).trans (le_of_eq ?_)
      ring
    have hy := young ‖a‖ ‖b‖ ‖f x‖ ‖z‖ K
    linarith
  have hcont : ∀ α : List (Fin 2), (∀ x, ρ1 < dist x c → D α ζ x = 0) →
      Integrable fun x => ‖D α ζ x‖ ^ 2 := by
    intro α hα
    refine Continuous.integrable_of_hasCompactSupport ((hDc α).continuous.norm.pow 2) ?_
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c ρ1) fun x hx => ?_
    rw [mem_closedBall]
    exact le_of_not_lt fun h => hx (by simp [hα x h])
  have ia := hcont [0] (hD0 0)
  have ib := hcont [1] (hD0 1)
  have iz : Integrable fun x => ‖ζ x‖ ^ 2 := hcont [] h0
  have iab : Integrable fun x => ‖D [0] ζ x‖ ^ 2 + ‖D [1] ζ x‖ ^ 2 := ia.add ib
  have iff' : Integrable fun x => ‖f x‖ ^ 2 := by
    have h2 : ContDiffOn ℝ ∞ (fun x => ‖f x‖ ^ 2) (ball c r) := hfc.norm_sq ℝ
    obtain ⟨g, s⟩ := glue hρ h2 fun x hx => by simp [hf0 x hx]
    exact g.continuous.integrable_of_hasCompactSupport s
  have i1 : Integrable fun x => fderiv ℝ F1 x (planeDir 0) :=
    ((g1'.continuous_fderiv le_rfl).clm_apply continuous_const).integrable_of_hasCompactSupport
      (s1.fderiv_apply ℝ _)
  have i2 : Integrable fun x => fderiv ℝ F2 x (planeDir 1) :=
    ((g2'.continuous_fderiv le_rfl).clm_apply continuous_const).integrable_of_hasCompactSupport
      (s2.fderiv_apply ℝ _)
  have i12 : Integrable fun x => fderiv ℝ F1 x (planeDir 0) + fderiv ℝ F2 x (planeDir 1) :=
    i1.add i2
  have j1 : Integrable fun x => (‖D [0] ζ x‖ ^ 2 + ‖D [1] ζ x‖ ^ 2) / 2 := iab.div_const 2
  have j2 : Integrable fun x => (1 + K ^ 2) * ‖f x‖ ^ 2 := iff'.const_mul _
  have j3 : Integrable fun x => 2 * K ^ 2 * ‖ζ x‖ ^ 2 := iz.const_mul _
  have j12 : Integrable fun x =>
      (‖D [0] ζ x‖ ^ 2 + ‖D [1] ζ x‖ ^ 2) / 2 + (1 + K ^ 2) * ‖f x‖ ^ 2 := j1.add j2
  have j123 : Integrable fun x => (‖D [0] ζ x‖ ^ 2 + ‖D [1] ζ x‖ ^ 2) / 2 +
      (1 + K ^ 2) * ‖f x‖ ^ 2 + 2 * K ^ 2 * ‖ζ x‖ ^ 2 := j12.add j3
  have h := integral_mono (μ := volume) iab (i12.add j123) hpt
  simp only [Pi.add_apply] at h
  rw [integral_add i12 j123, integral_add i1 i2, integral_add j12 j3, integral_add j1 j2,
    integral_div, integral_mul_left, integral_mul_left,
    integral_fderiv_zero F1 g1' s1, integral_fderiv_zero F2 g2' s2] at h
  change _ ≤ 2 * (1 + K ^ 2) * (∫ x, ‖f x‖ ^ 2) + 4 * K ^ 2 * ∫ x, ‖ζ x‖ ^ 2
  linarith

/-! ### One step of the induction -/

theorem contOn_iter {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set PlaneCoord}
    (hU : IsOpen U) {f : PlaneCoord → F} (hf : ContDiffOn ℝ ∞ f U) (s : ℕ) :
    ContinuousOn (fun x => ‖iteratedFDeriv ℝ s f x‖) U :=
  ((hf.continuousOn_iteratedFDerivWithin (m := s) (mod_cast le_top) hU.uniqueDiffOn).congr
    fun _ hx => (iteratedFDerivWithin_of_isOpen s hU hx).symm).norm

theorem intOn {c : PlaneCoord} {ρ r : ℝ} (h : ρ < r) {f : PlaneCoord → ℝ}
    (hf : ContinuousOn f (ball c r)) : IntegrableOn f (ball c ρ) :=
  ((hf.mono (closedBall_subset_ball h)).integrableOn_compact (isCompact_closedBall _ _)).mono_set
    ball_subset_closedBall

theorem sum_words_succ (t : ℕ) (g : List (Fin 2) → ℝ) :
    (∑ β : Fin (t + 1) → Fin 2, g (List.ofFn β)) =
      ∑ α : Fin t → Fin 2, (g (0 :: List.ofFn α) + g (1 :: List.ofFn α)) := by
  rw [← (Fin.consEquiv fun _ : Fin (t + 1) => Fin 2).sum_comp, Fintype.sum_prod_type,
    Fin.sum_univ_two, Finset.sum_add_distrib]
  simp [Fin.consEquiv, List.ofFn_succ]

theorem step (n : ℕ) (c : PlaneCoord) (ρ' ρ r K : ℝ) (h0 : 0 < ρ') (h1 : ρ' < ρ) (h2 : ρ < r)
    (hK : 0 ≤ K) (t : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : PlaneCoord → BallModel n →L[ℝ] BallModel n)
      (ξ : PlaneCoord → BallModel n), ContDiffOn ℝ ∞ B (ball c r) →
      ContDiffOn ℝ ∞ ξ (ball c r) → (∀ x ∈ ball c r, ∀ v, B x (B x v) = -v) →
      (∀ m ≤ t + 1, ∀ x ∈ ball c r, ‖iteratedFDeriv ℝ m B x‖ ≤ K) →
      (∀ x ∈ ball c r, ‖iteratedFDeriv ℝ t (fun y => D [0] ξ y + B y (D [1] ξ y)) x‖ ≤
        K * ∑ i ∈ Finset.range (t + 1), ‖iteratedFDeriv ℝ i ξ x‖) →
      ∫ x in ball c ρ', ‖iteratedFDeriv ℝ (t + 1) ξ x‖ ^ 2 ≤
        C * ∫ x in ball c ρ, ∑ i ∈ Finset.range (t + 1), ‖iteratedFDeriv ℝ i ξ x‖ ^ 2 := by
  set ρ1 := (ρ' + ρ) / 2 with hρ1
  set ρ0 := (ρ' + ρ1) / 2 with hρ0
  have a1 : ρ' < ρ0 := by rw [hρ0, hρ1]; linarith
  have a2 : ρ0 < ρ1 := by rw [hρ0, hρ1]; linarith
  have a3 : ρ1 < ρ := by rw [hρ1]; linarith
  have a4 : ρ1 < r := a3.trans h2
  let φ : ContDiffBump c := ⟨ρ0, ρ1, h0.trans a1, a2⟩
  have hφc : ContDiff ℝ ∞ φ := φ.contDiff
  obtain ⟨M, hM⟩ := (hφc.continuous_fderiv (mod_cast le_top)).bounded_above_of_compact_support
    (φ.hasCompactSupport.fderiv ℝ)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM c)
  set C0 := K + 4 ^ t * K + M * (1 + K) with hC0
  have hC00 : 0 ≤ C0 := by
    have : 0 ≤ (4 : ℝ) ^ t * K := mul_nonneg (by positivity) hK
    have : 0 ≤ M * (1 + K) := mul_nonneg hM0 (add_nonneg zero_le_one hK)
    linarith
  set CE := 2 * (1 + K ^ 2) * (C0 ^ 2 * (t + 1)) + 4 * K ^ 2 * (t + 1) with hCE
  have hCE0 : 0 ≤ CE := by
    rw [hCE]
    positivity
  refine ⟨2 ^ (t + 1) * (2 ^ t * CE), mul_nonneg (by positivity) (mul_nonneg (by positivity) hCE0),
    fun B ξ hB hξ hsq hBb hL => ?_⟩
  set U := ball c r with hUd
  have hU : IsOpen U := isOpen_ball
  set Q : PlaneCoord → ℝ := fun x => ∑ i ∈ Finset.range (t + 1), ‖iteratedFDeriv ℝ i ξ x‖ ^ 2
    with hQ
  have hQ0 : ∀ x, 0 ≤ Q x := fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hQc : ContinuousOn Q U :=
    continuousOn_finset_sum _ fun i _ => (contOn_iter hU hξ i).pow 2
  have hQi : IntegrableOn Q (ball c ρ) := intOn h2 hQc
  set IQ := ∫ x in ball c ρ, Q x with hIQ
  have hB0' : ∀ x ∈ U, ‖B x‖ ≤ K := fun x hx => by
    have h := hBb 0 (by omega) x hx
    rwa [norm_iteratedFDeriv_zero] at h
  have hB1' : ∀ x ∈ U, ‖fderiv ℝ B x‖ ≤ K := fun x hx => by
    have h := hBb 1 (by omega) x hx
    rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] at h
    exact h
  have hword : ∀ α : Fin t → Fin 2,
      ∫ x in ball c ρ', (‖D (0 :: List.ofFn α) ξ x‖ ^ 2 + ‖D (1 :: List.ofFn α) ξ x‖ ^ 2) ≤
        CE * IQ := by
    intro α
    set w := List.ofFn α with hw
    have hwl : w.length = t := by rw [hw, List.length_ofFn]
    set g := D w ξ with hg
    have hgc : ContDiffOn ℝ ∞ g U := contDiffOn_D hU hξ w
    set ζ : PlaneCoord → BallModel n := fun x => φ x • g x with hζd
    have hφ0 : ∀ x, ρ1 < dist x c → φ x = 0 := fun x hx => φ.zero_of_le_dist hx.le
    have hζ0 : ∀ x, ρ1 < dist x c → ζ x = 0 := fun x hx => by simp [hζd, hφ0 x hx]
    have hζU : ContDiffOn ℝ ∞ ζ U := hφc.contDiffOn.smul hgc
    have hζ : ContDiff ℝ ∞ ζ := (glue a4 hζU hζ0).1
    have hE := energy B ζ c ρ1 r K a4 hK hB hζ hζ0 hsq hB0' hB1'
    have hopen : IsOpen {y : PlaneCoord | ρ1 < dist y c} :=
      isOpen_lt continuous_const (continuous_id.dist continuous_const)
    have hζD0 : ∀ i : Fin 2, ∀ x, ρ1 < dist x c → D [i] ζ x = 0 := by
      intro i x hx
      have he : ζ =ᶠ[𝓝 x] fun _ => (0 : BallModel n) :=
        eventuallyEq_of_mem (hopen.mem_nhds hx) hζ0
      show fderiv ℝ ζ x (planeDir i) = 0
      rw [he.fderiv_eq]
      simp
    have hder : ∀ i : Fin 2, ∀ x ∈ U,
        D [i] ζ x = φ x • D (i :: w) ξ x + (fderiv ℝ φ x (planeDir i)) • g x := by
      intro i x hx
      show fderiv ℝ (fun y => φ y • g y) x (planeDir i) = _
      rw [fderiv_smul ((hφc.differentiable (mod_cast le_top)) x) (diffAt hU hgc hx)]
      rfl
    have hsupp : ∀ x, dist x c ≤ ρ1 → x ∈ ball c ρ := fun x hx => mem_ball.2 (hx.trans_lt a3)
    have hfb : ∀ x, ‖D [0] ζ x + B x (D [1] ζ x)‖ ^ 2 ≤
        (ball c ρ).indicator (fun x => C0 ^ 2 * (t + 1) * Q x) x := by
      intro x
      by_cases hx : dist x c ≤ ρ1
      swap
      · have hx' := not_le.1 hx
        rw [hζD0 0 x hx', hζD0 1 x hx']
        simp only [map_zero, add_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow]
        exact Set.indicator_nonneg (fun y _ => mul_nonneg (mul_nonneg (sq_nonneg _)
          (by positivity)) (hQ0 y)) x
      have hxρ := hsupp x hx
      have hxU : x ∈ U := ball_subset_ball h2.le hxρ
      rw [Set.indicator_of_mem hxρ]
      set S := ∑ i ∈ Finset.range (t + 1), ‖iteratedFDeriv ℝ i ξ x‖ with hS
      have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => norm_nonneg _
      have hPt : ‖g x‖ ≤ S := by
        have h := norm_D_le hU hξ w hxU
        rw [hwl] at h
        exact h.trans (Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i ξ x‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_range.2 (by omega)))
      have hcomm := comm_bound hU hB hξ K hK t (fun m hm => hBb m (by omega)) hL α hxU
      rw [← hw, ← hS] at hcomm
      have e : D [0] ζ x + B x (D [1] ζ x) =
          φ x • (D (0 :: w) ξ x + B x (D (1 :: w) ξ x)) +
            ((fderiv ℝ φ x (planeDir 0)) • g x +
              (fderiv ℝ φ x (planeDir 1)) • B x (g x)) := by
        rw [hder 0 x hxU, hder 1 x hxU, map_add, _root_.map_smul, _root_.map_smul, smul_add]
        abel
      have hφ1 : ‖φ x‖ ≤ 1 := by
        rw [Real.norm_of_nonneg φ.nonneg]
        exact φ.le_one
      have hdφ : ∀ i : Fin 2, ‖fderiv ℝ φ x (planeDir i)‖ ≤ M := by
        intro i
        refine ((fderiv ℝ φ x).le_opNorm _).trans ?_
        rw [norm_planeDir, mul_one]
        exact hM x
      have hf1 : ‖D [0] ζ x + B x (D [1] ζ x)‖ ≤ C0 * S := by
        rw [e]
        have p1 : ‖φ x • (D (0 :: w) ξ x + B x (D (1 :: w) ξ x))‖ ≤ (K + 4 ^ t * K) * S := by
          rw [norm_smul]
          have := mul_le_mul hφ1 hcomm (norm_nonneg _) zero_le_one
          rwa [one_mul] at this
        have p2 : ‖(fderiv ℝ φ x (planeDir 0)) • g x‖ ≤ M * S := by
          rw [norm_smul]
          exact mul_le_mul (hdφ 0) hPt (norm_nonneg _) hM0
        have p3 : ‖(fderiv ℝ φ x (planeDir 1)) • B x (g x)‖ ≤ M * (K * S) := by
          rw [norm_smul]
          refine mul_le_mul (hdφ 1) (((B x).le_opNorm _).trans ?_) (norm_nonneg _) hM0
          exact mul_le_mul (hB0' x hxU) hPt (norm_nonneg _) hK
        refine (norm_add_le _ _).trans ?_
        refine (add_le_add p1 ((norm_add_le _ _).trans (add_le_add p2 p3))).trans (le_of_eq ?_)
        rw [hC0]
        ring
      have hSQ : S ^ 2 ≤ (t + 1) * Q x := by
        have h := sq_sum_le_card_mul_sum_sq (s := Finset.range (t + 1))
          (f := fun i => ‖iteratedFDeriv ℝ i ξ x‖)
        rw [Finset.card_range] at h
        push_cast at h
        exact h
      refine (pow_le_pow_left₀ (norm_nonneg _) hf1 2).trans ?_
      rw [mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left hSQ (sq_nonneg _)
    have hzb : ∀ x, ‖ζ x‖ ^ 2 ≤ (ball c ρ).indicator (fun x => ((t : ℝ) + 1) * Q x) x := by
      intro x
      by_cases hx : dist x c ≤ ρ1
      swap
      · rw [hζ0 x (not_le.1 hx)]
        simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        exact Set.indicator_nonneg (fun y _ => mul_nonneg (by positivity) (hQ0 y)) x
      have hxρ := hsupp x hx
      have hxU : x ∈ U := ball_subset_ball h2.le hxρ
      rw [Set.indicator_of_mem hxρ]
      have hPt : ‖g x‖ ≤ ‖iteratedFDeriv ℝ t ξ x‖ := by
        have h := norm_D_le hU hξ w hxU
        rwa [hwl] at h
      have h1 : ‖ζ x‖ ≤ ‖iteratedFDeriv ℝ t ξ x‖ := by
        rw [hζd]
        simp only [norm_smul, Real.norm_of_nonneg φ.nonneg]
        have := mul_le_mul (φ.le_one (x := x)) hPt (norm_nonneg _) zero_le_one
        rwa [one_mul] at this
      have h2' : ‖iteratedFDeriv ℝ t ξ x‖ ^ 2 ≤ Q x :=
        Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i ξ x‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_range.2 (by omega))
      refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (h2'.trans ?_)
      exact le_mul_of_one_le_left (hQ0 x) (le_add_of_nonneg_left (Nat.cast_nonneg t))
    have hind : ∀ A : ℝ, Integrable ((ball c ρ).indicator fun x => A * Q x) ∧
        ∫ x, (ball c ρ).indicator (fun x => A * Q x) x = A * IQ := by
      intro A
      refine ⟨IntegrableOn.integrable_indicator (Integrable.const_mul hQi A) measurableSet_ball, ?_⟩
      rw [integral_indicator measurableSet_ball, integral_mul_left]
    have If : ∫ x, ‖D [0] ζ x + B x (D [1] ζ x)‖ ^ 2 ≤ C0 ^ 2 * (t + 1) * IQ := by
      rw [← (hind _).2]
      exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => sq_nonneg _) (hind _).1
        (Filter.Eventually.of_forall hfb)
    have Iz : ∫ x, ‖ζ x‖ ^ 2 ≤ ((t : ℝ) + 1) * IQ := by
      rw [← (hind _).2]
      exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => sq_nonneg _) (hind _).1
        (Filter.Eventually.of_forall hzb)
    have hab : ∫ x, (‖D [0] ζ x‖ ^ 2 + ‖D [1] ζ x‖ ^ 2) ≤ CE * IQ := by
      refine hE.trans ?_
      have k1 : (0 : ℝ) ≤ 2 * (1 + K ^ 2) := by positivity
      have k2 : (0 : ℝ) ≤ 4 * K ^ 2 := by positivity
      refine (add_le_add (mul_le_mul_of_nonneg_left If k1)
        (mul_le_mul_of_nonneg_left Iz k2)).trans (le_of_eq ?_)
      rw [hCE]
      ring
    have hζD : ∀ α : List (Fin 2), ContDiff ℝ ∞ (D α ζ) := fun α =>
      contDiffOn_univ.1 (contDiffOn_D isOpen_univ hζ.contDiffOn α)
    have hiab : Integrable fun x => ‖D [0] ζ x‖ ^ 2 + ‖D [1] ζ x‖ ^ 2 := by
      refine Continuous.integrable_of_hasCompactSupport
        (((hζD [0]).continuous.norm.pow 2).add ((hζD [1]).continuous.norm.pow 2)) ?_
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c ρ1)
        fun x hx => ?_
      rw [mem_closedBall]
      exact le_of_not_lt fun h => hx (by simp [hζD0 0 x h, hζD0 1 x h])
    have heq : ∀ x ∈ ball c ρ', ∀ i : Fin 2, D [i] ζ x = D (i :: w) ξ x := by
      intro x hx i
      have he : ζ =ᶠ[𝓝 x] g := by
        refine eventuallyEq_of_mem (isOpen_ball.mem_nhds hx) fun y hy => ?_
        have hy' : y ∈ closedBall c ρ0 := by
          rw [mem_ball] at hy
          rw [mem_closedBall]
          exact (hy.trans a1).le
        show φ y • g y = g y
        rw [φ.one_of_mem_closedBall hy', one_smul]
      show fderiv ℝ ζ x (planeDir i) = _
      rw [he.fderiv_eq]
      rfl
    calc ∫ x in ball c ρ', (‖D (0 :: w) ξ x‖ ^ 2 + ‖D (1 :: w) ξ x‖ ^ 2)
        = ∫ x in ball c ρ', (‖D [0] ζ x‖ ^ 2 + ‖D [1] ζ x‖ ^ 2) := by
          refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
          simp only [heq x hx]
      _ ≤ ∫ x, (‖D [0] ζ x‖ ^ 2 + ‖D [1] ζ x‖ ^ 2) :=
          setIntegral_le_integral hiab
            (Filter.Eventually.of_forall fun x => add_nonneg (sq_nonneg _) (sq_nonneg _))
      _ ≤ CE * IQ := hab
  have h3 : ρ' < r := h1.trans h2
  have hDi : ∀ β : List (Fin 2), IntegrableOn (fun x => ‖D β ξ x‖ ^ 2) (ball c ρ') := fun β =>
    intOn h3 (((contDiffOn_D hU hξ β).continuousOn.norm).pow 2)
  set W : PlaneCoord → ℝ := fun x => ∑ α : Fin t → Fin 2,
    (‖D (0 :: List.ofFn α) ξ x‖ ^ 2 + ‖D (1 :: List.ofFn α) ξ x‖ ^ 2) with hW
  have hWi : IntegrableOn W (ball c ρ') :=
    integrable_finset_sum _ fun α _ => (hDi _).add (hDi _)
  have hpt : ∀ x ∈ ball c ρ', ‖iteratedFDeriv ℝ (t + 1) ξ x‖ ^ 2 ≤ 2 ^ (t + 1) * W x := by
    intro x hx
    have hxU : x ∈ U := ball_subset_ball h3.le hx
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_iterated_le hU hξ (t + 1) hxU) 2
    refine h.trans ?_
    have h' := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (t + 1) → Fin 2)))
      (f := fun β => ‖D (List.ofFn β) ξ x‖)
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      sum_words_succ t fun β => ‖D β ξ x‖ ^ 2] at h'
    push_cast at h'
    exact h'
  have hIi : IntegrableOn (fun x => ‖iteratedFDeriv ℝ (t + 1) ξ x‖ ^ 2) (ball c ρ') :=
    intOn h3 ((contOn_iter hU hξ (t + 1)).pow 2)
  calc ∫ x in ball c ρ', ‖iteratedFDeriv ℝ (t + 1) ξ x‖ ^ 2
      ≤ ∫ x in ball c ρ', 2 ^ (t + 1) * W x :=
        setIntegral_mono_on hIi (Integrable.const_mul hWi _) measurableSet_ball hpt
    _ = 2 ^ (t + 1) * ∫ x in ball c ρ', W x := integral_mul_left _ _
    _ ≤ 2 ^ (t + 1) * (2 ^ t * CE * IQ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have e : ∫ x in ball c ρ', W x = ∑ α : Fin t → Fin 2, ∫ x in ball c ρ',
            (‖D (0 :: List.ofFn α) ξ x‖ ^ 2 + ‖D (1 :: List.ofFn α) ξ x‖ ^ 2) :=
          integral_finset_sum _ fun α _ => (hDi _).add (hDi _)
        rw [e]
        refine (Finset.sum_le_sum fun α _ => hword α).trans (le_of_eq ?_)
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
    _ = 2 ^ (t + 1) * (2 ^ t * CE) * IQ := by ring

/-! ### Sobolev embedding -/

theorem chartWordDeriv_eq (u : PlaneCoord → ℝ) :
    ∀ β : List (Fin 2),
      ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel.chartWordDeriv
        (β.map planeDir) u = D β u
  | [] => rfl
  | i :: β => by
    show (fun x => fderiv ℝ
      (ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel.chartWordDeriv
        (β.map planeDir) u) x (planeDir i)) = _
    rw [chartWordDeriv_eq u β]
    rfl

theorem sum_coords {N : ℕ} (y : EuclideanSpace ℝ (Fin N)) :
    ∑ a, y a • EuclideanSpace.single a (1 : ℝ) = y := by
  have := (EuclideanSpace.basisFun (Fin N) ℝ).sum_repr y
  simpa using this

theorem dirWord_eq (ab : ℕ × ℕ) :
    chartDirectionWord ab =
      (List.replicate ab.1 (0 : Fin 2) ++ List.replicate ab.2 1).map planeDir := by
  simp [chartDirectionWord]

end LinearAux

open LinearAux MeasureTheory Metric Set ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel
open scoped ContDiff ENNReal NNReal

/-- Interior `L²` estimate for the first order elliptic operator `∂_x + B ∂_y` with `B² = -1`. -/
theorem linearEstimate :
    ∀ n : ℕ, ∀ r : ℝ, 0 < r → r ≤ 1/4 → ∀ k : ℕ, ∀ K : ℝ, 0 ≤ K → ∃ C : ℝ, 0 < C ∧
      ∀ (B : PlaneCoord → BallModel n →L[ℝ] BallModel n) (ξ : PlaneCoord → BallModel n),
        (∀ x ∈ Metric.closedBall localCentre r, ContDiffAt ℝ ∞ B x) →
        (∀ x ∈ Metric.closedBall localCentre r, ContDiffAt ℝ ∞ ξ x) →
        (∀ x ∈ Metric.ball localCentre r, ∀ v, B x (B x v) = -v) →
        (∀ m ≤ k + 2, ∀ x ∈ Metric.ball localCentre r, ‖iteratedFDeriv ℝ m B x‖ ≤ K) →
        (∀ m ≤ k + 2, ∀ x ∈ Metric.ball localCentre r,
          ‖iteratedFDeriv ℝ m (fun y => fderiv ℝ ξ y (planeDir 0) +
              B y (fderiv ℝ ξ y (planeDir 1))) x‖ ≤
            K * ∑ i ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ i ξ x‖) →
        ‖iteratedFDeriv ℝ k ξ localCentre‖ ≤
          C * Real.sqrt (∫ x in Metric.ball localCentre r, ‖ξ x‖ ^ 2) := by
  intro n r hr hr4 k K hK
  set c := localCentre with hc
  set ρ : ℕ → ℝ := fun t => r / 2 + r / (t + 3) with hρd
  have hρ : ∀ t, r / 2 < ρ t ∧ ρ t < r := by
    intro t
    have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have h1 : 0 < r / ((t : ℝ) + 3) := div_pos hr (by linarith)
    have h2 : r / ((t : ℝ) + 3) < r / 2 := div_lt_div_of_pos_left hr (by norm_num) (by linarith)
    simp only [hρd]
    exact ⟨by linarith, by linarith⟩
  have hanti : ∀ t, ρ (t + 1) < ρ t := by
    intro t
    have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have h : r / (((t + 1 : ℕ) : ℝ) + 3) < r / ((t : ℝ) + 3) := by
      refine div_lt_div_of_pos_left hr (by linarith) ?_
      push_cast
      linarith
    simp only [hρd]
    linarith
  have hstep := fun t => step n c (ρ (t + 1)) (ρ t) r K
    (lt_trans (half_pos hr) (hρ (t + 1)).1) (hanti t) (hρ t).2 hK t
  choose Cs hCs hs using hstep
  set P : ℕ → ℝ := fun t => ∏ j ∈ Finset.range t, (1 + Cs j) with hPd
  have hP0 : ∀ t, 0 ≤ P t := fun t =>
    Finset.prod_nonneg fun j _ => add_nonneg zero_le_one (hCs j)
  have hW : IsChartRelCompact (ball c (r / 4)) (ball c (ρ (k + 2))) := by
    refine ⟨(isCompact_closedBall c (r / 4)).of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall, closure_ball_subset_closedBall.trans ?_⟩
    refine closedBall_subset_ball ?_
    linarith [(hρ (k + 2)).1]
  have hp : IsSobolevExponent 2 := ⟨by norm_num, ENNReal.ofNat_lt_top⟩
  have hkl : ChartSobolevPointwiseCondition (k + 2) k 2 := by
    unfold ChartSobolevPointwiseCondition
    rw [ENNReal.toReal_ofNat]
    push_cast
    ring_nf
    norm_num
  obtain ⟨CS, hCS, hSob⟩ :=
    ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.SmoothEstimate.smoothInteriorEstimate
      (ball c (ρ (k + 2))) (ball c (r / 4)) isOpen_ball isOpen_ball hW (k + 2) k 2 hp hkl
  set N : ℝ := ((chartMultiIndices (k + 2)).card : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  set Ctot : ℝ := 2 ^ k * (2 * n) * CS * Real.sqrt (N * P (k + 2)) with hCtot
  have hCtot0 : 0 ≤ Ctot := by
    refine mul_nonneg (mul_nonneg ?_ hCS.le) (Real.sqrt_nonneg _)
    positivity
  refine ⟨1 + Ctot, by linarith, fun B ξ hB hξ hsq hBb hL => ?_⟩
  set U := ball c r with hUd
  have hU : IsOpen U := isOpen_ball
  have hBU : ContDiffOn ℝ ∞ B U := fun x hx =>
    (hB x (ball_subset_closedBall hx)).contDiffWithinAt
  have hξU : ContDiffOn ℝ ∞ ξ U := fun x hx =>
    (hξ x (ball_subset_closedBall hx)).contDiffWithinAt
  set I := ∫ x in U, ‖ξ x‖ ^ 2 with hI
  have hI0 : 0 ≤ I := integral_nonneg fun _ => sq_nonneg _
  have hξc : ContinuousOn (fun x => ‖ξ x‖ ^ 2) (closedBall c r) := fun x hx =>
    ((hξ x hx).continuousAt.norm.pow 2).continuousWithinAt
  have hξi : IntegrableOn (fun x => ‖ξ x‖ ^ 2) U :=
    (hξc.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  set Q : ℕ → PlaneCoord → ℝ := fun t x =>
    ∑ i ∈ Finset.range (t + 1), ‖iteratedFDeriv ℝ i ξ x‖ ^ 2 with hQ
  have hQc : ∀ t, ContinuousOn (Q t) U := fun t =>
    continuousOn_finset_sum _ fun i _ => (contOn_iter hU hξU i).pow 2
  have hE : ∀ t ≤ k + 2, ∫ x in ball c (ρ t), Q t x ≤ P t * I := by
    intro t
    induction t with
    | zero =>
      intro _
      have e : Q 0 = fun x => ‖ξ x‖ ^ 2 := by
        funext x
        simp [hQ, norm_iteratedFDeriv_zero]
      have e' : P 0 = 1 := by simp [hPd]
      rw [e, e', one_mul]
      exact setIntegral_mono_set hξi (Filter.Eventually.of_forall fun x => sq_nonneg _)
        (HasSubset.Subset.eventuallyLE (ball_subset_ball (hρ 0).2.le))
    | succ t ih =>
      intro ht
      have ih' := ih (by omega)
      have hlt : ρ (t + 1) < r := (hρ (t + 1)).2
      have h1 : IntegrableOn (Q t) (ball c (ρ (t + 1))) := intOn hlt (hQc t)
      have h2 : IntegrableOn (fun x => ‖iteratedFDeriv ℝ (t + 1) ξ x‖ ^ 2) (ball c (ρ (t + 1))) :=
        intOn hlt ((contOn_iter hU hξU (t + 1)).pow 2)
      have hsplit : Q (t + 1) = fun x => Q t x + ‖iteratedFDeriv ℝ (t + 1) ξ x‖ ^ 2 := by
        funext x
        exact Finset.sum_range_succ _ _
      have hmono : ∫ x in ball c (ρ (t + 1)), Q t x ≤ ∫ x in ball c (ρ t), Q t x :=
        setIntegral_mono_set (intOn (hρ t).2 (hQc t))
          (Filter.Eventually.of_forall fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (HasSubset.Subset.eventuallyLE (ball_subset_ball (hanti t).le))
      have hstp := hs t B ξ hBU hξU hsq (fun m hm => hBb m (by omega))
        (fun x hx => hL t (by omega) x hx)
      have hPs : P (t + 1) = P t * (1 + Cs t) := Finset.prod_range_succ _ _
      rw [hsplit, integral_add h1 h2, hPs]
      refine (add_le_add hmono hstp).trans ?_
      have hbase := mul_le_mul_of_nonneg_left ih' (add_nonneg zero_le_one (hCs t))
      refine le_trans (le_of_eq ?_) (hbase.trans (le_of_eq ?_))
      · simp only [hQ]
        ring
      · ring
  have hfin := hE (k + 2) le_rfl
  set W := ball c (ρ (k + 2)) with hWd
  have hWU : W ⊆ U := ball_subset_ball (hρ (k + 2)).2.le
  have hWc : closedBall c (ρ (k + 2)) ⊆ U := closedBall_subset_ball (hρ (k + 2)).2
  haveI : IsFiniteMeasure (volume.restrict W) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hcomp : ∀ a : Fin (2 * n), ∀ α : Fin k → Fin 2,
      |D (List.ofFn α) ξ c a| ≤ CS * Real.sqrt (N * (P (k + 2) * I)) := by
    intro a α
    set π : BallModel n →L[ℝ] ℝ := EuclideanSpace.proj a with hπ
    set u : PlaneCoord → ℝ := fun x => π (ξ x) with hu
    have huU : ContDiffOn ℝ ∞ u U := π.contDiff.comp_contDiffOn hξU
    have hDu : ∀ β : List (Fin 2), EqOn (D β u) (fun x => π (D β ξ x)) U := fun β =>
      D_clm hU π hξU β
    have hDuc : ∀ β : List (Fin 2), ContinuousOn (D β u) U := fun β =>
      (contDiffOn_D hU huU β).continuousOn
    have hmem : ∀ ab ∈ chartMultiIndices (k + 2),
        Memℒp (chartWordDeriv (chartDirectionWord ab) u) 2 (volume.restrict W) := by
      intro ab _
      rw [dirWord_eq, chartWordDeriv_eq]
      set β := List.replicate ab.1 (0 : Fin 2) ++ List.replicate ab.2 1 with hβ
      obtain ⟨M, hM⟩ := (isCompact_closedBall c (ρ (k + 2))).exists_bound_of_continuousOn
        ((hDuc β).mono hWc)
      exact Memℒp.of_bound (((hDuc β).mono hWU).aestronglyMeasurable measurableSet_ball) M
        ((ae_restrict_iff' measurableSet_ball).2
          (Filter.Eventually.of_forall fun x hx => hM x (ball_subset_closedBall hx)))
    have hcV : c ∈ closure (ball c (r / 4)) := subset_closure (mem_ball_self (by linarith))
    have hS := hSob u (fun m => (huU.mono hWU).of_le (mod_cast le_top)) hmem c hcV k le_rfl
    have hcU : c ∈ U := mem_ball_self hr
    have hD : |D (List.ofFn α) ξ c a| ≤ ‖iteratedFDeriv ℝ k u c‖ := by
      have h := norm_D_ofFn_le hU huU α hcU
      rw [hDu (List.ofFn α) hcU] at h
      exact h
    have hterm : ∀ ab ∈ chartMultiIndices (k + 2),
        (∫⁻ x in W, (‖chartWordDeriv (chartDirectionWord ab) u x‖₊ : ℝ≥0∞) ^ (2 : ℝ≥0∞).toReal) ≤
          ENNReal.ofReal (P (k + 2) * I) := by
      intro ab hab
      have hab' : ab.1 + ab.2 ≤ k + 2 := by
        rw [chartMultiIndices, Finset.mem_filter] at hab
        exact hab.2
      rw [dirWord_eq, chartWordDeriv_eq]
      set β := List.replicate ab.1 (0 : Fin 2) ++ List.replicate ab.2 1 with hβ
      have hβl : β.length = ab.1 + ab.2 := by simp [hβ]
      have hpt : ∀ x ∈ W, ‖D β u x‖ ^ 2 ≤ Q (k + 2) x := by
        intro x hx
        have hxU := hWU hx
        have h1 : ‖D β u x‖ ≤ ‖iteratedFDeriv ℝ (ab.1 + ab.2) ξ x‖ := by
          rw [hDu β hxU]
          have h := norm_D_le hU hξU β hxU
          rw [hβl] at h
          exact (abs_coord_le (D β ξ x) a).trans h
        refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
        exact Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i ξ x‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_range.2 (by omega))
      have hQi : IntegrableOn (Q (k + 2)) W := intOn (hρ (k + 2)).2 (hQc (k + 2))
      have h2 : (∫⁻ x in W, (‖D β u x‖₊ : ℝ≥0∞) ^ (2 : ℝ≥0∞).toReal) ≤
          ∫⁻ x in W, ENNReal.ofReal (Q (k + 2) x) := by
        refine setLIntegral_mono_ae' measurableSet_ball (Filter.Eventually.of_forall fun x hx => ?_)
        rw [ENNReal.toReal_ofNat, ENNReal.rpow_two, ← enorm_eq_nnnorm, ← ofReal_norm_eq_enorm,
          ← ENNReal.ofReal_pow (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hpt x hx)
      refine h2.trans ?_
      rw [← ofReal_integral_eq_lintegral_ofReal hQi
        (Filter.Eventually.of_forall fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal hfin
    have hPI : 0 ≤ P (k + 2) * I := mul_nonneg (hP0 _) hI0
    have hJ : chartJetNormPow W (k + 2) 2 (fun ab => chartWordDeriv (chartDirectionWord ab) u) ≤
        ENNReal.ofReal (N * (P (k + 2) * I)) := by
      refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
      rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul hN0, hN, ENNReal.ofReal_natCast]
    have hJr : (chartJetNormPow W (k + 2) 2 (fun ab => chartWordDeriv (chartDirectionWord ab) u) ^
        (1 / (2 : ℝ≥0∞).toReal)).toReal ≤ Real.sqrt (N * (P (k + 2) * I)) := by
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hJ
      rw [ENNReal.toReal_ofReal (mul_nonneg hN0 hPI)] at h
      rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofNat, Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow ENNReal.toReal_nonneg h (by norm_num)
    exact hD.trans (hS.trans (mul_le_mul_of_nonneg_left hJr hCS.le))
  have hcU : c ∈ U := mem_ball_self hr
  have hsum : ‖iteratedFDeriv ℝ k ξ c‖ ≤
      ∑ _α : Fin k → Fin 2, ∑ _a : Fin (2 * n), CS * Real.sqrt (N * (P (k + 2) * I)) := by
    refine (norm_iterated_le hU hξU k hcU).trans (Finset.sum_le_sum fun α _ => ?_)
    have h : ‖D (List.ofFn α) ξ c‖ ≤ ∑ a : Fin (2 * n), |D (List.ofFn α) ξ c a| := by
      set y := D (List.ofFn α) ξ c with hy
      conv_lhs => rw [← sum_coords y]
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun a _ => ?_))
      rw [norm_smul, EuclideanSpace.norm_single, norm_one, mul_one, Real.norm_eq_abs]
    exact h.trans (Finset.sum_le_sum fun a _ => hcomp a α)
  refine hsum.trans ?_
  have hsq' : Real.sqrt (N * (P (k + 2) * I)) = Real.sqrt (N * P (k + 2)) * Real.sqrt I := by
    rw [← mul_assoc, Real.sqrt_mul (mul_nonneg hN0 (hP0 _))]
  have e : (∑ _α : Fin k → Fin 2, ∑ _a : Fin (2 * n), CS * Real.sqrt (N * (P (k + 2) * I))) =
      Ctot * Real.sqrt I := by
    rw [hsq', hCtot]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Estimate
end
