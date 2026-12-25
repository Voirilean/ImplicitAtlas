import Mathlib
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Estimate.Bootstrap.Basic

/-!
# Auxiliary lemmas for composing a unit-ball structure with a smooth map (card `PR_ANALYSIS_EL2-ASY-EST`)

This file provides the building blocks for the interior estimate of card `PR_ANALYSIS_EL2-ASY-EST`
(Pardon, "Implicit atlases and VFC", arXiv:1309.2370v6).  Everything is phrased in terms of the
iterated directional derivative `BootstrapAux.D α f` (derivative of `f` along the word `α` of
coordinate directions).

* Basic calculus for `D`: append rule, smoothness, the link with `iteratedFDeriv`, the operator norm
  bound `norm_iterated_le`, linearity (`D_add`, `D_sub`, `D_clm`), congruence, and the Leibniz rule
  `D_clm_apply` for `x ↦ A x (B x)` (sum over all splittings of the word).
* Expansion of `x ↦ j (v x)` into monomials `evT` (scalar products of directional derivatives of `v`
  times iterated derivatives `Jp` of `j`), with weights, and the two estimates
  `compose_bound_k` (size of `D α (j ∘ v)`) and `diff_bound` (size of `D α (j ∘ a) - D α (j ∘ b)`).
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Estimate
namespace ComposeAux

open BootstrapAux Metric Set Filter
open scoped ContDiff Topology InnerProductSpace
open ImplicitAtlas.Full.EL

variable {H K : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup K] [NormedSpace ℝ K]
  {U : Set PlaneCoord}

/-! ### Basic calculus for the directional words `D α` -/

theorem D_append (α β : List (Fin 2)) (f : PlaneCoord → H) : D (α ++ β) f = D α (D β f) := by
  simp [D, dirs, List.map_append, List.foldr_append]

theorem contDiffOn_D (hU : IsOpen U) {f : PlaneCoord → H} (hf : ContDiffOn ℝ ∞ f U) (α : List (Fin 2)) :
    ContDiffOn ℝ ∞ (D α f) U := contDiffOn_dirs hU hf _

theorem diffAt_D (hU : IsOpen U) {f : PlaneCoord → H} (hf : ContDiffOn ℝ ∞ f U) (α : List (Fin 2))
    {x : PlaneCoord} (hx : x ∈ U) : DifferentiableAt ℝ (D α f) x := diffAt_dirs hU hf _ hx

theorem lineD' {Ω : Set PlaneCoord} (hΩ : IsOpen Ω) {w : PlaneCoord → H} (hw : ContDiffOn ℝ ∞ w Ω)
    (β : List (Fin 2)) (i : Fin 2) {x : PlaneCoord} (hx : x ∈ Ω) :
    HasDerivAt (fun t : ℝ => D β w (x + t • planeDir i)) (D (i :: β) w x) 0 :=
  hasLine (diffAt_dirs hΩ hw _ hx) _

theorem norm_clm_smul_le {n : ℕ} (c : ℝ) (L : BallModel n →L[ℝ] BallModel n) : ‖c • L‖ ≤ ‖c‖ * ‖L‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg c) (norm_nonneg L)) fun v => ?_
  rw [ContinuousLinearMap.smul_apply, norm_smul]
  refine (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm L v) (norm_nonneg c)).trans_eq ?_
  ring

theorem D_ofFn (hU : IsOpen U) {f : PlaneCoord → H} (hf : ContDiffOn ℝ ∞ f U) (m : ℕ) (α : Fin m → Fin 2)
    (x : PlaneCoord) (hx : x ∈ U) :
    D (List.ofFn α) f x = iteratedFDeriv ℝ m f x (fun q => planeDir (α q)) := by
  rw [D, List.map_ofFn]
  exact dirs_ofFn hU hf m _ x hx

theorem norm_planeDir (i : Fin 2) : ‖planeDir i‖ = 1 := by simp [planeDir]

theorem norm_D_le (hU : IsOpen U) {f : PlaneCoord → H} (hf : ContDiffOn ℝ ∞ f U) (α : List (Fin 2))
    {x : PlaneCoord} (hx : x ∈ U) : ‖D α f x‖ ≤ ‖iteratedFDeriv ℝ α.length f x‖ := by
  have h : D α f x = iteratedFDeriv ℝ α.length f x (fun q => planeDir (α.get q)) := by
    conv_lhs => rw [← List.ofFn_get α]
    exact D_ofFn hU hf _ _ x hx
  rw [h]
  refine ((iteratedFDeriv ℝ α.length f x).le_opNorm _).trans (le_of_eq ?_)
  rw [Finset.prod_eq_one fun _ _ => norm_planeDir _, mul_one]

theorem norm_iterated_le (hU : IsOpen U) {f : PlaneCoord → H} (hf : ContDiffOn ℝ ∞ f U) (m : ℕ)
    {x : PlaneCoord} (hx : x ∈ U) :
    ‖iteratedFDeriv ℝ m f x‖ ≤ ∑ α : Fin m → Fin 2, ‖D (List.ofFn α) f x‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun v => ?_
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
    (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun q _ => abs_coord_le (v q) (α q)) (norm_nonneg _)

theorem D_add (hU : IsOpen U) {f g : PlaneCoord → H} (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) :
    ∀ α : List (Fin 2), EqOn (D α (f + g)) (fun y => D α f y + D α g y) U
  | [] => fun _ _ => rfl
  | i :: α => fun x hx => by
    have he : (D α (f + g)) =ᶠ[𝓝 x] fun y => D α f y + D α g y :=
      eventuallyEq_of_mem (hU.mem_nhds hx) (D_add hU hf hg α)
    show fderiv ℝ (D α (f + g)) x (planeDir i) = _
    rw [he.fderiv_eq, fderiv_add (diffAt_D hU hf α hx) (diffAt_D hU hg α hx)]
    rfl

theorem D_sub (hU : IsOpen U) {f g : PlaneCoord → H} (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) :
    ∀ α : List (Fin 2), EqOn (D α (f - g)) (fun y => D α f y - D α g y) U
  | [] => fun _ _ => rfl
  | i :: α => fun x hx => by
    have he : (D α (f - g)) =ᶠ[𝓝 x] fun y => D α f y - D α g y :=
      eventuallyEq_of_mem (hU.mem_nhds hx) (D_sub hU hf hg α)
    show fderiv ℝ (D α (f - g)) x (planeDir i) = _
    rw [he.fderiv_eq, fderiv_sub (diffAt_D hU hf α hx) (diffAt_D hU hg α hx)]
    rfl

theorem D_clm (hU : IsOpen U) (A : H →L[ℝ] K) {f : PlaneCoord → H} (hf : ContDiffOn ℝ ∞ f U) :
    ∀ α : List (Fin 2), EqOn (D α fun y => A (f y)) (fun y => A (D α f y)) U
  | [] => fun _ _ => rfl
  | i :: α => fun x hx => by
    have he : (D α fun y => A (f y)) =ᶠ[𝓝 x] (A ∘ D α f) :=
      eventuallyEq_of_mem (hU.mem_nhds hx) (D_clm hU A hf α)
    show fderiv ℝ (D α fun y => A (f y)) x (planeDir i) = _
    rw [he.fderiv_eq, (A.hasFDerivAt.comp x (diffAt_D hU hf α hx).hasFDerivAt).fderiv]
    rfl

theorem D_congr {f g : PlaneCoord → H} (hsub : EqOn f g U) (hU : IsOpen U) :
    ∀ α : List (Fin 2), EqOn (D α f) (D α g) U
  | [] => fun x hx => hsub hx
  | i :: α => fun x hx => by
    show fderiv ℝ (D α f) x (planeDir i) = _
    rw [(eventuallyEq_of_mem (hU.mem_nhds hx) (D_congr hsub hU α)).fderiv_eq]
    rfl

theorem ofFn_const {β : Type*} (i : β) : ∀ m : ℕ, List.ofFn (fun _ : Fin m => i) = List.replicate m i := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih => simp only [List.ofFn_succ, ih, List.replicate_succ]

theorem D_replicate_apply_iteratedFDeriv (hU : IsOpen U) {f : PlaneCoord → H} (hf : ContDiffOn ℝ ∞ f U)
    (m : ℕ) (i : Fin 2) {x : PlaneCoord} (hx : x ∈ U) :
    D (List.replicate m i) f x = iteratedFDeriv ℝ m f x (fun _ => planeDir i) := by
  rw [← ofFn_const i m]
  exact D_ofFn hU hf m _ x hx

/-! ### List sums of smooth functions -/

theorem sum_map_ofFn {β γ : Type*} [AddCommMonoid γ] (m : ℕ) (f : Fin m → β) (g : β → γ) :
    (List.map g (List.ofFn f)).sum = ∑ p, g (f p) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.map_cons, List.sum_cons, ih]
    have h := (Fin.sum_univ_succ (fun i : Fin (m + 1) => g (f i))).symm
    simpa using h

theorem contDiffOn_listSum {β : Type*} (l : List β) (f : β → PlaneCoord → H)
    (h : ∀ a ∈ l, ContDiffOn ℝ ∞ (f a) U) : ContDiffOn ℝ ∞ (fun y => (l.map fun a => f a y).sum) U := by
  induction l with
  | nil => exact contDiffOn_const
  | cons a t ih =>
    have h1 : ContDiffOn ℝ ∞ (f a) U := h a (List.mem_cons_self _ _)
    have h2 := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    simpa only [List.map_cons, List.sum_cons] using h1.add h2

theorem fderiv_listSum {β : Type*} (hU : IsOpen U) (l : List β) (f : β → PlaneCoord → H)
    (h : ∀ a ∈ l, ContDiffOn ℝ ∞ (f a) U) {x : PlaneCoord} (hx : x ∈ U) (v : PlaneCoord) :
    fderiv ℝ (fun y => (l.map fun a => f a y).sum) x v = (l.map fun a => fderiv ℝ (f a) x v).sum := by
  induction l with
  | nil => simp [fderiv_const]
  | cons a t ih =>
    have h1 : DifferentiableAt ℝ (f a) x :=
      ((h a (List.mem_cons_self _ _)).contDiffAt (hU.mem_nhds hx)).differentiableAt (mod_cast le_top)
    have h2 : DifferentiableAt ℝ (fun y => (t.map fun a => f a y).sum) x :=
      ((contDiffOn_listSum t f (fun b hb => h b (List.mem_cons_of_mem _ hb))).contDiffAt
        (hU.mem_nhds hx)).differentiableAt (mod_cast le_top)
    have ih' := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    show fderiv ℝ (fun y => f a y + (t.map fun a => f a y).sum) x v = _
    rw [fderiv_add h1 h2, ContinuousLinearMap.add_apply, ih']
    rfl

theorem sum_map_add_distrib {β : Type*} (l : List β) (f g : β → H) :
    (l.map fun a => f a + g a).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; abel

theorem sum_map_sub_distrib {β : Type*} (l : List β) (f g : β → H) :
    (l.map fun a => f a - g a).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; abel

theorem smul_sum_map {β : Type*} (l : List β) (f : β → H) (s : ℝ) :
    s • (l.map f).sum = (l.map fun a => s • f a).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, smul_add, ih]

/-! ### The Leibniz rule for `D α (fun y => A y (B y))` -/

/-- All splittings of a word into two sub-words. -/
def splits : List (Fin 2) → List (List (Fin 2) × List (Fin 2))
  | [] => [([], [])]
  | i :: α => (splits α).map (fun s => (i :: s.1, s.2)) ++ (splits α).map (fun s => (s.1, i :: s.2))

theorem splits_length : ∀ (α : List (Fin 2)) (s : List (Fin 2) × List (Fin 2)), s ∈ splits α →
    s.1.length + s.2.length = α.length := by
  intro α
  induction α with
  | nil =>
    intro s hs
    simp only [splits, List.mem_singleton] at hs
    subst hs
    simp
  | cons i α ih =>
    intro s hs
    rw [splits, List.mem_append] at hs
    rcases hs with hs | hs
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
      have := ih t ht
      simp only [List.length_cons] at this ⊢
      omega
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
      have := ih t ht
      simp only [List.length_cons] at this ⊢
      omega

theorem splits_card (α : List (Fin 2)) : (splits α).length = 2 ^ α.length := by
  induction α with
  | nil => simp [splits]
  | cons i α ih =>
    simp only [splits, List.length_append, List.length_map, List.length_cons, ih, pow_succ]
    omega

theorem D_clm_apply (hU : IsOpen U) {A : PlaneCoord → H →L[ℝ] K} {B : PlaneCoord → H}
    (hA : ContDiffOn ℝ ∞ A U) (hB : ContDiffOn ℝ ∞ B U) :
    ∀ α : List (Fin 2), EqOn (D α fun y => A y (B y))
      (fun x => ((splits α).map fun s => D s.1 A x (D s.2 B x)).sum) U
  | [] => fun x _ => by simp [splits, D, dirs]
  | i :: α => fun x hx => by
    have he : (D α fun y => A y (B y)) =ᶠ[𝓝 x]
        fun y => ((splits α).map fun s => D s.1 A y (D s.2 B y)).sum :=
      eventuallyEq_of_mem (hU.mem_nhds hx) (D_clm_apply hU hA hB α)
    have hterm : ∀ s ∈ splits α, fderiv ℝ (fun y => D s.1 A y (D s.2 B y)) x (planeDir i)
        = D (i :: s.1) A x (D s.2 B x) + D s.1 A x (D (i :: s.2) B x) := by
      intro s _
      rw [fderiv_clm_apply (diffAt_D hU hA s.1 hx) (diffAt_D hU hB s.2 hx)]
      rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
        ← D_cons, ← D_cons, add_comm]
    show fderiv ℝ (D α fun y => A y (B y)) x (planeDir i) = _
    rw [he.fderiv_eq,
      fderiv_listSum hU _ _ (fun s _ => (contDiffOn_D hU hA s.1).clm_apply (contDiffOn_D hU hB s.2)) hx]
    rw [List.map_congr_left hterm, sum_map_add_distrib]
    simp only [splits, List.map_append, List.sum_append, List.map_map, Function.comp_def]

/-! ### Monomials in the expansion of `x ↦ j (v x)` -/

variable {n : ℕ}

/-- A monomial of the expansion: a scalar product `sc` of directional derivatives of `v` times an
iterated derivative `Jp j P` of `j`. -/
structure Tm (n : ℕ) where
  sc : List (List (Fin 2) × Fin (2 * n))
  P : List (Fin (2 * n))

/-- Evaluation of a monomial. -/
def evT (j : BallModel n → BallModel n →L[ℝ] BallModel n) (v : PlaneCoord → BallModel n) (T : Tm n)
    (x : PlaneCoord) : BallModel n →L[ℝ] BallModel n :=
  scProd v T.sc x • (Jp j T.P) (v x)

/-- The monomials produced by differentiating one monomial in direction `i`. -/
def dTm (n : ℕ) (i : Fin 2) (T : Tm n) : List (Tm n) :=
  (dSc i T.sc).map (fun sc' => ⟨sc', T.P⟩) ++
    List.ofFn (fun p : Fin (2 * n) => ⟨([i], p) :: T.sc, p :: T.P⟩)

/-- All monomials of order `α`. -/
def Ts (n : ℕ) : List (Fin 2) → List (Tm n)
  | [] => [⟨[], []⟩]
  | i :: α => (Ts n α).flatMap (dTm n i)

theorem lineEvT (j : BallModel n → BallModel n →L[ℝ] BallModel n) {v : PlaneCoord → BallModel n}
    {Ω : Set PlaneCoord} (hΩ : IsOpen Ω) (hv : ContDiffOn ℝ ∞ v Ω) (hj : ContDiffOn ℝ ∞ j (ball 0 1))
    (hmaps : MapsTo v Ω (ball 0 1)) (T : Tm n) (i : Fin 2) {x : PlaneCoord} (hx : x ∈ Ω) :
    HasDerivAt (fun t : ℝ => evT j v T (x + t • planeDir i))
      (((dTm n i T).map fun T' => evT j v T' x).sum) 0 := by
  have h := (lineScProd v hΩ hv T.sc i hx).smul (lineJp j v hΩ hv hj hmaps T.P i hx)
  have e1 : ((dTm n i T).map fun T' => evT j v T' x).sum =
      scProd v T.sc x • (∑ p, D [i] v x p • Jp j (p :: T.P) (v x)) +
        ((dSc i T.sc).map fun sc' => scProd v sc' x).sum • (Jp j T.P) (v x) := by
    have eA : ((dSc i T.sc).map fun sc' => scProd v sc' x • (Jp j T.P) (v x)).sum =
        ((dSc i T.sc).map fun sc' => scProd v sc' x).sum • (Jp j T.P) (v x) :=
      sum_map_smul_const _ _ _
    have eB : ∀ p : Fin (2 * n), scProd v (([i], p) :: T.sc) x • (Jp j (p :: T.P)) (v x)
        = scProd v T.sc x • (D [i] v x p • (Jp j (p :: T.P)) (v x)) := by
      intro p
      simp only [scProd, List.map_cons, List.prod_cons, smul_smul, mul_comm]
    simp only [dTm, List.map_append, List.map_map, Function.comp_def, List.sum_append, sum_map_ofFn,
      evT, eA, eB, Finset.smul_sum, add_comm]
  rw [e1]
  simpa only [zero_smul, add_zero] using h

theorem expand (j : BallModel n → BallModel n →L[ℝ] BallModel n) (v : PlaneCoord → BallModel n)
    {Ω : Set PlaneCoord} (hΩ : IsOpen Ω) (hv : ContDiffOn ℝ ∞ v Ω) (hj : ContDiffOn ℝ ∞ j (ball 0 1))
    (hmaps : MapsTo v Ω (ball 0 1)) (α : List (Fin 2)) :
    ∀ x ∈ Ω, D α (fun y => j (v y)) x = ((Ts n α).map fun T => evT j v T x).sum := by
  induction α with
  | nil =>
    intro x _
    show j (v x) = ((Ts n []).map fun T => evT j v T x).sum
    simp [Ts, evT, scProd, Jp, dirs]
  | cons i α ih =>
    intro x hx
    have hcj : ContDiffOn ℝ ∞ (j ∘ v) Ω := hj.comp hv hmaps
    have h1 : HasDerivAt (fun t : ℝ => D α (j ∘ v) (x + t • planeDir i))
        (D (i :: α) (j ∘ v) x) 0 := lineD' hΩ hcj α i hx
    have h2 : HasDerivAt (fun t : ℝ => ((Ts n α).map fun T => evT j v T (x + t • planeDir i)).sum)
        (((Ts n α).map fun T => ((dTm n i T).map fun T' => evT j v T' x).sum).sum) 0 :=
      hasDerivAt_listSum _ _ _ fun T _ => lineEvT j hΩ hv hj hmaps T i hx
    have h3 : (fun t : ℝ => D α (j ∘ v) (x + t • planeDir i)) =ᶠ[𝓝 0]
        fun t : ℝ => ((Ts n α).map fun T => evT j v T (x + t • planeDir i)).sum := by
      filter_upwards [eventually_line v hΩ hv hx i] with t ht
      exact ih (x + t • planeDir i) ht
    show D (i :: α) (j ∘ v) x = _
    rw [(h1.congr_of_eventuallyEq h3.symm).unique h2]
    show _ = (((Ts n α).flatMap (dTm n i)).map fun T => evT j v T x).sum
    rw [sum_map_flatMap]

/-! ### Combinatorics of the monomials -/

theorem dSc_length_list (i : Fin 2) (sc : List (List (Fin 2) × Fin (2 * n))) :
    (dSc i sc).length = sc.length := by
  induction sc with
  | nil => simp [dSc]
  | cons s t ih => simp [dSc, ih]

theorem dSc_length (i : Fin 2) (sc : List (List (Fin 2) × Fin (2 * n))) :
    ∀ sc' ∈ dSc i sc, sc'.length = sc.length := by
  induction sc with
  | nil => intro sc' h; simp [dSc] at h
  | cons s t ih =>
    intro sc' h
    rw [dSc, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨u, hu, rfl⟩
    · simp
    · simp [ih u hu]

theorem dSc_facts (i : Fin 2) (sc : List (List (Fin 2) × Fin (2 * n))) :
    ∀ sc' ∈ dSc i sc, (∀ s ∈ sc, 1 ≤ s.1.length) →
      (∀ s ∈ sc', 1 ≤ s.1.length) ∧ sc'.length = sc.length ∧
        (sc'.map fun s => s.1.length).sum = (sc.map fun s => s.1.length).sum + 1 := by
  induction sc with
  | nil => intro sc' h _; simp [dSc] at h
  | cons s t ih =>
    intro sc' h hs
    have hs1 : 1 ≤ s.1.length := hs s (List.mem_cons_self _ _)
    have ht : ∀ u ∈ t, 1 ≤ u.1.length := fun u hu => hs u (List.mem_cons_of_mem _ hu)
    rw [dSc, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨u, hu, rfl⟩
    · refine ⟨?_, ?_, ?_⟩
      · intro a ha
        rcases List.mem_cons.1 ha with rfl | ha
        · simp
        · exact ht a ha
      · simp
      · simp only [List.map_cons, List.sum_cons, List.length_cons]
        omega
    · obtain ⟨h1, h2, h3⟩ := ih u hu ht
      refine ⟨?_, ?_, ?_⟩
      · intro a ha
        rcases List.mem_cons.1 ha with rfl | ha
        · exact hs1
        · exact h1 a ha
      · simp [h2]
      · simp only [List.map_cons, List.sum_cons, h3]
        omega

theorem length_le_sum_of_pos {β : Type*} (l : List β) (f : β → ℕ) (h : ∀ a ∈ l, 1 ≤ f a) :
    l.length ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have h1 : 1 ≤ f a := h a (List.mem_cons_self _ _)
    have h2 := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem single_le_sum_map {β : Type*} (l : List β) (f : β → ℕ) (a : β) (h : a ∈ l) :
    f a ≤ (l.map f).sum := by
  induction l with
  | nil => simp at h
  | cons b t ih =>
    rcases List.mem_cons.1 h with rfl | h'
    · simp
    · have := ih h'
      simp only [List.map_cons, List.sum_cons]
      omega

theorem cast_length_mul {β : Type*} (l : List β) (C : ℝ) :
    (l.length : ℝ) * C = (l.map fun _ => C).sum := by
  rw [List.map_const', List.sum_replicate, nsmul_eq_mul]

theorem sum_map_le_length_mul {β : Type*} (l : List β) (f : β → ℝ) (C : ℝ) (h : ∀ a ∈ l, f a ≤ C) :
    (l.map f).sum ≤ (l.length : ℝ) * C := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have h1 := h a (List.mem_cons_self _ _)
    have h2 := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    rw [cast_length_mul] at h2 ⊢
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add h1 h2

theorem Ts_inv (n : ℕ) : ∀ (α : List (Fin 2)) (T : Tm n), T ∈ Ts n α →
    (∀ s ∈ T.sc, 1 ≤ s.1.length) ∧ (T.sc.map fun s => s.1.length).sum = α.length ∧
      T.sc.length = T.P.length := by
  intro α
  induction α with
  | nil =>
    intro T hT
    simp [Ts] at hT
    obtain ⟨rfl, rfl⟩ := hT
    simp
  | cons i α ih =>
    intro T hT
    change T ∈ (Ts n α).flatMap (dTm n i) at hT
    obtain ⟨T₀, hT₀, hT'⟩ := List.mem_flatMap.1 hT
    obtain ⟨h1, h2, h3⟩ := ih T₀ hT₀
    rw [dTm, List.mem_append] at hT'
    rcases hT' with h | h
    · obtain ⟨sc', hsc', rfl⟩ := List.mem_map.1 h
      obtain ⟨e1, e2, e3⟩ := dSc_facts i T₀.sc sc' hsc' h1
      refine ⟨e1, ?_, ?_⟩
      · show ((sc'.map fun s => s.1.length).sum : ℕ) = (i :: α).length
        rw [e3, List.length_cons, h2]
      · show sc'.length = T₀.P.length
        rw [e2, h3]
    · obtain ⟨p, rfl⟩ := Set.mem_range.1 ((List.mem_ofFn (fun p : Fin (2 * n) => (⟨([i], p) :: T₀.sc, p :: T₀.P⟩ : Tm n)) T).1 h)
      refine ⟨fun s hs => ?_, ?_, ?_⟩
      · rcases List.mem_cons.1 hs with rfl | hs
        · simp
        · exact h1 s hs
      · show ((([i], p) :: T₀.sc).map fun s => s.1.length).sum = (List.length (i :: α) : ℕ)
        simp only [List.map_cons, List.sum_cons, List.length_cons, List.length_nil, h2]
        omega
      · show (([i], p) :: T₀.sc).length = (p :: T₀.P).length
        simp [h3]

theorem dTm_weight_le (n : ℕ) (i : Fin 2) (T : Tm n) {E F : ℝ} (hE : 1 ≤ E)
    (hF : (T.sc.length : ℝ) + 2 * n * E ≤ F) :
    ((dTm n i T).map fun T' => E ^ (T'.sc.length : ℕ)).sum ≤ E ^ (T.sc.length : ℕ) * F := by
  have e1 : ((dSc i T.sc).map fun sc' => E ^ (sc'.length : ℕ)).sum =
      (T.sc.length : ℝ) * E ^ (T.sc.length : ℕ) := by
    have h : ∀ sc' ∈ dSc i T.sc, (E ^ (sc'.length : ℕ) : ℝ) = E ^ (T.sc.length : ℕ) := fun sc' hs => by
      rw [dSc_length i T.sc sc' hs]
    rw [List.map_congr_left h, ← cast_length_mul, dSc_length_list i T.sc]
  have e2 : (List.map (fun T' : Tm n => E ^ (T'.sc.length : ℕ))
      (List.ofFn fun p : Fin (2 * n) => (⟨([i], p) :: T.sc, p :: T.P⟩ : Tm n))).sum =
      2 * n * E ^ ((T.sc.length : ℕ) + 1) := by
    rw [sum_map_ofFn]
    have h : ∀ p : Fin (2 * n),
        (E ^ ((([i], p) :: T.sc).length : ℕ) : ℝ) = E ^ ((T.sc.length : ℕ) + 1) := fun p => by
      simp only [List.length_cons, List.length_singleton, Nat.add_comm]
    rw [Finset.sum_congr rfl (fun p _ => h p), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul]
    ring
  rw [dTm, List.map_append, List.sum_append, List.map_map]
  simp only [Function.comp_def]
  rw [e1, e2, pow_succ]
  calc (T.sc.length : ℝ) * E ^ (T.sc.length : ℕ) + 2 * n * (E ^ (T.sc.length : ℕ) * E)
      = E ^ (T.sc.length : ℕ) * ((T.sc.length : ℝ) + 2 * n * E) := by ring
    _ ≤ E ^ (T.sc.length : ℕ) * F := mul_le_mul_of_nonneg_left hF (pow_nonneg (by linarith) _)

theorem Ts_weight_le (n : ℕ) {E F : ℝ} (hE : 1 ≤ E) (k : ℕ) (hF : (k : ℝ) + 2 * n * E ≤ F) :
    ∀ α : List (Fin 2), α.length ≤ k →
      ((Ts n α).map fun T => E ^ (T.sc.length : ℕ)).sum ≤ F ^ (α.length : ℕ) := by
  intro α
  induction α with
  | nil => intro _; simp [Ts]
  | cons i α ih =>
    intro hk
    rw [List.length_cons] at hk
    have hF0 : 0 ≤ F := by
      have h1 : (0 : ℝ) ≤ 2 * n * E := by positivity
      linarith
    change (((Ts n α).flatMap (dTm n i)).map fun T => E ^ (T.sc.length : ℕ)).sum ≤ _
    rw [sum_map_flatMap]
    have step : ∀ T ∈ Ts n α,
        ((dTm n i T).map fun T' => E ^ (T'.sc.length : ℕ)).sum ≤ E ^ (T.sc.length : ℕ) * F := by
      intro T hT
      obtain ⟨h1, h2, h3⟩ := Ts_inv n α T hT
      refine dTm_weight_le n i T hE ?_
      have hlen : T.sc.length ≤ k := by
        have := length_le_sum_of_pos T.sc (fun s => s.1.length) h1
        omega
      exact le_trans (add_le_add_right (mod_cast hlen) _) hF
    calc (((Ts n α).map fun T => ((dTm n i T).map fun T' => E ^ (T'.sc.length : ℕ)).sum).sum)
        ≤ ((Ts n α).map fun T => E ^ (T.sc.length : ℕ) * F).sum := List.sum_le_sum step
      _ = ((Ts n α).map fun T => E ^ (T.sc.length : ℕ)).sum * F := List.sum_map_mul_right _ _ F
      _ ≤ F ^ (α.length : ℕ) * F := mul_le_mul_of_nonneg_right (ih (by omega)) hF0
      _ = F ^ ((List.length (i :: α) : ℕ)) := by rw [List.length_cons, pow_succ]

/-! ### Norm bounds for scalar products -/

/-- The product of the norms of the directional derivatives in a scalar product. -/
def absProd (v : PlaneCoord → BallModel n) (sc : List (List (Fin 2) × Fin (2 * n))) (x : PlaneCoord) : ℝ :=
  (sc.map fun s => ‖D s.1 v x‖).prod

theorem scProd_abs_le_absProd {v : PlaneCoord → BallModel n}
    {sc : List (List (Fin 2) × Fin (2 * n))} {x : PlaneCoord} : |scProd v sc x| ≤ absProd v sc x := by
  induction sc with
  | nil => simp [scProd, absProd]
  | cons s t ih =>
    have hprod : 0 ≤ absProd v t x := by
      apply List.prod_nonneg
      intro u hu
      obtain ⟨w, _, rfl⟩ := List.mem_map.1 hu
      exact norm_nonneg _
    simp only [scProd, absProd, List.map_cons, List.prod_cons, abs_mul]
    exact mul_le_mul (abs_coord_le (D s.1 v x) s.2) ih (abs_nonneg _) (norm_nonneg _)

theorem absProd_nonneg (v : PlaneCoord → BallModel n) (sc : List (List (Fin 2) × Fin (2 * n)))
    (x : PlaneCoord) : 0 ≤ absProd v sc x := by
  apply List.prod_nonneg
  intro u hu
  obtain ⟨w, _, rfl⟩ := List.mem_map.1 hu
  exact norm_nonneg _

theorem absProd_le {v : PlaneCoord → BallModel n} (sc : List (List (Fin 2) × Fin (2 * n)))
    {x : PlaneCoord} {Cv : ℝ} (hCv : 0 ≤ Cv) :
    (∀ s ∈ sc, ‖D s.1 v x‖ ≤ Cv) → absProd v sc x ≤ Cv ^ (sc.length : ℕ) := by
  induction sc with
  | nil => intro _; simp [absProd]
  | cons s t ih =>
    intro h
    have h1 : ‖D s.1 v x‖ ≤ Cv := h s (List.mem_cons_self _ _)
    have h2 := ih fun u hu => h u (List.mem_cons_of_mem _ hu)
    simp only [absProd, List.map_cons, List.prod_cons, List.length_cons]
    rw [pow_succ, mul_comm (Cv ^ (t.length : ℕ)) Cv]
    exact mul_le_mul h1 h2 (absProd_nonneg v t x) hCv

theorem scProd_abs_le {v : PlaneCoord → BallModel n} {sc : List (List (Fin 2) × Fin (2 * n))}
    {x : PlaneCoord} {Cv : ℝ} (hCv : 0 ≤ Cv) (h : ∀ s ∈ sc, ‖D s.1 v x‖ ≤ Cv) :
    |scProd v sc x| ≤ Cv ^ (sc.length : ℕ) :=
  (scProd_abs_le_absProd).trans (absProd_le sc hCv h)

/-! ### Difference bounds -/

/-- The telescoping bound for the difference of two scalar products. -/
def dP (a b ξ : PlaneCoord → BallModel n) : List (List (Fin 2) × Fin (2 * n)) → PlaneCoord → ℝ
  | [], _ => 0
  | s :: t, x => |D s.1 ξ x s.2| * absProd b t x + ‖D s.1 a x‖ * dP a b ξ t x

theorem dP_nonneg (a b ξ : PlaneCoord → BallModel n) (sc : List (List (Fin 2) × Fin (2 * n)))
    (x : PlaneCoord) : 0 ≤ dP a b ξ sc x := by
  induction sc with
  | nil => simp [dP]
  | cons s t ih =>
    have hprod : 0 ≤ absProd b t x := by
      apply List.prod_nonneg
      intro u hu
      obtain ⟨w, _, rfl⟩ := List.mem_map.1 hu
      exact norm_nonneg _
    simp only [dP]
    exact add_nonneg (mul_nonneg (abs_nonneg _) hprod) (mul_nonneg (norm_nonneg _) ih)

theorem scProd_sub_le {a b ξ : PlaneCoord → BallModel n} {x : PlaneCoord}
    (hsub : ∀ β : List (Fin 2), D β ξ x = D β a x - D β b x)
    (sc : List (List (Fin 2) × Fin (2 * n))) :
    |scProd a sc x - scProd b sc x| ≤ dP a b ξ sc x := by
  induction sc with
  | nil => simp [scProd, dP]
  | cons s t ih =>
    have hc : ∀ y : Fin (2 * n), D s.1 ξ x y = D s.1 a x y - D s.1 b x y := by
      intro y
      have h := congrArg (fun g : BallModel n => g y) (hsub s.1)
      simpa only [PiLp.sub_apply] using h
    have h1 : scProd a (s :: t) x = D s.1 a x s.2 * scProd a t x := by simp [scProd]
    have h2 : scProd b (s :: t) x = D s.1 b x s.2 * scProd b t x := by simp [scProd]
    rw [h1, h2]
    have key : D s.1 a x s.2 * scProd a t x - D s.1 b x s.2 * scProd b t x
        = (D s.1 a x s.2 - D s.1 b x s.2) * scProd b t x
          + D s.1 a x s.2 * (scProd a t x - scProd b t x) := by ring
    rw [key, ← hc s.2]
    simp only [dP]
    refine (abs_add _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left scProd_abs_le_absProd (abs_nonneg _)
    · rw [abs_mul]
      exact mul_le_mul (abs_coord_le (D s.1 a x) s.2) ih (abs_nonneg _) (norm_nonneg _)

theorem dP_le {a b ξ : PlaneCoord → BallModel n} (sc : List (List (Fin 2) × Fin (2 * n)))
    (x : PlaneCoord) {Cv : ℝ} (hCv : 1 ≤ Cv) :
    (∀ s ∈ sc, ‖D s.1 a x‖ ≤ Cv) → (∀ s ∈ sc, ‖D s.1 b x‖ ≤ Cv) →
      dP a b ξ sc x ≤ Cv ^ (sc.length : ℕ) * ((sc.map fun s => |D s.1 ξ x s.2|).sum) := by
  induction sc with
  | nil => intro _ _; simp [dP]
  | cons s t ih =>
    intro ha hb
    have hCv0 : 0 ≤ Cv := by linarith
    have h1 : ‖D s.1 a x‖ ≤ Cv := ha s (List.mem_cons_self _ _)
    have h2 := ih (fun u hu => ha u (List.mem_cons_of_mem _ hu)) fun u hu => hb u (List.mem_cons_of_mem _ hu)
    have hprod : absProd b t x ≤ Cv ^ (t.length : ℕ) :=
      absProd_le t hCv0 fun u hu => hb u (List.mem_cons_of_mem _ hu)
    have hpow : Cv ^ (t.length : ℕ) ≤ Cv ^ (t.length : ℕ) * Cv :=
      le_mul_of_one_le_right (pow_nonneg hCv0 _) hCv
    simp only [dP, List.map_cons, List.sum_cons, List.length_cons]
    calc |D s.1 ξ x s.2| * absProd b t x + ‖D s.1 a x‖ * dP a b ξ t x
        ≤ |D s.1 ξ x s.2| * Cv ^ (t.length : ℕ)
            + Cv * (Cv ^ (t.length : ℕ) * ((t.map fun s => |D s.1 ξ x s.2|).sum)) :=
          add_le_add (mul_le_mul_of_nonneg_left hprod (abs_nonneg _))
            (mul_le_mul h1 h2 (dP_nonneg a b ξ t x) hCv0)
      _ ≤ Cv ^ (t.length : ℕ) * Cv * |D s.1 ξ x s.2|
            + Cv * (Cv ^ (t.length : ℕ) * ((t.map fun s => |D s.1 ξ x s.2|).sum)) :=
          add_le_add ((le_of_eq (mul_comm _ _)).trans (mul_le_mul_of_nonneg_right hpow (abs_nonneg _))) le_rfl
      _ = Cv ^ ((s :: t).length : ℕ) * (|D s.1 ξ x s.2| + (t.map fun s => |D s.1 ξ x s.2|).sum) := by
          rw [List.length_cons, pow_succ]; ring

/-! ### Norm bounds for `Jp` and the monomials -/

theorem norm_Jp_le {j : BallModel n → BallModel n →L[ℝ] BallModel n} (hj : ContDiffOn ℝ ∞ j (ball 0 1))
    (P : List (Fin (2 * n))) {z : BallModel n} (hz : z ∈ ball 0 1) (B : ℝ)
    (hB : ∀ m ≤ P.length, ∀ z ∈ ball 0 1, ‖iteratedFDeriv ℝ m j z‖ ≤ B) :
    ‖Jp j P z‖ ≤ B := by
  have e : (P.map fun p => EuclideanSpace.single p (1 : ℝ)) =
      List.ofFn fun q : Fin P.length => EuclideanSpace.single (P.get q) (1 : ℝ) := by
    conv_lhs => rw [← List.ofFn_get P]
    rw [List.map_ofFn]
    rfl
  rw [Jp, e, dirs_ofFn isOpen_ball hj _ _ z hz]
  refine ((iteratedFDeriv ℝ P.length j z).le_opNorm _).trans ?_
  simpa using hB P.length (Nat.le_refl _) z hz

theorem fderiv_Jp {j : BallModel n → BallModel n →L[ℝ] BallModel n} (hj : ContDiffOn ℝ ∞ j (ball 0 1))
    (P : List (Fin (2 * n))) {z : BallModel n} (hz : z ∈ ball 0 1) (v : BallModel n) :
    fderiv ℝ (Jp j P) z v = ∑ p, v p • Jp j (p :: P) z := by
  conv_lhs => rw [← sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul]
  rfl

theorem Jp_lipschitz {j : BallModel n → BallModel n →L[ℝ] BallModel n} (hj : ContDiffOn ℝ ∞ j (ball 0 1))
    (P : List (Fin (2 * n))) (B : ℝ) (hB : 0 ≤ B)
    (hJB : ∀ z ∈ ball 0 1, ∀ m ≤ P.length + 1, ‖iteratedFDeriv ℝ m j z‖ ≤ B)
    {y x : BallModel n} (hy : y ∈ ball 0 1) (hx : x ∈ ball 0 1) :
    ‖Jp j P y - Jp j P x‖ ≤ 2 * n * B * ‖y - x‖ := by
  have hM : ∀ z ∈ ball 0 1, ‖fderiv ℝ (Jp j P) z‖ ≤ 2 * n * B := by
    intro z hz
    refine ContinuousLinearMap.opNorm_le_bound _ (show 0 ≤ 2 * n * B by positivity) fun v => ?_
    rw [fderiv_Jp hj P hz v]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ p : Fin (2 * n), ‖v p • Jp j (p :: P) z‖
        ≤ ∑ p : Fin (2 * n), ‖v‖ * B := by
          refine Finset.sum_le_sum fun p _ => ?_
          have hJ : ‖Jp j (p :: P) z‖ ≤ B :=
            norm_Jp_le hj (p :: P) hz B (fun m hm z' hz' => hJB z' hz' m (by simpa using hm))
          calc ‖v p • Jp j (p :: P) z‖ ≤ |v p| * ‖Jp j (p :: P) z‖ :=
                by simpa only [Real.norm_eq_abs] using norm_clm_smul_le _ _
            _ ≤ ‖v‖ * B := mul_le_mul (abs_coord_le v p) hJ (norm_nonneg _) (norm_nonneg _)
      _ = 2 * n * B * ‖v‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]; ring
  have hD : ∀ z ∈ ball 0 1, DifferentiableAt ℝ (Jp j P) z := fun z hz => diffAt_dirs isOpen_ball hj _ hz
  exact Convex.norm_image_sub_le_of_norm_fderiv_le hD hM (convex_ball (0 : BallModel n) 1) hx hy

theorem evT_diff_le (j : BallModel n → BallModel n →L[ℝ] BallModel n) (hj : ContDiffOn ℝ ∞ j (ball 0 1))
    {a b ξ : PlaneCoord → BallModel n} {x : PlaneCoord} (hax : a x ∈ ball 0 1) (hbx : b x ∈ ball 0 1)
    (hsub : ∀ β : List (Fin 2), D β ξ x = D β a x - D β b x)
    (T : Tm n) {Cv B Sx : ℝ} (hCv : 1 ≤ Cv) (hB : 0 ≤ B)
    (haC : ∀ s ∈ T.sc, ‖D s.1 a x‖ ≤ Cv)
    (hbC : ∀ s ∈ T.sc, ‖D s.1 b x‖ ≤ Cv)
    (hξS : ∀ s ∈ T.sc, ‖D s.1 ξ x‖ ≤ Sx) (hξ0 : ‖ξ x‖ ≤ Sx) (hSx : 0 ≤ Sx)
    (hJB : ∀ z ∈ ball 0 1, ∀ m ≤ T.P.length + 1, ‖iteratedFDeriv ℝ m j z‖ ≤ B) :
    ‖evT j a T x - evT j b T x‖ ≤
      Cv ^ (T.sc.length : ℕ) * (((T.sc.length : ℝ) * B + 2 * n * B) * Sx) := by
  have hCv0 : 0 ≤ Cv := by linarith
  have hsum : ((T.sc.map fun s => |D s.1 ξ x s.2|).sum) ≤ (T.sc.length : ℝ) * Sx :=
    sum_map_le_length_mul _ _ _ fun s hs => (abs_coord_le _ _).trans (hξS s hs)
  have hΔ : |scProd a T.sc x - scProd b T.sc x| ≤ Cv ^ (T.sc.length : ℕ) * ((T.sc.length : ℝ) * Sx) :=
    (scProd_sub_le hsub T.sc).trans
      ((dP_le T.sc x hCv haC hbC).trans (mul_le_mul_of_nonneg_left hsum (pow_nonneg hCv0 _)))
  have hJ1 : ‖(Jp j T.P) (a x)‖ ≤ B :=
    norm_Jp_le hj T.P hax B (fun m hm z hz => hJB z hz m (by omega))
  have hJ2 : ‖(Jp j T.P) (a x) - (Jp j T.P) (b x)‖ ≤ 2 * n * B * Sx := by
    rw [norm_sub_rev]
    refine (Jp_lipschitz hj T.P B hB hJB hbx hax).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hξ : a x - b x = ξ x := (hsub []).symm
    have hb : b x - a x = -(ξ x) := by rw [← neg_sub, hξ]
    rw [hb, norm_neg]
    exact hξ0
  have e : evT j a T x - evT j b T x =
      (scProd a T.sc x - scProd b T.sc x) • (Jp j T.P) (a x) +
        scProd b T.sc x • ((Jp j T.P) (a x) - (Jp j T.P) (b x)) := by
    simp only [evT]
    module
  rw [e]
  have h1 : ‖(scProd a T.sc x - scProd b T.sc x) • (Jp j T.P) (a x)‖ ≤
      Cv ^ (T.sc.length : ℕ) * ((T.sc.length : ℝ) * B * Sx) := by
    refine (norm_clm_smul_le _ _).trans ?_
    rw [Real.norm_eq_abs]
    refine (mul_le_mul hΔ hJ1 (norm_nonneg _)
      (mul_nonneg (pow_nonneg hCv0 _) (mul_nonneg (Nat.cast_nonneg _) hSx))).trans_eq ?_
    ring
  have h2 : ‖scProd b T.sc x • ((Jp j T.P) (a x) - (Jp j T.P) (b x))‖ ≤
      Cv ^ (T.sc.length : ℕ) * (2 * n * B * Sx) := by
    refine (norm_clm_smul_le _ _).trans ?_
    rw [Real.norm_eq_abs]
    exact mul_le_mul (scProd_abs_le hCv0 hbC) hJ2 (norm_nonneg _) (pow_nonneg hCv0 _)
  calc ‖(scProd a T.sc x - scProd b T.sc x) • (Jp j T.P) (a x) +
        scProd b T.sc x • ((Jp j T.P) (a x) - (Jp j T.P) (b x))‖
      ≤ ‖(scProd a T.sc x - scProd b T.sc x) • (Jp j T.P) (a x)‖ +
        ‖scProd b T.sc x • ((Jp j T.P) (a x) - (Jp j T.P) (b x))‖ := norm_add_le _ _
    _ ≤ Cv ^ (T.sc.length : ℕ) * ((T.sc.length : ℝ) * B * Sx) + Cv ^ (T.sc.length : ℕ) * (2 * n * B * Sx) :=
        add_le_add h1 h2
    _ = Cv ^ (T.sc.length : ℕ) * (((T.sc.length : ℝ) * B + 2 * n * B) * Sx) := by ring

/-! ### The two main estimates -/

/-- Bound for `‖D α (j ∘ a) - D α (j ∘ b)‖` in terms of the derivatives of `ξ = a - b`. -/
theorem diff_bound (j : BallModel n → BallModel n →L[ℝ] BallModel n)
    {a b ξ : PlaneCoord → BallModel n} {U : Set PlaneCoord} (hU : IsOpen U)
    (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U) (hξ : ContDiffOn ℝ ∞ ξ U)
    (hj : ContDiffOn ℝ ∞ j (ball 0 1)) (hmapsA : MapsTo a U (ball 0 1)) (hmapsB : MapsTo b U (ball 0 1))
    (hsub : ∀ β : List (Fin 2), ∀ y ∈ U, D β ξ y = D β a y - D β b y)
    (α : List (Fin 2)) {x : PlaneCoord} (hx : x ∈ U) (k : ℕ) (hak : α.length ≤ k) (Cv : ℝ)
    {F : ℝ} (hF : (k : ℝ) + 2 * n * Cv ≤ F) (hCv1 : 1 ≤ Cv) {B Sx : ℝ} (hB : 0 ≤ B)
    (haC : ∀ m ≤ α.length, ∀ y ∈ U, ‖iteratedFDeriv ℝ m a y‖ ≤ Cv)
    (hbC : ∀ m ≤ α.length, ∀ y ∈ U, ‖iteratedFDeriv ℝ m b y‖ ≤ Cv)
    (hξS : ∀ m ≤ α.length, ‖iteratedFDeriv ℝ m ξ x‖ ≤ Sx) (hξ0 : ‖ξ x‖ ≤ Sx) (hSx : 0 ≤ Sx)
    (hJB : ∀ z ∈ ball 0 1, ∀ m ≤ α.length + 1, ‖iteratedFDeriv ℝ m j z‖ ≤ B) :
    ‖D α (fun y => j (a y)) x - D α (fun y => j (b y)) x‖ ≤
      (((k : ℝ) * B + 2 * n * B) * Sx) * F ^ (α.length : ℕ) := by
  have hCv : 0 ≤ Cv := by linarith
  have hSx : 0 ≤ Sx := by
    have h := hξS 0 (Nat.zero_le _)
    rw [norm_iteratedFDeriv_zero] at h
    exact le_trans (norm_nonneg _) h
  have main : ((Ts n α).map fun T => Cv ^ (T.sc.length : ℕ) * (((T.sc.length : ℝ) * B + 2 * n * B) * Sx)).sum ≤
      (((k : ℝ) * B + 2 * n * B) * Sx) * F ^ (α.length : ℕ) := by
    have hC' : 0 ≤ (((k : ℝ) * B + 2 * n * B) * Sx) :=
      mul_nonneg (add_nonneg (mul_nonneg (by positivity) hB) (mul_nonneg (by positivity) hB)) hSx
    have e1 : ((Ts n α).map fun T => Cv ^ (T.sc.length : ℕ) * (((T.sc.length : ℝ) * B + 2 * n * B) * Sx)).sum ≤
        ((Ts n α).map fun T => Cv ^ (T.sc.length : ℕ) * (((k : ℝ) * B + 2 * n * B) * Sx)).sum := by
      refine List.sum_le_sum fun T hT => ?_
      obtain ⟨h1, h2, h3⟩ := Ts_inv n α T hT
      have hlenN : T.sc.length ≤ k := by
        have := length_le_sum_of_pos T.sc (fun s => s.1.length) h1
        omega
      have hlen : (T.sc.length : ℝ) ≤ (k : ℝ) := by exact_mod_cast hlenN
      have hLB : (T.sc.length : ℝ) * B ≤ (k : ℝ) * B := mul_le_mul_of_nonneg_right hlen hB
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (add_le_add_right hLB _) hSx)
        (pow_nonneg hCv _)
    have e2 : ((Ts n α).map fun T => Cv ^ (T.sc.length : ℕ) * (((k : ℝ) * B + 2 * n * B) * Sx)).sum =
        ((Ts n α).map fun T => Cv ^ (T.sc.length : ℕ)).sum * (((k : ℝ) * B + 2 * n * B) * Sx) :=
      List.sum_map_mul_right _ _ _
    exact (e1.trans (e2.trans_le (mul_le_mul_of_nonneg_right (Ts_weight_le n hCv1 k hF α hak) hC'))).trans_eq
      (by ring)
  rw [expand j a hU ha hj hmapsA α x hx, expand j b hU hb hj hmapsB α x hx, ← sum_map_sub_distrib]
  refine (norm_sum_map_le _ _ _ fun T hT => ?_).trans main
  obtain ⟨h1, h2, h3⟩ := Ts_inv n α T hT
  have hlen : T.sc.length ≤ α.length := by
    have := length_le_sum_of_pos T.sc (fun s => s.1.length) h1
    omega
  have hPlen : T.P.length ≤ α.length := by omega
  refine evT_diff_le j hj (hmapsA hx) (hmapsB hx) (fun β => hsub β x hx) T hCv1 hB ?_ ?_ ?_ hξ0 hSx ?_
  · intro s hs
    have hle : s.1.length ≤ α.length := le_trans (single_le_sum_map T.sc (fun s => s.1.length) s hs) h2.le
    exact (norm_D_le hU ha s.1 hx).trans (haC s.1.length hle x hx)
  · intro s hs
    have hle : s.1.length ≤ α.length := le_trans (single_le_sum_map T.sc (fun s => s.1.length) s hs) h2.le
    exact (norm_D_le hU hb s.1 hx).trans (hbC s.1.length hle x hx)
  · intro s hs
    have hle : s.1.length ≤ α.length := le_trans (single_le_sum_map T.sc (fun s => s.1.length) s hs) h2.le
    exact (norm_D_le hU hξ s.1 hx).trans (hξS s.1.length hle)
  · intro z hz m hm
    exact hJB z hz m (by omega)

/-- Bound for `‖D α (j ∘ v)‖`. -/
theorem compose_bound_k (j : BallModel n → BallModel n →L[ℝ] BallModel n)
    {v : PlaneCoord → BallModel n} {U : Set PlaneCoord} (hU : IsOpen U) (hv : ContDiffOn ℝ ∞ v U)
    (hj : ContDiffOn ℝ ∞ j (ball 0 1)) (hmaps : MapsTo v U (ball 0 1)) (α : List (Fin 2))
    {x : PlaneCoord} (hx : x ∈ U) (k : ℕ) (hak : α.length ≤ k) (Cv : ℝ)
    {F : ℝ} (hF : (k : ℝ) + 2 * n * Cv ≤ F) (hCv1 : 1 ≤ Cv) (B : ℝ) (hB : 0 ≤ B)
    (hvC : ∀ m ≤ k, ∀ y ∈ U, ‖iteratedFDeriv ℝ m v y‖ ≤ Cv)
    (hjB : ∀ z ∈ ball 0 1, ∀ m ≤ k, ‖iteratedFDeriv ℝ m j z‖ ≤ B) :
    ‖D α (fun y => j (v y)) x‖ ≤ B * F ^ (α.length : ℕ) := by
  have hCv : 0 ≤ Cv := by linarith
  rw [expand j v hU hv hj hmaps α x hx]
  have e : ((Ts n α).map fun T => Cv ^ (T.sc.length : ℕ) * B).sum =
      ((Ts n α).map fun T => Cv ^ (T.sc.length : ℕ)).sum * B := List.sum_map_mul_right _ _ _
  calc ‖((Ts n α).map fun T => evT j v T x).sum‖
      ≤ ((Ts n α).map fun T => Cv ^ (T.sc.length : ℕ) * B).sum := by
        refine norm_sum_map_le _ _ _ fun T hT => ?_
        obtain ⟨h1, h2, h3⟩ := Ts_inv n α T hT
        have hPlen : T.P.length ≤ k := by
          rw [← h3]
          exact le_trans (length_le_sum_of_pos T.sc (fun s => s.1.length) h1) (le_trans h2.le hak)
        rw [evT]
        refine (norm_clm_smul_le _ _).trans ?_
        rw [Real.norm_eq_abs]
        refine mul_le_mul ?_ ?_ (norm_nonneg _) (pow_nonneg hCv _)
        · exact scProd_abs_le hCv fun s hs => by
            have hle : s.1.length ≤ k :=
              le_trans (single_le_sum_map T.sc (fun s => s.1.length) s hs) (le_trans h2.le hak)
            exact (norm_D_le hU hv s.1 hx).trans (hvC s.1.length hle x hx)
        · exact norm_Jp_le hj T.P (hmaps hx) B fun m hm z hz => hjB z hz m (le_trans hm hPlen)
    _ = ((Ts n α).map fun T => Cv ^ (T.sc.length : ℕ)).sum * B := e
    _ ≤ F ^ (α.length : ℕ) * B := mul_le_mul_of_nonneg_right (Ts_weight_le n hCv1 k hF α hak) hB
    _ = B * F ^ (α.length : ℕ) := by ring

end ComposeAux
end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Estimate
