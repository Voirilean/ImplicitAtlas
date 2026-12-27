import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Pullback.Disc

/-!
# Pull back to a cylindrical end

Derivatives of `e^{δ d} c(z) ∂^{ab}u(z)` along the covering `z` of the punctured disc, the change
of variables over one period, and the limit passage to weak derivatives.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Pullback

open MeasureTheory Set Filter Metric Topology
open scoped ENNReal NNReal
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel

/-! ### The covering map -/

theorem sign_sq (dir : EndDirection) : dir.outwardSign ^ 2 = 1 := by
  cases dir <;> norm_num [EndDirection.outwardSign]

theorem dist_region (dir : EndDirection) (N : ℝ) (y : PlaneCoord) :
    (dir.region N).distance y = dir.outwardSign * (y 1 - N) := by
  cases dir <;> simp [EndDirection.region, CylinderRegion.distance, EndDirection.outwardSign]

def pr (i : Fin 2) : PlaneCoord →L[ℝ] ℝ := EuclideanSpace.proj i

@[simp] theorem pr_apply (i : Fin 2) (w : PlaneCoord) : pr i w = w i := rfl

/-- The linear fields `∂_j z = A_j z`. -/
def rot (s : ℝ) (j : Fin 2) : PlaneCoord →L[ℝ] PlaneCoord :=
  if j = 0 then (2 * Real.pi * s) • ((pr 1).smulRight (planeDir 0) - (pr 0).smulRight (planeDir 1))
  else (-s) • ContinuousLinearMap.id ℝ PlaneCoord

theorem rot0_0 (s : ℝ) (w : PlaneCoord) : rot s 0 w 0 = 2 * Real.pi * s * w 1 := by
  simp [rot, planeDir]

theorem rot0_1 (s : ℝ) (w : PlaneCoord) : rot s 0 w 1 = -(2 * Real.pi * s * w 0) := by
  simp [rot, planeDir]

theorem rot1_apply (s : ℝ) (w : PlaneCoord) (i : Fin 2) : rot s 1 w i = -s * w i := by
  simp [rot]

theorem bubble_apply0 (dir : EndDirection) (N : ℝ) (y : PlaneCoord) :
    bubbleParam dir N y 0 = Real.exp (-(dir.outwardSign * (y 1 - N)))
      * Real.cos (-dir.outwardSign * (2 * Real.pi) * y 0) := by
  simp [bubbleParam, dist_region]

theorem bubble_apply1 (dir : EndDirection) (N : ℝ) (y : PlaneCoord) :
    bubbleParam dir N y 1 = Real.exp (-(dir.outwardSign * (y 1 - N)))
      * Real.sin (-dir.outwardSign * (2 * Real.pi) * y 0) := by
  simp [bubbleParam, dist_region]

theorem norm_sq_plane (w : PlaneCoord) : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]

theorem norm_bubble (dir : EndDirection) (N : ℝ) (y : PlaneCoord) :
    ‖bubbleParam dir N y‖ = Real.exp (-(dir.outwardSign * (y 1 - N))) := by
  have h : ‖bubbleParam dir N y‖ ^ 2 = Real.exp (-(dir.outwardSign * (y 1 - N))) ^ 2 := by
    rw [norm_sq_plane, bubble_apply0, bubble_apply1, mul_pow, mul_pow, ← mul_add,
      Real.cos_sq_add_sin_sq, mul_one]
  exact (sq_eq_sq₀ (norm_nonneg _) (Real.exp_pos _).le).1 h

theorem contDiff_coord (i : Fin 2) {n : ℕ∞} : ContDiff ℝ n fun y : PlaneCoord => y i :=
  (pr i).contDiff

theorem smooth_bubble (dir : EndDirection) (N : ℝ) (n : ℕ) :
    ContDiff ℝ n (bubbleParam dir N) := by
  have h1 : ContDiff ℝ n fun y : PlaneCoord => Real.exp (-(dir.outwardSign * (y 1 - N))) :=
    (contDiff_const.mul ((contDiff_coord 1).sub contDiff_const)).neg.exp
  have h2 : ContDiff ℝ n fun y : PlaneCoord => -dir.outwardSign * (2 * Real.pi) * y 0 :=
    contDiff_const.mul (contDiff_coord 0)
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · show ContDiff ℝ n fun y => bubbleParam dir N y 0
    rw [funext (bubble_apply0 dir N)]
    exact h1.mul h2.cos
  · show ContDiff ℝ n fun y => bubbleParam dir N y 1
    rw [funext (bubble_apply1 dir N)]
    exact h1.mul h2.sin

theorem continuous_bubble (dir : EndDirection) (N : ℝ) : Continuous (bubbleParam dir N) :=
  (smooth_bubble dir N 0).continuous

theorem fderiv_bubble (dir : EndDirection) (N : ℝ) (y : PlaneCoord) (j : Fin 2) :
    fderiv ℝ (bubbleParam dir N) y (planeDir j)
      = rot dir.outwardSign j (bubbleParam dir N y) := by
  set s := dir.outwardSign with hs
  have hd : DifferentiableAt ℝ (bubbleParam dir N) y :=
    (smooth_bubble dir N 1).differentiable le_rfl y
  have hr : HasFDerivAt (fun y : PlaneCoord => Real.exp (-(s * (y 1 - N))))
      (Real.exp (-(s * (y 1 - N))) • -(s • pr 1)) y :=
    ((((pr 1).hasFDerivAt.sub_const N).const_mul s).neg).exp
  have hθ : HasFDerivAt (fun y : PlaneCoord => -s * (2 * Real.pi) * y 0)
      ((-s * (2 * Real.pi)) • pr 0) y := (pr 0).hasFDerivAt.const_mul _
  have key : ∀ i : Fin 2, ∀ L : PlaneCoord →L[ℝ] ℝ,
      HasFDerivAt (fun y => bubbleParam dir N y i) L y →
      (fderiv ℝ (bubbleParam dir N) y (planeDir j)) i = L (planeDir j) := by
    intro i L hL
    have h2 := (pr i).hasFDerivAt.comp y hd.hasFDerivAt
    have := h2.unique hL
    exact DFunLike.congr_fun this (planeDir j)
  have k0 := key 0 _ ((hr.mul hθ.cos).congr_of_eventuallyEq
    (Eventually.of_forall fun y => bubble_apply0 dir N y))
  have k1 := key 1 _ ((hr.mul hθ.sin).congr_of_eventuallyEq
    (Eventually.of_forall fun y => bubble_apply1 dir N y))
  ext i
  fin_cases i
  · show (fderiv ℝ (bubbleParam dir N) y (planeDir j)) 0 = rot s j (bubbleParam dir N y) 0
    rw [k0]
    fin_cases j
    · show _ = rot s 0 (bubbleParam dir N y) 0
      rw [rot0_0, bubble_apply1]
      simp [planeDir, ← hs]
      ring
    · show _ = rot s 1 (bubbleParam dir N y) 0
      rw [rot1_apply, bubble_apply0]
      simp [planeDir, ← hs]
      ring
  · show (fderiv ℝ (bubbleParam dir N) y (planeDir j)) 1 = rot s j (bubbleParam dir N y) 1
    rw [k1]
    fin_cases j
    · show _ = rot s 0 (bubbleParam dir N y) 1
      rw [rot0_1, bubble_apply0]
      simp [planeDir, ← hs]
      ring
    · show _ = rot s 1 (bubbleParam dir N y) 1
      rw [rot1_apply, bubble_apply1]
      simp [planeDir, ← hs]
      ring

theorem bubble_periodic (dir : EndDirection) (N : ℝ) (y : PlaneCoord) (m : ℤ) :
    bubbleParam dir N (y + (m : ℝ) • planeDir 0) = bubbleParam dir N y := by
  have h0 : (y + (m : ℝ) • planeDir 0) 0 = y 0 + m := by simp [planeDir]
  have h1 : (y + (m : ℝ) • planeDir 0) 1 = y 1 := by simp [planeDir]
  have key : ∀ n : ℤ, -dir.outwardSign * (2 * Real.pi) * (y 0 + m)
      = -dir.outwardSign * (2 * Real.pi) * y 0 + n * (2 * Real.pi) →
      bubbleParam dir N (y + (m : ℝ) • planeDir 0) = bubbleParam dir N y := by
    intro n hn
    ext i
    fin_cases i
    · show bubbleParam dir N (y + (m : ℝ) • planeDir 0) 0 = bubbleParam dir N y 0
      rw [bubble_apply0, bubble_apply0, h0, h1, hn, Real.cos_add_int_mul_two_pi]
    · show bubbleParam dir N (y + (m : ℝ) • planeDir 0) 1 = bubbleParam dir N y 1
      rw [bubble_apply1, bubble_apply1, h0, h1, hn, Real.sin_add_int_mul_two_pi]
  cases dir
  · refine key (-m) ?_
    simp [EndDirection.outwardSign]
    ring
  · refine key m ?_
    simp [EndDirection.outwardSign]
    ring

/-! ### Terms -/

structure Term (ι : Type) where
  c : PlaneCoord → ℝ
  i : ι
  a : ℕ
  b : ℕ

variable {ι : Type}

def kap (δ s : ℝ) (j : Fin 2) : ℝ := if j = 1 then δ * s else 0

def step (δ s : ℝ) (j : Fin 2) (τ : Term ι) : List (Term ι) :=
  [⟨fun w => kap δ s j * τ.c w + fderiv ℝ τ.c w (rot s j w), τ.i, τ.a, τ.b⟩,
   ⟨fun w => τ.c w * rot s j w 0, τ.i, τ.a + 1, τ.b⟩,
   ⟨fun w => τ.c w * rot s j w 1, τ.i, τ.a, τ.b + 1⟩]

def terms (δ s : ℝ) (E0 : List (Term ι)) : List (Fin 2) → List (Term ι)
  | [] => E0
  | j :: w => (terms δ s E0 w).flatMap (step δ s j)

/-- Smooth coefficient, homogeneous of degree `a + b + m`, derivative order at most `n`. -/
def Good (m n : ℕ) (τ : Term ι) : Prop :=
  Smooth τ.c ∧ (∀ (t : ℝ) (w : PlaneCoord), τ.c (t • w) = t ^ (τ.a + τ.b + m) * τ.c w)
    ∧ τ.a + τ.b ≤ n

theorem good_step {δ s : ℝ} {j : Fin 2} {m n : ℕ} {τ : Term ι} (h : Good m n τ) :
    ∀ τ' ∈ step δ s j τ, Good m (n + 1) τ' := by
  obtain ⟨hc, hhom, hn⟩ := h
  have hrot : ∀ l : Fin 2, Smooth fun w => rot s j w l := fun l q =>
    ((pr l).comp (rot s j)).contDiff
  have hmul : ∀ l : Fin 2, Smooth fun w => τ.c w * rot s j w l := fun l q =>
    (hc q).mul (hrot l q)
  have hhm : ∀ (l : Fin 2) (t : ℝ) (w : PlaneCoord),
      τ.c (t • w) * rot s j (t • w) l = t ^ (τ.a + τ.b + m + 1) * (τ.c w * rot s j w l) := by
    intro l t w
    rw [hhom, ContinuousLinearMap.map_smul, PiLp.smul_apply, smul_eq_mul, pow_succ]
    ring
  intro τ' hτ'
  simp only [step, List.mem_cons, List.not_mem_nil, or_false] at hτ'
  rcases hτ' with rfl | rfl | rfl
  · refine ⟨fun q => ?_, fun t w => ?_, hn.trans n.le_succ⟩
    · refine (contDiff_const.mul (hc q)).add ?_
      have h1 : ContDiff ℝ q (fderiv ℝ τ.c) :=
        (hc (q + 1)).fderiv_right (by exact_mod_cast le_rfl)
      exact h1.clm_apply (rot s j).contDiff
    · have hder : ∀ v : PlaneCoord,
          fderiv ℝ τ.c (t • w) (t • v) = t ^ (τ.a + τ.b + m) * fderiv ℝ τ.c w v := by
        intro v
        have hd : ∀ x, DifferentiableAt ℝ τ.c x := fun x => (hc 1).differentiable le_rfl x
        have h1 := (hd (t • w)).hasFDerivAt.comp w ((hasFDerivAt_id (𝕜 := ℝ) w).const_smul t)
        have h2 := (hd w).hasFDerivAt.const_mul (t ^ (τ.a + τ.b + m))
        have h3 : HasFDerivAt (fun x => τ.c (t • x))
            (t ^ (τ.a + τ.b + m) • fderiv ℝ τ.c w) w :=
          h2.congr_of_eventuallyEq (Eventually.of_forall fun x => hhom t x)
        have h4 := DFunLike.congr_fun (h1.unique h3) v
        simpa using h4
      show kap δ s j * τ.c (t • w) + fderiv ℝ τ.c (t • w) (rot s j (t • w))
        = t ^ (τ.a + τ.b + m) * (kap δ s j * τ.c w + fderiv ℝ τ.c w (rot s j w))
      rw [hhom, ContinuousLinearMap.map_smul, hder]
      ring
  · refine ⟨hmul 0, fun t w => ?_, show τ.a + 1 + τ.b ≤ n + 1 by omega⟩
    show τ.c (t • w) * rot s j (t • w) 0 = t ^ (τ.a + 1 + τ.b + m) * (τ.c w * rot s j w 0)
    rw [hhm]
    congr 2
    omega
  · refine ⟨hmul 1, fun t w => ?_, show τ.a + (τ.b + 1) ≤ n + 1 by omega⟩
    show τ.c (t • w) * rot s j (t • w) 1 = t ^ (τ.a + (τ.b + 1) + m) * (τ.c w * rot s j w 1)
    rw [hhm]
    congr 2
    omega

theorem good_terms {δ s : ℝ} {m : ℕ} {E0 : List (Term ι)} (h0 : ∀ τ ∈ E0, Good m 0 τ) :
    ∀ w : List (Fin 2), ∀ τ ∈ terms δ s E0 w, Good m w.length τ
  | [], τ, hτ => h0 τ hτ
  | j :: w, τ, hτ => by
    obtain ⟨σ, hσ, hτσ⟩ := List.mem_flatMap.1 hτ
    exact good_step (good_terms h0 w σ hσ) τ hτσ

/-! ### Assembled functions -/

def tm (δ : ℝ) (dir : EndDirection) (N : ℝ) (h : ι → ℕ → ℕ → PlaneCoord → ℝ) (τ : Term ι)
    (y : PlaneCoord) : ℝ :=
  Real.exp (δ * (dir.outwardSign * (y 1 - N)))
    * (τ.c (bubbleParam dir N y) * h τ.i τ.a τ.b (bubbleParam dir N y))

def asm (δ : ℝ) (dir : EndDirection) (N : ℝ) (h : ι → ℕ → ℕ → PlaneCoord → ℝ)
    (E : List (Term ι)) (y : PlaneCoord) : ℝ :=
  (E.map fun τ => tm δ dir N h τ y).sum

theorem asm_nil (δ : ℝ) (dir : EndDirection) (N : ℝ) (h : ι → ℕ → ℕ → PlaneCoord → ℝ) :
    asm δ dir N h [] = fun _ => 0 := rfl

theorem asm_cons (δ : ℝ) (dir : EndDirection) (N : ℝ) (h : ι → ℕ → ℕ → PlaneCoord → ℝ)
    (τ : Term ι) (E : List (Term ι)) :
    asm δ dir N h (τ :: E) = fun y => tm δ dir N h τ y + asm δ dir N h E y := by
  funext y
  simp [asm]

theorem asm_append (δ : ℝ) (dir : EndDirection) (N : ℝ) (h : ι → ℕ → ℕ → PlaneCoord → ℝ)
    (E E' : List (Term ι)) (y : PlaneCoord) :
    asm δ dir N h (E ++ E') y = asm δ dir N h E y + asm δ dir N h E' y := by
  simp [asm]

theorem asm_sub (δ : ℝ) (dir : EndDirection) (N : ℝ) (h h' : ι → ℕ → ℕ → PlaneCoord → ℝ)
    (E : List (Term ι)) (y : PlaneCoord) :
    asm δ dir N (fun i a b w => h i a b w - h' i a b w) E y
      = asm δ dir N h E y - asm δ dir N h' E y := by
  induction E with
  | nil => simp [asm]
  | cons τ E ih =>
    simp only [asm_cons]
    rw [ih]
    unfold tm
    ring

theorem measurable_tm {δ : ℝ} {dir : EndDirection} {N : ℝ} {h : ι → ℕ → ℕ → PlaneCoord → ℝ}
    {τ : Term ι} (hc : Continuous τ.c) (hh : ∀ i a b, Measurable (h i a b)) :
    Measurable (tm δ dir N h τ) := by
  have hz := (continuous_bubble dir N).measurable
  refine Measurable.mul ?_ ((hc.measurable.comp hz).mul ((hh _ _ _).comp hz))
  exact (Real.continuous_exp.comp (continuous_const.mul (continuous_const.mul
    ((pr 1).continuous.sub continuous_const)))).measurable

theorem measurable_asm {δ : ℝ} {dir : EndDirection} {N : ℝ} {h : ι → ℕ → ℕ → PlaneCoord → ℝ}
    (hh : ∀ i a b, Measurable (h i a b)) :
    ∀ E : List (Term ι), (∀ τ ∈ E, Continuous τ.c) → Measurable (asm δ dir N h E)
  | [], _ => by rw [asm_nil]; exact measurable_const
  | τ :: E, hE => by
    rw [asm_cons]
    exact (measurable_tm (hE τ (List.mem_cons_self _ _)) hh).add
      (measurable_asm hh E fun σ hσ => hE σ (List.mem_cons_of_mem _ hσ))

/-- The jet of a smooth family. -/
def jetOf (u : ι → PlaneCoord → ℝ) : ι → ℕ → ℕ → PlaneCoord → ℝ := fun i a b => mD a b (u i)

theorem smooth_tm {δ : ℝ} {dir : EndDirection} {N : ℝ} {u : ι → PlaneCoord → ℝ}
    (hu : ∀ i, Smooth (u i)) {τ : Term ι} (hc : Smooth τ.c) :
    Smooth (tm δ dir N (jetOf u) τ) := by
  intro q
  refine ContDiff.mul ?_ (((hc q).comp (smooth_bubble dir N q)).mul
    (((hu _).mD τ.a τ.b q).comp (smooth_bubble dir N q)))
  exact (contDiff_const.mul (contDiff_const.mul ((contDiff_coord 1).sub contDiff_const))).exp

theorem smooth_asm {δ : ℝ} {dir : EndDirection} {N : ℝ} {u : ι → PlaneCoord → ℝ}
    (hu : ∀ i, Smooth (u i)) :
    ∀ E : List (Term ι), (∀ τ ∈ E, Smooth τ.c) → Smooth (asm δ dir N (jetOf u) E)
  | [], _ => fun q => by rw [asm_nil]; exact contDiff_const
  | τ :: E, hE => fun q => by
    rw [asm_cons]
    exact (smooth_tm hu (hE τ (List.mem_cons_self _ _)) q).add
      (smooth_asm hu E (fun σ hσ => hE σ (List.mem_cons_of_mem _ hσ)) q)

theorem dd_tm {δ : ℝ} {dir : EndDirection} {N : ℝ} {u : ι → PlaneCoord → ℝ}
    (hu : ∀ i, Smooth (u i)) {τ : Term ι} (hc : Smooth τ.c) (j : Fin 2) (y : PlaneCoord) :
    fderiv ℝ (tm δ dir N (jetOf u) τ) y (planeDir j)
      = asm δ dir N (jetOf u) (step δ dir.outwardSign j τ) y := by
  set s := dir.outwardSign with hs
  set z := bubbleParam dir N with hz
  set v := mD τ.a τ.b (u τ.i) with hv
  have hvs : Smooth v := (hu _).mD _ _
  have hzd : DifferentiableAt ℝ z y := (smooth_bubble dir N 1).differentiable le_rfl y
  have he : HasFDerivAt (fun y : PlaneCoord => Real.exp (δ * (s * (y 1 - N))))
      (Real.exp (δ * (s * (y 1 - N))) • (δ • (s • pr 1))) y :=
    ((((pr 1).hasFDerivAt.sub_const N).const_mul s).const_mul δ).exp
  have h1 : HasFDerivAt (fun y => τ.c (z y)) ((fderiv ℝ τ.c (z y)).comp (fderiv ℝ z y)) y :=
    (((hc 1).differentiable le_rfl (z y)).hasFDerivAt).comp y hzd.hasFDerivAt
  have h2 : HasFDerivAt (fun y => v (z y)) ((fderiv ℝ v (z y)).comp (fderiv ℝ z y)) y :=
    (((hvs 1).differentiable le_rfl (z y)).hasFDerivAt).comp y hzd.hasFDerivAt
  have htot := he.mul (h1.mul h2)
  have hfun : tm δ dir N (jetOf u) τ
      = fun y => Real.exp (δ * (s * (y 1 - N))) * (τ.c (z y) * v (z y)) := rfl
  rw [hfun, htot.fderiv]
  have hfz : fderiv ℝ z y (planeDir j) = rot s j (z y) := fderiv_bubble dir N y j
  have hkap : δ * (s * pr 1 (planeDir j)) = kap δ s j := by
    unfold kap
    fin_cases j <;> simp [planeDir]
  have hsplit : fderiv ℝ v (z y) (rot s j (z y))
      = rot s j (z y) 0 * mD (τ.a + 1) τ.b (u τ.i) (z y)
        + rot s j (z y) 1 * mD τ.a (τ.b + 1) (u τ.i) (z y) := by
    conv_lhs => rw [eq_sum_planeDir (rot s j (z y))]
    rw [map_add, ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul, smul_eq_mul,
      smul_eq_mul, ← dd0_mD τ.a τ.b (u τ.i), ← dd1_mD (hu τ.i) τ.a τ.b]
    rfl
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, smul_eq_mul, Pi.mul_apply, hfz, hkap, hsplit]
  simp only [asm, step, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, tm, jetOf,
    ← hz, ← hs, ← hv]
  ring

theorem dd_asm {δ : ℝ} {dir : EndDirection} {N : ℝ} {u : ι → PlaneCoord → ℝ}
    (hu : ∀ i, Smooth (u i)) (j : Fin 2) (y : PlaneCoord) :
    ∀ E : List (Term ι), (∀ τ ∈ E, Smooth τ.c) →
      fderiv ℝ (asm δ dir N (jetOf u) E) y (planeDir j)
        = asm δ dir N (jetOf u) (E.flatMap (step δ dir.outwardSign j)) y
  | [], _ => by rw [asm_nil]; simp [asm]
  | τ :: E, hE => by
    have h1 := smooth_tm (δ := δ) (dir := dir) (N := N) hu (hE τ (List.mem_cons_self _ _))
    have h2 := smooth_asm (δ := δ) (dir := dir) (N := N) hu E
      (fun σ hσ => hE σ (List.mem_cons_of_mem _ hσ))
    have hd1 : DifferentiableAt ℝ (tm δ dir N (jetOf u) τ) y := (h1 1).differentiable le_rfl y
    have hd2 : DifferentiableAt ℝ (asm δ dir N (jetOf u) E) y := (h2 1).differentiable le_rfl y
    rw [asm_cons, fderiv_add hd1 hd2, ContinuousLinearMap.add_apply,
      dd_tm hu (hE τ (List.mem_cons_self _ _)),
      dd_asm hu j y E (fun σ hσ => hE σ (List.mem_cons_of_mem _ hσ)),
      List.flatMap_cons, asm_append]

/-! ### Change of variables over one period -/

theorem measurableSet_period (dir : EndDirection) (N : ℝ) :
    MeasurableSet (dir.region N).period := by
  have h0 : Measurable fun x : PlaneCoord => x 0 := (pr 0).continuous.measurable
  have h1 : Measurable fun x : PlaneCoord => x 1 := (pr 1).continuous.measurable
  cases dir
  · exact (measurableSet_le measurable_const h0).inter
      ((measurableSet_lt h0 measurable_const).inter (measurableSet_le measurable_const h1))
  · exact (measurableSet_le measurable_const h0).inter
      ((measurableSet_lt h0 measurable_const).inter (measurableSet_le h1 measurable_const))

theorem mem_period_iff (dir : EndDirection) (N : ℝ) (y : PlaneCoord) :
    y ∈ (dir.region N).period ↔ 0 ≤ y 0 ∧ y 0 < 1 ∧ 0 ≤ dir.outwardSign * (y 1 - N) := by
  cases dir <;> simp [CylinderRegion.period, EndDirection.region, EndDirection.outwardSign]

theorem mem_strip_iff (dir : EndDirection) (N : ℝ) (y : PlaneCoord) :
    y ∈ (dir.region N).strip ↔ 0 < dir.outwardSign * (y 1 - N) := by
  cases dir <;> simp [CylinderRegion.strip, EndDirection.region, EndDirection.outwardSign]

theorem det_bubble (dir : EndDirection) (N : ℝ) (y : PlaneCoord) :
    |(fderiv ℝ (bubbleParam dir N) y).det|
      = 2 * Real.pi * ‖bubbleParam dir N y‖ ^ 2 := by
  set b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis with hb
  have hbj : ∀ j, b j = planeDir j := fun j => by simp [hb, planeDir]
  have hM : ∀ i j, LinearMap.toMatrix b b (fderiv ℝ (bubbleParam dir N) y).toLinearMap i j
      = rot dir.outwardSign j (bubbleParam dir N y) i := by
    intro i j
    rw [LinearMap.toMatrix_apply, hbj, ContinuousLinearMap.coe_coe, fderiv_bubble]
    simp [hb]
  have hdet : (fderiv ℝ (bubbleParam dir N) y).det
      = -(2 * Real.pi * dir.outwardSign ^ 2 * ‖bubbleParam dir N y‖ ^ 2) := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, Matrix.det_fin_two, hM, hM, hM, hM,
      rot0_0, rot0_1, rot1_apply, rot1_apply, norm_sq_plane]
    ring
  rw [hdet, sign_sq, mul_one, abs_neg, abs_of_nonneg (by positivity)]

theorem injOn_bubble (dir : EndDirection) (N : ℝ) :
    InjOn (bubbleParam dir N) (dir.region N).period := by
  intro y hy y' hy' h
  rw [mem_period_iff] at hy hy'
  have hs : dir.outwardSign ≠ 0 := by
    cases dir <;> norm_num [EndDirection.outwardSign]
  have hn := congrArg (fun v : PlaneCoord => ‖v‖) h
  simp only [norm_bubble, Real.exp_eq_exp, neg_inj] at hn
  have h1 : y 1 = y' 1 := by
    have := mul_left_cancel₀ hs hn
    linarith
  have c0 := congrArg (fun v : PlaneCoord => v 0) h
  have c1 := congrArg (fun v : PlaneCoord => v 1) h
  simp only [bubble_apply0, bubble_apply1, h1] at c0 c1
  have c0' := mul_left_cancel₀ (Real.exp_pos _).ne' c0
  have c1' := mul_left_cancel₀ (Real.exp_pos _).ne' c1
  set θ := -dir.outwardSign * (2 * Real.pi) * y 0 with hθ
  set θ' := -dir.outwardSign * (2 * Real.pi) * y' 0 with hθ'
  have hcos : Real.cos (θ - θ') = 1 := by
    rw [Real.cos_sub, c0', c1', ← sq, ← sq, Real.cos_sq_add_sin_sq]
  obtain ⟨n, hn'⟩ := (Real.cos_eq_one_iff _).1 hcos
  have h2 : (n : ℝ) = -dir.outwardSign * (y 0 - y' 0) := by
    have h3 : (n : ℝ) * (2 * Real.pi) = (-dir.outwardSign * (y 0 - y' 0)) * (2 * Real.pi) := by
      rw [hn', hθ, hθ']
      ring
    exact mul_right_cancel₀ (by positivity) h3
  have h3 : |(n : ℝ)| < 1 := by
    have habs : |dir.outwardSign| = 1 := by
      cases dir <;> norm_num [EndDirection.outwardSign]
    rw [h2, abs_mul, abs_neg, habs, one_mul, abs_lt]
    constructor <;> linarith [hy.1, hy.2.1, hy'.1, hy'.2.1]
  have h4 : n = 0 := by
    have : |n| < 1 := by exact_mod_cast h3
    exact Int.abs_lt_one_iff.1 this
  have h5 : y 0 = y' 0 := by
    rw [h4, Int.cast_zero] at h2
    have := mul_eq_zero.1 h2.symm
    rcases this with h | h
    · exact absurd (neg_eq_zero.1 h) hs
    · linarith
  ext i
  fin_cases i
  · exact h5
  · exact h1

theorem lintegral_period_bubble (dir : EndDirection) (N : ℝ) (g : PlaneCoord → ℝ≥0∞) :
    ∫⁻ y in (dir.region N).period, g (bubbleParam dir N y)
      ≤ ∫⁻ w in bubbleDisc, ENNReal.ofReal ((‖w‖ ^ 2)⁻¹) * g w := by
  set P := (dir.region N).period with hP
  set z := bubbleParam dir N with hz
  set g' : PlaneCoord → ℝ≥0∞ := fun w =>
    ENNReal.ofReal ((2 * Real.pi * ‖w‖ ^ 2)⁻¹) * g w with hg'
  have hcv := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    (s := P) (f := z) (f' := fun y => fderiv ℝ z y) (measurableSet_period dir N)
    (fun y _ => ((smooth_bubble dir N 1).differentiable le_rfl y).hasFDerivAt.hasFDerivWithinAt)
    (injOn_bubble dir N) g'
  have h1 : ∫⁻ y in P, g (z y) = ∫⁻ w in z '' P, g' w := by
    rw [hcv]
    refine lintegral_congr fun y => ?_
    have hpos : 0 < ‖z y‖ := by
      rw [hz, norm_bubble]
      exact Real.exp_pos _
    have hd : |(fderiv ℝ z y).det| = 2 * Real.pi * ‖z y‖ ^ 2 := det_bubble dir N y
    rw [hg']
    dsimp only
    rw [hd, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]
  have himg : z '' P ⊆ closedBall (0 : PlaneCoord) 1 := by
    rintro _ ⟨y, hy, rfl⟩
    rw [hP, mem_period_iff] at hy
    rw [mem_closedBall_zero_iff, hz, norm_bubble, Real.exp_le_one_iff]
    linarith [hy.2.2]
  have hae : closedBall (0 : PlaneCoord) 1 =ᵐ[volume] bubbleDisc := by
    refine (ae_eq_set.2 ⟨?_, ?_⟩)
    · rw [bubbleDisc, closedBall_diff_ball]
      exact Measure.addHaar_sphere _ _ _
    · rw [bubbleDisc, diff_eq_empty.2 ball_subset_closedBall, measure_empty]
  rw [h1]
  refine (lintegral_mono_set himg).trans ?_
  rw [setLIntegral_congr hae]
  refine lintegral_mono fun w => mul_le_mul_right' (ENNReal.ofReal_le_ofReal ?_) _
  rcases eq_or_lt_of_le (norm_nonneg w) with h | h
  · simp [← h]
  · refine inv_anti₀ (by positivity) ?_
    nlinarith [Real.pi_gt_three, sq_nonneg ‖w‖]

/-- A compact subset of the strip is covered by finitely many periods. -/
theorem lintegral_compact_le (dir : EndDirection) (N : ℝ) {K : Set PlaneCoord} (hK : IsCompact K)
    (hKs : K ⊆ (dir.region N).strip) :
    ∃ n : ℕ, ∀ g : PlaneCoord → ℝ≥0∞, Measurable g →
      (∀ (y : PlaneCoord) (m : ℤ), g (y + (m : ℝ) • planeDir 0) = g y) →
      ∫⁻ y in K, g y ≤ n * ∫⁻ y in (dir.region N).period, g y := by
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  set I : Finset ℤ := Finset.Icc (-(⌈R⌉ + 1)) (⌈R⌉ + 1) with hI
  refine ⟨I.card, fun g hg hper => ?_⟩
  set P := (dir.region N).period with hP
  have hPm : MeasurableSet P := measurableSet_period dir N
  have hcover : ∀ y ∈ K, ∃ m ∈ I, y - (m : ℝ) • planeDir 0 ∈ P := by
    intro y hy
    refine ⟨⌊y 0⌋, ?_, ?_⟩
    · have h1 : |y 0| ≤ R := (coord_le_norm y 0).trans (hR y hy)
      rw [abs_le] at h1
      rw [hI, Finset.mem_Icc]
      constructor
      · rw [Int.le_floor]
        push_cast
        linarith [Int.le_ceil R]
      · have h2 : (⌊y 0⌋ : ℝ) ≤ (⌈R⌉ : ℝ) :=
          (Int.floor_le _).trans (h1.2.trans (Int.le_ceil R))
        have h3 : ⌊y 0⌋ ≤ ⌈R⌉ := by exact_mod_cast h2
        omega
    · have h0 : (y - (⌊y 0⌋ : ℝ) • planeDir 0) 0 = y 0 - ⌊y 0⌋ := by simp [planeDir]
      have h1 : (y - (⌊y 0⌋ : ℝ) • planeDir 0) 1 = y 1 := by simp [planeDir]
      have hs := (mem_strip_iff dir N y).1 (hKs hy)
      rw [hP, mem_period_iff, h0, h1]
      exact ⟨by linarith [Int.floor_le (y 0)], by linarith [Int.lt_floor_add_one (y 0)], hs.le⟩
  set F : ℤ → PlaneCoord → ℝ≥0∞ := fun m y =>
    P.indicator g (y - (m : ℝ) • planeDir 0) with hF
  have hFm : ∀ m, Measurable (F m) := fun m =>
    (hg.indicator hPm).comp (measurable_id.sub_const _)
  have hle : ∫⁻ y in K, g y ≤ ∫⁻ y, ∑ m ∈ I, F m y := by
    rw [← lintegral_indicator hK.measurableSet]
    refine lintegral_mono fun y => ?_
    by_cases hy : y ∈ K
    · rw [indicator_of_mem hy]
      obtain ⟨m, hm, hmem⟩ := hcover y hy
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun _ _ => zero_le _) hm)
      rw [hF]
      dsimp only
      rw [indicator_of_mem hmem]
      have := hper (y - (m : ℝ) • planeDir 0) m
      rwa [sub_add_cancel] at this
    · rw [indicator_of_not_mem hy]
      exact zero_le _
  have heach : ∀ m ∈ I, ∫⁻ y, F m y = ∫⁻ y in P, g y := by
    intro m _
    rw [hF]
    dsimp only
    rw [← lintegral_indicator hPm]
    exact lintegral_sub_right_eq_self (P.indicator g) _
  refine hle.trans (le_of_eq ?_)
  rw [lintegral_finset_sum _ fun m _ => hFm m, Finset.sum_congr rfl heach, Finset.sum_const,
    nsmul_eq_mul]

theorem isOpen_strip' (dir : EndDirection) (N : ℝ) : IsOpen (dir.region N).strip :=
  (dir.region N).isOpen_strip

/-- Almost everywhere equalities on the disc pull back to the strip. -/
theorem ae_bubble (dir : EndDirection) (N : ℝ) {p q : PlaneCoord → ℝ}
    (h : p =ᵐ[volume.restrict bubbleDisc] q) :
    (fun y => p (bubbleParam dir N y)) =ᵐ[volume.restrict (dir.region N).strip]
      fun y => q (bubbleParam dir N y) := by
  have h0 : (volume.restrict bubbleDisc) {w | ¬ p w = q w} = 0 := h
  obtain ⟨T, hsub, hTm, hT0⟩ := exists_measurable_superset_of_null h0
  set g : PlaneCoord → ℝ≥0∞ := fun y => T.indicator 1 (bubbleParam dir N y) with hg
  have hgm : Measurable g :=
    (measurable_one.indicator hTm).comp (continuous_bubble dir N).measurable
  have hper : ∀ (y : PlaneCoord) (m : ℤ), g (y + (m : ℝ) • planeDir 0) = g y := fun y m => by
    simp only [hg, bubble_periodic]
  have h1 : ∫⁻ y in (dir.region N).period, g y = 0 := by
    refine le_antisymm ?_ (zero_le _)
    refine (lintegral_period_bubble dir N (T.indicator 1)).trans (le_of_eq ?_)
    refine (lintegral_eq_zero_iff (((measurable_norm.pow_const 2).inv.ennreal_ofReal).mul
      (measurable_one.indicator hTm))).2 ?_
    have : ∀ᵐ w ∂(volume.restrict bubbleDisc), w ∉ T := measure_zero_iff_ae_nmem.1 hT0
    filter_upwards [this] with w hw
    simp [indicator_of_not_mem hw]
  -- exhaust the strip by compact sets
  have h2 : ∀ K : Set PlaneCoord, IsCompact K → K ⊆ (dir.region N).strip →
      ∫⁻ y in K, g y = 0 := by
    intro K hK hKs
    obtain ⟨n, hn⟩ := lintegral_compact_le dir N hK hKs
    refine le_antisymm ((hn g hgm hper).trans (le_of_eq ?_)) (zero_le _)
    rw [h1, mul_zero]
  have h3 : ∫⁻ y in (dir.region N).strip, g y = 0 := by
    have hcompact := (isOpen_strip' dir N).exists_iUnion_isClosed
    obtain ⟨F, hFc, hFs, hFu, hFmono⟩ := hcompact
    set Kn : ℕ → Set PlaneCoord := fun n => F n ∩ closedBall 0 n with hKn
    have hU : (dir.region N).strip = ⋃ n, Kn n := by
      apply Subset.antisymm
      · intro y hy
        rw [← hFu] at hy
        obtain ⟨a, ha⟩ := mem_iUnion.1 hy
        obtain ⟨b, hb⟩ := exists_nat_ge ‖y‖
        refine mem_iUnion.2 ⟨max a b, hFmono (le_max_left _ _) ha, ?_⟩
        rw [mem_closedBall_zero_iff]
        exact hb.trans (by exact_mod_cast le_max_right _ _)
      · exact iUnion_subset fun n => inter_subset_left.trans (hFs n)
    rw [hU]
    refine le_antisymm ((lintegral_iUnion_le _ _).trans (le_of_eq ?_)) (zero_le _)
    refine ENNReal.tsum_eq_zero.2 fun n => h2 _ ?_ (inter_subset_left.trans (hFs n))
    exact (isCompact_closedBall _ _).inter_left (hFc n)
  have h4 := (lintegral_eq_zero_iff hgm).1 h3
  filter_upwards [h4] with y hy
  by_contra hne
  have : bubbleParam dir N y ∈ T := hsub hne
  simp [hg, indicator_of_mem this] at hy

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Pullback
end
