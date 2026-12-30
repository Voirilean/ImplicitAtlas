import Mathlib
import ImplicitAtlas.Specs.Full.HF.NeckDecaySplit
import ImplicitAtlas.Specs.Full.EL.AsymptoticAnalysis
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Estimate.Linear.Basic

/-!
# Coordinate and target transport for Pardon Lemma B.11.3 (`BubbleNeckGradBound`)

Identifies the domain `ℝ × ℝ` with `PlaneCoord = EuclideanSpace ℝ (Fin 2)` and the target
`AN.NeckTarget n = ℝ^n × ℝ^n` with `BallModel n = EuclideanSpace ℝ (Fin (2 * n))`,
matching `AN.bubbleUnitBall n` exactly with `Metric.ball (0 : BallModel n) 1` and
transporting `AN.BubbleStructureNear n J ε` (for `ε ≤ 1 / 2`) into uniform `C²` bounds
for the induced almost complex structure on `BallModel n`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckBubbleGrad

open MeasureTheory Metric Set Filter
open scoped ContDiff Topology RealInnerProductSpace
open ImplicitAtlas.Full
open ImplicitAtlas.Full.EL (BallModel PlaneCoord planeDir)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Estimate.LinearAux
  (D abs_coord_le)

/-! ### Domain equivalence `PlaneCoord ≃L[ℝ] ℝ × ℝ` -/

/-- Linear equivalence identifying `PlaneCoord = EuclideanSpace ℝ (Fin 2)` with `ℝ × ℝ`. -/
def eDomLin : PlaneCoord ≃ₗ[ℝ] ℝ × ℝ where
  toFun p := (p 0, p 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun q := q.1 • planeDir 0 + q.2 • planeDir 1
  left_inv p := by
    ext i
    fin_cases i <;> simp [planeDir]
  right_inv q := by
    ext <;> simp [planeDir]

/-- Continuous linear equivalence `PlaneCoord ≃L[ℝ] ℝ × ℝ`. -/
def eDom : PlaneCoord ≃L[ℝ] ℝ × ℝ :=
  eDomLin.toContinuousLinearEquiv

theorem eDom_apply (p : PlaneCoord) : eDom p = (p 0, p 1) := rfl

theorem eDom_symm_apply (q : ℝ × ℝ) :
    eDom.symm q = q.1 • planeDir 0 + q.2 • planeDir 1 := rfl

@[simp] theorem eDom_symm_coord_zero (q : ℝ × ℝ) : (eDom.symm q) 0 = q.1 := by
  simp [eDom_symm_apply, planeDir]

@[simp] theorem eDom_symm_coord_one (q : ℝ × ℝ) : (eDom.symm q) 1 = q.2 := by
  simp [eDom_symm_apply, planeDir]

@[simp] theorem eDom_planeDir_zero : eDom (planeDir 0) = (1, 0) := by
  rw [eDom_apply]
  ext <;> simp [planeDir]

@[simp] theorem eDom_planeDir_one : eDom (planeDir 1) = (0, 1) := by
  rw [eDom_apply]
  ext <;> simp [planeDir]

theorem norm_eDom_apply_le (p : PlaneCoord) : ‖eDom p‖ ≤ ‖p‖ := by
  rw [eDom_apply, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le (abs_coord_le p 0) (abs_coord_le p 1)

theorem norm_eDom_le : ‖(eDom : PlaneCoord →L[ℝ] ℝ × ℝ)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => ?_
  rw [one_mul]
  exact norm_eDom_apply_le p

theorem norm_eDom_symm_sq (q : ℝ × ℝ) : ‖eDom.symm q‖ ^ 2 = q.1 ^ 2 + q.2 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

theorem norm_eDom_symm_apply_le (q : ℝ × ℝ) : ‖eDom.symm q‖ ≤ Real.sqrt 2 * ‖q‖ := by
  have h1 : |q.1| ≤ ‖q‖ := by
    rw [Prod.norm_def, ← Real.norm_eq_abs]
    exact le_max_left ‖q.1‖ ‖q.2‖
  have h2 : |q.2| ≤ ‖q‖ := by
    rw [Prod.norm_def, ← Real.norm_eq_abs]
    exact le_max_right ‖q.1‖ ‖q.2‖
  have hsq : ‖eDom.symm q‖ ^ 2 ≤ (Real.sqrt 2 * ‖q‖) ^ 2 := by
    rw [norm_eDom_symm_sq, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have s1 : q.1 ^ 2 ≤ ‖q‖ ^ 2 := by
      rw [← sq_abs q.1]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have s2 : q.2 ^ 2 ≤ ‖q‖ ^ 2 := by
      rw [← sq_abs q.2]
      exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    linarith only [s1, s2]
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

theorem norm_eDom_symm_le : ‖(eDom.symm : ℝ × ℝ →L[ℝ] PlaneCoord)‖ ≤ Real.sqrt 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) norm_eDom_symm_apply_le

/-- Measurable equivalence matching `eDom.symm`. -/
def eDomMeas : ℝ × ℝ ≃ᵐ PlaneCoord :=
  MeasurableEquiv.finTwoArrow.symm.trans (EuclideanSpace.measurableEquiv (Fin 2)).symm

theorem eDomMeas_eq_symm (q : ℝ × ℝ) : eDomMeas q = eDom.symm q := by
  ext i
  fin_cases i
  · change q.1 = (eDom.symm q) 0
    simp
  · change q.2 = (eDom.symm q) 1
    simp

theorem measurePreserving_eDom_symm :
    MeasurePreserving (eDom.symm : ℝ × ℝ → PlaneCoord) volume volume := by
  have h : MeasurePreserving eDomMeas volume volume :=
    ((EuclideanSpace.volume_preserving_measurableEquiv (Fin 2)).symm
      (EuclideanSpace.measurableEquiv (Fin 2))).comp
      ((volume_preserving_finTwoArrow ℝ).symm MeasurableEquiv.finTwoArrow)
  have heq : (eDom.symm : ℝ × ℝ → PlaneCoord) = eDomMeas :=
    funext fun q => (eDomMeas_eq_symm q).symm
  rwa [heq]

theorem eDom_mem_unitSquare_of_ball {s₀ t₀ : ℝ} (hs₀ : |s₀| ≤ 1 / 2) (ht₀ : |t₀| ≤ 1 / 2)
    {x : PlaneCoord} (hx : x ∈ ball (eDom.symm (s₀, t₀)) (1 / 2)) :
    |(eDom x).1| ≤ 1 ∧ |(eDom x).2| ≤ 1 := by
  rw [mem_ball, dist_eq_norm] at hx
  have h0 : |x 0 - s₀| ≤ ‖x - eDom.symm (s₀, t₀)‖ := by
    have h := abs_coord_le (x - eDom.symm (s₀, t₀)) 0
    simpa [PiLp.sub_apply] using h
  have h1 : |x 1 - t₀| ≤ ‖x - eDom.symm (s₀, t₀)‖ := by
    have h := abs_coord_le (x - eDom.symm (s₀, t₀)) 1
    simpa [PiLp.sub_apply] using h
  have hx0 : |x 0| ≤ 1 := by
    have htri : |x 0| ≤ |x 0 - s₀| + |s₀| := by
      simpa [sub_add_cancel] using abs_add_le (x 0 - s₀) s₀
    linarith only [htri, h0, hx, hs₀]
  have hx1 : |x 1| ≤ 1 := by
    have htri : |x 1| ≤ |x 1 - t₀| + |t₀| := by
      simpa [sub_add_cancel] using abs_add_le (x 1 - t₀) t₀
    linarith only [htri, h1, hx, ht₀]
  exact ⟨hx0, hx1⟩

theorem eDom_mapsTo_unitSquare {s₀ t₀ : ℝ} (hs₀ : |s₀| ≤ 1 / 2) (ht₀ : |t₀| ≤ 1 / 2) :
    MapsTo (eDom : PlaneCoord → ℝ × ℝ) (ball (eDom.symm (s₀, t₀)) (1 / 2))
      (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
  intro x hx
  obtain ⟨h0, h1⟩ := eDom_mem_unitSquare_of_ball hs₀ ht₀ hx
  exact ⟨abs_le.1 h0, abs_le.1 h1⟩

/-! ### Target equivalence `AN.NeckTarget n ≃L[ℝ] BallModel n` -/

/-- Index equivalence splitting `Fin (2 * n)` into `Fin n ⊕ Fin n`. -/
def finSplit (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
  finSumFinEquiv.trans (finCongr (two_mul n).symm)

/-- Linear equivalence `AN.NeckTarget n ≃ₗ[ℝ] BallModel n`. -/
def eTgtLin (n : ℕ) : AN.NeckTarget n ≃ₗ[ℝ] BallModel n where
  toFun x := (WithLp.equiv 2 (Fin (2 * n) → ℝ)).symm fun i =>
    Sum.elim (fun j => x.1 j) (fun j => x.2 j) ((finSplit n).symm i)
  map_add' x y := by
    ext i
    change Sum.elim (fun j => (x + y).1 j) (fun j => (x + y).2 j) ((finSplit n).symm i) =
      Sum.elim (fun j => x.1 j) (fun j => x.2 j) ((finSplit n).symm i) +
        Sum.elim (fun j => y.1 j) (fun j => y.2 j) ((finSplit n).symm i)
    cases (finSplit n).symm i <;> rfl
  map_smul' c x := by
    ext i
    change Sum.elim (fun j => (c • x).1 j) (fun j => (c • x).2 j) ((finSplit n).symm i) =
      c * Sum.elim (fun j => x.1 j) (fun j => x.2 j) ((finSplit n).symm i)
    cases (finSplit n).symm i <;> rfl
  invFun y :=
    ((WithLp.equiv 2 (Fin n → ℝ)).symm fun j => y (finSplit n (Sum.inl j)),
     (WithLp.equiv 2 (Fin n → ℝ)).symm fun j => y (finSplit n (Sum.inr j)))
  left_inv x := by
    ext j
    · change Sum.elim (fun k => x.1 k) (fun k => x.2 k)
        ((finSplit n).symm (finSplit n (Sum.inl j))) = x.1 j
      simp
    · change Sum.elim (fun k => x.1 k) (fun k => x.2 k)
        ((finSplit n).symm (finSplit n (Sum.inr j))) = x.2 j
      simp
  right_inv y := by
    ext i
    change Sum.elim (fun k => y (finSplit n (Sum.inl k)))
      (fun k => y (finSplit n (Sum.inr k))) ((finSplit n).symm i) = y i
    cases h : (finSplit n).symm i with
    | inl j =>
      have hi : finSplit n (Sum.inl j) = i := by
        simpa [h] using (finSplit n).apply_symm_apply i
      dsimp only [Sum.elim_inl]
      rw [hi]
    | inr j =>
      have hi : finSplit n (Sum.inr j) = i := by
        simpa [h] using (finSplit n).apply_symm_apply i
      dsimp only [Sum.elim_inr]
      rw [hi]

/-- Continuous linear equivalence `AN.NeckTarget n ≃L[ℝ] BallModel n`. -/
def eTgt (n : ℕ) : AN.NeckTarget n ≃L[ℝ] BallModel n :=
  (eTgtLin n).toContinuousLinearEquiv

theorem eTgt_norm_sq (n : ℕ) (x : AN.NeckTarget n) :
    ‖eTgt n x‖ ^ 2 = ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  rw [← Fintype.sum_equiv (finSplit n)
    (fun s => ‖Sum.elim (fun j => x.1 j) (fun j => x.2 j) s‖ ^ 2)
    (fun i => ‖(eTgt n x) i‖ ^ 2)
    (fun s => by
      change ‖Sum.elim (fun j => x.1 j) (fun j => x.2 j) s‖ ^ 2 =
        ‖Sum.elim (fun j => x.1 j) (fun j => x.2 j) ((finSplit n).symm (finSplit n s))‖ ^ 2
      simp)]
  exact Fintype.sum_sum_type _

theorem eTgt_mem_ball_iff (n : ℕ) (x : AN.NeckTarget n) :
    eTgt n x ∈ ball (0 : BallModel n) 1 ↔ x ∈ AN.bubbleUnitBall n := by
  rw [mem_ball_zero_iff, AN.bubbleUnitBall, mem_setOf_eq]
  constructor
  · intro h
    rw [← eTgt_norm_sq]
    nlinarith only [h, norm_nonneg (eTgt n x)]
  · intro h
    rw [← eTgt_norm_sq] at h
    have hlt : ‖eTgt n x‖ < Real.sqrt 1 :=
      (Real.lt_sqrt (norm_nonneg _)).2 (by linarith only [h])
    simpa using hlt

theorem eTgt_symm_mem_bubbleUnitBall_iff (n : ℕ) (y : BallModel n) :
    (eTgt n).symm y ∈ AN.bubbleUnitBall n ↔ y ∈ ball (0 : BallModel n) 1 := by
  rw [← eTgt_mem_ball_iff, ContinuousLinearEquiv.apply_symm_apply]

theorem norm_eTgt_apply_le (n : ℕ) (x : AN.NeckTarget n) :
    ‖eTgt n x‖ ≤ Real.sqrt 2 * ‖x‖ := by
  have h1 : ‖x.1‖ ≤ ‖x‖ := le_max_left _ _
  have h2 : ‖x.2‖ ≤ ‖x‖ := le_max_right _ _
  have hsq : ‖eTgt n x‖ ^ 2 ≤ (Real.sqrt 2 * ‖x‖) ^ 2 := by
    rw [eTgt_norm_sq, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have s1 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have s2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    linarith only [s1, s2]
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

theorem norm_eTgt_le (n : ℕ) : ‖(eTgt n : AN.NeckTarget n →L[ℝ] BallModel n)‖ ≤ Real.sqrt 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) (norm_eTgt_apply_le n)

theorem norm_eTgt_symm_apply_le (n : ℕ) (y : BallModel n) : ‖(eTgt n).symm y‖ ≤ ‖y‖ := by
  set x := (eTgt n).symm y
  have hsq : ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [← eTgt_norm_sq, ContinuousLinearEquiv.apply_symm_apply]
  have h1 : ‖x.1‖ ≤ ‖y‖ :=
    le_of_sq_le_sq (by linarith only [hsq, sq_nonneg ‖x.2‖]) (norm_nonneg _)
  have h2 : ‖x.2‖ ≤ ‖y‖ :=
    le_of_sq_le_sq (by linarith only [hsq, sq_nonneg ‖x.1‖]) (norm_nonneg _)
  exact max_le h1 h2

theorem norm_eTgt_symm_le (n : ℕ) :
    ‖((eTgt n).symm : BallModel n →L[ℝ] AN.NeckTarget n)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
  rw [one_mul]
  exact norm_eTgt_symm_apply_le n y

/-! ### Transport of the almost complex structure `J` to `BallModel n` -/

/-- Conjugation of endomorphisms from `AN.NeckTarget n` to `BallModel n`. -/
def conjCLM (n : ℕ) :
    (AN.NeckTarget n →L[ℝ] AN.NeckTarget n) →L[ℝ] (BallModel n →L[ℝ] BallModel n) :=
  (ContinuousLinearMap.compL ℝ (BallModel n) (AN.NeckTarget n) (BallModel n)
    (eTgt n : AN.NeckTarget n →L[ℝ] BallModel n)).comp
    ((ContinuousLinearMap.compL ℝ (BallModel n) (AN.NeckTarget n) (AN.NeckTarget n)).flip
      ((eTgt n).symm : BallModel n →L[ℝ] AN.NeckTarget n))

@[simp] theorem conjCLM_apply (n : ℕ) (L : AN.NeckTarget n →L[ℝ] AN.NeckTarget n)
    (v : BallModel n) : conjCLM n L v = eTgt n (L ((eTgt n).symm v)) := rfl

theorem norm_conjCLM_apply_le (n : ℕ) (L : AN.NeckTarget n →L[ℝ] AN.NeckTarget n) :
    ‖conjCLM n L‖ ≤ Real.sqrt 2 * ‖L‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) fun v => ?_
  rw [conjCLM_apply]
  calc ‖eTgt n (L ((eTgt n).symm v))‖
      ≤ Real.sqrt 2 * ‖L ((eTgt n).symm v)‖ := norm_eTgt_apply_le n _
    _ ≤ Real.sqrt 2 * (‖L‖ * ‖(eTgt n).symm v‖) :=
        mul_le_mul_of_nonneg_left (L.le_opNorm _) (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt 2 * (‖L‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (norm_eTgt_symm_apply_le n v) (norm_nonneg _))
          (Real.sqrt_nonneg _)
    _ = Real.sqrt 2 * ‖L‖ * ‖v‖ := by ring

theorem norm_conjCLM_le (n : ℕ) : ‖conjCLM n‖ ≤ Real.sqrt 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) (norm_conjCLM_apply_le n)

theorem norm_conjCLM_Jstd_le (n : ℕ) : ‖conjCLM n (AN.Jstd n)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul, conjCLM_apply]
  set x := (eTgt n).symm v
  have hsq : ‖eTgt n (AN.Jstd n x)‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [eTgt_norm_sq, AN.Jstd_apply]
    simp only [norm_neg]
    rw [add_comm, ← eTgt_norm_sq, ContinuousLinearEquiv.apply_symm_apply]
  exact le_of_sq_le_sq (le_of_eq hsq) (norm_nonneg _)

/-- Transported almost complex structure on `BallModel n`. -/
def transportJ (n : ℕ) (J : AN.NeckTarget n → AN.NeckTarget n →L[ℝ] AN.NeckTarget n)
    (y : BallModel n) : BallModel n →L[ℝ] BallModel n :=
  conjCLM n (J ((eTgt n).symm y))

/-- Uniform `C²` package for an almost complex structure on the unit ball of `BallModel n`. -/
structure ModelJ (n : ℕ) (j : BallModel n → BallModel n →L[ℝ] BallModel n) : Prop where
  smooth : ContDiffOn ℝ ∞ j (ball (0 : BallModel n) 1)
  sq : ∀ y ∈ ball (0 : BallModel n) 1, ∀ v, j y (j y v) = -v
  norm_le : ∀ y ∈ ball (0 : BallModel n) 1, ‖j y‖ ≤ 2
  fderiv_le : ∀ y ∈ ball (0 : BallModel n) 1, ‖fderiv ℝ j y‖ ≤ 1
  fderiv2_apply_le : ∀ y ∈ ball (0 : BallModel n) 1, ∀ u v : BallModel n,
    ‖fderiv ℝ (fderiv ℝ j) y u v‖ ≤ ‖u‖ * ‖v‖

theorem sqrt_two_mul_half_le_one : Real.sqrt 2 * (1 / 2 : ℝ) ≤ 1 := by
  have hsq : (Real.sqrt 2 * (1 / 2 : ℝ)) ^ 2 ≤ 1 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  exact le_of_sq_le_sq hsq zero_le_one

theorem fderiv_apply_const {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F →L[ℝ] G} {y : E} (hf : DifferentiableAt ℝ f y) (u : E) (v : F) :
    fderiv ℝ f y u v = fderiv ℝ (fun z => f z v) y u := by
  rw [fderiv_clm_apply hf (differentiableAt_const v)]
  simp

theorem fderiv2_conj_comp {E F G H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Φ : G →L[ℝ] H) (A : E →L[ℝ] F) (J : F → G) {U : Set E} (hU : IsOpen U) {y : E} (hy : y ∈ U)
    (hJ1 : ∀ z ∈ U, DifferentiableAt ℝ J (A z))
    (hJ2 : DifferentiableAt ℝ (fderiv ℝ J) (A y))
    (hj2 : DifferentiableAt ℝ (fderiv ℝ fun z => Φ (J (A z))) y) (u v : E) :
    fderiv ℝ (fderiv ℝ fun z => Φ (J (A z))) y u v =
      Φ (fderiv ℝ (fderiv ℝ J) (A y) (A u) (A v)) := by
  have hev : (fun z => fderiv ℝ (fun x => Φ (J (A x))) z v) =ᶠ[𝓝 y]
      fun z => Φ (fderiv ℝ J (A z) (A v)) := by
    refine eventuallyEq_of_mem (hU.mem_nhds hy) fun z hz => ?_
    have h1 : HasFDerivAt (fun x => Φ (J (A x)))
        (Φ.comp ((fderiv ℝ J (A z)).comp A)) z :=
      Φ.hasFDerivAt.comp z ((hJ1 z hz).hasFDerivAt.comp z A.hasFDerivAt)
    rw [h1.fderiv]
    rfl
  rw [fderiv_apply_const hj2 u v, hev.fderiv_eq]
  have h1 : HasFDerivAt (fun z => fderiv ℝ J (A z)) ((fderiv ℝ (fderiv ℝ J) (A y)).comp A) y :=
    hJ2.hasFDerivAt.comp y A.hasFDerivAt
  have h2 : HasFDerivAt (fun z => fderiv ℝ J (A z) (A v))
      (((ContinuousLinearMap.apply ℝ G (A v)).comp (fderiv ℝ (fderiv ℝ J) (A y))).comp A) y := by
    have h := (ContinuousLinearMap.apply ℝ G (A v)).hasFDerivAt.comp y h1
    simpa only [ContinuousLinearMap.comp_assoc] using h
  have h3 : HasFDerivAt (fun z => Φ (fderiv ℝ J (A z) (A v)))
      (Φ.comp ((((ContinuousLinearMap.apply ℝ G (A v)).comp
        (fderiv ℝ (fderiv ℝ J) (A y))).comp A))) y :=
    Φ.hasFDerivAt.comp y h2
  rw [h3.fderiv]
  rfl

theorem modelJ_transport {n : ℕ} {J : AN.NeckTarget n → AN.NeckTarget n →L[ℝ] AN.NeckTarget n}
    {ε : ℝ} (hJ : AN.BubbleStructureNear n J ε) (hε : ε ≤ 1 / 2) :
    ModelJ n (transportJ n J) := by
  have hJinf : ContDiffOn ℝ ∞ J (AN.bubbleUnitBall n) := hJ.1.of_le le_top
  have hmaps : MapsTo ((eTgt n).symm : BallModel n → AN.NeckTarget n)
      (ball (0 : BallModel n) 1) (AN.bubbleUnitBall n) :=
    fun y hy => (eTgt_symm_mem_bubbleUnitBall_iff n y).2 hy
  have hsymm_cd : ContDiff ℝ ∞ ((eTgt n).symm : BallModel n → AN.NeckTarget n) :=
    ((eTgt n).symm : BallModel n →L[ℝ] AN.NeckTarget n).contDiff
  have hsmooth : ContDiffOn ℝ ∞ (transportJ n J) (ball (0 : BallModel n) 1) := by
    change ContDiffOn ℝ ∞ (fun y => conjCLM n (J ((eTgt n).symm y))) (ball 0 1)
    exact (conjCLM n).contDiff.comp_contDiffOn (hJinf.comp hsymm_cd.contDiffOn hmaps)
  have hopenB : IsOpen (AN.bubbleUnitBall n) := by
    have hpre : AN.bubbleUnitBall n = (eTgt n) ⁻¹' ball (0 : BallModel n) 1 := by
      ext x
      exact (eTgt_mem_ball_iff n x).symm
    rw [hpre]
    exact isOpen_ball.preimage (eTgt n).continuous
  have hJd_all : ∀ z ∈ ball (0 : BallModel n) 1, DifferentiableAt ℝ J ((eTgt n).symm z) :=
    fun z hz =>
      (hJinf.contDiffAt (hopenB.mem_nhds (hmaps hz))).differentiableAt (by exact_mod_cast le_top)
  have hfderiv_eq : ∀ y ∈ ball (0 : BallModel n) 1,
      fderiv ℝ (transportJ n J) y =
        (conjCLM n).comp ((fderiv ℝ J ((eTgt n).symm y)).comp
          ((eTgt n).symm : BallModel n →L[ℝ] AN.NeckTarget n)) := by
    intro y hy
    have h1 : HasFDerivAt (fun z => J ((eTgt n).symm z))
        ((fderiv ℝ J ((eTgt n).symm y)).comp ((eTgt n).symm : BallModel n →L[ℝ] AN.NeckTarget n))
        y :=
      (hJd_all y hy).hasFDerivAt.comp y
        ((eTgt n).symm : BallModel n →L[ℝ] AN.NeckTarget n).hasFDerivAt
    exact ((conjCLM n).hasFDerivAt.comp y h1).fderiv
  refine ⟨hsmooth, ?_, ?_, ?_, ?_⟩
  · intro y hy v
    have hxy := hmaps hy
    simp only [transportJ, conjCLM_apply, ContinuousLinearEquiv.symm_apply_apply]
    rw [(hJ.2 _ hxy).1, map_neg, ContinuousLinearEquiv.apply_symm_apply]
  · intro y hy
    have hxy := hmaps hy
    have hdiff : ‖J ((eTgt n).symm y) - AN.Jstd n‖ ≤ ε := (hJ.2 _ hxy).2.1
    have hdecomp : transportJ n J y =
        conjCLM n (AN.Jstd n) + conjCLM n (J ((eTgt n).symm y) - AN.Jstd n) := by
      simp only [transportJ, ← map_add, add_sub_cancel]
    rw [hdecomp]
    have h1 := norm_conjCLM_Jstd_le n
    have h2 : ‖conjCLM n (J ((eTgt n).symm y) - AN.Jstd n)‖ ≤ 1 :=
      (norm_conjCLM_apply_le n _).trans
        ((mul_le_mul_of_nonneg_left (hdiff.trans hε) (Real.sqrt_nonneg _)).trans
          sqrt_two_mul_half_le_one)
    exact (norm_add_le _ _).trans (by linarith only [h1, h2])
  · intro y hy
    have hxy := hmaps hy
    have h1 : ‖fderiv ℝ J ((eTgt n).symm y)‖ ≤ ε := by
      have h := (hJ.2 _ hxy).2.2.1
      rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] at h
    rw [hfderiv_eq y hy]
    calc ‖(conjCLM n).comp ((fderiv ℝ J ((eTgt n).symm y)).comp
            ((eTgt n).symm : BallModel n →L[ℝ] AN.NeckTarget n))‖
        ≤ ‖conjCLM n‖ * ‖(fderiv ℝ J ((eTgt n).symm y)).comp
            ((eTgt n).symm : BallModel n →L[ℝ] AN.NeckTarget n)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖conjCLM n‖ * (‖fderiv ℝ J ((eTgt n).symm y)‖ *
            ‖((eTgt n).symm : BallModel n →L[ℝ] AN.NeckTarget n)‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
            (ContinuousLinearMap.opNorm_nonneg _)
      _ ≤ Real.sqrt 2 * ((1 / 2 : ℝ) * 1) := by
          have ha : ‖fderiv ℝ J ((eTgt n).symm y)‖ *
              ‖((eTgt n).symm : BallModel n →L[ℝ] AN.NeckTarget n)‖ ≤ (1 / 2 : ℝ) * 1 :=
            mul_le_mul (h1.trans hε) (norm_eTgt_symm_le n)
              (ContinuousLinearMap.opNorm_nonneg _) (by norm_num)
          exact mul_le_mul (norm_conjCLM_le n) ha (by positivity) (Real.sqrt_nonneg _)
      _ ≤ 1 := by
          rw [mul_one]
          exact sqrt_two_mul_half_le_one
  · intro y hy u v
    have hxy := hmaps hy
    have h2 : ‖iteratedFDeriv ℝ 2 J ((eTgt n).symm y)‖ ≤ ε := (hJ.2 _ hxy).2.2.2
    have hle_inf : ((1 + 1 : ℕ∞) : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
    have hJd2 : DifferentiableAt ℝ (fderiv ℝ J) ((eTgt n).symm y) :=
      ((hJinf.contDiffAt (hopenB.mem_nhds hxy)).fderiv_right (m := 1) hle_inf).differentiableAt
        le_rfl
    have hfd_j_diff : DifferentiableAt ℝ (fderiv ℝ (transportJ n J)) y :=
      ((hsmooth.contDiffAt (isOpen_ball.mem_nhds hy)).fderiv_right (m := 1)
        hle_inf).differentiableAt le_rfl
    have hfd2 : fderiv ℝ (fderiv ℝ (transportJ n J)) y u v =
        conjCLM n (fderiv ℝ (fderiv ℝ J) ((eTgt n).symm y) ((eTgt n).symm u) ((eTgt n).symm v)) :=
      fderiv2_conj_comp (conjCLM n) ((eTgt n).symm : BallModel n →L[ℝ] AN.NeckTarget n) J
        isOpen_ball hy hJd_all hJd2 hfd_j_diff u v
    have hiter : fderiv ℝ (fderiv ℝ J) ((eTgt n).symm y) ((eTgt n).symm u) ((eTgt n).symm v) =
        iteratedFDeriv ℝ 2 J ((eTgt n).symm y) ![(eTgt n).symm u, (eTgt n).symm v] := by
      rw [iteratedFDeriv_two_apply]
      rfl
    rw [hfd2, hiter]
    have hle_iter : ‖iteratedFDeriv ℝ 2 J ((eTgt n).symm y)
          ![(eTgt n).symm u, (eTgt n).symm v]‖ ≤
        ‖iteratedFDeriv ℝ 2 J ((eTgt n).symm y)‖ * (‖u‖ * ‖v‖) := by
      refine ((iteratedFDeriv ℝ 2 J ((eTgt n).symm y)).le_opNorm _).trans ?_
      rw [Fin.prod_univ_two]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (norm_eTgt_symm_apply_le n u) (norm_eTgt_symm_apply_le n v)
          (norm_nonneg _) (norm_nonneg _))
        (norm_nonneg _)
    calc ‖conjCLM n (iteratedFDeriv ℝ 2 J ((eTgt n).symm y)
            ![(eTgt n).symm u, (eTgt n).symm v])‖
        ≤ Real.sqrt 2 * ‖iteratedFDeriv ℝ 2 J ((eTgt n).symm y)
            ![(eTgt n).symm u, (eTgt n).symm v]‖ := norm_conjCLM_apply_le n _
      _ ≤ Real.sqrt 2 * (‖iteratedFDeriv ℝ 2 J ((eTgt n).symm y)‖ * (‖u‖ * ‖v‖)) :=
          mul_le_mul_of_nonneg_left hle_iter (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt 2 * ((1 / 2 : ℝ) * (‖u‖ * ‖v‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (h2.trans hε) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
            (Real.sqrt_nonneg _)
      _ = (Real.sqrt 2 * (1 / 2 : ℝ)) * (‖u‖ * ‖v‖) := by ring
      _ ≤ 1 * (‖u‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_right sqrt_two_mul_half_le_one
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = ‖u‖ * ‖v‖ := one_mul _

/-! ### Transport of the map `u` and its energy -/

/-- Transported map `w : PlaneCoord → BallModel n` associated to `u : ℝ × ℝ → AN.NeckTarget n`. -/
def transportU (n : ℕ) (u : ℝ × ℝ → AN.NeckTarget n) (p : PlaneCoord) : BallModel n :=
  eTgt n (u (eDom p))

theorem fderiv_transportU {n : ℕ} {u : ℝ × ℝ → AN.NeckTarget n} {p : PlaneCoord}
    (hu : DifferentiableAt ℝ u (eDom p)) :
    fderiv ℝ (transportU n u) p =
      (eTgt n : AN.NeckTarget n →L[ℝ] BallModel n).comp
        ((fderiv ℝ u (eDom p)).comp (eDom : PlaneCoord →L[ℝ] ℝ × ℝ)) := by
  have h1 : HasFDerivAt (fun x => u (eDom x))
      ((fderiv ℝ u (eDom p)).comp (eDom : PlaneCoord →L[ℝ] ℝ × ℝ)) p :=
    hu.hasFDerivAt.comp p (eDom : PlaneCoord →L[ℝ] ℝ × ℝ).hasFDerivAt
  exact ((eTgt n : AN.NeckTarget n →L[ℝ] BallModel n).hasFDerivAt.comp p h1).fderiv

theorem transportU_D_zero {n : ℕ} {u : ℝ × ℝ → AN.NeckTarget n} {p : PlaneCoord}
    (hu : DifferentiableAt ℝ u (eDom p)) :
    D [0] (transportU n u) p = eTgt n (fderiv ℝ u (eDom p) (1, 0)) := by
  show fderiv ℝ (transportU n u) p (planeDir 0) = _
  rw [fderiv_transportU hu]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, eDom_planeDir_zero]

theorem transportU_D_one {n : ℕ} {u : ℝ × ℝ → AN.NeckTarget n} {p : PlaneCoord}
    (hu : DifferentiableAt ℝ u (eDom p)) :
    D [1] (transportU n u) p = eTgt n (fderiv ℝ u (eDom p) (0, 1)) := by
  show fderiv ℝ (transportU n u) p (planeDir 1) = _
  rw [fderiv_transportU hu]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, eDom_planeDir_one]

theorem norm_fderiv_u_le_transportU {n : ℕ} {u : ℝ × ℝ → AN.NeckTarget n} {s t : ℝ}
    (hu : DifferentiableAt ℝ u (s, t)) :
    ‖fderiv ℝ u (s, t)‖ ≤ Real.sqrt 2 * ‖fderiv ℝ (transportU n u) (eDom.symm (s, t))‖ := by
  set z := eDom.symm (s, t)
  have hz : eDom z = (s, t) := eDom.apply_symm_apply (s, t)
  have hfd : fderiv ℝ u (s, t) =
      ((eTgt n).symm : BallModel n →L[ℝ] AN.NeckTarget n).comp
        ((fderiv ℝ (transportU n u) z).comp (eDom.symm : ℝ × ℝ →L[ℝ] PlaneCoord)) := by
    rw [← hz, fderiv_transportU (hz.symm ▸ hu)]
    apply ContinuousLinearMap.ext
    intro q
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      eDom.apply_symm_apply, (eTgt n).symm_apply_apply]
  rw [hfd]
  calc ‖((eTgt n).symm : BallModel n →L[ℝ] AN.NeckTarget n).comp
          ((fderiv ℝ (transportU n u) z).comp (eDom.symm : ℝ × ℝ →L[ℝ] PlaneCoord))‖
      ≤ ‖((eTgt n).symm : BallModel n →L[ℝ] AN.NeckTarget n)‖ *
          ‖(fderiv ℝ (transportU n u) z).comp (eDom.symm : ℝ × ℝ →L[ℝ] PlaneCoord)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (‖fderiv ℝ (transportU n u) z‖ * ‖(eDom.symm : ℝ × ℝ →L[ℝ] PlaneCoord)‖) :=
        mul_le_mul (norm_eTgt_symm_le n) (ContinuousLinearMap.opNorm_comp_le _ _)
          (norm_nonneg _) zero_le_one
    _ ≤ 1 * (‖fderiv ℝ (transportU n u) z‖ * Real.sqrt 2) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left norm_eDom_symm_le (norm_nonneg _)) zero_le_one
    _ = Real.sqrt 2 * ‖fderiv ℝ (transportU n u) z‖ := by ring

theorem transportU_holo {n : ℕ}
    {J : AN.NeckTarget n → AN.NeckTarget n →L[ℝ] AN.NeckTarget n} {ε : ℝ}
    (hJ : AN.BubbleStructureNear n J ε)
    {u : ℝ × ℝ → AN.NeckTarget n}
    (hu_cd : ∀ z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ContDiffAt ℝ ⊤ u z)
    (hu_holo : ∀ s t : ℝ, |s| ≤ 1 → |t| ≤ 1 →
      u (s, t) ∈ AN.bubbleUnitBall n ∧
      fderiv ℝ u (s, t) (0, 1) = J (u (s, t)) (fderiv ℝ u (s, t) (1, 0)))
    {s₀ t₀ : ℝ} (hs₀ : |s₀| ≤ 1 / 2) (ht₀ : |t₀| ≤ 1 / 2) :
    ContDiffOn ℝ ∞ (transportU n u) (ball (eDom.symm (s₀, t₀)) (1 / 2)) ∧
      (∀ x ∈ ball (eDom.symm (s₀, t₀)) (1 / 2), transportU n u x ∈ ball (0 : BallModel n) 1) ∧
      (∀ x ∈ ball (eDom.symm (s₀, t₀)) (1 / 2),
        D [0] (transportU n u) x +
          transportJ n J (transportU n u x) (D [1] (transportU n u) x) = 0) := by
  have hmaps := eDom_mapsTo_unitSquare hs₀ ht₀
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have hcd : ContDiffAt ℝ ∞ u (eDom x) := (hu_cd (eDom x) (hmaps hx)).of_le le_top
    have h1 : ContDiffAt ℝ ∞ (transportU n u) x :=
      ((eTgt n : AN.NeckTarget n →L[ℝ] BallModel n).contDiff.contDiffAt.comp x
        (hcd.comp x (eDom : PlaneCoord →L[ℝ] ℝ × ℝ).contDiff.contDiffAt))
    exact h1.contDiffWithinAt
  · intro x hx
    obtain ⟨h0, h1⟩ := eDom_mem_unitSquare_of_ball hs₀ ht₀ hx
    exact (eTgt_mem_ball_iff n _).2 (hu_holo (eDom x).1 (eDom x).2 h0 h1).1
  · intro x hx
    obtain ⟨h0, h1⟩ := eDom_mem_unitSquare_of_ball hs₀ ht₀ hx
    have hmem : eDom x ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := ⟨abs_le.1 h0, abs_le.1 h1⟩
    have hdiff : DifferentiableAt ℝ u (eDom x) :=
      ((hu_cd (eDom x) hmem).of_le le_top).differentiableAt (by exact_mod_cast le_top)
    obtain ⟨hball, heq⟩ := hu_holo (eDom x).1 (eDom x).2 h0 h1
    rw [transportU_D_zero hdiff, transportU_D_one hdiff]
    simp only [transportJ, transportU, conjCLM_apply, ContinuousLinearEquiv.symm_apply_apply]
    rw [heq, (hJ.2 _ hball).1, map_neg, add_neg_cancel]

/-- Energy comparison from a ball inside `[-1, 1]²` to the iterated square integral. -/
theorem transportU_energy_le {n : ℕ} {u : ℝ × ℝ → AN.NeckTarget n}
    (hu_cd : ∀ z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ContDiffAt ℝ ⊤ u z)
    {s₀ t₀ : ℝ} (hs₀ : |s₀| ≤ 1 / 2) (ht₀ : |t₀| ≤ 1 / 2) :
    ∫ x in ball (eDom.symm (s₀, t₀)) (1 / 2),
      (‖D [0] (transportU n u) x‖ ^ 2 + ‖D [1] (transportU n u) x‖ ^ 2) ≤
      2 * ∫ s in Icc (-1 : ℝ) 1, ∫ t in Icc (-1 : ℝ) 1,
        (‖fderiv ℝ u (s, t) (1, 0)‖ ^ 2 + ‖fderiv ℝ u (s, t) (0, 1)‖ ^ 2) := by
  set S : Set (ℝ × ℝ) := Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1
  set S_p : Set PlaneCoord := eDom.symm '' S
  set B : Set PlaneCoord := ball (eDom.symm (s₀, t₀)) (1 / 2)
  set F : PlaneCoord → ℝ := fun x =>
    ‖D [0] (transportU n u) x‖ ^ 2 + ‖D [1] (transportU n u) x‖ ^ 2
  set G : ℝ × ℝ → ℝ := fun z =>
    ‖fderiv ℝ u z (1, 0)‖ ^ 2 + ‖fderiv ℝ u z (0, 1)‖ ^ 2
  have hBS : B ⊆ S_p := by
    intro x hx
    refine ⟨eDom x, eDom_mapsTo_unitSquare hs₀ ht₀ hx, eDom.symm_apply_apply x⟩
  have hGc : ContinuousOn G S := by
    intro z hz
    have hfd : ContDiffAt ℝ ∞ (fderiv ℝ u) z :=
      ((hu_cd z hz).of_le le_top).fderiv_right (m := ∞) (by exact_mod_cast le_top)
    have h1 : ContinuousAt (fun q => ‖fderiv ℝ u q (1, 0)‖ ^ 2) z :=
      ((hfd.clm_apply contDiffAt_const).continuousAt.norm).pow 2
    have h2 : ContinuousAt (fun q => ‖fderiv ℝ u q (0, 1)‖ ^ 2) z :=
      ((hfd.clm_apply contDiffAt_const).continuousAt.norm).pow 2
    exact (h1.add h2).continuousWithinAt
  have hGi : IntegrableOn G S :=
    hGc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hFc : ContinuousOn F S_p := by
    intro x hx
    rcases hx with ⟨z, hz, rfl⟩
    have hu_at : ContDiffAt ℝ ∞ u (eDom (eDom.symm z)) := by
      rw [eDom.apply_symm_apply]
      exact (hu_cd z hz).of_le le_top
    have hcd : ContDiffAt ℝ ∞ (transportU n u) (eDom.symm z) :=
      ((eTgt n : AN.NeckTarget n →L[ℝ] BallModel n).contDiff.contDiffAt.comp (eDom.symm z)
        (hu_at.comp (eDom.symm z) (eDom : PlaneCoord →L[ℝ] ℝ × ℝ).contDiff.contDiffAt))
    have hfd : ContDiffAt ℝ ∞ (fderiv ℝ (transportU n u)) (eDom.symm z) :=
      hcd.fderiv_right (m := ∞) (by exact_mod_cast le_top)
    have h1 : ContinuousAt (fun p => ‖D [0] (transportU n u) p‖ ^ 2) (eDom.symm z) :=
      ((hfd.clm_apply contDiffAt_const).continuousAt.norm).pow 2
    have h2 : ContinuousAt (fun p => ‖D [1] (transportU n u) p‖ ^ 2) (eDom.symm z) :=
      ((hfd.clm_apply contDiffAt_const).continuousAt.norm).pow 2
    exact (h1.add h2).continuousWithinAt
  have hS_p_comp : IsCompact S_p :=
    (isCompact_Icc.prod isCompact_Icc).image eDom.symm.continuous
  have hFi : IntegrableOn F S_p := hFc.integrableOn_compact hS_p_comp
  have hstep1 : ∫ x in B, F x ≤ ∫ x in S_p, F x :=
    setIntegral_mono_set hFi
      (Eventually.of_forall fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
      (HasSubset.Subset.eventuallyLE hBS)
  have hpre : eDom.symm ⁻¹' S_p = S :=
    Set.preimage_image_eq S eDom.symm.injective
  have hstep2 : ∫ x in S_p, F x = ∫ z in S, F (eDom.symm z) := by
    have h := measurePreserving_eDom_symm.setIntegral_preimage_emb
      eDom.symm.toHomeomorph.measurableEmbedding F S_p
    rw [hpre] at h
    exact h.symm
  have hpt : ∀ z ∈ S, F (eDom.symm z) ≤ 2 * G z := by
    intro z hz
    have hdiff : DifferentiableAt ℝ u (eDom (eDom.symm z)) := by
      rw [eDom.apply_symm_apply]
      exact ((hu_cd z hz).of_le le_top).differentiableAt (by exact_mod_cast le_top)
    show ‖D [0] (transportU n u) (eDom.symm z)‖ ^ 2 +
        ‖D [1] (transportU n u) (eDom.symm z)‖ ^ 2 ≤
      2 * (‖fderiv ℝ u z (1, 0)‖ ^ 2 + ‖fderiv ℝ u z (0, 1)‖ ^ 2)
    rw [transportU_D_zero hdiff, transportU_D_one hdiff, eDom.apply_symm_apply]
    have ha : ‖eTgt n (fderiv ℝ u z (1, 0))‖ ^ 2 ≤ 2 * ‖fderiv ℝ u z (1, 0)‖ ^ 2 := by
      have h := pow_le_pow_left₀ (norm_nonneg _) (norm_eTgt_apply_le n (fderiv ℝ u z (1, 0))) 2
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h
      exact h
    have hb : ‖eTgt n (fderiv ℝ u z (0, 1))‖ ^ 2 ≤ 2 * ‖fderiv ℝ u z (0, 1)‖ ^ 2 := by
      have h := pow_le_pow_left₀ (norm_nonneg _) (norm_eTgt_apply_le n (fderiv ℝ u z (0, 1))) 2
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h
      exact h
    linarith only [ha, hb]
  have hFcomp_i : IntegrableOn (fun z => F (eDom.symm z)) S := by
    have hc : ContinuousOn (fun z => F (eDom.symm z)) S :=
      hFc.comp eDom.symm.continuous.continuousOn (fun z hz => mem_image_of_mem _ hz)
    exact hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hstep3 : ∫ z in S, F (eDom.symm z) ≤ ∫ z in S, 2 * G z :=
    setIntegral_mono_on hFcomp_i (hGi.const_mul 2)
      (measurableSet_Icc.prod measurableSet_Icc) hpt
  have hstep4 : ∫ z in S, 2 * G z = 2 * ∫ s in Icc (-1 : ℝ) 1, ∫ t in Icc (-1 : ℝ) 1,
      (‖fderiv ℝ u (s, t) (1, 0)‖ ^ 2 + ‖fderiv ℝ u (s, t) (0, 1)‖ ^ 2) := by
    rw [integral_mul_left]
    congr 1
    have hprod : (volume : Measure (ℝ × ℝ)).restrict S =
        (volume.restrict (Icc (-1 : ℝ) 1)).prod (volume.restrict (Icc (-1 : ℝ) 1)) := by
      rw [Measure.volume_eq_prod, Measure.prod_restrict]
    have hGi' : Integrable G
        ((volume.restrict (Icc (-1 : ℝ) 1)).prod (volume.restrict (Icc (-1 : ℝ) 1))) := by
      rwa [← hprod]
    rw [hprod]
    exact integral_prod G hGi'
  exact hstep1.trans (hstep2.le.trans (hstep3.trans hstep4.le))

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.NeckBubbleGrad
