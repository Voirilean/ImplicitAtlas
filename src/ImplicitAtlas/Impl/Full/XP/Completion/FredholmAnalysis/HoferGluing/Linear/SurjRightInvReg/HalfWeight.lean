import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjRightInvReg.Neumann
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.Weight.Helpers

/-!
# One-sided smooth exponential weight and carrier bijection for `MixedWeightPiece`

Defines the one-sided smooth weight `halfExpWeight b₀ α y = exp (α * halfSmooth b₀ (y 1))`
which equals `exp (α * y 1)` on the `b₀`-end (`y 1 ≥ 2` after `reflectAt b₀`) and `1` on the
`!b₀`-end (`y 1 ≥ 2` after `reflectAt (!b₀)`).

Multiplication by `halfExpWeight b₀ (-X.δ)` maps `mixedSourceCarrier c b₀` (weight `0` on `b₀`,
weight `δ` on `!b₀`) bijectively onto `c.sourceCarrier` (weight `δ` on both ends), and similarly
maps `mixedTargetCarrier c b₀` bijectively onto `c.targetCarrier`, for any `FloerNormChoice`
with `2 ≤ c.cut`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjRightInvReg

open Set Filter Topology MeasureTheory
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open scoped Manifold ContDiff ENNReal

/-! ### One-sided smooth ramp `halfSmooth` and weight `halfExpWeight` -/

/-- A smooth function agreeing with the outward coordinate `±s` on end `b₀` (`|s| ≥ 2`) and
vanishing identically on the opposite side (`±s ≤ 1`). -/
def halfSmooth (b₀ : Bool) (s : ℝ) : ℝ :=
  if b₀ then Real.smoothTransition (s - 1) * s
  else Real.smoothTransition (-s - 1) * (-s)

theorem contDiff_halfSmooth (b₀ : Bool) : ContDiff ℝ ∞ (halfSmooth b₀) := by
  cases b₀ with
  | true =>
    change ContDiff ℝ ∞ (fun s : ℝ => Real.smoothTransition (s - 1) * s)
    exact (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).mul contDiff_id
  | false =>
    change ContDiff ℝ ∞ (fun s : ℝ => Real.smoothTransition (-s - 1) * (-s))
    exact (Real.smoothTransition.contDiff.comp (contDiff_id.neg.sub contDiff_const)).mul
      contDiff_id.neg

theorem halfSmooth_true_of_two_le {s : ℝ} (hs : 2 ≤ s) : halfSmooth true s = s := by
  simp only [halfSmooth, ↓reduceIte]
  rw [Real.smoothTransition.one_of_one_le (by linarith), one_mul]

theorem halfSmooth_true_of_le_one {s : ℝ} (hs : s ≤ 1) : halfSmooth true s = 0 := by
  simp only [halfSmooth, ↓reduceIte]
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

theorem halfSmooth_false_of_le_neg_two {s : ℝ} (hs : s ≤ -2) : halfSmooth false s = -s := by
  simp only [halfSmooth, Bool.false_eq_true, ↓reduceIte]
  rw [Real.smoothTransition.one_of_one_le (by linarith), one_mul]

theorem halfSmooth_false_of_neg_one_le {s : ℝ} (hs : -1 ≤ s) : halfSmooth false s = 0 := by
  simp only [halfSmooth, Bool.false_eq_true, ↓reduceIte]
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

/-- The one-sided exponential weight `φ_{b₀, α}(y) = exp (α * halfSmooth b₀ (y 1))`. -/
def halfExpWeight (b₀ : Bool) (α : ℝ) (y : PlaneCoord) : ℝ :=
  Real.exp (α * halfSmooth b₀ (y 1))

theorem contDiff_halfExpWeight (b₀ : Bool) (α : ℝ) : ContDiff ℝ ∞ (halfExpWeight b₀ α) := by
  unfold halfExpWeight
  have h1 : ContDiff ℝ ∞ (fun y : PlaneCoord => y 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff
  exact Real.contDiff_exp.comp (contDiff_const.mul ((contDiff_halfSmooth b₀).comp h1))

theorem halfExpWeight_periodic (b₀ : Bool) (α : ℝ) (y : PlaneCoord) :
    halfExpWeight b₀ α (y + planeDir 0) = halfExpWeight b₀ α y := by
  unfold halfExpWeight
  have h1 : (y + planeDir 0) 1 = y 1 := by
    simp [planeDir, EuclideanSpace.single_apply]
  rw [h1]

theorem halfExpWeight_mul_neg (b₀ : Bool) (α : ℝ) (y : PlaneCoord) :
    halfExpWeight b₀ α y * halfExpWeight b₀ (-α) y = 1 := by
  unfold halfExpWeight
  rw [← Real.exp_add]
  have : α * halfSmooth b₀ (y 1) + -α * halfSmooth b₀ (y 1) = 0 := by ring
  rw [this, Real.exp_zero]

theorem halfExpWeight_pos (b₀ : Bool) (α : ℝ) (y : PlaneCoord) :
    0 < halfExpWeight b₀ α y :=
  Real.exp_pos _

theorem halfExpWeight_reflectAt_self (b₀ : Bool) (α : ℝ) {y : PlaneCoord} (hy : 2 ≤ y 1) :
    halfExpWeight b₀ α (reflectAt b₀ y) = Real.exp (α * y 1) := by
  unfold halfExpWeight
  cases b₀ with
  | true =>
    change Real.exp (α * halfSmooth true (y 1)) = Real.exp (α * y 1)
    rw [halfSmooth_true_of_two_le hy]
  | false =>
    rw [Seminorm.reflectAt_apply_one, halfSmooth_false_of_le_neg_two (by linarith), neg_neg]

theorem halfExpWeight_reflectAt_other (b₀ : Bool) (α : ℝ) {y : PlaneCoord} (hy : 2 ≤ y 1) :
    halfExpWeight b₀ α (reflectAt (!b₀) y) = 1 := by
  unfold halfExpWeight
  cases b₀ with
  | true =>
    change Real.exp (α * halfSmooth true (reflectAt false y 1)) = 1
    rw [Seminorm.reflectAt_apply_one, halfSmooth_true_of_le_one (by linarith), mul_zero,
      Real.exp_zero]
  | false =>
    change Real.exp (α * halfSmooth false (y 1)) = 1
    rw [halfSmooth_false_of_neg_one_le (by linarith), mul_zero, Real.exp_zero]

theorem hasFDerivAt_halfExpWeight (b₀ : Bool) (α : ℝ) (y : PlaneCoord) :
    HasFDerivAt (halfExpWeight b₀ α)
      ((α * deriv (halfSmooth b₀) (y 1) * halfExpWeight b₀ α y) •
        (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ)) y := by
  have hρ : HasDerivAt (halfSmooth b₀) (deriv (halfSmooth b₀) (y 1)) (y 1) :=
    ((contDiff_halfSmooth b₀).differentiable (by simp) (y 1)).hasDerivAt
  have h1 : HasFDerivAt (fun z : PlaneCoord => z 1)
      (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ) y :=
    (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).hasFDerivAt
  have hcomp : HasFDerivAt (fun z : PlaneCoord => α * halfSmooth b₀ (z 1))
      ((α * deriv (halfSmooth b₀) (y 1)) •
        (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ)) y := by
    have := (hρ.const_mul α).hasFDerivAt.comp y h1
    convert this using 1
    ext v
    simp [mul_comm, mul_left_comm, mul_assoc]
  have hexp := (Real.hasDerivAt_exp (α * halfSmooth b₀ (y 1))).hasFDerivAt.comp y hcomp
  convert hexp using 1
  ext v
  simp [halfExpWeight, mul_comm, mul_left_comm, mul_assoc]

/-! ### Multiplication of sections and `(0, 1)`-forms by `halfExpWeight` -/

/-- Pointwise multiplication of a section by `halfExpWeight b₀ α`. -/
def mulAlongHalf {X : FloerCylinderInput} (b₀ : Bool) (α : ℝ) (ξ : FloerAlong X) :
    FloerAlong X :=
  fun y => halfExpWeight b₀ α y • ξ y

/-- Pointwise multiplication of a `(0, 1)`-form by `halfExpWeight b₀ α`. -/
def mulFormsHalf {X : FloerCylinderInput} (b₀ : Bool) (α : ℝ) (η : FloerForms X) :
    FloerForms X :=
  fun y => halfExpWeight b₀ α y • η y

theorem mulAlongHalf_neg_cancel {X : FloerCylinderInput} (b₀ : Bool) (α : ℝ) (ξ : FloerAlong X) :
    mulAlongHalf b₀ α (mulAlongHalf b₀ (-α) ξ) = ξ := by
  funext y
  simp only [mulAlongHalf, smul_smul, halfExpWeight_mul_neg, one_smul]

theorem mulAlongHalf_pos_cancel {X : FloerCylinderInput} (b₀ : Bool) (α : ℝ) (ξ : FloerAlong X) :
    mulAlongHalf b₀ (-α) (mulAlongHalf b₀ α ξ) = ξ := by
  simpa using mulAlongHalf_neg_cancel b₀ (-α) ξ

theorem mulFormsHalf_neg_cancel {X : FloerCylinderInput} (b₀ : Bool) (α : ℝ) (η : FloerForms X) :
    mulFormsHalf b₀ α (mulFormsHalf b₀ (-α) η) = η := by
  funext y
  simp only [mulFormsHalf, smul_smul, halfExpWeight_mul_neg, one_smul]

theorem mulFormsHalf_pos_cancel {X : FloerCylinderInput} (b₀ : Bool) (α : ℝ) (η : FloerForms X) :
    mulFormsHalf b₀ (-α) (mulFormsHalf b₀ α η) = η := by
  simpa using mulFormsHalf_neg_cancel b₀ (-α) η

private theorem localSobolev_mulAlongHalf {X : FloerCylinderInput} {m : ℕ} (b₀ : Bool) (α : ℝ)
    {ξ : FloerAlong X} (hξ : X.IsLocalSobolev m ξ) :
    X.IsLocalSobolev m (mulAlongHalf b₀ α ξ) := by
  intro P
  let M : PlaneCoord → Matrix (Fin P.dim) (Fin P.dim) ℝ :=
    fun y => Matrix.diagonal (fun _ => halfExpWeight b₀ α y)
  have hM : ∀ r : ℕ, ContDiffOn ℝ r (fun y i j => M y i j) Set.univ := by
    intro r
    refine contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j => ?_
    by_cases hij : i = j
    · subst hij
      simpa [M] using ((contDiff_halfExpWeight b₀ α).of_le (mod_cast le_top)).contDiffOn
    · simpa [M, hij] using (contDiffOn_const (c := (0 : ℝ)))
  have hrel : IsChartRelCompact P.region Set.univ := ⟨P.isCompact_closure, Set.subset_univ _⟩
  have hp : IsSobolevExponent (2 : ℝ≥0∞) := ⟨by norm_num, by norm_num⟩
  obtain ⟨_, _, hmul⟩ := ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.matrixMultiplier
    (Fin P.dim) Set.univ isOpen_univ M hM m 2 hp P.region P.isOpen_region hrel
  have hres := (hmul (P.expr ξ) (hξ P)).1
  have heq : (fun y => (M y).mulVec (P.expr ξ y)) = P.expr (mulAlongHalf b₀ α ξ) := by
    funext y i
    simp only [M, Matrix.mulVec_diagonal, FloerPatch.expr, mulAlongHalf, _root_.map_smul,
      Pi.smul_apply, smul_eq_mul]
  rwa [heq] at hres

private theorem tail_mulAlongHalf_self {X : FloerCylinderInput} {m : ℕ}
    {c : FloerNormChoice X} (hc : 2 ≤ c.cut) (b₀ : Bool) (α δ_in : ℝ)
    {ξ : FloerAlong X}
    (hξ : IsFloerTail m δ_in c.cut (X.tubeExpr b₀ (c.tube b₀) ξ)) :
    IsFloerTail m (δ_in - α) c.cut (X.tubeExpr b₀ (c.tube b₀) (mulAlongHalf b₀ α ξ)) := by
  have htail : IsFloerTail m (δ_in - α) c.cut
      (fun y i => Real.exp (α * y 1) * X.tubeExpr b₀ (c.tube b₀) ξ y i) :=
    isFloerTail_mul_exp (α := α) hξ
  obtain ⟨G, hG, hfin⟩ := htail
  refine ⟨G, fun i ab hab => ?_, hfin⟩
  have hagree : (fun y => Real.exp (α * y 1) * X.tubeExpr b₀ (c.tube b₀) ξ y i) =ᵐ[
      volume.restrict (endStrip c.cut)]
      fun y => X.tubeExpr b₀ (c.tube b₀) (mulAlongHalf b₀ α ξ) y i := by
    refine (ae_restrict_mem (Seminorm.isOpen_endStrip' c.cut).measurableSet).mono fun y hy => ?_
    have hy2 : 2 ≤ y 1 := le_trans hc hy.le
    simp only [FloerCylinderInput.tubeExpr, mulAlongHalf, _root_.map_smul, Pi.smul_apply,
      smul_eq_mul, halfExpWeight_reflectAt_self b₀ α hy2]
    rfl
  refine ⟨?_, (hG i ab hab).2.1, (hG i ab hab).2.2⟩
  exact ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.word_congr_left
    hagree _ _ (hG i ab hab).1

private theorem tail_mulAlongHalf_other {X : FloerCylinderInput} {m : ℕ}
    {c : FloerNormChoice X} (hc : 2 ≤ c.cut) (b₀ : Bool) (α δ_in : ℝ)
    {ξ : FloerAlong X}
    (hξ : IsFloerTail m δ_in c.cut (X.tubeExpr (!b₀) (c.tube (!b₀)) ξ)) :
    IsFloerTail m δ_in c.cut (X.tubeExpr (!b₀) (c.tube (!b₀)) (mulAlongHalf b₀ α ξ)) := by
  obtain ⟨G, hG, hfin⟩ := hξ
  refine ⟨G, fun i ab hab => ?_, hfin⟩
  have hagree : (fun y => X.tubeExpr (!b₀) (c.tube (!b₀)) ξ y i) =ᵐ[
      volume.restrict (endStrip c.cut)]
      fun y => X.tubeExpr (!b₀) (c.tube (!b₀)) (mulAlongHalf b₀ α ξ) y i := by
    refine (ae_restrict_mem (Seminorm.isOpen_endStrip' c.cut).measurableSet).mono fun y hy => ?_
    have hy2 : 2 ≤ y 1 := le_trans hc hy.le
    simp only [FloerCylinderInput.tubeExpr, mulAlongHalf, _root_.map_smul, Pi.smul_apply,
      smul_eq_mul, halfExpWeight_reflectAt_other b₀ α hy2, one_smul]
  refine ⟨?_, (hG i ab hab).2.1, (hG i ab hab).2.2⟩
  exact ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.word_congr_left
    hagree _ _ (hG i ab hab).1

/-- `mulAlongHalf b₀ (-X.δ)` maps `mixedSourceCarrier c b₀` into `c.sourceCarrier`. -/
theorem mulAlongHalf_mem_sourceCarrier {X : FloerCylinderInput}
    {c : FloerNormChoice X} (hc : 2 ≤ c.cut) (b₀ : Bool) {ξ : FloerAlong X}
    (hξ : ξ ∈ mixedSourceCarrier c b₀) :
    mulAlongHalf b₀ (-X.δ) ξ ∈ c.sourceCarrier := by
  refine ⟨?_, localSobolev_mulAlongHalf b₀ (-X.δ) hξ.2.1, fun b => ?_⟩
  · filter_upwards [hξ.1] with y hy
    simp only [mulAlongHalf, halfExpWeight_periodic, hy]
  · by_cases hb : b = b₀
    · subst hb
      have h0 := hξ.2.2 b
      simp only [mixedEndWeight, ↓reduceIte] at h0
      have h1 := tail_mulAlongHalf_self hc b (-X.δ) 0 h0
      simpa using h1
    · have hb' : b = !b₀ := by cases b <;> cases b₀ <;> simp_all
      subst hb'
      have h0 := hξ.2.2 (!b₀)
      simp only [mixedEndWeight, Bool.not_eq_self, ↓reduceIte] at h0
      exact tail_mulAlongHalf_other hc b₀ (-X.δ) X.δ h0

/-- `mulAlongHalf b₀ X.δ` maps `c.sourceCarrier` into `mixedSourceCarrier c b₀`. -/
theorem mulAlongHalf_mem_mixedSourceCarrier {X : FloerCylinderInput}
    {c : FloerNormChoice X} (hc : 2 ≤ c.cut) (b₀ : Bool) {ξ : FloerAlong X}
    (hξ : ξ ∈ c.sourceCarrier) :
    mulAlongHalf b₀ X.δ ξ ∈ mixedSourceCarrier c b₀ := by
  refine ⟨?_, localSobolev_mulAlongHalf b₀ X.δ hξ.2.1, fun b => ?_⟩
  · filter_upwards [hξ.1] with y hy
    simp only [mulAlongHalf, halfExpWeight_periodic, hy]
  · by_cases hb : b = b₀
    · subst hb
      simp only [mixedEndWeight, ↓reduceIte]
      have h1 := tail_mulAlongHalf_self hc b X.δ X.δ (hξ.2.2 b)
      simpa using h1
    · have hb' : b = !b₀ := by cases b <;> cases b₀ <;> simp_all
      subst hb'
      simp only [mixedEndWeight, Bool.not_eq_self, ↓reduceIte]
      exact tail_mulAlongHalf_other hc b₀ X.δ X.δ (hξ.2.2 (!b₀))

/-- `mulFormsHalf b₀ (-X.δ)` maps `mixedTargetCarrier c b₀` into `c.targetCarrier`. -/
theorem mulFormsHalf_mem_targetCarrier {X : FloerCylinderInput}
    {c : FloerNormChoice X} (hc : 2 ≤ c.cut) (b₀ : Bool) {η : FloerForms X}
    (hη : η ∈ mixedTargetCarrier c b₀) :
    mulFormsHalf b₀ (-X.δ) η ∈ c.targetCarrier := by
  refine ⟨?_, ?_, fun d => ?_⟩
  · filter_upwards [hη.1] with y hy
    simp only [mulFormsHalf, halfExpWeight_periodic, hy]
  · filter_upwards [hη.2.1] with y hy v
    simp only [mulFormsHalf, ContinuousLinearMap.smul_apply, hy v, _root_.map_smul, smul_neg]
  · have hcomp : (fun y => mulFormsHalf b₀ (-X.δ) η y (planeDir d)) =
        mulAlongHalf b₀ (-X.δ) (fun y => η y (planeDir d)) := rfl
    rw [hcomp]
    refine ⟨localSobolev_mulAlongHalf b₀ (-X.δ) (hη.2.2 d).1, fun b => ?_⟩
    by_cases hb : b = b₀
    · subst hb
      have h0 := (hη.2.2 d).2 b
      simp only [mixedEndWeight, ↓reduceIte] at h0
      have h1 := tail_mulAlongHalf_self hc b (-X.δ) 0 h0
      simpa using h1
    · have hb' : b = !b₀ := by cases b <;> cases b₀ <;> simp_all
      subst hb'
      have h0 := (hη.2.2 d).2 (!b₀)
      simp only [mixedEndWeight, Bool.not_eq_self, ↓reduceIte] at h0
      exact tail_mulAlongHalf_other hc b₀ (-X.δ) X.δ h0

/-- `mulFormsHalf b₀ X.δ` maps `c.targetCarrier` into `mixedTargetCarrier c b₀`. -/
theorem mulFormsHalf_mem_mixedTargetCarrier {X : FloerCylinderInput}
    {c : FloerNormChoice X} (hc : 2 ≤ c.cut) (b₀ : Bool) {η : FloerForms X}
    (hη : η ∈ c.targetCarrier) :
    mulFormsHalf b₀ X.δ η ∈ mixedTargetCarrier c b₀ := by
  refine ⟨?_, ?_, fun d => ?_⟩
  · filter_upwards [hη.1] with y hy
    simp only [mulFormsHalf, halfExpWeight_periodic, hy]
  · filter_upwards [hη.2.1] with y hy v
    simp only [mulFormsHalf, ContinuousLinearMap.smul_apply, hy v, _root_.map_smul, smul_neg]
  · have hcomp : (fun y => mulFormsHalf b₀ X.δ η y (planeDir d)) =
        mulAlongHalf b₀ X.δ (fun y => η y (planeDir d)) := rfl
    rw [hcomp]
    refine ⟨localSobolev_mulAlongHalf b₀ X.δ (hη.2.2 d).1, fun b => ?_⟩
    by_cases hb : b = b₀
    · subst hb
      simp only [mixedEndWeight, ↓reduceIte]
      have h1 := tail_mulAlongHalf_self hc b X.δ X.δ ((hη.2.2 d).2 b)
      simpa using h1
    · have hb' : b = !b₀ := by cases b <;> cases b₀ <;> simp_all
      subst hb'
      simp only [mixedEndWeight, Bool.not_eq_self, ↓reduceIte]
      exact tail_mulAlongHalf_other hc b₀ X.δ X.δ ((hη.2.2 d).2 (!b₀))

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjRightInvReg

end
