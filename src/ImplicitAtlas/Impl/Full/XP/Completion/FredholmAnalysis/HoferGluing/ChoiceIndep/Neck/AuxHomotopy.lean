import ImplicitAtlas.Specs.Full.EL.FloerHoferOrientation
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Chart.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Correction.Basic

/-!
# Auxiliary stabilization homotopy invariance at a fixed Fredholm operator

Given a fixed Fredholm operator `D : W →L[ℝ] Y` between Banach spaces, a continuous path of
auxiliary maps `M : Interval → (Aux n →L[ℝ] Y)`, and a single right inverse `Q : Y →L[ℝ] Aux n × W`
such that `CanCorrect (augmented D (M t).toLinearMap) Q` holds for all `t ∈ [0, 1]`, the ratio of
`stabilizationScalar` at `t = 1` (with kernel frame pushed by `kernelChange`) to `stabilizationScalar`
at `t = 0` is strictly positive.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 800000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Neck

open ImplicitAtlas.Full.EL DetFrame FamilyDet
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Core
  (coord_frameChange)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Chart
  (push_refl_frame)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Sum
  (append_eq_of_compat push_append_refl)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Chart
  (V₀ D₀ fred₀ surj₀ trivial_frames shear addEquiv chart_add det_push_push continuous_det_family)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Correction
  (correctionAnalysis)

open scoped Topology

private theorem continuous_augmented_aux {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ}
    {X : Type} [TopologicalSpace X] (D : W →L[ℝ] Y)
    (M : X → (Aux n →L[ℝ] Y)) (hM : Continuous M) :
    Continuous fun t => augmented D (M t).toLinearMap := by
  have h : (fun t => augmented D (M t).toLinearMap) =
      fun t => (M t).comp (ContinuousLinearMap.fst ℝ (Aux n) W) +
        D.comp (ContinuousLinearMap.snd ℝ (Aux n) W) := by
    funext t
    exact ContinuousLinearMap.ext fun z => rfl
  rw [h]
  exact (hM.clm_comp continuous_const).add continuous_const

/-- Kernel equivalence induced by `kernelChange`, typed directly between `stabilizedKernel`s. -/
def auxKernelMove {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ}
    (D : W →L[ℝ] Y) (L₁ L₂ : Aux n →ₗ[ℝ] Y) (Q : Y →L[ℝ] Aux n × W)
    (h₁ : CanCorrect (augmented D L₁) Q) (h₂ : CanCorrect (augmented D L₂) Q) :
    stabilizedKernel D L₁ ≃ₗ[ℝ] stabilizedKernel D L₂ :=
  kernelChange h₁ h₂

@[simp] theorem auxKernelMove_self {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ}
    (D : W →L[ℝ] Y) (L : Aux n →ₗ[ℝ] Y) (Q : Y →L[ℝ] Aux n × W)
    (h : CanCorrect (augmented D L) Q) :
    auxKernelMove D L L Q h h = LinearEquiv.refl ℝ (stabilizedKernel D L) :=
  LinearEquiv.ext fun x => kernelChange_self h x

private theorem ratio_formula_at {W Y : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (D : W →L[ℝ] Y) (hD : fredholmCondition D) {n : ℕ}
    (L₀ L₁ : Aux n →ₗ[ℝ] Y) (Q : Y →L[ℝ] Aux n × W)
    (h₀ : CanCorrect (augmented D L₀) Q) (h₁ : CanCorrect (augmented D L₁) Q)
    (k₀ : Frame (stabilizedKernel D L₀)) (f : Frame (Aux n))
    (k' : Frame (stabilizedKernel D₀ (0 : Aux n →ₗ[ℝ] V₀))) (f' : Frame (Aux n))
    (y' : determinantModel D₀) (a' : Frame (operatorKernel D₀))
    (c' : Frame (operatorCokernel D₀)) (hy' : coord a' c' y' = 1)
    (hY' : coord k' f' (stabilizationChart D₀ (0 : Aux n →ₗ[ℝ] V₀) fred₀ (surj₀ (Aux n)) y') = 1)
    (τ : (stabilizedKernel D L₀ × stabilizedKernel D₀ (0 : Aux n →ₗ[ℝ] V₀)) ≃ₗ[ℝ]
      (stabilizedKernel D L₀ × stabilizedKernel D₀ (0 : Aux n →ₗ[ℝ] V₀))) :
    letI := stabilized_finite D L₀ hD
    letI := stabilized_finite D L₁ hD
    letI := stabilized_finite D₀ (0 : Aux n →ₗ[ℝ] V₀) fred₀
    let N : (Aux n × Aux n) →ₗ[ℝ] Y := L₀.coprod L₁
    let σ₁ : Aux n →ₗ[ℝ] Aux n × W := (correct (augmented D L₀) Q).toLinearMap ∘ₗ L₁
    let σ₂ : Aux n →ₗ[ℝ] Aux n × W := (correct (augmented D L₁) Q).toLinearMap ∘ₗ L₀
    let e₁ := addEquiv D L₀ L₁ N (LinearEquiv.refl ℝ _) σ₁ (fun _ => rfl)
      (fun g => h₀.split (L₁ g))
    let e₂ := addEquiv D L₁ L₀ N (LinearEquiv.prodComm ℝ _ _) σ₂ (fun _ => add_comm _ _)
      (fun g => h₁.split (L₀ g))
    let w₁ := (shear σ₁).trans (LinearEquiv.refl ℝ _)
    let w₂ := (shear σ₂).trans (LinearEquiv.prodComm ℝ _ _)
    let move := auxKernelMove D L₀ L₁ Q h₀ h₁
    let θ₁ := e₁
    let θ₂ := (move.prod (LinearEquiv.refl ℝ _)).trans e₂
    let s₁ := append k₀ k' (LinearEquiv.refl ℝ
      (stabilizedKernel D L₀ × stabilizedKernel D₀ (0 : Aux n →ₗ[ℝ] V₀)))
    let t₁ := append f f' (LinearEquiv.refl ℝ (Aux n × Aux n))
    let τ' := LinearEquiv.prodComm ℝ (Aux n) (Aux n)
    let T := (θ₁.trans θ₂.symm).trans τ
    let T' := (w₂.trans w₁.symm).trans τ'
    let v₀ : determinantModel D :=
      (stabilizationScalar D hD L₀ h₀.split.onto k₀ f).symm 1
    stabilizationScalar D hD L₁ h₁.split.onto (push k₀ move) f v₀ =
      ((push s₁ τ).det s₁ * LinearMap.det T.toLinearMap) *
        ((push t₁ τ').det t₁ * LinearMap.det T'.toLinearMap) := by
  letI := stabilized_finite D L₀ hD
  letI := stabilized_finite D L₁ hD
  letI := stabilized_finite D₀ (0 : Aux n →ₗ[ℝ] V₀) fred₀
  intro N σ₁ σ₂ e₁ e₂ w₁ w₂ move θ₁ θ₂ s₁ t₁ τ' T T' v₀
  letI := stabilized_finite D N hD
  have hsurj₃ : Function.Surjective (stabilizedValue D N) := by
    intro y
    obtain ⟨⟨a, w⟩, h⟩ := h₀.split.onto y
    refine ⟨((a, 0), w), ?_⟩
    change L₀ a + L₁ 0 + D w = y
    rw [map_zero, add_zero]
    exact h
  have hK₁ : append k₀ k' e₁ = push s₁ θ₁ := (push_append_refl θ₁ k₀ k').symm
  have hK₂ : append (push k₀ move) k' e₂ = push s₁ θ₂ := by
    have h := append_eq_of_compat θ₂ e₂ move (LinearEquiv.refl ℝ _) k₀ k' (fun _ => rfl)
    rw [push_refl_frame] at h
    rw [← h]
    exact (push_append_refl θ₂ k₀ k').symm
  have hF₁ : append f f' w₁ = push t₁ w₁ := (push_append_refl w₁ f f').symm
  have hF₂ : append f f' w₂ = push t₁ w₂ := (push_append_refl w₂ f f').symm
  let ε : ℝ := (-1 : ℝ) ^ ((Module.finrank ℝ (stabilizedKernel D L₀)
    + Module.finrank ℝ (Aux n)) * Module.finrank ℝ (Aux n))
  have hε : ε * ε = 1 := by
    simp only [ε]
    rw [← mul_pow]
    norm_num
  have hv₀ : stabilizationScalar D hD L₀ h₀.split.onto k₀ f v₀ = 1 :=
    LinearEquiv.apply_symm_apply _ _
  have E₁ := chart_add D L₀ L₁ N (LinearEquiv.refl ℝ _) σ₁ (fun _ => rfl)
    (fun g => h₀.split (L₁ g)) hD h₀.split.onto hsurj₃ k' f' y' a' c' hy' hY' k₀ f v₀
  have E₂ := chart_add D L₁ L₀ N (LinearEquiv.prodComm ℝ _ _) σ₂ (fun _ => add_comm _ _)
    (fun g => h₁.split (L₀ g)) hD h₁.split.onto hsurj₃ k' f' y' a' c' hy' hY' (push k₀ move) f v₀
  have hε' : (-1 : ℝ) ^ ((Module.finrank ℝ (stabilizedKernel D L₁)
      + Module.finrank ℝ (Aux n)) * Module.finrank ℝ (Aux n)) = ε := by
    rw [move.finrank_eq.symm]
  rw [hε'] at E₂
  have F₁ : coord (push s₁ θ₁) (push t₁ w₁) (stabilizationChart D N hD hsurj₃ v₀) = ε := by
    rw [← hK₁, ← hF₁, E₁]
    change ε * stabilizationScalar D hD L₀ h₀.split.onto k₀ f v₀ = ε
    rw [hv₀, mul_one]
  have F₂ : coord (push s₁ θ₂) (push t₁ w₂) (stabilizationChart D N hD hsurj₃ v₀) =
      ε * stabilizationScalar D hD L₁ h₁.split.onto (push k₀ move) f v₀ := by
    rw [← hK₂, ← hF₂, E₂]
    rfl
  rw [coord_frameChange (push s₁ θ₁) (push s₁ θ₂) (push t₁ w₁) (push t₁ w₂),
    F₁, det_push_push s₁ s₁ θ₁ θ₂ τ, det_push_push t₁ t₁ w₂ w₁ τ', smul_eq_mul] at F₂
  have hval := congrArg (fun r => ε * r) F₂
  dsimp only at hval
  have hLHS : ε * (ε * stabilizationScalar D hD L₁ h₁.split.onto (push k₀ move) f v₀) =
      stabilizationScalar D hD L₁ h₁.split.onto (push k₀ move) f v₀ := by
    rw [← mul_assoc, hε, one_mul]
  rw [hLHS] at hval
  rw [← hval]
  calc ε * ((push s₁ τ).det s₁ * LinearMap.det T.toLinearMap *
        ((push t₁ τ').det t₁ * LinearMap.det T'.toLinearMap) * ε)
      = (ε * ε) * (((push s₁ τ).det s₁ * LinearMap.det T.toLinearMap) *
        ((push t₁ τ').det t₁ * LinearMap.det T'.toLinearMap)) := by ring
    _ = ((push s₁ τ).det s₁ * LinearMap.det T.toLinearMap) *
        ((push t₁ τ').det t₁ * LinearMap.det T'.toLinearMap) := by rw [hε, one_mul]

/-- Continuity of the stabilization-chart ratio along a continuous path of auxiliary maps
`M : Interval → (Aux n →L[ℝ] Y)` at a fixed Fredholm operator `D : W →L[ℝ] Y` controlled by a
single approximate right inverse `Q`. -/
theorem stabilizationScalar_ratio_continuous_of_aux_path {W Y : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (D : W →L[ℝ] Y) (hD : fredholmCondition D) {n : ℕ}
    (M : Interval → (Aux n →L[ℝ] Y)) (hM : Continuous M)
    (Q : Y →L[ℝ] Aux n × W)
    (hcan : ∀ t : Interval, CanCorrect (augmented D (M t).toLinearMap) Q)
    (k₀ : Frame (stabilizedKernel D (M 0).toLinearMap))
    (f : Frame (Aux n)) :
    let v₀ : determinantModel D :=
      (stabilizationScalar D hD (M 0).toLinearMap (hcan 0).split.onto k₀ f).symm 1
    Continuous fun t : Interval =>
      stabilizationScalar D hD (M t).toLinearMap (hcan t).split.onto
        (push k₀ (auxKernelMove D (M 0).toLinearMap (M t).toLinearMap Q (hcan 0) (hcan t))) f v₀ := by
  intro v₀
  letI := stabilized_finite D (M 0).toLinearMap hD
  letI := stabilized_finite D₀ (0 : Aux n →ₗ[ℝ] V₀) fred₀
  have haug_cont : Continuous fun t : Interval => augmented D (M t).toLinearMap :=
    continuous_augmented_aux D M hM
  obtain ⟨_, hcorr_cont, _, _⟩ := correctionAnalysis (Aux n × W) Y
  have hQ_cont : Continuous fun t : Interval => correct (augmented D (M t).toLinearMap) Q :=
    hcorr_cont.comp_continuous (haug_cont.prod_mk continuous_const) hcan
  let Q₀ : Y →L[ℝ] Aux n × W := correct (augmented D (M 0).toLinearMap) Q
  let N : Interval → (Aux n × Aux n) →ₗ[ℝ] Y :=
    fun t => (M 0).toLinearMap.coprod (M t).toLinearMap
  let σ₁ : Interval → Aux n →ₗ[ℝ] Aux n × W :=
    fun t => Q₀.toLinearMap ∘ₗ (M t).toLinearMap
  let σ₂ : Interval → Aux n →ₗ[ℝ] Aux n × W :=
    fun t => (correct (augmented D (M t).toLinearMap) Q).toLinearMap ∘ₗ (M 0).toLinearMap
  let e₁ : ∀ t : Interval,
      (stabilizedKernel D (M 0).toLinearMap × stabilizedKernel D₀ (0 : Aux n →ₗ[ℝ] V₀)) ≃ₗ[ℝ]
        stabilizedKernel D (N t) :=
    fun t => addEquiv D (M 0).toLinearMap (M t).toLinearMap (N t)
      (LinearEquiv.refl ℝ _) (σ₁ t) (fun _ => rfl) (fun g => (hcan 0).split ((M t).toLinearMap g))
  let e₂ : ∀ t : Interval,
      (stabilizedKernel D (M t).toLinearMap × stabilizedKernel D₀ (0 : Aux n →ₗ[ℝ] V₀)) ≃ₗ[ℝ]
        stabilizedKernel D (N t) :=
    fun t => addEquiv D (M t).toLinearMap (M 0).toLinearMap (N t)
      (LinearEquiv.prodComm ℝ _ _) (σ₂ t) (fun _ => add_comm _ _)
      (fun g => (hcan t).split ((M 0).toLinearMap g))
  let w₁ : Interval → (Aux n × Aux n) ≃ₗ[ℝ] (Aux n × Aux n) :=
    fun t => (shear (σ₁ t)).trans (LinearEquiv.refl ℝ _)
  let w₂ : Interval → (Aux n × Aux n) ≃ₗ[ℝ] (Aux n × Aux n) :=
    fun t => (shear (σ₂ t)).trans (LinearEquiv.prodComm ℝ _ _)
  obtain ⟨k', f', y', a', c', hy', hY'⟩ := trivial_frames (Aux n)
  let s₁ := append k₀ k' (LinearEquiv.refl ℝ
    (stabilizedKernel D (M 0).toLinearMap × stabilizedKernel D₀ (0 : Aux n →ₗ[ℝ] V₀)))
  let t₁ := append f f' (LinearEquiv.refl ℝ (Aux n × Aux n))
  let move : ∀ t : Interval,
      stabilizedKernel D (M 0).toLinearMap ≃ₗ[ℝ] stabilizedKernel D (M t).toLinearMap :=
    fun t => auxKernelMove D (M 0).toLinearMap (M t).toLinearMap Q (hcan 0) (hcan t)
  let θ₁ : ∀ t : Interval,
      (stabilizedKernel D (M 0).toLinearMap × stabilizedKernel D₀ (0 : Aux n →ₗ[ℝ] V₀)) ≃ₗ[ℝ]
        stabilizedKernel D (N t) :=
    fun t => e₁ t
  let θ₂ : ∀ t : Interval,
      (stabilizedKernel D (M 0).toLinearMap × stabilizedKernel D₀ (0 : Aux n →ₗ[ℝ] V₀)) ≃ₗ[ℝ]
        stabilizedKernel D (N t) :=
    fun t => ((move t).prod (LinearEquiv.refl ℝ _)).trans (e₂ t)
  let τ := (θ₂ 0).trans (θ₁ 0).symm
  let τ' : (Aux n × Aux n) ≃ₗ[ℝ] (Aux n × Aux n) := LinearEquiv.prodComm ℝ (Aux n) (Aux n)
  let T : Interval →
      (stabilizedKernel D (M 0).toLinearMap × stabilizedKernel D₀ (0 : Aux n →ₗ[ℝ] V₀)) ≃ₗ[ℝ]
      (stabilizedKernel D (M 0).toLinearMap × stabilizedKernel D₀ (0 : Aux n →ₗ[ℝ] V₀)) :=
    fun t => ((θ₁ t).trans (θ₂ t).symm).trans τ
  let T' : Interval → (Aux n × Aux n) ≃ₗ[ℝ] (Aux n × Aux n) :=
    fun t => ((w₂ t).trans (w₁ t).symm).trans τ'
  have hform :
      (fun t : Interval =>
        stabilizationScalar D hD (M t).toLinearMap (hcan t).split.onto (push k₀ (move t)) f v₀)
      = fun t : Interval =>
          ((push s₁ τ).det s₁ * LinearMap.det (T t).toLinearMap) *
            ((push t₁ τ').det t₁ * LinearMap.det (T' t).toLinearMap) := by
    funext t
    exact ratio_formula_at D hD (M 0).toLinearMap (M t).toLinearMap Q (hcan 0) (hcan t)
      k₀ f k' f' y' a' c' hy' hY' τ
  rw [hform]
  have hT : Continuous fun t : Interval => LinearMap.det (T t).toLinearMap := by
    refine continuous_det_family _ fun v => ?_
    let Y₁ : Interval → (Aux n × Aux n) × W := fun t => (θ₁ t v).val
    have hY : Continuous Y₁ := by
      have hq : Continuous fun t : Interval => Q₀ (M t v.2.val.1) :=
        Q₀.continuous.comp (hM.clm_apply continuous_const)
      exact ((continuous_const.sub hq.fst).prod_mk (continuous_const (y := v.2.val.1))).prod_mk
        (continuous_const.sub hq.snd)
    have hq' : Continuous fun t : Interval =>
        (correct (augmented D (M t).toLinearMap) Q) ((M 0) (Y₁ t).1.1) :=
      hQ_cont.clm_apply ((M 0).continuous.comp hY.fst.fst)
    have h1 : Continuous fun t : Interval => ((θ₂ t).symm (θ₁ t v)).1.val :=
      (project (augmented D (M 0).toLinearMap) Q₀).continuous.comp
        ((hY.fst.snd.add hq'.fst).prod_mk (hY.snd.add hq'.snd))
    have h2 : Continuous fun t : Interval => ((θ₂ t).symm (θ₁ t v)).2.val :=
      hY.fst.fst.prod_mk (continuous_const (y := (0 : V₀)))
    have h12 : Continuous fun t : Interval => (θ₂ t).symm (θ₁ t v) :=
      (continuous_induced_rng.2 h1 : Continuous fun t => ((θ₂ t).symm (θ₁ t v)).1).prod_mk
        (continuous_induced_rng.2 h2 : Continuous fun t => ((θ₂ t).symm (θ₁ t v)).2)
    exact (LinearMap.continuous_of_finiteDimensional τ.toLinearMap).comp h12
  have hT' : Continuous fun t : Interval => LinearMap.det (T' t).toLinearMap := by
    refine continuous_det_family _ fun v => ?_
    have hq₂ : Continuous fun t : Interval =>
        (correct (augmented D (M t).toLinearMap) Q) ((M 0) v.2) :=
      hQ_cont.clm_apply continuous_const
    have hb : Continuous fun t : Interval =>
        v.1 - ((correct (augmented D (M t).toLinearMap) Q) ((M 0) v.2)).1 :=
      continuous_const.sub hq₂.fst
    have hq₁ : Continuous fun t : Interval => Q₀ (M t (v.1 -
        ((correct (augmented D (M t).toLinearMap) Q) ((M 0) v.2)).1)) :=
      Q₀.continuous.comp (hM.clm_apply hb)
    exact hb.prod_mk (continuous_const.add hq₁.fst)
  exact (continuous_const.mul hT).mul (continuous_const.mul hT')

/-- Along a continuous path of auxiliary maps `M : Interval → (Aux n →L[ℝ] Y)` controlled by a
single right inverse `Q` at a fixed Fredholm operator `D`, the ratio of `stabilizationScalar` at
`t = 1` (using `auxKernelMove`) to `t = 0` is strictly positive. -/
theorem stabilizationScalar_ratio_pos_of_aux_path {W Y : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (D : W →L[ℝ] Y) (hD : fredholmCondition D) {n : ℕ}
    (M : Interval → (Aux n →L[ℝ] Y)) (hM : Continuous M)
    (Q : Y →L[ℝ] Aux n × W)
    (hcan : ∀ t : Interval, CanCorrect (augmented D (M t).toLinearMap) Q)
    (k₀ : Frame (stabilizedKernel D (M 0).toLinearMap))
    (f : Frame (Aux n)) :
    let v₀ : determinantModel D :=
      (stabilizationScalar D hD (M 0).toLinearMap (hcan 0).split.onto k₀ f).symm 1
    0 < stabilizationScalar D hD (M 1).toLinearMap (hcan 1).split.onto
      (push k₀ (auxKernelMove D (M 0).toLinearMap (M 1).toLinearMap Q (hcan 0) (hcan 1))) f v₀ := by
  intro v₀
  let φ : Interval → ℝ := fun t =>
    stabilizationScalar D hD (M t).toLinearMap (hcan t).split.onto
      (push k₀ (auxKernelMove D (M 0).toLinearMap (M t).toLinearMap Q (hcan 0) (hcan t))) f v₀
  have hcont : Continuous φ :=
    stabilizationScalar_ratio_continuous_of_aux_path D hD M hM Q hcan k₀ f
  have h0 : φ 0 = 1 := by
    dsimp only [φ]
    rw [auxKernelMove_self, push_refl_frame]
    exact LinearEquiv.apply_symm_apply _ _
  have hne : ∀ t : Interval, φ t ≠ 0 := by
    intro t ht
    have hv₀_ne : v₀ ≠ 0 := by
      intro h0v
      have h1 := LinearEquiv.apply_symm_apply
        (stabilizationScalar D hD (M 0).toLinearMap (hcan 0).split.onto k₀ f) (1 : ℝ)
      rw [show (stabilizationScalar D hD (M 0).toLinearMap (hcan 0).split.onto k₀ f).symm 1 = v₀ from rfl,
        h0v, map_zero] at h1
      exact zero_ne_one h1
    exact hv₀_ne ((stabilizationScalar D hD (M t).toLinearMap (hcan t).split.onto
      (push k₀ (auxKernelMove D (M 0).toLinearMap (M t).toLinearMap Q (hcan 0) (hcan t))) f).map_eq_zero_iff.mp ht)
  haveI : PreconnectedSpace Interval := Subtype.preconnectedSpace isPreconnected_Icc
  by_contra hle
  have hmem : (0 : ℝ) ∈ Set.Icc (φ 1) (φ 0) := ⟨not_lt.mp hle, by rw [h0]; norm_num⟩
  obtain ⟨t, ht⟩ := intermediate_value_univ (1 : Interval) (0 : Interval) hcont hmem
  exact hne t ht

/-- If two linear equivalences `s₁, s₂ : determinantModel D ≃ₗ[ℝ] ℝ` have strictly positive ratio
`0 < s₂ (s₁.symm 1)`, then every orientation functional `x : fredholmOrientation D` takes the same
integer value on `s₁.symm 1` and `s₂.symm 1`. -/
theorem orientation_val_eq_of_pos_ratio {W Y : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {D : W →L[ℝ] Y}
    (s₁ s₂ : determinantModel D ≃ₗ[ℝ] ℝ)
    (hpos : 0 < s₂ (s₁.symm 1))
    (x : fredholmOrientation D) :
    x.val (s₁.symm 1) = x.val (s₂.symm 1) := by
  set c : ℝ := s₂ (s₁.symm 1) with hc
  have hrel : s₁.symm 1 = c • s₂.symm 1 := by
    apply s₂.injective
    rw [map_smul, s₂.apply_symm_apply, smul_eq_mul, mul_one, ← hc]
  rw [hrel]
  exact x.property.1 (s₂.symm 1) c hpos

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Neck

end
