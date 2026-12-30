import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal.RightInv

/-!
# Shared window bump and AE-representative helpers for patched right inverses (`RightInvPatchHelpers.lean`)
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 250000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal

open MeasureTheory Set Filter Topology
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Geom
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open scoped ENNReal ContDiff

section PatchHelpers

variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}

/-- Asymmetric smooth window bump equal to `1` on `[a, b]`, `0` on `(-∞, a - 1/2]` and `[b + 1, ∞)`. -/
def winBumpPos (a b s : ℝ) : ℝ :=
  stepCutoff (-1 / 2) 0 (s - a) * (1 - stepCutoff 0 1 (s - b))

theorem winBumpPos_contDiff (a b : ℝ) : ContDiff ℝ ∞ (winBumpPos a b) :=
  ((stepCutoff_contDiff (-1 / 2) 0).comp (contDiff_id.sub contDiff_const)).mul
    (contDiff_const.sub ((stepCutoff_contDiff 0 1).comp (contDiff_id.sub contDiff_const)))

theorem winBumpPos_eq_one {a b s : ℝ} (ha : a ≤ s) (hb : s ≤ b) : winBumpPos a b s = 1 := by
  unfold winBumpPos
  rw [stepCutoff_eq_one (by norm_num) (by linarith), stepCutoff_eq_zero (by norm_num) (by linarith)]
  ring

theorem winBumpPos_eq_zero_left {a b s : ℝ} (hs : s ≤ a - 1 / 2) : winBumpPos a b s = 0 := by
  unfold winBumpPos
  rw [stepCutoff_eq_zero (by norm_num) (by linarith), zero_mul]

theorem winBumpPos_eq_zero_right {a b s : ℝ} (hs : b + 1 ≤ s) : winBumpPos a b s = 0 := by
  unfold winBumpPos
  rw [show stepCutoff 0 1 (s - b) = 1 from stepCutoff_eq_one (by norm_num) (by linarith), sub_self, mul_zero]

private theorem iteratedDeriv_sub_const_eq' {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (c : ℝ) :
    ∀ (n : ℕ) (s : ℝ), iteratedDeriv n (fun x => f (x - c)) s = iteratedDeriv n f (s - c) := by
  intro n; induction n with
  | zero => intro s; simp only [iteratedDeriv_zero]
  | succ n ih =>
    intro s
    rw [iteratedDeriv_succ,
      show iteratedDeriv n (fun x => f (x - c)) = fun x => iteratedDeriv n f (x - c) from funext ih]
    have hd : HasDerivAt (fun x => iteratedDeriv n f (x - c)) (deriv (iteratedDeriv n f) (s - c)) s := by
      simpa only [mul_one] using
        ((contDiff_iteratedDeriv_axis hf n).differentiable (by norm_num) (s - c)).hasDerivAt.comp s
          ((hasDerivAt_id s).sub_const c)
    rw [hd.deriv, iteratedDeriv_succ]

theorem exists_winBumpPos_deriv_bound (m : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (a b : ℝ), ∀ j ≤ m, ∀ s : ℝ, |iteratedDeriv j (winBumpPos a b) s| ≤ M := by
  obtain ⟨M₁, hM₁, hbd₁⟩ := exists_deriv_bound_of_const_outside (stepCutoff_contDiff (-1 / 2) 0)
    (R := 2) (cPos := 1) (cNeg := 0)
    (fun s hs => stepCutoff_eq_one (by norm_num) (by linarith))
    (fun s hs => stepCutoff_eq_zero (by norm_num) (by linarith)) m
  obtain ⟨M₂, hM₂, hbd₂⟩ := exists_deriv_bound_of_const_outside
    (contDiff_const.sub (stepCutoff_contDiff 0 1))
    (R := 2) (cPos := 0) (cNeg := 1)
    (fun s hs => by rw [stepCutoff_eq_one (by norm_num) (by linarith), sub_self])
    (fun s hs => by rw [stepCutoff_eq_zero (by norm_num) (by linarith), sub_zero]) m
  let M₀ : ℝ := max M₁ M₂
  have hM₀ : 0 ≤ M₀ := le_trans hM₁ (le_max_left _ _)
  refine ⟨(2 ^ m : ℝ) * M₀ ^ 2, by positivity, fun a b => ?_⟩
  exact iteratedDeriv_mul_bound hM₀
    ((stepCutoff_contDiff (-1 / 2) 0).comp (contDiff_id.sub contDiff_const))
    (contDiff_const.sub ((stepCutoff_contDiff 0 1).comp (contDiff_id.sub contDiff_const)))
    (fun j hj s => by
      rw [iteratedDeriv_sub_const_eq' (stepCutoff_contDiff (-1 / 2) 0) a j s]
      exact (hbd₁ j hj (s - a)).trans (le_max_left _ _))
    (fun j hj s => by
      rw [iteratedDeriv_sub_const_eq' (contDiff_const.sub (stepCutoff_contDiff 0 1)) b j s]
      exact (hbd₂ j hj (s - b)).trans (le_max_right _ _))

lemma src_ae_rep_of_ae1 {x : FloerOperatorDatum} {W : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] (m : FloerSourceModel x W)
    {w : W} {f g : FloerAlong x.raw} (hf : m.rel w f) (hae : ∀ᵐ y : PlaneCoord, f y = g y) :
    m.rel w g :=
  m.ae_rep w f g hf hae ((alongSet_congr (m.isRealization.rep_mem w f hf) (hae.mono fun _ h => h.symm)).1)

lemma tgt_ae_rep_of_ae1 {x : FloerOperatorDatum} {Y : Type}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (m : FloerTargetModel x Y)
    {w : Y} {f g : FloerForms x.raw} (hf : m.rel w f) (hae : ∀ᵐ y : PlaneCoord, f y = g y) :
    m.rel w g := by
  obtain ⟨hp, ha, hc⟩ := (mem_targetCarrier_iff (x := x)).1 (m.isRealization.rep_mem w f hf)
  refine m.ae_rep w f g hf hae ((mem_targetCarrier_iff (x := x)).2 ⟨?_, ?_, fun d => ?_⟩)
  · have hmp := (measurePreserving_add_right volume (planeDir 0)).quasiMeasurePreserving.ae hae
    filter_upwards [hp, hae, hmp] with y hyp h1 h2; rw [← h2, hyp, h1]
  · filter_upwards [ha, hae] with y hya h1 v; rw [← h1]; exact hya v
  · exact (alongSet_congr (hc d) (hae.mono fun y hy => congrArg (fun L => L (planeDir d)) hy.symm)).1

lemma iteratedDeriv_zero_fun1 (n : ℕ) (s : ℝ) :
    iteratedDeriv n (fun _ : ℝ => (0 : ℝ)) s = 0 := by
  induction n generalizing s with
  | zero => simp only [iteratedDeriv_zero]
  | succ n ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv n (fun _ : ℝ => (0 : ℝ)) = fun _ => (0 : ℝ) from funext ih,
      deriv_const]

lemma ae_restrict_axis_iff1 {S : Set ℝ} (hS : IsOpen S) {P : PlaneCoord → Prop} :
    (∀ᵐ y ∂volume.restrict {y : PlaneCoord | y 1 ∈ S}, P y) ↔
      ∀ᵐ y : PlaneCoord, y 1 ∈ S → P y :=
  ae_restrict_iff' (hS.preimage (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet

lemma split_cancel_self1 {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (P : Prop) [Decidable P] (Q : Prop) [Decidable Q]
    (e₁ e₂ : V ≃L[ℝ] V) (v v' w : V) (c : ℝ)
    (hPQ : ¬ P → ¬ Q → c = 0) (hv : v = v') :
    c • (if P then e₁ (e₂.symm (if P then e₂ (e₁.symm v) else if Q then v else w))
         else (if P then e₂ (e₁.symm v) else if Q then v else w)) = c • v' := by
  by_cases hP : P
  · rw [if_pos hP, if_pos hP, e₂.symm_apply_apply, e₁.apply_symm_apply, hv]
  · rw [if_neg hP, if_neg hP]
    by_cases hQ : Q
    · rw [if_pos hQ, hv]
    · rw [if_neg hQ, hPQ hP hQ, zero_smul, zero_smul]

lemma split_cancel_cross1 {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (P : Prop) [Decidable P] (Q : Prop) [Decidable Q]
    (e₁ e₁' e₂ e₂' e₃ : V ≃L[ℝ] V) (v v' : V) (c β : ℝ)
    (hP_β : P → β = 1) (hPQ : ¬ P → Q → c = 0)
    (he₁ : e₁ = e₁') (he₂ : e₂ = e₂') (hv : v = v') :
    c • (if P then e₂ (e₃.symm (if P then e₃ (e₁.symm v) else if Q then v else β • e₂ (e₁.symm v)))
         else (if P then e₃ (e₁.symm v) else if Q then v else β • e₂ (e₁.symm v))) =
    (c * β) • e₂' (e₁'.symm v') := by
  subst he₁; subst he₂; subst hv
  by_cases hP : P
  · rw [if_pos hP, if_pos hP, e₃.symm_apply_apply, hP_β hP, mul_one]
  · rw [if_neg hP, if_neg hP]
    by_cases hQ : Q
    · rw [if_pos hQ, hPQ hP hQ, zero_mul, zero_smul, zero_smul]
    · rw [if_neg hQ, smul_smul]


/-- Asymmetric smooth window bump equal to `1` on `[a, b]`, `0` on `(-∞, a - 1]` and `[b + 1/2, ∞)`. -/
def winBumpNeg (a b s : ℝ) : ℝ :=
  stepCutoff (-1) 0 (s - a) * (1 - stepCutoff 0 (1 / 2) (s - b))

theorem winBumpNeg_contDiff (a b : ℝ) : ContDiff ℝ ∞ (winBumpNeg a b) :=
  ((stepCutoff_contDiff (-1) 0).comp (contDiff_id.sub contDiff_const)).mul
    (contDiff_const.sub ((stepCutoff_contDiff 0 (1 / 2)).comp (contDiff_id.sub contDiff_const)))

theorem winBumpNeg_eq_one {a b s : ℝ} (ha : a ≤ s) (hb : s ≤ b) : winBumpNeg a b s = 1 := by
  unfold winBumpNeg
  rw [stepCutoff_eq_one (by norm_num) (by linarith), stepCutoff_eq_zero (by norm_num) (by linarith)]
  ring

theorem winBumpNeg_eq_zero_left {a b s : ℝ} (hs : s ≤ a - 1) : winBumpNeg a b s = 0 := by
  unfold winBumpNeg
  rw [stepCutoff_eq_zero (by norm_num) (by linarith), zero_mul]

theorem winBumpNeg_eq_zero_right {a b s : ℝ} (hs : b + 1 / 2 ≤ s) : winBumpNeg a b s = 0 := by
  unfold winBumpNeg
  rw [show stepCutoff 0 (1 / 2) (s - b) = 1 from stepCutoff_eq_one (by norm_num) (by linarith), sub_self, mul_zero]

private theorem iteratedDeriv_sub_const_eq'' {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (c : ℝ) :
    ∀ (n : ℕ) (s : ℝ), iteratedDeriv n (fun x => f (x - c)) s = iteratedDeriv n f (s - c) := by
  intro n; induction n with
  | zero => intro s; simp only [iteratedDeriv_zero]
  | succ n ih =>
    intro s
    rw [iteratedDeriv_succ,
      show iteratedDeriv n (fun x => f (x - c)) = fun x => iteratedDeriv n f (x - c) from funext ih]
    have hd : HasDerivAt (fun x => iteratedDeriv n f (x - c)) (deriv (iteratedDeriv n f) (s - c)) s := by
      simpa only [mul_one] using
        ((contDiff_iteratedDeriv_axis hf n).differentiable (by norm_num) (s - c)).hasDerivAt.comp s
          ((hasDerivAt_id s).sub_const c)
    rw [hd.deriv, iteratedDeriv_succ]

theorem exists_winBumpNeg_deriv_bound (m : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (a b : ℝ), ∀ j ≤ m, ∀ s : ℝ, |iteratedDeriv j (winBumpNeg a b) s| ≤ M := by
  obtain ⟨M₁, hM₁, hbd₁⟩ := exists_deriv_bound_of_const_outside (stepCutoff_contDiff (-1) 0)
    (R := 2) (cPos := 1) (cNeg := 0)
    (fun s hs => stepCutoff_eq_one (by norm_num) (by linarith))
    (fun s hs => stepCutoff_eq_zero (by norm_num) (by linarith)) m
  obtain ⟨M₂, hM₂, hbd₂⟩ := exists_deriv_bound_of_const_outside
    (contDiff_const.sub (stepCutoff_contDiff 0 (1 / 2)))
    (R := 2) (cPos := 0) (cNeg := 1)
    (fun s hs => by rw [stepCutoff_eq_one (by norm_num) (by linarith), sub_self])
    (fun s hs => by rw [stepCutoff_eq_zero (by norm_num) (by linarith), sub_zero]) m
  let M₀ : ℝ := max M₁ M₂
  have hM₀ : 0 ≤ M₀ := le_trans hM₁ (le_max_left _ _)
  refine ⟨(2 ^ m : ℝ) * M₀ ^ 2, by positivity, fun a b => ?_⟩
  exact iteratedDeriv_mul_bound hM₀
    ((stepCutoff_contDiff (-1) 0).comp (contDiff_id.sub contDiff_const))
    (contDiff_const.sub ((stepCutoff_contDiff 0 (1 / 2)).comp (contDiff_id.sub contDiff_const)))
    (fun j hj s => by
      rw [iteratedDeriv_sub_const_eq'' (stepCutoff_contDiff (-1) 0) a j s]
      exact (hbd₁ j hj (s - a)).trans (le_max_left _ _))
    (fun j hj s => by
      rw [iteratedDeriv_sub_const_eq'' (contDiff_const.sub (stepCutoff_contDiff 0 (1 / 2))) b j s]
      exact (hbd₂ j hj (s - b)).trans (le_max_right _ _))

lemma src_ae_rep_of_ae2 {x : FloerOperatorDatum} {W : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] (m : FloerSourceModel x W)
    {w : W} {f g : FloerAlong x.raw} (hf : m.rel w f) (hae : ∀ᵐ y : PlaneCoord, f y = g y) :
    m.rel w g :=
  m.ae_rep w f g hf hae ((alongSet_congr (m.isRealization.rep_mem w f hf) (hae.mono fun _ h => h.symm)).1)

lemma tgt_ae_rep_of_ae2 {x : FloerOperatorDatum} {Y : Type}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (m : FloerTargetModel x Y)
    {w : Y} {f g : FloerForms x.raw} (hf : m.rel w f) (hae : ∀ᵐ y : PlaneCoord, f y = g y) :
    m.rel w g := by
  obtain ⟨hp, ha, hc⟩ := (mem_targetCarrier_iff (x := x)).1 (m.isRealization.rep_mem w f hf)
  refine m.ae_rep w f g hf hae ((mem_targetCarrier_iff (x := x)).2 ⟨?_, ?_, fun d => ?_⟩)
  · have hmp := (measurePreserving_add_right volume (planeDir 0)).quasiMeasurePreserving.ae hae
    filter_upwards [hp, hae, hmp] with y hyp h1 h2; rw [← h2, hyp, h1]
  · filter_upwards [ha, hae] with y hya h1 v; rw [← h1]; exact hya v
  · exact (alongSet_congr (hc d) (hae.mono fun y hy => congrArg (fun L => L (planeDir d)) hy.symm)).1

lemma iteratedDeriv_zero_fun2 (n : ℕ) (s : ℝ) :
    iteratedDeriv n (fun _ : ℝ => (0 : ℝ)) s = 0 := by
  induction n generalizing s with
  | zero => simp only [iteratedDeriv_zero]
  | succ n ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv n (fun _ : ℝ => (0 : ℝ)) = fun _ => (0 : ℝ) from funext ih,
      deriv_const]

lemma ae_restrict_axis_iff2 {S : Set ℝ} (hS : IsOpen S) {P : PlaneCoord → Prop} :
    (∀ᵐ y ∂volume.restrict {y : PlaneCoord | y 1 ∈ S}, P y) ↔
      ∀ᵐ y : PlaneCoord, y 1 ∈ S → P y :=
  ae_restrict_iff' (hS.preimage (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet

lemma split_cancel_self2 {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (P : Prop) [Decidable P] (Q : Prop) [Decidable Q]
    (e₁ e₂ : V ≃L[ℝ] V) (v v' w : V) (c : ℝ)
    (hPQ : ¬ P → ¬ Q → c = 0) (hv : v = v') :
    c • (if P then e₁ (e₂.symm (if P then e₂ (e₁.symm v) else if Q then v else w))
         else (if P then e₂ (e₁.symm v) else if Q then v else w)) = c • v' := by
  by_cases hP : P
  · rw [if_pos hP, if_pos hP, e₂.symm_apply_apply, e₁.apply_symm_apply, hv]
  · rw [if_neg hP, if_neg hP]
    by_cases hQ : Q
    · rw [if_pos hQ, hv]
    · rw [if_neg hQ, hPQ hP hQ, zero_smul, zero_smul]

lemma split_cancel_cross2 {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (P : Prop) [Decidable P] (Q : Prop) [Decidable Q]
    (e₁ e₁' e₂ e₂' e₃ : V ≃L[ℝ] V) (v v' : V) (c β : ℝ)
    (hP_β : P → β = 1) (hPQ : ¬ P → Q → c = 0)
    (he₁ : e₁ = e₁') (he₂ : e₂ = e₂') (hv : v = v') :
    c • (if P then e₂ (e₃.symm (if P then e₃ (e₁.symm v) else if Q then v else β • e₂ (e₁.symm v)))
         else (if P then e₃ (e₁.symm v) else if Q then v else β • e₂ (e₁.symm v))) =
    (c * β) • e₂' (e₁'.symm v') := by
  subst he₁; subst he₂; subst hv
  by_cases hP : P
  · rw [if_pos hP, if_pos hP, e₃.symm_apply_apply, hP_β hP, mul_one]
  · rw [if_neg hP, if_neg hP]
    by_cases hQ : Q
    · rw [if_pos hQ, hPQ hP hQ, zero_mul, zero_smul, zero_smul]
    · rw [if_neg hQ, smul_smul]


end PatchHelpers

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal

end
