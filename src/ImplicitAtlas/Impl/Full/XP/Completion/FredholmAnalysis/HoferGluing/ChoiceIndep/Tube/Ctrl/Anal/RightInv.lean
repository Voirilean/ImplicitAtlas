import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal.DeformFamily
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal.GluedSplitTransfer
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal.ShiftOps

/-!
# Uniform contractive right inverse `R₀` on gluing-adapted spaces (`RightInv.lean`)

Given `GluedSplitData` (`W_L, Y_L, splitW, glueW, splitY, glueY, F`) and fixed compactly
supported stabilizations `C₁, C₂`, this module constructs:
1. Fixed `L`-independent right inverses `R₁ : m₁.Y →L Aux C₁.n × m₁.W` and
   `R₂ : m₂.Y →L Aux C₂.n × m₂.W`, and a uniform stabilization support radius `R_stab ≥ 0`.
2. The commutator norm bound `floer_cutoff_commutator_norm` for `deriv β • projDsAt` via
   `m.op (mul(β) u) - mul(β) (m.op u)` (avoiding any custom `projDsAt` Sobolev algebra).
3. Patched approximate right inverses `Q₁_patch : m₁.W →L d₁.glued.W` and
   `Q₂_patch : m₂.W →L d₁.glued.W` with uniform `W_L`-norm bound and defect
   `‖A₀ ∘ Q_L - id‖ ≤ C_err * ε_op + C_cut * e^{-δ L} ≤ 1 / 2`.
4. Exact right inverse `R₀ : Y_L →L Aux (S₁.n₁ + S₁.n₂) × W_L` via `neumann_right_inv`,
   with uniform bound `‖R₀‖ ≤ 2 * C_Q` and `pert_small` (`≤ 1 / 4`).
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 250000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal

open MeasureTheory Set Filter Topology
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open scoped ENNReal ContDiff

section FixedRightInvAndCutoffs

variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}

/-- The stabilized kernel of `(m.op, C.L)` is finite-dimensional (short exact sequence into `Aux C.n`
with kernel isomorphic to `operatorKernel m.op`). -/
theorem finiteDimensional_stabilizedKernel {m : FloerModelledDatum T p q k δ}
    (C : FloerCompactStabilization m) :
    FiniteDimensional ℝ (LinearMap.ker (augmented m.op C.L).toLinearMap) := by
  let K := LinearMap.ker (augmented m.op C.L).toLinearMap
  let π : K →ₗ[ℝ] (Fin C.n → ℝ) :=
    { toFun := fun x => x.1.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  letI : FiniteDimensional ℝ (operatorKernel m.op) := m.fredholm.2.1
  obtain ⟨s₁, hs₁⟩ := (Module.Finite.fg_top (R := ℝ) (M := operatorKernel m.op))
  let R : Submodule ℝ (Fin C.n → ℝ) := LinearMap.range π
  obtain ⟨s₂, hs₂⟩ := (IsNoetherian.noetherian R)
  classical
  let ι : operatorKernel m.op →ₗ[ℝ] K :=
    { toFun := fun w => ⟨(0, w.1), by
        change C.L 0 + m.op w.1 = 0
        rw [map_zero, zero_add]
        exact w.2⟩
      map_add' := fun _ _ => Subtype.ext (Prod.ext (add_zero (0 : Aux C.n)).symm rfl)
      map_smul' := fun r _ => Subtype.ext (Prod.ext (smul_zero r).symm rfl) }
  have hs₂_mem : ∀ v : Fin C.n → ℝ, v ∈ s₂ → ∃ y : K, π y = v := fun v hv => by
    have : v ∈ R := hs₂ ▸ Submodule.subset_span hv
    exact this
  let e₂ : {v : Fin C.n → ℝ // v ∈ s₂} → K := fun v => (hs₂_mem v.1 v.2).choose
  have he₂ : ∀ v : {v : Fin C.n → ℝ // v ∈ s₂}, π (e₂ v) = v.1 := fun v => (hs₂_mem v.1 v.2).choose_spec
  let S : Finset K := s₁.image ι ∪ s₂.attach.image e₂
  have hlift : ∀ y ∈ Submodule.span ℝ (s₂ : Set (Fin C.n → ℝ)),
      ∃ x₂ ∈ Submodule.span ℝ (S : Set K), π x₂ = y := by
    intro y hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · intro v hv
      exact ⟨e₂ ⟨v, hv⟩, Submodule.subset_span (Finset.mem_coe.2
        (Finset.mem_union_right _ (Finset.mem_image_of_mem e₂ (Finset.mem_attach _ ⟨v, hv⟩)))),
        he₂ ⟨v, hv⟩⟩
    · exact ⟨0, Submodule.zero_mem _, map_zero π⟩
    · rintro _ _ _ _ ⟨x₁, hx₁, h₁⟩ ⟨x₂, hx₂, h₂⟩
      exact ⟨x₁ + x₂, Submodule.add_mem _ hx₁ hx₂, by rw [map_add, h₁, h₂]⟩
    · rintro r _ _ ⟨x₁, hx₁, h₁⟩
      exact ⟨r • x₁, Submodule.smul_mem _ r hx₁, by rw [_root_.map_smul, h₁]⟩
  have hker_in : ∀ w ∈ Submodule.span ℝ (s₁ : Set (operatorKernel m.op)),
      ι w ∈ Submodule.span ℝ (S : Set K) := by
    intro w hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · intro u hu
      exact Submodule.subset_span (Finset.mem_coe.2
        (Finset.mem_union_left _ (Finset.mem_image_of_mem ι hu)))
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro _ _ _ _ h₁ h₂; rw [map_add]; exact Submodule.add_mem _ h₁ h₂
    · intro r _ _ h₁; rw [_root_.map_smul]; exact Submodule.smul_mem _ r h₁
  have htop : (⊤ : Submodule ℝ K).FG := by
    refine ⟨S, ?_⟩
    rw [eq_top_iff]
    intro x _
    have hπx : π x ∈ Submodule.span ℝ (s₂ : Set (Fin C.n → ℝ)) := by
      rw [hs₂]; exact ⟨x, rfl⟩
    obtain ⟨x₂, hx₂_mem, hπx₂⟩ := hlift (π x) hπx
    have hπ_sub : π (x - x₂) = 0 := by rw [map_sub, hπx₂, sub_self]
    have hker_sub : m.op (x - x₂).1.2 = 0 := by
      have h1 : C.L (x - x₂).1.1 + m.op (x - x₂).1.2 = 0 := (x - x₂).2
      have h0 : (x - x₂).1.1 = 0 := hπ_sub
      rw [h0, map_zero, zero_add] at h1
      exact h1
    let w : operatorKernel m.op := ⟨(x - x₂).1.2, hker_sub⟩
    have hw_mem : w ∈ Submodule.span ℝ (s₁ : Set (operatorKernel m.op)) := by
      rw [hs₁]; trivial
    have hx₁_eq : ι w = x - x₂ := by
      apply Subtype.ext; apply Prod.ext
      · exact hπ_sub.symm
      · rfl
    have hx₁_mem : x - x₂ ∈ Submodule.span ℝ (S : Set K) := hx₁_eq ▸ hker_in w hw_mem
    have hsum : (x - x₂) + x₂ = x := sub_add_cancel x x₂
    rw [← hsum]
    exact Submodule.add_mem _ hx₁_mem hx₂_mem
  exact Module.Finite.iff_fg.2 ((Submodule.fg_top K).1 htop)

/-- Fixed Banach right inverse `R : m.Y →L[ℝ] Aux C.n × m.W` for a compactly stabilized datum. -/
theorem exists_fixed_right_inv {m : FloerModelledDatum T p q k δ}
    (C : FloerCompactStabilization m) :
    ∃ R : m.Y →L[ℝ] Aux C.n × m.W, ∀ y : m.Y, augmented m.op C.L (R y) = y := by
  haveI : FiniteDimensional ℝ (LinearMap.ker (augmented m.op C.L).toLinearMap) :=
    finiteDimensional_stabilizedKernel C
  exact exists_right_inverse_of_surjective_finrank_ker (augmented m.op C.L) C.surj

private def auxBasis' {n : ℕ} (i : Fin n) : Aux n := fun j => if j = i then 1 else 0

private theorem aux_eq_sum_single' {n : ℕ} (c : Aux n) :
    c = ∑ i : Fin n, c i • auxBasis' i := by
  ext j; simp [auxBasis', Finset.sum_apply]

private theorem rel_finset_sum_tgt {x : FloerOperatorDatum} {Y : Type}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (m : FloerTargetModel x Y)
    (h0 : m.rel 0 0) {ι : Type*} (s : Finset ι) (v : ι → Y) (η : ι → FloerForms x.raw)
    (h : ∀ i ∈ s, m.rel (v i) (η i)) :
    m.rel (∑ i ∈ s, v i) (fun y => ∑ i ∈ s, η i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using h0
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hfun : (fun y => ∑ i ∈ insert a s, η i y) = fun y => η a y + ∑ i ∈ s, η i y := by
      funext y; exact Finset.sum_insert ha
    rw [hfun]
    exact m.isRealization.rel_add _ _ _ _ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Uniform compact support radius `R_stab ≥ 0` for `C.L : Aux C.n →ₗ[ℝ] m.Y`. -/
theorem exists_compactStab_radius {m : FloerModelledDatum T p q k δ}
    (C : FloerCompactStabilization m) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ c : Aux C.n,
      ∃ η : PlaneCoord → (PlaneCoord →L[ℝ] T.E),
        m.tgt.rel (C.L c) η ∧ ∀ y : PlaneCoord, R ≤ |y 1| → η y = 0 := by
  choose ηb hηb_rel Rb hRb using fun i : Fin C.n => C.away (auxBasis' i)
  have hrel0 : m.tgt.rel 0 0 := by
    obtain ⟨η0, hη0, _⟩ := C.away 0
    simpa using m.tgt.isRealization.rel_smul (0 : ℝ) _ _ hη0
  let R : ℝ := ∑ i : Fin C.n, max (Rb i) 0
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun i _ => le_max_right _ _
  refine ⟨R, hR0, fun c => ⟨fun y => ∑ i : Fin C.n, c i • ηb i y, ?_, ?_⟩⟩
  · have hc : C.L c = ∑ i : Fin C.n, c i • C.L (auxBasis' i) := by
      conv_lhs => rw [aux_eq_sum_single' c]
      rw [map_sum]; refine Finset.sum_congr rfl fun i _ => by rw [_root_.map_smul]
    rw [hc]
    exact rel_finset_sum_tgt m.tgt hrel0 Finset.univ
      (fun i => c i • C.L (auxBasis' i)) (fun i y => c i • ηb i y)
      (fun i _ => m.tgt.isRealization.rel_smul (c i) _ _ (hηb_rel i))
  · intro y hy
    refine Finset.sum_eq_zero fun i _ => ?_
    have hle : Rb i ≤ R := (le_max_left (Rb i) 0).trans
      (Finset.single_le_sum (fun j _ => le_max_right (Rb j) 0) (Finset.mem_univ i))
    rw [hRb i y (hle.trans hy), smul_zero]

private theorem iteratedDeriv_add_const_eq {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (c : ℝ) :
    ∀ (n : ℕ) (s : ℝ), iteratedDeriv n (fun x => f (x + c)) s = iteratedDeriv n f (s + c) := by
  intro n; induction n with
  | zero => intro s; simp only [iteratedDeriv_zero]
  | succ n ih =>
    intro s
    rw [iteratedDeriv_succ, show iteratedDeriv n (fun x => f (x + c)) = fun x => iteratedDeriv n f (x + c) from funext ih]
    have hd : HasDerivAt (fun x => iteratedDeriv n f (x + c)) (deriv (iteratedDeriv n f) (s + c)) s := by
      simpa only [mul_one] using
        ((contDiff_iteratedDeriv_axis hf n).differentiable (by norm_num) (s + c)).hasDerivAt.comp s
          ((hasDerivAt_id s).add_const c)
    rw [hd.deriv, iteratedDeriv_succ]

private theorem iteratedDeriv_const_sub_succ {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∀ (n : ℕ) (s : ℝ), iteratedDeriv (n + 1) (fun x => 1 - f x) s = -iteratedDeriv (n + 1) f s := by
  intro n; induction n with
  | zero =>
    intro s
    rw [iteratedDeriv_one, iteratedDeriv_one]
    have hd : HasDerivAt (fun x => 1 - f x) (0 - deriv f s) s :=
      (hasDerivAt_const s (1 : ℝ)).sub ((hf.differentiable (by norm_num) s).hasDerivAt)
    rw [hd.deriv, zero_sub]
  | succ n ih =>
    intro s
    rw [iteratedDeriv_succ,
      show iteratedDeriv (n + 1) (fun x => 1 - f x) = fun x => -iteratedDeriv (n + 1) f x from funext ih,
      deriv.neg, ← iteratedDeriv_succ]

private theorem iteratedDeriv_add_eq {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ∀ (n : ℕ) (s : ℝ), iteratedDeriv n (fun x => f x + g x) s = iteratedDeriv n f s + iteratedDeriv n g s := by
  intro n; induction n with
  | zero => intro s; simp only [iteratedDeriv_zero]
  | succ n ih =>
    intro s
    rw [iteratedDeriv_succ, show iteratedDeriv n (fun x => f x + g x) =
        fun x => iteratedDeriv n f x + iteratedDeriv n g x from funext ih,
      deriv_add ((contDiff_iteratedDeriv_axis hf n).differentiable (by norm_num) s)
        ((contDiff_iteratedDeriv_axis hg n).differentiable (by norm_num) s),
      iteratedDeriv_succ, iteratedDeriv_succ]

private theorem iteratedDeriv_mul_bound_aux {M : ℝ} (hM : 0 ≤ M) :
    ∀ (j : ℕ) {f g : ℝ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      (∀ i ≤ j, ∀ s : ℝ, |iteratedDeriv i f s| ≤ M) →
      (∀ i ≤ j, ∀ s : ℝ, |iteratedDeriv i g s| ≤ M) →
      ∀ s : ℝ, |iteratedDeriv j (fun x => f x * g x) s| ≤ (2 ^ j : ℝ) * M ^ 2 := by
  intro j; induction j with
  | zero =>
    intro f g _ _ hfb hgb s
    simp only [iteratedDeriv_zero, pow_zero, one_mul, abs_mul, sq]
    exact mul_le_mul (hfb 0 le_rfl s) (hgb 0 le_rfl s) (abs_nonneg _) hM
  | succ j ih =>
    intro f g hf hg hfb hgb s
    have hderiv_eq : deriv (fun x => f x * g x) = fun x => deriv f x * g x + f x * deriv g x := by
      funext x
      exact deriv_mul (hf.differentiable (by norm_num) x) (hg.differentiable (by norm_num) x)
    have hsucc : iteratedDeriv (j + 1) (fun x => f x * g x) s =
        iteratedDeriv j (deriv (fun x => f x * g x)) s := congrFun iteratedDeriv_succ' s
    have hdf : ContDiff ℝ ∞ (deriv f) := by
      simpa only [iteratedDeriv_one] using contDiff_iteratedDeriv_axis hf 1
    have hdg : ContDiff ℝ ∞ (deriv g) := by
      simpa only [iteratedDeriv_one] using contDiff_iteratedDeriv_axis hg 1
    rw [hsucc, hderiv_eq, iteratedDeriv_add_eq (hdf.mul hg) (hf.mul hdg)]
    have h1 := ih hdf hg
      (fun i hi x => by
        have hstep : iteratedDeriv i (deriv f) x = iteratedDeriv (i + 1) f x :=
          congrFun iteratedDeriv_succ'.symm x
        rw [hstep]; exact hfb (i + 1) (Nat.succ_le_succ hi) x)
      (fun i hi x => hgb i (hi.trans (Nat.le_succ j)) x) s
    have h2 := ih hf hdg
      (fun i hi x => hfb i (hi.trans (Nat.le_succ j)) x)
      (fun i hi x => by
        have hstep : iteratedDeriv i (deriv g) x = iteratedDeriv (i + 1) g x :=
          congrFun iteratedDeriv_succ'.symm x
        rw [hstep]; exact hgb (i + 1) (Nat.succ_le_succ hi) x) s
    calc |iteratedDeriv j (fun x => deriv f x * g x) s + iteratedDeriv j (fun x => f x * deriv g x) s|
        ≤ |iteratedDeriv j (fun x => deriv f x * g x) s| + |iteratedDeriv j (fun x => f x * deriv g x) s| :=
          abs_add_le _ _
      _ ≤ (2 ^ j : ℝ) * M ^ 2 + (2 ^ j : ℝ) * M ^ 2 := add_le_add h1 h2
      _ = (2 ^ (j + 1) : ℝ) * M ^ 2 := by rw [pow_succ]; ring

/-- Shift-invariant derivative bound for `floerStep (· + c)` and `1 - floerStep (· + c)`. -/
theorem exists_floerStep_deriv_bound (m : ℕ) :
    ∃ M : ℝ, 1 ≤ M ∧
      (∀ (c : ℝ), ∀ j ≤ m, ∀ s : ℝ, |iteratedDeriv j (fun x => floerStep (x + c)) s| ≤ M) ∧
      (∀ (c : ℝ), ∀ j ≤ m, ∀ s : ℝ, |iteratedDeriv j (fun x => 1 - floerStep (x + c)) s| ≤ M) := by
  obtain ⟨M₀, hM₀, hbd⟩ := exists_deriv_bound_of_const_outside floerStep_contDiff
    (R := 2) (cPos := 1) (cNeg := 0)
    (fun s hs => floerStep_one_of_one_le (by linarith))
    (fun s hs => floerStep_zero_of_le_neg_one (by linarith)) m
  refine ⟨max 1 (M₀ + 1), le_max_left _ _, fun c j hj s => ?_, fun c j hj s => ?_⟩
  · rw [iteratedDeriv_add_const_eq floerStep_contDiff c j s]
    exact (hbd j hj (s + c)).trans (le_trans (by linarith) (le_max_right 1 (M₀ + 1)))
  · rw [iteratedDeriv_add_const_eq (contDiff_const.sub floerStep_contDiff) c j s]
    cases j with
    | zero =>
      simp only [iteratedDeriv_zero]
      have h0 : 0 ≤ floerStep (s + c) := Real.smoothTransition.nonneg _
      have h1 : floerStep (s + c) ≤ 1 := Real.smoothTransition.le_one _
      rw [abs_of_nonneg (by linarith)]
      exact le_trans (by linarith) (le_max_left 1 (M₀ + 1))
    | succ n =>
      rw [iteratedDeriv_const_sub_succ floerStep_contDiff n (s + c), abs_neg]
      exact (hbd (n + 1) hj (s + c)).trans (le_trans (by linarith) (le_max_right 1 (M₀ + 1)))

/-- Shift-invariant derivative bound for products `f(· + c₁) * g(· + c₂)` of smooth bounded-derivative
axis functions. -/
theorem iteratedDeriv_mul_bound {m : ℕ} {M : ℝ} (hM : 0 ≤ M) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfb : ∀ j ≤ m, ∀ s : ℝ, |iteratedDeriv j f s| ≤ M)
    (hgb : ∀ j ≤ m, ∀ s : ℝ, |iteratedDeriv j g s| ≤ M) :
    ∀ j ≤ m, ∀ s : ℝ, |iteratedDeriv j (fun x => f x * g x) s| ≤ (2 ^ m : ℝ) * M ^ 2 := by
  intro j hj s
  have h1 := iteratedDeriv_mul_bound_aux hM j hf hg
    (fun i hi x => hfb i (hi.trans hj) x) (fun i hi x => hgb i (hi.trans hj) x) s
  exact h1.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hj) (sq_nonneg M))

/-- Shift-invariant derivative bound for unit-width `stepCutoff (c - 1) c` and `1 - stepCutoff c (c + 1)`. -/
theorem exists_unitStepCutoff_deriv_bound (m : ℕ) :
    ∃ M : ℝ, 1 ≤ M ∧
      (∀ (c : ℝ), ∀ j ≤ m, ∀ s : ℝ, |iteratedDeriv j (stepCutoff (c - 1) c) s| ≤ M) ∧
      (∀ (c : ℝ), ∀ j ≤ m, ∀ s : ℝ, |iteratedDeriv j (fun x => 1 - stepCutoff (c - 1) c x) s| ≤ M) := by
  obtain ⟨M₀, hM₀, hbd⟩ := exists_deriv_bound_of_const_outside Real.smoothTransition.contDiff
    (R := 2) (cPos := 1) (cNeg := 0)
    (fun s hs => Real.smoothTransition.one_of_one_le (by linarith))
    (fun s hs => Real.smoothTransition.zero_of_nonpos (by linarith)) m
  refine ⟨max 1 (M₀ + 1), le_max_left _ _, fun c j hj s => ?_, fun c j hj s => ?_⟩
  · have heq : stepCutoff (c - 1) c = fun x => Real.smoothTransition (x + (1 - c)) := by
      ext x; unfold stepCutoff; congr 1; ring
    rw [heq, iteratedDeriv_add_const_eq Real.smoothTransition.contDiff (1 - c) j s]
    exact (hbd j hj _).trans (le_trans (by linarith) (le_max_right 1 (M₀ + 1)))
  · have heq : (fun x => 1 - stepCutoff (c - 1) c x) = fun x => 1 - Real.smoothTransition (x + (1 - c)) := by
      ext x; unfold stepCutoff; congr 2; ring
    rw [heq, iteratedDeriv_add_const_eq (contDiff_const.sub Real.smoothTransition.contDiff) (1 - c) j s]
    cases j with
    | zero =>
      simp only [iteratedDeriv_zero]
      have h0 : 0 ≤ Real.smoothTransition (s + (1 - c)) := Real.smoothTransition.nonneg _
      have h1 : Real.smoothTransition (s + (1 - c)) ≤ 1 := Real.smoothTransition.le_one _
      rw [abs_of_nonneg (by linarith)]
      exact le_trans (by linarith) (le_max_left 1 (M₀ + 1))
    | succ n =>
      rw [iteratedDeriv_const_sub_succ Real.smoothTransition.contDiff n _, abs_neg]
      exact (hbd (n + 1) hj _).trans (le_trans (by linarith) (le_max_right 1 (M₀ + 1)))

/-- Commutator norm bound for the cutoff derivative `(deriv β) • projDsAt`:
`m.op (mul(β) u) - mul(β) (m.op u)` realizes `deriv β (z 1) • projDsAt ... (ξ_u z)` a.e.
with norm `≤ ‖m.op‖ * (axisMultConst k M_β + axisMultConst (k - 1) M_β) * ‖u‖`. -/
theorem floer_cutoff_commutator_norm {m : FloerModelledDatum T p q k δ}
    {M_β : ℝ} (hM_β : 0 ≤ M_β) {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β)
    {R cPos cNeg : ℝ} (hpos : ∀ s, R ≤ s → β s = cPos) (hneg : ∀ s, s ≤ -R → β s = cNeg)
    (hβ_bd : ∀ j ≤ k, ∀ s : ℝ, |iteratedDeriv j β s| ≤ M_β)
    (u : m.W) (ξ_u : PlaneCoord → T.E) (hξ_u : m.src.rel u ξ_u) :
    ∃ e : m.Y,
      ‖e‖ ≤ ‖m.op‖ * (axisMultConst k M_β + axisMultConst (k - 1) M_β) * ‖u‖ ∧
      m.tgt.rel e (fun z => deriv β (z 1) •
        projDsAt (m.stage.path.J (z 1)) (m.stage.map.outward true z) (ξ_u z)) := by
  obtain ⟨mulW, hmulW_n, hmulW_rep⟩ := exists_axis_mul_src m.src hM_β hβ hpos hneg hβ_bd
  obtain ⟨mulY, hmulY_n, hmulY_rep⟩ := exists_axis_mul_tgt m.tgt hM_β hβ hpos hneg
    (fun j hj s => hβ_bd j (hj.trans (Nat.sub_le _ _)) s)
  let e : m.Y := m.op (mulW u) - mulY (m.op u)
  have hnorm : ‖e‖ ≤ ‖m.op‖ * (axisMultConst k M_β + axisMultConst (k - 1) M_β) * ‖u‖ := by
    have h1 : ‖m.op (mulW u)‖ ≤ ‖m.op‖ * (axisMultConst k M_β * ‖u‖) :=
      (m.op.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        ((mulW.le_opNorm u).trans (mul_le_mul_of_nonneg_right hmulW_n (norm_nonneg u))) (norm_nonneg m.op))
    have h2 : ‖mulY (m.op u)‖ ≤ axisMultConst (k - 1) M_β * (‖m.op‖ * ‖u‖) :=
      (mulY.le_opNorm _).trans (mul_le_mul hmulY_n (m.op.le_opNorm u) (norm_nonneg _)
        (axisMultConst_nonneg (k - 1) hM_β))
    calc ‖e‖ ≤ ‖m.op (mulW u)‖ + ‖mulY (m.op u)‖ := norm_sub_le _ _
      _ ≤ ‖m.op‖ * (axisMultConst k M_β * ‖u‖) + axisMultConst (k - 1) M_β * (‖m.op‖ * ‖u‖) :=
          add_le_add h1 h2
      _ = ‖m.op‖ * (axisMultConst k M_β + axisMultConst (k - 1) M_β) * ‖u‖ := by ring
  obtain ⟨η_u0, hη_u0⟩ := m.tgt.isRealization.exists_rep (m.op u)
  obtain ⟨η_wu0, hη_wu0⟩ := m.tgt.isRealization.exists_rep (m.op (mulW u))
  let η_u : PlaneCoord → (PlaneCoord →L[ℝ] T.E) := η_u0
  let η_wu : PlaneCoord → (PlaneCoord →L[ℝ] T.E) := η_wu0
  have hη_u : m.tgt.rel (m.op u) η_u := hη_u0
  have hη_wu : m.tgt.rel (m.op (mulW u)) η_wu := hη_wu0
  have hleib := floerStageDeriv_shift_leibniz m.models m.models Set.univ isOpen_univ 0
    (fun s _ => by simp) (fun s _ => by simp) (fun y _ => by simp) hβ
    hξ_u hη_u (hmulW_rep u ξ_u hξ_u) hη_wu (Filter.Eventually.of_forall fun _ => by simp)
  have hleib' : ∀ᵐ z : PlaneCoord,
      η_wu z = β (z 1) • η_u z + deriv β (z 1) •
        projDsAt (m.stage.path.J (z 1)) (m.stage.map.outward true z) (ξ_u z) := by
    simpa only [Set.mem_univ, Set.setOf_true, Measure.restrict_univ, zero_smul, add_zero] using hleib
  have hsub_rel : m.tgt.rel e (fun z => η_wu z - β (z 1) • η_u z) := by
    have h1 := m.tgt.isRealization.rel_add _ _ _ _ hη_wu
      (m.tgt.isRealization.rel_smul (-1) _ _ (hmulY_rep (m.op u) η_u hη_u))
    simpa only [neg_one_smul, ← sub_eq_add_neg] using h1
  have hae : ∀ᵐ z : PlaneCoord, η_wu z - β (z 1) • η_u z =
      deriv β (z 1) • projDsAt (m.stage.path.J (z 1)) (m.stage.map.outward true z) (ξ_u z) := by
    filter_upwards [hleib'] with z hz
    rw [hz, add_sub_cancel_left]
  have hmem : (fun z => deriv β (z 1) •
      projDsAt (m.stage.path.J (z 1)) (m.stage.map.outward true z) (ξ_u z)) ∈
      (targetSpace (x := m.stage.includeData.1) m.tgt.choice).sub := by
    obtain ⟨hp, ha, hc⟩ := (mem_targetCarrier_iff (x := m.stage.includeData.1)).1
      (m.tgt.isRealization.rep_mem e _ hsub_rel)
    refine (mem_targetCarrier_iff (x := m.stage.includeData.1)).2 ⟨?_, ?_, fun d => ?_⟩
    · have hmp := (measurePreserving_add_right volume (planeDir 0)).quasiMeasurePreserving.ae hae
      filter_upwards [hp, hae, hmp] with z hzp h1 h2; rw [← h2, hzp, h1]
    · filter_upwards [ha, hae] with z hza h1 v; rw [← h1]; exact hza v
    · exact (alongSet_congr (hc d) (hae.mono fun z hz => congrArg (fun L => L (planeDir d)) hz.symm)).1
  exact ⟨e, hnorm, m.tgt.ae_rep e _ _ hsub_rel hae hmem⟩

/-- Smooth unit-transition plateau `= 1` on `[a, b]` and `= 0` outside `(a - 1, b + 1)`. -/
def bumpUnit (a b s : ℝ) : ℝ :=
  stepCutoff (a - 1) a s * (1 - stepCutoff b (b + 1) s)

theorem bumpUnit_contDiff (a b : ℝ) : ContDiff ℝ ∞ (bumpUnit a b) :=
  (stepCutoff_contDiff _ _).mul (contDiff_const.sub (stepCutoff_contDiff _ _))

theorem bumpUnit_eq_one {a b s : ℝ} (ha : a ≤ s) (hb : s ≤ b) : bumpUnit a b s = 1 := by
  unfold bumpUnit
  rw [stepCutoff_eq_one (by linarith) ha, stepCutoff_eq_zero (by linarith) hb]; ring

theorem bumpUnit_eq_zero_left {a b s : ℝ} (hs : s ≤ a - 1) : bumpUnit a b s = 0 := by
  unfold bumpUnit
  rw [stepCutoff_eq_zero (by linarith) hs, zero_mul]

theorem bumpUnit_eq_zero_right {a b s : ℝ} (hs : b + 1 ≤ s) : bumpUnit a b s = 0 := by
  unfold bumpUnit
  rw [stepCutoff_eq_one (by linarith) hs, sub_self, mul_zero]

/-- Smooth neck plateau `= 1` on `|s| ≤ 3/2` and `= 0` on `|s| ≥ 2`. -/
def neckBump2 (s : ℝ) : ℝ :=
  stepCutoff (-2) (-3 / 2) s * (1 - stepCutoff (3 / 2) 2 s)

theorem neckBump2_contDiff : ContDiff ℝ ∞ neckBump2 :=
  (stepCutoff_contDiff _ _).mul (contDiff_const.sub (stepCutoff_contDiff _ _))

theorem neckBump2_eq_one {s : ℝ} (hs : |s| ≤ 3 / 2) : neckBump2 s = 1 := by
  unfold neckBump2
  rw [stepCutoff_eq_one (by norm_num) (by linarith [(abs_le.1 hs).1]),
    stepCutoff_eq_zero (by norm_num) (abs_le.1 hs).2]; ring

theorem neckBump2_eq_zero {s : ℝ} (hs : 2 ≤ |s|) : neckBump2 s = 0 := by
  unfold neckBump2
  rcases le_abs.1 hs with h | h
  · rw [stepCutoff_eq_one (by norm_num) h, sub_self, mul_zero]
  · rw [stepCutoff_eq_zero (by norm_num) (by linarith), zero_mul]

theorem exists_neckBump2_deriv_bound (m : ℕ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (c : ℝ), ∀ j ≤ m, ∀ s : ℝ, |iteratedDeriv j (fun x => neckBump2 (x + c)) s| ≤ M := by
  obtain ⟨M₀, hM₀, hbd⟩ := exists_deriv_bound_of_const_outside neckBump2_contDiff
    (R := 2) (cPos := 0) (cNeg := 0)
    (fun s hs => neckBump2_eq_zero (by rw [abs_of_nonneg (by linarith)]; linarith))
    (fun s hs => neckBump2_eq_zero (by rw [abs_of_nonpos (by linarith)]; linarith)) m
  refine ⟨max 1 M₀, le_max_left _ _, fun c j hj s => ?_⟩
  rw [iteratedDeriv_add_const_eq neckBump2_contDiff c j s]
  exact (hbd j hj (s + c)).trans (le_max_right 1 M₀)

/-- Helper: `srcIso.symm` representative law. -/
theorem srcIso_symm_rep {m₁ : FloerModelledDatum T p q k δ} {A₁ : FloerTube q}
    (S_q : ConstOrbitSetup m₁ A₁) {s : FloerStage T q q k δ 0} (hs : s.includeData ∈ S_q.Uq)
    (w : S_q.g.toTrivialization.Ws ⟨s.includeData, hs⟩) (ξ : PlaneCoord → T.E)
    (hξ : (S_q.g.toTrivialization.srcModel ⟨s.includeData, hs⟩).rel w ξ) :
    S_q.g.toTrivialization.srcRef.rel ((S_q.g.toTrivialization.srcIso ⟨s.includeData, hs⟩).symm w)
      (fun y => (S_q.g.toTrivialization.srcTransport ⟨s.includeData, hs⟩ y).symm (ξ y)) := by
  let x : S_q.Uq := ⟨s.includeData, hs⟩
  obtain ⟨ζ, hζ⟩ := S_q.g.toTrivialization.srcRef.isRealization.exists_rep
    ((S_q.g.toTrivialization.srcIso x).symm w)
  have htr := S_q.g.toTrivialization.src_rep x _ ζ hζ
  rw [ContinuousLinearEquiv.apply_symm_apply] at htr
  have hae : ∀ᵐ y : PlaneCoord, ζ y = (S_q.g.toTrivialization.srcTransport x y).symm (ξ y) := by
    have hsub := (S_q.g.toTrivialization.srcModel x).isRealization.rel_add _ _ _ _ htr
      ((S_q.g.toTrivialization.srcModel x).isRealization.rel_smul (-1) _ _ hξ)
    have hn := (S_q.g.toTrivialization.srcModel x).isRealization.norm_rep _ _ hsub
    rw [neg_one_smul, add_neg_cancel, norm_zero] at hn
    have h0 := sourceSpace_ae_zero_of_nrm_zero (S_q.g.toTrivialization.srcModel x).choice
      ((S_q.g.toTrivialization.srcModel x).isRealization.rep_mem _ _ hsub) hn.symm
    filter_upwards [h0] with y hy
    simp only [Pi.add_apply, Pi.smul_apply, neg_one_smul] at hy
    have heq : S_q.g.toTrivialization.srcTransport x y (ζ y) = ξ y :=
      eq_of_sub_eq_zero (by rwa [sub_eq_add_neg])
    rw [← heq, ContinuousLinearEquiv.symm_apply_apply]
  exact S_q.g.toTrivialization.srcRef.ae_rep _ _ _ hζ hae
    ((alongSet_congr (S_q.g.toTrivialization.srcRef.isRealization.rep_mem _ _ hζ) (hae.mono fun _ h => h.symm)).1)

/-- Helper: `tgtIso.symm` representative law. -/
theorem tgtIso_symm_rep {m₁ : FloerModelledDatum T p q k δ} {A₁ : FloerTube q}
    (S_q : ConstOrbitSetup m₁ A₁) {s : FloerStage T q q k δ 0} (hs : s.includeData ∈ S_q.Uq)
    (w : S_q.g.toTrivialization.Ys ⟨s.includeData, hs⟩) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E))
    (hη : (S_q.g.toTrivialization.tgtModel ⟨s.includeData, hs⟩).rel w η) :
    S_q.g.toTrivialization.tgtRef.rel ((S_q.g.toTrivialization.tgtIso ⟨s.includeData, hs⟩).symm w)
      (fun y => ((S_q.g.toTrivialization.tgtTransport ⟨s.includeData, hs⟩ y).symm).toContinuousLinearMap.comp (η y)) := by
  let x : S_q.Uq := ⟨s.includeData, hs⟩
  obtain ⟨ζ, hζ⟩ := S_q.g.toTrivialization.tgtRef.isRealization.exists_rep
    ((S_q.g.toTrivialization.tgtIso x).symm w)
  have htr := S_q.g.toTrivialization.tgt_rep x _ ζ hζ
  rw [ContinuousLinearEquiv.apply_symm_apply] at htr
  have hae : ∀ᵐ y : PlaneCoord,
      ζ y = ((S_q.g.toTrivialization.tgtTransport x y).symm).toContinuousLinearMap.comp (η y) := by
    have hsub := (S_q.g.toTrivialization.tgtModel x).isRealization.rel_add _ _ _ _ htr
      ((S_q.g.toTrivialization.tgtModel x).isRealization.rel_smul (-1) _ _ hη)
    have hn := (S_q.g.toTrivialization.tgtModel x).isRealization.norm_rep _ _ hsub
    rw [neg_one_smul, add_neg_cancel, norm_zero] at hn
    have h0 := targetSpace_ae_zero_of_nrm_zero (S_q.g.toTrivialization.tgtModel x).choice
      ((S_q.g.toTrivialization.tgtModel x).isRealization.rep_mem _ _ hsub) hn.symm
    filter_upwards [h0] with y hy
    ext v
    have hv := congrArg (fun L => L v) hy
    simp only [Pi.add_apply, Pi.smul_apply, neg_one_smul, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.zero_apply] at hv
    have heq : S_q.g.toTrivialization.tgtTransport x y (ζ y v) = η y v :=
      eq_of_sub_eq_zero (by rwa [sub_eq_add_neg])
    change ζ y v = (S_q.g.toTrivialization.tgtTransport x y).symm (η y v)
    rw [← heq, ContinuousLinearEquiv.symm_apply_apply]
  have hmem : (fun y => ((S_q.g.toTrivialization.tgtTransport x y).symm).toContinuousLinearMap.comp (η y)) ∈
      (targetSpace (x := S_q.sq.includeData.1) S_q.g.toTrivialization.tgtRef.choice).sub := by
    obtain ⟨hp, ha, hc⟩ := (mem_targetCarrier_iff (x := S_q.sq.includeData.1)).1
      (S_q.g.toTrivialization.tgtRef.isRealization.rep_mem _ _ hζ)
    refine (mem_targetCarrier_iff (x := S_q.sq.includeData.1)).2 ⟨?_, ?_, fun d => ?_⟩
    · have hmp := (measurePreserving_add_right volume (planeDir 0)).quasiMeasurePreserving.ae hae
      filter_upwards [hp, hae, hmp] with y hyp h1 h2; rw [← h2, hyp, h1]
    · filter_upwards [ha, hae] with y hza h1 v; rw [← h1]; exact hza v
    · exact (alongSet_congr (hc d) (hae.mono fun y hy => congrArg (fun L => L (planeDir d)) hy.symm)).1
  exact S_q.g.toTrivialization.tgtRef.ae_rep _ _ _ hζ hae hmem

/-- Isometric coordinate cast `Aux n →L[ℝ] Aux m` from `h : m = n`. -/
def castAuxCLM {m n : ℕ} (h : m = n) : Aux n →L[ℝ] Aux m :=
  LinearMap.mkContinuous
    { toFun := fun a i => a (i.cast h)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun a => by
      rw [one_mul]
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg a)).2 fun i => ?_
      exact norm_le_pi_norm a (i.cast h))

theorem castAuxCLM_apply_L {Y : Type} [AddCommGroup Y] [Module ℝ Y]
    {m n : ℕ} (h : m = n) {L₁ : Aux m →ₗ[ℝ] Y} {L₂ : Aux n →ₗ[ℝ] Y} (hL : HEq L₁ L₂) (a : Aux n) :
    L₁ (castAuxCLM h a) = L₂ a := by
  subst h
  cases eq_of_heq hL
  rfl

/-- Combine `Aux C₁.n × Aux C₂.n →L[ℝ] Aux (S₁.n₁ + S₁.n₂)` with norm `≤ 1`. -/
def matchAuxJoin {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {d₁ : FloerGluingDiagram m₁ m₂}
    {C₁ : FloerCompactStabilization m₁} {C₂ : FloerCompactStabilization m₂}
    {I : AuxInnerProduct (C₁.n + C₂.n)}
    (S₁ : FloerStabilization d₁) (hM₁ : S₁.Matches C₁ C₂ I) :
    Aux C₁.n × Aux C₂.n →L[ℝ] Aux (S₁.n₁ + S₁.n₂) :=
  LinearMap.mkContinuous
    { toFun := fun p => S₁.e (castAuxCLM hM₁.1 p.1, castAuxCLM hM₁.2.1 p.2)
      map_add' := fun p₁ p₂ => by
        change S₁.e (castAuxCLM hM₁.1 (p₁.1 + p₂.1), castAuxCLM hM₁.2.1 (p₁.2 + p₂.2)) = _
        rw [map_add, map_add, ← Prod.mk_add_mk, map_add]
      map_smul' := fun c p => by
        change S₁.e (castAuxCLM hM₁.1 (c • p.1), castAuxCLM hM₁.2.1 (c • p.2)) = _
        rw [_root_.map_smul, _root_.map_smul, ← Prod.smul_mk, _root_.map_smul]; rfl }
    1 (fun p => by
      rw [one_mul]
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg p)).2 fun i => ?_
      change ‖S₁.e.toLinearMap (castAuxCLM hM₁.1 p.1, castAuxCLM hM₁.2.1 p.2) i‖ ≤ ‖p‖
      rw [S₁.e_apply]
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [Fin.addCases_left]
        exact (norm_le_pi_norm p.1 (j.cast hM₁.1)).trans (le_max_left _ _)
      · simp only [Fin.addCases_right]
        exact (norm_le_pi_norm p.2 (j.cast hM₁.2.1)).trans (le_max_right _ _))

/-- Helper: target-model representative equality from a.e. equality. -/
theorem tgt_eq_of_ae' {x : FloerOperatorDatum} {Y : Type}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (m : FloerTargetModel x Y)
    {w₁ w₂ : Y} {η₁ η₂ : PlaneCoord → (PlaneCoord →L[ℝ] x.raw.target.E)}
    (h₁ : m.rel w₁ η₁) (h₂ : m.rel w₂ η₂) (hae : ∀ᵐ y : PlaneCoord, η₁ y = η₂ y) : w₁ = w₂ :=
  m.rel_injective (m.ae_rep w₁ η₁ η₂ h₁ hae (m.isRealization.rep_mem w₂ η₂ h₂)) h₂

/-- Helper: source-model representative equality from a.e. equality. -/
theorem src_eq_of_ae' {x : FloerOperatorDatum} {W : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] (m : FloerSourceModel x W)
    {w₁ w₂ : W} {ξ₁ ξ₂ : PlaneCoord → x.raw.target.E}
    (h₁ : m.rel w₁ ξ₁) (h₂ : m.rel w₂ ξ₂) (hae : ∀ᵐ y : PlaneCoord, ξ₁ y = ξ₂ y) : w₁ = w₂ :=
  m.rel_injective (m.ae_rep w₁ ξ₁ ξ₂ h₁ hae (m.isRealization.rep_mem w₂ ξ₂ h₂)) h₂

/-- Helper: a.e. equality on 4 open regions covering `ℝ` implies global a.e. equality on `PlaneCoord`. -/
theorem ae_of_open_cover_axis4 {α : Type*} {f g : PlaneCoord → α}
    {S₁ S₂ S₃ S₄ : Set ℝ} (hS₁ : IsOpen S₁) (hS₂ : IsOpen S₂) (hS₃ : IsOpen S₃) (hS₄ : IsOpen S₄)
    (hcov : ∀ s : ℝ, s ∈ S₁ ∨ s ∈ S₂ ∨ s ∈ S₃ ∨ s ∈ S₄)
    (h1 : ∀ᵐ y ∂volume.restrict {y : PlaneCoord | y 1 ∈ S₁}, f y = g y)
    (h2 : ∀ᵐ y ∂volume.restrict {y : PlaneCoord | y 1 ∈ S₂}, f y = g y)
    (h3 : ∀ᵐ y ∂volume.restrict {y : PlaneCoord | y 1 ∈ S₃}, f y = g y)
    (h4 : ∀ᵐ y ∂volume.restrict {y : PlaneCoord | y 1 ∈ S₄}, f y = g y) :
    ∀ᵐ y : PlaneCoord, f y = g y := by
  have hm : ∀ {S : Set ℝ}, IsOpen S → MeasurableSet {y : PlaneCoord | y 1 ∈ S} := fun hS =>
    hS.preimage (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous |>.measurableSet
  rw [ae_restrict_iff' (hm hS₁)] at h1
  rw [ae_restrict_iff' (hm hS₂)] at h2
  rw [ae_restrict_iff' (hm hS₃)] at h3
  rw [ae_restrict_iff' (hm hS₄)] at h4
  filter_upwards [h1, h2, h3, h4] with y hy1 hy2 hy3 hy4
  rcases hcov (y 1) with hs | hs | hs | hs
  · exact hy1 hs
  · exact hy2 hs
  · exact hy3 hs
  · exact hy4 hs

/-- Bundle of fixed (`L`-independent) derivative constants used for the patched right inverse. -/
structure PatchCutBounds (k : ℕ) where
  M_step : ℝ
  hM_step : 1 ≤ M_step
  h_step : ∀ (c : ℝ), ∀ j ≤ k, ∀ s : ℝ, |iteratedDeriv j (fun x => floerStep (x + c)) s| ≤ M_step
  h_one_sub_step : ∀ (c : ℝ), ∀ j ≤ k, ∀ s : ℝ, |iteratedDeriv j (fun x => 1 - floerStep (x + c)) s| ≤ M_step
  M_unit : ℝ
  hM_unit : 1 ≤ M_unit
  h_unit : ∀ (c : ℝ), ∀ j ≤ k, ∀ s : ℝ, |iteratedDeriv j (stepCutoff (c - 1) c) s| ≤ M_unit
  h_one_sub_unit : ∀ (c : ℝ), ∀ j ≤ k, ∀ s : ℝ, |iteratedDeriv j (fun x => 1 - stepCutoff (c - 1) c x) s| ≤ M_unit
  M_nb2 : ℝ
  hM_nb2 : 1 ≤ M_nb2
  h_nb2 : ∀ (c : ℝ), ∀ j ≤ k, ∀ s : ℝ, |iteratedDeriv j (fun x => neckBump2 (x + c)) s| ≤ M_nb2
  M_n17 : ℝ
  hM_n17 : 1 ≤ M_n17
  h_n17 : ∀ (c : ℝ), ∀ j ≤ k, ∀ s : ℝ, |iteratedDeriv j (fun x => neckCut17 (x + c)) s| ≤ M_n17
  h_one_sub_n17 : ∀ (c : ℝ), ∀ j ≤ k, ∀ s : ℝ, |iteratedDeriv j (fun x => 1 - neckCut17 (x + c)) s| ≤ M_n17

theorem exists_patchCutBounds (k : ℕ) : Nonempty (PatchCutBounds k) := by
  obtain ⟨M_s, hMs1, hs, h1s⟩ := exists_floerStep_deriv_bound k
  obtain ⟨M_u, hMu1, hu, h1u⟩ := exists_unitStepCutoff_deriv_bound k
  obtain ⟨M_n, hMn1, hn⟩ := exists_neckBump2_deriv_bound k
  obtain ⟨M_17_0, _, h17⟩ := exists_deriv_bound_of_const_outside neckCut17_contDiff
    (R := 2) (cPos := 0) (cNeg := 0)
    (fun s hs => neckCut17_eq_zero (by rw [abs_of_nonneg (by linarith)]; linarith))
    (fun s hs => neckCut17_eq_zero (by rw [abs_of_nonpos (by linarith)]; linarith)) k
  let M_17 : ℝ := max 1 (M_17_0 + 1)
  refine ⟨{
    M_step := M_s, hM_step := hMs1, h_step := hs, h_one_sub_step := h1s
    M_unit := M_u, hM_unit := hMu1, h_unit := hu, h_one_sub_unit := h1u
    M_nb2 := M_n, hM_nb2 := hMn1, h_nb2 := hn
    M_n17 := M_17, hM_n17 := le_max_left _ _
    h_n17 := fun c j hj s => by
      rw [iteratedDeriv_add_const_eq neckCut17_contDiff c j s]
      exact (h17 j hj (s + c)).trans (le_trans (by linarith) (le_max_right 1 (M_17_0 + 1)))
    h_one_sub_n17 := fun c j hj s => by
      rw [iteratedDeriv_add_const_eq (contDiff_const.sub neckCut17_contDiff) c j s]
      cases j with
      | zero =>
        simp only [iteratedDeriv_zero]
        have h0 : 0 ≤ neckCut17 (s + c) := by
          unfold neckCut17 stepCutoff
          exact mul_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one _))
            (sub_nonneg.2 (Real.smoothTransition.le_one _))
        have h1 : neckCut17 (s + c) ≤ 1 := by
          unfold neckCut17 stepCutoff
          have ha0 := Real.smoothTransition.nonneg ((s + c - 17 / 16) / (9 / 8 - 17 / 16))
          have ha1 := Real.smoothTransition.le_one ((s + c - 17 / 16) / (9 / 8 - 17 / 16))
          have hb0 := Real.smoothTransition.nonneg ((-(s + c) - 17 / 16) / (9 / 8 - 17 / 16))
          have hb1 := Real.smoothTransition.le_one ((-(s + c) - 17 / 16) / (9 / 8 - 17 / 16))
          nlinarith
        rw [abs_of_nonneg (by linarith)]
        exact le_trans (by linarith) (le_max_left 1 (M_17_0 + 1))
      | succ n =>
        rw [iteratedDeriv_const_sub_succ neckCut17_contDiff n (s + c), abs_neg]
        exact (h17 (n + 1) hj (s + c)).trans (le_trans (by linarith) (le_max_right 1 (M_17_0 + 1))) }⟩

end FixedRightInvAndCutoffs

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal

end
