import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.CZLinear.Symplectic

/-!
# Existence of a `C¹` regular symplectic representative (`∃ k, CZ.index A k`)

Given any continuous symplectic path `A : [0, 1] → Sp(2n)` with `A 0 = id` and `¬ CZ.crossing A 1`,
we construct a continuous homotopy rel both endpoints to a `C¹` regular path `γ` in three explicit
steps:
1. Piecewise symplectic Cayley smoothing `A ~ A₁`, with `A₁` locally constant at every knot `j/N`
   and constant outside `[0, 1]`.
2. Speed-up reparametrization `A₁ ~ A₂`, `A₂ t = A₁ (2 t)`, sitting constantly at `A 1` on `[1/2, 1]`.
3. Phase twist `A₂ ~ γ`, `γ t = exp(i ψ(t)) A₂(t)`, where `ψ(0) = ψ(1) = 0`, `ψ'(t) = 4πm > C`
   on `[0, 1/2]` (strictly positive crossings), `|ψ(t) - 2πm| < η` on `[1/2, 1/2 + δ]` (no crossings),
   and `ψ'(t) = -a < 0` on `[1/2 + δ, 1]` (strictly negative crossings).
-/

noncomputable section

open scoped Topology ContDiff Matrix BigOperators
open Set Filter

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.CZLinear

open ImplicitAtlas.Full.HF

/-! ### Smooth flat-ended transition function -/

/-- Smooth transition function equal to `0` on `(-∞, 1/4]` and `1` on `[3/4, ∞)`. -/
def stepFn (u : ℝ) : ℝ :=
  Real.smoothTransition (2 * u - 1 / 2)

theorem stepFn_contDiff : ContDiff ℝ ∞ stepFn :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem stepFn_zero_of_le {u : ℝ} (hu : u ≤ 1 / 4) : stepFn u = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem stepFn_one_of_ge {u : ℝ} (hu : 3 / 4 ≤ u) : stepFn u = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem stepFn_nonneg (u : ℝ) : 0 ≤ stepFn u :=
  Real.smoothTransition.nonneg _

theorem stepFn_le_one (u : ℝ) : stepFn u ≤ 1 :=
  Real.smoothTransition.le_one _

/-! ### Concatenation of endpoint-fixing symplectic homotopies -/

/-- Concatenate two homotopies `B₁` (from `A₀` to `A₁`) and `B₂` (from `A₁` to `A₂`) in `s`. -/
def concatHomotopy {n : ℕ} (B₁ B₂ : ℝ → ℝ → CZ.Mat n) : ℝ → ℝ → CZ.Mat n :=
  fun s t => if s ≤ 1 / 2 then B₁ (2 * s) t else B₂ (2 * s - 1) t

theorem concatHomotopy_props {n : ℕ} {B₁ B₂ : ℝ → ℝ → CZ.Mat n}
    (h1c : ∀ v, ContinuousOn (fun p : ℝ × ℝ => B₁ p.1 p.2 v) (Set.Icc 0 1 ×ˢ Set.Icc 0 1))
    (h2c : ∀ v, ContinuousOn (fun p : ℝ × ℝ => B₂ p.1 p.2 v) (Set.Icc 0 1 ×ˢ Set.Icc 0 1))
    (h1s : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, CZ.symplectic (B₁ s t))
    (h2s : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, CZ.symplectic (B₂ s t))
    (hmatch : ∀ t ∈ Set.Icc (0 : ℝ) 1, B₁ 1 t = B₂ 0 t)
    (h1end : ∀ s ∈ Set.Icc (0 : ℝ) 1, B₁ s 0 = B₁ 0 0 ∧ B₁ s 1 = B₁ 0 1)
    (h2end : ∀ s ∈ Set.Icc (0 : ℝ) 1, B₂ s 0 = B₁ 0 0 ∧ B₂ s 1 = B₁ 0 1) :
    (∀ v, ContinuousOn (fun p : ℝ × ℝ => concatHomotopy B₁ B₂ p.1 p.2 v)
      (Set.Icc 0 1 ×ˢ Set.Icc 0 1)) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, CZ.symplectic (concatHomotopy B₁ B₂ s t)) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, concatHomotopy B₁ B₂ s 0 = B₁ 0 0 ∧
      concatHomotopy B₁ B₂ s 1 = B₁ 0 1) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, concatHomotopy B₁ B₂ 0 t = B₁ 0 t) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, concatHomotopy B₁ B₂ 1 t = B₂ 1 t) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro v
    have hunion : Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 =
        (Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (0 : ℝ) 1) ∪
          (Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
      rw [← Set.union_prod, Set.Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
    rw [hunion]
    have hL : ContinuousOn (fun p : ℝ × ℝ => concatHomotopy B₁ B₂ p.1 p.2 v)
        (Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (0 : ℝ) 1) := by
      have hc : ContinuousOn (fun p : ℝ × ℝ => B₁ (2 * p.1) p.2 v)
          (Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (0 : ℝ) 1) :=
        (h1c v).comp ((continuousOn_const.mul continuousOn_fst).prod continuousOn_snd) fun p hp =>
          ⟨⟨by dsimp only; linarith [hp.1.1], by dsimp only; linarith [hp.1.2]⟩, hp.2⟩
      exact hc.congr fun p hp => by simp only [concatHomotopy, hp.1.2, ↓reduceIte]
    have hR : ContinuousOn (fun p : ℝ × ℝ => concatHomotopy B₁ B₂ p.1 p.2 v)
        (Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
      have hc : ContinuousOn (fun p : ℝ × ℝ => B₂ (2 * p.1 - 1) p.2 v)
          (Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
        (h2c v).comp (((continuousOn_const.mul continuousOn_fst).sub continuousOn_const).prod
          continuousOn_snd) fun p hp =>
          ⟨⟨by dsimp only; linarith [hp.1.1], by dsimp only; linarith [hp.1.2]⟩, hp.2⟩
      refine hc.congr fun p hp => ?_
      unfold concatHomotopy
      by_cases hs : p.1 ≤ 1 / 2
      · have heq : p.1 = 1 / 2 := le_antisymm hs hp.1.1
        rw [if_pos hs, heq]
        norm_num
        exact congrFun (congrArg DFunLike.coe (hmatch p.2 hp.2)) v
      · rw [if_neg hs]
    exact continuousOn_union_of_isClosed hL hR (isClosed_Icc.prod isClosed_Icc)
      (isClosed_Icc.prod isClosed_Icc)
  · intro s hs t ht
    unfold concatHomotopy
    split_ifs with h
    · exact h1s (2 * s) ⟨by linarith [hs.1], by linarith⟩ t ht
    · exact h2s (2 * s - 1) ⟨by linarith, by linarith [hs.2]⟩ t ht
  · intro s hs
    unfold concatHomotopy
    split_ifs with h
    · exact h1end (2 * s) ⟨by linarith [hs.1], by linarith⟩
    · exact h2end (2 * s - 1) ⟨by linarith, by linarith [hs.2]⟩
  · intro t _; simp [concatHomotopy]
  · intro t _; simp [concatHomotopy]; norm_num

/-! ### Step 1: Piecewise Cayley smoothing rel both endpoints -/

theorem contDiffAt_matrix_inv_real {n : ℕ} {f : ℝ → Matrix (Idx n) (Idx n) ℝ} {t₀ : ℝ}
    (hf : ∀ α β, ContDiffAt ℝ 1 (fun t => f t α β) t₀)
    (hunit : IsUnit (f t₀).det) (α β : Idx n) :
    ContDiffAt ℝ 1 (fun t => (f t)⁻¹ α β) t₀ := by
  have hdet_poly : ∀ (g : ℝ → Matrix (Idx n) (Idx n) ℝ),
      (∀ i j, ContDiffAt ℝ 1 (fun t => g t i j) t₀) →
      ContDiffAt ℝ 1 (fun t => (g t).det) t₀ := by
    intro g hg
    have hpoly : (fun t => (g t).det) =
        fun t => ∑ σ : Equiv.Perm (Idx n), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Idx n, g t (σ i) i := by
      ext t
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Units.smul_def, zsmul_eq_mul]
    rw [hpoly]
    refine ContDiffAt.sum fun σ _ => contDiffAt_const.mul ?_
    have hprod : ∀ s : Finset (Idx n), ContDiffAt ℝ 1 (fun t => ∏ i ∈ s, g t (σ i) i) t₀ := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp only [Finset.prod_empty]; exact contDiffAt_const
      | @insert a s ha ih =>
        simp only [Finset.prod_insert ha]
        exact (hg (σ a) a).mul ih
    exact hprod Finset.univ
  have hdet : ContDiffAt ℝ 1 (fun t => (f t).det) t₀ := hdet_poly f hf
  have hadj : ContDiffAt ℝ 1 (fun t => (f t).adjugate α β) t₀ := by
    have heq : (fun t => (f t).adjugate α β) =
        fun t => ((f t).updateRow β (Pi.single α 1)).det := by
      ext t; exact Matrix.adjugate_apply _ α β
    rw [heq]
    refine hdet_poly _ fun i j => ?_
    by_cases hi : i = β
    · subst hi; simp only [Matrix.updateRow_self]; exact contDiffAt_const
    · simp only [Matrix.updateRow_ne hi]; exact hf i j
  have hinv_eq : (fun t => (f t)⁻¹ α β) = fun t => (f t).det⁻¹ * (f t).adjugate α β := by
    ext t
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rfl
  rw [hinv_eq]
  exact (hdet.inv (isUnit_iff_ne_zero.mp hunit)).mul hadj

theorem smooth_rel_endpoints {n : ℕ} (A : ℝ → CZ.Mat n)
    (hcont : ∀ v, ContinuousOn (fun t => A t v) (Set.Icc 0 1))
    (hsymp : ∀ t ∈ Set.Icc (0 : ℝ) 1, CZ.symplectic (A t)) :
    ∃ H : ℝ → ℝ → CZ.Mat n,
      (∀ v, ContinuousOn (fun p : ℝ × ℝ => H p.1 p.2 v) (Set.Icc 0 1 ×ˢ Set.Icc 0 1)) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, CZ.symplectic (H s t)) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, H s 0 = A 0 ∧ H s 1 = A 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, H 0 t = A t) ∧
      (∀ v, ContDiff ℝ 1 (fun t => H 1 t v)) ∧
      (∀ t : ℝ, t ≤ 0 → H 1 t = A 0) ∧
      (∀ t : ℝ, 1 ≤ t → H 1 t = A 1) := by
  obtain ⟨r, hrpos, hrball⟩ := exists_sympCayley_ball n
  have hMcont : ContinuousOn (fun t => toRealMat (A t)) (Set.Icc 0 1) :=
    continuousOn_toRealMat_iff.mp hcont
  have hMinv : ContinuousOn (fun t => (toRealMat (A t))⁻¹) (Set.Icc 0 1) :=
    continuousOn_symplectic_inv hcont hsymp
  let g : ℝ × ℝ → ℝ := fun p => frobSq ((toRealMat (A p.1))⁻¹ * toRealMat (A p.2) - 1)
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
    refine (continuous_frobSq n).comp_continuousOn ?_
    exact ((hMinv.comp continuousOn_fst fun p hp => hp.1).mul
      (hMcont.comp continuousOn_snd fun p hp => hp.2)).sub continuousOn_const
  have hg_diag : ∀ t ∈ Set.Icc (0 : ℝ) 1, g (t, t) = 0 := by
    intro t ht
    simp only [g, Matrix.nonsing_inv_mul _ (symplectic_det_isUnit (hsymp t ht)), sub_self,
      frobSq, Matrix.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero]
  have hunif := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hg_cont
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨δ, hδpos, hδ⟩ := hunif r hrpos
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hNpos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
    rw [hN0, Nat.cast_zero] at hN
    linarith [div_pos (zero_lt_one : (0 : ℝ) < 1) hδpos]
  have hNposR : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  have h1N : (1 : ℝ) / N < δ := by
    rw [div_lt_iff₀ hNposR]
    have := (div_lt_iff₀ hδpos).mp hN
    linarith
  have hsmall : ∀ t₁ ∈ Set.Icc (0 : ℝ) 1, ∀ t₂ ∈ Set.Icc (0 : ℝ) 1,
      |t₁ - t₂| ≤ (1 : ℝ) / N →
      IsUnit ((toRealMat (A t₁))⁻¹ * toRealMat (A t₂) + 1).det ∧
        frobSq (sympCayley ((toRealMat (A t₁))⁻¹ * toRealMat (A t₂))) < 1 := by
    intro t₁ ht₁ t₂ ht₂ hst
    apply hrball
    have hdist : dist (t₁, t₂) (t₁, t₁) < δ := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_right (abs_nonneg _), abs_sub_comm]
      exact lt_of_le_of_lt hst h1N
    have hlt := hδ (t₁, t₂) ⟨ht₁, ht₂⟩ (t₁, t₁) ⟨ht₁, ht₁⟩ hdist
    rw [Real.dist_eq, hg_diag t₁ ht₁, sub_zero] at hlt
    exact lt_of_le_of_lt (le_abs_self _) hlt
  -- Knot times and Cayley increments
  let knot : ℕ → ℝ := fun j => (j : ℝ) / N
  have hknot_mem : ∀ j ≤ N, knot j ∈ Set.Icc (0 : ℝ) 1 := fun j hj =>
    ⟨div_nonneg (Nat.cast_nonneg j) hNposR.le, (div_le_one hNposR).mpr (by exact_mod_cast hj)⟩
  let relMat : ℕ → ℝ → Matrix (Idx n) (Idx n) ℝ := fun j t =>
    (toRealMat (A (knot j)))⁻¹ * toRealMat (A t)
  let T : ℕ → ℝ → Matrix (Idx n) (Idx n) ℝ := fun j t => sympCayley (relMat j t)
  let Tstep : ℕ → Matrix (Idx n) (Idx n) ℝ := fun j => T j (knot (j + 1))
  let pieceH : ℕ → ℝ → ℝ → CZ.Mat n := fun j s t =>
    ofRealMat (toRealMat (A (knot j)) *
      sympCayleyInv ((1 - s) • T j t + s • (stepFn ((N : ℝ) * t - j) • Tstep j)))
  let pieceSmooth : ℕ → ℝ → CZ.Mat n := fun j t =>
    ofRealMat (toRealMat (A (knot j)) *
      sympCayleyInv (stepFn ((N : ℝ) * t - j) • Tstep j))
  have hpiece_eq : ∀ j t, pieceH j 1 t = pieceSmooth j t := fun j t => by
    simp [pieceH, pieceSmooth]
  have hT_props : ∀ j < N, ∀ t ∈ Set.Icc (knot j) (knot (j + 1)),
      IsUnit (relMat j t + 1).det ∧ frobSq (T j t) < 1 ∧ (T j t)ᵀ = T j t := by
    intro j hj t ht
    have ht0 : knot j ∈ Set.Icc (0 : ℝ) 1 := hknot_mem j hj.le
    have ht1 : knot (j + 1) ∈ Set.Icc (0 : ℝ) 1 := hknot_mem (j + 1) hj
    have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht0.1.trans ht.1, ht.2.trans ht1.2⟩
    have hdiff : |knot j - t| ≤ (1 : ℝ) / N := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      have hba : knot (j + 1) - knot j = (1 : ℝ) / N := by
        simp only [knot, Nat.cast_add, Nat.cast_one]; ring
      linarith [ht.2, hba]
    obtain ⟨hu, hf⟩ := hsmall (knot j) ht0 t ht_mem hdiff
    refine ⟨hu, hf, ?_⟩
    have hrel_symp : CZ.symplectic (ofRealMat (relMat j t)) := by
      have heq : ofRealMat (relMat j t) =
          ((symplecticEquiv (hsymp (knot j) ht0)).symm.toLinearMap).comp (A t) := by
        rw [← ofRealMat_toRealMat (((symplecticEquiv (hsymp (knot j) ht0)).symm.toLinearMap).comp (A t)),
          toRealMat_comp]
        congr 1
        unfold relMat
        congr 1
        apply Matrix.inv_eq_right_inv
        rw [← toRealMat_comp]
        convert toRealMat_id n
        refine LinearMap.ext fun v => ?_
        exact (symplecticEquiv (hsymp (knot j) ht0)).apply_symm_apply v
      rw [heq]
      exact symplectic_comp (symplectic_symm (hsymp (knot j) ht0)) (hsymp t ht_mem)
    have hsym := sympCayley_symm hrel_symp (by rwa [toRealMat_ofRealMat])
    rwa [toRealMat_ofRealMat] at hsym
  have hpiece_symp : ∀ j < N, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (knot j) (knot (j + 1)),
      CZ.symplectic (pieceH j s t) := by
    intro j hj s hs t ht
    obtain ⟨_, hf1, hsym1⟩ := hT_props j hj t ht
    obtain ⟨_, hf2, hsym2⟩ := hT_props j hj (knot (j + 1)) ⟨by
      simp only [knot]; exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hNposR.le,
      le_rfl⟩
    let X := (1 - s) • T j t + s • (stepFn ((N : ℝ) * t - j) • Tstep j)
    have hXsym : Xᵀ = X := by
      simp only [X, Matrix.transpose_add, Matrix.transpose_smul, hsym1, Tstep, hsym2]
    have hXfrob : frobSq X < 1 :=
      frobSq_convex_lt_one hs.1 hs.2 hf1
        (frobSq_smul_lt_one (stepFn_nonneg _) (stepFn_le_one _) hf2)
    have hXunit : IsUnit (1 + toRealMat (stdJ n) * X).det :=
      isUnit_one_add_J_mul_of_frobSq_lt_one hXfrob
    have hinv_symp := sympCayleyInv_symplectic hXsym hXunit
    have hcomp : pieceH j s t = (A (knot j)).comp (ofRealMat (sympCayleyInv X)) := by
      rw [← ofRealMat_toRealMat ((A (knot j)).comp (ofRealMat (sympCayleyInv X))),
        toRealMat_comp, toRealMat_ofRealMat]
    rw [hcomp]
    exact symplectic_comp (hsymp (knot j) (hknot_mem j hj.le)) hinv_symp
  have hpiece_left : ∀ j < N, ∀ s ∈ Set.Icc (0 : ℝ) 1, pieceH j s (knot j) = A (knot j) := by
    intro j hj s _
    have hrel : relMat j (knot j) = 1 :=
      Matrix.nonsing_inv_mul _ (symplectic_det_isUnit (hsymp (knot j) (hknot_mem j hj.le)))
    have hstep0 : stepFn ((N : ℝ) * knot j - j) = 0 := by
      apply stepFn_zero_of_le
      simp only [knot]
      rw [mul_div_cancel₀ _ hNposR.ne', sub_self]
      norm_num
    simp only [pieceH, T, hrel, sympCayley_one, smul_zero, hstep0, zero_smul, add_zero,
      sympCayleyInv_zero, Matrix.mul_one, ofRealMat_toRealMat]
  have hpiece_right : ∀ j < N, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      pieceH j s (knot (j + 1)) = A (knot (j + 1)) := by
    intro j hj s _
    have hstep1 : stepFn ((N : ℝ) * knot (j + 1) - j) = 1 := by
      apply stepFn_one_of_ge
      simp only [knot]
      rw [mul_div_cancel₀ _ hNposR.ne', Nat.cast_add, Nat.cast_one]
      linarith
    have hcomb : (1 - s) • T j (knot (j + 1)) + s • (stepFn ((N : ℝ) * knot (j + 1) - j) • Tstep j) =
        Tstep j := by
      rw [hstep1, one_smul]
      change (1 - s) • Tstep j + s • Tstep j = Tstep j
      rw [← add_smul]
      simp
    obtain ⟨hu, _, _⟩ := hT_props j hj (knot (j + 1)) ⟨by
      simp only [knot]; exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hNposR.le,
      le_rfl⟩
    simp only [pieceH, hcomb, Tstep, T, sympCayleyInv_sympCayley _ hu, relMat, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (symplectic_det_isUnit (hsymp (knot j) (hknot_mem j hj.le))),
      Matrix.one_mul, ofRealMat_toRealMat]
  have hpiece_s0 : ∀ j < N, ∀ t ∈ Set.Icc (knot j) (knot (j + 1)), pieceH j 0 t = A t := by
    intro j hj t ht
    obtain ⟨hu, _, _⟩ := hT_props j hj t ht
    simp only [pieceH, sub_zero, one_smul, zero_smul, add_zero, T, sympCayleyInv_sympCayley _ hu,
      relMat, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (symplectic_det_isUnit (hsymp (knot j) (hknot_mem j hj.le))),
      Matrix.one_mul, ofRealMat_toRealMat]
  -- Define the global smooth curve A₁ on all of ℝ and homotopy H on [0, 1] × [0, 1]
  let idxOf : ℝ → ℕ := fun t => min (N - 1) ⌊(N : ℝ) * t⌋₊
  let H : ℝ → ℝ → CZ.Mat n := fun s t =>
    if t ≤ 0 then A 0
    else if 1 ≤ t then A 1
    else pieceH (idxOf t) s t
  have hidx_eq : ∀ j < N, ∀ t ∈ Set.Ioo (knot j) (knot (j + 1)), idxOf t = j := by
    intro j hj t ht
    have hlo : (j : ℝ) < (N : ℝ) * t := by
      have := mul_lt_mul_of_pos_left ht.1 hNposR
      rwa [mul_div_cancel₀ _ hNposR.ne'] at this
    have hhi : (N : ℝ) * t < ((j + 1 : ℕ) : ℝ) := by
      have := mul_lt_mul_of_pos_left ht.2 hNposR
      rwa [mul_div_cancel₀ _ hNposR.ne'] at this
    have hfl : ⌊(N : ℝ) * t⌋₊ = j := by
      rw [Nat.floor_eq_iff (by linarith [hlo, Nat.cast_nonneg (α := ℝ) j] : 0 ≤ (N : ℝ) * t)]
      exact ⟨hlo.le, by simpa only [Nat.cast_add, Nat.cast_one] using hhi⟩
    simp only [idxOf, hfl]
    exact min_eq_right (Nat.le_sub_one_of_lt hj)
  have hH_on_piece : ∀ j < N, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (knot j) (knot (j + 1)),
      H s t = pieceH j s t := by
    intro j hj s hs t ht
    rcases eq_or_lt_of_le ht.1 with rfl | hgt
    · rw [hpiece_left j hj s hs]
      by_cases hj0 : j = 0
      · subst hj0; simp [H, knot]
      · have hpos : 0 < knot j := div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj0)) hNposR
        have hlt1 : knot j < 1 := (div_lt_one hNposR).mpr (by exact_mod_cast hj)
        have hfl : ⌊(N : ℝ) * knot j⌋₊ = j := by
          simp only [knot, mul_div_cancel₀ _ hNposR.ne', Nat.floor_natCast]
        have hidx : idxOf (knot j) = j := by
          simp only [idxOf, hfl]; exact min_eq_right (Nat.le_sub_one_of_lt hj)
        simp only [H, not_le.mpr hpos, ↓reduceIte, not_le.mpr hlt1, hidx, hpiece_left j hj s hs]
    · rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · rw [hpiece_right j hj s hs]
        by_cases hj1 : j + 1 = N
        · have hk1 : knot (j + 1) = 1 := by simp [knot, hj1, div_self hNposR.ne']
          simp [H, hk1]
        · have hj1_lt : j + 1 < N := lt_of_le_of_ne hj hj1
          have hpos : 0 < knot (j + 1) := div_pos (Nat.cast_pos.mpr (Nat.succ_pos j)) hNposR
          have hlt1 : knot (j + 1) < 1 := (div_lt_one hNposR).mpr (by exact_mod_cast hj1_lt)
          have hfl : ⌊(N : ℝ) * knot (j + 1)⌋₊ = j + 1 := by
            simp only [knot, mul_div_cancel₀ _ hNposR.ne', Nat.floor_natCast]
          have hidx : idxOf (knot (j + 1)) = j + 1 := by
            simp only [idxOf, hfl]; exact min_eq_right (Nat.le_sub_one_of_lt hj1_lt)
          simp only [H, not_le.mpr hpos, ↓reduceIte, not_le.mpr hlt1, hidx,
            hpiece_left (j + 1) hj1_lt s hs]
      · have hpos : 0 < t := lt_of_le_of_lt (hknot_mem j hj.le).1 hgt
        have hlt1 : t < 1 := lt_of_lt_of_le hlt (hknot_mem (j + 1) hj).2
        simp only [H, not_le.mpr hpos, ↓reduceIte, not_le.mpr hlt1, hidx_eq j hj t ⟨hgt, hlt⟩]
  -- Continuity of pieceH j on Icc 0 1 ×ˢ Icc (knot j) (knot (j+1))
  have hpiece_cont : ∀ j < N, ∀ v, ContinuousOn (fun p : ℝ × ℝ => pieceH j p.1 p.2 v)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (knot j) (knot (j + 1))) := by
    intro j hj
    rw [continuousOn_toRealMat_iff]
    have hTcont : ContinuousOn (fun p : ℝ × ℝ => T j p.2)
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (knot j) (knot (j + 1))) := by
      have hrel : ContinuousOn (fun p : ℝ × ℝ => relMat j p.2)
          (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (knot j) (knot (j + 1))) :=
        continuousOn_const.mul (hMcont.comp continuousOn_snd fun p hp =>
          ⟨(hknot_mem j hj.le).1.trans hp.2.1, hp.2.2.trans (hknot_mem (j + 1) hj).2⟩)
      have hinv : ContinuousOn (fun p : ℝ × ℝ => (relMat j p.2 + 1)⁻¹)
          (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (knot j) (knot (j + 1))) := fun p hp =>
        ContinuousAt.comp_continuousWithinAt (g := fun M : Matrix (Idx n) (Idx n) ℝ => M⁻¹)
          (continuousAt_matrix_inv (𝕜 := ℝ) _ (hT_props j hj p.2 hp.2).1)
          ((hrel.add continuousOn_const) p hp)
      exact (continuousOn_const.mul (hrel.sub continuousOn_const)).mul hinv
    have hXcont : ContinuousOn (fun p : ℝ × ℝ =>
        (1 - p.1) • T j p.2 + p.1 • (stepFn ((N : ℝ) * p.2 - j) • Tstep j))
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (knot j) (knot (j + 1))) := by
      have hstep_c : ContinuousOn (fun p : ℝ × ℝ => stepFn ((N : ℝ) * p.2 - j))
          (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (knot j) (knot (j + 1))) :=
        stepFn_contDiff.continuous.comp_continuousOn
          ((continuousOn_const.mul continuousOn_snd).sub continuousOn_const)
      exact ((continuousOn_const.sub continuousOn_fst).smul hTcont).add
        (continuousOn_fst.smul (hstep_c.smul continuousOn_const))
    have hinv_cont : ContinuousOn (fun p : ℝ × ℝ =>
        (1 + toRealMat (stdJ n) * ((1 - p.1) • T j p.2 + p.1 • (stepFn ((N : ℝ) * p.2 - j) • Tstep j)))⁻¹)
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (knot j) (knot (j + 1))) := by
      intro p hp
      have hXfrob : frobSq ((1 - p.1) • T j p.2 + p.1 • (stepFn ((N : ℝ) * p.2 - j) • Tstep j)) < 1 :=
        frobSq_convex_lt_one hp.1.1 hp.1.2 (hT_props j hj p.2 hp.2).2.1
          (frobSq_smul_lt_one (stepFn_nonneg _) (stepFn_le_one _)
            (hT_props j hj (knot (j + 1)) ⟨by
              simp only [knot]; exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hNposR.le,
              le_rfl⟩).2.1)
      exact ContinuousAt.comp_continuousWithinAt (g := fun M : Matrix (Idx n) (Idx n) ℝ => M⁻¹)
        (continuousAt_matrix_inv (𝕜 := ℝ) _ (isUnit_one_add_J_mul_of_frobSq_lt_one hXfrob))
        ((continuousOn_const.add (continuousOn_const.mul hXcont)) p hp)
    have hres : ContinuousOn (fun p : ℝ × ℝ => toRealMat (A (knot j)) *
        sympCayleyInv ((1 - p.1) • T j p.2 + p.1 • (stepFn ((N : ℝ) * p.2 - j) • Tstep j)))
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (knot j) (knot (j + 1))) :=
      continuousOn_const.mul (hinv_cont.mul (continuousOn_const.sub (continuousOn_const.mul hXcont)))
    refine hres.congr fun p _ => ?_
    simp [pieceH, toRealMat_ofRealMat]
  -- Glue continuity across pieces by induction on k ≤ N
  have hH_cont : ∀ v, ContinuousOn (fun p : ℝ × ℝ => H p.1 p.2 v) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
    intro v
    suffices hstep : ∀ k ≤ N, ContinuousOn (fun p : ℝ × ℝ => H p.1 p.2 v)
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (knot k)) by
      have h := hstep N le_rfl
      simpa only [knot, div_self hNposR.ne'] using h
    intro k
    induction k with
    | zero =>
      intro _
      have hconst : ContinuousOn (fun _ : ℝ × ℝ => A 0 v)
          (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (knot 0)) := continuousOn_const
      refine hconst.congr fun p hp => ?_
      have ht0 : p.2 = 0 := le_antisymm (by simpa [knot] using hp.2.2) hp.2.1
      simp [H, ht0]
    | succ k ih =>
      intro hkN
      have hunion : Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (knot (k + 1)) =
          (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (knot k)) ∪
            (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (knot k) (knot (k + 1))) := by
        rw [← Set.prod_union, Set.Icc_union_Icc_eq_Icc (hknot_mem k (Nat.le_of_succ_le hkN)).1]
        simp only [knot]; exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hNposR.le
      rw [hunion]
      have hR : ContinuousOn (fun p : ℝ × ℝ => H p.1 p.2 v)
          (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (knot k) (knot (k + 1))) :=
        (hpiece_cont k hkN v).congr fun p hp =>
          congrFun (congrArg DFunLike.coe (hH_on_piece k hkN p.1 hp.1 p.2 hp.2)) v
      exact continuousOn_union_of_isClosed (ih (Nat.le_of_succ_le hkN)) hR
        (isClosed_Icc.prod isClosed_Icc) (isClosed_Icc.prod isClosed_Icc)
  -- Check `ContDiff ℝ 1` of `H 1` on all of `ℝ`
  have hH1_smooth : ∀ v, ContDiff ℝ 1 (fun t => H 1 t v) := by
    rw [contDiff_toRealMat_entries_iff]
    intro α β
    rw [contDiff_iff_contDiffAt]
    intro t₀
    -- Case 1: t₀ < 1 / (4 * N) -> locally constant A 0
    by_cases hlt0 : t₀ < 1 / (4 * N)
    · have hev : (fun t => toRealMat (H 1 t) α β) =ᶠ[𝓝 t₀] fun _ => toRealMat (A 0) α β := by
        refine Filter.eventually_of_mem (Iio_mem_nhds hlt0) fun t ht => ?_
        by_cases ht0 : t ≤ 0
        · simp [H, ht0]
        · have ht_pos : 0 < t := lt_of_not_ge ht0
          have ht_le : t ≤ knot 1 := by
            simp only [knot, Nat.cast_one]
            have : 1 / (4 * (N : ℝ)) ≤ 1 / (N : ℝ) := by
              apply one_div_le_one_div_of_le hNposR; linarith
            linarith [Set.mem_Iio.mp ht]
          dsimp only
          rw [hH_on_piece 0 hNpos 1 (Set.right_mem_Icc.mpr zero_le_one) t ⟨by simp [knot, ht_pos.le], ht_le⟩,
            hpiece_eq]
          have hs0 : stepFn ((N : ℝ) * t - (0 : ℕ)) = 0 := by
            apply stepFn_zero_of_le
            simp only [Nat.cast_zero, sub_zero]
            have hmul := mul_lt_mul_of_pos_left ht hNposR
            have heq : (N : ℝ) * (1 / (4 * (N : ℝ))) = 1 / 4 := by field_simp [hNposR.ne']; ring
            linarith
          simp only [Nat.cast_zero, sub_zero] at hs0
          simp [pieceSmooth, knot, hs0, sympCayleyInv_zero, ofRealMat_toRealMat]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    -- Case 2: 1 - 1 / (4 * N) < t₀ -> locally constant A 1
    by_cases hgt1 : 1 - 1 / (4 * N) < t₀
    · have hev : (fun t => toRealMat (H 1 t) α β) =ᶠ[𝓝 t₀] fun _ => toRealMat (A 1) α β := by
        refine Filter.eventually_of_mem (Ioi_mem_nhds hgt1) fun t ht => ?_
        by_cases ht1 : 1 ≤ t
        · have hnot0 : ¬ t ≤ 0 := by linarith
          simp [H, hnot0, ht1]
        · have ht_le1 : t ≤ 1 := le_of_not_ge ht1
          have ht_ge : knot (N - 1) ≤ t := by
            have h1 : knot (N - 1) = 1 - 1 / (N : ℝ) := by
              simp only [knot, Nat.cast_sub (Nat.succ_le_of_lt hNpos), Nat.cast_one]
              field_simp [hNposR.ne']
            have h2 : 1 / (4 * (N : ℝ)) ≤ 1 / (N : ℝ) := by
              apply one_div_le_one_div_of_le hNposR; linarith
            linarith [Set.mem_Ioi.mp ht]
          have hNsub : N - 1 < N := Nat.sub_lt hNpos zero_lt_one
          have hkN : knot (N - 1 + 1) = 1 := by
            rw [Nat.sub_add_cancel (Nat.succ_le_of_lt hNpos)]
            simp [knot, div_self hNposR.ne']
          dsimp only
          rw [hH_on_piece (N - 1) hNsub 1 (Set.right_mem_Icc.mpr zero_le_one) t ⟨ht_ge, hkN ▸ ht_le1⟩,
            hpiece_eq]
          have hs1 : stepFn ((N : ℝ) * t - ((N - 1 : ℕ) : ℝ)) = 1 := by
            apply stepFn_one_of_ge
            rw [Nat.cast_sub (Nat.succ_le_of_lt hNpos), Nat.cast_one]
            have hmul := mul_lt_mul_of_pos_left ht hNposR
            have heq : (N : ℝ) * (1 - 1 / (4 * (N : ℝ))) = (N : ℝ) - 1 / 4 := by
              field_simp [hNposR.ne']; ring
            linarith
          obtain ⟨hu, _, _⟩ := hT_props (N - 1) hNsub (knot (N - 1 + 1)) ⟨by
            simp only [knot]; exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ _) hNposR.le,
            le_rfl⟩
          simp only [pieceSmooth, hs1, one_smul, Tstep, T]
          rw [sympCayleyInv_sympCayley _ hu]
          simp only [relMat, ← Matrix.mul_assoc,
            Matrix.mul_nonsing_inv _ (symplectic_det_isUnit (hsymp (knot (N - 1)) (hknot_mem _ hNsub.le))),
            Matrix.one_mul, ofRealMat_toRealMat, hkN]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    -- Case 3: t₀ ∈ [1/(4N), 1 - 1/(4N)] ⊂ (0, 1)
    have ht0_pos : 0 < t₀ := by
      have : 0 < 1 / (4 * (N : ℝ)) := by positivity
      linarith
    have ht0_lt1 : t₀ < 1 := by
      have : 0 < 1 / (4 * (N : ℝ)) := by positivity
      linarith
    let j := ⌊(N : ℝ) * t₀⌋₊
    have hj_lt : j < N := by
      rw [Nat.floor_lt (by positivity : 0 ≤ (N : ℝ) * t₀)]
      nlinarith
    have hlo : knot j ≤ t₀ := by
      simp only [knot]
      rw [div_le_iff₀ hNposR, mul_comm]
      exact Nat.floor_le (by positivity)
    have hhi : t₀ < knot (j + 1) := by
      simp only [knot]
      rw [lt_div_iff₀ hNposR, mul_comm]
      simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ((N : ℝ) * t₀)
    by_cases hknot_eq : t₀ = knot j
    · -- t₀ is an interior knot j/N (with 1 ≤ j < N), locally constant equal to A (knot j)
      have hj_pos : 0 < j := by
        by_contra h0
        have hj0 : j = 0 := Nat.eq_zero_of_not_pos h0
        rw [hj0] at hknot_eq
        simp only [knot, Nat.cast_zero, zero_div] at hknot_eq
        linarith
      have hsub_lt : j - 1 < N := lt_trans (Nat.sub_lt hj_pos zero_lt_one) hj_lt
      have hev : (fun t => toRealMat (H 1 t) α β) =ᶠ[𝓝 t₀] fun _ => toRealMat (A (knot j)) α β := by
        have hnhds : Set.Ioo (knot j - 1 / (4 * (N : ℝ))) (knot j + 1 / (4 * (N : ℝ))) ∈ 𝓝 t₀ := by
          rw [hknot_eq]
          exact Ioo_mem_nhds (by linarith [show (0 : ℝ) < 1 / (4 * N) by positivity])
            (by linarith [show (0 : ℝ) < 1 / (4 * N) by positivity])
        refine Filter.eventually_of_mem hnhds fun t ht => ?_
        by_cases htj : knot j ≤ t
        · have ht_le : t ≤ knot (j + 1) := by
            have hstep : knot (j + 1) - knot j = 1 / (N : ℝ) := by
              simp only [knot, Nat.cast_add, Nat.cast_one]; ring
            have hq : 1 / (4 * (N : ℝ)) ≤ 1 / (N : ℝ) := by
              apply one_div_le_one_div_of_le hNposR; linarith
            linarith [ht.2, hstep, hq]
          dsimp only
          rw [hH_on_piece j hj_lt 1 (Set.right_mem_Icc.mpr zero_le_one) t ⟨htj, ht_le⟩, hpiece_eq]
          have hs0 : stepFn ((N : ℝ) * t - j) = 0 := by
            apply stepFn_zero_of_le
            have hmul := mul_lt_mul_of_pos_left ht.2 hNposR
            have heq : (N : ℝ) * (knot j + 1 / (4 * (N : ℝ))) = (j : ℝ) + 1 / 4 := by
              simp only [knot]; field_simp [hNposR.ne']; ring
            linarith
          simp [pieceSmooth, hs0, sympCayleyInv_zero, ofRealMat_toRealMat]
        · have ht_le : t ≤ knot (j - 1 + 1) := by
            rw [Nat.sub_add_cancel (Nat.succ_le_of_lt hj_pos)]; linarith
          have ht_ge : knot (j - 1) ≤ t := by
            have hstep : knot j - knot (j - 1) = 1 / (N : ℝ) := by
              simp only [knot, Nat.cast_sub (Nat.succ_le_of_lt hj_pos), Nat.cast_one]
              field_simp [hNposR.ne']
            have hq : 1 / (4 * (N : ℝ)) ≤ 1 / (N : ℝ) := by
              apply one_div_le_one_div_of_le hNposR; linarith
            linarith [ht.1, hstep, hq]
          dsimp only
          rw [hH_on_piece (j - 1) hsub_lt 1 (Set.right_mem_Icc.mpr zero_le_one) t ⟨ht_ge, ht_le⟩,
            hpiece_eq]
          have hs1 : stepFn ((N : ℝ) * t - ((j - 1 : ℕ) : ℝ)) = 1 := by
            apply stepFn_one_of_ge
            rw [Nat.cast_sub (Nat.succ_le_of_lt hj_pos), Nat.cast_one]
            have hmul := mul_lt_mul_of_pos_left ht.1 hNposR
            have heq : (N : ℝ) * (knot j - 1 / (4 * (N : ℝ))) = (j : ℝ) - 1 / 4 := by
              simp only [knot]; field_simp [hNposR.ne']; ring
            linarith
          obtain ⟨hu, _, _⟩ := hT_props (j - 1) hsub_lt (knot (j - 1 + 1)) ⟨by
            simp only [knot]; exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ _) hNposR.le,
            le_rfl⟩
          simp only [pieceSmooth, hs1, one_smul, Tstep, T]
          rw [sympCayleyInv_sympCayley _ hu]
          simp only [relMat, ← Matrix.mul_assoc,
            Matrix.mul_nonsing_inv _ (symplectic_det_isUnit (hsymp (knot (j - 1)) (hknot_mem _ hsub_lt.le))),
            Matrix.one_mul, ofRealMat_toRealMat, Nat.sub_add_cancel (Nat.succ_le_of_lt hj_pos)]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · -- t₀ ∈ (knot j, knot (j+1)), equals pieceSmooth j on this open interval!
      have ht0_gt : knot j < t₀ := lt_of_le_of_ne hlo (Ne.symm hknot_eq)
      have hev : (fun t => toRealMat (H 1 t) α β) =ᶠ[𝓝 t₀]
          fun t => toRealMat (pieceSmooth j t) α β := by
        refine Filter.eventually_of_mem (Ioo_mem_nhds ht0_gt hhi) fun t ht => ?_
        dsimp only
        rw [hH_on_piece j hj_lt 1 (Set.right_mem_Icc.mpr zero_le_one) t ⟨ht.1.le, ht.2.le⟩, hpiece_eq]
      refine ContDiffAt.congr_of_eventuallyEq ?_ hev
      -- Smoothness of pieceSmooth j at t₀
      let X : ℝ → Matrix (Idx n) (Idx n) ℝ := fun t => stepFn ((N : ℝ) * t - j) • Tstep j
      have hX_cd : ∀ i k, ContDiffAt ℝ 1 (fun t => X t i k) t₀ := by
        intro i k
        have hs_cd : ContDiffAt ℝ 1 (fun t => stepFn ((N : ℝ) * t - j)) t₀ :=
          ((stepFn_contDiff.of_le (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))).comp
            ((contDiff_const.mul contDiff_id).sub contDiff_const)).contDiffAt
        exact hs_cd.mul contDiffAt_const
      have hJ_add_cd : ∀ i k, ContDiffAt ℝ 1 (fun t => (1 + toRealMat (stdJ n) * X t) i k) t₀ := by
        intro i k
        simp only [Matrix.add_apply, Matrix.mul_apply]
        exact contDiffAt_const.add (ContDiffAt.sum fun γ _ => contDiffAt_const.mul (hX_cd γ k))
      have hJ_sub_cd : ∀ i k, ContDiffAt ℝ 1 (fun t => (1 - toRealMat (stdJ n) * X t) i k) t₀ := by
        intro i k
        simp only [Matrix.sub_apply, Matrix.mul_apply]
        exact contDiffAt_const.sub (ContDiffAt.sum fun γ _ => contDiffAt_const.mul (hX_cd γ k))
      have hXfrob : frobSq (X t₀) < 1 :=
        frobSq_smul_lt_one (stepFn_nonneg _) (stepFn_le_one _)
          (hT_props j hj_lt (knot (j + 1)) ⟨by
            simp only [knot]; exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hNposR.le,
            le_rfl⟩).2.1
      have hinv_cd : ∀ i k, ContDiffAt ℝ 1 (fun t => (1 + toRealMat (stdJ n) * X t)⁻¹ i k) t₀ :=
        fun i k => contDiffAt_matrix_inv_real hJ_add_cd (isUnit_one_add_J_mul_of_frobSq_lt_one hXfrob) i k
      have hcay_cd : ∀ i k, ContDiffAt ℝ 1 (fun t => sympCayleyInv (X t) i k) t₀ := by
        intro i k
        simp only [sympCayleyInv, Matrix.mul_apply]
        exact ContDiffAt.sum fun γ _ => (hinv_cd i γ).mul (hJ_sub_cd γ k)
      have hmul_cd : ContDiffAt ℝ 1 (fun t => (toRealMat (A (knot j)) * sympCayleyInv (X t)) α β) t₀ := by
        simp only [Matrix.mul_apply]
        exact ContDiffAt.sum fun γ _ => contDiffAt_const.mul (hcay_cd γ β)
      simpa only [pieceSmooth, toRealMat_ofRealMat] using hmul_cd
  refine ⟨H, hH_cont, ?_, ?_, ?_, hH1_smooth, ?_, ?_⟩
  · intro s hs t ht
    by_cases ht1 : t = 1
    · subst ht1
      have hnot0 : ¬ (1 : ℝ) ≤ 0 := by norm_num
      simp only [H, hnot0, ↓reduceIte, le_rfl]
      exact hsymp 1 (Set.right_mem_Icc.mpr zero_le_one)
    · have ht_lt1 : t < 1 := lt_of_le_of_ne ht.2 ht1
      let j := ⌊(N : ℝ) * t⌋₊
      have hj_lt : j < N := by
        rw [Nat.floor_lt (mul_nonneg hNposR.le ht.1)]
        nlinarith
      have hlo : knot j ≤ t := by
        simp only [knot]; rw [div_le_iff₀ hNposR, mul_comm]; exact Nat.floor_le (mul_nonneg hNposR.le ht.1)
      have hhi : t ≤ knot (j + 1) := by
        simp only [knot]; rw [le_div_iff₀ hNposR, mul_comm]
        exact le_of_lt (by simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ((N : ℝ) * t))
      rw [hH_on_piece j hj_lt s hs t ⟨hlo, hhi⟩]
      exact hpiece_symp j hj_lt s hs t ⟨hlo, hhi⟩
  · intro s _
    exact ⟨by simp [H], by simp [H]⟩
  · intro t ht
    by_cases ht1 : t = 1
    · subst ht1; simp [H]
    · have ht_lt1 : t < 1 := lt_of_le_of_ne ht.2 ht1
      let j := ⌊(N : ℝ) * t⌋₊
      have hj_lt : j < N := by
        rw [Nat.floor_lt (mul_nonneg hNposR.le ht.1)]
        nlinarith
      have hlo : knot j ≤ t := by
        simp only [knot]; rw [div_le_iff₀ hNposR, mul_comm]; exact Nat.floor_le (mul_nonneg hNposR.le ht.1)
      have hhi : t ≤ knot (j + 1) := by
        simp only [knot]; rw [le_div_iff₀ hNposR, mul_comm]
        exact le_of_lt (by simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ((N : ℝ) * t))
      rw [hH_on_piece j hj_lt 0 (Set.left_mem_Icc.mpr zero_le_one) t ⟨hlo, hhi⟩]
      exact hpiece_s0 j hj_lt t ⟨hlo, hhi⟩
  · intro t ht; simp [H, ht]
  · intro t ht
    have hnot0 : ¬ t ≤ 0 := by linarith
    simp [H, hnot0, ht]

/-! ### Crossing isolation for definite crossings -/

theorem crossing_isolated_of_definite {n : ℕ} {γ : ℝ → CZ.Mat n}
    (hγ : ∀ v, ContDiff ℝ 1 (fun t => γ t v))
    (hsymp : ∀ t ∈ Set.Icc (0 : ℝ) 1, CZ.symplectic (γ t))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1)
    (hdef : ∀ v : CZ.V n, v ≠ 0 → γ t₀ v = v → CZ.std v (deriv (fun s => γ s v) t₀) ≠ 0) :
    ∃ ε > (0 : ℝ), ∀ t ∈ Set.Icc (0 : ℝ) 1, t ≠ t₀ → |t - t₀| < ε → ¬ CZ.crossing γ t := by
  by_contra hno
  push_neg at hno
  have hseq : ∀ k : ℕ, ∃ t ∈ Set.Icc (0 : ℝ) 1, t ≠ t₀ ∧ |t - t₀| < 1 / (k + 1 : ℝ) ∧ CZ.crossing γ t :=
    fun k => hno (1 / (k + 1 : ℝ)) (by positivity)
  choose t ht_mem ht_ne ht_close ht_cross using hseq
  have hv_ex : ∀ k : ℕ, ∃ v : CZ.V n, l2NormSq v = 1 ∧ γ (t k) v = v := by
    intro k
    obtain ⟨w, hw0, hγw⟩ := ht_cross k
    have hpos := l2NormSq_pos hw0
    let c := (Real.sqrt (l2NormSq w))⁻¹
    refine ⟨c • w, ?_, ?_⟩
    · unfold l2NormSq
      have hsc : ∀ i : Fin n, Complex.normSq ((c • w) i) = c ^ 2 * Complex.normSq (w i) := by
        intro i
        simp only [Pi.smul_apply, Complex.real_smul, map_mul, Complex.normSq_ofReal]
        ring
      simp_rw [hsc, ← Finset.mul_sum]
      change c ^ 2 * l2NormSq w = 1
      have hsq : c ^ 2 = (l2NormSq w)⁻¹ := by
        simp only [c, inv_pow, Real.sq_sqrt hpos.le]
      rw [hsq, inv_mul_cancel₀ hpos.ne']
    · rw [map_smul, hγw]
  choose v hv_norm hv_fix using hv_ex
  -- Unit sphere in `CZ.V n` (bounded closed in finite dim) is compact
  have hS_comp : IsCompact {w : CZ.V n | l2NormSq w = 1} := by
    have hcl : IsClosed {w : CZ.V n | l2NormSq w = 1} := by
      have hc : Continuous (l2NormSq (n := n)) := by
        unfold l2NormSq
        refine continuous_finset_sum _ fun i _ => ?_
        exact Complex.continuous_normSq.comp (continuous_apply i)
      exact isClosed_singleton.preimage hc
    have hbdd : Bornology.IsBounded {w : CZ.V n | l2NormSq w = 1} := by
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨1, fun w hw => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      have hle : Complex.normSq (w i) ≤ 1 := by
        rw [← hw]
        exact Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (w j)) (Finset.mem_univ i)
      rw [Complex.normSq_eq_norm_sq] at hle
      nlinarith [norm_nonneg (w i)]
    exact Metric.isCompact_of_isClosed_isBounded hcl hbdd
  obtain ⟨v₀, hv₀_mem, φ, hφ_mono, hv_tend⟩ := hS_comp.tendsto_subseq hv_norm
  have ht_tend : Tendsto (fun k => t (φ k)) atTop (𝓝 t₀) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
    refine ⟨K, fun k hk => ?_⟩
    rw [Real.dist_eq]
    have hlt := ht_close (φ k)
    have hle : (K : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast hk.trans (hφ_mono.id_le k)
    have h1 : 1 / ((φ k : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have := (div_lt_iff₀ hε).mp hK
      nlinarith
    exact lt_trans hlt h1
  -- Continuity of (s, w) ↦ γ s w gives γ t₀ v₀ = v₀
  have hγ_cont : Continuous (fun p : ℝ × CZ.V n => γ p.1 p.2) := by
    have hM : Continuous (fun s => toRealMat (γ s)) := by
      rw [continuous_pi_iff]; intro α; rw [continuous_pi_iff]; intro β
      exact ((contDiff_toRealMat_entries_iff.mp hγ) α β).continuous
    have hmv : Continuous (fun p : ℝ × CZ.V n => (toRealMat (γ p.1)).mulVec (toRealVec n p.2)) := by
      rw [continuous_pi_iff]; intro α
      simp only [Matrix.mulVec, dotProduct]
      refine continuous_finset_sum _ fun β _ => ?_
      exact (((continuous_apply β).comp (continuous_apply (π := fun _ : Idx n => Idx n → ℝ) α)).comp
        (hM.comp continuous_fst)).mul
        (((continuous_apply β).comp (continuous_toRealVec n)).comp continuous_snd)
    have hc := (continuous_ofRealVec n).comp hmv
    refine hc.congr fun p => ?_
    simp only [Function.comp_apply, toRealMat_mulVec, LinearEquiv.symm_apply_apply]
  have hv₀_fix : γ t₀ v₀ = v₀ := by
    have h1 : Tendsto (fun k => γ (t (φ k)) (v (φ k))) atTop (𝓝 (γ t₀ v₀)) :=
      hγ_cont.continuousAt.tendsto.comp (ht_tend.prod_mk_nhds hv_tend)
    have h2 : (fun k => γ (t (φ k)) (v (φ k))) = fun k => v (φ k) := funext fun k => hv_fix (φ k)
    rw [h2] at h1
    exact tendsto_nhds_unique h1 hv_tend
  have hv₀_ne : v₀ ≠ 0 := by
    intro h0; rw [h0] at hv₀_mem; simp [l2NormSq] at hv₀_mem
  -- Compute limit of `0 = std v₀ ((γ (t (φ k)) - γ t₀) (v (φ k)) / (t (φ k) - t₀))`
  have hzero : ∀ k, CZ.std v₀ (((t (φ k) - t₀)⁻¹) • (γ (t (φ k)) (v (φ k)) - γ t₀ (v (φ k)))) = 0 := by
    intro k
    rw [std_smul_right, std_sub_right, hv_fix (φ k)]
    have hsym : CZ.std v₀ (γ t₀ (v (φ k))) = CZ.std v₀ (v (φ k)) := by
      conv_lhs => rw [← hv₀_fix]
      exact hsymp t₀ ht₀ v₀ (v (φ k))
    rw [hsym, sub_self, mul_zero]
  -- Using coordinate expansion, `((t (φ k) - t₀)⁻¹) • (γ (t (φ k)) (v (φ k)) - γ t₀ (v (φ k))) → deriv (fun s => γ s v₀) t₀`
  have hlim_vec : Tendsto (fun k => ((t (φ k) - t₀)⁻¹) • (γ (t (φ k)) (v (φ k)) - γ t₀ (v (φ k))))
      atTop (𝓝 (deriv (fun s => γ s v₀) t₀)) := by
    have hslope : ∀ α : Idx n,
        Tendsto (fun k => ((t (φ k) - t₀)⁻¹) • (γ (t (φ k)) (stdBasisVec n α) - γ t₀ (stdBasisVec n α)))
          atTop (𝓝 (deriv (fun s => γ s (stdBasisVec n α)) t₀)) := by
      intro α
      have hd := ((hγ (stdBasisVec n α)).differentiable le_rfl t₀).hasDerivAt
      rw [hasDerivAt_iff_tendsto_slope] at hd
      have hne : ∀ k, t (φ k) ∈ ({t₀}ᶜ : Set ℝ) := fun k => ht_ne (φ k)
      have ht_within : Tendsto (fun k => t (φ k)) atTop (𝓝[≠] t₀) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_tend (Eventually.of_forall hne)
      simpa only [slope_def_module] using hd.comp ht_within
    have hderiv_lin : deriv (fun s => γ s v₀) t₀ =
        ∑ α : Idx n, (toRealVec n v₀ α) • deriv (fun s => γ s (stdBasisVec n α)) t₀ := by
      have h1 : (fun s => γ s v₀) =
          fun s => ∑ α : Idx n, (toRealVec n v₀ α) • γ s (stdBasisVec n α) := by
        funext s
        calc γ s v₀
            = γ s (∑ α : Idx n, (toRealVec n v₀ α) • stdBasisVec n α) := by
              rw [sum_toRealVec_stdBasisVec v₀]
          _ = ∑ α : Idx n, γ s ((toRealVec n v₀ α) • stdBasisVec n α) := map_sum (γ s) _ _
          _ = ∑ α : Idx n, (toRealVec n v₀ α) • γ s (stdBasisVec n α) :=
              Finset.sum_congr rfl fun α _ => map_smul _ _ _
      rw [h1]
      have hd : ∀ s : Finset (Idx n),
          HasDerivAt (fun r => ∑ α ∈ s, (toRealVec n v₀ α) • γ r (stdBasisVec n α))
            (∑ α ∈ s, (toRealVec n v₀ α) • deriv (fun r => γ r (stdBasisVec n α)) t₀) t₀ := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp only [Finset.sum_empty]; exact hasDerivAt_const t₀ 0
        | @insert a s ha ih =>
          simp only [Finset.sum_insert ha]
          exact ((((hγ (stdBasisVec n a)).differentiable le_rfl t₀).hasDerivAt).const_smul
            (toRealVec n v₀ a)).add ih
      exact (hd Finset.univ).deriv
    have hdecomp : ∀ k, ((t (φ k) - t₀)⁻¹) • (γ (t (φ k)) (v (φ k)) - γ t₀ (v (φ k))) =
        ∑ α : Idx n, (toRealVec n (v (φ k)) α) •
          (((t (φ k) - t₀)⁻¹) • (γ (t (φ k)) (stdBasisVec n α) - γ t₀ (stdBasisVec n α))) := by
      intro k
      conv_lhs => rw [← sum_toRealVec_stdBasisVec (v (φ k)), map_sum, map_sum,
        ← Finset.sum_sub_distrib, Finset.smul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [map_smul, map_smul, ← smul_sub, smul_comm]
    simp_rw [hdecomp]
    rw [hderiv_lin]
    refine tendsto_finset_sum _ fun α _ => ?_
    have hcoord : Tendsto (fun k => toRealVec n (v (φ k)) α) atTop (𝓝 (toRealVec n v₀ α)) :=
      (((continuous_apply α).comp (continuous_toRealVec n)).continuousAt.tendsto).comp hv_tend
    exact hcoord.smul (hslope α)
  have hstd_cont : Continuous (fun w : CZ.V n => CZ.std v₀ w) := by
    unfold CZ.std
    refine continuous_finset_sum _ fun i _ => ?_
    exact (continuous_const.mul (Complex.continuous_im.comp (continuous_apply i))).sub
      (continuous_const.mul (Complex.continuous_re.comp (continuous_apply i)))
  have hlim_std : Tendsto (fun k => CZ.std v₀ (((t (φ k) - t₀)⁻¹) • (γ (t (φ k)) (v (φ k)) - γ t₀ (v (φ k)))))
      atTop (𝓝 (CZ.std v₀ (deriv (fun s => γ s v₀) t₀))) :=
    hstd_cont.continuousAt.tendsto.comp hlim_vec
  simp_rw [hzero] at hlim_std
  exact hdef v₀ hv₀_ne hv₀_fix (tendsto_nhds_unique hlim_std tendsto_const_nhds)

theorem finite_crossings_of_definite {n : ℕ} {γ : ℝ → CZ.Mat n}
    (hγ_cd : ∀ v, ContDiff ℝ 1 (fun t => γ t v))
    (hγ_symp : ∀ t ∈ Set.Icc (0 : ℝ) 1, CZ.symplectic (γ t))
    (hdef_all : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v : CZ.V n, v ≠ 0 → γ t v = v →
      CZ.std v (deriv (fun s => γ s v) t) ≠ 0) :
    ({t ∈ Set.Ioo (0 : ℝ) 1 | CZ.crossing γ t}).Finite := by
  have hK_closed : IsClosed {t ∈ Set.Icc (0 : ℝ) 1 | CZ.crossing γ t} := by
    have heq : {t ∈ Set.Icc (0 : ℝ) 1 | CZ.crossing γ t} =
        Set.Icc (0 : ℝ) 1 ∩ {t : ℝ | (toRealMat (γ t) - 1).det = 0} := by
      ext t
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
      refine and_congr_right fun _ => ?_
      rw [← Matrix.exists_mulVec_eq_zero_iff]
      constructor
      · rintro ⟨v, hv0, hγv⟩
        refine ⟨toRealVec n v, fun h0 => hv0 ((toRealVec n).injective (h0.trans (map_zero _).symm)), ?_⟩
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, toRealMat_mulVec, hγv, sub_self]
      · rintro ⟨r, hr0, hMr⟩
        refine ⟨(toRealVec n).symm r, fun h0 => hr0 (by
          have := congrArg (toRealVec n) h0; rwa [LinearEquiv.apply_symm_apply, map_zero] at this), ?_⟩
        apply (toRealVec n).injective
        rw [← toRealMat_mulVec, LinearEquiv.apply_symm_apply]
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hMr
        exact hMr
    rw [heq]
    refine isClosed_Icc.inter (isClosed_singleton.preimage (continuous_matrix_det.comp ?_))
    refine Continuous.sub ?_ continuous_const
    rw [continuous_pi_iff]; intro α; rw [continuous_pi_iff]; intro β
    exact ((contDiff_toRealMat_entries_iff.mp hγ_cd) α β).continuous
  have hK_comp : IsCompact {t ∈ Set.Icc (0 : ℝ) 1 | CZ.crossing γ t} :=
    isCompact_Icc.of_isClosed_subset hK_closed fun _ ht => ht.1
  have hK_finite : ({t ∈ Set.Icc (0 : ℝ) 1 | CZ.crossing γ t}).Finite := by
    have hcov : ∀ t ∈ {t ∈ Set.Icc (0 : ℝ) 1 | CZ.crossing γ t},
        ∃ U : Set ℝ, IsOpen U ∧ t ∈ U ∧ U ∩ {s ∈ Set.Icc (0 : ℝ) 1 | CZ.crossing γ s} = {t} := by
      intro t ht
      obtain ⟨ε, hεpos, hε⟩ := crossing_isolated_of_definite hγ_cd hγ_symp ht.1 (hdef_all t ht.1)
      refine ⟨Metric.ball t ε, Metric.isOpen_ball, Metric.mem_ball_self hεpos, ?_⟩
      ext s
      simp only [Set.mem_inter_iff, Metric.mem_ball, Real.dist_eq, Set.mem_setOf_eq,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨hs_ball, hs_mem, hs_cross⟩
        by_contra hne
        exact hε s hs_mem hne hs_ball hs_cross
      · rintro rfl
        exact ⟨by simpa using hεpos, ht⟩
    choose U hUopen htU hUinter using
      fun t : {t ∈ Set.Icc (0 : ℝ) 1 | CZ.crossing γ t} => hcov t.val t.property
    obtain ⟨F, hF⟩ := hK_comp.elim_finite_subcover (fun t => U t) hUopen fun t ht =>
      Set.mem_iUnion.mpr ⟨⟨t, ht⟩, htU ⟨t, ht⟩⟩
    have hsub : {t ∈ Set.Icc (0 : ℝ) 1 | CZ.crossing γ t} ⊆ (F.image Subtype.val : Set ℝ) := by
      intro t ht
      obtain ⟨x, hxF, htx⟩ := Set.mem_iUnion₂.mp (hF ht)
      have hmem : t ∈ U x ∩ {s ∈ Set.Icc (0 : ℝ) 1 | CZ.crossing γ s} := ⟨htx, ht⟩
      rw [hUinter x, Set.mem_singleton_iff] at hmem
      subst hmem
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem Subtype.val hxF)
    exact (F.image Subtype.val).finite_toSet.subset hsub
  exact hK_finite.subset fun t ht => ⟨⟨ht.1.1.le, ht.1.2.le⟩, ht.2⟩

/-! ### Step 3: Phase twist producing a `C¹` regular path -/

theorem exists_phaseTwist_fn (m : ℕ) (hm_pos : (0 : ℝ) < m) (η : ℝ) (hη_pos : 0 < η) :
    ∃ (δ a : ℝ) (g ψ : ℝ → ℝ),
      0 < δ ∧ δ < 1 / 4 ∧ 0 < a ∧
      ContDiff ℝ 1 ψ ∧ (∀ t, HasDerivAt ψ (g t) t) ∧
      ψ 0 = 0 ∧ ψ 1 = 0 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), g t = 4 * Real.pi * (m : ℝ)) ∧
      (∀ t ∈ Set.Icc (1 / 2 : ℝ) (1 / 2 + δ), |ψ t - 2 * Real.pi * (m : ℝ)| < η) ∧
      (∀ t ∈ Set.Icc (1 / 2 + δ : ℝ) 1, g t = -a) := by
  let δ : ℝ := min (1 / 8) (η / (24 * Real.pi * m))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hη_pos (by positivity))
  have hδ_lt : δ < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδ_η : 16 * Real.pi * (m : ℝ) * δ < η := by
    have hle : δ ≤ η / (24 * Real.pi * m) := min_le_right _ _
    have hpos24 : 0 < 24 * Real.pi * (m : ℝ) := by positivity
    have h1 : 24 * Real.pi * (m : ℝ) * δ ≤ η := by
      have := mul_le_mul_of_nonneg_left hle hpos24.le
      rwa [mul_div_cancel₀ _ hpos24.ne'] at this
    nlinarith [Real.pi_pos]
  let I_step : ℝ := ∫ u in (0 : ℝ)..1, stepFn u
  have hI_nn : 0 ≤ I_step :=
    intervalIntegral.integral_nonneg zero_le_one fun u _ => stepFn_nonneg u
  have hI_le1 : I_step ≤ 1 := by
    have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
      (stepFn_contDiff.continuous.intervalIntegrable 0 1)
      (continuous_const.intervalIntegrable 0 1) (fun u _ => stepFn_le_one u)
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] using h
  let c : ℝ := δ * I_step + (1 / 2 - δ)
  have hc_lo : 1 / 4 ≤ c := by dsimp only [c]; nlinarith only [hδ_pos, hδ_lt, hI_nn]
  have hc_hi : c ≤ 1 / 2 := by dsimp only [c]; nlinarith only [hδ_pos, hI_le1]
  have hc_pos : 0 < c := lt_of_lt_of_le (by norm_num) hc_lo
  have h1subc_pos : 0 < 1 - c := sub_pos.mpr (lt_of_le_of_lt hc_hi (by norm_num))
  let a : ℝ := 4 * Real.pi * (m : ℝ) * (1 - c) / c
  have ha_pos : 0 < a := div_pos (mul_pos (by positivity) h1subc_pos) hc_pos
  have ha_le : a ≤ 12 * Real.pi * (m : ℝ) := by
    dsimp only [a]
    rw [div_le_iff₀ hc_pos]
    have h1subc_le : 1 - c ≤ 3 * c := sub_le_iff_le_add.mpr (by
      calc (1 : ℝ) = 4 * (1 / 4) := by norm_num
        _ ≤ 4 * c := mul_le_mul_of_nonneg_left hc_lo (by norm_num)
        _ = 3 * c + c := by ring)
    calc 4 * Real.pi * (m : ℝ) * (1 - c)
        ≤ 4 * Real.pi * (m : ℝ) * (3 * c) := mul_le_mul_of_nonneg_left h1subc_le (by positivity)
      _ = 12 * Real.pi * (m : ℝ) * c := by ring
  let g : ℝ → ℝ := fun u => 4 * Real.pi * (m : ℝ) - (4 * Real.pi * (m : ℝ) + a) * stepFn ((u - 1 / 2) / δ)
  have hg_cd : ContDiff ℝ ∞ g :=
    contDiff_const.sub (contDiff_const.mul
      (stepFn_contDiff.comp ((contDiff_id.sub contDiff_const).div_const δ)))
  let ψ : ℝ → ℝ := fun t => ∫ u in (0 : ℝ)..t, g u
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (g t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hg_cd.continuous.intervalIntegrable 0 t)
      (hg_cd.continuous.stronglyMeasurableAtFilter _ _) hg_cd.continuous.continuousAt
  have hψ_cd : ContDiff ℝ 1 ψ :=
    contDiff_one_iff_deriv.mpr ⟨fun t => (hψ_deriv t).differentiableAt,
      by have : deriv ψ = g := funext fun t => (hψ_deriv t).deriv; rw [this]; exact hg_cd.continuous⟩
  have hψ_0 : ψ 0 = 0 := intervalIntegral.integral_same
  have hg_left : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), g t = 4 * Real.pi * (m : ℝ) := by
    intro t ht
    have hs0 : stepFn ((t - 1 / 2) / δ) = 0 :=
      stepFn_zero_of_le (by
        have : (t - 1 / 2) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [ht.2]) hδ_pos.le
        linarith)
    dsimp only [g]; rw [hs0]; ring
  have hg_right : ∀ t ∈ Set.Icc (1 / 2 + δ : ℝ) 1, g t = -a := by
    intro t ht
    have hs1 : stepFn ((t - 1 / 2) / δ) = 1 :=
      stepFn_one_of_ge (by
        have : 1 ≤ (t - 1 / 2) / δ := (le_div_iff₀ hδ_pos).mpr (by linarith [ht.1])
        linarith)
    dsimp only [g]; rw [hs1]; ring
  have hψ_half : ψ (1 / 2) = 2 * Real.pi * (m : ℝ) := by
    have hcongr : ∀ u ∈ Set.uIcc (0 : ℝ) (1 / 2), g u = 4 * Real.pi * (m : ℝ) := by
      intro u hu; rw [Set.uIcc_of_le (by norm_num)] at hu; exact hg_left u hu
    dsimp only [ψ]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring
  have hψ_1 : ψ 1 = 0 := by
    have hstep_int : ∫ u in (0 : ℝ)..1, stepFn ((u - 1 / 2) / δ) = c := by
      have hint_all : ∀ x y : ℝ, IntervalIntegrable (fun u => stepFn ((u - 1 / 2) / δ)) MeasureTheory.volume x y :=
        fun x y => (stepFn_contDiff.continuous.comp
          ((continuous_id.sub continuous_const).div_const δ)).intervalIntegrable x y
      have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals
        (hint_all 0 (1 / 2)) (hint_all (1 / 2) 1)).symm
      have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals
        (hint_all (1 / 2) (1 / 2 + δ)) (hint_all (1 / 2 + δ) 1)).symm
      have hpart1 : ∫ u in (0 : ℝ)..(1 / 2), stepFn ((u - 1 / 2) / δ) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => 0) fun u hu => ?_]
        · simp
        · rw [Set.uIcc_of_le (by norm_num)] at hu
          exact stepFn_zero_of_le (by
            have : (u - 1 / 2) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [hu.2]) hδ_pos.le
            linarith)
      have hpart2 : ∫ u in (1 / 2 : ℝ)..(1 / 2 + δ), stepFn ((u - 1 / 2) / δ) = δ * I_step := by
        have hcomp := intervalIntegral.integral_comp_mul_add (f := stepFn) (a := 1 / 2) (b := 1 / 2 + δ)
          (c := δ⁻¹) (d := -(1 / 2) / δ) (inv_ne_zero hδ_pos.ne')
        have hfun : (fun u => stepFn (δ⁻¹ * u + -(1 / 2) / δ)) = fun u => stepFn ((u - 1 / 2) / δ) := by
          ext u; congr 1; field_simp [hδ_pos.ne']; ring
        rw [hfun] at hcomp
        have hlo : δ⁻¹ * (1 / 2) + -(1 / 2) / δ = 0 := by field_simp [hδ_pos.ne']; ring
        have hhi : δ⁻¹ * (1 / 2 + δ) + -(1 / 2) / δ = 1 := by field_simp [hδ_pos.ne']; ring
        rw [hlo, hhi, smul_eq_mul, inv_inv] at hcomp
        exact hcomp
      have hpart3 : ∫ u in (1 / 2 + δ : ℝ)..1, stepFn ((u - 1 / 2) / δ) = 1 / 2 - δ := by
        rw [intervalIntegral.integral_congr (g := fun _ => 1) fun u hu => ?_]
        · rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]; ring
        · rw [Set.uIcc_of_le (by linarith)] at hu
          exact stepFn_one_of_ge (by
            have : 1 ≤ (u - 1 / 2) / δ := (le_div_iff₀ hδ_pos).mpr (by linarith [hu.1])
            linarith)
      rw [hsplit1, hpart1, zero_add, hsplit2, hpart2, hpart3]
    dsimp only [ψ]
    have hint1 : IntervalIntegrable (fun _ : ℝ => 4 * Real.pi * (m : ℝ)) MeasureTheory.volume 0 1 :=
      continuous_const.intervalIntegrable 0 1
    have hint2 : IntervalIntegrable (fun u => (4 * Real.pi * (m : ℝ) + a) * stepFn ((u - 1 / 2) / δ))
        MeasureTheory.volume 0 1 :=
      (continuous_const.mul (stepFn_contDiff.continuous.comp
        ((continuous_id.sub continuous_const).div_const δ))).intervalIntegrable 0 1
    rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, hstep_int]
    simp only [sub_zero, smul_eq_mul, one_mul, a]
    field_simp [hc_pos.ne']
    ring
  have hψ_mid : ∀ t ∈ Set.Icc (1 / 2 : ℝ) (1 / 2 + δ), |ψ t - 2 * Real.pi * (m : ℝ)| < η := by
    intro t ht
    have hsub : ψ t - 2 * Real.pi * (m : ℝ) = ∫ u in (1 / 2 : ℝ)..t, g u := by
      rw [← hψ_half]
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hg_cd.continuous.intervalIntegrable (μ := MeasureTheory.volume) 0 (1 / 2))
        (hg_cd.continuous.intervalIntegrable (μ := MeasureTheory.volume) (1 / 2) t)
      dsimp only [ψ]
      linarith
    rw [hsub]
    have hgb : ∀ u ∈ Set.uIoc (1 / 2 : ℝ) t, ‖g u‖ ≤ 12 * Real.pi * (m : ℝ) := by
      intro u _
      rw [Real.norm_eq_abs, abs_le]
      have hs0 := stepFn_nonneg ((u - 1 / 2) / δ)
      have hs1 := stepFn_le_one ((u - 1 / 2) / δ)
      constructor <;> dsimp only [g] <;> nlinarith only [hs0, hs1, ha_pos, ha_le, Real.pi_pos, hm_pos]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hgb
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.1)] at hle
    have h1 : t - 1 / 2 ≤ δ := by linarith only [ht.2]
    have h2 : 12 * Real.pi * (m : ℝ) * (t - 1 / 2) ≤ 12 * Real.pi * (m : ℝ) * δ :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have hpos_mδ : 0 < Real.pi * (m : ℝ) * δ := mul_pos (mul_pos Real.pi_pos hm_pos) hδ_pos
    exact lt_of_le_of_lt (hle.trans h2)
      (lt_of_le_of_lt (by linarith only [hpos_mδ]) hδ_η)
  exact ⟨δ, a, g, ψ, hδ_pos, hδ_lt, ha_pos, hψ_cd, hψ_deriv, hψ_0, hψ_1, hg_left, hψ_mid, hg_right⟩

theorem phaseTwist_regular {n : ℕ} (A₂ : ℝ → CZ.Mat n)
    (hA2_cd : ∀ v, ContDiff ℝ 1 (fun t => A₂ t v))
    (hA2_symp_all : ∀ t : ℝ, CZ.symplectic (A₂ t))
    (hA2_0 : A₂ 0 = LinearMap.id)
    (hA2_ge_half : ∀ t : ℝ, 1 / 2 ≤ t → A₂ t = A₂ 1)
    (h1 : ¬ CZ.crossing A₂ 1) :
    ∃ (H₃ : ℝ → ℝ → CZ.Mat n) (γ : ℝ → CZ.Mat n) (k : ℤ),
      (∀ v, ContinuousOn (fun p : ℝ × ℝ => H₃ p.1 p.2 v) (Set.Icc 0 1 ×ˢ Set.Icc 0 1)) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, CZ.symplectic (H₃ s t)) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, H₃ s 0 = A₂ 0 ∧ H₃ s 1 = A₂ 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, H₃ 0 t = A₂ t) ∧
      (∀ t : ℝ, H₃ 1 t = γ t) ∧
      CZ.regularIndex γ k := by
  -- Bound the derivative of A₂ on [0, 1] in Frobenius norm
  let D₂ : ℝ → Matrix (Idx n) (Idx n) ℝ := fun t α β => deriv (fun s => toRealMat (A₂ s) α β) t
  have hD2_cont : Continuous (fun t => frobSq (D₂ t)) := by
    refine (continuous_frobSq n).comp ?_
    rw [continuous_pi_iff]; intro α; rw [continuous_pi_iff]; intro β
    exact ((contDiff_toRealMat_entries_iff.mp hA2_cd) α β).continuous_deriv le_rfl
  obtain ⟨tC, _, htC_max⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one) hD2_cont.continuousOn
  let C : ℝ := Real.sqrt (frobSq (D₂ tC)) + 1
  have hC_pos : 0 < C := by positivity
  have hD2_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v : CZ.V n,
      l2NormSq (deriv (fun s => A₂ s v) t) ≤ C ^ 2 * l2NormSq v := by
    intro t ht v
    have hdv : deriv (fun s => A₂ s v) t = ofRealMat (D₂ t) v := by
      apply (toRealVec n).injective
      rw [toRealVec_ofRealMat]
      ext α
      have hcoord : (fun s => toRealVec n (A₂ s v) α) =
          fun s => ∑ β : Idx n, toRealMat (A₂ s) α β * toRealVec n v β := by
        ext s
        have := congrFun (toRealMat_mulVec (A₂ s) v) α
        simpa only [Matrix.mulVec, dotProduct] using this.symm
      have hd1 : HasDerivAt (fun s => toRealVec n (A₂ s v) α)
          (toRealVec n (deriv (fun s => A₂ s v) t) α) t := by
        have hdA := ((hA2_cd v).differentiable le_rfl t).hasDerivAt
        cases α with
        | inl i => exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_pi.mp hdA) i)
        | inr i => exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_pi.mp hdA) i)
      have hd2 : HasDerivAt (fun s => ∑ β : Idx n, toRealMat (A₂ s) α β * toRealVec n v β)
          (∑ β : Idx n, D₂ t α β * toRealVec n v β) t :=
        HasDerivAt.sum fun β _ =>
          ((((contDiff_toRealMat_entries_iff.mp hA2_cd) α β).differentiable le_rfl t).hasDerivAt).mul_const _
      rw [hcoord] at hd1
      exact hd1.unique hd2
    rw [hdv]
    have hle1 := l2NormSq_ofRealMat_le (D₂ t) v
    have hle2 : frobSq (D₂ t) ≤ C ^ 2 := by
      have hmax : frobSq (D₂ t) ≤ frobSq (D₂ tC) := htC_max ht
      have hsq : frobSq (D₂ tC) ≤ C ^ 2 := by
        have hnn := frobSq_nonneg (D₂ tC)
        have h1 : Real.sqrt (frobSq (D₂ tC)) ≤ C := by simp [C]
        calc frobSq (D₂ tC) = (Real.sqrt (frobSq (D₂ tC))) ^ 2 := (Real.sq_sqrt hnn).symm
          _ ≤ C ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg (frobSq (D₂ tC))]) h1
      exact hmax.trans hsq
    exact hle1.trans (mul_le_mul_of_nonneg_right hle2 (l2NormSq_nonneg v))
  -- Choose integer m ≥ 1 with 4 π m > C
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (C / (4 * Real.pi))
  let m : ℕ := m₀ + 1
  have hm_pos : (0 : ℝ) < m := by positivity
  have h4pm_gt : C < 4 * Real.pi * (m : ℝ) := by
    have h1 : C < 4 * Real.pi * (m₀ : ℝ) := by
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * Real.pi)).mp hm₀
      linarith
    have h2 : (m₀ : ℝ) < (m : ℝ) := by exact_mod_cast Nat.lt_succ_self m₀
    nlinarith [Real.pi_pos]
  -- Pick η > 0 so e^{i θ} A₂ 1 has no eigenvalue 1 for |θ - 2πm| < η
  have hdet_ne0 : (toRealMat ((mulByExp n (2 * Real.pi * m)).comp (A₂ 1)) - 1).det ≠ 0 := by
    have h2pm : mulByExp n (2 * Real.pi * m) = LinearMap.id := by
      apply LinearMap.ext; intro v
      rw [mulByExp_apply, LinearMap.id_apply]
      have he : Complex.exp (((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I) = 1 := by
        have : ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I = (m : ℤ) * (2 * Real.pi * Complex.I) := by
          push_cast; ring
        rw [this, Complex.exp_int_mul_two_pi_mul_I]
      rw [he, one_smul]
    rw [h2pm, LinearMap.id_comp]
    intro hdet
    obtain ⟨r, hr0, hMr⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    apply h1
    refine ⟨(toRealVec n).symm r, fun h0 => hr0 (by
      have := congrArg (toRealVec n) h0; rwa [LinearEquiv.apply_symm_apply, map_zero] at this), ?_⟩
    apply (toRealVec n).injective
    rw [← toRealMat_mulVec, LinearEquiv.apply_symm_apply]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hMr
    exact hMr
  have hdet_cont : Continuous (fun θ : ℝ => (toRealMat ((mulByExp n θ).comp (A₂ 1)) - 1).det) := by
    refine continuous_matrix_det.comp (Continuous.sub ?_ continuous_const)
    rw [continuous_pi_iff]; intro α; rw [continuous_pi_iff]; intro β
    have hmul : Continuous (fun θ : ℝ => mulByExp n θ (A₂ 1 (stdBasisVec n β))) := by
      rw [continuous_pi_iff]; intro i
      exact (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp continuous_id).mul continuous_const)).mul continuous_const
    exact ((continuous_apply α).comp (continuous_toRealVec n)).comp hmul
  have hopen_η : IsOpen {θ : ℝ | (toRealMat ((mulByExp n θ).comp (A₂ 1)) - 1).det ≠ 0} :=
    isOpen_ne.preimage hdet_cont
  obtain ⟨η, hη_pos, hη_ball⟩ := Metric.isOpen_iff.mp hopen_η (2 * Real.pi * m) hdet_ne0
  obtain ⟨δ, a, g, ψ, hδ_pos, _hδ_lt, ha_pos, hψ_cd, hψ_deriv, hψ_0, hψ_1, hg_left, hψ_mid, hg_right⟩ :=
    exists_phaseTwist_fn m hm_pos η hη_pos
  -- Phase-twisted homotopy H₃ and regular path γ
  let H₃ : ℝ → ℝ → CZ.Mat n := fun s t => (mulByExp n (s * ψ t)).comp (A₂ t)
  let γ : ℝ → CZ.Mat n := fun t => (mulByExp n (ψ t)).comp (A₂ t)
  have hH3c : ∀ v, ContinuousOn (fun p : ℝ × ℝ => H₃ p.1 p.2 v) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
    intro v
    have hc : Continuous (fun p : ℝ × ℝ => H₃ p.1 p.2 v) := by
      rw [continuous_pi_iff]; intro i
      have hexp : Continuous (fun p : ℝ × ℝ => Complex.exp (((p.1 * ψ p.2 : ℝ) : ℂ) * Complex.I)) :=
        Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp
            (continuous_fst.mul (hψ_cd.continuous.comp continuous_snd))).mul continuous_const)
      have hA2c : Continuous (fun p : ℝ × ℝ => A₂ p.2 v i) :=
        ((continuous_apply i).comp (hA2_cd v).continuous).comp continuous_snd
      exact hexp.mul hA2c
    exact hc.continuousOn
  have hH3s : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, CZ.symplectic (H₃ s t) :=
    fun s _ t _ => symplectic_comp (mulByExp_symplectic n (s * ψ t)) (hA2_symp_all t)
  have hH3end : ∀ s ∈ Set.Icc (0 : ℝ) 1, H₃ s 0 = A₂ 0 ∧ H₃ s 1 = A₂ 1 := by
    intro s _
    exact ⟨by simp [H₃, hψ_0, mulByExp_zero], by simp [H₃, hψ_1, mulByExp_zero]⟩
  -- Verify regularity of γ
  have hγ_cd : ∀ v, ContDiff ℝ 1 (fun t => γ t v) := by
    intro v
    rw [contDiff_pi]; intro i
    have hexp : ContDiff ℝ 1 (fun t => Complex.exp (((ψ t : ℝ) : ℂ) * Complex.I)) :=
      Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp hψ_cd).mul contDiff_const)
    exact hexp.mul ((contDiff_pi.mp (hA2_cd v)) i)
  have hγ_symp : ∀ t ∈ Set.Icc (0 : ℝ) 1, CZ.symplectic (γ t) :=
    fun t _ => symplectic_comp (mulByExp_symplectic n (ψ t)) (hA2_symp_all t)
  have hγ_0 : γ 0 = LinearMap.id := by
    simp [γ, hψ_0, mulByExp_zero, hA2_0]
  have hγ_1 : γ 1 = A₂ 1 := by
    simp [γ, hψ_1, mulByExp_zero]
  have hγ_no1 : ¬ CZ.crossing γ 1 := by
    rintro ⟨v, hv0, hv⟩
    rw [hγ_1] at hv
    exact h1 ⟨v, hv0, hv⟩
  -- Derivative formula for γ
  have hγ_deriv : ∀ t v, deriv (fun s => γ s v) t =
      (g t) • stdJ n (γ t v) + mulByExp n (ψ t) (deriv (fun s => A₂ s v) t) := by
    intro t v
    have hd_exp : HasDerivAt (fun s => Complex.exp (((ψ s : ℝ) : ℂ) * Complex.I))
        (((g t : ℂ) * Complex.I) * Complex.exp (((ψ t : ℝ) : ℂ) * Complex.I)) t := by
      have h1 : HasDerivAt (fun s => ((ψ s : ℝ) : ℂ) * Complex.I) ((g t : ℂ) * Complex.I) t := by
        simpa only [Complex.ofRealCLM_apply] using
          (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hψ_deriv t)).mul_const Complex.I
      have h2 := Complex.hasDerivAt_exp (((ψ t : ℝ) : ℂ) * Complex.I)
      have h3 := h2.comp t h1
      refine h3.congr_deriv ?_
      ring
    have hd_A2 : HasDerivAt (fun s => A₂ s v) (deriv (fun s => A₂ s v) t) t :=
      ((hA2_cd v).differentiable le_rfl t).hasDerivAt
    have hd_γ : HasDerivAt (fun s => γ s v)
        ((g t) • stdJ n (γ t v) + mulByExp n (ψ t) (deriv (fun s => A₂ s v) t)) t := by
      rw [hasDerivAt_pi]
      intro i
      have hmul := hd_exp.mul ((hasDerivAt_pi.mp hd_A2) i)
      refine hmul.congr_deriv ?_
      simp only [γ, LinearMap.comp_apply, mulByExp_apply, Pi.add_apply, Pi.smul_apply, stdJ_apply,
        Complex.real_smul, smul_eq_mul]
      ring
    exact hd_γ.deriv
  -- Crossing sign in each of the 3 regions
  have hpos_left : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), ∀ v : CZ.V n, v ≠ 0 → γ t v = v →
      0 < CZ.std v (deriv (fun s => γ s v) t) := by
    intro t ht v hv0 hγv
    rw [hγ_deriv t v, hγv, std_add_right, std_smul_right, ← realInner_eq_std_stdJ,
      realInner_self_eq_l2NormSq, hg_left t ht]
    have hcs := std_cauchy_schwarz v (mulByExp n (ψ t) (deriv (fun s => A₂ s v) t))
    rw [l2NormSq_mulByExp] at hcs
    have hbd := hD2_bound t ⟨ht.1, by linarith [ht.2]⟩ v
    have hsq_le : (CZ.std v (mulByExp n (ψ t) (deriv (fun s => A₂ s v) t))) ^ 2 ≤
        (C * l2NormSq v) ^ 2 := by
      calc (CZ.std v (mulByExp n (ψ t) (deriv (fun s => A₂ s v) t))) ^ 2
          ≤ l2NormSq v * l2NormSq (deriv (fun s => A₂ s v) t) := hcs
        _ ≤ l2NormSq v * (C ^ 2 * l2NormSq v) := mul_le_mul_of_nonneg_left hbd (l2NormSq_nonneg v)
        _ = (C * l2NormSq v) ^ 2 := by ring
    have habs_le : |CZ.std v (mulByExp n (ψ t) (deriv (fun s => A₂ s v) t))| ≤ C * l2NormSq v := by
      nlinarith only [hsq_le, sq_abs (CZ.std v (mulByExp n (ψ t) (deriv (fun s => A₂ s v) t))),
        abs_nonneg (CZ.std v (mulByExp n (ψ t) (deriv (fun s => A₂ s v) t))),
        mul_nonneg hC_pos.le (l2NormSq_nonneg v)]
    have hneg_ge : -(C * l2NormSq v) ≤ CZ.std v (mulByExp n (ψ t) (deriv (fun s => A₂ s v) t)) :=
      (abs_le.mp habs_le).1
    have hvpos := l2NormSq_pos hv0
    nlinarith only [hneg_ge, h4pm_gt, hvpos]
  have hno_mid : ∀ t ∈ Set.Icc (1 / 2 : ℝ) (1 / 2 + δ), ¬ CZ.crossing γ t := by
    rintro t ht ⟨v, hv0, hγv⟩
    have hdet_ne : (toRealMat ((mulByExp n (ψ t)).comp (A₂ 1)) - 1).det ≠ 0 :=
      hη_ball (by simpa only [Metric.mem_ball, Real.dist_eq] using hψ_mid t ht)
    apply hdet_ne
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨toRealVec n v, fun h0 => hv0 ((toRealVec n).injective (h0.trans (map_zero _).symm)), ?_⟩
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, toRealMat_mulVec, sub_eq_zero]
    have hγeq : (mulByExp n (ψ t)).comp (A₂ 1) = γ t := by simp [γ, hA2_ge_half t ht.1]
    rw [hγeq, hγv]
  have hneg_right : ∀ t ∈ Set.Icc (1 / 2 + δ) 1, ∀ v : CZ.V n, v ≠ 0 → γ t v = v →
      CZ.std v (deriv (fun s => γ s v) t) < 0 := by
    intro t ht v hv0 hγv
    have hA2_zero : deriv (fun s => A₂ s v) t = 0 := by
      have hev : (fun s => A₂ s v) =ᶠ[𝓝 t] fun _ => A₂ 1 v := by
        refine Filter.eventually_of_mem (Ioi_mem_nhds (by linarith [ht.1] : 1 / 2 < t)) fun s hs => ?_
        dsimp only
        rw [hA2_ge_half s hs.le]
      exact (hasDerivAt_const t (A₂ 1 v)).congr_of_eventuallyEq hev |>.deriv
    rw [hγ_deriv t v, hγv, hA2_zero, map_zero, add_zero, hg_right t ht, std_smul_right,
      ← realInner_eq_std_stdJ, realInner_self_eq_l2NormSq]
    nlinarith only [ha_pos, l2NormSq_pos hv0]
  have hdef_all : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v : CZ.V n, v ≠ 0 → γ t v = v →
      CZ.std v (deriv (fun s => γ s v) t) ≠ 0 := by
    intro t ht v hv0 hγv
    by_cases h1' : t ≤ 1 / 2
    · exact (hpos_left t ⟨ht.1, h1'⟩ v hv0 hγv).ne'
    · by_cases h2' : t ≤ 1 / 2 + δ
      · exact (hno_mid t ⟨le_of_not_ge h1', h2'⟩ ⟨v, hv0, hγv⟩).elim
      · exact (hneg_right t ⟨le_of_not_ge h2', ht.2⟩ v hv0 hγv).ne
  have hS_fin := finite_crossings_of_definite hγ_cd hγ_symp hdef_all
  let S : Finset ℝ := hS_fin.toFinset
  have hS_mem : ∀ t, t ∈ S ↔ t ∈ Set.Ioo (0 : ℝ) 1 ∧ CZ.crossing γ t := fun t =>
    hS_fin.mem_toFinset
  let σ : ℝ → ℤ := fun t =>
    if t ≤ 1 / 2 then (Module.finrank ℝ (LinearMap.ker (γ t - LinearMap.id)) : ℤ)
    else -(Module.finrank ℝ (LinearMap.ker (γ t - LinearMap.id)) : ℤ)
  have hσ_0 : CZ.signature γ 0 (σ 0) := by
    refine ⟨LinearMap.ker (γ 0 - LinearMap.id), ⊥, sup_bot_eq _, ?_, by simp, ?_⟩
    · intro v hv hv0
      have hγv : γ 0 v = v := sub_eq_zero.mp (LinearMap.mem_ker.mp hv)
      exact hpos_left 0 ⟨le_rfl, by norm_num⟩ v hv0 hγv
    · dsimp only [σ]; rw [if_pos (by norm_num : (0 : ℝ) ≤ 1 / 2)]; simp
  have hσ_S : ∀ t ∈ S, CZ.signature γ t (σ t) := by
    intro t ht
    have ht' := (hS_mem t).mp ht
    by_cases hle : t ≤ 1 / 2
    · refine ⟨LinearMap.ker (γ t - LinearMap.id), ⊥, sup_bot_eq _, ?_, by simp, ?_⟩
      · intro v hv hv0
        exact hpos_left t ⟨ht'.1.1.le, hle⟩ v hv0 (sub_eq_zero.mp (LinearMap.mem_ker.mp hv))
      · dsimp only [σ]; rw [if_pos hle]; simp
    · by_cases hmid : t ≤ 1 / 2 + δ
      · exact (hno_mid t ⟨le_of_not_ge hle, hmid⟩ ht'.2).elim
      · refine ⟨⊥, LinearMap.ker (γ t - LinearMap.id), bot_sup_eq _, by simp, ?_, ?_⟩
        · intro v hv hv0
          exact hneg_right t ⟨le_of_not_ge hmid, ht'.1.2.le⟩ v hv0 (sub_eq_zero.mp (LinearMap.mem_ker.mp hv))
        · dsimp only [σ]; rw [if_neg hle]; simp
  have hσ0_val : σ 0 = 2 * (n : ℤ) := by
    have hker : LinearMap.ker (γ 0 - LinearMap.id) = ⊤ := by
      rw [hγ_0, sub_self, LinearMap.ker_zero]
    have hdim : Module.finrank ℝ (CZ.V n) = 2 * n := by
      rw [Module.finrank_pi_fintype]
      simp [Complex.finrank_real_complex, mul_comm]
    dsimp only [σ]
    rw [if_pos (by norm_num : (0 : ℝ) ≤ 1 / 2), hker, finrank_top, hdim]
    push_cast; ring
  let k : ℤ := 2 * (n : ℤ) + ∑ t ∈ S, σ t
  have hreg : CZ.regularIndex γ k :=
    ⟨hγ_cd, hγ_symp, hγ_0, hγ_no1, S, σ, hS_mem, hσ_0, hσ_S, by rw [hσ0_val]; ring⟩
  refine ⟨H₃, γ, k, hH3c, hH3s, hH3end, ?_, ?_, hreg⟩
  · intro t _; dsimp only [H₃]; rw [zero_mul, mulByExp_zero, LinearMap.id_comp]
  · intro t; dsimp only [H₃, γ]; rw [one_mul]

/-- **Existence of a `C¹` regular representative**: every continuous symplectic path `A` on `[0, 1]`
with `A 0 = id` and `¬ CZ.crossing A 1` has some `k : ℤ` with `CZ.index A k`. -/
theorem exists_index {n : ℕ} (A : ℝ → CZ.Mat n)
    (hcont : ∀ v, ContinuousOn (fun t => A t v) (Set.Icc 0 1))
    (hsymp : ∀ t ∈ Set.Icc (0 : ℝ) 1, CZ.symplectic (A t))
    (h0 : A 0 = LinearMap.id) (h1 : ¬ CZ.crossing A 1) :
    ∃ k : ℤ, CZ.index A k := by
  -- Step 1: Smooth A rel both endpoints to A₁
  obtain ⟨H₁, hH1c, hH1s, hH1end, hH1_0, hA1_cd, hA1_le0, hA1_ge1⟩ := smooth_rel_endpoints A hcont hsymp
  let A₁ : ℝ → CZ.Mat n := H₁ 1
  -- Step 2: Speed up A₁ to A₂(t) = A₁(2 t), sitting constantly at A 1 on [1/2, ∞)
  let H₂ : ℝ → ℝ → CZ.Mat n := fun s t => A₁ ((1 + s) * t)
  let A₂ : ℝ → CZ.Mat n := fun t => A₁ (2 * t)
  have hA1_symp_all : ∀ t : ℝ, CZ.symplectic (A₁ t) := by
    intro t
    dsimp only [A₁]
    by_cases ht0 : t ≤ 0
    · rw [hA1_le0 t ht0]; exact hsymp 0 (Set.left_mem_Icc.mpr zero_le_one)
    · by_cases ht1 : 1 ≤ t
      · rw [hA1_ge1 t ht1]; exact hsymp 1 (Set.right_mem_Icc.mpr zero_le_one)
      · exact hH1s 1 (Set.right_mem_Icc.mpr zero_le_one) t ⟨le_of_not_ge ht0, le_of_not_ge ht1⟩
  have hH2c : ∀ v, ContinuousOn (fun p : ℝ × ℝ => H₂ p.1 p.2 v) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
    intro v
    exact ((hA1_cd v).continuous.comp (((continuous_const.add continuous_fst).mul continuous_snd))).continuousOn
  have hH2s : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, CZ.symplectic (H₂ s t) :=
    fun s _ t _ => hA1_symp_all ((1 + s) * t)
  have hH2end : ∀ s ∈ Set.Icc (0 : ℝ) 1, H₂ s 0 = A 0 ∧ H₂ s 1 = A 1 := by
    intro s hs
    exact ⟨by dsimp only [H₂, A₁]; rw [mul_zero, hA1_le0 0 le_rfl],
      by dsimp only [H₂, A₁]; rw [mul_one, hA1_ge1 (1 + s) (by linarith [hs.1])]⟩
  have hA2_cd : ∀ v, ContDiff ℝ 1 (fun t => A₂ t v) := fun v =>
    (hA1_cd v).comp (contDiff_const.mul contDiff_id)
  have hA2_symp_all : ∀ t : ℝ, CZ.symplectic (A₂ t) := fun t => hA1_symp_all (2 * t)
  have hA2_0 : A₂ 0 = LinearMap.id := by
    dsimp only [A₂, A₁]; rw [mul_zero, hA1_le0 0 le_rfl, h0]
  have hA2_1 : A₂ 1 = A 1 := by
    dsimp only [A₂, A₁]; rw [mul_one, hA1_ge1 2 (by norm_num)]
  have hA2_ge_half : ∀ t : ℝ, 1 / 2 ≤ t → A₂ t = A₂ 1 := by
    intro t ht
    rw [hA2_1]
    dsimp only [A₂, A₁]
    exact hA1_ge1 (2 * t) (by linarith)
  have hA2_no1 : ¬ CZ.crossing A₂ 1 := by
    rintro ⟨v, hv0, hv⟩
    rw [hA2_1] at hv
    exact h1 ⟨v, hv0, hv⟩
  -- Step 3: Phase twist A₂ to regular γ
  obtain ⟨H₃, γ, k, hH3c, hH3s, hH3end, hH3_0, hH3_1, hreg⟩ :=
    phaseTwist_regular A₂ hA2_cd hA2_symp_all hA2_0 hA2_ge_half hA2_no1
  -- Concatenate H₁, H₂, H₃
  let H₁₂ := concatHomotopy H₁ H₂
  have h12 := concatHomotopy_props hH1c hH2c hH1s hH2s
    (fun t _ => by dsimp only [H₂, A₁]; ring_nf)
    (fun s hs => by
      rw [hH1_0 0 (Set.left_mem_Icc.mpr zero_le_one), hH1_0 1 (Set.right_mem_Icc.mpr zero_le_one)]
      exact hH1end s hs)
    (fun s hs => by
      have h0eq : H₁ 0 0 = A 0 := hH1_0 0 (Set.left_mem_Icc.mpr zero_le_one)
      have h1eq : H₁ 0 1 = A 1 := hH1_0 1 (Set.right_mem_Icc.mpr zero_le_one)
      rw [h0eq, h1eq]; exact hH2end s hs)
  let B := concatHomotopy H₁₂ H₃
  have h123 := concatHomotopy_props h12.1 hH3c h12.2.1 hH3s
    (fun t ht => by
      rw [h12.2.2.2.2 t ht, hH3_0 t ht]
      dsimp only [H₂, A₂]; ring_nf)
    (fun s hs => by
      have h0eq : H₁₂ 0 0 = H₁ 0 0 := h12.2.2.2.1 0 (Set.left_mem_Icc.mpr zero_le_one)
      have h1eq : H₁₂ 0 1 = H₁ 0 1 := h12.2.2.2.1 1 (Set.right_mem_Icc.mpr zero_le_one)
      change H₁₂ s 0 = H₁₂ 0 0 ∧ H₁₂ s 1 = H₁₂ 0 1
      rw [h0eq, h1eq]; exact h12.2.2.1 s hs)
    (fun s hs => by
      have h0eq : H₁₂ 0 0 = A 0 := (h12.2.2.2.1 0 (Set.left_mem_Icc.mpr zero_le_one)).trans
        (hH1_0 0 (Set.left_mem_Icc.mpr zero_le_one))
      have h1eq : H₁₂ 0 1 = A 1 := (h12.2.2.2.1 1 (Set.right_mem_Icc.mpr zero_le_one)).trans
        (hH1_0 1 (Set.right_mem_Icc.mpr zero_le_one))
      change H₃ s 0 = H₁₂ 0 0 ∧ H₃ s 1 = H₁₂ 0 1
      rw [h0eq, h1eq, h0, ← hA2_0, ← hA2_1]; exact hH3end s hs)
  have hB1_eq : B 1 = γ := by
    ext t v
    have hnot : ¬ (1 : ℝ) ≤ 1 / 2 := by norm_num
    simp only [B, concatHomotopy, hnot, ↓reduceIte]
    have h21 : (2 : ℝ) * 1 - 1 = 1 := by norm_num
    rw [h21, hH3_1]
  refine ⟨k, B, h123.1, h123.2.1, ?_, ?_, hB1_eq ▸ hreg⟩
  · intro s hs
    have h0eq : H₁₂ 0 0 = A 0 := (h12.2.2.2.1 0 (Set.left_mem_Icc.mpr zero_le_one)).trans
      (hH1_0 0 (Set.left_mem_Icc.mpr zero_le_one))
    have h1eq : H₁₂ 0 1 = A 1 := (h12.2.2.2.1 1 (Set.right_mem_Icc.mpr zero_le_one)).trans
      (hH1_0 1 (Set.right_mem_Icc.mpr zero_le_one))
    rw [← h0eq, ← h1eq]
    exact h123.2.2.1 s hs
  · intro t ht
    exact (h123.2.2.2.1 t ht).trans ((h12.2.2.2.1 t ht).trans (hH1_0 t ht))

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.CZLinear
end
