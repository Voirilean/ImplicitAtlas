import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.CZLinear.AngleSum

/-!
# Canonical linear Conley–Zehnder index `canonIndexVal` and equality with `CZ.regularIndex`

For any continuous symplectic path `A : [0, 1] → Sp(2n)` with `A 0 = id` and `¬ CZ.crossing A 1`,
we define
`canonIndexVal A = (phaseLiftEnd (det ∘ souriauW ∘ A) - angleSum (souriauW (A 1))) / (2 π) + 2 n`,
and prove:
1. `canonIndexVal A` is always an integer (`∃ k : ℤ, (k : ℝ) = canonIndexVal A`).
2. Homotopy invariance across continuous symplectic families with `B s 0 = id` and
   `¬ CZ.crossing (B s) 1`.
3. Unitary loop shift `canonIndexVal (U · A · U(0)⁻¹) - canonIndexVal A = 2 w`.
4. Exact agreement with `CZ.regularIndex`: `CZ.regularIndex A k → (k : ℝ) = canonIndexVal A`,
   proved via the algebraic Cayley local homotopy at `0` and each interior crossing `t₀ ∈ S`.
-/

noncomputable section

open scoped Topology ContDiff Matrix BigOperators
open Set Filter

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.CZLinear

open ImplicitAtlas.Full.HF

/-! ### Helper: norm of determinant of a unitary matrix is `1` -/

theorem norm_det_unitary {κ : Type*} [Fintype κ] [DecidableEq κ]
    {U : Matrix κ κ ℂ} (hU : U ∈ Matrix.unitaryGroup κ ℂ) : ‖U.det‖ = 1 := by
  have h1 : star U.det * U.det = 1 := by
    have h := congrArg Matrix.det hU.1
    rwa [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at h
  have hsq : ‖U.det‖ ^ 2 = 1 := by
    have h2 := congrArg Complex.re h1
    rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.one_re] at h2
    have hns : Complex.normSq U.det = 1 := by
      rw [Complex.normSq_apply]; linarith
    rwa [Complex.normSq_eq_norm_sq] at hns
  nlinarith [norm_nonneg U.det]

/-- Continuous integer-valued function on `[a, b]` is constant. -/
theorem const_of_continuousOn_int {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b))
    (hint : ∀ t ∈ Set.Icc a b, ∃ m : ℤ, f t = m) :
    ∀ t ∈ Set.Icc a b, f t = f a := by
  let S : Set (Set.Icc a b) := {t | f t.val = f a}
  have hS_open : IsOpen S := by
    have hEq : S = (fun t : Set.Icc a b => f t.val) ⁻¹' Set.Ioo (f a - 1 / 2) (f a + 1 / 2) := by
      ext ⟨t, ht⟩
      simp only [S, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_Ioo]
      constructor
      · intro h; rw [h]; constructor <;> linarith
      · rintro ⟨h1, h2⟩
        obtain ⟨m, hm⟩ := hint t ht
        obtain ⟨m₀, hm₀⟩ := hint a (Set.left_mem_Icc.mpr hab)
        rw [hm, hm₀] at h1 h2 ⊢
        have hlt1 : (m₀ : ℤ) - 1 < m := by
          have : (((m₀ - 1 : ℤ) : ℝ)) < (m : ℝ) := by push_cast; linarith
          exact_mod_cast this
        have hlt2 : m < (m₀ : ℤ) + 1 := by
          have : (m : ℝ) < (((m₀ + 1 : ℤ) : ℝ)) := by push_cast; linarith
          exact_mod_cast this
        have hmeq : m = m₀ := by omega
        rw [hmeq]
    rw [hEq]
    exact isOpen_Ioo.preimage hf.restrict
  have hS_closed : IsClosed S := isClosed_singleton.preimage hf.restrict
  have hS_ne : S.Nonempty := ⟨⟨a, Set.left_mem_Icc.mpr hab⟩, rfl⟩
  haveI : PreconnectedSpace (Set.Icc a b) :=
    Subtype.preconnectedSpace (isPreconnected_Icc (a := a) (b := b))
  have hS_univ : S = Set.univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ hS_ne
  intro t ht
  have hmem : (⟨t, ht⟩ : Set.Icc a b) ∈ S := by rw [hS_univ]; trivial
  exact hmem

/-! ### Definition and basic properties of `canonIndexVal` -/

/-- The canonical real-valued Conley–Zehnder invariant of a symplectic path `A : [0, 1] → Sp(2n)`
(which is always an integer when `A` is continuous, symplectic, `A 0 = id`, `¬ crossing A 1`). -/
def canonIndexVal {n : ℕ} (A : ℝ → CZ.Mat n) : ℝ :=
  (phaseLiftEnd (fun t => (souriauW (A t)).det) - angleSum (souriauW (A 1))) / (2 * Real.pi) +
    2 * (n : ℝ)

theorem canonIndexVal_isInt {n : ℕ} {A : ℝ → CZ.Mat n}
    (hcont : ∀ v, ContinuousOn (fun t => A t v) (Set.Icc 0 1))
    (hsymp : ∀ t ∈ Set.Icc (0 : ℝ) 1, CZ.symplectic (A t))
    (h0 : A 0 = LinearMap.id) (h1 : ¬ CZ.crossing A 1) :
    ∃ k : ℤ, (k : ℝ) = canonIndexVal A := by
  have hWcont : ContinuousOn (fun t => souriauW (A t)) (Set.Icc 0 1) :=
    continuousOn_souriauW hcont hsymp
  have hfcont : ContinuousOn (fun t => (souriauW (A t)).det) (Set.Icc 0 1) :=
    continuous_matrix_det.comp_continuousOn hWcont
  have hfnorm : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖(souriauW (A t)).det‖ = 1 := fun t ht =>
    norm_det_unitary (souriauW_mem_unitaryGroup (hsymp t ht))
  have hf0 : (souriauW (A 0)).det = 1 := by rw [h0, souriauW_id, Matrix.det_one]
  have hunit1 : IsUnit (1 - souriauW (A 1)).det :=
    (souriauW_one_sub_isUnit_iff (hsymp 1 (Set.right_mem_Icc.mpr zero_le_one))).mpr
      (fun ⟨v, hv0, hv⟩ => h1 ⟨v, hv0, hv⟩)
  have hexp : Complex.exp ((phaseLiftEnd (fun t => (souriauW (A t)).det) : ℂ) * Complex.I) =
      Complex.exp ((angleSum (souriauW (A 1)) : ℂ) * Complex.I) := by
    rw [exp_phaseLiftEnd hfcont hfnorm hf0,
      exp_angleSum_mul_I (souriauW_mem_unitaryGroup (hsymp 1 (Set.right_mem_Icc.mpr zero_le_one))) hunit1]
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have him := congrArg Complex.im hm
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.add_im, Complex.intCast_re, Complex.intCast_im, Complex.ofReal_mul,
    Complex.ofReal_ofNat, mul_one, mul_zero, add_zero, zero_mul, zero_add] at him
  refine ⟨m + 2 * (n : ℤ), ?_⟩
  unfold canonIndexVal
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hdiv : (phaseLiftEnd (fun t => (souriauW (A t)).det) - angleSum (souriauW (A 1))) /
      (2 * Real.pi) = (m : ℝ) := by
    rw [div_eq_iff h2pi]; linarith
  rw [hdiv]
  push_cast
  ring

/-- **Property (a): Homotopy invariance of `canonIndexVal`**. -/
theorem canonIndexVal_homotopy {n : ℕ} {B : ℝ → ℝ → CZ.Mat n}
    (hcont : ∀ v, ContinuousOn (fun p : ℝ × ℝ => B p.1 p.2 v) (Set.Icc 0 1 ×ˢ Set.Icc 0 1))
    (hsymp : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, CZ.symplectic (B s t))
    (hend : ∀ s ∈ Set.Icc (0 : ℝ) 1, B s 0 = LinearMap.id ∧ ¬ CZ.crossing (B s) 1) :
    canonIndexVal (B 0) = canonIndexVal (B 1) := by
  have hWcont : ContinuousOn (fun p : ℝ × ℝ => souriauW (B p.1 p.2)) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
    continuousOn_souriauW hcont fun p hp => hsymp p.1 hp.1 p.2 hp.2
  have hFcont : ContinuousOn (fun p : ℝ × ℝ => (souriauW (B p.1 p.2)).det)
      (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
    continuous_matrix_det.comp_continuousOn hWcont
  have hFnorm : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖(souriauW (B s t)).det‖ = 1 :=
    fun s hs t ht => norm_det_unitary (souriauW_mem_unitaryGroup (hsymp s hs t ht))
  have hF0 : ∀ s ∈ Set.Icc (0 : ℝ) 1, (souriauW (B s 0)).det = 1 := fun s hs => by
    rw [(hend s hs).1, souriauW_id, Matrix.det_one]
  have hphase_cont : ContinuousOn (fun s => phaseLiftEnd (fun t => (souriauW (B s t)).det)) (Set.Icc 0 1) :=
    continuousOn_phaseLiftEnd hFcont hFnorm hF0
  have hW1_cont : ContinuousOn (fun s => souriauW (B s 1)) (Set.Icc 0 1) :=
    hWcont.comp (continuousOn_id.prod continuousOn_const) fun s hs =>
      ⟨hs, Set.right_mem_Icc.mpr zero_le_one⟩
  have hSigma_cont : ContinuousOn (fun s => angleSum (souriauW (B s 1))) (Set.Icc 0 1) :=
    continuousOn_angleSum hW1_cont
      (fun s hs => souriauW_mem_unitaryGroup (hsymp s hs 1 (Set.right_mem_Icc.mpr zero_le_one)))
      (fun s hs => (souriauW_one_sub_isUnit_iff (hsymp s hs 1 (Set.right_mem_Icc.mpr zero_le_one))).mpr
        fun ⟨v, hv0, hv⟩ => (hend s hs).2 ⟨v, hv0, hv⟩)
  have hval_cont : ContinuousOn (fun s => canonIndexVal (B s)) (Set.Icc 0 1) :=
    ((hphase_cont.sub hSigma_cont).div_const (2 * Real.pi)).add continuousOn_const
  have hval_int : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∃ k : ℤ, canonIndexVal (B s) = k := by
    intro s hs
    have hBs_cont : ∀ v, ContinuousOn (fun t => B s t v) (Set.Icc 0 1) := fun v =>
      (hcont v).comp (continuousOn_const.prod continuousOn_id) fun t ht => ⟨hs, ht⟩
    obtain ⟨k, hk⟩ := canonIndexVal_isInt hBs_cont (hsymp s hs) (hend s hs).1 (hend s hs).2
    exact ⟨k, hk.symm⟩
  exact (const_of_continuousOn_int zero_le_one hval_cont hval_int 1 (Set.right_mem_Icc.mpr zero_le_one)).symm

/-- **Property (b): Unitary loop shift of `canonIndexVal`**. -/
theorem canonIndexVal_unitary_shift {n : ℕ}
    (A : ℝ → CZ.Mat n) (U : ℝ → (CZ.V n ≃ₗ[ℂ] CZ.V n)) (θ : ℝ → ℝ) (w : ℤ)
    (hAcont : ∀ v, ContinuousOn (fun t => A t v) (Set.Icc 0 1))
    (hAsymp : ∀ t ∈ Set.Icc (0 : ℝ) 1, CZ.symplectic (A t))
    (hA0 : A 0 = LinearMap.id) (hA1 : ¬ CZ.crossing A 1)
    (hUcont : ∀ v, ContinuousOn (fun t => (U t v : CZ.V n)) (Set.Icc 0 1))
    (hUsymp : ∀ t ∈ Set.Icc (0 : ℝ) 1, CZ.symplectic ((U t).toLinearMap.restrictScalars ℝ))
    (hUloop : U 1 = U 0)
    (hθcont : ContinuousOn θ (Set.Icc 0 1))
    (hθexp : ∀ t ∈ Set.Icc (0 : ℝ) 1, Complex.exp ((θ t : ℂ) * Complex.I) = LinearMap.det (U t).toLinearMap)
    (hθw : θ 1 - θ 0 = 2 * Real.pi * (w : ℝ)) :
    canonIndexVal (fun t => (((U t).toLinearMap.restrictScalars ℝ).comp (A t)).comp
        ((U 0).symm.toLinearMap.restrictScalars ℝ)) - canonIndexVal A = 2 * (w : ℝ) := by
  -- Step 1: Conjugate A by constant unitary U 0
  let U₀ := U 0
  have hU₀symp : CZ.symplectic (U₀.toLinearMap.restrictScalars ℝ) :=
    hUsymp 0 (Set.left_mem_Icc.mpr zero_le_one)
  let A_conj : ℝ → CZ.Mat n := fun t =>
    ((U₀.toLinearMap.restrictScalars ℝ).comp (A t)).comp (U₀.symm.toLinearMap.restrictScalars ℝ)
  have hAconj_eq : canonIndexVal A_conj = canonIndexVal A := by
    let O := unitaryRealMatC U₀
    have hOmem := unitaryRealMatC_mem_unitaryGroup U₀ hU₀symp
    have hOdet : O.det * Oᴴ.det = 1 := by rw [← Matrix.det_mul, hOmem.2, Matrix.det_one]
    have hdet_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, (souriauW (A_conj t)).det = (souriauW (A t)).det := by
      intro t ht
      rw [souriauW_conj_unitary U₀ hU₀symp (hAsymp t ht), Matrix.det_mul, Matrix.det_mul]
      calc O.det * (souriauW (A t)).det * Oᴴ.det
          = (O.det * Oᴴ.det) * (souriauW (A t)).det := by ring
        _ = (souriauW (A t)).det := by rw [hOdet, one_mul]
    have hWcontA := continuousOn_souriauW hAcont hAsymp
    have hfcontA : ContinuousOn (fun t => (souriauW (A t)).det) (Set.Icc 0 1) :=
      continuous_matrix_det.comp_continuousOn hWcontA
    have hfnormA : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖(souriauW (A t)).det‖ = 1 := fun t ht =>
      norm_det_unitary (souriauW_mem_unitaryGroup (hAsymp t ht))
    have hf0A : (souriauW (A 0)).det = 1 := by rw [hA0, souriauW_id, Matrix.det_one]
    have hphase_eq : phaseLiftEnd (fun t => (souriauW (A_conj t)).det) =
        phaseLiftEnd (fun t => (souriauW (A t)).det) :=
      (phaseLiftEnd_congr hfcontA hfnormA hf0A fun t ht => (hdet_eq t ht).symm).symm
    have hunit1 : IsUnit (1 - souriauW (A 1)).det :=
      (souriauW_one_sub_isUnit_iff (hAsymp 1 (Set.right_mem_Icc.mpr zero_le_one))).mpr
        fun ⟨v, hv0, hv⟩ => hA1 ⟨v, hv0, hv⟩
    have hSigma_eq : angleSum (souriauW (A_conj 1)) = angleSum (souriauW (A 1)) := by
      rw [souriauW_conj_unitary U₀ hU₀symp (hAsymp 1 (Set.right_mem_Icc.mpr zero_le_one))]
      exact angleSum_conj_unitary hOmem hunit1
    unfold canonIndexVal
    rw [hphase_eq, hSigma_eq]
  -- Step 2: Based unitary loop V t = U t ∘ U₀⁻¹ with V 0 = V 1 = id
  let V : ℝ → (CZ.V n ≃ₗ[ℂ] CZ.V n) := fun t => U₀.symm.trans (U t)
  have hV_apply : ∀ t v, V t v = U t (U₀.symm v) := fun _ _ => rfl
  have hV0 : V 0 = LinearEquiv.refl ℂ (CZ.V n) := by
    ext v; simp [V, U₀]
  have hV1 : V 1 = LinearEquiv.refl ℂ (CZ.V n) := by
    ext v; simp [V, U₀, hUloop]
  have hVsymp : ∀ t ∈ Set.Icc (0 : ℝ) 1, CZ.symplectic ((V t).toLinearMap.restrictScalars ℝ) := by
    intro t ht
    have hcomp : (V t).toLinearMap.restrictScalars ℝ =
        ((U t).toLinearMap.restrictScalars ℝ).comp (U₀.symm.toLinearMap.restrictScalars ℝ) := by
      ext v; rfl
    rw [hcomp]
    have hU₀inv_symp : CZ.symplectic (U₀.symm.toLinearMap.restrictScalars ℝ) := by
      intro x y
      have h := hU₀symp (U₀.symm x) (U₀.symm y)
      simpa only [LinearMap.restrictScalars_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.apply_symm_apply] using h.symm
    exact symplectic_comp (hUsymp t ht) hU₀inv_symp
  have hVcont : ∀ v, ContinuousOn (fun t => (V t v : CZ.V n)) (Set.Icc 0 1) := fun v =>
    hUcont (U₀.symm v)
  have hAconj_cont : ∀ v, ContinuousOn (fun t => A_conj t v) (Set.Icc 0 1) := by
    intro v
    have hU₀c : Continuous (U₀.toLinearMap.restrictScalars ℝ) :=
      (U₀.toLinearMap.restrictScalars ℝ).continuous_of_finiteDimensional
    exact hU₀c.comp_continuousOn (hAcont (U₀.symm v))
  have hAconj_symp : ∀ t ∈ Set.Icc (0 : ℝ) 1, CZ.symplectic (A_conj t) := by
    intro t ht
    have hU₀inv_symp : CZ.symplectic (U₀.symm.toLinearMap.restrictScalars ℝ) := by
      intro x y
      have h := hU₀symp (U₀.symm x) (U₀.symm y)
      simpa only [LinearMap.restrictScalars_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.apply_symm_apply] using h.symm
    exact symplectic_comp (symplectic_comp hU₀symp (hAsymp t ht)) hU₀inv_symp
  have hAconj_0 : A_conj 0 = LinearMap.id := by
    ext v; simp [A_conj, hA0]
  have hshift_eq : (fun t => (((U t).toLinearMap.restrictScalars ℝ).comp (A t)).comp
      ((U 0).symm.toLinearMap.restrictScalars ℝ)) =
      fun t => ((V t).toLinearMap.restrictScalars ℝ).comp (A_conj t) := by
    ext t v; simp [V, A_conj, U₀]
  rw [hshift_eq, ← hAconj_eq]
  -- Notice at t = 1, V 1 ∘ A_conj 1 = A_conj 1, so angleSum cancels!
  have h1eq : ((V 1).toLinearMap.restrictScalars ℝ).comp (A_conj 1) = A_conj 1 := by
    ext v; simp [hV1]
  -- Eckmann–Hilton homotopy G(s, t) = V(min 1 ((1+s)*t)) ∘ A_conj(max 0 ((1+s)*t - s))
  let G : ℝ → ℝ → CZ.Mat n := fun s t =>
    ((V (min 1 ((1 + s) * t))).toLinearMap.restrictScalars ℝ).comp
      (A_conj (max 0 ((1 + s) * t - s)))
  have hmin_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      min 1 ((1 + s) * t) ∈ Set.Icc (0 : ℝ) 1 := fun s hs t ht =>
    ⟨le_min zero_le_one (mul_nonneg (by linarith [hs.1]) ht.1), min_le_left _ _⟩
  have hmax_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      max 0 ((1 + s) * t - s) ∈ Set.Icc (0 : ℝ) 1 := fun s hs t ht =>
    ⟨le_max_left _ _, max_le zero_le_one (by nlinarith [hs.1, hs.2, ht.1, ht.2])⟩
  have hGcont : ∀ v, ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2 v) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
    rw [continuousOn_toRealMat_iff]
    have hVmat : ContinuousOn (fun p : ℝ × ℝ => toRealMat ((V (min 1 ((1 + p.1) * p.2))).toLinearMap.restrictScalars ℝ))
        (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
      (continuousOn_toRealMat_iff.mp hVcont).comp
        (continuousOn_const.min ((continuousOn_const.add continuousOn_fst).mul continuousOn_snd))
        fun p hp => hmin_mem p.1 hp.1 p.2 hp.2
    have hAmat : ContinuousOn (fun p : ℝ × ℝ => toRealMat (A_conj (max 0 ((1 + p.1) * p.2 - p.1))))
        (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
      (continuousOn_toRealMat_iff.mp hAconj_cont).comp
        (continuousOn_const.max (((continuousOn_const.add continuousOn_fst).mul continuousOn_snd).sub continuousOn_fst))
        fun p hp => hmax_mem p.1 hp.1 p.2 hp.2
    refine (hVmat.mul hAmat).congr fun p _ => ?_
    simp [G, toRealMat_comp]
  have hGsymp : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, CZ.symplectic (G s t) :=
    fun s hs t ht => symplectic_comp (hVsymp _ (hmin_mem s hs t ht)) (hAconj_symp _ (hmax_mem s hs t ht))
  have hG0 : ∀ s ∈ Set.Icc (0 : ℝ) 1, G s 0 = LinearMap.id := by
    intro s hs
    have h1 : min 1 ((1 + s) * 0) = 0 := by simp
    have h2 : max 0 ((1 + s) * 0 - s) = 0 := max_eq_left (by linarith [hs.1])
    ext v; simp [G, h1, h2, hV0, hAconj_0]
  have hG1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, G s 1 = A_conj 1 := by
    intro s hs
    have h1 : min 1 ((1 + s) * 1) = 1 := min_eq_left (by linarith [hs.1])
    have h2 : max 0 ((1 + s) * 1 - s) = 1 := by ring_nf; norm_num
    ext v; simp [G, h1, h2, hV1]
  have hFcont : ContinuousOn (fun p : ℝ × ℝ => (souriauW (G p.1 p.2)).det)
      (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
    continuous_matrix_det.comp_continuousOn (continuousOn_souriauW hGcont fun p hp => hGsymp p.1 hp.1 p.2 hp.2)
  have hFnorm : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖(souriauW (G s t)).det‖ = 1 :=
    fun s hs t ht => norm_det_unitary (souriauW_mem_unitaryGroup (hGsymp s hs t ht))
  have hF0 : ∀ s ∈ Set.Icc (0 : ℝ) 1, (souriauW (G s 0)).det = 1 := fun s hs => by
    rw [hG0 s hs, souriauW_id, Matrix.det_one]
  -- Phase of G s is continuous in s and differs from a fixed constant by 2πℤ, hence constant in s!
  have hphaseG_cont : ContinuousOn (fun s => phaseLiftEnd (fun t => (souriauW (G s t)).det)) (Set.Icc 0 1) :=
    continuousOn_phaseLiftEnd hFcont hFnorm hF0
  have hphaseG_const : phaseLiftEnd (fun t => (souriauW (G 0 t)).det) =
      phaseLiftEnd (fun t => (souriauW (G 1 t)).det) := by
    have hconst := const_of_continuousOn_int zero_le_one
      (f := fun s => (phaseLiftEnd (fun t => (souriauW (G s t)).det) -
        phaseLiftEnd (fun t => (souriauW (G 0 t)).det)) / (2 * Real.pi))
      ((hphaseG_cont.sub continuousOn_const).div_const (2 * Real.pi))
      (fun s hs => by
        have hGs_cont : ContinuousOn (fun t => (souriauW (G s t)).det) (Set.Icc 0 1) :=
          hFcont.comp (continuousOn_const.prod continuousOn_id) fun t ht => ⟨hs, ht⟩
        have hG0_cont : ContinuousOn (fun t => (souriauW (G 0 t)).det) (Set.Icc 0 1) :=
          hFcont.comp (continuousOn_const.prod continuousOn_id) fun t ht =>
            ⟨Set.left_mem_Icc.mpr zero_le_one, ht⟩
        have hexp : Complex.exp ((phaseLiftEnd (fun t => (souriauW (G s t)).det) : ℂ) * Complex.I) =
            Complex.exp ((phaseLiftEnd (fun t => (souriauW (G 0 t)).det) : ℂ) * Complex.I) := by
          rw [exp_phaseLiftEnd hGs_cont (hFnorm s hs) (hF0 s hs),
            exp_phaseLiftEnd hG0_cont (hFnorm 0 (Set.left_mem_Icc.mpr zero_le_one))
              (hF0 0 (Set.left_mem_Icc.mpr zero_le_one)),
            hG1 s hs, hG1 0 (Set.left_mem_Icc.mpr zero_le_one)]
        obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
        have him := congrArg Complex.im hm
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          Complex.add_im, Complex.intCast_re, Complex.intCast_im, Complex.ofReal_mul,
          Complex.ofReal_ofNat, mul_one, mul_zero, add_zero, zero_mul, zero_add] at him
        refine ⟨m, ?_⟩
        have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
        rw [div_eq_iff h2pi]; linarith)
      1 (Set.right_mem_Icc.mpr zero_le_one)
    simp only [sub_self, zero_div] at hconst
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hsub := (div_eq_zero_iff.mp hconst).resolve_right h2pi
    linarith
  -- Compute phaseLiftEnd (G 0) = phaseLiftEnd (V · A_conj)
  have hG0_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, G 0 t = ((V t).toLinearMap.restrictScalars ℝ).comp (A_conj t) := by
    intro t ht
    simp only [G, add_zero, one_mul, sub_zero, min_eq_right ht.2, max_eq_right ht.1]
  -- Compute phaseLiftEnd (G 1) = 4π w + phaseLiftEnd (A_conj)
  have hAconj_fcont : ContinuousOn (fun t => (souriauW (A_conj t)).det) (Set.Icc 0 1) :=
    continuous_matrix_det.comp_continuousOn (continuousOn_souriauW hAconj_cont hAconj_symp)
  have hAconj_fnorm : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖(souriauW (A_conj t)).det‖ = 1 := fun t ht =>
    norm_det_unitary (souriauW_mem_unitaryGroup (hAconj_symp t ht))
  have hAconj_f0 : (souriauW (A_conj 0)).det = 1 := by rw [hAconj_0, souriauW_id, Matrix.det_one]
  obtain ⟨αA, hαA_cont, hαA_0, hαA_exp⟩ := existsUnique_phaseLift hAconj_fcont hAconj_fnorm hAconj_f0
  let αG1 : ℝ → ℝ := fun t =>
    if t ≤ 1 / 2 then 2 * (θ (2 * t) - θ 0) else 4 * Real.pi * (w : ℝ) + αA (2 * t - 1)
  have hαG1_cont : ContinuousOn αG1 (Set.Icc 0 1) := by
    have hunion : Set.Icc (0 : ℝ) 1 = Set.Icc 0 (1 / 2) ∪ Set.Icc (1 / 2) 1 :=
      (Set.Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
    rw [hunion]
    have hL : ContinuousOn αG1 (Set.Icc 0 (1 / 2)) := by
      have hc : ContinuousOn (fun t => 2 * (θ (2 * t) - θ 0)) (Set.Icc 0 (1 / 2)) :=
        continuousOn_const.mul ((hθcont.comp (continuousOn_const.mul continuousOn_id) fun t ht =>
          ⟨by linarith [ht.1], by linarith [ht.2]⟩).sub continuousOn_const)
      exact hc.congr fun t ht => by simp [αG1, ht.2]
    have hR : ContinuousOn αG1 (Set.Icc (1 / 2) 1) := by
      have hc : ContinuousOn (fun t => 4 * Real.pi * (w : ℝ) + αA (2 * t - 1)) (Set.Icc (1 / 2) 1) :=
        continuousOn_const.add (hαA_cont.comp ((continuousOn_const.mul continuousOn_id).sub continuousOn_const)
          fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      refine hc.congr fun t ht => ?_
      unfold αG1
      by_cases hle : t ≤ 1 / 2
      · have heq : t = 1 / 2 := le_antisymm hle ht.1
        subst heq; rw [if_pos le_rfl]; norm_num; linarith [hθw, hαA_0]
      · rw [if_neg hle]
    exact hL.union_of_isClosed hR isClosed_Icc isClosed_Icc
  have hαG1_exp : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Complex.exp ((αG1 t : ℂ) * Complex.I) = (souriauW (G 1 t)).det := by
    intro t ht
    by_cases hle : t ≤ 1 / 2
    · have h2t_mem : 2 * t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith⟩
      have hG1t : G 1 t = (V (2 * t)).toLinearMap.restrictScalars ℝ := by
        have hmin : min 1 ((1 + 1) * t) = 2 * t := by ring_nf; exact min_eq_right (by linarith)
        have hmax : max 0 ((1 + 1) * t - 1) = 0 := max_eq_left (by linarith)
        ext v; simp [G, hmin, hmax, hAconj_0]
      rw [hG1t, det_souriauW_unitary (V (2 * t)) (hVsymp (2 * t) h2t_mem)]
      have hVdet : LinearMap.det (V (2 * t)).toLinearMap =
          LinearMap.det (U (2 * t)).toLinearMap / LinearMap.det U₀.toLinearMap := by
        have hcomp : (V (2 * t)).toLinearMap = (U (2 * t)).toLinearMap.comp U₀.symm.toLinearMap := rfl
        rw [hcomp, LinearMap.det_comp]
        have hinv : LinearMap.det U₀.toLinearMap * LinearMap.det U₀.symm.toLinearMap = 1 := by
          rw [← LinearMap.det_comp]
          have : U₀.toLinearMap.comp U₀.symm.toLinearMap = LinearMap.id := by ext v; simp
          rw [this, LinearMap.det_id]
        have hne : LinearMap.det U₀.toLinearMap ≠ 0 := fun h0 => by rw [h0, zero_mul] at hinv; norm_num at hinv
        rw [eq_div_iff hne]
        calc LinearMap.det (U (2 * t)).toLinearMap * LinearMap.det U₀.symm.toLinearMap *
              LinearMap.det U₀.toLinearMap
            = LinearMap.det (U (2 * t)).toLinearMap *
                (LinearMap.det U₀.toLinearMap * LinearMap.det U₀.symm.toLinearMap) := by ring
          _ = LinearMap.det (U (2 * t)).toLinearMap := by rw [hinv, mul_one]
      rw [hVdet, ← hθexp (2 * t) h2t_mem, ← hθexp 0 (Set.left_mem_Icc.mpr zero_le_one)]
      simp only [αG1, hle, ↓reduceIte]
      rw [← Complex.exp_sub, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    · have h2t_mem : 2 * t - 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [ht.2]⟩
      have hG1t : G 1 t = A_conj (2 * t - 1) := by
        have hmin : min 1 ((1 + 1) * t) = 1 := min_eq_left (by linarith)
        have hmax : max 0 ((1 + 1) * t - 1) = 2 * t - 1 := by ring_nf; exact max_eq_right (by linarith)
        ext v; simp [G, hmin, hmax, hV1]
      rw [hG1t, ← hαA_exp (2 * t - 1) h2t_mem]
      simp only [αG1, hle, ↓reduceIte]
      rw [Complex.ofReal_add, add_mul, Complex.exp_add]
      have h4pi : Complex.exp (((4 * Real.pi * (w : ℝ) : ℝ) : ℂ) * Complex.I) = 1 := by
        have : ((4 * Real.pi * (w : ℝ) : ℝ) : ℂ) * Complex.I = (2 * w : ℤ) * (2 * Real.pi * Complex.I) := by
          push_cast; ring
        rw [this, Complex.exp_int_mul_two_pi_mul_I]
      rw [h4pi, one_mul]
  have hG1_fcont : ContinuousOn (fun t => (souriauW (G 1 t)).det) (Set.Icc 0 1) :=
    hFcont.comp (continuousOn_const.prod continuousOn_id) fun t ht =>
      ⟨Set.right_mem_Icc.mpr zero_le_one, ht⟩
  have hphase_G1 : phaseLiftEnd (fun t => (souriauW (G 1 t)).det) =
      4 * Real.pi * (w : ℝ) + phaseLiftEnd (fun t => (souriauW (A_conj t)).det) := by
    rw [phaseLiftEnd_eq_of_lift hG1_fcont (hFnorm 1 (Set.right_mem_Icc.mpr zero_le_one))
        (hF0 1 (Set.right_mem_Icc.mpr zero_le_one)) hαG1_cont hαG1_exp,
      phaseLiftEnd_eq_of_lift hAconj_fcont hAconj_fnorm hAconj_f0 hαA_cont hαA_exp]
    have hnot : ¬ (1 : ℝ) ≤ 1 / 2 := by norm_num
    simp only [αG1, show (0 : ℝ) ≤ 1 / 2 by norm_num, ↓reduceIte, hnot, sub_self, mul_zero,
      sub_zero, hαA_0]
    norm_num
  have hG0_fcont : ContinuousOn (fun t => (souriauW (G 0 t)).det) (Set.Icc 0 1) :=
    hFcont.comp (continuousOn_const.prod continuousOn_id) fun t ht =>
      ⟨Set.left_mem_Icc.mpr zero_le_one, ht⟩
  have hphase_shift : phaseLiftEnd (fun t => (souriauW (((V t).toLinearMap.restrictScalars ℝ).comp (A_conj t))).det) =
      4 * Real.pi * (w : ℝ) + phaseLiftEnd (fun t => (souriauW (A_conj t)).det) := by
    rw [← phaseLiftEnd_congr hG0_fcont (hFnorm 0 (Set.left_mem_Icc.mpr zero_le_one))
        (hF0 0 (Set.left_mem_Icc.mpr zero_le_one)) (fun t ht => by rw [hG0_eq t ht]),
      hphaseG_const, hphase_G1]
  unfold canonIndexVal
  rw [h1eq, hphase_shift]
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  field_simp [h2pi]
  ring

/-! ### Property (c): Algebraic Cayley local jump and agreement with `CZ.regularIndex` -/

/-- Simultaneous unitary diagonalization of a unitary matrix `W₀` and the restriction of a
Hermitian matrix `H₀` to `ker (W₀ - 1)`. -/
theorem simultaneous_diag_ker {κ : Type*} [Fintype κ] [DecidableEq κ]
    {W₀ H₀ : Matrix κ κ ℂ} (hW₀ : W₀ ∈ Matrix.unitaryGroup κ ℂ) (hH₀ : H₀.IsHermitian) :
    ∃ (Q : Matrix κ κ ℂ) (d : κ → ℂ) (μ : κ → ℝ),
      Q ∈ Matrix.unitaryGroup κ ℂ ∧
      (∀ i, ‖d i‖ = 1) ∧
      Qᴴ * W₀ * Q = Matrix.diagonal d ∧
      (∀ i j, d i = 1 → d j = 1 → (Qᴴ * H₀ * Q) i j = if i = j then (μ i : ℂ) else 0) := by
  -- Step 1: Pick c ∈ S¹ with IsUnit (1 - c • W₀).det so unitaryCayley (c • W₀) is Hermitian
  have hc_ex : ∃ c : ℂ, ‖c‖ = 1 ∧ IsUnit (1 - c • W₀).det := by
    -- Polynomial p(z) = det(1 - z • W₀) has p(0) = 1 ≠ 0, so finite roots, hence misses some point on S¹
    let p : Polynomial ℂ :=
      ∑ σ : Equiv.Perm κ, Polynomial.C ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∏ i : κ, (Polynomial.C ((1 : Matrix κ κ ℂ) (σ i) i) - Polynomial.X * Polynomial.C (W₀ (σ i) i))
    have hp_eval : ∀ z : ℂ, p.eval z = (1 - z • W₀).det := by
      intro z
      simp only [p, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_finset_prod, Polynomial.eval_sub, Polynomial.eval_X, Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Units.smul_def, zsmul_eq_mul]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have hp_ne : p ≠ 0 := by
      intro h0
      have h1 := hp_eval 0
      rw [h0, Polynomial.eval_zero, zero_smul, sub_zero, Matrix.det_one] at h1
      exact zero_ne_one h1
    -- {exp (i k) | k : ℕ} is infinite on S¹
    have hinf : (Set.range (fun k : ℕ => Complex.exp ((k : ℂ) * Complex.I))).Infinite := by
      refine Set.infinite_range_of_injective fun a b hab => ?_
      obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hab
      have him := congrArg Complex.im hm
      simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, Complex.I_re, Complex.I_im,
        Complex.add_im, Complex.intCast_re, Complex.intCast_im, Complex.ofReal_mul,
        Complex.ofReal_ofNat, mul_one, mul_zero, add_zero, zero_mul, zero_add] at him
      by_cases hm0 : m = 0
      · rw [hm0, Int.cast_zero, zero_mul, add_zero] at him
        exact_mod_cast him
      · exfalso
        -- π would be rational: (a - b) = 2 m π
        have hpi_rat : Irrational Real.pi := irrational_pi
        apply hpi_rat
        refine ⟨((a : ℤ) - (b : ℤ)) / (2 * m), ?_⟩
        push_cast
        have hmne : (2 * (m : ℝ)) ≠ 0 := mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr hm0)
        rw [div_eq_iff hmne]
        linarith
    have hroots_fin : {z : ℂ | p.eval z = 0}.Finite :=
      (p.roots.toFinset.finite_toSet).subset fun z hz => by
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp_ne]
        exact hz
    obtain ⟨c, ⟨k, rfl⟩, hc_not_root⟩ := (hinf.diff hroots_fin).nonempty
    refine ⟨Complex.exp ((k : ℂ) * Complex.I), ?_, ?_⟩
    · have : (k : ℂ) * Complex.I = ((k : ℝ) : ℂ) * Complex.I := by push_cast; rfl
      rw [this, Complex.norm_exp_ofReal_mul_I]
    · rw [isUnit_iff_ne_zero, ← hp_eval]
      exact hc_not_root
  obtain ⟨c, hcnorm, hcunit⟩ := hc_ex
  have hcstar : star c * c = 1 := by
    rw [Complex.star_def, Complex.conj_mul', Complex.normSq_eq_norm_sq, hcnorm]; norm_num
  have hcc : c * star c = 1 := by rw [mul_comm]; exact hcstar
  have hcW_unit : c • W₀ ∈ Matrix.unitaryGroup κ ℂ := by
    refine ⟨?_, ?_⟩
    · rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hcstar, one_smul]
      exact hW₀.1
    · rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hcc, one_smul]
      exact hW₀.2
  have hC0 : (unitaryCayley (c • W₀)).IsHermitian := unitaryCayley_isHermitian hcW_unit hcunit
  set V₀ : Matrix κ κ ℂ := (hC0.eigenvectorUnitary : Matrix κ κ ℂ)
  have hV0H : V₀ᴴ * V₀ = 1 := Matrix.mem_unitaryGroup_iff'.mp hC0.eigenvectorUnitary.2
  have hHV0 : V₀ * V₀ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hC0.eigenvectorUnitary.2
  let d : κ → ℂ := fun i => star c * (((hC0.eigenvalues i : ℂ) - Complex.I) /
    ((hC0.eigenvalues i : ℂ) + Complex.I))
  have hV0W : V₀ᴴ * W₀ * V₀ = Matrix.diagonal d := by
    have hcW_eq := (inv_cayley_formula hcW_unit hcunit).2
    have hspec : unitaryCayley (c • W₀) = V₀ * Matrix.diagonal (fun i => (hC0.eigenvalues i : ℂ)) * V₀ᴴ := by
      simpa only [Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_real_eq_id] using
        hC0.spectral_theorem
    have hden_ne : ∀ i, ((hC0.eigenvalues i : ℂ) + Complex.I) ≠ 0 := by
      intro i h0; have := congrArg Complex.im h0; simp at this
    have hHplus : unitaryCayley (c • W₀) + Complex.I • (1 : Matrix κ κ ℂ) =
        V₀ * Matrix.diagonal (fun i => (hC0.eigenvalues i : ℂ) + Complex.I) * V₀ᴴ := by
      have h1 : Complex.I • (1 : Matrix κ κ ℂ) = V₀ * Matrix.diagonal (fun _ => Complex.I) * V₀ᴴ := by
        have : Matrix.diagonal (fun _ : κ => Complex.I) = Complex.I • (1 : Matrix κ κ ℂ) := by
          ext i j; by_cases hij : i = j <;> simp [hij]
        rw [this, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hHV0]
      rw [hspec, h1, ← Matrix.mul_add, ← Matrix.add_mul]
      congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
    have hHminus : unitaryCayley (c • W₀) - Complex.I • (1 : Matrix κ κ ℂ) =
        V₀ * Matrix.diagonal (fun i => (hC0.eigenvalues i : ℂ) - Complex.I) * V₀ᴴ := by
      have h1 : Complex.I • (1 : Matrix κ κ ℂ) = V₀ * Matrix.diagonal (fun _ => Complex.I) * V₀ᴴ := by
        have : Matrix.diagonal (fun _ : κ => Complex.I) = Complex.I • (1 : Matrix κ κ ℂ) := by
          ext i j; by_cases hij : i = j <;> simp [hij]
        rw [this, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hHV0]
      rw [hspec, h1, ← Matrix.mul_sub, ← Matrix.sub_mul]
      congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
    have hHplus_inv : (unitaryCayley (c • W₀) + Complex.I • (1 : Matrix κ κ ℂ))⁻¹ =
        V₀ * Matrix.diagonal (fun i => ((hC0.eigenvalues i : ℂ) + Complex.I)⁻¹) * V₀ᴴ := by
      rw [hHplus]
      apply Matrix.inv_eq_right_inv
      calc (V₀ * Matrix.diagonal _ * V₀ᴴ) * (V₀ * Matrix.diagonal _ * V₀ᴴ)
          = V₀ * (Matrix.diagonal _ * (V₀ᴴ * V₀) * Matrix.diagonal _) * V₀ᴴ := by simp only [Matrix.mul_assoc]
        _ = V₀ * Matrix.diagonal (fun i => ((hC0.eigenvalues i : ℂ) + Complex.I) *
              ((hC0.eigenvalues i : ℂ) + Complex.I)⁻¹) * V₀ᴴ := by
            rw [hV0H, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
        _ = V₀ * Matrix.diagonal (fun _ => (1 : ℂ)) * V₀ᴴ := by
            congr 2; ext i j; by_cases hij : i = j
            · subst hij; simp [mul_inv_cancel₀ (hden_ne i)]
            · simp [hij]
        _ = 1 := by rw [Matrix.diagonal_one, Matrix.mul_one, hHV0]
    have hcW_diag : c • W₀ = V₀ * Matrix.diagonal (fun i => ((hC0.eigenvalues i : ℂ) - Complex.I) /
        ((hC0.eigenvalues i : ℂ) + Complex.I)) * V₀ᴴ := by
      rw [hcW_eq, hHminus, hHplus_inv]
      calc (V₀ * Matrix.diagonal _ * V₀ᴴ) * (V₀ * Matrix.diagonal _ * V₀ᴴ)
          = V₀ * (Matrix.diagonal _ * (V₀ᴴ * V₀) * Matrix.diagonal _) * V₀ᴴ := by simp only [Matrix.mul_assoc]
        _ = V₀ * Matrix.diagonal (fun i => ((hC0.eigenvalues i : ℂ) - Complex.I) /
              ((hC0.eigenvalues i : ℂ) + Complex.I)) * V₀ᴴ := by
            rw [hV0H, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
            simp only [div_eq_mul_inv]
    have hW_diag : W₀ = V₀ * Matrix.diagonal d * V₀ᴴ := by
      have h1 := congrArg (star c • ·) hcW_diag
      rw [smul_smul, hcstar, one_smul, Matrix.mul_smul, Matrix.smul_mul] at h1
      rw [h1]
      congr 2; ext i j; by_cases hij : i = j <;> simp [d, hij]
    rw [hW_diag]
    calc V₀ᴴ * (V₀ * Matrix.diagonal d * V₀ᴴ) * V₀
        = (V₀ᴴ * V₀) * Matrix.diagonal d * (V₀ᴴ * V₀) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal d := by rw [hV0H, Matrix.one_mul, Matrix.mul_one]
  have hd_norm : ∀ i, ‖d i‖ = 1 := by
    intro i
    simp only [d, ← exp_pi_add_two_arctan_mul_I, norm_mul, Complex.norm_conj, hcnorm, one_mul,
      Complex.norm_exp_ofReal_mul_I]
  -- Step 2: Diagonalize the Hermitian submatrix of V₀ᴴ * H₀ * V₀ on I₁ = {i | d i = 1}
  let I₁ := {i : κ // d i = 1}
  let H₁ : Matrix I₁ I₁ ℂ := fun i j => (V₀ᴴ * H₀ * V₀) i.val j.val
  have hH1_herm : H₁.IsHermitian := by
    ext i j
    have hVHV : (V₀ᴴ * H₀ * V₀).IsHermitian := by
      unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hH₀.eq, Matrix.mul_assoc]
    exact congrFun (congrFun hVHV.eq i.val) j.val
  set U₁ : Matrix I₁ I₁ ℂ := (hH1_herm.eigenvectorUnitary : Matrix I₁ I₁ ℂ)
  have hU1H : U₁ᴴ * U₁ = 1 := Matrix.mem_unitaryGroup_iff'.mp hH1_herm.eigenvectorUnitary.2
  have hHU1 : U₁ * U₁ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hH1_herm.eigenvectorUnitary.2
  let V₁ : Matrix κ κ ℂ := fun i j =>
    if hi : d i = 1 then
      if hj : d j = 1 then U₁ ⟨i, hi⟩ ⟨j, hj⟩ else 0
    else if i = j then 1 else 0
  have hV1_unit : V₁ ∈ Matrix.unitaryGroup κ ℂ := by
    have h1 : V₁ᴴ * V₁ = 1 := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
      by_cases hi : d i = 1 <;> by_cases hj : d j = 1
      · have hsum : ∑ k : κ, star (V₁ k i) * V₁ k j =
            ∑ k : I₁, star (U₁ k ⟨i, hi⟩) * U₁ k ⟨j, hj⟩ := by
          rw [← Finset.sum_subtype (Finset.univ.filter fun k => d k = 1) (fun k => by simp)]
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => d k = 1)]
          have hzero : ∑ k ∈ Finset.univ.filter (fun k => ¬ d k = 1), star (V₁ k i) * V₁ k j = 0 :=
            Finset.sum_eq_zero fun k hk => by
              have hnk : ¬ d k = 1 := (Finset.mem_filter.mp hk).2
              have hki : k ≠ i := fun h => hnk (h ▸ hi)
              simp [V₁, hnk, hki]
          rw [hzero, add_zero]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hdk : d k = 1 := (Finset.mem_filter.mp hk).2
          simp [V₁, hdk, hi, hj]
        rw [hsum]
        have h := congrFun (congrFun hU1H ⟨i, hi⟩) ⟨j, hj⟩
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Subtype.mk.injEq] at h
        exact h
      · have hij : i ≠ j := fun h => hj (h ▸ hi)
        rw [if_neg hij]
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hk : d k = 1
        · simp [V₁, hk, hj]
        · have hki : k ≠ i := fun h => hk (h ▸ hi)
          simp [V₁, hk, hki]
      · have hij : i ≠ j := fun h => hi (h ▸ hj)
        rw [if_neg hij]
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hk : d k = 1
        · simp [V₁, hk, hi]
        · have hkj : k ≠ j := fun h => hk (h ▸ hj)
          simp [V₁, hk, hkj]
      · calc ∑ k : κ, star (V₁ k i) * V₁ k j
            = ∑ k : κ, if k = i then (if k = j then (1 : ℂ) else 0) else 0 := by
              refine Finset.sum_congr rfl fun k _ => ?_
              by_cases hk : d k = 1
              · have hki : k ≠ i := fun h => hi (h ▸ hk)
                simp [V₁, hk, hi, hki]
              · by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [V₁, hk, hki, hkj]
          _ = if i = j then 1 else 0 := by simp [Finset.sum_ite_eq']
    exact ⟨h1, Matrix.mul_eq_one_comm.mp h1⟩
  have hV1_comm_d : Matrix.diagonal d * V₁ = V₁ * Matrix.diagonal d := by
    ext i j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hi : d i = 1 <;> by_cases hj : d j = 1
    · rw [hi, hj, one_mul, mul_one]
    · simp [V₁, hi, hj]
    · simp [V₁, hi, hj]
    · by_cases hij : i = j
      · subst hij; simp [V₁, hi]
      · simp [V₁, hi, hij]
  let Q : Matrix κ κ ℂ := V₀ * V₁
  let μ : κ → ℝ := fun i => if hi : d i = 1 then hH1_herm.eigenvalues ⟨i, hi⟩ else 0
  have hQ_unit : Q ∈ Matrix.unitaryGroup κ ℂ := by
    refine ⟨?_, ?_⟩
    · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V₀ᴴ V₀, hV0H,
        Matrix.one_mul, hV1_unit.1]
    · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V₁ V₁ᴴ, hV1_unit.2,
        Matrix.one_mul, hHV0]
  refine ⟨Q, d, μ, hQ_unit, hd_norm, ?_, ?_⟩
  · calc Qᴴ * W₀ * Q = V₁ᴴ * (V₀ᴴ * W₀ * V₀) * V₁ := by simp only [Q, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = V₁ᴴ * Matrix.diagonal d * V₁ := by rw [hV0W]
      _ = V₁ᴴ * (V₁ * Matrix.diagonal d) := by rw [Matrix.mul_assoc, hV1_comm_d]
      _ = Matrix.diagonal d := by rw [← Matrix.mul_assoc, hV1_unit.1, Matrix.one_mul]
  · intro i j hi hj
    have hspec1 : U₁ᴴ * H₁ * U₁ = Matrix.diagonal (fun k => (hH1_herm.eigenvalues k : ℂ)) := by
      have h := hH1_herm.spectral_theorem
      have h' : H₁ = U₁ * Matrix.diagonal (fun k => (hH1_herm.eigenvalues k : ℂ)) * U₁ᴴ := by
        simpa only [Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_real_eq_id] using h
      rw [h']
      calc U₁ᴴ * (U₁ * Matrix.diagonal _ * U₁ᴴ) * U₁
          = (U₁ᴴ * U₁) * Matrix.diagonal _ * (U₁ᴴ * U₁) := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal _ := by rw [hU1H, Matrix.one_mul, Matrix.mul_one]
    have hEntry : (Qᴴ * H₀ * Q) i j = (U₁ᴴ * H₁ * U₁) ⟨i, hi⟩ ⟨j, hj⟩ := by
      have h1 : Qᴴ * H₀ * Q = V₁ᴴ * (V₀ᴴ * H₀ * V₀) * V₁ := by
        simp only [Q, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [h1]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      have hsum1 : ∀ x, ∑ y : κ, star (V₁ y i) * (V₀ᴴ * H₀ * V₀) y x =
          ∑ y : I₁, star (U₁ y ⟨i, hi⟩) * (V₀ᴴ * H₀ * V₀) y.val x := by
        intro x
        rw [← Finset.sum_subtype (Finset.univ.filter fun k => d k = 1) (fun k => by simp)]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => d k = 1)]
        have hz : ∑ y ∈ Finset.univ.filter (fun k => ¬ d k = 1),
            star (V₁ y i) * (V₀ᴴ * H₀ * V₀) y x = 0 :=
          Finset.sum_eq_zero fun y hy => by
            have hny := (Finset.mem_filter.mp hy).2
            have hyi : y ≠ i := fun h => hny (h ▸ hi)
            simp [V₁, hny, hyi]
        rw [hz, add_zero]
        refine Finset.sum_congr rfl fun y hy => ?_
        have hdy := (Finset.mem_filter.mp hy).2
        simp [V₁, hdy, hi]
      simp_rw [hsum1]
      rw [← Finset.sum_subtype (Finset.univ.filter fun k => d k = 1) (fun k => by simp)]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => d k = 1)]
      have hz : ∑ x ∈ Finset.univ.filter (fun k => ¬ d k = 1),
          (∑ y : I₁, star (U₁ y ⟨i, hi⟩) * (V₀ᴴ * H₀ * V₀) y.val x) * V₁ x j = 0 :=
        Finset.sum_eq_zero fun x hx => by
          have hnx := (Finset.mem_filter.mp hx).2
          have hxj : x ≠ j := fun h => hnx (h ▸ hj)
          simp [V₁, hnx, hxj]
      rw [hz, add_zero]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hdx := (Finset.mem_filter.mp hx).2
      simp only [V₁, hdx, hj, ↓reduceDIte, H₁]
    rw [hEntry, hspec1]
    simp only [Matrix.diagonal_apply, Subtype.mk.injEq, μ, hi, ↓reduceDIte]

/-- Sylvester's law of inertia connecting `CZ.signature A t₀ s_val` to the eigenvalues `μ` of
`Qᴴ * souriauVel A t₀ * Q` on `{i | d i = 1}`. -/
theorem signature_eq_eigenvalue_counts {n : ℕ} {A : ℝ → CZ.Mat n}
    (hA : ∀ v, ContDiff ℝ 1 (fun t => A t v))
    (hsymp : ∀ t ∈ Set.Icc (0 : ℝ) 1, CZ.symplectic (A t))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1)
    {s_val : ℤ} (hsig : CZ.signature A t₀ s_val)
    {Q : Matrix (Idx n) (Idx n) ℂ} {d : Idx n → ℂ} {μ : Idx n → ℝ}
    (hQ : Q ∈ Matrix.unitaryGroup (Idx n) ℂ)
    (hWdiag : Qᴴ * souriauW (A t₀) * Q = Matrix.diagonal d)
    (hHdiag : ∀ i j, d i = 1 → d j = 1 →
      (Qᴴ * souriauVel A t₀ * Q) i j = if i = j then (μ i : ℂ) else 0) :
    (∀ i, d i = 1 → μ i ≠ 0) ∧
    (Finset.univ.filter fun i => d i = 1 ∧ 0 < μ i).card -
      ((Finset.univ.filter fun i => d i = 1 ∧ μ i < 0).card : ℤ) = s_val ∧
    ((Finset.univ.filter fun i => d i = 1 ∧ 0 < μ i).card : ℤ) +
      (Finset.univ.filter fun i => d i = 1 ∧ μ i < 0).card =
      (Finset.univ.filter fun i => d i = 1).card := by
  obtain ⟨U, Wsub, hUW, hUpos, hWneg, hs_eq⟩ := hsig
  have hAt₀ := hsymp t₀ ht₀
  have hQH : Qᴴ * Q = 1 := hQ.1
  have hHQ : Q * Qᴴ = 1 := hQ.2
  -- Show that `souriauVel A t₀` gives a real bilinear form on real fixed vectors `theta0 x x`
  have hH_symm_real : ∀ x y : CZ.V n, A t₀ x = x → A t₀ y = y →
      (dotProduct (star (theta0 x x)) ((souriauVel A t₀).mulVec (theta0 y y))).im = 0 := by
    intro x y hAx hAy
    have hH := souriauVel_isHermitian hA hsymp ht₀
    -- `⟨u, H w⟩ = conj ⟨w, H u⟩` since H is Hermitian, AND `⟨u, W'(t₀) w⟩ = ⟨w, W'(t₀) u⟩` since Wᵀ = W!
    have hW'T : (souriauWDeriv A t₀)ᵀ = souriauWDeriv A t₀ := by
      ext α β
      have heq : ∀ s ∈ Set.Icc (0 : ℝ) 1, souriauW (A s) β α = souriauW (A s) α β := fun s hs =>
        congrFun (congrFun (souriauW_transpose (hsymp s hs)) α) β
      have hd1 := (differentiableAt_souriauW_entry hA hAt₀ β α).hasDerivAt.hasDerivWithinAt (s := Set.Icc 0 1)
      have hd2 := (differentiableAt_souriauW_entry hA hAt₀ α β).hasDerivAt.hasDerivWithinAt (s := Set.Icc 0 1)
      have hu := uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1) t₀ ht₀
      exact hu.eq_deriv _ (hd1.congr heq (heq t₀ ht₀)) hd2
    have hfix : ∀ z, A t₀ z = z → (souriauW (A t₀))ᴴ.mulVec (theta0 z z) = theta0 z z := by
      intro z hAz
      have h := (souriauW_mulVec_diag_iff hAt₀ z).mpr hAz
      have h2 := congrArg ((souriauW (A t₀))ᴴ.mulVec) h
      rwa [Matrix.mulVec_mulVec, souriauW_conjTranspose_mul hAt₀, Matrix.one_mulVec] at h2
    have hsimp : ∀ z w, A t₀ z = z → A t₀ w = w →
        dotProduct (star (theta0 z z)) ((souriauVel A t₀).mulVec (theta0 w w)) =
          (-Complex.I) * dotProduct (theta0 z z) ((souriauWDeriv A t₀).mulVec (theta0 w w)) := by
      intro z w hAz hAw
      unfold souriauVel
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec,
        star_theta0_diag]
      congr 1
      have hHT : ((souriauW (A t₀))ᴴ)ᵀ = (souriauW (A t₀))ᴴ := by
        ext α β
        have h := congrFun (congrFun (souriauW_transpose hAt₀) α) β
        simpa only [Matrix.transpose_apply, Matrix.conjTranspose_apply] using congrArg star h
      calc dotProduct (theta0 z z) ((souriauW (A t₀))ᴴ.mulVec ((souriauWDeriv A t₀).mulVec (theta0 w w)))
          = dotProduct (Matrix.vecMul (theta0 z z) (souriauW (A t₀))ᴴ)
              ((souriauWDeriv A t₀).mulVec (theta0 w w)) := Matrix.dotProduct_mulVec _ _ _
        _ = dotProduct (((souriauW (A t₀))ᴴ)ᵀ.mulVec (theta0 z z))
              ((souriauWDeriv A t₀).mulVec (theta0 w w)) := by rw [Matrix.mulVec_transpose]
        _ = dotProduct (theta0 z z) ((souriauWDeriv A t₀).mulVec (theta0 w w)) := by
              rw [hHT, hfix z hAz]
    have hsym : dotProduct (star (theta0 x x)) ((souriauVel A t₀).mulVec (theta0 y y)) =
        dotProduct (star (theta0 y y)) ((souriauVel A t₀).mulVec (theta0 x x)) := by
      rw [hsimp x y hAx hAy, hsimp y x hAy hAx]
      congr 1
      calc dotProduct (theta0 x x) ((souriauWDeriv A t₀).mulVec (theta0 y y))
          = dotProduct (Matrix.vecMul (theta0 x x) (souriauWDeriv A t₀)) (theta0 y y) :=
            Matrix.dotProduct_mulVec _ _ _
        _ = dotProduct ((souriauWDeriv A t₀)ᵀ.mulVec (theta0 x x)) (theta0 y y) := by
            rw [Matrix.mulVec_transpose]
        _ = dotProduct (theta0 y y) ((souriauWDeriv A t₀).mulVec (theta0 x x)) := by
            rw [hW'T, dotProduct_comm]
    have hconj : star (dotProduct (star (theta0 x x)) ((souriauVel A t₀).mulVec (theta0 y y))) =
        dotProduct (star (theta0 y y)) ((souriauVel A t₀).mulVec (theta0 x x)) := by
      calc star (dotProduct (star (theta0 x x)) ((souriauVel A t₀).mulVec (theta0 y y)))
          = dotProduct (star ((souriauVel A t₀).mulVec (theta0 y y))) (theta0 x x) := by
            unfold dotProduct; rw [map_sum]
            refine Finset.sum_congr rfl fun α _ => by simp [star_mul', mul_comm]
        _ = dotProduct (Matrix.vecMul (star (theta0 y y)) (souriauVel A t₀)) (theta0 x x) := by
            congr 1
            ext α
            simp only [Pi.star_apply, Matrix.mulVec, Matrix.vecMul, dotProduct, map_sum, star_mul']
            refine Finset.sum_congr rfl fun β _ => ?_
            have hHij : star (souriauVel A t₀ α β) = souriauVel A t₀ β α :=
              congrFun (congrFun hH.eq β) α
            rw [hHij, mul_comm]
        _ = dotProduct (star (theta0 y y)) ((souriauVel A t₀).mulVec (theta0 x x)) :=
            (Matrix.dotProduct_mulVec _ _ _).symm
    exact Complex.conj_eq_iff_im.mp (hconj.trans hsym.symm)
  -- Map `x ∈ ker(A t₀ - id)` to `Qᴴ *ᵥ theta0 x x` (supported on `{i | d i = 1}`)
  have hsupp : ∀ x : CZ.V n, A t₀ x = x → ∀ i, d i ≠ 1 → (Qᴴ.mulVec (theta0 x x)) i = 0 := by
    intro x hAx i hdi
    have hfix : (souriauW (A t₀)).mulVec (theta0 x x) = theta0 x x :=
      (souriauW_mulVec_diag_iff hAt₀ x).mpr hAx
    have h1 : (Matrix.diagonal d).mulVec (Qᴴ.mulVec (theta0 x x)) = Qᴴ.mulVec (theta0 x x) := by
      rw [← hWdiag, Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mul_assoc Q, hHQ,
        Matrix.mul_one, ← Matrix.mulVec_mulVec, hfix]
    have hi := congrFun h1 i
    simp only [Matrix.mulVec_diagonal] at hi
    have hsub : (d i - 1) * (Qᴴ.mulVec (theta0 x x)) i = 0 := by linear_combination hi
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hdi)
  -- Complex linear map `Φ : (CZ.V n × CZ.V n) →ₗ[ℝ] (Idx n → ℂ)` sends `(x, y) ↦ Qᴴ *ᵥ (theta0 x x + i theta0 y y)`
  -- Better: define the complex subspace `K_sub` = `{v : Idx n → ℂ | ∀ i, d i ≠ 1 → v i = 0}`
  -- and `U_C`, `W_C` as ℂ-submodules of `Idx n → ℂ`!
  let liftC : Submodule ℝ (CZ.V n) → Submodule ℂ (Idx n → ℂ) := fun M =>
    { carrier := {v | ∃ x ∈ M, ∃ y ∈ M, v = Qᴴ.mulVec (theta0 x x + Complex.I • theta0 y y)}
      zero_mem' := ⟨0, M.zero_mem, 0, M.zero_mem, by
        have h0 : theta0 (0 : CZ.V n) 0 = 0 := by ext α; simp [theta0_diag]
        simp [h0]⟩
      add_mem' := by
        rintro _ _ ⟨x₁, hx₁, y₁, hy₁, rfl⟩ ⟨x₂, hx₂, y₂, hy₂, rfl⟩
        refine ⟨x₁ + x₂, M.add_mem hx₁ hx₂, y₁ + y₂, M.add_mem hy₁ hy₂, ?_⟩
        rw [theta0_add, theta0_add, smul_add, ← Matrix.mulVec_add]
        congr 1; ext α; simp; ring
      smul_mem' := by
        rintro z _ ⟨x, hx, y, hy, rfl⟩
        refine ⟨z.re • x - z.im • y, M.sub_mem (M.smul_mem _ hx) (M.smul_mem _ hy),
          z.im • x + z.re • y, M.add_mem (M.smul_mem _ hx) (M.smul_mem _ hy), ?_⟩
        rw [← Matrix.mulVec_smul]
        congr 1
        ext α
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, theta0_diag, map_sub, map_add,
          map_smul, Pi.sub_apply]
        have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
        have hz : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
        conv_lhs => rw [hz]
        push_cast
        linear_combination (-(2 * toRealVec n y α * z.im : ℂ)) * hI }
  have hfinrank_liftC : ∀ M : Submodule ℝ (CZ.V n),
      Module.finrank ℂ (liftC M) = Module.finrank ℝ M := by
    intro M
    -- Real dimension of `liftC M` is `2 * finrank ℂ (liftC M)` AND `liftC M ≃ₗ[ℝ] M × M`!
    let e : (M × M) ≃ₗ[ℝ] liftC M :=
      { toFun := fun p => ⟨Qᴴ.mulVec (theta0 p.1.val p.1.val + Complex.I • theta0 p.2.val p.2.val),
          ⟨p.1.val, p.1.2, p.2.val, p.2.2, rfl⟩⟩
        map_add' := fun p q => by
          apply Subtype.ext
          change Qᴴ.mulVec _ = Qᴴ.mulVec _ + Qᴴ.mulVec _
          rw [← Matrix.mulVec_add]; congr 1
          ext α; simp only [Submodule.coe_add, theta0_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        map_smul' := fun r p => by
          apply Subtype.ext
          change Qᴴ.mulVec _ = r • Qᴴ.mulVec _
          rw [← Matrix.mulVec_smul]
          congr 1; ext α
          simp only [Submodule.coe_smul_of_tower, theta0_smul_real, Pi.add_apply, Pi.smul_apply,
            Complex.real_smul, smul_eq_mul]
          ring
        invFun := fun v =>
          let w := Q.mulVec v.val
          let x : CZ.V n := (toRealVec n).symm (fun α => (2⁻¹ : ℝ) * (w α).re)
          let y : CZ.V n := (toRealVec n).symm (fun α => (2⁻¹ : ℝ) * (w α).im)
          have hxy : x ∈ M ∧ y ∈ M := by
            obtain ⟨x', hx', y', hy', hv⟩ := v.2
            have hw : w = theta0 x' x' + Complex.I • theta0 y' y' := by
              simp only [w, hv, Matrix.mulVec_mulVec, hHQ, Matrix.one_mulVec]
            have hxx : x = x' := by
              apply (toRealVec n).injective; ext α
              simp only [x, LinearEquiv.apply_symm_apply, hw, Pi.add_apply, Pi.smul_apply,
                smul_eq_mul, theta0_diag, Complex.add_re, Complex.ofReal_re, Complex.I_mul_re,
                Complex.ofReal_im, sub_zero]
              ring
            have hyy : y = y' := by
              apply (toRealVec n).injective; ext α
              simp only [y, LinearEquiv.apply_symm_apply, hw, Pi.add_apply, Pi.smul_apply,
                smul_eq_mul, theta0_diag, Complex.add_im, Complex.ofReal_im, Complex.I_mul_im,
                Complex.ofReal_re, zero_add]
              ring
            exact ⟨hxx ▸ hx', hyy ▸ hy'⟩
          (⟨x, hxy.1⟩, ⟨y, hxy.2⟩)
        left_inv := fun ⟨⟨x', hx'⟩, ⟨y', hy'⟩⟩ => by
          apply Prod.ext <;> apply Subtype.ext
          · apply (toRealVec n).injective; ext α
            simp only [LinearEquiv.apply_symm_apply, Matrix.mulVec_mulVec, hHQ, Matrix.one_mulVec,
              Pi.add_apply, Pi.smul_apply, smul_eq_mul, theta0_diag, Complex.add_re,
              Complex.ofReal_re, Complex.I_mul_re, Complex.ofReal_im, sub_zero]
            ring
          · apply (toRealVec n).injective; ext α
            simp only [LinearEquiv.apply_symm_apply, Matrix.mulVec_mulVec, hHQ, Matrix.one_mulVec,
              Pi.add_apply, Pi.smul_apply, smul_eq_mul, theta0_diag, Complex.add_im,
              Complex.ofReal_im, Complex.I_mul_im, Complex.ofReal_re, zero_add]
            ring
        right_inv := fun v => by
          apply Subtype.ext
          obtain ⟨x', hx', y', hy', hv⟩ := v.2
          have hw : Q.mulVec v.val = theta0 x' x' + Complex.I • theta0 y' y' := by
            rw [hv, Matrix.mulVec_mulVec, hHQ, Matrix.one_mulVec]
          rw [hv]
          congr 1; ext α
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, theta0_diag,
            LinearEquiv.apply_symm_apply, hw, Complex.add_re, Complex.ofReal_re, Complex.I_mul_re,
            Complex.ofReal_im, sub_zero, Complex.add_im, Complex.I_mul_im, zero_add]
          ring }
    have hreal_dim : Module.finrank ℝ (liftC M) = 2 * Module.finrank ℝ M := by
      rw [← e.finrank_eq, Module.finrank_prod, two_mul]
    have hcmplx_dim : Module.finrank ℝ (liftC M) = 2 * Module.finrank ℂ (liftC M) := by
      have h := Module.finrank_mul_finrank ℝ ℂ (liftC M)
      rw [Complex.finrank_real_complex] at h
      exact h.symm
    omega
  -- Quadratic form of `Qᴴ * souriauVel A t₀ * Q` on `v = Qᴴ *ᵥ (theta0 x x + i theta0 y y)`
  have hquad_eval : ∀ x y : CZ.V n, A t₀ x = x → A t₀ y = y →
      let v := Qᴴ.mulVec (theta0 x x + Complex.I • theta0 y y)
      (∑ i ∈ Finset.univ.filter fun i => d i = 1, μ i * Complex.normSq (v i)) =
        4 * (CZ.std x (deriv (fun s => A s x) t₀) + CZ.std y (deriv (fun s => A s y) t₀)) := by
    intro x y hAx hAy v
    have hv_supp : ∀ i, d i ≠ 1 → v i = 0 := by
      intro i hdi
      simp only [v, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
        hsupp x hAx i hdi, hsupp y hAy i hdi, smul_zero, add_zero]
    have hlhs : dotProduct (star v) ((Qᴴ * souriauVel A t₀ * Q).mulVec v) =
        ((∑ i ∈ Finset.univ.filter fun i => d i = 1, μ i * Complex.normSq (v i) : ℝ) : ℂ) := by
      unfold dotProduct
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => d i = 1)]
      have hz1 : ∑ i ∈ Finset.univ.filter (fun i => ¬ d i = 1),
          star v i * (Qᴴ * souriauVel A t₀ * Q).mulVec v i = 0 :=
        Finset.sum_eq_zero fun i hi => by
          rw [Pi.star_apply, hv_supp i (Finset.mem_filter.mp hi).2, star_zero, zero_mul]
      rw [hz1, add_zero, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hdi : d i = 1 := (Finset.mem_filter.mp hi).2
      have hrow : (Qᴴ * souriauVel A t₀ * Q).mulVec v i = (μ i : ℂ) * v i := by
        simp only [Matrix.mulVec, dotProduct]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => d j = 1)]
        have hz2 : ∑ j ∈ Finset.univ.filter (fun j => ¬ d j = 1),
            (Qᴴ * souriauVel A t₀ * Q) i j * v j = 0 :=
          Finset.sum_eq_zero fun j hj => by
            rw [hv_supp j (Finset.mem_filter.mp hj).2, mul_zero]
        rw [hz2, add_zero]
        calc ∑ j ∈ Finset.univ.filter (fun j => d j = 1), (Qᴴ * souriauVel A t₀ * Q) i j * v j
            = ∑ j ∈ Finset.univ.filter (fun j => d j = 1), if i = j then (μ i : ℂ) * v j else 0 :=
              Finset.sum_congr rfl fun j hj => by
                rw [hHdiag i j hdi (Finset.mem_filter.mp hj).2]
                split_ifs <;> simp
          _ = (μ i : ℂ) * v i := by simp [Finset.sum_ite_eq, hi]
      rw [hrow, Pi.star_apply, Complex.ofReal_mul]
      have hns : star (v i) * v i = (Complex.normSq (v i) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul']
      calc star (v i) * ((μ i : ℂ) * v i) = (μ i : ℂ) * (star (v i) * v i) := by ring
        _ = (μ i : ℂ) * (Complex.normSq (v i) : ℂ) := by rw [hns]
    have hrhs : dotProduct (star v) ((Qᴴ * souriauVel A t₀ * Q).mulVec v) =
        dotProduct (star (theta0 x x + Complex.I • theta0 y y))
          ((souriauVel A t₀).mulVec (theta0 x x + Complex.I • theta0 y y)) := by
      have hQv : Q.mulVec v = theta0 x x + Complex.I • theta0 y y := by
        simp only [v, Matrix.mulVec_mulVec, hHQ, Matrix.one_mulVec]
      have hstarQv : star (Q.mulVec v) = Matrix.vecMul (star v) Qᴴ := by
        ext α
        simp only [Pi.star_apply, Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply,
          map_sum, star_mul', mul_comm]
      rw [← hQv, hstarQv, Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.mul_assoc]
    have hexpand : (dotProduct (star (theta0 x x + Complex.I • theta0 y y))
        ((souriauVel A t₀).mulVec (theta0 x x + Complex.I • theta0 y y))).re =
        4 * (CZ.std x (deriv (fun s => A s x) t₀) + CZ.std y (deriv (fun s => A s y) t₀)) := by
      have hH := souriauVel_isHermitian hA hsymp ht₀
      set u := theta0 x x
      set w := theta0 y y
      set H := souriauVel A t₀
      rw [star_add, star_smul, Complex.star_def, Complex.conj_I, Matrix.mulVec_add,
        Matrix.mulVec_smul, dotProduct_add, add_dotProduct, add_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul]
      simp only [smul_eq_mul, neg_mul, Complex.add_re, Complex.neg_re, Complex.I_mul_re,
        Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, neg_neg]
      rw [souriauVel_quad_eq_four_std hA hsymp ht₀ hAx,
        souriauVel_quad_eq_four_std hA hsymp ht₀ hAy,
        hH_symm_real x y hAx hAy, hH_symm_real y x hAy hAx]
      simp only [Complex.ofReal_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
        sub_zero, add_zero]
      ring
    have hre := congrArg Complex.re (hlhs.symm.trans hrhs)
    rwa [Complex.ofReal_re, hexpand] at hre
  -- Bound finrank U ≤ #pos and finrank Wsub ≤ #neg using injective projections!
  let Ipos := Finset.univ.filter fun i : Idx n => d i = 1 ∧ 0 < μ i
  let Ineg := Finset.univ.filter fun i : Idx n => d i = 1 ∧ μ i < 0
  let Iker := Finset.univ.filter fun i : Idx n => d i = 1
  have hU_le : Module.finrank ℝ U ≤ Ipos.card := by
    rw [← hfinrank_liftC U]
    let proj : liftC U →ₗ[ℂ] (Ipos → ℂ) :=
      { toFun := fun v i => v.val i.val
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective proj := by
      intro v₁ v₂ hEq
      apply sub_eq_zero.mp
      set v := v₁ - v₂
      have hv_proj : ∀ i ∈ Ipos, v.val i = 0 := fun i hi => by
        have := congrFun hEq ⟨i, hi⟩
        exact sub_eq_zero.mpr this
      obtain ⟨x, hx, y, hy, hv_eq⟩ := v.2
      have hxker : A t₀ x = x := by
        have hmem : x ∈ LinearMap.ker (A t₀ - LinearMap.id) := hUW ▸ Submodule.mem_sup_left hx
        exact sub_eq_zero.mp (LinearMap.mem_ker.mp hmem)
      have hyker : A t₀ y = y := by
        have hmem : y ∈ LinearMap.ker (A t₀ - LinearMap.id) := hUW ▸ Submodule.mem_sup_left hy
        exact sub_eq_zero.mp (LinearMap.mem_ker.mp hmem)
      have hquad := hquad_eval x y hxker hyker
      rw [← hv_eq] at hquad
      have hle0 : ∑ i ∈ Iker, μ i * Complex.normSq (v.val i) ≤ 0 := by
        refine Finset.sum_nonpos fun i hi => ?_
        have hdi : d i = 1 := (Finset.mem_filter.mp hi).2
        by_cases hμ : 0 < μ i
        · have hi_pos : i ∈ Ipos := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hdi, hμ⟩
          rw [hv_proj i hi_pos, map_zero, mul_zero]
        · exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hμ) (Complex.normSq_nonneg _)
      have hx0 : x = 0 := by
        by_contra hxne
        have h1 : 0 < CZ.std x (deriv (fun s => A s x) t₀) := hUpos x hx hxne
        have h2 : 0 ≤ CZ.std y (deriv (fun s => A s y) t₀) := by
          by_cases hyne : y = 0
          · subst hyne; simp [CZ.std]
          · exact (hUpos y hy hyne).le
        linarith
      have hy0 : y = 0 := by
        by_contra hyne
        have h1 : 0 < CZ.std y (deriv (fun s => A s y) t₀) := hUpos y hy hyne
        rw [hx0] at hquad
        have hstd0 : CZ.std (0 : CZ.V n) (deriv (fun s => A s 0) t₀) = 0 := by simp [CZ.std]
        rw [hstd0, zero_add] at hquad
        linarith
      apply Subtype.ext
      rw [hv_eq, hx0, hy0]
      have h0 : theta0 (0 : CZ.V n) 0 = 0 := by ext α; simp [theta0_diag]
      simp [h0]
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rwa [Module.finrank_pi_fintype, Fintype.card_coe] at hle
  have hW_le : Module.finrank ℝ Wsub ≤ Ineg.card := by
    rw [← hfinrank_liftC Wsub]
    let proj : liftC Wsub →ₗ[ℂ] (Ineg → ℂ) :=
      { toFun := fun v i => v.val i.val
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective proj := by
      intro v₁ v₂ hEq
      apply sub_eq_zero.mp
      set v := v₁ - v₂
      have hv_proj : ∀ i ∈ Ineg, v.val i = 0 := fun i hi => by
        have := congrFun hEq ⟨i, hi⟩
        exact sub_eq_zero.mpr this
      obtain ⟨x, hx, y, hy, hv_eq⟩ := v.2
      have hxker : A t₀ x = x := by
        have hmem : x ∈ LinearMap.ker (A t₀ - LinearMap.id) := hUW ▸ Submodule.mem_sup_right hx
        exact sub_eq_zero.mp (LinearMap.mem_ker.mp hmem)
      have hyker : A t₀ y = y := by
        have hmem : y ∈ LinearMap.ker (A t₀ - LinearMap.id) := hUW ▸ Submodule.mem_sup_right hy
        exact sub_eq_zero.mp (LinearMap.mem_ker.mp hmem)
      have hquad := hquad_eval x y hxker hyker
      rw [← hv_eq] at hquad
      have hge0 : 0 ≤ ∑ i ∈ Iker, μ i * Complex.normSq (v.val i) := by
        refine Finset.sum_nonneg fun i hi => ?_
        have hdi : d i = 1 := (Finset.mem_filter.mp hi).2
        by_cases hμ : μ i < 0
        · have hi_neg : i ∈ Ineg := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hdi, hμ⟩
          rw [hv_proj i hi_neg, map_zero, mul_zero]
        · exact mul_nonneg (le_of_not_gt hμ) (Complex.normSq_nonneg _)
      have hx0 : x = 0 := by
        by_contra hxne
        have h1 : CZ.std x (deriv (fun s => A s x) t₀) < 0 := hWneg x hx hxne
        have h2 : CZ.std y (deriv (fun s => A s y) t₀) ≤ 0 := by
          by_cases hyne : y = 0
          · subst hyne; simp [CZ.std]
          · exact (hWneg y hy hyne).le
        linarith
      have hy0 : y = 0 := by
        by_contra hyne
        have h1 : CZ.std y (deriv (fun s => A s y) t₀) < 0 := hWneg y hy hyne
        rw [hx0] at hquad
        have hstd0 : CZ.std (0 : CZ.V n) (deriv (fun s => A s 0) t₀) = 0 := by simp [CZ.std]
        rw [hstd0, zero_add] at hquad
        linarith
      apply Subtype.ext
      rw [hv_eq, hx0, hy0]
      have h0 : theta0 (0 : CZ.V n) 0 = 0 := by ext α; simp [theta0_diag]
      simp [h0]
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rwa [Module.finrank_pi_fintype, Fintype.card_coe] at hle
  -- Also `finrank ℝ (ker (A t₀ - id)) = Iker.card` via `liftC (ker (A t₀ - id)) ≃ₗ[ℂ] (Iker → ℂ)`!
  have hker_dim : Module.finrank ℝ (LinearMap.ker (A t₀ - LinearMap.id)) = Iker.card := by
    rw [← hfinrank_liftC (LinearMap.ker (A t₀ - LinearMap.id))]
    let e : liftC (LinearMap.ker (A t₀ - LinearMap.id)) ≃ₗ[ℂ] (Iker → ℂ) :=
      { toFun := fun v i => v.val i.val
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun f =>
          let w : Idx n → ℂ := fun i => if hi : i ∈ Iker then f ⟨i, hi⟩ else 0
          have hw_fix : (souriauW (A t₀)).mulVec (Q.mulVec w) = Q.mulVec w := by
            have h1 : (Matrix.diagonal d).mulVec w = w := by
              ext i
              simp only [Matrix.mulVec_diagonal, w]
              by_cases hi : i ∈ Iker
              · have hdi : d i = 1 := (Finset.mem_filter.mp hi).2
                simp [hi, hdi]
              · simp [hi]
            have h2 := congrArg (Q.mulVec) h1
            rw [← hWdiag, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
              ← Matrix.mul_assoc Q Qᴴ, hHQ, Matrix.one_mul] at h2
            simpa only [Matrix.mulVec_mulVec] using h2
          have hw_mem : w ∈ liftC (LinearMap.ker (A t₀ - LinearMap.id)) := by
            obtain ⟨x, y, hAx, hAy, hQw⟩ := (souriauW_fixed_iff hAt₀ (Q.mulVec w)).mp hw_fix
            refine ⟨x, LinearMap.mem_ker.mpr (sub_eq_zero.mpr hAx),
              y, LinearMap.mem_ker.mpr (sub_eq_zero.mpr hAy), ?_⟩
            have := congrArg (Qᴴ.mulVec) hQw
            rwa [Matrix.mulVec_mulVec, hQH, Matrix.one_mulVec] at this
          ⟨w, hw_mem⟩
        left_inv := fun v => by
          apply Subtype.ext; ext i
          obtain ⟨x, hx, y, hy, hv⟩ := v.2
          have hAx : A t₀ x = x := sub_eq_zero.mp (LinearMap.mem_ker.mp hx)
          have hAy : A t₀ y = y := sub_eq_zero.mp (LinearMap.mem_ker.mp hy)
          by_cases hi : i ∈ Iker
          · simp [hi]
          · have hdi : d i ≠ 1 := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
            simp only [hi, ↓reduceDIte, hv, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
              Pi.smul_apply, hsupp x hAx i hdi, hsupp y hAy i hdi, smul_zero, add_zero]
        right_inv := fun f => by ext ⟨i, hi⟩; simp [hi] }
    rw [e.finrank_eq, Module.finrank_pi_fintype, Fintype.card_coe]
  have hdisj : Disjoint Ipos Ineg := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    have h1 := (Finset.mem_filter.mp hi1).2.2
    have h2 := (Finset.mem_filter.mp hi2).2.2
    linarith
  have hsub_union : Ipos ∪ Ineg ⊆ Iker := by
    intro i hi
    rcases Finset.mem_union.mp hi with h1 | h2
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp h1).2.1⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp h2).2.1⟩
  have hcard_le : Ipos.card + Ineg.card ≤ Iker.card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hsub_union
  have hker_le_sum : Iker.card ≤ Module.finrank ℝ U + Module.finrank ℝ Wsub := by
    rw [← hker_dim, ← hUW]
    exact Submodule.finrank_sup_le U Wsub
  have hU_eq : Module.finrank ℝ U = Ipos.card := by omega
  have hW_eq : Module.finrank ℝ Wsub = Ineg.card := by omega
  have hsum_eq : Ipos.card + Ineg.card = Iker.card := by omega
  refine ⟨?_, ?_, by exact_mod_cast hsum_eq⟩
  · intro i hdi hμ0
    have hmem_ker : i ∈ Iker := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hdi⟩
    have hunion_eq : Ipos ∪ Ineg = Iker :=
      Finset.eq_of_subset_of_card_le hsub_union (by rw [Finset.card_union_of_disjoint hdisj, hsum_eq])
    rw [← hunion_eq] at hmem_ker
    rcases Finset.mem_union.mp hmem_ker with h1 | h2
    · linarith [(Finset.mem_filter.mp h1).2.2]
    · linarith [(Finset.mem_filter.mp h2).2.2]
  · rw [hs_eq, hU_eq, hW_eq]

/-- Algebraic Cayley inverse `(1 + i B)(1 - i B)⁻¹` is unitary whenever `B` is Hermitian. -/
theorem cayley_unitary_of_hermitian {κ : Type*} [Fintype κ] [DecidableEq κ]
    {B : Matrix κ κ ℂ} (hB : B.IsHermitian) :
    IsUnit (1 - Complex.I • B).det ∧
      ((1 + Complex.I • B) * (1 - Complex.I • B)⁻¹) ∈ Matrix.unitaryGroup κ ℂ := by
  have hunit : IsUnit (1 - Complex.I • B).det := by
    rw [isUnit_iff_ne_zero]
    intro hdet
    obtain ⟨v, hv0, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hdp : dotProduct (star v) ((1 - Complex.I • B).mulVec v) = 0 := by rw [hMv, dotProduct_zero]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul] at hdp
    have hBv_real : (dotProduct (star v) (B.mulVec v)).im = 0 := by
      have hconj : star (dotProduct (star v) (B.mulVec v)) = dotProduct (star v) (B.mulVec v) := by
        calc star (dotProduct (star v) (B.mulVec v))
            = dotProduct (star (B.mulVec v)) v := by
              unfold dotProduct; rw [map_sum]
              refine Finset.sum_congr rfl fun i _ => by simp [star_mul', mul_comm]
          _ = dotProduct (Matrix.vecMul (star v) B) v := by
              congr 1; ext i
              simp only [Pi.star_apply, Matrix.mulVec, Matrix.vecMul, dotProduct, map_sum, star_mul']
              refine Finset.sum_congr rfl fun j _ => ?_
              have hBij : star (B i j) = B j i := congrFun (congrFun hB.eq j) i
              rw [hBij, mul_comm]
          _ = dotProduct (star v) (B.mulVec v) := (Matrix.dotProduct_mulVec _ _ _).symm
      exact Complex.conj_eq_iff_im.mp hconj
    have hre := congrArg Complex.re hdp
    rw [Complex.zero_re, Complex.sub_re, Complex.I_mul_re, hBv_real, sub_zero] at hre
    have hv_sum : (dotProduct (star v) v).re = ∑ i : κ, Complex.normSq (v i) := by
      unfold dotProduct; rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => by
        simp only [Pi.star_apply, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
          Complex.normSq_apply]; ring
    rw [hv_sum] at hre
    apply hv0; ext i
    have hi : Complex.normSq (v i) = 0 := by
      have hle := Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (v j)) (Finset.mem_univ i)
      linarith [Complex.normSq_nonneg (v i)]
    exact Complex.normSq_eq_zero.mp hi
  refine ⟨hunit, ?_⟩
  have hinv_r := Matrix.mul_nonsing_inv _ hunit
  have hinv_l := Matrix.nonsing_inv_mul _ hunit
  have hcomm : (1 + Complex.I • B) * (1 - Complex.I • B)⁻¹ = (1 - Complex.I • B)⁻¹ * (1 + Complex.I • B) := by
    have h1 : (1 - Complex.I • B) * (1 + Complex.I • B) = (1 + Complex.I • B) * (1 - Complex.I • B) := by
      noncomm_ring
    calc (1 + Complex.I • B) * (1 - Complex.I • B)⁻¹
        = (1 - Complex.I • B)⁻¹ * ((1 - Complex.I • B) * (1 + Complex.I • B)) * (1 - Complex.I • B)⁻¹ := by
          rw [← Matrix.mul_assoc, hinv_l, Matrix.one_mul]
      _ = (1 - Complex.I • B)⁻¹ * ((1 + Complex.I • B) * (1 - Complex.I • B)) * (1 - Complex.I • B)⁻¹ := by
          rw [h1]
      _ = (1 - Complex.I • B)⁻¹ * (1 + Complex.I • B) := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, hinv_r, Matrix.mul_one]
  have haddH : (1 + Complex.I • B)ᴴ = 1 - Complex.I • B := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hB.eq,
      Complex.star_def, Complex.conj_I, neg_smul, sub_eq_add_neg]
  have hsubH : (1 - Complex.I • B)ᴴ = 1 + Complex.I • B := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hB.eq,
      Complex.star_def, Complex.conj_I, neg_smul, sub_neg_eq_add]
  have hunit_add : IsUnit (1 + Complex.I • B).det := by
    rw [← hsubH, Matrix.det_conjTranspose, isUnit_iff_ne_zero]
    exact star_ne_zero.mpr (isUnit_iff_ne_zero.mp hunit)
  have hinvH : ((1 - Complex.I • B)⁻¹)ᴴ = (1 + Complex.I • B)⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [← hsubH, ← Matrix.conjTranspose_mul, hinv_l, Matrix.conjTranspose_one]
  have hU1 : ((1 + Complex.I • B) * (1 - Complex.I • B)⁻¹)ᴴ *
      ((1 + Complex.I • B) * (1 - Complex.I • B)⁻¹) = 1 := by
    rw [Matrix.conjTranspose_mul, hinvH, haddH, Matrix.mul_assoc, ← Matrix.mul_assoc (1 - Complex.I • B),
      ← hcomm, Matrix.mul_assoc (1 - Complex.I • B), hinv_r, Matrix.mul_one,
      Matrix.nonsing_inv_mul _ hunit_add]
  exact ⟨hU1, Matrix.mul_eq_one_comm.mp hU1⟩

/-- **Local jump theorem** for `N(t) = (α(t) - angleSum (W(t))) / (2 π)` around a crossing `t₀`. -/
theorem local_jump_at_crossing {n : ℕ} {A : ℝ → CZ.Mat n}
    (hA : ∀ v, ContDiff ℝ 1 (fun t => A t v))
    (hsymp : ∀ t ∈ Set.Icc (0 : ℝ) 1, CZ.symplectic (A t))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1)
    {s_val : ℤ} (hsig : CZ.signature A t₀ s_val)
    {α : ℝ → ℝ} (hα_cont : ContinuousOn α (Set.Icc 0 1))
    (hα_exp : ∀ t ∈ Set.Icc (0 : ℝ) 1, Complex.exp ((α t : ℂ) * Complex.I) = (souriauW (A t)).det) :
    ∃ δ > (0 : ℝ),
      (∀ t ∈ Set.Icc (0 : ℝ) 1, t ≠ t₀ → |t - t₀| ≤ δ → ¬ CZ.crossing A t) ∧
      (t₀ = 0 → A 0 = LinearMap.id → α 0 = 0 → ∀ t ∈ Set.Ioc (0 : ℝ) (min 1 δ),
        (α t - angleSum (souriauW (A t))) / (2 * Real.pi) =
          ((s_val : ℝ) - 2 * (n : ℝ)) / 2) ∧
      (0 < t₀ → t₀ < 1 →
        ∀ t₁ ∈ Set.Ico (max 0 (t₀ - δ)) t₀, ∀ t₂ ∈ Set.Ioc t₀ (min 1 (t₀ + δ)),
          (α t₂ - angleSum (souriauW (A t₂))) / (2 * Real.pi) -
            (α t₁ - angleSum (souriauW (A t₁))) / (2 * Real.pi) = s_val) := by
  have hAt₀ := hsymp t₀ ht₀
  have hW₀ := souriauW_mem_unitaryGroup hAt₀
  have hH₀ := souriauVel_isHermitian hA hsymp ht₀
  obtain ⟨Q, d, μ, hQ, hd_norm, hWdiag, hHdiag⟩ := simultaneous_diag_ker hW₀ hH₀
  obtain ⟨hμ_ne0, hsig_cnt, hcard_sum⟩ := signature_eq_eigenvalue_counts hA hsymp ht₀ hsig hQ hWdiag hHdiag
  let Wtilde : ℝ → Matrix (Idx n) (Idx n) ℂ := fun t => Qᴴ * souriauW (A t) * Q
  have hWt_unit : ∀ t ∈ Set.Icc (0 : ℝ) 1, Wtilde t ∈ Matrix.unitaryGroup (Idx n) ℂ := by
    intro t ht
    have hWt := souriauW_mem_unitaryGroup (hsymp t ht)
    refine ⟨?_, ?_⟩
    · simp only [Wtilde, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      calc Qᴴ * ((souriauW (A t))ᴴ * ((Q * Qᴴ) * (souriauW (A t) * Q)))
          = Qᴴ * (((souriauW (A t))ᴴ * souriauW (A t)) * Q) := by rw [hQ.2, Matrix.one_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hWt.1, Matrix.one_mul, hQ.1]
    · simp only [Wtilde, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      calc Qᴴ * (souriauW (A t) * ((Q * Qᴴ) * ((souriauW (A t))ᴴ * Q)))
          = Qᴴ * ((souriauW (A t) * (souriauW (A t))ᴴ) * Q) := by rw [hQ.2, Matrix.one_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hWt.2, Matrix.one_mul, hQ.1]
  have hWt_det : ∀ t, (Wtilde t).det = (souriauW (A t)).det := by
    intro t
    have hQQ : Qᴴ.det * Q.det = 1 := by rw [← Matrix.det_mul, hQ.1, Matrix.det_one]
    rw [Matrix.det_mul, Matrix.det_mul]
    calc Qᴴ.det * (souriauW (A t)).det * Q.det
        = (Qᴴ.det * Q.det) * (souriauW (A t)).det := by ring
      _ = (souriauW (A t)).det := by rw [hQQ, one_mul]
  have hWt_angle : ∀ t ∈ Set.Icc (0 : ℝ) 1, ¬ CZ.crossing A t →
      angleSum (Wtilde t) = angleSum (souriauW (A t)) := by
    intro t ht hno
    have hunit : IsUnit (1 - souriauW (A t)).det :=
      (souriauW_one_sub_isUnit_iff (hsymp t ht)).mpr fun ⟨v, hv0, hv⟩ => hno ⟨v, hv0, hv⟩
    have hQHm : Qᴴ ∈ Matrix.unitaryGroup (Idx n) ℂ := ⟨by rw [Matrix.conjTranspose_conjTranspose]; exact hQ.2,
      by rw [Matrix.conjTranspose_conjTranspose]; exact hQ.1⟩
    simpa only [Wtilde, Matrix.conjTranspose_conjTranspose] using angleSum_conj_unitary hQHm hunit
  -- Relative unitary path V(t) = Dᴴ * Wtilde(t) with V(t₀) = 1
  let D : Matrix (Idx n) (Idx n) ℂ := Matrix.diagonal d
  have hD_unit : D ∈ Matrix.unitaryGroup (Idx n) ℂ := by
    have h1 : Dᴴ * D = 1 := by
      rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
      ext i j; by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Complex.star_def,
          Complex.conj_mul', Complex.normSq_eq_norm_sq, hd_norm i]; norm_num
      · simp [hij]
    exact ⟨h1, Matrix.mul_eq_one_comm.mp h1⟩
  let V : ℝ → Matrix (Idx n) (Idx n) ℂ := fun t => Dᴴ * Wtilde t
  have hVt₀ : V t₀ = 1 := by simp only [V, Wtilde, hWdiag, D, hD_unit.1]
  have hV_unit : ∀ t ∈ Set.Icc (0 : ℝ) 1, V t ∈ Matrix.unitaryGroup (Idx n) ℂ := by
    intro t ht
    have hWt := hWt_unit t ht
    refine ⟨?_, ?_⟩
    · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc D, hD_unit.2, Matrix.one_mul, hWt.1]
    · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc (Wtilde t), hWt.2, Matrix.one_mul, hD_unit.1]
  -- On a small neighborhood of t₀, IsUnit (1 + V t).det, so B(t) = i (1 - V t)(1 + V t)⁻¹ is Hermitian and C¹
  have hV_cont : ContinuousOn V (Set.Icc 0 1) :=
    continuousOn_const.mul ((continuousOn_const.mul (continuousOn_souriauW (fun v => (hA v).continuous.continuousOn) hsymp)).mul continuousOn_const)
  have h1V_det_t₀ : IsUnit (1 + V t₀).det := by
    rw [hVt₀]
    have h2 : (1 : Matrix (Idx n) (Idx n) ℂ) + 1 = (2 : ℂ) • 1 := by
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [h2, Matrix.det_smul, Matrix.det_one, mul_one]
    exact (pow_ne_zero _ (by norm_num : (2 : ℂ) ≠ 0)).isUnit
  have hopen_1V : {t ∈ Set.Icc (0 : ℝ) 1 | IsUnit (1 + V t).det} ∈ 𝓝[Set.Icc (0 : ℝ) 1] t₀ := by
    have hc : ContinuousWithinAt (fun t => (1 + V t).det) (Set.Icc (0 : ℝ) 1) t₀ :=
      continuous_matrix_det.continuousAt.comp_continuousWithinAt ((continuousOn_const.add hV_cont) t₀ ht₀)
    have hpre := hc.preimage_mem_nhds (isOpen_ne.mem_nhds (isUnit_iff_ne_zero.mp h1V_det_t₀))
    refine Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin hpre) fun t ht => ?_
    exact ⟨ht.1, isUnit_iff_ne_zero.mpr ht.2⟩
  rw [Metric.mem_nhdsWithin_iff] at hopen_1V
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := hopen_1V
  let B : ℝ → Matrix (Idx n) (Idx n) ℂ := fun t => Complex.I • ((1 - V t) * (1 + V t)⁻¹)
  have hB_herm : ∀ t ∈ Set.Icc (0 : ℝ) 1, |t - t₀| < δ₀ → (B t).IsHermitian := by
    intro t ht hlt
    have h1V : IsUnit (1 + V t).det := (hδ₀_sub ⟨by simpa only [Metric.mem_ball, Real.dist_eq] using hlt, ht⟩).2
    have hnegV_unit : (-V t) ∈ Matrix.unitaryGroup (Idx n) ℂ := by
      refine ⟨?_, ?_⟩
      · rw [Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]; exact (hV_unit t ht).1
      · rw [Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]; exact (hV_unit t ht).2
    have h1sub : 1 - (-V t) = 1 + V t := by noncomm_ring
    have h1add : 1 + (-V t) = 1 - V t := by noncomm_ring
    have h := unitaryCayley_isHermitian hnegV_unit (by rwa [h1sub])
    unfold unitaryCayley at h
    rwa [h1add, h1sub] at h
  have hB_inv : ∀ t ∈ Set.Icc (0 : ℝ) 1, |t - t₀| < δ₀ →
      (1 + Complex.I • B t) * (1 - Complex.I • B t)⁻¹ = V t := by
    intro t ht hlt
    have h1V : IsUnit (1 + V t).det := (hδ₀_sub ⟨by simpa only [Metric.mem_ball, Real.dist_eq] using hlt, ht⟩).2
    have hinv_r := Matrix.mul_nonsing_inv _ h1V
    have hinv_l := Matrix.nonsing_inv_mul _ h1V
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have hIB : Complex.I • B t = -(1 - V t) * (1 + V t)⁻¹ := by
      simp only [B, smul_smul, hI2, neg_smul, one_smul, Matrix.neg_mul]
    have h1plus : 1 + Complex.I • B t = (2 : ℂ) • (V t * (1 + V t)⁻¹) := by
      rw [hIB]
      calc 1 + -(1 - V t) * (1 + V t)⁻¹
          = (1 + V t) * (1 + V t)⁻¹ + -(1 - V t) * (1 + V t)⁻¹ := by rw [hinv_r]
        _ = ((1 + V t) + -(1 - V t)) * (1 + V t)⁻¹ := by rw [← Matrix.add_mul]
        _ = ((2 : ℂ) • V t) * (1 + V t)⁻¹ := by
            congr 1; ext i j; simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.sub_apply,
              Matrix.smul_apply, smul_eq_mul]; ring
        _ = (2 : ℂ) • (V t * (1 + V t)⁻¹) := by rw [Matrix.smul_mul]
    have h1minus : 1 - Complex.I • B t = (2 : ℂ) • (1 + V t)⁻¹ := by
      rw [hIB, Matrix.neg_mul, sub_neg_eq_add]
      calc 1 + (1 - V t) * (1 + V t)⁻¹
          = (1 + V t) * (1 + V t)⁻¹ + (1 - V t) * (1 + V t)⁻¹ := by rw [hinv_r]
        _ = ((1 + V t) + (1 - V t)) * (1 + V t)⁻¹ := by rw [← Matrix.add_mul]
        _ = ((2 : ℂ) • (1 : Matrix (Idx n) (Idx n) ℂ)) * (1 + V t)⁻¹ := by
            congr 1; ext i j; simp only [Matrix.add_apply, Matrix.sub_apply,
              Matrix.smul_apply, smul_eq_mul]; ring
        _ = (2 : ℂ) • (1 + V t)⁻¹ := by rw [Matrix.smul_mul, Matrix.one_mul]
    have hinv2 : ((2 : ℂ) • (1 + V t)⁻¹)⁻¹ = (2⁻¹ : ℂ) • (1 + V t) := by
      apply Matrix.inv_eq_right_inv
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0),
        one_smul, hinv_l]
    rw [h1plus, h1minus, hinv2, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul, Matrix.mul_assoc, hinv_l, Matrix.mul_one]
  -- Derivative of B(t) at t₀ equals (1/2) • (Qᴴ * souriauVel A t₀ * Q)!
  let Htilde : Matrix (Idx n) (Idx n) ℂ := Qᴴ * souriauVel A t₀ * Q
  have hB_deriv : ∀ i j, HasDerivAt (fun t => B t i j) ((2⁻¹ : ℂ) * Htilde i j) t₀ := by
    have hdW : ∀ a b, HasDerivAt (fun t => souriauW (A t) a b) (souriauWDeriv A t₀ a b) t₀ :=
      fun a b => (differentiableAt_souriauW_entry hA hAt₀ a b).hasDerivAt
    have hdV : ∀ a b, HasDerivAt (fun t => V t a b) ((Complex.I • Htilde) a b) t₀ := by
      intro a b
      have hVeq : (fun t => V t a b) =
          fun t => ∑ x : Idx n, ∑ y : Idx n, (Dᴴ * Qᴴ) a x * souriauW (A t) x y * Q y b := by
        ext t
        have h1 : V t = (Dᴴ * Qᴴ) * souriauW (A t) * Q := by simp [V, Wtilde, Matrix.mul_assoc]
        rw [h1]
        simp only [Matrix.mul_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
      have hVder_mat : (Dᴴ * Qᴴ) * souriauWDeriv A t₀ * Q = Complex.I • Htilde := by
        have hDQ : Dᴴ * Qᴴ = Qᴴ * (souriauW (A t₀))ᴴ := by
          have h := congrArg Matrix.conjTranspose hWdiag
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at h
          have h2 := congrArg (· * Qᴴ) h
          rw [Matrix.mul_assoc, Matrix.mul_assoc, hQ.2, Matrix.mul_one] at h2
          exact h2.symm
        rw [hDQ]
        unfold Htilde souriauVel
        rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
        simp only [Matrix.mul_assoc]
      rw [hVeq]
      have hd : HasDerivAt (fun t => ∑ x : Idx n, ∑ y : Idx n, (Dᴴ * Qᴴ) a x * souriauW (A t) x y * Q y b)
          (∑ x : Idx n, ∑ y : Idx n, (Dᴴ * Qᴴ) a x * souriauWDeriv A t₀ x y * Q y b) t₀ :=
        HasDerivAt.sum fun x _ => HasDerivAt.sum fun y _ =>
          ((hdW x y).const_mul _).mul_const _
      refine hd.congr_deriv ?_
      rw [← hVder_mat]
      simp only [Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    -- Since V t₀ = 1, (1 - V t₀) = 0, so derivative of (1 - V t) * (1 + V t)⁻¹ at t₀ is -V'(t₀) * (2 • 1)⁻¹ = -(1/2) V'(t₀)!
    intro i j
    have h1V_inv_t₀ : (1 + V t₀)⁻¹ = (2⁻¹ : ℂ) • 1 := by
      rw [hVt₀]
      apply Matrix.inv_eq_right_inv
      ext a b
      simp only [Matrix.add_apply, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul]
      by_cases hab : a = b <;> simp [hab] <;> ring
    have hinv_cont : ContinuousAt (fun t => (1 + V t)⁻¹) t₀ := by
      have hVc : ContinuousAt V t₀ := by
        rw [continuousAt_pi]; intro a; rw [continuousAt_pi]; intro b
        exact (hdV a b).continuousAt
      exact ContinuousAt.comp (g := fun M : Matrix (Idx n) (Idx n) ℂ => M⁻¹)
        (continuousAt_matrix_inv (𝕜 := ℂ) _ h1V_det_t₀) (continuousAt_const.add hVc)
    have hmul_der : HasDerivAt (fun t => ((1 - V t) * (1 + V t)⁻¹) i j)
        ((-(2⁻¹ : ℂ)) * (Complex.I • Htilde) i j) t₀ := by
      have heq : (fun t => ((1 - V t) * (1 + V t)⁻¹) i j) =
          fun t => ∑ k : Idx n, (1 - V t) i k * (1 + V t)⁻¹ k j := by ext t; rfl
      rw [heq]
      have hterm : ∀ k : Idx n,
          HasDerivAt (fun t => (1 - V t) i k * (1 + V t)⁻¹ k j)
            (-((Complex.I • Htilde) i k) * (1 + V t₀)⁻¹ k j) t₀ := by
        intro k
        have h1 : HasDerivAt (fun t => (1 - V t) i k) (-((Complex.I • Htilde) i k)) t₀ :=
          (hdV i k).const_sub ((1 : Matrix (Idx n) (Idx n) ℂ) i k)
        have h2 : (1 - V t₀) i k = 0 := by simp [hVt₀]
        have h3 : ContinuousAt (fun t => (1 + V t)⁻¹ k j) t₀ :=
          ((continuous_apply j).comp (continuous_apply (π := fun _ : Idx n => Idx n → ℂ) k)).continuousAt.comp hinv_cont
        -- If f(t₀) = 0, f'(t₀) = a, g continuous at t₀, then (f * g)'(t₀) = a * g(t₀)
        rw [hasDerivAt_iff_tendsto_slope] at h1 ⊢
        have hslope : ∀ t ≠ t₀, slope (fun s => (1 - V s) i k * (1 + V s)⁻¹ k j) t₀ t =
            slope (fun s => (1 - V s) i k) t₀ t * (1 + V t)⁻¹ k j := by
          intro t _
          simp only [slope_def_field, h2, zero_mul, sub_zero]
          ring
        have hlim := h1.mul (h3.tendsto.mono_left nhdsWithin_le_nhds)
        refine hlim.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact (hslope t ht).symm
      have hsum := HasDerivAt.sum fun k _ => hterm k
      refine hsum.congr_deriv ?_
      simp only [h1V_inv_t₀, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      ring
    have hBder := hmul_der.const_mul Complex.I
    refine hBder.congr_deriv ?_
    simp only [Matrix.smul_apply, smul_eq_mul]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination (-(2⁻¹ : ℂ) * Htilde i j) * hI2
  -- Define algebraic Cayley homotopy `U_hom(r, t) = D * (1 + i B_hom(r, t)) * (1 - i B_hom(r, t))⁻¹`
  let Hdiag : Matrix (Idx n) (Idx n) ℂ :=
    Matrix.diagonal fun i => if d i = 1 then (μ i : ℂ) else 0
  have hHdiag_herm : Hdiag.IsHermitian := by
    ext i j
    by_cases hij : i = j
    · subst hij; by_cases hi : d i = 1 <;> simp [Hdiag, hi]
    · simp [Hdiag, hij, Ne.symm hij]
  let Bhom : ℝ → ℝ → Matrix (Idx n) (Idx n) ℂ := fun r t =>
    (((1 - r : ℝ) : ℂ)) • B t + (((r * (t - t₀) / 2 : ℝ) : ℂ)) • Hdiag
  have hBhom_herm : ∀ r : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, |t - t₀| < δ₀ → (Bhom r t).IsHermitian := by
    intro r t ht hlt
    unfold Bhom Matrix.IsHermitian
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      (hB_herm t ht hlt).eq, hHdiag_herm.eq]
    simp [Complex.star_def]
  let Uhom : ℝ → ℝ → Matrix (Idx n) (Idx n) ℂ := fun r t =>
    D * ((1 + Complex.I • Bhom r t) * (1 - Complex.I • Bhom r t)⁻¹)
  have hUhom_unit : ∀ r : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, |t - t₀| < δ₀ →
      Uhom r t ∈ Matrix.unitaryGroup (Idx n) ℂ := by
    intro r t ht hlt
    have hC := (cayley_unitary_of_hermitian (hBhom_herm r t ht hlt)).2
    refine ⟨?_, ?_⟩
    · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Dᴴ, hD_unit.1,
        Matrix.one_mul, hC.1]
    · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ Dᴴ, hC.2,
        Matrix.mul_one, hD_unit.2]
  have hUhom_r0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, |t - t₀| < δ₀ → Uhom 0 t = Wtilde t := by
    intro t ht hlt
    have hB0 : Bhom 0 t = B t := by simp [Bhom]
    rw [show Uhom 0 t = D * ((1 + Complex.I • B t) * (1 - Complex.I • B t)⁻¹) by simp [Uhom, hB0],
      hB_inv t ht hlt, ← Matrix.mul_assoc, hD_unit.2, Matrix.one_mul]
  -- Choose δ > 0 small enough that `1 ∉ spec(Uhom r t)` for all r ∈ [0, 1] and 0 < |t - t₀| ≤ δ!
  -- Constants from spectral gaps of d (on I₂) and μ (on I₁):
  let I₁ := Finset.univ.filter fun i : Idx n => d i = 1
  let I₂ := Finset.univ.filter fun i : Idx n => d i ≠ 1
  have hc₁_ex : ∃ c₁ > (0 : ℝ), ∀ i ∈ I₁, c₁ ≤ |μ i| := by
    by_cases hne : I₁.Nonempty
    · refine ⟨I₁.inf' hne (fun i => |μ i|), (Finset.lt_inf'_iff hne).mpr fun i hi =>
        abs_pos.mpr (hμ_ne0 i (Finset.mem_filter.mp hi).2), fun i hi => Finset.inf'_le _ hi⟩
    · refine ⟨1, zero_lt_one, fun i hi => (hne ⟨i, hi⟩).elim⟩
  obtain ⟨c₁, hc₁_pos, hc₁⟩ := hc₁_ex
  have hc₂_ex : ∃ c₂ > (0 : ℝ), ∀ i ∈ I₂, c₂ ≤ ‖1 - d i‖ := by
    by_cases hne : I₂.Nonempty
    · refine ⟨I₂.inf' hne (fun i => ‖1 - d i‖), (Finset.lt_inf'_iff hne).mpr fun i hi =>
        norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm (Finset.mem_filter.mp hi).2)),
        fun i hi => Finset.inf'_le _ hi⟩
    · refine ⟨1, zero_lt_one, fun i hi => (hne ⟨i, hi⟩).elim⟩
  obtain ⟨c₂, hc₂_pos, hc₂⟩ := hc₂_ex
  -- Bounds from `HasDerivAt B ((1/2) Htilde) t₀`
  let N_idx : ℝ := (Fintype.card (Idx n) : ℝ) + 1
  have hN_pos : 0 < N_idx := by positivity
  let M_H : ℝ := (∑ i : Idx n, ∑ j : Idx n, ‖Htilde i j‖) + (∑ i : Idx n, |μ i|) + 1
  have hMH_pos : 0 < M_H := by
    have h1 : 0 ≤ ∑ i : Idx n, ∑ j : Idx n, ‖Htilde i j‖ :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    have h2 : 0 ≤ ∑ i : Idx n, |μ i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  -- Error tolerance ε_err > 0 so that if `‖B t i j - (t - t₀)/2 * Htilde i j‖ ≤ ε_err * |t - t₀|`,
  -- then `1 ∉ spec(Uhom r t)` for all r ∈ [0, 1] and 0 < |t - t₀| ≤ δ!
  let ε_err : ℝ := c₁ / (16 * N_idx)
  have hε_pos : 0 < ε_err := by positivity
  have hB_t₀ : B t₀ = 0 := by simp [B, hVt₀]
  have hB_approx : ∀ i j : Idx n, ∃ δ_ij > (0 : ℝ), ∀ t : ℝ, |t - t₀| ≤ δ_ij →
      ‖B t i j - (((t - t₀) / 2 : ℝ) : ℂ) * Htilde i j‖ ≤ ε_err * |t - t₀| := by
    intro i j
    have hd := hB_deriv i j
    rw [hasDerivAt_iff_isLittleO] at hd
    have hev := hd.bound hε_pos
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨ρ, hρ_pos, hρ⟩ := hev
    refine ⟨ρ / 2, by positivity, fun t ht => ?_⟩
    have h1 := hρ (by rw [Real.dist_eq]; linarith)
    simp only [hB_t₀, Matrix.zero_apply, sub_zero, smul_eq_mul, Real.norm_eq_abs] at h1
    have hcast : ((t - t₀ : ℝ) : ℂ) * ((2⁻¹ : ℂ) * Htilde i j) =
        (((t - t₀) / 2 : ℝ) : ℂ) * Htilde i j := by push_cast; ring
    simpa only [hcast] using h1
  choose δ_mat hδ_mat_pos hδ_mat using hB_approx
  have hδ_err_ex : ∃ δ₁ > (0 : ℝ), ∀ i j : Idx n, ∀ t : ℝ, |t - t₀| ≤ δ₁ →
      ‖B t i j - (((t - t₀) / 2 : ℝ) : ℂ) * Htilde i j‖ ≤ ε_err * |t - t₀| := by
    by_cases hne : Nonempty (Idx n)
    · have huniv : (Finset.univ : Finset (Idx n × Idx n)).Nonempty :=
        ⟨(Classical.arbitrary (Idx n), Classical.arbitrary (Idx n)), Finset.mem_univ _⟩
      let δ₁ := Finset.univ.inf' huniv fun p : Idx n × Idx n => δ_mat p.1 p.2
      refine ⟨δ₁, (Finset.lt_inf'_iff huniv).mpr fun p _ => hδ_mat_pos p.1 p.2, fun i j t ht =>
        hδ_mat i j t (ht.trans (Finset.inf'_le (fun p : Idx n × Idx n => δ_mat p.1 p.2) (Finset.mem_univ (i, j))))⟩
    · refine ⟨1, zero_lt_one, fun i => (hne ⟨i⟩).elim⟩
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hδ_err_ex
  -- Choose final δ > 0 small enough for the norm contradiction AND |δ * μ i / 2| < 1 (actually any δ > 0 works for arctan!)
  let C_B : ℝ := M_H + N_idx * ε_err
  have hCB_pos : 0 < C_B := by positivity
  let δ : ℝ := min (min (δ₀ / 2) δ₁) (min (c₂ / (8 * N_idx * C_B)) (c₁ * c₂ / (32 * N_idx * N_idx * C_B * C_B)))
  have hδ_pos : 0 < δ := lt_min (lt_min (by positivity) hδ₁_pos) (lt_min (by positivity) (by positivity))
  have hδ_lt_δ₀ : δ < δ₀ := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith)
  have hδ_le_δ₁ : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_le_b1 : δ ≤ c₂ / (8 * N_idx * C_B) := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le_b2 : δ ≤ c₁ * c₂ / (32 * N_idx * N_idx * C_B * C_B) := (min_le_right _ _).trans (min_le_right _ _)
  -- Main nondegeneracy estimate: `IsUnit (1 - Uhom r t).det` for all r ∈ [0,1] and 0 < |t - t₀| ≤ δ
  have hUhom_nondeg : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      t ≠ t₀ → |t - t₀| ≤ δ → IsUnit (1 - Uhom r t).det := by
    intro r hr t ht hne htle
    have hltδ₀ : |t - t₀| < δ₀ := lt_of_le_of_lt htle hδ_lt_δ₀
    have htleδ₁ : |t - t₀| ≤ δ₁ := htle.trans hδ_le_δ₁
    have ht_abs_pos : 0 < |t - t₀| := abs_pos.mpr (sub_ne_zero.mpr hne)
    rw [isUnit_iff_ne_zero]
    intro hdet
    obtain ⟨v, hv0, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hBherm := hBhom_herm r t ht hltδ₀
    have h1mB := (cayley_unitary_of_hermitian hBherm).1
    let w : Idx n → ℂ := (1 - Complex.I • Bhom r t)⁻¹.mulVec v
    have hw0 : w ≠ 0 := by
      intro h0
      have := congrArg ((1 - Complex.I • Bhom r t).mulVec) h0
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ h1mB, Matrix.one_mulVec, Matrix.mulVec_zero] at this
      exact hv0 this
    -- Normalize w by sup norm: pick i₀ with ‖w i₀‖ = max_i ‖w i‖ > 0
    have hne_idx : Nonempty (Idx n) := by
      by_contra h
      apply hw0; ext i; exact (h ⟨i⟩).elim
    obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ (fun i : Idx n => ‖w i‖) Finset.univ_nonempty
    have hMpos : 0 < ‖w i₀‖ := norm_pos_iff.mpr fun h0 => hw0 (by
      ext i
      have hle := hi₀_max i (Finset.mem_univ i)
      rw [h0, norm_zero] at hle
      exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))
    -- Key algebraic equation: (1 - D) *ᵥ w = i * (1 + D) *ᵥ (Bhom r t *ᵥ w)
    have hkey : (1 - D).mulVec w = Complex.I • ((1 + D).mulVec ((Bhom r t).mulVec w)) := by
      have hv_eq : (1 - Complex.I • Bhom r t).mulVec w = v := by
        simp only [w, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ h1mB, Matrix.one_mulVec]
      have hUw : D.mulVec ((1 + Complex.I • Bhom r t).mulVec w) = v := by
        have h1 : (Uhom r t).mulVec v = v := by
          rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hMv
          exact hMv.symm
        simpa only [Uhom, w, ← Matrix.mulVec_mulVec, Matrix.mul_assoc] using h1
      have hdiff : (1 - Complex.I • Bhom r t).mulVec w = D.mulVec ((1 + Complex.I • Bhom r t).mulVec w) :=
        hv_eq.trans hUw.symm
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec,
        Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul] at hdiff
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, smul_add]
      ext i
      have hi := congrFun hdiff i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      linear_combination hi
    -- Entrywise bound on Bhom r t: ‖Bhom r t i j‖ ≤ C_B * |t - t₀|
    have hBhom_le : ∀ i j : Idx n, ‖Bhom r t i j‖ ≤ C_B * |t - t₀| := by
      intro i j
      have hBij : ‖B t i j‖ ≤ (‖Htilde i j‖ / 2 + ε_err) * |t - t₀| := by
        have h1 := hδ₁ i j t htleδ₁
        have h2 : ‖B t i j‖ - ‖(((t - t₀) / 2 : ℝ) : ℂ) * Htilde i j‖ ≤ ε_err * |t - t₀| :=
          (norm_sub_norm_le _ _).trans h1
        have h3 : ‖(((t - t₀) / 2 : ℝ) : ℂ) * Htilde i j‖ = (|t - t₀| / 2) * ‖Htilde i j‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      have hHij_le : ‖Htilde i j‖ ≤ M_H := by
        have h1 : ‖Htilde i j‖ ≤ ∑ a : Idx n, ∑ b : Idx n, ‖Htilde a b‖ :=
          (Finset.single_le_sum (fun b _ => norm_nonneg (Htilde i b)) (Finset.mem_univ j)).trans
            (Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => norm_nonneg (Htilde a b)) (Finset.mem_univ i))
        have h2 : 0 ≤ ∑ a : Idx n, |μ a| := Finset.sum_nonneg fun _ _ => abs_nonneg _
        linarith
      have hHd_le : ‖Hdiag i j‖ ≤ M_H := by
        by_cases hij : i = j
        · subst hij
          by_cases hdi : d i = 1
          · simp only [Hdiag, Matrix.diagonal_apply_eq, hdi, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs]
            have h1 : |μ i| ≤ ∑ a : Idx n, |μ a| :=
              Finset.single_le_sum (fun a _ => abs_nonneg (μ a)) (Finset.mem_univ i)
            have h2 : 0 ≤ ∑ a : Idx n, ∑ b : Idx n, ‖Htilde a b‖ :=
              Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
            linarith
          · simp only [Hdiag, Matrix.diagonal_apply_eq, hdi, ↓reduceIte, norm_zero]; exact hMH_pos.le
        · simp only [Hdiag, Matrix.diagonal_apply_ne hij, norm_zero]; exact hMH_pos.le
      have h1 : ‖Bhom r t i j‖ ≤ (1 - r) * ‖B t i j‖ + (r * |t - t₀| / 2) * ‖Hdiag i j‖ := by
        simp only [Bhom, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        calc ‖((1 - r : ℝ) : ℂ) * B t i j + ((r * (t - t₀) / 2 : ℝ) : ℂ) * Hdiag i j‖
            ≤ ‖((1 - r : ℝ) : ℂ) * B t i j‖ + ‖((r * (t - t₀) / 2 : ℝ) : ℂ) * Hdiag i j‖ :=
              norm_add_le _ _
          _ = (1 - r) * ‖B t i j‖ + (r * |t - t₀| / 2) * ‖Hdiag i j‖ := by
              rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
                Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hr.2), abs_div, abs_mul,
                abs_of_nonneg hr.1, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hN1 : (1 : ℝ) ≤ N_idx := by simp [N_idx]
      have h2 : (1 - r) * ‖B t i j‖ + (r * |t - t₀| / 2) * ‖Hdiag i j‖ ≤ C_B * |t - t₀| := by
        have h3 : ‖B t i j‖ ≤ (M_H / 2 + ε_err) * |t - t₀| := by nlinarith
        have h4 : (1 - r) * (M_H / 2 + ε_err) + r * M_H / 2 ≤ M_H + N_idx * ε_err := by
          nlinarith [hr.1, hr.2, hMH_pos, hε_pos, hN1]
        nlinarith [hr.1, hr.2, ht_abs_pos]
      exact h1.trans h2
    -- Bound on I₂: for every i ∈ I₂, ‖w i‖ ≤ (2 * N_idx * C_B / c₂) * |t - t₀| * ‖w i₀‖
    have hw_I2 : ∀ i ∈ I₂, ‖w i‖ ≤ (2 * N_idx * C_B / c₂) * |t - t₀| * ‖w i₀‖ := by
      intro i hi
      have hki := congrFun hkey i
      simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.add_mulVec, D, Matrix.mulVec_diagonal,
        Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hki
      have hnorm_lhs : ‖(1 - d i) * w i‖ = ‖1 - d i‖ * ‖w i‖ := norm_mul _ _
      have hnorm_rhs : ‖Complex.I * ((1 + d i) * ((Bhom r t).mulVec w i))‖ ≤
          2 * (N_idx * (C_B * |t - t₀| * ‖w i₀‖)) := by
        rw [norm_mul, Complex.norm_I, one_mul, norm_mul]
        have h1d : ‖1 + d i‖ ≤ 2 := by
          calc ‖1 + d i‖ ≤ ‖(1 : ℂ)‖ + ‖d i‖ := norm_add_le _ _
            _ = 2 := by rw [norm_one, hd_norm i]; norm_num
        have hmv : ‖(Bhom r t).mulVec w i‖ ≤ N_idx * (C_B * |t - t₀| * ‖w i₀‖) := by
          calc ‖∑ j : Idx n, Bhom r t i j * w j‖
              ≤ ∑ j : Idx n, ‖Bhom r t i j * w j‖ := norm_sum_le _ _
            _ ≤ ∑ _j : Idx n, (C_B * |t - t₀| * ‖w i₀‖) := Finset.sum_le_sum fun j _ => by
                rw [norm_mul]
                exact mul_le_mul (hBhom_le i j) (hi₀_max j (Finset.mem_univ j)) (norm_nonneg _) (by positivity)
            _ = (Fintype.card (Idx n) : ℝ) * (C_B * |t - t₀| * ‖w i₀‖) := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            _ ≤ N_idx * (C_B * |t - t₀| * ‖w i₀‖) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                simp [N_idx]
        exact mul_le_mul h1d hmv (norm_nonneg _) (by norm_num)
      have heq_l : w i - d i * w i = (1 - d i) * w i := by ring
      have heq_r : Complex.I * ((Bhom r t).mulVec w i + d i * (Bhom r t).mulVec w i) =
          Complex.I * ((1 + d i) * (Bhom r t).mulVec w i) := by ring
      rw [heq_l, heq_r] at hki
      have hle : c₂ * ‖w i‖ ≤ 2 * N_idx * C_B * |t - t₀| * ‖w i₀‖ := by
        have h1 : c₂ * ‖w i‖ ≤ ‖1 - d i‖ * ‖w i‖ := mul_le_mul_of_nonneg_right (hc₂ i hi) (norm_nonneg _)
        rw [← hnorm_lhs, hki] at h1
        linarith [hnorm_rhs]
      rw [mul_assoc, div_mul_eq_mul_div, le_div_iff₀ hc₂_pos]
      linarith
    -- Show i₀ MUST be in I₁ (since on I₂, ‖w i‖ ≤ (1/4) ‖w i₀‖ < ‖w i₀‖)
    have hi₀_I1 : i₀ ∈ I₁ := by
      by_contra hnot
      have hi₀_I2 : i₀ ∈ I₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, fun h =>
        hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, h⟩)⟩
      have h1 := hw_I2 i₀ hi₀_I2
      have h2 : (2 * N_idx * C_B / c₂) * |t - t₀| ≤ 1 / 4 := by
        have h3 : |t - t₀| ≤ c₂ / (8 * N_idx * C_B) := htle.trans hδ_le_b1
        have h4 : (2 * N_idx * C_B / c₂) * |t - t₀| ≤ (2 * N_idx * C_B / c₂) * (c₂ / (8 * N_idx * C_B)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
        have h5 : (2 * N_idx * C_B / c₂) * (c₂ / (8 * N_idx * C_B)) = 1 / 4 := by
          field_simp [hc₂_pos.ne', hN_pos.ne', hCB_pos.ne']; ring
        linarith
      nlinarith
    -- Now evaluate the i₀-th component of hkey: since d i₀ = 1, (Bhom r t *ᵥ w) i₀ = 0!
    have hdi₀ : d i₀ = 1 := (Finset.mem_filter.mp hi₀_I1).2
    have hBwi₀ : (Bhom r t).mulVec w i₀ = 0 := by
      have hki := congrFun hkey i₀
      simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.add_mulVec, D, Matrix.mulVec_diagonal,
        Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hdi₀, one_mul, sub_self] at hki
      have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
      have h2 : (2 * Complex.I) * (Bhom r t).mulVec w i₀ = 0 := by linear_combination -hki
      exact (mul_eq_zero.mp h2).resolve_left h2I
    -- Split (Bhom r t *ᵥ w) i₀ = ((t - t₀)/2 * μ i₀) * w i₀ + (error on I₁) + (tail on I₂)
    have hsplit : (((t - t₀) / 2 : ℝ) : ℂ) * (μ i₀ : ℂ) * w i₀ =
        -(∑ j ∈ I₁, (Bhom r t i₀ j - (((t - t₀) / 2 : ℝ) : ℂ) * Hdiag i₀ j) * w j +
          ∑ j ∈ I₂, Bhom r t i₀ j * w j) := by
      have hsum : (Bhom r t).mulVec w i₀ =
          (∑ j ∈ I₁, Bhom r t i₀ j * w j) + (∑ j ∈ I₂, Bhom r t i₀ j * w j) := by
        simp only [Matrix.mulVec, dotProduct]
        exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => d j = 1) _).symm
      have hdiag_sum : ∑ j ∈ I₁, (((t - t₀) / 2 : ℝ) : ℂ) * Hdiag i₀ j * w j =
          (((t - t₀) / 2 : ℝ) : ℂ) * (μ i₀ : ℂ) * w i₀ := by
        have h1 : ∀ j ∈ I₁, (((t - t₀) / 2 : ℝ) : ℂ) * Hdiag i₀ j * w j =
            if i₀ = j then (((t - t₀) / 2 : ℝ) : ℂ) * (μ i₀ : ℂ) * w j else 0 := by
          intro j _
          by_cases hij : i₀ = j
          · subst hij; simp [Hdiag, hdi₀]
          · simp [Hdiag, hij]
        rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq]
        simp [hi₀_I1]
      rw [hBwi₀] at hsum
      have hsub : ∑ j ∈ I₁, (Bhom r t i₀ j - (((t - t₀) / 2 : ℝ) : ℂ) * Hdiag i₀ j) * w j =
          (∑ j ∈ I₁, Bhom r t i₀ j * w j) - (((t - t₀) / 2 : ℝ) : ℂ) * (μ i₀ : ℂ) * w i₀ := by
        rw [← hdiag_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      linear_combination hsum - hsub
    -- Lower bound LHS: ≥ (c₁ / 2) * |t - t₀| * ‖w i₀‖
    have hlhs_ge : (c₁ / 2) * |t - t₀| * ‖w i₀‖ ≤ ‖(((t - t₀) / 2 : ℝ) : ℂ) * (μ i₀ : ℂ) * w i₀‖ := by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hμ_ge := hc₁ i₀ hi₀_I1
      nlinarith
    -- Upper bound I₁ error: ≤ N_idx * ε_err * |t - t₀| * ‖w i₀‖ = (c₁ / 16) * |t - t₀| * ‖w i₀‖
    have herr_I1 : ‖∑ j ∈ I₁, (Bhom r t i₀ j - (((t - t₀) / 2 : ℝ) : ℂ) * Hdiag i₀ j) * w j‖ ≤
        (c₁ / 16) * |t - t₀| * ‖w i₀‖ := by
      have hterm : ∀ j ∈ I₁, ‖(Bhom r t i₀ j - (((t - t₀) / 2 : ℝ) : ℂ) * Hdiag i₀ j) * w j‖ ≤
          ε_err * |t - t₀| * ‖w i₀‖ := by
        intro j hj
        rw [norm_mul]
        have hhd_eq : Hdiag i₀ j = Htilde i₀ j := by
          have hdj : d j = 1 := (Finset.mem_filter.mp hj).2
          rw [hHdiag i₀ j hdi₀ hdj]
          by_cases hij : i₀ = j
          · subst hij; simp [Hdiag, hdi₀]
          · simp [Hdiag, hij]
        have hdiff : Bhom r t i₀ j - (((t - t₀) / 2 : ℝ) : ℂ) * Hdiag i₀ j =
            ((1 - r : ℝ) : ℂ) * (B t i₀ j - (((t - t₀) / 2 : ℝ) : ℂ) * Htilde i₀ j) := by
          simp only [Bhom, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hhd_eq]
          push_cast; ring
        rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hr.2)]
        have h1 : (1 - r) * ‖B t i₀ j - (((t - t₀) / 2 : ℝ) : ℂ) * Htilde i₀ j‖ ≤ ε_err * |t - t₀| := by
          have hle1 := hδ₁ i₀ j t htleδ₁
          nlinarith [hr.1, hr.2, norm_nonneg (B t i₀ j - (((t - t₀) / 2 : ℝ) : ℂ) * Htilde i₀ j)]
        exact mul_le_mul h1 (hi₀_max j (Finset.mem_univ j)) (norm_nonneg _) (by positivity)
      calc ‖∑ j ∈ I₁, (Bhom r t i₀ j - (((t - t₀) / 2 : ℝ) : ℂ) * Hdiag i₀ j) * w j‖
          ≤ ∑ j ∈ I₁, ‖(Bhom r t i₀ j - (((t - t₀) / 2 : ℝ) : ℂ) * Hdiag i₀ j) * w j‖ := norm_sum_le _ _
        _ ≤ ∑ _j ∈ I₁, (ε_err * |t - t₀| * ‖w i₀‖) := Finset.sum_le_sum hterm
        _ = (I₁.card : ℝ) * (ε_err * |t - t₀| * ‖w i₀‖) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ N_idx * (ε_err * |t - t₀| * ‖w i₀‖) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hle : I₁.card ≤ Fintype.card (Idx n) := Finset.card_le_univ I₁
            have : (I₁.card : ℝ) ≤ (Fintype.card (Idx n) : ℝ) := by exact_mod_cast hle
            linarith [show N_idx = (Fintype.card (Idx n) : ℝ) + 1 from rfl]
        _ = (c₁ / 16) * |t - t₀| * ‖w i₀‖ := by
            simp only [ε_err]; field_simp [hN_pos.ne']
    -- Upper bound I₂ tail: ≤ N_idx * C_B * |t - t₀| * (2 * N_idx * C_B / c₂) * |t - t₀| * ‖w i₀‖ ≤ (c₁ / 16) * |t - t₀| * ‖w i₀‖
    have htail_I2 : ‖∑ j ∈ I₂, Bhom r t i₀ j * w j‖ ≤ (c₁ / 16) * |t - t₀| * ‖w i₀‖ := by
      have hterm : ∀ j ∈ I₂, ‖Bhom r t i₀ j * w j‖ ≤
          (C_B * |t - t₀|) * ((2 * N_idx * C_B / c₂) * |t - t₀| * ‖w i₀‖) := fun j hj => by
        rw [norm_mul]
        exact mul_le_mul (hBhom_le i₀ j) (hw_I2 j hj) (norm_nonneg _) (by positivity)
      have h1 : ‖∑ j ∈ I₂, Bhom r t i₀ j * w j‖ ≤
          N_idx * ((C_B * |t - t₀|) * ((2 * N_idx * C_B / c₂) * |t - t₀| * ‖w i₀‖)) := by
        calc ‖∑ j ∈ I₂, Bhom r t i₀ j * w j‖
            ≤ ∑ j ∈ I₂, ‖Bhom r t i₀ j * w j‖ := norm_sum_le _ _
          _ ≤ ∑ _j ∈ I₂, ((C_B * |t - t₀|) * ((2 * N_idx * C_B / c₂) * |t - t₀| * ‖w i₀‖)) :=
              Finset.sum_le_sum hterm
          _ = (I₂.card : ℝ) * ((C_B * |t - t₀|) * ((2 * N_idx * C_B / c₂) * |t - t₀| * ‖w i₀‖)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ N_idx * ((C_B * |t - t₀|) * ((2 * N_idx * C_B / c₂) * |t - t₀| * ‖w i₀‖)) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have hle : I₂.card ≤ Fintype.card (Idx n) := Finset.card_le_univ I₂
              have : (I₂.card : ℝ) ≤ (Fintype.card (Idx n) : ℝ) := by exact_mod_cast hle
              linarith [show N_idx = (Fintype.card (Idx n) : ℝ) + 1 from rfl]
      have h2 : N_idx * (C_B * ((2 * N_idx * C_B / c₂) * |t - t₀|)) ≤ c₁ / 16 := by
        have h3 : |t - t₀| ≤ c₁ * c₂ / (32 * N_idx * N_idx * C_B * C_B) := htle.trans hδ_le_b2
        have h4 : N_idx * (C_B * ((2 * N_idx * C_B / c₂) * |t - t₀|)) ≤
            N_idx * (C_B * ((2 * N_idx * C_B / c₂) * (c₁ * c₂ / (32 * N_idx * N_idx * C_B * C_B)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by positivity)) (by positivity)) (by positivity)
        have h5 : N_idx * (C_B * ((2 * N_idx * C_B / c₂) * (c₁ * c₂ / (32 * N_idx * N_idx * C_B * C_B)))) = c₁ / 16 := by
          field_simp [hc₂_pos.ne', hN_pos.ne', hCB_pos.ne']; ring
        linarith
      calc ‖∑ j ∈ I₂, Bhom r t i₀ j * w j‖
          ≤ (N_idx * (C_B * ((2 * N_idx * C_B / c₂) * |t - t₀|))) * |t - t₀| * ‖w i₀‖ := by
            linarith [h1]
        _ ≤ (c₁ / 16) * |t - t₀| * ‖w i₀‖ := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 ht_abs_pos.le) hMpos.le
    have hsum_bound : ‖(((t - t₀) / 2 : ℝ) : ℂ) * (μ i₀ : ℂ) * w i₀‖ ≤
        (c₁ / 8) * |t - t₀| * ‖w i₀‖ := by
      rw [hsplit, norm_neg]
      calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
        _ ≤ (c₁ / 16) * |t - t₀| * ‖w i₀‖ + (c₁ / 16) * |t - t₀| * ‖w i₀‖ := add_le_add herr_I1 htail_I2
        _ = (c₁ / 8) * |t - t₀| * ‖w i₀‖ := by ring
    nlinarith [mul_pos ht_abs_pos hMpos]
  -- Deduce crossing isolation for A on [0, 1] ∩ [t₀ - δ, t₀ + δ]
  have hisol : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ≠ t₀ → |t - t₀| ≤ δ → ¬ CZ.crossing A t := by
    intro t ht hne htle
    have hunit := hUhom_nondeg 0 (Set.left_mem_Icc.mpr zero_le_one) t ht hne htle
    rw [hUhom_r0 t ht (lt_of_le_of_lt htle hδ_lt_δ₀)] at hunit
    have hunitW : IsUnit (1 - souriauW (A t)).det := by
      have h1 : 1 - Wtilde t = Qᴴ * (1 - souriauW (A t)) * Q := by
        simp only [Wtilde, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hQ.1]
      rw [h1, Matrix.det_mul, Matrix.det_mul] at hunit
      have hQQ : Qᴴ.det * Q.det = 1 := by rw [← Matrix.det_mul, hQ.1, Matrix.det_one]
      have heq : Qᴴ.det * (1 - souriauW (A t)).det * Q.det = (1 - souriauW (A t)).det := by
        calc Qᴴ.det * (1 - souriauW (A t)).det * Q.det
            = (Qᴴ.det * Q.det) * (1 - souriauW (A t)).det := by ring
          _ = (1 - souriauW (A t)).det := by rw [hQQ, one_mul]
      rwa [heq] at hunit
    exact fun hc => (souriauW_one_sub_isUnit_iff (hsymp t ht)).mp hunitW hc
  -- Helper: evaluate `Uhom 1 t` explicitly as a diagonal unitary matrix!
  -- On I₁: exp(2 * arctan((t - t₀) * μ i / 2) * I). On I₂: d i = exp(φ i * I) for unique φ i ∈ (0, 2π).
  have hφ_I2_ex : ∀ i : Idx n, ∃ φ : ℝ, (d i ≠ 1 → 0 < φ ∧ φ < 2 * Real.pi ∧ Complex.exp ((φ : ℂ) * Complex.I) = d i) := by
    intro i
    by_cases hdi : d i = 1
    · exact ⟨1, fun h => (h hdi).elim⟩
    · let a := Complex.arg (d i)
      have ha_exp : Complex.exp ((a : ℂ) * Complex.I) = d i := exp_arg_mul_I_of_norm_eq_one (hd_norm i)
      have ha_ne0 : a ≠ 0 := fun h0 => hdi (by rw [← ha_exp, h0]; simp)
      by_cases ha_pos : 0 < a
      · refine ⟨a, fun _ => ⟨ha_pos, by linarith [Complex.arg_le_pi (d i), Real.pi_pos], ha_exp⟩⟩
      · have ha_neg : a < 0 := lt_of_le_of_ne (le_of_not_gt ha_pos) ha_ne0
        refine ⟨a + 2 * Real.pi, fun _ => ⟨by linarith [Complex.neg_pi_lt_arg (d i)], by linarith, ?_⟩⟩
        rw [Complex.ofReal_add, add_mul, Complex.exp_add]
        have h2pi : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
          have : ((2 * Real.pi : ℝ) : ℂ) * Complex.I = (1 : ℤ) * (2 * Real.pi * Complex.I) := by push_cast; ring
          rw [this, Complex.exp_int_mul_two_pi_mul_I]
        rw [h2pi, mul_one, ha_exp]
  choose φ_I2 hφ_I2 using hφ_I2_ex
  have hUhom_1_diag : ∀ t : ℝ, Uhom 1 t = Matrix.diagonal (fun i : Idx n =>
      if d i = 1 then Complex.exp (((2 * Real.arctan ((t - t₀) * μ i / 2) : ℝ) : ℂ) * Complex.I)
      else d i) := by
    intro t
    have hB1 : Bhom 1 t = Matrix.diagonal (fun i : Idx n =>
        if d i = 1 then (((t - t₀) * μ i / 2 : ℝ) : ℂ) else 0) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        by_cases hdi : d i = 1
        · simp only [Bhom, sub_self, Complex.ofReal_zero, zero_smul, zero_add, one_mul, Hdiag,
            Matrix.smul_apply, Matrix.diagonal_apply_eq, hdi, ↓reduceIte, smul_eq_mul]
          push_cast; ring
        · simp [Bhom, Hdiag, hdi]
      · simp [Bhom, Hdiag, hij]
    have h1p : 1 + Complex.I • Bhom 1 t = Matrix.diagonal (fun i : Idx n =>
        if d i = 1 then 1 + Complex.I * (((t - t₀) * μ i / 2 : ℝ) : ℂ) else 1) := by
      rw [hB1]; ext i j; by_cases hij : i = j
      · subst hij; by_cases hdi : d i = 1 <;> simp [hdi]
      · simp [hij]
    have h1m : 1 - Complex.I • Bhom 1 t = Matrix.diagonal (fun i : Idx n =>
        if d i = 1 then 1 - Complex.I * (((t - t₀) * μ i / 2 : ℝ) : ℂ) else 1) := by
      rw [hB1]; ext i j; by_cases hij : i = j
      · subst hij; by_cases hdi : d i = 1 <;> simp [hdi]
      · simp [hij]
    have hne : ∀ x : ℝ, (1 - Complex.I * (x : ℂ)) ≠ 0 := fun x h0 => by
      have := congrArg Complex.re h0; simp at this
    have h1m_inv : (1 - Complex.I • Bhom 1 t)⁻¹ = Matrix.diagonal (fun i : Idx n =>
        if d i = 1 then (1 - Complex.I * (((t - t₀) * μ i / 2 : ℝ) : ℂ))⁻¹ else 1) := by
      rw [h1m]
      apply Matrix.inv_eq_right_inv
      rw [Matrix.diagonal_mul_diagonal]
      ext i j; by_cases hij : i = j
      · subst hij; by_cases hdi : d i = 1
        · simp [hdi, mul_inv_cancel₀ (hne _)]
        · simp [hdi]
      · simp [hij]
    have hcay_exp : ∀ x : ℝ, (1 + Complex.I * (x : ℂ)) * (1 - Complex.I * (x : ℂ))⁻¹ =
        Complex.exp (((2 * Real.arctan x : ℝ) : ℂ) * Complex.I) := by
      intro x
      -- Notice (1 + i x)/(1 - i x) = -(x - i)/(x + i) = -exp((π + 2 arctan x) i) = exp(2 arctan x * i)!
      have h1 := exp_pi_add_two_arctan_mul_I x
      rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I] at h1
      have h2 : Complex.exp (((2 * Real.arctan x : ℝ) : ℂ) * Complex.I) =
          -(((x : ℂ) - Complex.I) / ((x : ℂ) + Complex.I)) := by linear_combination -h1
      rw [h2, ← div_eq_mul_inv]
      have hden1 : (1 - Complex.I * (x : ℂ)) ≠ 0 := hne x
      have hden2 : ((x : ℂ) + Complex.I) ≠ 0 := fun h0 => by
        have := congrArg Complex.im h0; simp at this
      rw [neg_div, div_eq_div_iff hden1 hden2]
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination (-(x : ℂ) ^ 2 - 1) * hI2
    unfold Uhom
    rw [h1p, h1m_inv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij
      by_cases hdi : d i = 1
      · simp only [Matrix.diagonal_apply_eq, hdi, ↓reduceIte, one_mul, hcay_exp]
      · simp only [Matrix.diagonal_apply_eq, hdi, ↓reduceIte, mul_one]
    · simp [hij]
  -- Continuity of Uhom on [0, 1] × (Icc 0 1 ∩ [t₀ - δ, t₀ + δ])
  have hUhom_cont : ∀ a b : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 → a ≤ b →
      (∀ t ∈ Set.Icc a b, |t - t₀| ≤ δ) →
      ContinuousOn (fun p : ℝ × ℝ => Uhom p.1 p.2) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc a b) := by
    intro a b ha hb _ hab_δ
    have hV_ab : ContinuousOn V (Set.Icc a b) := hV_cont.mono fun t ht => ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩
    have hB_ab : ContinuousOn B (Set.Icc a b) := by
      unfold B
      have hinv : ContinuousOn (fun t => (1 + V t)⁻¹) (Set.Icc a b) := fun t ht =>
        ContinuousAt.comp_continuousWithinAt (g := fun M : Matrix (Idx n) (Idx n) ℂ => M⁻¹)
          (continuousAt_matrix_inv (𝕜 := ℂ) _
            (hδ₀_sub ⟨by simpa only [Metric.mem_ball, Real.dist_eq] using lt_of_le_of_lt (hab_δ t ht) hδ_lt_δ₀,
              ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩⟩).2)
          ((continuousOn_const.add hV_ab) t ht)
      exact continuousOn_const.smul ((continuousOn_const.sub hV_ab).mul hinv)
    have hBhom_c : ContinuousOn (fun p : ℝ × ℝ => Bhom p.1 p.2) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc a b) :=
      ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_fst)).continuousOn.smul
        (hB_ab.comp continuousOn_snd fun p hp => hp.2)).add
        ((Complex.continuous_ofReal.comp
          ((continuous_fst.mul (continuous_snd.sub continuous_const)).div_const 2)).continuousOn.smul
          continuousOn_const)
    have h1m_inv : ContinuousOn (fun p : ℝ × ℝ => (1 - Complex.I • Bhom p.1 p.2)⁻¹)
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc a b) := fun p hp =>
      ContinuousAt.comp_continuousWithinAt (g := fun M : Matrix (Idx n) (Idx n) ℂ => M⁻¹)
        (continuousAt_matrix_inv (𝕜 := ℂ) _
          (cayley_unitary_of_hermitian (hBhom_herm p.1 p.2 ⟨ha.1.trans hp.2.1, hp.2.2.trans hb.2⟩
            (lt_of_le_of_lt (hab_δ p.2 hp.2) hδ_lt_δ₀))).1)
        ((continuousOn_const.sub (continuousOn_const.smul hBhom_c)) p hp)
    exact continuousOn_const.mul ((continuousOn_const.add (continuousOn_const.smul hBhom_c)).mul h1m_inv)
  -- Homotopy comparison lemma on any `[t₀, t]` (or `[t₁, t₂]`) inside `[t₀ - δ, t₀ + δ]`!
  -- Part 1: t₀ = 0 with A 0 = id, α 0 = 0
  have hpart1 : t₀ = 0 → A 0 = LinearMap.id → α 0 = 0 → ∀ t ∈ Set.Ioc (0 : ℝ) (min 1 δ),
      (α t - angleSum (souriauW (A t))) / (2 * Real.pi) = ((s_val : ℝ) - 2 * (n : ℝ)) / 2 := by
    intro ht0 hA0 hα0 t ht
    subst ht0
    have hd_all1 : ∀ i : Idx n, d i = 1 := by
      have hD1 : D = 1 := by
        calc D = Qᴴ * souriauW (A 0) * Q := hWdiag.symm
          _ = Qᴴ * 1 * Q := by rw [hA0, souriauW_id]
          _ = 1 := by rw [Matrix.mul_one, hQ.1]
      intro i
      have := congrFun (congrFun hD1 i) i
      simpa only [D, Matrix.diagonal_apply_eq, Matrix.one_apply_eq] using this
    have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.trans (min_le_left _ _)⟩
    have ht_δ : |t - 0| ≤ δ := by rw [sub_zero, abs_of_pos ht.1]; exact ht.2.trans (min_le_right _ _)
    have hU0_t₀ : ∀ r ∈ Set.Icc (0 : ℝ) 1, Uhom r 0 = 1 := by
      intro r _
      have hD1 : D = 1 := by ext i j; by_cases hij : i = j <;> simp [D, hij, hd_all1]
      have : Bhom r 0 = 0 := by simp [Bhom, hB_t₀]
      simp [Uhom, this, hD1]
    let F : ℝ → ℝ → ℂ := fun r u => (Uhom r (u * t)).det
    have hUc := hUhom_cont 0 t (Set.left_mem_Icc.mpr zero_le_one) ht_mem ht.1.le fun s hs => by
      rw [sub_zero, abs_of_nonneg hs.1]; exact hs.2.trans (ht.2.trans (min_le_right _ _))
    have hFcont : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
      continuous_matrix_det.comp_continuousOn (hUc.comp
        (continuousOn_fst.prod (continuousOn_snd.mul continuousOn_const))
        fun p hp => ⟨hp.1, ⟨mul_nonneg hp.2.1 ht.1.le, mul_le_of_le_one_left ht.1.le hp.2.2⟩⟩)
    have hFnorm : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖F r u‖ = 1 := fun r hr u hu => by
      have hu_mem : u * t ∈ Set.Icc (0 : ℝ) 1 := ⟨mul_nonneg hu.1 ht.1.le, (mul_le_of_le_one_left ht.1.le hu.2).trans ht_mem.2⟩
      have hu_δ : |u * t - 0| < δ₀ := lt_of_le_of_lt (by
        rw [sub_zero, abs_of_nonneg (mul_nonneg hu.1 ht.1.le)]
        exact (mul_le_of_le_one_left ht.1.le hu.2).trans (ht.2.trans (min_le_right _ _))) hδ_lt_δ₀
      exact norm_det_unitary (hUhom_unit r (u * t) hu_mem hu_δ)
    have hF0 : ∀ r ∈ Set.Icc (0 : ℝ) 1, F r 0 = 1 := fun r hr => by
      simp [F, hU0_t₀ r hr]
    have hphase_c := continuousOn_phaseLiftEnd hFcont hFnorm hF0
    have hUrt_c : ContinuousOn (fun r => Uhom r t) (Set.Icc 0 1) :=
      hUc.comp (continuousOn_id.prod continuousOn_const) fun r hr => ⟨hr, ⟨ht.1.le, le_rfl⟩⟩
    have hSig_c : ContinuousOn (fun r => angleSum (Uhom r t)) (Set.Icc 0 1) :=
      continuousOn_angleSum hUrt_c
        (fun r hr => hUhom_unit r t ht_mem (lt_of_le_of_lt ht_δ hδ_lt_δ₀))
        (fun r hr => hUhom_nondeg r hr t ht_mem ht.1.ne' ht_δ)
    have hconst := const_of_continuousOn_int zero_le_one
      (f := fun r => (phaseLiftEnd (F r) - angleSum (Uhom r t)) / (2 * Real.pi))
      ((hphase_c.sub hSig_c).div_const (2 * Real.pi))
      (fun r hr => by
        have hFr_c : ContinuousOn (F r) (Set.Icc 0 1) :=
          hFcont.comp (continuousOn_const.prod continuousOn_id) fun u hu => ⟨hr, hu⟩
        have hexp : Complex.exp ((phaseLiftEnd (F r) : ℂ) * Complex.I) =
            Complex.exp ((angleSum (Uhom r t) : ℂ) * Complex.I) := by
          rw [exp_phaseLiftEnd hFr_c (hFnorm r hr) (hF0 r hr),
            exp_angleSum_mul_I (hUhom_unit r t ht_mem (lt_of_le_of_lt ht_δ hδ_lt_δ₀))
              (hUhom_nondeg r hr t ht_mem ht.1.ne' ht_δ)]
          simp [F]
        obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
        have him := congrArg Complex.im hk
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          Complex.add_im, Complex.intCast_re, Complex.intCast_im, Complex.ofReal_mul,
          Complex.ofReal_ofNat, mul_one, mul_zero, add_zero, zero_mul, zero_add] at him
        refine ⟨k, ?_⟩
        have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
        rw [div_eq_iff h2pi]; linarith)
      1 (Set.right_mem_Icc.mpr zero_le_one)
    -- Evaluate at r = 0
    have hF0_val : phaseLiftEnd (F 0) = α t := by
      have hFr_c : ContinuousOn (F 0) (Set.Icc 0 1) :=
        hFcont.comp (continuousOn_const.prod continuousOn_id) fun u hu => ⟨Set.left_mem_Icc.mpr zero_le_one, hu⟩
      have hαu : ContinuousOn (fun u => α (u * t)) (Set.Icc 0 1) :=
        hα_cont.comp (continuousOn_id.mul continuousOn_const) fun u hu =>
          ⟨mul_nonneg hu.1 ht.1.le, (mul_le_of_le_one_left ht.1.le hu.2).trans ht_mem.2⟩
      have hαu_exp : ∀ u ∈ Set.Icc (0 : ℝ) 1, Complex.exp ((α (u * t) : ℂ) * Complex.I) = F 0 u := by
        intro u hu
        have hu_mem : u * t ∈ Set.Icc (0 : ℝ) 1 := ⟨mul_nonneg hu.1 ht.1.le, (mul_le_of_le_one_left ht.1.le hu.2).trans ht_mem.2⟩
        have hu_δ : |u * t - 0| < δ₀ := lt_of_le_of_lt (by
          rw [sub_zero, abs_of_nonneg (mul_nonneg hu.1 ht.1.le)]
          exact (mul_le_of_le_one_left ht.1.le hu.2).trans (ht.2.trans (min_le_right _ _))) hδ_lt_δ₀
        rw [hα_exp (u * t) hu_mem]
        simp only [F, hUhom_r0 (u * t) hu_mem hu_δ, hWt_det]
      rw [phaseLiftEnd_eq_of_lift hFr_c (hFnorm 0 (Set.left_mem_Icc.mpr zero_le_one))
        (hF0 0 (Set.left_mem_Icc.mpr zero_le_one)) hαu hαu_exp]
      simp [hα0]
    have hSig0_val : angleSum (Uhom 0 t) = angleSum (souriauW (A t)) := by
      rw [hUhom_r0 t ht_mem (lt_of_le_of_lt ht_δ hδ_lt_δ₀)]
      exact hWt_angle t ht_mem (hisol t ht_mem ht.1.ne' ht_δ)
    -- Evaluate at r = 1
    have hF1_val : phaseLiftEnd (F 1) = ∑ i : Idx n, 2 * Real.arctan (t * μ i / 2) := by
      have hFr_c : ContinuousOn (F 1) (Set.Icc 0 1) :=
        hFcont.comp (continuousOn_const.prod continuousOn_id) fun u hu => ⟨Set.right_mem_Icc.mpr zero_le_one, hu⟩
      let β : ℝ → ℝ := fun u => ∑ i : Idx n, 2 * Real.arctan ((u * t) * μ i / 2)
      have hβc : ContinuousOn β (Set.Icc 0 1) := by
        refine continuousOn_finset_sum _ fun i _ => continuousOn_const.mul ?_
        exact (Real.continuous_arctan.comp
          ((((continuous_id.mul continuous_const).mul continuous_const).div_const 2))).continuousOn
      have hβexp : ∀ u ∈ Set.Icc (0 : ℝ) 1, Complex.exp ((β u : ℂ) * Complex.I) = F 1 u := by
        intro u _
        simp only [F, hUhom_1_diag (u * t), hd_all1, ↓reduceIte, sub_zero, Matrix.det_diagonal, β]
        push_cast
        rw [Finset.sum_mul, Complex.exp_sum]
        refine Finset.prod_congr rfl fun i _ => ?_
        congr 1; push_cast; ring
      rw [phaseLiftEnd_eq_of_lift hFr_c (hFnorm 1 (Set.right_mem_Icc.mpr zero_le_one))
        (hF0 1 (Set.right_mem_Icc.mpr zero_le_one)) hβc hβexp]
      simp [β]
    let φ₁ : Idx n → ℝ := fun i =>
      if 0 < μ i then 2 * Real.arctan (t * μ i / 2)
      else 2 * Real.pi + 2 * Real.arctan (t * μ i / 2)
    have hφ₁_range : ∀ i, 0 < φ₁ i ∧ φ₁ i < 2 * Real.pi := by
      intro i
      by_cases hpos : 0 < μ i
      · simp only [φ₁, hpos, ↓reduceIte]
        have harg_pos : 0 < t * μ i / 2 := by positivity
        have h1 : 0 < Real.arctan (t * μ i / 2) := by
          rw [← Real.arctan_zero]; exact Real.arctan_strictMono harg_pos
        have h2 : Real.arctan (t * μ i / 2) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
        exact ⟨by linarith, by linarith⟩
      · have hneg : μ i < 0 := lt_of_le_of_ne (le_of_not_gt hpos) (hμ_ne0 i (hd_all1 i))
        simp only [φ₁, hpos, ↓reduceIte]
        have harg_neg : t * μ i / 2 < 0 := by nlinarith [ht.1]
        have h1 : Real.arctan (t * μ i / 2) < 0 := by
          rw [← Real.arctan_zero]; exact Real.arctan_strictMono harg_neg
        have h2 : -(Real.pi / 2) < Real.arctan (t * μ i / 2) := Real.neg_pi_div_two_lt_arctan _
        exact ⟨by linarith, by linarith⟩
    have hU1_eq : Uhom 1 t = Matrix.diagonal (fun i => Complex.exp ((φ₁ i : ℂ) * Complex.I)) := by
      rw [hUhom_1_diag t]
      congr 1; ext i
      simp only [hd_all1 i, ↓reduceIte, sub_zero]
      by_cases hpos : 0 < μ i
      · simp [φ₁, hpos]
      · simp only [φ₁, hpos, ↓reduceIte, Complex.ofReal_add, add_mul, Complex.exp_add]
        have h2pi : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
          have : ((2 * Real.pi : ℝ) : ℂ) * Complex.I = (1 : ℤ) * (2 * Real.pi * Complex.I) := by push_cast; ring
          rw [this, Complex.exp_int_mul_two_pi_mul_I]
        rw [h2pi, one_mul]
    have hSig1_val : angleSum (Uhom 1 t) =
        (∑ i : Idx n, 2 * Real.arctan (t * μ i / 2)) +
          2 * Real.pi * ((Finset.univ.filter fun i : Idx n => d i = 1 ∧ μ i < 0).card : ℝ) := by
      rw [hU1_eq, angleSum_diagonal_exp φ₁ hφ₁_range]
      have hsplit : ∀ i : Idx n, φ₁ i =
          2 * Real.arctan (t * μ i / 2) + if d i = 1 ∧ μ i < 0 then 2 * Real.pi else 0 := by
        intro i
        by_cases hpos : 0 < μ i
        · have hnot : ¬ (d i = 1 ∧ μ i < 0) := fun h => by linarith [h.2]
          simp [φ₁, hpos, hnot]
        · have hneg : μ i < 0 := lt_of_le_of_ne (le_of_not_gt hpos) (hμ_ne0 i (hd_all1 i))
          have hmem : d i = 1 ∧ μ i < 0 := ⟨hd_all1 i, hneg⟩
          simp [φ₁, hpos, hmem]; ring
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        nsmul_eq_mul, mul_comm]
    rw [← hF0_val, ← hSig0_val, ← hconst, hF1_val, hSig1_val]
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hcard_all : (Finset.univ.filter fun i : Idx n => d i = 1).card = 2 * n := by
      have hf : (Finset.univ.filter fun i : Idx n => d i = 1) = Finset.univ := by
        ext i; simp [hd_all1 i]
      rw [hf, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, two_mul]
    have hneg_val : -((Finset.univ.filter fun i : Idx n => d i = 1 ∧ μ i < 0).card : ℝ) =
        ((s_val : ℝ) - 2 * (n : ℝ)) / 2 := by
      have h1 : ((Finset.univ.filter fun i : Idx n => d i = 1 ∧ 0 < μ i).card : ℝ) -
          ((Finset.univ.filter fun i : Idx n => d i = 1 ∧ μ i < 0).card : ℝ) = (s_val : ℝ) := by
        exact_mod_cast hsig_cnt
      have h2 : ((Finset.univ.filter fun i : Idx n => d i = 1 ∧ 0 < μ i).card : ℝ) +
          ((Finset.univ.filter fun i : Idx n => d i = 1 ∧ μ i < 0).card : ℝ) = 2 * (n : ℝ) := by
        have h3 : ((Finset.univ.filter fun i : Idx n => d i = 1 ∧ 0 < μ i).card : ℤ) +
            ((Finset.univ.filter fun i : Idx n => d i = 1 ∧ μ i < 0).card : ℤ) = 2 * (n : ℤ) := by
          rw [hcard_sum, hcard_all]; push_cast; ring
        exact_mod_cast h3
      linarith
    rw [← hneg_val]
    field_simp [h2pi]
    ring
  -- Part 2: 0 < t₀ < 1, jump from t₁ < t₀ to t₂ > t₀
  have hpart2 : 0 < t₀ → t₀ < 1 →
      ∀ t₁ ∈ Set.Ico (max 0 (t₀ - δ)) t₀, ∀ t₂ ∈ Set.Ioc t₀ (min 1 (t₀ + δ)),
        (α t₂ - angleSum (souriauW (A t₂))) / (2 * Real.pi) -
          (α t₁ - angleSum (souriauW (A t₁))) / (2 * Real.pi) = s_val := by
    intro ht₀_pos ht₀_lt1 t₁ ht₁ t₂ ht₂
    have ht₁_mem : t₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨(le_max_left _ _).trans ht₁.1, ht₁.2.le.trans ht₀_lt1.le⟩
    have ht₂_mem : t₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨ht₀_pos.le.trans ht₂.1.le, ht₂.2.trans (min_le_left _ _)⟩
    have ht₁_δ : |t₁ - t₀| ≤ δ := by
      rw [abs_of_neg (sub_neg.mpr ht₁.2)]
      linarith [(le_max_right (0 : ℝ) (t₀ - δ)).trans ht₁.1]
    have ht₂_δ : |t₂ - t₀| ≤ δ := by
      rw [abs_of_pos (sub_pos.mpr ht₂.1)]
      linarith [ht₂.2.trans (min_le_right (1 : ℝ) (t₀ + δ))]
    have ht₁₂ : t₁ ≤ t₂ := ht₁.2.le.trans ht₂.1.le
    have hUc := hUhom_cont t₁ t₂ ht₁_mem ht₂_mem ht₁₂ fun s hs => by
      rw [abs_le]
      constructor
      · linarith [(le_max_right (0 : ℝ) (t₀ - δ)).trans ht₁.1, hs.1]
      · linarith [ht₂.2.trans (min_le_right (1 : ℝ) (t₀ + δ)), hs.2]
    let seg : ℝ → ℝ := fun u => t₁ + u * (t₂ - t₁)
    have hseg_mem : ∀ u ∈ Set.Icc (0 : ℝ) 1, seg u ∈ Set.Icc t₁ t₂ := fun u hu =>
      ⟨by nlinarith [hu.1, ht₁₂], by nlinarith [hu.2, ht₁₂]⟩
    have hseg_01 : ∀ u ∈ Set.Icc (0 : ℝ) 1, seg u ∈ Set.Icc (0 : ℝ) 1 := fun u hu =>
      ⟨ht₁_mem.1.trans (hseg_mem u hu).1, (hseg_mem u hu).2.trans ht₂_mem.2⟩
    have hseg_δ : ∀ u ∈ Set.Icc (0 : ℝ) 1, |seg u - t₀| ≤ δ := fun u hu => by
      rw [abs_le]
      constructor
      · linarith [(le_max_right (0 : ℝ) (t₀ - δ)).trans ht₁.1, (hseg_mem u hu).1]
      · linarith [ht₂.2.trans (min_le_right (1 : ℝ) (t₀ + δ)), (hseg_mem u hu).2]
    let F : ℝ → ℝ → ℂ := fun r u => (Uhom r (seg u)).det / (Uhom r t₁).det
    have hUrt1_c : ContinuousOn (fun r => Uhom r t₁) (Set.Icc 0 1) :=
      hUc.comp (continuousOn_id.prod continuousOn_const) fun r hr => ⟨hr, Set.left_mem_Icc.mpr ht₁₂⟩
    have hUrt2_c : ContinuousOn (fun r => Uhom r t₂) (Set.Icc 0 1) :=
      hUc.comp (continuousOn_id.prod continuousOn_const) fun r hr => ⟨hr, Set.right_mem_Icc.mpr ht₁₂⟩
    have hFcont : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
      have hnum : ContinuousOn (fun p : ℝ × ℝ => (Uhom p.1 (seg p.2)).det) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
        continuous_matrix_det.comp_continuousOn (hUc.comp
          (continuousOn_fst.prod (continuousOn_const.add (continuousOn_snd.mul continuousOn_const)))
          fun p hp => ⟨hp.1, hseg_mem p.2 hp.2⟩)
      have hden : ContinuousOn (fun p : ℝ × ℝ => (Uhom p.1 t₁).det) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
        continuous_matrix_det.comp_continuousOn (hUrt1_c.comp continuousOn_fst fun p hp => hp.1)
      refine hnum.div hden fun p hp h0 => ?_
      have hn := norm_det_unitary (hUhom_unit p.1 t₁ ht₁_mem (lt_of_le_of_lt ht₁_δ hδ_lt_δ₀))
      rw [h0, norm_zero] at hn; norm_num at hn
    have hFnorm : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖F r u‖ = 1 := fun r hr u hu => by
      rw [norm_div, norm_det_unitary (hUhom_unit r (seg u) (hseg_01 u hu) (lt_of_le_of_lt (hseg_δ u hu) hδ_lt_δ₀)),
        norm_det_unitary (hUhom_unit r t₁ ht₁_mem (lt_of_le_of_lt ht₁_δ hδ_lt_δ₀)), div_one]
    have hF0 : ∀ r ∈ Set.Icc (0 : ℝ) 1, F r 0 = 1 := fun r hr => by
      have hne : (Uhom r t₁).det ≠ 0 := fun h0 => by
        have hn := norm_det_unitary (hUhom_unit r t₁ ht₁_mem (lt_of_le_of_lt ht₁_δ hδ_lt_δ₀))
        rw [h0, norm_zero] at hn; norm_num at hn
      simp [F, seg, div_self hne]
    have hphase_c := continuousOn_phaseLiftEnd hFcont hFnorm hF0
    have hSig1_c : ContinuousOn (fun r => angleSum (Uhom r t₁)) (Set.Icc 0 1) :=
      continuousOn_angleSum hUrt1_c
        (fun r hr => hUhom_unit r t₁ ht₁_mem (lt_of_le_of_lt ht₁_δ hδ_lt_δ₀))
        (fun r hr => hUhom_nondeg r hr t₁ ht₁_mem ht₁.2.ne ht₁_δ)
    have hSig2_c : ContinuousOn (fun r => angleSum (Uhom r t₂)) (Set.Icc 0 1) :=
      continuousOn_angleSum hUrt2_c
        (fun r hr => hUhom_unit r t₂ ht₂_mem (lt_of_le_of_lt ht₂_δ hδ_lt_δ₀))
        (fun r hr => hUhom_nondeg r hr t₂ ht₂_mem ht₂.1.ne' ht₂_δ)
    have hconst := const_of_continuousOn_int zero_le_one
      (f := fun r => (phaseLiftEnd (F r) - (angleSum (Uhom r t₂) - angleSum (Uhom r t₁))) / (2 * Real.pi))
      ((hphase_c.sub (hSig2_c.sub hSig1_c)).div_const (2 * Real.pi))
      (fun r hr => by
        have hFr_c : ContinuousOn (F r) (Set.Icc 0 1) :=
          hFcont.comp (continuousOn_const.prod continuousOn_id) fun u hu => ⟨hr, hu⟩
        have hexp : Complex.exp ((phaseLiftEnd (F r) : ℂ) * Complex.I) =
            Complex.exp (((angleSum (Uhom r t₂) - angleSum (Uhom r t₁) : ℝ) : ℂ) * Complex.I) := by
          rw [exp_phaseLiftEnd hFr_c (hFnorm r hr) (hF0 r hr), Complex.ofReal_sub, sub_mul,
            Complex.exp_sub,
            exp_angleSum_mul_I (hUhom_unit r t₂ ht₂_mem (lt_of_le_of_lt ht₂_δ hδ_lt_δ₀))
              (hUhom_nondeg r hr t₂ ht₂_mem ht₂.1.ne' ht₂_δ),
            exp_angleSum_mul_I (hUhom_unit r t₁ ht₁_mem (lt_of_le_of_lt ht₁_δ hδ_lt_δ₀))
              (hUhom_nondeg r hr t₁ ht₁_mem ht₁.2.ne ht₁_δ)]
          simp [F, seg]
        obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
        have him := congrArg Complex.im hk
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          Complex.add_im, Complex.intCast_re, Complex.intCast_im, Complex.ofReal_mul,
          Complex.ofReal_ofNat, mul_one, mul_zero, add_zero, zero_mul, zero_add] at him
        refine ⟨k, ?_⟩
        have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
        rw [div_eq_iff h2pi]; linarith)
      1 (Set.right_mem_Icc.mpr zero_le_one)
    -- At r = 0
    have hF0_val : phaseLiftEnd (F 0) = α t₂ - α t₁ := by
      have hFr_c : ContinuousOn (F 0) (Set.Icc 0 1) :=
        hFcont.comp (continuousOn_const.prod continuousOn_id) fun u hu => ⟨Set.left_mem_Icc.mpr zero_le_one, hu⟩
      have hαu : ContinuousOn (fun u => α (seg u) - α t₁) (Set.Icc 0 1) :=
        (hα_cont.comp (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
          fun u hu => hseg_01 u hu).sub continuousOn_const
      have hαu_exp : ∀ u ∈ Set.Icc (0 : ℝ) 1, Complex.exp (((α (seg u) - α t₁ : ℝ) : ℂ) * Complex.I) = F 0 u := by
        intro u hu
        rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, hα_exp (seg u) (hseg_01 u hu),
          hα_exp t₁ ht₁_mem]
        simp only [F, hUhom_r0 (seg u) (hseg_01 u hu) (lt_of_le_of_lt (hseg_δ u hu) hδ_lt_δ₀),
          hUhom_r0 t₁ ht₁_mem (lt_of_le_of_lt ht₁_δ hδ_lt_δ₀), hWt_det]
      rw [phaseLiftEnd_eq_of_lift hFr_c (hFnorm 0 (Set.left_mem_Icc.mpr zero_le_one))
        (hF0 0 (Set.left_mem_Icc.mpr zero_le_one)) hαu hαu_exp]
      simp [seg]
    have hSig0_1 : angleSum (Uhom 0 t₁) = angleSum (souriauW (A t₁)) := by
      rw [hUhom_r0 t₁ ht₁_mem (lt_of_le_of_lt ht₁_δ hδ_lt_δ₀)]
      exact hWt_angle t₁ ht₁_mem (hisol t₁ ht₁_mem ht₁.2.ne ht₁_δ)
    have hSig0_2 : angleSum (Uhom 0 t₂) = angleSum (souriauW (A t₂)) := by
      rw [hUhom_r0 t₂ ht₂_mem (lt_of_le_of_lt ht₂_δ hδ_lt_δ₀)]
      exact hWt_angle t₂ ht₂_mem (hisol t₂ ht₂_mem ht₂.1.ne' ht₂_δ)
    -- At r = 1
    have hF1_val : phaseLiftEnd (F 1) =
        ∑ i ∈ I₁, (2 * Real.arctan ((t₂ - t₀) * μ i / 2) - 2 * Real.arctan ((t₁ - t₀) * μ i / 2)) := by
      have hFr_c : ContinuousOn (F 1) (Set.Icc 0 1) :=
        hFcont.comp (continuousOn_const.prod continuousOn_id) fun u hu => ⟨Set.right_mem_Icc.mpr zero_le_one, hu⟩
      let β : ℝ → ℝ := fun u =>
        ∑ i ∈ I₁, (2 * Real.arctan ((seg u - t₀) * μ i / 2) - 2 * Real.arctan ((t₁ - t₀) * μ i / 2))
      have hβc : ContinuousOn β (Set.Icc 0 1) := by
        refine continuousOn_finset_sum _ fun i _ => ?_
        refine (continuousOn_const.mul ?_).sub continuousOn_const
        exact (Real.continuous_arctan.comp
          ((((continuous_const.add (continuous_id.mul continuous_const)).sub continuous_const).mul
            continuous_const).div_const 2)).continuousOn
      have hβexp : ∀ u ∈ Set.Icc (0 : ℝ) 1, Complex.exp ((β u : ℂ) * Complex.I) = F 1 u := by
        intro u _
        simp only [F, hUhom_1_diag (seg u), hUhom_1_diag t₁, Matrix.det_diagonal, β]
        rw [← Finset.prod_div_distrib]
        have hsplit : ∏ i : Idx n,
            ((if d i = 1 then Complex.exp (((2 * Real.arctan ((seg u - t₀) * μ i / 2) : ℝ) : ℂ) * Complex.I) else d i) /
             (if d i = 1 then Complex.exp (((2 * Real.arctan ((t₁ - t₀) * μ i / 2) : ℝ) : ℂ) * Complex.I) else d i)) =
            ∏ i ∈ I₁, Complex.exp (((2 * Real.arctan ((seg u - t₀) * μ i / 2) -
              2 * Real.arctan ((t₁ - t₀) * μ i / 2) : ℝ) : ℂ) * Complex.I) := by
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => d i = 1)]
          have hI2_one : ∏ i ∈ Finset.univ.filter (fun i => ¬ d i = 1),
              ((if d i = 1 then Complex.exp (((2 * Real.arctan ((seg u - t₀) * μ i / 2) : ℝ) : ℂ) * Complex.I) else d i) /
               (if d i = 1 then Complex.exp (((2 * Real.arctan ((t₁ - t₀) * μ i / 2) : ℝ) : ℂ) * Complex.I) else d i)) = 1 :=
            Finset.prod_eq_one fun i hi => by
              have hni : ¬ d i = 1 := (Finset.mem_filter.mp hi).2
              have hdne : d i ≠ 0 := fun h0 => by have := hd_norm i; rw [h0, norm_zero] at this; norm_num at this
              simp [hni, div_self hdne]
          rw [hI2_one, mul_one]
          refine Finset.prod_congr rfl fun i hi => ?_
          have hdi : d i = 1 := (Finset.mem_filter.mp hi).2
          simp only [hdi, ↓reduceIte, Complex.ofReal_sub, sub_mul, Complex.exp_sub]
        rw [hsplit]
        push_cast
        rw [Finset.sum_mul, Complex.exp_sum]
        refine Finset.prod_congr rfl fun i _ => by congr 1; push_cast; ring
      rw [phaseLiftEnd_eq_of_lift hFr_c (hFnorm 1 (Set.right_mem_Icc.mpr zero_le_one))
        (hF0 1 (Set.right_mem_Icc.mpr zero_le_one)) hβc hβexp]
      simp [β, seg]
    -- Evaluate angleSum (Uhom 1 t₂) and angleSum (Uhom 1 t₁) via diagonal formula
    let φ_r : Idx n → ℝ := fun i =>
      if d i = 1 then
        if 0 < μ i then 2 * Real.arctan ((t₂ - t₀) * μ i / 2)
        else 2 * Real.pi + 2 * Real.arctan ((t₂ - t₀) * μ i / 2)
      else φ_I2 i
    let φ_l : Idx n → ℝ := fun i =>
      if d i = 1 then
        if 0 < μ i then 2 * Real.pi + 2 * Real.arctan ((t₁ - t₀) * μ i / 2)
        else 2 * Real.arctan ((t₁ - t₀) * μ i / 2)
      else φ_I2 i
    have hφr_range : ∀ i, 0 < φ_r i ∧ φ_r i < 2 * Real.pi := by
      intro i
      by_cases hdi : d i = 1
      · by_cases hpos : 0 < μ i
        · simp only [φ_r, hdi, hpos, ↓reduceIte]
          have harg : 0 < (t₂ - t₀) * μ i / 2 := div_pos (mul_pos (sub_pos.mpr ht₂.1) hpos) (by norm_num)
          have h1 : 0 < Real.arctan ((t₂ - t₀) * μ i / 2) := by
            rw [← Real.arctan_zero]; exact Real.arctan_strictMono harg
          exact ⟨by linarith, by linarith [Real.arctan_lt_pi_div_two ((t₂ - t₀) * μ i / 2)]⟩
        · have hneg : μ i < 0 := lt_of_le_of_ne (le_of_not_gt hpos) (hμ_ne0 i hdi)
          simp only [φ_r, hdi, hpos, ↓reduceIte]
          have harg : (t₂ - t₀) * μ i / 2 < 0 := by nlinarith [ht₂.1]
          have h1 : Real.arctan ((t₂ - t₀) * μ i / 2) < 0 := by
            rw [← Real.arctan_zero]; exact Real.arctan_strictMono harg
          exact ⟨by linarith [Real.neg_pi_div_two_lt_arctan ((t₂ - t₀) * μ i / 2)], by linarith⟩
      · simp only [φ_r, hdi, ↓reduceIte]
        exact ⟨(hφ_I2 i hdi).1, (hφ_I2 i hdi).2.1⟩
    have hφl_range : ∀ i, 0 < φ_l i ∧ φ_l i < 2 * Real.pi := by
      intro i
      by_cases hdi : d i = 1
      · by_cases hpos : 0 < μ i
        · simp only [φ_l, hdi, hpos, ↓reduceIte]
          have harg : (t₁ - t₀) * μ i / 2 < 0 := by nlinarith [ht₁.2]
          have h1 : Real.arctan ((t₁ - t₀) * μ i / 2) < 0 := by
            rw [← Real.arctan_zero]; exact Real.arctan_strictMono harg
          exact ⟨by linarith [Real.neg_pi_div_two_lt_arctan ((t₁ - t₀) * μ i / 2)], by linarith⟩
        · have hneg : μ i < 0 := lt_of_le_of_ne (le_of_not_gt hpos) (hμ_ne0 i hdi)
          simp only [φ_l, hdi, hpos, ↓reduceIte]
          have harg : 0 < (t₁ - t₀) * μ i / 2 := by nlinarith [ht₁.2]
          have h1 : 0 < Real.arctan ((t₁ - t₀) * μ i / 2) := by
            rw [← Real.arctan_zero]; exact Real.arctan_strictMono harg
          exact ⟨by linarith, by linarith [Real.arctan_lt_pi_div_two ((t₁ - t₀) * μ i / 2)]⟩
      · simp only [φ_l, hdi, ↓reduceIte]
        exact ⟨(hφ_I2 i hdi).1, (hφ_I2 i hdi).2.1⟩
    have h2pi_exp : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
      have : ((2 * Real.pi : ℝ) : ℂ) * Complex.I = (1 : ℤ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    have hU1_r : Uhom 1 t₂ = Matrix.diagonal (fun i => Complex.exp ((φ_r i : ℂ) * Complex.I)) := by
      rw [hUhom_1_diag t₂]; congr 1; ext i
      by_cases hdi : d i = 1
      · by_cases hpos : 0 < μ i
        · simp [φ_r, hdi, hpos]
        · simp only [φ_r, hdi, hpos, ↓reduceIte, Complex.ofReal_add, add_mul, Complex.exp_add,
            h2pi_exp, one_mul]
      · simp only [φ_r, hdi, ↓reduceIte, (hφ_I2 i hdi).2.2]
    have hU1_l : Uhom 1 t₁ = Matrix.diagonal (fun i => Complex.exp ((φ_l i : ℂ) * Complex.I)) := by
      rw [hUhom_1_diag t₁]; congr 1; ext i
      by_cases hdi : d i = 1
      · by_cases hpos : 0 < μ i
        · simp only [φ_l, hdi, hpos, ↓reduceIte, Complex.ofReal_add, add_mul, Complex.exp_add,
            h2pi_exp, one_mul]
        · simp [φ_l, hdi, hpos]
      · simp only [φ_l, hdi, ↓reduceIte, (hφ_I2 i hdi).2.2]
    have hSig_diff : angleSum (Uhom 1 t₂) - angleSum (Uhom 1 t₁) =
        phaseLiftEnd (F 1) - 2 * Real.pi * (s_val : ℝ) := by
      rw [hU1_r, hU1_l, angleSum_diagonal_exp φ_r hφr_range, angleSum_diagonal_exp φ_l hφl_range,
        ← Finset.sum_sub_distrib, hF1_val]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => d i = 1)]
      have hI2_zero : ∑ i ∈ Finset.univ.filter (fun i => ¬ d i = 1), (φ_r i - φ_l i) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have hni : ¬ d i = 1 := (Finset.mem_filter.mp hi).2
          simp [φ_r, φ_l, hni]
      rw [hI2_zero, add_zero]
      have hsplit : ∀ i ∈ I₁, φ_r i - φ_l i =
          (2 * Real.arctan ((t₂ - t₀) * μ i / 2) - 2 * Real.arctan ((t₁ - t₀) * μ i / 2)) +
          ((if d i = 1 ∧ μ i < 0 then 2 * Real.pi else 0) -
            if d i = 1 ∧ 0 < μ i then 2 * Real.pi else 0) := by
        intro i hi
        have hdi : d i = 1 := (Finset.mem_filter.mp hi).2
        by_cases hpos : 0 < μ i
        · have hnot : ¬ (d i = 1 ∧ μ i < 0) := fun h => by linarith [h.2]
          simp [φ_r, φ_l, hdi, hpos, hnot]; ring
        · have hneg : μ i < 0 := lt_of_le_of_ne (le_of_not_gt hpos) (hμ_ne0 i hdi)
          simp [φ_r, φ_l, hdi, hpos, hneg]; ring
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have h1 : ∑ i ∈ I₁, (if d i = 1 ∧ μ i < 0 then 2 * Real.pi else 0) =
          ((Finset.univ.filter fun i : Idx n => d i = 1 ∧ μ i < 0).card : ℝ) * (2 * Real.pi) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        congr 2; ext i; simp [I₁]
      have h2 : ∑ i ∈ I₁, (if d i = 1 ∧ 0 < μ i then 2 * Real.pi else 0) =
          ((Finset.univ.filter fun i : Idx n => d i = 1 ∧ 0 < μ i).card : ℝ) * (2 * Real.pi) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        congr 2; ext i; simp [I₁]
      rw [h1, h2]
      have hs_real : ((Finset.univ.filter fun i : Idx n => d i = 1 ∧ 0 < μ i).card : ℝ) -
          ((Finset.univ.filter fun i : Idx n => d i = 1 ∧ μ i < 0).card : ℝ) = (s_val : ℝ) := by
        exact_mod_cast hsig_cnt
      linarith
    have hval0 : (α t₂ - angleSum (souriauW (A t₂))) / (2 * Real.pi) -
        (α t₁ - angleSum (souriauW (A t₁))) / (2 * Real.pi) =
        (phaseLiftEnd (F 0) - (angleSum (Uhom 0 t₂) - angleSum (Uhom 0 t₁))) / (2 * Real.pi) := by
      rw [hF0_val, hSig0_1, hSig0_2]; ring
    rw [hval0, ← hconst, hSig_diff]
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    field_simp [h2pi]
    ring
  exact ⟨δ, hδ_pos, hisol, hpart1, hpart2⟩

/-- **Property (c)**: Any `CZ.regularIndex A k` equals `canonIndexVal A`. -/
theorem regularIndex_eq_canonIndexVal {n : ℕ} {A : ℝ → CZ.Mat n} {k : ℤ}
    (hreg : CZ.regularIndex A k) : (k : ℝ) = canonIndexVal A := by
  obtain ⟨hA_cd, hsymp, hA0, hno1, S, σ, hS_mem, hsig0, hsigS, hform⟩ := hreg
  have hAcont : ∀ v, ContinuousOn (fun t => A t v) (Set.Icc 0 1) := fun v =>
    (hA_cd v).continuous.continuousOn
  have hWcont : ContinuousOn (fun t => souriauW (A t)) (Set.Icc 0 1) :=
    continuousOn_souriauW hAcont hsymp
  have hfcont : ContinuousOn (fun t => (souriauW (A t)).det) (Set.Icc 0 1) :=
    continuous_matrix_det.comp_continuousOn hWcont
  have hfnorm : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖(souriauW (A t)).det‖ = 1 := fun t ht =>
    norm_det_unitary (souriauW_mem_unitaryGroup (hsymp t ht))
  have hf0 : (souriauW (A 0)).det = 1 := by rw [hA0, souriauW_id, Matrix.det_one]
  obtain ⟨α, hα_cont, hα0, hα_exp⟩ := existsUnique_phaseLift hfcont hfnorm hf0
  let N : ℝ → ℝ := fun t => (α t - angleSum (souriauW (A t))) / (2 * Real.pi)
  have hN_const : ∀ a b : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 → a ≤ b →
      (∀ t ∈ Set.Icc a b, ¬ CZ.crossing A t) → N b = N a := by
    intro a b ha hb hab hno
    have hWab : ContinuousOn (fun t => souriauW (A t)) (Set.Icc a b) :=
      hWcont.mono fun t ht => ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩
    have hSig : ContinuousOn (fun t => angleSum (souriauW (A t))) (Set.Icc a b) :=
      continuousOn_angleSum hWab
        (fun t ht => souriauW_mem_unitaryGroup (hsymp t ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩))
        (fun t ht => (souriauW_one_sub_isUnit_iff (hsymp t ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩)).mpr
          fun hc => hno t ht hc)
    have hNc : ContinuousOn N (Set.Icc a b) :=
      ((hα_cont.mono fun t ht => ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩).sub hSig).div_const (2 * Real.pi)
    have hNint : ∀ t ∈ Set.Icc a b, ∃ m : ℤ, N t = m := by
      intro t ht
      have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩
      have hunit : IsUnit (1 - souriauW (A t)).det :=
        (souriauW_one_sub_isUnit_iff (hsymp t ht01)).mpr fun hc => hno t ht hc
      have hexp : Complex.exp ((α t : ℂ) * Complex.I) =
          Complex.exp ((angleSum (souriauW (A t)) : ℂ) * Complex.I) := by
        rw [hα_exp t ht01, exp_angleSum_mul_I (souriauW_mem_unitaryGroup (hsymp t ht01)) hunit]
      obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
      have him := congrArg Complex.im hm
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.add_im, Complex.intCast_re, Complex.intCast_im, Complex.ofReal_mul,
        Complex.ofReal_ofNat, mul_one, mul_zero, add_zero, zero_mul, zero_add] at him
      refine ⟨m, ?_⟩
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      unfold N; rw [div_eq_iff h2pi]; linarith
    exact const_of_continuousOn_int hab hNc hNint b (Set.right_mem_Icc.mpr hab)
  -- Strong induction on the number of crossings in S strictly below b
  have htelescope : ∀ (m : ℕ) (b : ℝ), b ∈ Set.Ioc (0 : ℝ) 1 → ¬ CZ.crossing A b →
      (S.filter (· < b)).card = m →
      N b = ((σ 0 : ℝ) - 2 * (n : ℝ)) / 2 + ∑ t ∈ S.filter (· < b), (σ t : ℝ) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro b hb hnob hcard
      by_cases hne : (S.filter (· < b)).Nonempty
      · -- Inductive step: let t_* be the largest crossing < b
        let tstar := (S.filter (· < b)).max' hne
        have htstar_mem : tstar ∈ S.filter (· < b) := Finset.max'_mem _ hne
        have htstar_S : tstar ∈ S := (Finset.mem_filter.mp htstar_mem).1
        have htstar_lt_b : tstar < b := (Finset.mem_filter.mp htstar_mem).2
        have htstar_Ioo : tstar ∈ Set.Ioo (0 : ℝ) 1 := ((hS_mem tstar).mp htstar_S).1
        obtain ⟨δ, hδ_pos, _, _, hjump⟩ := local_jump_at_crossing hA_cd hsymp
          ⟨htstar_Ioo.1.le, htstar_Ioo.2.le⟩ (hsigS tstar htstar_S) hα_cont hα_exp
        -- Pick t₂ ∈ (tstar, min b (tstar + δ)]
        let t₂ := min b (tstar + δ / 2)
        have ht₂_gt : tstar < t₂ := lt_min htstar_lt_b (by linarith)
        have ht₂_le_b : t₂ ≤ b := min_le_left _ _
        have ht₂_mem : t₂ ∈ Set.Ioc tstar (min 1 (tstar + δ)) :=
          ⟨ht₂_gt, le_min (ht₂_le_b.trans hb.2) ((min_le_right _ _).trans (by linarith))⟩
        -- No crossings in [t₂, b]
        have hno_right : ∀ t ∈ Set.Icc t₂ b, ¬ CZ.crossing A t := by
          intro t ht hcross
          by_cases htb : t = b
          · subst htb; exact hnob hcross
          · have ht_lt_b : t < b := lt_of_le_of_ne ht.2 htb
            have ht_S : t ∈ S := (hS_mem t).mpr ⟨⟨htstar_Ioo.1.trans (ht₂_gt.trans_le ht.1), ht_lt_b.trans_le hb.2⟩, hcross⟩
            have hle_max : t ≤ tstar := Finset.le_max' (S.filter (· < b)) t (Finset.mem_filter.mpr ⟨ht_S, ht_lt_b⟩)
            linarith [ht₂_gt, ht.1]
        have hNb_eq : N b = N t₂ := hN_const t₂ b ⟨htstar_Ioo.1.le.trans ht₂_gt.le, ht₂_le_b.trans hb.2⟩
          ⟨hb.1.le, hb.2⟩ ht₂_le_b hno_right
        -- Pick t₁ ∈ [max 0 (tstar - δ), tstar) strictly above all other crossings < tstar
        let Sprev := (S.filter (· < b)).erase tstar
        let prev : ℝ := if hp : Sprev.Nonempty then Sprev.max' hp else 0
        have hprev_lt : prev < tstar := by
          by_cases hp : Sprev.Nonempty
          · simp only [prev, hp, ↓reduceDIte]
            have hmem := Finset.max'_mem Sprev hp
            have hmem_fb := Finset.mem_of_mem_erase hmem
            have hne_ts := Finset.ne_of_mem_erase hmem
            exact lt_of_le_of_ne (Finset.le_max' _ _ hmem_fb) hne_ts
          · simp only [prev, hp, ↓reduceDIte]; exact htstar_Ioo.1
        have hprev_nn : 0 ≤ prev := by
          by_cases hp : Sprev.Nonempty
          · simp only [prev, hp, ↓reduceDIte]
            have hmem := Finset.mem_of_mem_erase (Finset.max'_mem Sprev hp)
            exact ((hS_mem _).mp (Finset.mem_filter.mp hmem).1).1.1.le
          · simp [prev, hp]
        let t₁ := max (prev + (tstar - prev) / 2) (tstar - δ / 2)
        have ht₁_gt_prev : prev < t₁ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
        have ht₁_pos : 0 < t₁ := lt_of_le_of_lt hprev_nn ht₁_gt_prev
        have ht₁_lt_ts : t₁ < tstar := max_lt (by linarith) (by linarith)
        have ht₁_mem : t₁ ∈ Set.Ico (max 0 (tstar - δ)) tstar :=
          ⟨max_le ht₁_pos.le (le_trans (by linarith) (le_max_right _ _)), ht₁_lt_ts⟩
        have hfilter_eq : S.filter (· < t₁) = Sprev := by
          ext t
          simp only [Sprev, Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨htS, htt₁⟩
            exact ⟨(htt₁.trans ht₁_lt_ts).ne, htS, htt₁.trans (ht₁_lt_ts.trans htstar_lt_b)⟩
          · rintro ⟨htne, htS, htb⟩
            refine ⟨htS, ?_⟩
            have hp : Sprev.Nonempty := ⟨t, Finset.mem_erase.mpr ⟨htne, Finset.mem_filter.mpr ⟨htS, htb⟩⟩⟩
            have hle : t ≤ prev := by
              simp only [prev, hp, ↓reduceDIte]
              exact Finset.le_max' Sprev t (Finset.mem_erase.mpr ⟨htne, Finset.mem_filter.mpr ⟨htS, htb⟩⟩)
            exact lt_of_le_of_lt hle ht₁_gt_prev
        have hno_t₁ : ¬ CZ.crossing A t₁ := by
          intro hcross
          have ht₁_S : t₁ ∈ S := (hS_mem t₁).mpr ⟨⟨ht₁_pos, ht₁_lt_ts.trans htstar_Ioo.2⟩, hcross⟩
          have ht₁_prev : t₁ ∈ Sprev := Finset.mem_erase.mpr ⟨ht₁_lt_ts.ne,
            Finset.mem_filter.mpr ⟨ht₁_S, ht₁_lt_ts.trans htstar_lt_b⟩⟩
          have hp : Sprev.Nonempty := ⟨t₁, ht₁_prev⟩
          have hle : t₁ ≤ prev := by simp only [prev, hp, ↓reduceDIte]; exact Finset.le_max' Sprev t₁ ht₁_prev
          linarith
        have hcard_lt : (S.filter (· < t₁)).card < m := by
          rw [hfilter_eq, ← hcard]
          exact Finset.card_erase_lt_of_mem htstar_mem
        have hIH := ih (S.filter (· < t₁)).card hcard_lt t₁ ⟨ht₁_pos, ht₁_lt_ts.le.trans htstar_Ioo.2.le⟩ hno_t₁ rfl
        have hJ := hjump htstar_Ioo.1 htstar_Ioo.2 t₁ ht₁_mem t₂ ht₂_mem
        rw [hNb_eq]
        have hsum_eq : ∑ t ∈ S.filter (· < b), (σ t : ℝ) =
            (∑ t ∈ Sprev, (σ t : ℝ)) + (σ tstar : ℝ) := by
          rw [← Finset.sum_erase_add _ _ htstar_mem]
        rw [hsum_eq, ← hfilter_eq]
        change N t₂ = _
        have hJ' : N t₂ - N t₁ = (σ tstar : ℝ) := hJ
        linarith
      · -- Base case: S.filter (· < b) = ∅, no crossings in (0, b]
        rw [Finset.not_nonempty_iff_eq_empty] at hne
        obtain ⟨δ, hδ_pos, _, hjump0, _⟩ := local_jump_at_crossing hA_cd hsymp
          (Set.left_mem_Icc.mpr zero_le_one) hsig0 hα_cont hα_exp
        let t₁ := min b (δ / 2)
        have ht₁_pos : 0 < t₁ := lt_min hb.1 (by positivity)
        have ht₁_le_b : t₁ ≤ b := min_le_left _ _
        have ht₁_mem : t₁ ∈ Set.Ioc (0 : ℝ) (min 1 δ) :=
          ⟨ht₁_pos, le_min (ht₁_le_b.trans hb.2) ((min_le_right _ _).trans (by linarith))⟩
        have hno_right : ∀ t ∈ Set.Icc t₁ b, ¬ CZ.crossing A t := by
          intro t ht hcross
          by_cases htb : t = b
          · subst htb; exact hnob hcross
          · have ht_lt_b : t < b := lt_of_le_of_ne ht.2 htb
            have ht_S : t ∈ S := (hS_mem t).mpr ⟨⟨ht₁_pos.trans_le ht.1, ht_lt_b.trans_le hb.2⟩, hcross⟩
            have hmem : t ∈ S.filter (· < b) := Finset.mem_filter.mpr ⟨ht_S, ht_lt_b⟩
            rw [hne] at hmem
            exact Finset.not_mem_empty _ hmem
        have hNb_eq : N b = N t₁ := hN_const t₁ b ⟨ht₁_pos.le, ht₁_le_b.trans hb.2⟩
          ⟨hb.1.le, hb.2⟩ ht₁_le_b hno_right
        rw [hNb_eq, hne, Finset.sum_empty, add_zero]
        exact hjump0 rfl hA0 hα0 t₁ ht₁_mem
  have hfilter1 : S.filter (· < (1 : ℝ)) = S := by
    ext t
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro ht
    exact ((hS_mem t).mp ht).1.2
  have hN1 := htelescope (S.filter (· < (1 : ℝ))).card 1 ⟨zero_lt_one, le_rfl⟩ hno1 rfl
  rw [hfilter1] at hN1
  have hphase1 : phaseLiftEnd (fun t => (souriauW (A t)).det) = α 1 := by
    rw [phaseLiftEnd_eq_of_lift hfcont hfnorm hf0 hα_cont hα_exp, hα0, sub_zero]
  have hcanon : canonIndexVal A = N 1 + 2 * (n : ℝ) := by
    unfold canonIndexVal N
    rw [hphase1]
  have hformR : 2 * ((k : ℝ) - (n : ℝ)) = (σ 0 : ℝ) + 2 * ∑ t ∈ S, (σ t : ℝ) := by
    have h1 : (2 * (k - (n : ℤ)) : ℤ) = σ 0 + 2 * ∑ t ∈ S, σ t := hform
    have h2 : ((2 * (k - (n : ℤ)) : ℤ) : ℝ) = ((σ 0 + 2 * ∑ t ∈ S, σ t : ℤ) : ℝ) := by
      exact_mod_cast h1
    push_cast at h2
    exact h2
  linarith

/-- **Uniqueness bridge**: any `CZ.index A k` satisfies `(k : ℝ) = canonIndexVal A`. -/
theorem index_eq_canonIndexVal {n : ℕ} {A : ℝ → CZ.Mat n} {k : ℤ}
    (hA0 : A 0 = LinearMap.id) (hA1 : ¬ CZ.crossing A 1)
    (hidx : CZ.index A k) : (k : ℝ) = canonIndexVal A := by
  obtain ⟨B, hBcont, hBsymp, hBend, hB0, hB1reg⟩ := hidx
  have hB_end_all : ∀ s ∈ Set.Icc (0 : ℝ) 1, B s 0 = LinearMap.id ∧ ¬ CZ.crossing (B s) 1 := by
    intro s hs
    refine ⟨(hBend s hs).1.trans hA0, ?_⟩
    rintro ⟨v, hv0, hv⟩
    rw [(hBend s hs).2] at hv
    exact hA1 ⟨v, hv0, hv⟩
  have hhom := canonIndexVal_homotopy hBcont hBsymp hB_end_all
  have hreg := regularIndex_eq_canonIndexVal hB1reg
  -- Also canonIndexVal (B 0) = canonIndexVal A since B 0 t = A t for all t ∈ [0, 1]
  have hB0_eq : canonIndexVal (B 0) = canonIndexVal A := by
    have hB0c : ∀ v, ContinuousOn (fun t => B 0 t v) (Set.Icc 0 1) := fun v =>
      (hBcont v).comp (continuousOn_const.prod continuousOn_id) fun t ht =>
        ⟨Set.left_mem_Icc.mpr zero_le_one, ht⟩
    have hW0c := continuousOn_souriauW hB0c (hBsymp 0 (Set.left_mem_Icc.mpr zero_le_one))
    have hf0c : ContinuousOn (fun t => (souriauW (B 0 t)).det) (Set.Icc 0 1) :=
      continuous_matrix_det.comp_continuousOn hW0c
    have hf0n : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖(souriauW (B 0 t)).det‖ = 1 := fun t ht =>
      norm_det_unitary (souriauW_mem_unitaryGroup (hBsymp 0 (Set.left_mem_Icc.mpr zero_le_one) t ht))
    have hf00 : (souriauW (B 0 0)).det = 1 := by
      rw [hB0 0 (Set.left_mem_Icc.mpr zero_le_one), hA0, souriauW_id, Matrix.det_one]
    unfold canonIndexVal
    rw [phaseLiftEnd_congr hf0c hf0n hf00 (fun t ht => by rw [hB0 t ht]),
      hB0 1 (Set.right_mem_Icc.mpr zero_le_one)]
  rw [hreg, ← hhom, hB0_eq]

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.CZLinear
end
