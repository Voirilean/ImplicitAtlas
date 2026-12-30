import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.CZLinear.LocalJump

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
   proved via strong induction on the finite crossing set `S` using `local_jump_at_crossing`.
-/

noncomputable section

open scoped Topology ContDiff Matrix BigOperators
open Set Filter

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.CZLinear

open ImplicitAtlas.Full.HF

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
  have h2pi_re : ((2 : ℂ) * (Real.pi : ℂ)).re = 2 * Real.pi := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [h2pi_re] at him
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
    continuousOn_souriauW (A := fun p : ℝ × ℝ => B p.1 p.2) hcont fun p hp => hsymp p.1 hp.1 p.2 hp.2
  have hFcont : ContinuousOn (fun p : ℝ × ℝ => (souriauW (B p.1 p.2)).det)
      (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
    continuous_matrix_det.comp_continuousOn hWcont
  have hFnorm : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖(souriauW (B s t)).det‖ = 1 :=
    fun s hs t ht => norm_det_unitary (souriauW_mem_unitaryGroup (hsymp s hs t ht))
  have hF0 : ∀ s ∈ Set.Icc (0 : ℝ) 1, (souriauW (B s 0)).det = 1 := fun s hs => by
    rw [(hend s hs).1, souriauW_id, Matrix.det_one]
  have hphase_cont : ContinuousOn (fun s => phaseLiftEnd (fun t => (souriauW (B s t)).det)) (Set.Icc 0 1) :=
    continuousOn_phaseLiftEnd (F := fun s t => (souriauW (B s t)).det) hFcont hFnorm hF0
  have hW1_cont : ContinuousOn (fun s => souriauW (B s 1)) (Set.Icc 0 1) :=
    continuousOn_slice_right hWcont (Set.right_mem_Icc.mpr zero_le_one)
  have hSigma_cont : ContinuousOn (fun s => angleSum (souriauW (B s 1))) (Set.Icc 0 1) :=
    continuousOn_angleSum hW1_cont
      (fun s hs => souriauW_mem_unitaryGroup (hsymp s hs 1 (Set.right_mem_Icc.mpr zero_le_one)))
      (fun s hs => (souriauW_one_sub_isUnit_iff (hsymp s hs 1 (Set.right_mem_Icc.mpr zero_le_one))).mpr
        fun ⟨v, hv0, hv⟩ => (hend s hs).2 ⟨v, hv0, hv⟩)
  have hval_cont : ContinuousOn (fun s => canonIndexVal (B s)) (Set.Icc 0 1) := by
    unfold canonIndexVal
    exact ((hphase_cont.sub hSigma_cont).div_const (2 * Real.pi)).add continuousOn_const
  have hval_int : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∃ k : ℤ, canonIndexVal (B s) = k := by
    intro s hs
    have hBs_cont : ∀ v, ContinuousOn (fun t => B s t v) (Set.Icc 0 1) := fun v =>
      continuousOn_slice_left (hcont v) hs
    obtain ⟨k, hk⟩ := canonIndexVal_isInt hBs_cont (hsymp s hs) (hend s hs).1 (hend s hs).2
    exact ⟨k, hk.symm⟩
  exact (const_of_continuousOn_int zero_le_one hval_cont hval_int 1 (Set.right_mem_Icc.mpr zero_le_one)).symm

/-- Constant unitary conjugation preserves `canonIndexVal`. -/
theorem canonIndexVal_conj_const_unitary {n : ℕ}
    (A : ℝ → CZ.Mat n) (U₀ : CZ.V n ≃ₗ[ℂ] CZ.V n)
    (hAcont : ∀ v, ContinuousOn (fun t => A t v) (Set.Icc 0 1))
    (hAsymp : ∀ t ∈ Set.Icc (0 : ℝ) 1, CZ.symplectic (A t))
    (hA0 : A 0 = LinearMap.id) (hA1 : ¬ CZ.crossing A 1)
    (hU₀symp : CZ.symplectic (U₀.toLinearMap.restrictScalars ℝ)) :
    canonIndexVal (fun t =>
      ((U₀.toLinearMap.restrictScalars ℝ).comp (A t)).comp (U₀.symm.toLinearMap.restrictScalars ℝ)) =
      canonIndexVal A := by
  let A_conj : ℝ → CZ.Mat n := fun t =>
    ((U₀.toLinearMap.restrictScalars ℝ).comp (A t)).comp (U₀.symm.toLinearMap.restrictScalars ℝ)
  let O := unitaryRealMatC U₀
  have hOmem := unitaryRealMatC_mem_unitaryGroup U₀ hU₀symp
  have hOdet : O.det * Oᴴ.det = 1 := by
    rw [← Matrix.det_mul, ← Matrix.star_eq_conjTranspose, hOmem.2, Matrix.det_one]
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
  change (phaseLiftEnd (fun t => (souriauW (A_conj t)).det) - angleSum (souriauW (A_conj 1))) /
      (2 * Real.pi) + 2 * (n : ℝ) = _
  rw [hphase_eq, hSigma_eq]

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
  let U₀ := U 0
  have hU₀symp : CZ.symplectic (U₀.toLinearMap.restrictScalars ℝ) :=
    hUsymp 0 (Set.left_mem_Icc.mpr zero_le_one)
  let A_conj : ℝ → CZ.Mat n := fun t =>
    ((U₀.toLinearMap.restrictScalars ℝ).comp (A t)).comp (U₀.symm.toLinearMap.restrictScalars ℝ)
  have hAconj_eq : canonIndexVal A_conj = canonIndexVal A :=
    canonIndexVal_conj_const_unitary A U₀ hAcont hAsymp hA0 hA1 hU₀symp
  let V : ℝ → (CZ.V n ≃ₗ[ℂ] CZ.V n) := fun t => U₀.symm.trans (U t)
  have hV0 : V 0 = LinearEquiv.refl ℂ (CZ.V n) := by
    ext v; simp [V, U₀]
  have hV1 : V 1 = LinearEquiv.refl ℂ (CZ.V n) := by
    ext v; simp [V, U₀, hUloop]
  have hU₀inv_symp : CZ.symplectic (U₀.symm.toLinearMap.restrictScalars ℝ) := by
    intro x y
    have h := hU₀symp (U₀.symm x) (U₀.symm y)
    simpa only [LinearMap.restrictScalars_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply] using h.symm
  have hVsymp : ∀ t ∈ Set.Icc (0 : ℝ) 1, CZ.symplectic ((V t).toLinearMap.restrictScalars ℝ) := by
    intro t ht
    have hcomp : (V t).toLinearMap.restrictScalars ℝ =
        ((U t).toLinearMap.restrictScalars ℝ).comp (U₀.symm.toLinearMap.restrictScalars ℝ) := by
      ext v; rfl
    rw [hcomp]
    exact symplectic_comp (hUsymp t ht) hU₀inv_symp
  have hVcont' : ∀ v, ContinuousOn (fun t => ((V t).toLinearMap.restrictScalars ℝ) v) (Set.Icc 0 1) :=
    fun v => hUcont (U₀.symm v)
  have hAconj_cont : ∀ v, ContinuousOn (fun t => A_conj t v) (Set.Icc 0 1) := by
    intro v
    have hU₀c : Continuous (U₀.toLinearMap.restrictScalars ℝ) :=
      (U₀.toLinearMap.restrictScalars ℝ).continuous_of_finiteDimensional
    exact hU₀c.comp_continuousOn (hAcont (U₀.symm v))
  have hAconj_symp : ∀ t ∈ Set.Icc (0 : ℝ) 1, CZ.symplectic (A_conj t) := fun t ht =>
    symplectic_comp (symplectic_comp hU₀symp (hAsymp t ht)) hU₀inv_symp
  have hAconj_0 : A_conj 0 = LinearMap.id := by
    apply LinearMap.ext; intro v; simp [A_conj, hA0]
  have hshift_eq : (fun t => (((U t).toLinearMap.restrictScalars ℝ).comp (A t)).comp
      ((U 0).symm.toLinearMap.restrictScalars ℝ)) =
      fun t => ((V t).toLinearMap.restrictScalars ℝ).comp (A_conj t) := by
    funext t; apply LinearMap.ext; intro v; simp [V, A_conj, U₀]
  rw [hshift_eq, ← hAconj_eq]
  have h1eq : ((V 1).toLinearMap.restrictScalars ℝ).comp (A_conj 1) = A_conj 1 := by
    apply LinearMap.ext; intro v; simp [hV1]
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
      (continuousOn_toRealMat_iff.mp hVcont').comp
        (f := fun p : ℝ × ℝ => min 1 ((1 + p.1) * p.2))
        ((continuousOn_const (c := (1 : ℝ))).inf (((continuousOn_const (c := (1 : ℝ))).add continuousOn_fst).mul continuousOn_snd))
        fun p hp => hmin_mem p.1 hp.1 p.2 hp.2
    have hAmat : ContinuousOn (fun p : ℝ × ℝ => toRealMat (A_conj (max 0 ((1 + p.1) * p.2 - p.1))))
        (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
      (continuousOn_toRealMat_iff.mp hAconj_cont).comp
        (f := fun p : ℝ × ℝ => max 0 ((1 + p.1) * p.2 - p.1))
        ((continuousOn_const (c := (0 : ℝ))).sup ((((continuousOn_const (c := (1 : ℝ))).add continuousOn_fst).mul continuousOn_snd).sub continuousOn_fst))
        fun p hp => hmax_mem p.1 hp.1 p.2 hp.2
    refine (hVmat.mul hAmat).congr fun p _ => ?_
    simp [G, toRealMat_comp]
  have hGsymp : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, CZ.symplectic (G s t) :=
    fun s hs t ht => symplectic_comp (hVsymp _ (hmin_mem s hs t ht)) (hAconj_symp _ (hmax_mem s hs t ht))
  have hG0 : ∀ s ∈ Set.Icc (0 : ℝ) 1, G s 0 = LinearMap.id := by
    intro s hs
    have h1 : min 1 ((1 + s) * 0) = 0 := by simp
    have h2 : max 0 ((1 + s) * 0 - s) = 0 := max_eq_left (by linarith [hs.1])
    apply LinearMap.ext; intro v
    dsimp only [G, LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearEquiv.coe_toLinearMap]
    rw [h1, h2, hV0, hAconj_0]; rfl
  have hG1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, G s 1 = A_conj 1 := by
    intro s hs
    have h1 : min 1 ((1 + s) * 1) = 1 := min_eq_left (by linarith [hs.1])
    have h2 : max 0 ((1 + s) * 1 - s) = 1 := by ring_nf; norm_num
    apply LinearMap.ext; intro v
    dsimp only [G, LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearEquiv.coe_toLinearMap]
    rw [h1, h2, hV1]; rfl
  have hFcont : ContinuousOn (fun p : ℝ × ℝ => (souriauW (G p.1 p.2)).det)
      (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
    continuous_matrix_det.comp_continuousOn
      (continuousOn_souriauW (A := fun p : ℝ × ℝ => G p.1 p.2) hGcont fun p hp => hGsymp p.1 hp.1 p.2 hp.2)
  have hFnorm : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖(souriauW (G s t)).det‖ = 1 :=
    fun s hs t ht => norm_det_unitary (souriauW_mem_unitaryGroup (hGsymp s hs t ht))
  have hF0 : ∀ s ∈ Set.Icc (0 : ℝ) 1, (souriauW (G s 0)).det = 1 := fun s hs => by
    rw [hG0 s hs, souriauW_id, Matrix.det_one]
  -- Phase of G s is continuous in s and differs from a fixed constant by 2πℤ, hence constant in s!
  have hphaseG_cont : ContinuousOn (fun s => phaseLiftEnd (fun t => (souriauW (G s t)).det)) (Set.Icc 0 1) :=
    continuousOn_phaseLiftEnd (F := fun s t => (souriauW (G s t)).det) hFcont hFnorm hF0
  have hphaseG_const : phaseLiftEnd (fun t => (souriauW (G 0 t)).det) =
      phaseLiftEnd (fun t => (souriauW (G 1 t)).det) := by
    let φ : ℝ → ℝ := fun s =>
      (phaseLiftEnd (fun t => (souriauW (G s t)).det) -
        phaseLiftEnd (fun t => (souriauW (G 0 t)).det)) / (2 * Real.pi)
    have hφ_cont : ContinuousOn φ (Set.Icc 0 1) :=
      (hphaseG_cont.sub continuousOn_const).div_const (2 * Real.pi)
    have hφ_int : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∃ m : ℤ, φ s = m := by
      intro s hs
      have hGs_cont : ContinuousOn (fun t => (souriauW (G s t)).det) (Set.Icc 0 1) :=
        continuousOn_slice_left hFcont hs
      have hG0_cont : ContinuousOn (fun t => (souriauW (G 0 t)).det) (Set.Icc 0 1) :=
        continuousOn_slice_left hFcont (Set.left_mem_Icc.mpr zero_le_one)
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
      have h2pi_re : ((2 : ℂ) * (Real.pi : ℂ)).re = 2 * Real.pi := by
        rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.ofReal_re]
      rw [h2pi_re] at him
      refine ⟨m, ?_⟩
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      dsimp only [φ]; rw [div_eq_iff h2pi]; linarith only [him]
    have hconst := const_of_continuousOn_int zero_le_one hφ_cont hφ_int 1 (Set.right_mem_Icc.mpr zero_le_one)
    dsimp only [φ] at hconst
    simp only [sub_self, zero_div] at hconst
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hsub := (div_eq_zero_iff.mp hconst).resolve_right h2pi
    linarith only [hsub]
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
        continuousOn_const.mul ((hθcont.comp (f := fun t => 2 * t)
          ((continuousOn_const (c := (2 : ℝ))).mul continuousOn_id) fun t ht => by
          dsimp only; exact ⟨by linarith only [ht.1], by linarith only [ht.2]⟩).sub continuousOn_const)
      exact hc.congr fun t ht => by simp only [αG1, ht.2, ↓reduceIte]
    have hR : ContinuousOn αG1 (Set.Icc (1 / 2) 1) := by
      have hc : ContinuousOn (fun t => 4 * Real.pi * (w : ℝ) + αA (2 * t - 1)) (Set.Icc (1 / 2) 1) :=
        continuousOn_const.add (hαA_cont.comp (f := fun t => 2 * t - 1)
          (((continuousOn_const (c := (2 : ℝ))).mul continuousOn_id).sub (continuousOn_const (c := (1 : ℝ))))
          fun t ht => by dsimp only; exact ⟨by linarith only [ht.1], by linarith only [ht.2]⟩)
      refine hc.congr fun t ht => ?_
      unfold αG1
      by_cases hle : t ≤ 1 / 2
      · have heq : t = 1 / 2 := le_antisymm hle ht.1
        subst heq; rw [if_pos le_rfl]; norm_num; linarith only [hθw, hαA_0]
      · rw [if_neg hle]
    exact continuousOn_union_of_isClosed hL hR isClosed_Icc isClosed_Icc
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
    continuousOn_slice_left hFcont (Set.right_mem_Icc.mpr zero_le_one)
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
    continuousOn_slice_left hFcont (Set.left_mem_Icc.mpr zero_le_one)
  have hphase_shift : phaseLiftEnd (fun t => (souriauW (((V t).toLinearMap.restrictScalars ℝ).comp (A_conj t))).det) =
      4 * Real.pi * (w : ℝ) + phaseLiftEnd (fun t => (souriauW (A_conj t)).det) := by
    rw [← phaseLiftEnd_congr hG0_fcont (hFnorm 0 (Set.left_mem_Icc.mpr zero_le_one))
        (hF0 0 (Set.left_mem_Icc.mpr zero_le_one)) (fun t ht => by rw [hG0_eq t ht]),
      hphaseG_const, hphase_G1]
  unfold canonIndexVal
  dsimp only
  rw [h1eq, hphase_shift]
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  field_simp [h2pi]
  ring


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
      have h2pi_re : ((2 : ℂ) * (Real.pi : ℂ)).re = 2 * Real.pi := by
        rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.ofReal_re]
      rw [h2pi_re] at him
      refine ⟨m, ?_⟩
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      unfold N; rw [div_eq_iff h2pi]; linarith only [him]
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
      continuousOn_slice_left (hBcont v) (Set.left_mem_Icc.mpr zero_le_one)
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
