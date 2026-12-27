import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Presentation.Sphere

/-! The operators in the polar charts and on the ends, and their transformation rules. -/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Presentation

open Set Filter
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection
open scoped ContDiff Manifold Topology

variable {X : FloerCylinderInput} {R : ℝ}

/-! ### Periodicity -/

theorem fderiv_per {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : PlaneCoord → F}
    (h : ∀ w, f (w + planeDir 0) = f w) (y : PlaneCoord) :
    fderiv ℝ f (y + planeDir 0) = fderiv ℝ f y := by
  have e : (fun w => f (w + planeDir 0)) = f := funext h
  conv_rhs => rw [← e]
  exact (fderiv_comp_add_right (planeDir 0)).symm

theorem uC_per (a : X.target.M) (w : PlaneCoord) : uC X a (w + planeDir 0) = uC X a w := by
  unfold uC
  rw [lift_add_period]

theorem Psi_per (C : CylFrame X R) (a : X.target.M) (w : PlaneCoord) :
    Psi C a (w + planeDir 0) = Psi C a w := by
  refine ContinuousLinearMap.ext fun v => ?_
  show toC X a (X.liftMap (w + planeDir 0)) (efr C (w + planeDir 0) v) =
    toC X a (X.liftMap w) (efr C w v)
  rw [lift_add_period, efr_periodic]

theorem Bc_per (C : CylFrame X R) (Cn : FloerConnectionData X) (y : PlaneCoord) :
    Bc C Cn (y + planeDir 0) = Bc C Cn y := by
  have h0 : (y + planeDir 0) 0 = y 0 + 1 := by simp [planeDir]
  have h1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir]
  have ht : floerTS (y + planeDir 0) = (y 0 + 1, y 1) := by
    unfold floerTS
    rw [h0, h1]
  have hf : ∀ a, X.fieldAt (floerTS (y + planeDir 0)) a = X.fieldAt (floerTS y) a := by
    intro a
    have e : ((y 0 + 1 : ℝ) : FloerTime) = (y 0 : FloerTime) := AddCircle.coe_add_period 1 (y 0)
    funext u
    rw [ht]
    unfold FloerCylinderInput.fieldAt
    simp only [floerTS, e]
  unfold Bc
  rw [lift_add_period]
  generalize X.liftMap y = a
  unfold Bca Rc gam fld dfld jj
  rw [Psi_per, fderiv_per (Psi_per C a), fderiv_per (uC_per a), uC_per, h1, hf]

/-! ### The matrices of the complex structure -/

/-- The coordinates of the frames as functions. -/
def eu (d : ℕ) : EuclideanSpace ℝ (Fin (2 * d)) ≃L[ℝ] (Fin (2 * d) → ℝ) :=
  EuclideanSpace.equiv (Fin (2 * d)) ℝ

theorem mulVec_eu (d : ℕ) (M : Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ)
    (v : EuclideanSpace ℝ (Fin (2 * d))) : M.mulVec (eu d v) = eu d (eucMulVec M v) := rfl

theorem Jm_eu (d : ℕ) (v : EuclideanSpace ℝ (Fin (2 * d))) :
    (Jm d).mulVec (eu d v) = eu d (JmL d v) := rfl

theorem matOf_eu (d : ℕ)
    (L : EuclideanSpace ℝ (Fin (2 * d)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * d)))
    (v : EuclideanSpace ℝ (Fin (2 * d))) : (matOf L).mulVec (eu d v) = eu d (L v) := by
  rw [mulVec_eu, emv_matOf]

def rhoM (d : ℕ) (c : ℂ) : Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ := c.re • 1 - c.im • Jm d

def rhoE (d : ℕ) (c : ℂ) (v : EuclideanSpace ℝ (Fin (2 * d))) :
    EuclideanSpace ℝ (Fin (2 * d)) := c.re • v - c.im • JmL d v

theorem rhoM_mul (d : ℕ) (c c' : ℂ) : rhoM d c * rhoM d c' = rhoM d (c * c') := by
  unfold rhoM
  simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    Jm_sq, Complex.mul_re, Complex.mul_im]
  module

theorem rhoM_one (d : ℕ) : rhoM d 1 = 1 := by
  simp [rhoM]

theorem rhoM_eu (d : ℕ) (c : ℂ) (v : EuclideanSpace ℝ (Fin (2 * d))) :
    (rhoM d c).mulVec (eu d v) = eu d (rhoE d c v) := by
  unfold rhoM rhoE
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec_assoc, Matrix.smul_mulVec_assoc, Matrix.one_mulVec,
    Jm_eu, map_sub, _root_.map_smul, _root_.map_smul]

theorem rhoE_add (d : ℕ) (c : ℂ) (v w : EuclideanSpace ℝ (Fin (2 * d))) :
    rhoE d c (v + w) = rhoE d c v + rhoE d c w := by
  unfold rhoE
  rw [map_add]
  module

theorem rhoE_rhoE (d : ℕ) (c c' : ℂ) (v : EuclideanSpace ℝ (Fin (2 * d))) :
    rhoE d c (rhoE d c' v) = rhoE d (c * c') v := by
  apply (eu d).injective
  rw [← rhoM_eu, ← rhoM_eu, ← rhoM_eu, Matrix.mulVec_mulVec, rhoM_mul]

theorem rhoE_one (d : ℕ) (v : EuclideanSpace ℝ (Fin (2 * d))) : rhoE d 1 v = v := by
  simp [rhoE]

theorem isUnit_rhoM (d : ℕ) {c : ℂ} (hc : c ≠ 0) : IsUnit (rhoM d c) :=
  Matrix.isUnit_of_right_inverse (B := rhoM d c⁻¹)
    (by rw [rhoM_mul, mul_inv_cancel₀ hc, rhoM_one])

theorem bij_rhoM (d : ℕ) {c : ℂ} (hc : c ≠ 0) : Function.Bijective (rhoM d c).mulVec := by
  refine Function.bijective_iff_has_inverse.2 ⟨(rhoM d c⁻¹).mulVec, fun v => ?_, fun v => ?_⟩
  · rw [Matrix.mulVec_mulVec, rhoM_mul, inv_mul_cancel₀ hc, rhoM_one, Matrix.one_mulVec]
  · rw [Matrix.mulVec_mulVec, rhoM_mul, mul_inv_cancel₀ hc, rhoM_one, Matrix.one_mulVec]

theorem contDiffOn_rhoM (d : ℕ) {n : WithTop ℕ∞} {f : PlaneCoord → ℂ} {s : Set PlaneCoord}
    (hf : ContDiffOn ℝ n f s) : ContDiffOn ℝ n (fun y => fun i j => rhoM d (f y) i j) s := by
  refine contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j => ?_
  simp only [rhoM, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  exact ((Complex.reCLM.contDiff.comp_contDiffOn hf).mul contDiffOn_const).sub
    ((Complex.imCLM.contDiff.comp_contDiffOn hf).mul contDiffOn_const)

theorem contDiffAt_matOf (d : ℕ) {n : WithTop ℕ∞}
    {L : PlaneCoord → EuclideanSpace ℝ (Fin (2 * d)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * d))}
    {w : PlaneCoord} (hL : ContDiffAt ℝ n L w) (i j : Fin (2 * d)) :
    ContDiffAt ℝ n (fun y => matOf (L y) i j) w := by
  have e : (fun y => matOf (L y) i j) =
      fun y => (L y (EuclideanSpace.single j (1 : ℝ))) i := by
    funext y
    rw [emv_entry (matOf (L y)) i j, emv_matOf]
  rw [e]
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp w
    (hL.clm_apply contDiffAt_const)

/-! ### The operators -/

def cut (r : ℝ) (w : PlaneCoord) : ℝ := Real.smoothTransition (16 * ‖w‖ ^ 2 / r ^ 2 - 1)

theorem cut_one {r : ℝ} (hr : 0 < r) {w : PlaneCoord} (hw : r / 2 ≤ ‖w‖) : cut r w = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have h : (r / 2) ^ 2 ≤ ‖w‖ ^ 2 := pow_le_pow_left (by positivity) hw 2
  have h' : 2 ≤ 16 * ‖w‖ ^ 2 / r ^ 2 := by
    rw [le_div_iff (by positivity)]
    nlinarith
  linarith

theorem cut_zero {r : ℝ} (hr : 0 < r) {w : PlaneCoord} (hw : ‖w‖ ≤ r / 4) : cut r w = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have h : ‖w‖ ^ 2 ≤ (r / 4) ^ 2 := pow_le_pow_left (norm_nonneg _) hw 2
  have h' : 16 * ‖w‖ ^ 2 / r ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  linarith

theorem contDiff_cut (r : ℝ) : ContDiff ℝ ∞ (cut r) :=
  Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul (contDiff_norm_sq ℝ)).div_const _).sub contDiff_const)

def coreB (C : CylFrame X R) (Cn : FloerConnectionData X) (r : ℝ) (a : Bool) (w : PlaneCoord) :
    Matrix (Fin (2 * C.d)) (Fin (2 * C.d)) ℝ :=
  cut r w • (rhoM C.d (lam a w) * matOf (Bc C Cn (liftC a w)))

def coreOp (C : CylFrame X R) (Cn : FloerConnectionData X) (r : ℝ) (a : Bool) :
    ChartFirstOrder (Fin (2 * C.d)) where
  A _ e := if e = 0 then (1 / 2 : ℝ) • 1 else (1 / 2 : ℝ) • Jm C.d
  B := coreB C Cn r a

def endOp (d : ℕ) (S : ℝ → EuclideanSpace ℝ (Fin (2 * d)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * d))) :
    ChartFirstOrder (Fin (2 * d)) where
  A _ e := if e = 0 then (1 / 2 : ℝ) • Jm d else (1 / 2 : ℝ) • 1
  B y := (-(1 / 2) : ℝ) • (Jm d * matOf (S (y 0)))

theorem applySmooth_congr {ι : Type} [Fintype ι] (D : ChartFirstOrder ι)
    {u v : PlaneCoord → ι → ℝ} {x : PlaneCoord} (h : u =ᶠ[𝓝 x] v) :
    D.applySmooth u x = D.applySmooth v x := by
  unfold ChartFirstOrder.applySmooth
  rw [h.eq_of_nhds, h.fderiv_eq]

theorem fderiv_eu (d : ℕ) (V : PlaneCoord → EuclideanSpace ℝ (Fin (2 * d))) (w h : PlaneCoord) :
    fderiv ℝ (fun z => eu d (V z)) w h = eu d (fderiv ℝ V w h) := by
  change fderiv ℝ (eu d ∘ V) w h = _
  rw [ContinuousLinearEquiv.comp_fderiv]
  rfl

theorem core_apply (C : CylFrame X R) (Cn : FloerConnectionData X) (r : ℝ) (a : Bool)
    (V : PlaneCoord → EuclideanSpace ℝ (Fin (2 * C.d))) (w : PlaneCoord) :
    (coreOp C Cn r a).applySmooth (fun z => eu C.d (V z)) w =
      eu C.d ((1 / 2 : ℝ) • (fderiv ℝ V w (planeDir 0) +
        JmL C.d (fderiv ℝ V w (planeDir 1)))) +
      (coreB C Cn r a w).mulVec (eu C.d (V w)) := by
  unfold ChartFirstOrder.applySmooth ChartFirstOrder.onJet
  rw [Fin.sum_univ_two]
  dsimp only
  rw [fderiv_eu, fderiv_eu]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [coreOp, if_true, if_neg h10, Matrix.smul_mulVec_assoc, Matrix.one_mulVec, Jm_eu]
  simp only [← _root_.map_smul (eu C.d), ← map_add (eu C.d), ← smul_add]

theorem end_apply (d : ℕ) (S : ℝ → EuclideanSpace ℝ (Fin (2 * d)) →L[ℝ]
    EuclideanSpace ℝ (Fin (2 * d))) (V : PlaneCoord → EuclideanSpace ℝ (Fin (2 * d)))
    (y : PlaneCoord) :
    (endOp d S).applySmooth (fun z => eu d (V z)) y =
      eu d ((1 / 2 : ℝ) • (fderiv ℝ V y (planeDir 1) + JmL d (fderiv ℝ V y (planeDir 0))) +
        (-(1 / 2) : ℝ) • JmL d (S (y 0) (V y))) := by
  unfold ChartFirstOrder.applySmooth ChartFirstOrder.onJet
  rw [Fin.sum_univ_two]
  dsimp only
  rw [fderiv_eu, fderiv_eu]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [endOp, if_true, if_neg h10, Matrix.smul_mulVec_assoc, Matrix.one_mulVec,
    ← Matrix.mulVec_mulVec, matOf_eu, Jm_eu]
  simp only [← _root_.map_smul (eu d), ← map_add (eu d)]
  refine congrArg (eu d) ?_
  module

/-! ### Conformal changes of coordinates -/

theorem cxi_e0 : cxi (planeDir 0) = 1 := by
  simp [cxi_apply, planeDir]

theorem cxi_e1 : cxi (planeDir 1) = Complex.I := by
  simp [cxi_apply, planeDir]

theorem cxi_symm_eq (μ : ℂ) : cxi.symm μ = μ.re • planeDir 0 + μ.im • planeDir 1 := by
  apply cxi.injective
  rw [cxi.apply_symm_apply, map_add, _root_.map_smul, _root_.map_smul, cxi_e0, cxi_e1,
    Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]

theorem pc_eq (c : ℂ) : pc c = c.im • planeDir 0 + c.re • planeDir 1 := rfl

theorem mulC_e0 (μ : ℂ) : mulC μ (planeDir 0) = μ.re • planeDir 0 + μ.im • planeDir 1 := by
  rw [mulC_apply, cxi_e0, mul_one, cxi_symm_eq]

theorem mulC_e1 (μ : ℂ) :
    mulC μ (planeDir 1) = (-μ.im) • planeDir 0 + μ.re • planeDir 1 := by
  rw [mulC_apply, cxi_e1, cxi_symm_eq, Complex.mul_I_re, Complex.mul_I_im]

theorem conf_mul (d : ℕ) (D : PlaneCoord →L[ℝ] EuclideanSpace ℝ (Fin (2 * d))) (μ : ℂ) :
    (1 / 2 : ℝ) • (D (mulC μ (planeDir 0)) + JmL d (D (mulC μ (planeDir 1)))) =
      rhoE d μ ((1 / 2 : ℝ) • (D (planeDir 0) + JmL d (D (planeDir 1)))) := by
  rw [mulC_e0, mulC_e1]
  unfold rhoE
  simp only [map_add, _root_.map_smul, JmL_JmL, smul_add]
  module

theorem conf_lift (d : ℕ) (D : PlaneCoord →L[ℝ] EuclideanSpace ℝ (Fin (2 * d))) (μ : ℂ) :
    (1 / 2 : ℝ) • (D (pc (μ * cxi (planeDir 0))) + JmL d (D (pc (μ * cxi (planeDir 1))))) =
      rhoE d μ ((1 / 2 : ℝ) • (D (planeDir 1) + JmL d (D (planeDir 0)))) := by
  rw [cxi_e0, cxi_e1, mul_one, pc_eq, pc_eq, Complex.mul_I_re, Complex.mul_I_im]
  unfold rhoE
  simp only [map_add, _root_.map_smul, JmL_JmL, smul_add]
  module

/-- The linearised operator on the cylinder, in the frame. -/
def Lc (C : CylFrame X R) (Cn : FloerConnectionData X)
    (V : PlaneCoord → EuclideanSpace ℝ (Fin (2 * C.d))) (y : PlaneCoord) :
    EuclideanSpace ℝ (Fin (2 * C.d)) :=
  (1 / 2 : ℝ) • (fderiv ℝ V y (planeDir 1) + JmL C.d (fderiv ℝ V y (planeDir 0))) +
    Bc C Cn y (V y)

theorem coreB_eu (C : CylFrame X R) (Cn : FloerConnectionData X) {r : ℝ} (hr : 0 < r)
    (a : Bool) {w : PlaneCoord} (hw : r / 2 ≤ ‖w‖) (v : EuclideanSpace ℝ (Fin (2 * C.d))) :
    (coreB C Cn r a w).mulVec (eu C.d v) =
      eu C.d (rhoE C.d (lam a w) (Bc C Cn (liftC a w) v)) := by
  rw [coreB, cut_one hr hw, one_smul, ← Matrix.mulVec_mulVec, matOf_eu, rhoM_eu]

/-- A function on the cylinder, read in a polar chart. -/
theorem core_lift (C : CylFrame X R) (Cn : FloerConnectionData X) {r : ℝ} (hr : 0 < r)
    (a : Bool) {V : PlaneCoord → EuclideanSpace ℝ (Fin (2 * C.d))}
    (hV : ∀ y, V (y + planeDir 0) = V y) {w : PlaneCoord} (hw0 : w ≠ 0) (hw : r / 2 ≤ ‖w‖)
    (hVd : DifferentiableAt ℝ V (liftC a w)) :
    (coreOp C Cn r a).applySmooth (fun z => eu C.d (V (liftC a z))) w =
      eu C.d (rhoE C.d (lam a w) (Lc C Cn V (liftC a w))) := by
  rw [core_apply C Cn r a (fun z => V (liftC a z)) w, coreB_eu C Cn hr a hw, ← map_add]
  refine congrArg (eu C.d) ?_
  have h := (hasFDerivAt_comp_liftC hV a hw0 hVd.hasFDerivAt).fderiv
  rw [h, Lc, rhoE_add]
  exact congrArg₂ (· + ·) (conf_lift C.d (fderiv ℝ V (liftC a w)) (lam a w)) rfl

/-- The change of polar chart. -/
theorem core_invc (C : CylFrame X R) (Cn : FloerConnectionData X) {r : ℝ} (hr : 0 < r)
    (a : Bool) {s : PlaneCoord → EuclideanSpace ℝ (Fin (2 * C.d))} {w : PlaneCoord}
    (hw0 : w ≠ 0) (hw : r / 2 ≤ ‖w‖) (hw' : r / 2 ≤ ‖invc w‖)
    (hs : DifferentiableAt ℝ s (invc w)) :
    (coreOp C Cn r a).applySmooth (fun z => eu C.d (s (invc z))) w =
      (rhoM C.d (-((cxi w) ^ 2)⁻¹)).mulVec
        ((coreOp C Cn r (!a)).applySmooth (fun z => eu C.d (s z)) (invc w)) := by
  rw [core_apply C Cn r a (fun z => s (invc z)) w, core_apply C Cn r (!a) s (invc w),
    coreB_eu C Cn hr a hw, coreB_eu C Cn hr (!a) hw', ← map_add, ← map_add, rhoM_eu]
  refine congrArg (eu C.d) ?_
  have h : fderiv ℝ (fun z => s (invc z)) w =
      (fderiv ℝ s (invc w)).comp (mulC (-((cxi w) ^ 2)⁻¹)) :=
    (hs.hasFDerivAt.comp w (hasFDerivAt_invc hw0)).fderiv
  have hB : Bc C Cn (liftC (!a) (invc w)) = Bc C Cn (liftC a w) :=
    per_liftC_invc (Bc_per C Cn) a hw0
  have hl : -((cxi w) ^ 2)⁻¹ * lam (!a) (invc w) = lam a w := by
    rw [mul_comm]
    exact lam_invc a hw0
  rw [h, rhoE_add, rhoE_rhoE, hl, hB]
  exact congrArg₂ (· + ·) (conf_mul C.d (fderiv ℝ s (invc w)) (-((cxi w) ^ 2)⁻¹)) rfl

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Presentation
end
