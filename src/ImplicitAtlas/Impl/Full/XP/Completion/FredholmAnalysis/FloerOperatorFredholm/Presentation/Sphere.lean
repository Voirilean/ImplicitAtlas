import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Presentation.Cylinder

/-! The sphere with two polar charts, and the logarithmic coordinates of the cylinder. -/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Presentation

open Set Filter
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open scoped ContDiff Manifold Topology

/-! ### The complex coordinate -/

/-- The complex coordinate of a chart. -/
def cxi : PlaneCoord ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

theorem cxi_apply (w : PlaneCoord) : cxi w = (w 0 : ℂ) + (w 1 : ℂ) * Complex.I :=
  Complex.orthonormalBasisOneI_repr_symm_apply w

theorem cxi_re (w : PlaneCoord) : (cxi w).re = w 0 := by simp [cxi_apply]

theorem cxi_im (w : PlaneCoord) : (cxi w).im = w 1 := by simp [cxi_apply]

theorem cxi_ne {w : PlaneCoord} (hw : w ≠ 0) : cxi w ≠ 0 := fun h =>
  hw ((map_eq_zero_iff _ cxi.injective).1 h)

/-- The change of polar chart `w ↦ 1 / w`. -/
def invc (w : PlaneCoord) : PlaneCoord := cxi.symm (cxi w)⁻¹

theorem cxi_invc (w : PlaneCoord) : cxi (invc w) = (cxi w)⁻¹ := cxi.apply_symm_apply _

theorem invc_invc (w : PlaneCoord) : invc (invc w) = w := by
  unfold invc
  rw [cxi.apply_symm_apply, inv_inv, cxi.symm_apply_apply]

theorem norm_invc (w : PlaneCoord) : ‖invc w‖ = ‖w‖⁻¹ := by
  rw [invc, cxi.symm.norm_map, norm_inv, cxi.norm_map]

theorem invc_ne {w : PlaneCoord} (hw : w ≠ 0) : invc w ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_invc]
  exact inv_ne_zero (norm_ne_zero_iff.2 hw)

theorem contDiffAt_invc {w : PlaneCoord} (hw : w ≠ 0) : ContDiffAt ℝ ∞ invc w := by
  have h : ContDiffAt ℝ ∞ (fun v : PlaneCoord => (cxi v)⁻¹) w :=
    (contDiffAt_inv ℝ (cxi_ne hw)).comp w cxi.toContinuousLinearEquiv.contDiff.contDiffAt
  exact cxi.symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp w h

/-- Multiplication by a complex number in the coordinates of a chart. -/
def mulC (μ : ℂ) : PlaneCoord →L[ℝ] PlaneCoord :=
  (cxi.symm.toContinuousLinearEquiv : ℂ →L[ℝ] PlaneCoord).comp
    ((μ • (1 : ℂ →L[ℝ] ℂ)).comp (cxi.toContinuousLinearEquiv : PlaneCoord →L[ℝ] ℂ))

theorem mulC_apply (μ : ℂ) (h : PlaneCoord) : mulC μ h = cxi.symm (μ * cxi h) := rfl

theorem hasFDerivAt_invc {w : PlaneCoord} (hw : w ≠ 0) :
    HasFDerivAt invc (mulC (-((cxi w) ^ 2)⁻¹)) w := by
  have h1 : HasDerivAt (fun z : ℂ => z⁻¹) (-((cxi w) ^ 2)⁻¹) (cxi w) := hasDerivAt_inv (cxi_ne hw)
  have h2 := h1.complexToReal_fderiv
  have h3 := h2.comp w
    (cxi.toContinuousLinearEquiv : PlaneCoord →L[ℝ] ℂ).hasFDerivAt
  exact (cxi.symm.toContinuousLinearEquiv : ℂ →L[ℝ] PlaneCoord).hasFDerivAt.comp w h3

/-! ### Cylinder coordinates -/

/-- The cylinder point with complex coordinate `s + i t`. -/
def pc : ℂ →L[ℝ] PlaneCoord :=
  (Complex.imCLM.smulRight (planeDir 0)) + (Complex.reCLM.smulRight (planeDir 1))

theorem pc_apply (c : ℂ) : pc c = pt c.im c.re := rfl

/-- The complex coordinate `s + i t` of a cylinder point. -/
def zet (y : PlaneCoord) : ℂ := (y 1 : ℂ) + (y 0 : ℂ) * Complex.I

theorem zet_re (y : PlaneCoord) : (zet y).re = y 1 := by simp [zet]

theorem zet_im (y : PlaneCoord) : (zet y).im = y 0 := by simp [zet]

theorem pc_zet (y : PlaneCoord) : pc (zet y) = y := by
  rw [pc_apply, zet_im, zet_re, pt_eta]

theorem zet_pc (c : ℂ) : zet (pc c) = c := by
  apply Complex.ext
  · rw [zet_re, pc_apply, pt_one]
  · rw [zet_im, pc_apply, pt_zero]

def zetL : PlaneCoord →L[ℝ] ℂ :=
  (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).smulRight (1 : ℂ) +
    (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).smulRight Complex.I

theorem zetL_apply (y : PlaneCoord) : zetL y = zet y := by
  show (y 1) • (1 : ℂ) + (y 0) • Complex.I = _
  rw [Complex.real_smul, Complex.real_smul, mul_one]
  rfl

/-- The orientation of the end at the pole `a`. -/
def sg (a : Bool) : ℝ := if a then 1 else -1

theorem sg_sq (a : Bool) : sg a * sg a = 1 := by cases a <;> simp [sg]

theorem sg_int (a : Bool) : ∃ n : ℤ, sg a = n ∧ n * n = 1 := by
  cases a
  · exact ⟨-1, by simp [sg], by norm_num⟩
  · exact ⟨1, by simp [sg], by norm_num⟩

/-- `s + i t = κ log w` in the chart `a`. -/
def kap (a : Bool) : ℝ := -(sg a) / (2 * Real.pi)

theorem kap_ne (a : Bool) : kap a ≠ 0 := by
  refine div_ne_zero (neg_ne_zero.2 ?_) (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  cases a <;> simp [sg]

theorem kap_inv (a : Bool) : (kap a)⁻¹ = -(2 * Real.pi * sg a) := by
  have hp := Real.pi_ne_zero
  cases a <;> simp [kap, sg] <;> field_simp

theorem kap_two_pi (a : Bool) : kap a * (2 * Real.pi) = -(sg a) := by
  unfold kap
  field_simp [Real.pi_ne_zero]

theorem kap_not (a : Bool) : kap (!a) = -kap a := by
  cases a <;> simp [kap, sg] <;> ring

/-- The cylinder coordinates of a point of the chart `a`. -/
def liftC (a : Bool) (w : PlaneCoord) : PlaneCoord := pc ((kap a : ℂ) * Complex.log (cxi w))

/-- The chart point of a cylinder point. -/
def chg (a : Bool) (y : PlaneCoord) : PlaneCoord :=
  cxi.symm (Complex.exp (((kap a)⁻¹ : ℂ) * zet y))

theorem cxi_chg (a : Bool) (y : PlaneCoord) :
    cxi (chg a y) = Complex.exp (((kap a)⁻¹ : ℂ) * zet y) := cxi.apply_symm_apply _

theorem chg_ne (a : Bool) (y : PlaneCoord) : chg a y ≠ 0 := by
  intro h
  have h1 := cxi_chg a y
  rw [h, map_zero] at h1
  exact Complex.exp_ne_zero _ h1.symm

theorem norm_chg (a : Bool) (y : PlaneCoord) :
    ‖chg a y‖ = Real.exp (-(2 * Real.pi) * (sg a * y 1)) := by
  rw [chg, cxi.symm.norm_map, Complex.norm_eq_abs, Complex.abs_exp,
    ← Complex.ofReal_inv, Complex.re_ofReal_mul, zet_re, kap_inv]
  congr 1
  ring

theorem chg_liftC (a : Bool) {w : PlaneCoord} (hw : w ≠ 0) : chg a (liftC a w) = w := by
  have hk : (kap a : ℂ) ≠ 0 := by exact_mod_cast kap_ne a
  rw [chg, liftC, zet_pc, ← mul_assoc, inv_mul_cancel₀ hk, one_mul,
    Complex.exp_log (cxi_ne hw), cxi.symm_apply_apply]

theorem shift_eq (y : PlaneCoord) (m : ℝ) : y + m • planeDir 0 = pt (y 0 + m) (y 1) := by
  conv_lhs => rw [← pt_eta y]
  unfold pt
  rw [add_smul]
  abel

/-- Two cylinder points over the same chart point differ by a period. -/
theorem pc_period (a : Bool) (ζ : ℂ) (n : ℤ) :
    ∃ m : ℤ, pc ((kap a : ℂ) * (((kap a)⁻¹ : ℂ) * ζ + n * (2 * Real.pi * Complex.I))) =
      pc ζ + (m : ℝ) • planeDir 0 := by
  obtain ⟨k, hk, -⟩ := sg_int a
  have hk0 : (kap a : ℂ) ≠ 0 := by exact_mod_cast kap_ne a
  refine ⟨-(k * n), ?_⟩
  have h : (kap a : ℂ) * (((kap a)⁻¹ : ℂ) * ζ + n * (2 * Real.pi * Complex.I)) =
      ζ + ((-(k * n) : ℤ) : ℂ) * Complex.I := by
    have h2 : (kap a : ℂ) * (2 * Real.pi) = -(k : ℂ) := by
      have := kap_two_pi a
      rw [hk] at this
      exact_mod_cast this
    rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hk0, one_mul]
    push_cast
    linear_combination (n : ℂ) * Complex.I * h2
  rw [h, map_add]
  congr 1
  rw [pc_apply]
  have h1 : (((-(k * n) : ℤ) : ℂ) * Complex.I).im = ((-(k * n) : ℤ) : ℝ) := by
    simp
  have h2 : (((-(k * n) : ℤ) : ℂ) * Complex.I).re = 0 := by simp
  rw [h1, h2]
  simp [pt]

theorem liftC_chg (a : Bool) (y : PlaneCoord) :
    ∃ m : ℤ, liftC a (chg a y) = y + (m : ℝ) • planeDir 0 := by
  have h : Complex.exp (Complex.log (Complex.exp (((kap a)⁻¹ : ℂ) * zet y))) =
      Complex.exp (((kap a)⁻¹ : ℂ) * zet y) := Complex.exp_log (Complex.exp_ne_zero _)
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  obtain ⟨m, hm⟩ := pc_period a (zet y) n
  refine ⟨m, ?_⟩
  rw [liftC, cxi_chg, hn, hm, pc_zet]

theorem liftC_invc (a : Bool) {w : PlaneCoord} (hw : w ≠ 0) :
    ∃ m : ℤ, liftC (!a) (invc w) = liftC a w + (m : ℝ) • planeDir 0 := by
  have h : Complex.exp (Complex.log (cxi w)⁻¹) = Complex.exp (-Complex.log (cxi w)) := by
    rw [Complex.exp_log (inv_ne_zero (cxi_ne hw)), Complex.exp_neg,
      Complex.exp_log (cxi_ne hw)]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have hk0 : (kap a : ℂ) ≠ 0 := by exact_mod_cast kap_ne a
  obtain ⟨m, hm⟩ := pc_period a ((kap a : ℂ) * Complex.log (cxi w)) (-n)
  refine ⟨m, ?_⟩
  unfold liftC
  rw [← hm, cxi_invc, hn, kap_not]
  congr 1
  rw [← mul_assoc ((kap a)⁻¹ : ℂ), inv_mul_cancel₀ hk0, one_mul]
  push_cast
  ring

section Periodic

variable {F : Type*} {G : PlaneCoord → F} (hG : ∀ y, G (y + planeDir 0) = G y)
include hG

theorem per_int (y : PlaneCoord) (m : ℤ) : G (y + (m : ℝ) • planeDir 0) = G y := by
  have h : Function.Periodic (fun t : ℝ => G (y + t • planeDir 0)) 1 := by
    intro t
    show G (y + (t + 1) • planeDir 0) = G (y + t • planeDir 0)
    rw [add_smul, one_smul, ← add_assoc, hG]
  have h' := h.int_mul m 0
  simpa using h'

theorem per_liftC_chg (a : Bool) (y : PlaneCoord) : G (liftC a (chg a y)) = G y := by
  obtain ⟨m, hm⟩ := liftC_chg a y
  rw [hm, per_int hG]

theorem per_liftC_invc (a : Bool) {w : PlaneCoord} (hw : w ≠ 0) :
    G (liftC (!a) (invc w)) = G (liftC a w) := by
  obtain ⟨m, hm⟩ := liftC_invc a hw
  rw [hm, per_int hG]

/-- A branch of the logarithm near `w₀`. -/
theorem per_liftC_branch (a : Bool) {w₀ w : PlaneCoord} (h₀ : w₀ ≠ 0) (hw : w ≠ 0) :
    G (liftC a w) =
      G (pc ((kap a : ℂ) * (Complex.log (cxi w / cxi w₀) + Complex.log (cxi w₀)))) := by
  have h : Complex.exp (Complex.log (cxi w)) =
      Complex.exp (Complex.log (cxi w / cxi w₀) + Complex.log (cxi w₀)) := by
    rw [Complex.exp_log (cxi_ne hw), Complex.exp_add,
      Complex.exp_log (div_ne_zero (cxi_ne hw) (cxi_ne h₀)), Complex.exp_log (cxi_ne h₀),
      div_mul_cancel₀ _ (cxi_ne h₀)]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have hk0 : (kap a : ℂ) ≠ 0 := by exact_mod_cast kap_ne a
  obtain ⟨m, hm⟩ := pc_period a
    ((kap a : ℂ) * (Complex.log (cxi w / cxi w₀) + Complex.log (cxi w₀))) n
  rw [← mul_assoc ((kap a)⁻¹ : ℂ), inv_mul_cancel₀ hk0, one_mul, ← hn] at hm
  rw [liftC, hm, per_int hG]

end Periodic

/-- The derivative `dζ / dw` of the cylinder coordinates in the chart `a`. -/
def lam (a : Bool) (w : PlaneCoord) : ℂ := (kap a : ℂ) / cxi w

theorem lam_ne (a : Bool) {w : PlaneCoord} (hw : w ≠ 0) : lam a w ≠ 0 :=
  div_ne_zero (by exact_mod_cast kap_ne a) (cxi_ne hw)

theorem lam_invc (a : Bool) {w : PlaneCoord} (hw : w ≠ 0) :
    lam (!a) (invc w) * (-((cxi w) ^ 2)⁻¹) = lam a w := by
  unfold lam
  rw [cxi_invc, kap_not]
  have h := cxi_ne hw
  push_cast
  field_simp
  ring

/-- The derivative of the cylinder coordinates. -/
def dlift (a : Bool) (w : PlaneCoord) : PlaneCoord →L[ℝ] PlaneCoord :=
  pc.comp ((lam a w • (1 : ℂ →L[ℝ] ℂ)).comp
    (cxi.toContinuousLinearEquiv : PlaneCoord →L[ℝ] ℂ))

theorem dlift_apply (a : Bool) (w h : PlaneCoord) : dlift a w h = pc (lam a w * cxi h) := rfl

theorem hasDerivAt_branch (a : Bool) {w₀ : PlaneCoord} (h₀ : w₀ ≠ 0) :
    HasDerivAt (fun z : ℂ => (kap a : ℂ) *
      (Complex.log (z / cxi w₀) + Complex.log (cxi w₀))) (lam a w₀) (cxi w₀) := by
  have h1 : HasDerivAt (fun z : ℂ => z / cxi w₀) (1 / cxi w₀) (cxi w₀) :=
    (hasDerivAt_id (cxi w₀)).div_const _
  have h2 : cxi w₀ / cxi w₀ ∈ Complex.slitPlane := by
    rw [div_self (cxi_ne h₀)]
    exact Complex.one_mem_slitPlane
  have h3 := ((h1.clog h2).add_const (Complex.log (cxi w₀))).const_mul (kap a : ℂ)
  refine h3.congr_deriv ?_
  rw [div_self (cxi_ne h₀), lam]
  ring

theorem contDiffAt_branch (a : Bool) {w₀ : PlaneCoord} (h₀ : w₀ ≠ 0) :
    ContDiffAt ℝ ∞ (fun w => pc ((kap a : ℂ) *
      (Complex.log (cxi w / cxi w₀) + Complex.log (cxi w₀)))) w₀ := by
  have h2 : cxi w₀ / cxi w₀ ∈ Complex.slitPlane := by
    rw [div_self (cxi_ne h₀)]
    exact Complex.one_mem_slitPlane
  have h1 : ContDiffAt ℂ ∞ (fun z : ℂ => (kap a : ℂ) *
      (Complex.log (z / cxi w₀) + Complex.log (cxi w₀))) (cxi w₀) := by
    refine contDiffAt_const.mul (ContDiffAt.add ?_ contDiffAt_const)
    have hg : ContDiffAt ℂ ∞ (fun z : ℂ => z / cxi w₀) (cxi w₀) := contDiffAt_id.div_const _
    exact ContDiffAt.comp (g := Complex.log) (f := fun z : ℂ => z / cxi w₀) (cxi w₀)
      (Complex.contDiffAt_log h2) hg
  exact pc.contDiff.contDiffAt.comp w₀ ((h1.restrict_scalars ℝ).comp w₀
    cxi.toContinuousLinearEquiv.contDiff.contDiffAt)

theorem branch_self (a : Bool) {w₀ : PlaneCoord} (h₀ : w₀ ≠ 0) :
    pc ((kap a : ℂ) * (Complex.log (cxi w₀ / cxi w₀) + Complex.log (cxi w₀))) = liftC a w₀ := by
  rw [div_self (cxi_ne h₀), Complex.log_one, zero_add]
  rfl

section Comp

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : PlaneCoord → F}
  (hG : ∀ y, G (y + planeDir 0) = G y)
include hG

theorem branch_eventually (a : Bool) {w₀ : PlaneCoord} (h₀ : w₀ ≠ 0) :
    (fun w => G (liftC a w)) =ᶠ[𝓝 w₀] fun w => G (pc ((kap a : ℂ) *
      (Complex.log (cxi w / cxi w₀) + Complex.log (cxi w₀)))) := by
  filter_upwards [isOpen_ne.mem_nhds h₀] with w hw
  exact per_liftC_branch hG a h₀ hw

theorem contDiffAt_comp_liftC (a : Bool) {w₀ : PlaneCoord} (h₀ : w₀ ≠ 0)
    (hs : ContDiffAt ℝ ∞ G (liftC a w₀)) : ContDiffAt ℝ ∞ (fun w => G (liftC a w)) w₀ := by
  refine ContDiffAt.congr_of_eventuallyEq ?_ (branch_eventually hG a h₀)
  rw [← branch_self a h₀] at hs
  exact hs.comp w₀ (contDiffAt_branch a h₀)

theorem hasFDerivAt_comp_liftC (a : Bool) {w₀ : PlaneCoord} (h₀ : w₀ ≠ 0)
    {G' : PlaneCoord →L[ℝ] F} (hs : HasFDerivAt G G' (liftC a w₀)) :
    HasFDerivAt (fun w => G (liftC a w)) (G'.comp (dlift a w₀)) w₀ := by
  refine HasFDerivAt.congr_of_eventuallyEq ?_ (branch_eventually hG a h₀)
  have h1 := (hasDerivAt_branch a h₀).complexToReal_fderiv
  have h2 := h1.comp w₀ (cxi.toContinuousLinearEquiv : PlaneCoord →L[ℝ] ℂ).hasFDerivAt
  have h3 := pc.hasFDerivAt.comp w₀ h2
  rw [← branch_self a h₀] at hs
  exact hs.comp w₀ h3

end Comp

/-! ### The two polar charts -/

open Classical in
/-- The sphere as the plane and the point at infinity, with the charts `w = z` and `w = 1/z`. -/
def sphChart (ρ : ℝ) (hρ : 1 < ρ) : Bool → PartialEquiv (PlaneCoord ⊕ Unit) PlaneCoord
  | false =>
    { toFun := Sum.elim id fun _ => 0
      invFun := Sum.inl
      source := {x | ∃ z, x = Sum.inl z ∧ ‖z‖ < ρ}
      target := Metric.ball 0 ρ
      map_source' := by
        rintro x ⟨z, rfl, hz⟩
        simpa using hz
      map_target' := fun w hw => ⟨w, rfl, by simpa using hw⟩
      left_inv' := by
        rintro x ⟨z, rfl, -⟩
        rfl
      right_inv' := fun w _ => rfl }
  | true =>
    { toFun := Sum.elim invc fun _ => 0
      invFun := fun w => if w = 0 then Sum.inr () else Sum.inl (invc w)
      source := {x | (∃ z, x = Sum.inl z ∧ ρ⁻¹ < ‖z‖) ∨ x = Sum.inr ()}
      target := Metric.ball 0 ρ
      map_source' := by
        rintro x (⟨z, rfl, hz⟩ | rfl)
        · rw [Metric.mem_ball, dist_zero_right]
          show ‖invc z‖ < ρ
          rw [norm_invc]
          exact inv_lt_of_inv_lt (lt_trans one_pos hρ) hz
        · exact Metric.mem_ball_self (lt_trans one_pos hρ)
      map_target' := by
        intro w hw
        by_cases h : w = 0
        · right
          exact if_pos h
        · left
          refine ⟨invc w, if_neg h, ?_⟩
          rw [norm_invc]
          have hw' : ‖w‖ < ρ := by simpa using hw
          exact inv_lt_inv_of_lt (norm_pos_iff.2 h) hw'
      left_inv' := by
        rintro x (⟨z, rfl, hz⟩ | rfl)
        · have hz0 : z ≠ 0 := by
            rintro rfl
            rw [norm_zero] at hz
            exact absurd hz (not_lt.2 (inv_nonneg.2 (lt_trans one_pos hρ).le))
          show (if invc z = 0 then Sum.inr () else Sum.inl (invc (invc z))) = Sum.inl z
          rw [if_neg (invc_ne hz0), invc_invc]
        · show (if (0 : PlaneCoord) = 0 then Sum.inr () else Sum.inl (invc 0)) = Sum.inr ()
          rw [if_pos rfl]
      right_inv' := by
        intro w _
        dsimp only
        by_cases h : w = 0
        · rw [if_pos h, h]
          rfl
        · rw [if_neg h]
          exact invc_invc w }

theorem sphChart_target (ρ : ℝ) (hρ : 1 < ρ) (a : Bool) :
    (sphChart ρ hρ a).target = Metric.ball 0 ρ := by cases a <;> rfl

theorem sph_symm_false (ρ : ℝ) (hρ : 1 < ρ) (w : PlaneCoord) :
    (sphChart ρ hρ false).symm w = Sum.inl w := rfl

open Classical in
theorem sph_symm_true (ρ : ℝ) (hρ : 1 < ρ) (w : PlaneCoord) :
    (sphChart ρ hρ true).symm w = if w = 0 then Sum.inr () else Sum.inl (invc w) := rfl

theorem sph_symm_ne (ρ : ℝ) (hρ : 1 < ρ) (a : Bool) {w : PlaneCoord} (hw : w ≠ 0) :
    (sphChart ρ hρ a).symm w = Sum.inl (if a then invc w else w) := by
  cases a
  · rfl
  · rw [sph_symm_true, if_neg hw]
    rfl

theorem sph_mem_source (ρ : ℝ) (hρ : 1 < ρ) (a : Bool) (z : PlaneCoord) :
    Sum.inl z ∈ (sphChart ρ hρ a).source ↔ if a then ρ⁻¹ < ‖z‖ else ‖z‖ < ρ := by
  cases a
  · constructor
    · rintro ⟨z', h, hz⟩
      cases h
      exact hz
    · exact fun h => ⟨z, rfl, h⟩
  · constructor
    · rintro (⟨z', h, hz⟩ | h)
      · cases h
        exact hz
      · cases h
    · exact fun h => Or.inl ⟨z, rfl, h⟩

theorem sph_apply (ρ : ℝ) (hρ : 1 < ρ) (a : Bool) (z : PlaneCoord) :
    sphChart ρ hρ a (Sum.inl z) = if a then invc z else z := by cases a <;> rfl

/-- The overlap of the two charts is an annulus. -/
def annulus (ρ : ℝ) : Set PlaneCoord := {w | ρ⁻¹ < ‖w‖ ∧ ‖w‖ < ρ}

theorem isOpen_annulus (ρ : ℝ) : IsOpen (annulus ρ) :=
  (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)

theorem annulus_ne {ρ : ℝ} (hρ : 1 < ρ) {w : PlaneCoord} (hw : w ∈ annulus ρ) : w ≠ 0 := by
  rintro rfl
  have h := hw.1
  rw [norm_zero] at h
  exact absurd h (not_lt.2 (inv_nonneg.2 (lt_trans one_pos hρ).le))

theorem sph_overlap_self (ρ : ℝ) (hρ : 1 < ρ) (a : Bool) :
    ((sphChart ρ hρ a).symm.trans (sphChart ρ hρ a)).source = Metric.ball 0 ρ := by
  rw [PartialEquiv.trans_source, PartialEquiv.symm_source, sphChart_target]
  refine inter_eq_left.2 fun w hw => ?_
  exact (sphChart ρ hρ a).map_target (by rwa [sphChart_target])

theorem sph_overlap_ne (ρ : ℝ) (hρ : 1 < ρ) {a b : Bool} (hab : a ≠ b) :
    ((sphChart ρ hρ a).symm.trans (sphChart ρ hρ b)).source = annulus ρ := by
  rw [PartialEquiv.trans_source, PartialEquiv.symm_source, sphChart_target]
  have hb : b = !a := by cases a <;> cases b <;> simp_all
  subst hb
  have hρ0 : 0 < ρ := lt_trans one_pos hρ
  ext w
  simp only [mem_inter_iff, mem_preimage, Metric.mem_ball, dist_zero_right]
  by_cases hw : w = 0
  · subst hw
    constructor
    · rintro ⟨-, h⟩
      cases a
      · rw [sph_symm_false, sph_mem_source] at h
        simp only [Bool.not_false, if_true, norm_zero] at h
        exact absurd h (not_lt.2 (inv_nonneg.2 hρ0.le))
      · rw [sph_symm_true, if_pos rfl] at h
        obtain ⟨z, h, -⟩ := h
        cases h
    · exact fun h => absurd rfl (annulus_ne hρ h)
  · rw [sph_symm_ne ρ hρ a hw, sph_mem_source]
    have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
    cases a
    · simp only [Bool.not_false, if_true, Bool.false_eq_true, if_false]
      exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
    · simp only [Bool.not_true, Bool.false_eq_true, if_false, if_true, norm_invc]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h1⟩
        exact inv_lt_of_inv_lt hn h2
      · rintro ⟨h1, h2⟩
        refine ⟨h2, ?_⟩
        exact inv_lt_of_inv_lt hρ0 h1

theorem sph_change_self (ρ : ℝ) (hρ : 1 < ρ) (a : Bool) {w : PlaneCoord} (hw : ‖w‖ < ρ) :
    sphChart ρ hρ a ((sphChart ρ hρ a).symm w) = w :=
  (sphChart ρ hρ a).right_inv (by rw [sphChart_target]; simpa using hw)

theorem sph_change_ne (ρ : ℝ) (hρ : 1 < ρ) {a b : Bool} (hab : a ≠ b) {w : PlaneCoord}
    (hw : w ≠ 0) : sphChart ρ hρ b ((sphChart ρ hρ a).symm w) = invc w := by
  rw [sph_symm_ne ρ hρ a hw, sph_apply]
  cases a <;> cases b <;> simp at hab ⊢

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Presentation
end
