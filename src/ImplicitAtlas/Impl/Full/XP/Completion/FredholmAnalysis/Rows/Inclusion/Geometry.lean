import ImplicitAtlas.Specs.Full.EL.WeightedInclusion
import ImplicitAtlas.Impl.Full.EL.WeightedInclusion.Compatibility
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded.Basic

/-!
# The holomorphic parameter of a bubble end

Derivative, local inverses, the global section of `bubbleParam` on the punctured disc, transport of
null sets in both directions and the change of variables estimate.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Inclusion

open MeasureTheory Set Filter
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op
  (local_inverse ae_restrict_of_locally period_le_strip)
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded
  (mem_period_of redPeriod redPeriod_zero mem_strip_redPeriod ae_strip_of_period)
open scoped ENNReal Topology ContDiff

variable (dir : EndDirection) (N : ℝ)

/-- The open strip of the end. -/
abbrev stripOf : Set PlaneCoord := (dir.region N).strip

theorem outwardSign_sq : dir.outwardSign ^ 2 = 1 := by
  cases dir <;> simp [EndDirection.outwardSign]

theorem outwardSign_ne : dir.outwardSign ≠ 0 := by
  cases dir <;> simp [EndDirection.outwardSign]

theorem distance_eq (y : PlaneCoord) :
    (dir.region N).distance y = dir.outwardSign * (y 1 - N) := by
  cases dir <;> simp [EndDirection.region, CylinderRegion.distance, EndDirection.outwardSign]

theorem mem_strip_iff (y : PlaneCoord) :
    y ∈ stripOf dir N ↔ 0 < (dir.region N).distance y := by
  cases dir <;>
    simp [stripOf, EndDirection.region, CylinderRegion.strip, CylinderRegion.distance, sub_pos]

theorem isOpen_stripOf : IsOpen (stripOf dir N) := (dir.region N).isOpen_strip

theorem planeDir_zero_zero : (planeDir 0 : PlaneCoord) 0 = 1 := by simp [planeDir]

theorem planeDir_zero_one : (planeDir 0 : PlaneCoord) 1 = 0 := by simp [planeDir]

theorem distance_add (y : PlaneCoord) :
    (dir.region N).distance (y + planeDir 0) = (dir.region N).distance y := by
  rw [distance_eq, distance_eq, PiLp.add_apply, planeDir_zero_one, add_zero]

theorem strip_add (y : PlaneCoord) : y + planeDir 0 ∈ stripOf dir N ↔ y ∈ stripOf dir N := by
  rw [mem_strip_iff, mem_strip_iff, distance_add]

/-- The radius. -/
def rad (y : PlaneCoord) : ℝ := Real.exp (-(dir.region N).distance y)

/-- The angle. -/
def ang (y : PlaneCoord) : ℝ := -dir.outwardSign * (2 * Real.pi) * y 0

theorem rad_pos (y : PlaneCoord) : 0 < rad dir N y := Real.exp_pos _

theorem rad_add (y : PlaneCoord) : rad dir N (y + planeDir 0) = rad dir N y := by
  unfold rad
  rw [distance_add]

theorem cos_ang_add (y : PlaneCoord) :
    Real.cos (ang dir (y + planeDir 0)) = Real.cos (ang dir y) := by
  have h0 : (y + planeDir 0 : PlaneCoord) 0 = y 0 + 1 := by
    rw [PiLp.add_apply, planeDir_zero_zero]
  unfold ang
  rw [h0]
  cases dir
  · have e : -EndDirection.positive.outwardSign * (2 * Real.pi) * (y 0 + 1) =
        -EndDirection.positive.outwardSign * (2 * Real.pi) * y 0 - 2 * Real.pi := by
      simp only [EndDirection.outwardSign]; ring
    rw [e, Real.cos_sub_two_pi]
  · have e : -EndDirection.negative.outwardSign * (2 * Real.pi) * (y 0 + 1) =
        -EndDirection.negative.outwardSign * (2 * Real.pi) * y 0 + 2 * Real.pi := by
      simp only [EndDirection.outwardSign]; ring
    rw [e, Real.cos_add_two_pi]

theorem sin_ang_add (y : PlaneCoord) :
    Real.sin (ang dir (y + planeDir 0)) = Real.sin (ang dir y) := by
  have h0 : (y + planeDir 0 : PlaneCoord) 0 = y 0 + 1 := by
    rw [PiLp.add_apply, planeDir_zero_zero]
  unfold ang
  rw [h0]
  cases dir
  · have e : -EndDirection.positive.outwardSign * (2 * Real.pi) * (y 0 + 1) =
        -EndDirection.positive.outwardSign * (2 * Real.pi) * y 0 - 2 * Real.pi := by
      simp only [EndDirection.outwardSign]; ring
    rw [e, Real.sin_sub_two_pi]
  · have e : -EndDirection.negative.outwardSign * (2 * Real.pi) * (y 0 + 1) =
        -EndDirection.negative.outwardSign * (2 * Real.pi) * y 0 + 2 * Real.pi := by
      simp only [EndDirection.outwardSign]; ring
    rw [e, Real.sin_add_two_pi]

theorem bubbleParam_zero (y : PlaneCoord) :
    bubbleParam dir N y 0 = rad dir N y * Real.cos (ang dir y) := rfl

theorem bubbleParam_one (y : PlaneCoord) :
    bubbleParam dir N y 1 = rad dir N y * Real.sin (ang dir y) := rfl

theorem bubbleParam_add (y : PlaneCoord) :
    bubbleParam dir N (y + planeDir 0) = bubbleParam dir N y := by
  ext j
  fin_cases j
  · show rad dir N (y + planeDir 0) * Real.cos (ang dir (y + planeDir 0)) =
      rad dir N y * Real.cos (ang dir y)
    rw [rad_add, cos_ang_add]
  · show rad dir N (y + planeDir 0) * Real.sin (ang dir (y + planeDir 0)) =
      rad dir N y * Real.sin (ang dir y)
    rw [rad_add, sin_ang_add]

/-! ### Smoothness and the derivative -/

theorem contDiff_coord (i : Fin 2) : ContDiff ℝ ∞ (fun y : PlaneCoord => y i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

theorem contDiff_rad : ContDiff ℝ ∞ (rad dir N) := by
  have e : rad dir N = fun y => Real.exp (-(dir.outwardSign * (y 1 - N))) := by
    funext y
    rw [rad, distance_eq]
  rw [e]
  exact Real.contDiff_exp.comp (contDiff_const.mul ((contDiff_coord 1).sub contDiff_const)).neg

theorem contDiff_ang : ContDiff ℝ ∞ (ang dir) := contDiff_const.mul (contDiff_coord 0)

theorem contDiff_bubbleParam : ContDiff ℝ ∞ (bubbleParam dir N) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact (contDiff_rad dir N).mul (contDiff_ang dir).cos
  · exact (contDiff_rad dir N).mul (contDiff_ang dir).sin

theorem differentiable_bubbleParam : Differentiable ℝ (bubbleParam dir N) :=
  (contDiff_bubbleParam dir N).differentiable (by simp)

private theorem hasDerivAt_line {f : PlaneCoord → ℝ} {y h : PlaneCoord}
    (hf : DifferentiableAt ℝ f y) :
    HasDerivAt (fun t : ℝ => f (y + t • h)) (fderiv ℝ f y h) 0 := by
  have hline : HasDerivAt (fun t : ℝ => y + t • h) h 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add y
  have h' : HasFDerivAt f (fderiv ℝ f y) (y + (0 : ℝ) • h) := by
    rw [zero_smul, add_zero]
    exact hf.hasFDerivAt
  exact h'.comp_hasDerivAt 0 hline

private theorem hasDerivAt_coord (y h : PlaneCoord) (i : Fin 2) :
    HasDerivAt (fun t : ℝ => (y + t • h) i) (h i) 0 := by
  have e : (fun t : ℝ => (y + t • h) i) = fun t => y i + t * h i := by
    funext t
    rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [e]
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (h i)).const_add (y i)

theorem fderiv_bubbleParam_apply (y h : PlaneCoord) (i : Fin 2) :
    fderiv ℝ (bubbleParam dir N) y h i = fderiv ℝ (fun x => bubbleParam dir N x i) y h := by
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp y
    (differentiable_bubbleParam dir N y).hasFDerivAt
  have h2 : (fun x => bubbleParam dir N x i) =
      (EuclideanSpace.proj (𝕜 := ℝ) i) ∘ bubbleParam dir N := rfl
  rw [h2, h1.fderiv]
  rfl

theorem fderiv_zero_comp (y h : PlaneCoord) :
    fderiv ℝ (bubbleParam dir N) y h 0 = dir.outwardSign * rad dir N y *
      (2 * Real.pi * h 0 * Real.sin (ang dir y) - h 1 * Real.cos (ang dir y)) := by
  rw [fderiv_bubbleParam_apply]
  have hd : DifferentiableAt ℝ (fun x => bubbleParam dir N x 0) y :=
    ((contDiff_rad dir N).mul (contDiff_ang dir).cos).differentiable (by simp) y
  refine (hasDerivAt_line hd).unique ?_
  have hr : HasDerivAt (fun t : ℝ => rad dir N (y + t • h))
      (rad dir N y * -(dir.outwardSign * h 1)) 0 := by
    have e : (fun t : ℝ => rad dir N (y + t • h)) =
        fun t => Real.exp (-(dir.outwardSign * ((y + t • h) 1 - N))) := by
      funext t
      rw [rad, distance_eq]
    rw [e]
    have := (((hasDerivAt_coord y h 1).sub_const N).const_mul dir.outwardSign).neg.exp
    simp only [zero_smul, add_zero] at this
    have er : rad dir N y = Real.exp (-(dir.outwardSign * (y 1 - N))) := by
      rw [rad, distance_eq]
    rw [er]
    exact this
  have ha : HasDerivAt (fun t : ℝ => ang dir (y + t • h))
      (-dir.outwardSign * (2 * Real.pi) * h 0) 0 :=
    (hasDerivAt_coord y h 0).const_mul _
  have := hr.mul ha.cos
  simp only [zero_smul, add_zero] at this
  refine this.congr_deriv ?_
  ring

theorem fderiv_one_comp (y h : PlaneCoord) :
    fderiv ℝ (bubbleParam dir N) y h 1 = -(dir.outwardSign * rad dir N y) *
      (2 * Real.pi * h 0 * Real.cos (ang dir y) + h 1 * Real.sin (ang dir y)) := by
  rw [fderiv_bubbleParam_apply]
  have hd : DifferentiableAt ℝ (fun x => bubbleParam dir N x 1) y :=
    ((contDiff_rad dir N).mul (contDiff_ang dir).sin).differentiable (by simp) y
  refine (hasDerivAt_line hd).unique ?_
  have hr : HasDerivAt (fun t : ℝ => rad dir N (y + t • h))
      (rad dir N y * -(dir.outwardSign * h 1)) 0 := by
    have e : (fun t : ℝ => rad dir N (y + t • h)) =
        fun t => Real.exp (-(dir.outwardSign * ((y + t • h) 1 - N))) := by
      funext t
      rw [rad, distance_eq]
    rw [e]
    have := (((hasDerivAt_coord y h 1).sub_const N).const_mul dir.outwardSign).neg.exp
    simp only [zero_smul, add_zero] at this
    have er : rad dir N y = Real.exp (-(dir.outwardSign * (y 1 - N))) := by
      rw [rad, distance_eq]
    rw [er]
    exact this
  have ha : HasDerivAt (fun t : ℝ => ang dir (y + t • h))
      (-dir.outwardSign * (2 * Real.pi) * h 0) 0 :=
    (hasDerivAt_coord y h 0).const_mul _
  have := hr.mul ha.sin
  simp only [zero_smul, add_zero] at this
  refine this.congr_deriv ?_
  ring

/-- The columns of the inverse of the derivative. -/
def invCol (i : Fin 2) (y : PlaneCoord) : PlaneCoord :=
  if i = 0 then
    !₂[dir.outwardSign * Real.sin (ang dir y) / (2 * Real.pi * rad dir N y),
      -(dir.outwardSign * Real.cos (ang dir y)) / rad dir N y]
  else
    !₂[-(dir.outwardSign * Real.cos (ang dir y)) / (2 * Real.pi * rad dir N y),
      -(dir.outwardSign * Real.sin (ang dir y)) / rad dir N y]

private theorem inv_identity {σ r s c p : ℝ} (hσ : σ ^ 2 = 1) (hr : r ≠ 0) (hp : p ≠ 0)
    (hsc : s ^ 2 + c ^ 2 = 1) :
    σ * r * (2 * p * (σ * s / (2 * p * r)) * s - -(σ * c) / r * c) = 1 ∧
    -(σ * r) * (2 * p * (σ * s / (2 * p * r)) * c + -(σ * c) / r * s) = 0 ∧
    σ * r * (2 * p * (-(σ * c) / (2 * p * r)) * s - -(σ * s) / r * c) = 0 ∧
    -(σ * r) * (2 * p * (-(σ * c) / (2 * p * r)) * c + -(σ * s) / r * s) = 1 := by
  have e1 : 2 * p * (σ * s / (2 * p * r)) = σ * s / r := by field_simp <;> ring
  have e2 : 2 * p * (-(σ * c) / (2 * p * r)) = -(σ * c) / r := by field_simp <;> ring
  rw [e1, e2]
  have f1 : σ * r * (σ * s / r * s - -(σ * c) / r * c) = σ ^ 2 * (s ^ 2 + c ^ 2) := by
    field_simp <;> ring
  have f2 : -(σ * r) * (σ * s / r * c + -(σ * c) / r * s) = 0 := by field_simp <;> ring
  have f3 : σ * r * (-(σ * c) / r * s - -(σ * s) / r * c) = 0 := by field_simp <;> ring
  have f4 : -(σ * r) * (-(σ * c) / r * c + -(σ * s) / r * s) = σ ^ 2 * (s ^ 2 + c ^ 2) := by
    field_simp <;> ring
  exact ⟨by rw [f1, hσ, hsc, one_mul], f2, f3, by rw [f4, hσ, hsc, one_mul]⟩

theorem fderiv_invCol (i : Fin 2) (y : PlaneCoord) :
    fderiv ℝ (bubbleParam dir N) y (invCol dir N i y) = planeDir i := by
  have h := inv_identity (p := Real.pi) (outwardSign_sq dir) (rad_pos dir N y).ne' Real.pi_ne_zero
    (Real.sin_sq_add_cos_sq (ang dir y))
  have c00 : (invCol dir N 0 y) 0 =
      dir.outwardSign * Real.sin (ang dir y) / (2 * Real.pi * rad dir N y) := rfl
  have c01 : (invCol dir N 0 y) 1 = -(dir.outwardSign * Real.cos (ang dir y)) / rad dir N y := rfl
  have c10 : (invCol dir N 1 y) 0 =
      -(dir.outwardSign * Real.cos (ang dir y)) / (2 * Real.pi * rad dir N y) := rfl
  have c11 : (invCol dir N 1 y) 1 = -(dir.outwardSign * Real.sin (ang dir y)) / rad dir N y := rfl
  have p00 : (planeDir 0 : PlaneCoord) 0 = 1 := by simp [planeDir]
  have p01 : (planeDir 0 : PlaneCoord) 1 = 0 := by simp [planeDir]
  have p10 : (planeDir 1 : PlaneCoord) 0 = 0 := by simp [planeDir]
  have p11 : (planeDir 1 : PlaneCoord) 1 = 1 := by simp [planeDir]
  ext j
  fin_cases i <;> fin_cases j
  · show fderiv ℝ (bubbleParam dir N) y (invCol dir N 0 y) 0 = (planeDir 0 : PlaneCoord) 0
    rw [fderiv_zero_comp, c00, c01, p00]
    exact h.1
  · show fderiv ℝ (bubbleParam dir N) y (invCol dir N 0 y) 1 = (planeDir 0 : PlaneCoord) 1
    rw [fderiv_one_comp, c00, c01, p01]
    exact h.2.1
  · show fderiv ℝ (bubbleParam dir N) y (invCol dir N 1 y) 0 = (planeDir 1 : PlaneCoord) 0
    rw [fderiv_zero_comp, c10, c11, p10]
    exact h.2.2.1
  · show fderiv ℝ (bubbleParam dir N) y (invCol dir N 1 y) 1 = (planeDir 1 : PlaneCoord) 1
    rw [fderiv_one_comp, c10, c11, p11]
    exact h.2.2.2

theorem plane_decomp (w : PlaneCoord) : w = w 0 • planeDir 0 + w 1 • planeDir 1 := by
  ext j
  fin_cases j <;> simp [planeDir, EuclideanSpace.single_apply]

theorem fderiv_bubbleParam_bijective (y : PlaneCoord) :
    Function.Bijective (fderiv ℝ (bubbleParam dir N) y) := by
  have hs : Function.Surjective (fderiv ℝ (bubbleParam dir N) y) := by
    intro w
    refine ⟨w 0 • invCol dir N 0 y + w 1 • invCol dir N 1 y, ?_⟩
    rw [map_add, _root_.map_smul, _root_.map_smul, fderiv_invCol, fderiv_invCol]
    exact (plane_decomp w).symm
  refine ⟨?_, hs⟩
  exact (LinearMap.injective_iff_surjective
    (f := (fderiv ℝ (bubbleParam dir N) y).toLinearMap)).2 hs

theorem invCol_add (i : Fin 2) (y : PlaneCoord) :
    invCol dir N i (y + planeDir 0) = invCol dir N i y := by
  unfold invCol
  simp only [rad_add, sin_ang_add, cos_ang_add]

theorem contDiff_invCol (i : Fin 2) : ContDiff ℝ ∞ (invCol dir N i) := by
  have hr := contDiff_rad dir N
  have hs : ContDiff ℝ ∞ (fun y => Real.sin (ang dir y)) := (contDiff_ang dir).sin
  have hc : ContDiff ℝ ∞ (fun y => Real.cos (ang dir y)) := (contDiff_ang dir).cos
  have h2 : ∀ y, 2 * Real.pi * rad dir N y ≠ 0 := fun y =>
    mul_ne_zero Real.two_pi_pos.ne' (rad_pos dir N y).ne'
  have hr0 : ∀ y, rad dir N y ≠ 0 := fun y => (rad_pos dir N y).ne'
  rw [contDiff_euclidean]
  intro j
  fin_cases i <;> fin_cases j
  · exact (contDiff_const.mul hs).div (contDiff_const.mul hr) h2
  · exact (contDiff_const.mul hc).neg.div hr hr0
  · exact (contDiff_const.mul hc).neg.div (contDiff_const.mul hr) h2
  · exact (contDiff_const.mul hs).neg.div hr hr0

/-! ### The global section on the punctured disc -/

theorem norm_eq_abs (z : PlaneCoord) : ‖z‖ = Complex.abs ⟨z 0, z 1⟩ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Complex.abs_apply, Complex.normSq_mk]
  simp only [Real.norm_eq_abs, sq, abs_mul_abs_self]

/-- A section of `bubbleParam` over the punctured disc with values in one period. -/
def sect (z : PlaneCoord) : PlaneCoord :=
  !₂[Int.fract (Complex.arg ⟨z 0, z 1⟩ / (-dir.outwardSign * (2 * Real.pi))),
    N - dir.outwardSign * Real.log ‖z‖]

theorem sect_zero (z : PlaneCoord) : sect dir N z 0 =
    Int.fract (Complex.arg ⟨z 0, z 1⟩ / (-dir.outwardSign * (2 * Real.pi))) := rfl

theorem sect_one (z : PlaneCoord) : sect dir N z 1 = N - dir.outwardSign * Real.log ‖z‖ := rfl

theorem distance_sect (z : PlaneCoord) :
    (dir.region N).distance (sect dir N z) = -Real.log ‖z‖ := by
  rw [distance_eq, sect_one]
  linear_combination (-Real.log ‖z‖) * outwardSign_sq dir

theorem bubbleParam_sect {z : PlaneCoord} (hz : z ≠ 0) :
    bubbleParam dir N (sect dir N z) = z := by
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hw0 : (⟨z 0, z 1⟩ : ℂ) ≠ 0 := by
    intro h
    apply hz
    have h0 := congrArg Complex.re h
    have h1 := congrArg Complex.im h
    ext j
    fin_cases j
    · exact h0
    · exact h1
  have habs : Complex.abs (⟨z 0, z 1⟩ : ℂ) = ‖z‖ := (norm_eq_abs z).symm
  have hrad : rad dir N (sect dir N z) = ‖z‖ := by
    rw [rad, distance_sect, neg_neg, Real.exp_log hn]
  have hang : ∃ m : ℤ, ang dir (sect dir N z) =
      Complex.arg (⟨z 0, z 1⟩ : ℂ) + m * (2 * Real.pi) := by
    obtain ⟨s, hs⟩ : ∃ s : ℤ, (s : ℝ) = dir.outwardSign := by
      cases dir
      · exact ⟨1, by simp [EndDirection.outwardSign]⟩
      · exact ⟨-1, by simp [EndDirection.outwardSign]⟩
    have hne : -dir.outwardSign * (2 * Real.pi) ≠ 0 :=
      mul_ne_zero (neg_ne_zero.2 (outwardSign_ne dir)) Real.two_pi_pos.ne'
    set a := Complex.arg (⟨z 0, z 1⟩ : ℂ) with ha
    refine ⟨s * ⌊a / (-dir.outwardSign * (2 * Real.pi))⌋, ?_⟩
    have e : -dir.outwardSign * (2 * Real.pi) * (a / (-dir.outwardSign * (2 * Real.pi))) = a := by
      field_simp [outwardSign_ne dir, Real.pi_ne_zero]
    unfold ang
    rw [sect_zero, ← ha, ← Int.self_sub_floor, mul_sub, e, Int.cast_mul, hs]
    ring
  obtain ⟨m, hm⟩ := hang
  ext j
  fin_cases j
  · show rad dir N (sect dir N z) * Real.cos (ang dir (sect dir N z)) = z 0
    rw [hrad, hm, Real.cos_add_int_mul_two_pi, Complex.cos_arg hw0, habs]
    show ‖z‖ * (z 0 / ‖z‖) = z 0
    field_simp
  · show rad dir N (sect dir N z) * Real.sin (ang dir (sect dir N z)) = z 1
    rw [hrad, hm, Real.sin_add_int_mul_two_pi, Complex.sin_arg, habs]
    show ‖z‖ * (z 1 / ‖z‖) = z 1
    field_simp

/-- The fundamental domain of the strip. -/
def box : Set PlaneCoord := {y | 0 ≤ y 0 ∧ y 0 < 1 ∧ y ∈ stripOf dir N}

theorem sect_mem_box {z : PlaneCoord} (hz : z ∈ bubbleDisc) (hz0 : z ≠ 0) :
    sect dir N z ∈ box dir N := by
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have h1 : ‖z‖ < 1 := by simpa [bubbleDisc] using hz
  refine ⟨?_, ?_, ?_⟩
  · rw [sect_zero]
    exact Int.fract_nonneg _
  · rw [sect_zero]
    exact Int.fract_lt_one _
  · rw [mem_strip_iff, distance_sect]
    exact neg_pos.2 (Real.log_neg hn h1)

theorem bubbleParam_injOn : Set.InjOn (bubbleParam dir N) (box dir N) := by
  rintro y ⟨h0, h1, -⟩ y' ⟨h0', h1', -⟩ h
  have hr : rad dir N y = rad dir N y' := by
    have := congrArg norm h
    rwa [norm_bubbleParam, norm_bubbleParam] at this
  have hd : (dir.region N).distance y = (dir.region N).distance y' :=
    neg_injective (Real.exp_injective hr)
  have hy1 : y 1 = y' 1 := by
    rw [distance_eq, distance_eq] at hd
    have := mul_left_cancel₀ (outwardSign_ne dir) hd
    linarith
  have hc : Real.cos (ang dir y) = Real.cos (ang dir y') := by
    have := congrArg (fun z : PlaneCoord => z 0) h
    simp only [bubbleParam_zero] at this
    rw [hr] at this
    exact mul_left_cancel₀ (rad_pos dir N y').ne' this
  have hs : Real.sin (ang dir y) = Real.sin (ang dir y') := by
    have := congrArg (fun z : PlaneCoord => z 1) h
    simp only [bubbleParam_one] at this
    rw [hr] at this
    exact mul_left_cancel₀ (rad_pos dir N y').ne' this
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
  have hy0 : y 0 = y' 0 := by
    unfold ang at hk
    have e : -dir.outwardSign * (y 0 - y' 0) = (k : ℝ) := by
      apply mul_left_cancel₀ Real.two_pi_pos.ne'
      linear_combination hk
    have habs : |(k : ℝ)| < 1 := by
      rw [← e, abs_mul, abs_neg]
      have : |dir.outwardSign| = 1 := by cases dir <;> simp [EndDirection.outwardSign]
      rw [this, one_mul, abs_lt]
      constructor <;> linarith
    have hk0 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast habs)
    rw [hk0, Int.cast_zero] at e
    have := (mul_eq_zero.1 e).resolve_left (neg_ne_zero.2 (outwardSign_ne dir))
    linarith
  ext j
  fin_cases j
  · exact hy0
  · exact hy1

theorem bubbleParam_ne_zero {y : PlaneCoord} (hy : y ∈ stripOf dir N) :
    bubbleParam dir N y ∈ bubbleDisc ∧ bubbleParam dir N y ≠ 0 :=
  bubbleParam_mem dir N y hy

theorem sect_bubbleParam {y : PlaneCoord} (hy : y ∈ box dir N) :
    sect dir N (bubbleParam dir N y) = y := by
  obtain ⟨hm, h0⟩ := bubbleParam_ne_zero dir N hy.2.2
  exact bubbleParam_injOn dir N (sect_mem_box dir N hm h0) hy (bubbleParam_sect dir N h0)

theorem measurable_sect : Measurable (sect dir N) := by
  have h0 : Measurable fun z : PlaneCoord => z 0 := (contDiff_coord 0).continuous.measurable
  have h1 : Measurable fun z : PlaneCoord => z 1 := (contDiff_coord 1).continuous.measurable
  have hc : Measurable fun z : PlaneCoord => (⟨z 0, z 1⟩ : ℂ) :=
    Complex.measurableEquivRealProd.symm.measurable.comp (h0.prod_mk h1)
  have ha : Measurable fun z : PlaneCoord =>
      Int.fract (Complex.arg ⟨z 0, z 1⟩ / (-dir.outwardSign * (2 * Real.pi))) :=
    measurable_fract.comp ((Complex.measurable_arg.comp hc).div_const _)
  have hb : Measurable fun z : PlaneCoord => N - dir.outwardSign * Real.log ‖z‖ :=
    measurable_const.sub ((Real.measurable_log.comp measurable_norm).const_mul _)
  have h : Measurable fun z : PlaneCoord =>
      (![Int.fract (Complex.arg ⟨z 0, z 1⟩ / (-dir.outwardSign * (2 * Real.pi))),
        N - dir.outwardSign * Real.log ‖z‖] : Fin 2 → ℝ) := by
    refine measurable_pi_iff.2 fun i => ?_
    fin_cases i
    · exact ha
    · exact hb
  exact (EuclideanSpace.measurableEquiv (Fin 2)).symm.measurable.comp h

/-! ### Null sets -/

theorem local_inverse_bubble {y0 : PlaneCoord} (hy0 : y0 ∈ stripOf dir N) :
    ∃ W W' : Set PlaneCoord, ∃ σ : PlaneCoord → PlaneCoord, IsOpen W ∧ IsOpen W' ∧ y0 ∈ W ∧
      W ⊆ stripOf dir N ∧ (∀ r : ℕ, ContDiffOn ℝ r σ W') ∧ MapsTo (bubbleParam dir N) W W' ∧
      MapsTo σ W' W ∧ (∀ y ∈ W, σ (bubbleParam dir N y) = y) ∧
      (∀ z ∈ W', bubbleParam dir N (σ z) = z) :=
  local_inverse (isOpen_stripOf dir N)
    (fun _ => ((contDiff_bubbleParam dir N).of_le (by exact_mod_cast le_top)).contDiffOn)
    (fun y _ => fderiv_bubbleParam_bijective dir N y) hy0

/-- Almost everywhere properties on the disc pull back to the strip. -/
theorem ae_pull {Q : PlaneCoord → Prop} (h : ∀ᵐ z ∂volume.restrict bubbleDisc, Q z) :
    ∀ᵐ y ∂volume.restrict (stripOf dir N), Q (bubbleParam dir N y) := by
  refine ae_restrict_of_locally (isOpen_stripOf dir N) fun y0 hy0 => ?_
  obtain ⟨W, W', σ, hW, -, hy0W, hWU, hσ, hmap, -, hleft, -⟩ := local_inverse_bubble dir N hy0
  refine ⟨W, hW, hy0W, ?_⟩
  set bad := {z : PlaneCoord | z ∈ W' ∩ bubbleDisc ∧ ¬Q z} with hbd
  have hbad : volume bad = 0 := by
    have h1 := (ae_restrict_iff' (Metric.isOpen_ball.measurableSet : MeasurableSet bubbleDisc)).1 h
    refine measure_mono_null ?_ (ae_iff.1 h1)
    intro z hz hh
    exact hz.2 (hh hz.1.2)
  have himg : volume (σ '' bad) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (((hσ 1).differentiableOn le_rfl).mono fun z hz => hz.1.1) hbad
  rw [ae_restrict_iff' hW.measurableSet, ae_iff]
  refine measure_mono_null (fun y hy => ?_) himg
  rw [mem_setOf_eq, Classical.not_imp] at hy
  exact ⟨bubbleParam dir N y,
    ⟨⟨hmap hy.1, (bubbleParam_ne_zero dir N (hWU hy.1)).1⟩, hy.2⟩, hleft y hy.1⟩

/-- Almost everywhere properties on the strip push forward to the disc. -/
theorem ae_push {Q : PlaneCoord → Prop}
    (h : ∀ᵐ y ∂volume.restrict (stripOf dir N), Q (bubbleParam dir N y)) :
    ∀ᵐ z ∂volume.restrict bubbleDisc, Q z := by
  set bad := {y : PlaneCoord | y ∈ stripOf dir N ∧ ¬Q (bubbleParam dir N y)} with hbd
  have hbad : volume bad = 0 := by
    have h1 := (ae_restrict_iff' (isOpen_stripOf dir N).measurableSet).1 h
    refine measure_mono_null ?_ (ae_iff.1 h1)
    intro y hy hh
    exact hy.2 (hh hy.1)
  have himg : volume (bubbleParam dir N '' bad) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (differentiable_bubbleParam dir N).differentiableOn hbad
  refine (ae_restrict_iff' (Metric.isOpen_ball.measurableSet : MeasurableSet bubbleDisc)).2
    (ae_iff.2 ?_)
  refine measure_mono_null (t := {0} ∪ bubbleParam dir N '' bad) (fun z hz => ?_)
    (measure_union_null (measure_singleton _) himg)
  rw [mem_setOf_eq, Classical.not_imp] at hz
  by_cases h0 : z = 0
  · exact Or.inl h0
  · right
    refine ⟨sect dir N z, ⟨(sect_mem_box dir N hz.1 h0).2.2, ?_⟩, bubbleParam_sect dir N h0⟩
    rw [bubbleParam_sect dir N h0]
    exact hz.2

theorem bubbleParam_redPeriod (y : PlaneCoord) :
    bubbleParam dir N (redPeriod y) = bubbleParam dir N y := by
  have hp : Function.Periodic (bubbleParam dir N) (planeDir 0) := bubbleParam_add dir N
  rw [redPeriod, Int.cast_smul_eq_zsmul]
  exact hp.sub_zsmul_eq _

theorem sect_bubbleParam_red {y : PlaneCoord} (hy : y ∈ stripOf dir N) :
    sect dir N (bubbleParam dir N y) = redPeriod y := by
  have hb : redPeriod y ∈ box dir N := by
    refine ⟨?_, ?_, mem_strip_redPeriod hy⟩
    · rw [redPeriod_zero]; exact Int.fract_nonneg _
    · rw [redPeriod_zero]; exact Int.fract_lt_one _
  rw [← bubbleParam_redPeriod dir N y]
  exact sect_bubbleParam dir N hb

/-- The section pushes null sets of the strip to null sets of the disc. -/
theorem quasiMeasurePreserving_sect :
    Measure.QuasiMeasurePreserving (sect dir N) (volume.restrict bubbleDisc)
      (volume.restrict (stripOf dir N)) := by
  refine ⟨measurable_sect dir N, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
  rw [Measure.map_apply (measurable_sect dir N) hs]
  have h1 : ∀ᵐ y ∂volume.restrict (stripOf dir N), y ∉ s := measure_zero_iff_ae_nmem.1 h0
  have h2 : ∀ᵐ z ∂volume.restrict bubbleDisc, sect dir N z ∉ s := by
    refine ae_push dir N (Q := fun z => sect dir N z ∉ s) ?_
    have h3 : ∀ᵐ y ∂volume.restrict (stripOf dir N), redPeriod y ∉ s :=
      ae_strip_of_period (dir := dir) (N := N) (Q := fun z => z ∉ s)
        (ae_mono (period_le_strip dir N) h1)
    filter_upwards [h3, ae_restrict_mem (isOpen_stripOf dir N).measurableSet] with y hy hys
    rwa [sect_bubbleParam_red dir N hys]
  exact measure_zero_iff_ae_nmem.2 h2

/-! ### Change of variables -/

theorem det_plane (L : PlaneCoord →L[ℝ] PlaneCoord) :
    L.det = L (planeDir 0) 0 * L (planeDir 1) 1 - L (planeDir 1) 0 * L (planeDir 0) 1 := by
  rw [ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, planeDir]

theorem abs_det_bubbleParam (y : PlaneCoord) :
    |(fderiv ℝ (bubbleParam dir N) y).det| = 2 * Real.pi * rad dir N y ^ 2 := by
  have p00 : (planeDir 0 : PlaneCoord) 0 = 1 := by simp [planeDir]
  have p01 : (planeDir 0 : PlaneCoord) 1 = 0 := by simp [planeDir]
  have p10 : (planeDir 1 : PlaneCoord) 0 = 0 := by simp [planeDir]
  have p11 : (planeDir 1 : PlaneCoord) 1 = 1 := by simp [planeDir]
  have e : (fderiv ℝ (bubbleParam dir N) y).det = -(2 * Real.pi * rad dir N y ^ 2) := by
    rw [det_plane, fderiv_zero_comp, fderiv_one_comp, fderiv_zero_comp, fderiv_one_comp,
      p00, p01, p10, p11]
    have h1 := outwardSign_sq dir
    have h2 := Real.sin_sq_add_cos_sq (ang dir y)
    linear_combination (-(2 * Real.pi * rad dir N y ^ 2) *
      (Real.sin (ang dir y) ^ 2 + Real.cos (ang dir y) ^ 2)) * h1 +
      (-(2 * Real.pi * rad dir N y ^ 2)) * h2
  rw [e, abs_neg, abs_of_nonneg]
  positivity

theorem measurableSet_box : MeasurableSet (box dir N) := by
  have h0 : Measurable fun z : PlaneCoord => z 0 := (contDiff_coord 0).continuous.measurable
  exact (measurableSet_le measurable_const h0).inter
    ((measurableSet_lt h0 measurable_const).inter (isOpen_stripOf dir N).measurableSet)

theorem box_subset_period : box dir N ⊆ (dir.region N).period := fun _ hy =>
  mem_period_of hy.2.2 hy.1 hy.2.1

theorem lintegral_disc_le (f : PlaneCoord → ℝ≥0∞) :
    ∫⁻ z in bubbleDisc, f z ≤
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ y in box dir N, f (bubbleParam dir N y) := by
  have hsub : bubbleDisc ⊆ {0} ∪ bubbleParam dir N '' box dir N := by
    intro z hz
    by_cases h0 : z = 0
    · exact Or.inl h0
    · exact Or.inr ⟨sect dir N z, sect_mem_box dir N hz h0, bubbleParam_sect dir N h0⟩
  calc ∫⁻ z in bubbleDisc, f z
      ≤ ∫⁻ z in {0} ∪ bubbleParam dir N '' box dir N, f z := lintegral_mono_set hsub
    _ ≤ (∫⁻ z in ({0} : Set PlaneCoord), f z) +
          ∫⁻ z in bubbleParam dir N '' box dir N, f z := lintegral_union_le _ _ _
    _ = ∫⁻ z in bubbleParam dir N '' box dir N, f z := by
        rw [setLIntegral_measure_zero _ _ (measure_singleton _), zero_add]
    _ = ∫⁻ y in box dir N, ENNReal.ofReal |(fderiv ℝ (bubbleParam dir N) y).det| *
          f (bubbleParam dir N y) :=
        lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (measurableSet_box dir N)
          (fun y _ => (differentiable_bubbleParam dir N y).hasFDerivAt.hasFDerivWithinAt)
          (bubbleParam_injOn dir N) f
    _ ≤ ∫⁻ y in box dir N, ENNReal.ofReal (2 * Real.pi) * f (bubbleParam dir N y) := by
        refine setLIntegral_mono' (measurableSet_box dir N) fun y hy => mul_le_mul_right' ?_ _
        refine ENNReal.ofReal_le_ofReal ?_
        rw [abs_det_bubbleParam]
        have h1 : rad dir N y ≤ 1 := by
          rw [rad, Real.exp_le_one_iff, neg_nonpos]
          exact ((mem_strip_iff dir N y).1 hy.2.2).le
        have h2 : rad dir N y ^ 2 ≤ 1 := pow_le_one₀ (rad_pos dir N y).le h1
        calc 2 * Real.pi * rad dir N y ^ 2 ≤ 2 * Real.pi * 1 :=
              mul_le_mul_of_nonneg_left h2 Real.two_pi_pos.le
          _ = 2 * Real.pi := mul_one _
    _ = ENNReal.ofReal (2 * Real.pi) * ∫⁻ y in box dir N, f (bubbleParam dir N y) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Inclusion
end
