import ImplicitAtlas.Impl.Full.EL.WeightedInclusion.Compatibility
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.ChartChange

/-! Pardon, arXiv:1309.2370v6, (B.5.8): the holomorphic parameter of a bubble end,
`y ↦ exp (-dist y - 2πiσ y₀)`, its local inverses given by the complex logarithm, and the
transport of null sets between the strip and the disc. -/

noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Lifting

open ImplicitAtlas.Full.EL MeasureTheory Set
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus (HasSmoothChartInverse)
open scoped Topology ContDiff

/-- Real coordinates of a complex number. -/
def toPlane : ℂ ≃ₗᵢ[ℝ] PlaneCoord := Complex.orthonormalBasisOneI.repr

theorem toPlane_zero (w : ℂ) : toPlane w 0 = w.re := by
  simp [toPlane, Complex.orthonormalBasisOneI_repr_apply]

theorem toPlane_one (w : ℂ) : toPlane w 1 = w.im := by
  simp [toPlane, Complex.orthonormalBasisOneI_repr_apply]

variable (dir : EndDirection) (N : ℝ)

theorem sigma_sq : dir.outwardSign * dir.outwardSign = 1 := by
  cases dir <;> simp [EndDirection.outwardSign]

theorem abs_sigma : |dir.outwardSign| = 1 := by
  cases dir <;> simp [EndDirection.outwardSign]

theorem distance_eq (y : PlaneCoord) :
    (dir.region N).distance y = dir.outwardSign * (y 1 - N) := by
  cases dir <;> simp [EndDirection.region, CylinderRegion.distance, EndDirection.outwardSign]

theorem mem_strip_iff (y : PlaneCoord) :
    y ∈ (dir.region N).strip ↔ 0 < (dir.region N).distance y := by
  cases dir <;> simp [EndDirection.region, CylinderRegion.distance, CylinderRegion.strip, sub_pos]

/-- The complex logarithm of the bubble parameter. -/
def ell (y : PlaneCoord) : ℂ :=
  ⟨-(dir.region N).distance y, -dir.outwardSign * (2 * Real.pi) * y 0⟩

theorem bubbleParam_eq (y : PlaneCoord) :
    bubbleParam dir N y = toPlane (Complex.exp (ell dir N y)) := by
  ext i
  fin_cases i
  · simp [bubbleParam, ell, toPlane_zero, Complex.exp_re]
  · simp [bubbleParam, ell, toPlane_one, Complex.exp_im]

/-- The affine inverse of `ell`. -/
def back (L : ℂ) : PlaneCoord :=
  !₂[-dir.outwardSign * L.im / (2 * Real.pi), N - dir.outwardSign * L.re]

theorem back_zero (L : ℂ) : back dir N L 0 = -dir.outwardSign * L.im / (2 * Real.pi) := rfl

theorem back_one (L : ℂ) : back dir N L 1 = N - dir.outwardSign * L.re := rfl

theorem distance_back (L : ℂ) : (dir.region N).distance (back dir N L) = -L.re := by
  rw [distance_eq, back_one]
  linear_combination (-L.re) * sigma_sq dir

theorem ell_back (L : ℂ) : ell dir N (back dir N L) = L := by
  apply Complex.ext
  · show -(dir.region N).distance (back dir N L) = L.re
    rw [distance_back, neg_neg]
  · show -dir.outwardSign * (2 * Real.pi) * back dir N L 0 = L.im
    rw [back_zero]
    have h2 : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    rw [show -dir.outwardSign * (2 * Real.pi) * (-dir.outwardSign * L.im / (2 * Real.pi)) =
      (dir.outwardSign * dir.outwardSign) * L.im * ((2 * Real.pi) / (2 * Real.pi)) by ring,
      sigma_sq, div_self h2, one_mul, mul_one]

theorem back_ell (y : PlaneCoord) : back dir N (ell dir N y) = y := by
  ext i
  fin_cases i
  · show -dir.outwardSign * (-dir.outwardSign * (2 * Real.pi) * y 0) / (2 * Real.pi) = y 0
    have h2 : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    rw [show -dir.outwardSign * (-dir.outwardSign * (2 * Real.pi) * y 0) / (2 * Real.pi) =
      (dir.outwardSign * dir.outwardSign) * y 0 * ((2 * Real.pi) / (2 * Real.pi)) by ring,
      sigma_sq, div_self h2, one_mul, mul_one]
  · show N - dir.outwardSign * -(dir.region N).distance y = y 1
    rw [distance_eq]
    linear_combination (y 1 - N) * sigma_sq dir

theorem param_shift {y y' : PlaneCoord}
    (h : bubbleParam dir N y = bubbleParam dir N y') :
    ∃ m : ℤ, y = y' + (m : ℝ) • planeDir 0 := by
  rw [bubbleParam_eq, bubbleParam_eq] at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (toPlane.injective h)
  have hback : ∀ (L : ℂ) (n : ℤ), back dir N (L + n * (2 * Real.pi * Complex.I))
      = back dir N L + (-dir.outwardSign * n) • planeDir 0 := by
    intro L n
    have h2 : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hre : (L + n * (2 * Real.pi * Complex.I)).re = L.re := by simp
    have him : (L + n * (2 * Real.pi * Complex.I)).im = L.im + n * (2 * Real.pi) := by simp
    ext i
    fin_cases i
    · show back dir N _ 0 = back dir N L 0 + (-dir.outwardSign * n) * (planeDir 0) 0
      have hp : (planeDir 0 : PlaneCoord) 0 = 1 := by simp [planeDir]
      rw [back_zero, back_zero, him, hp, mul_one]
      field_simp
      ring
    · show back dir N _ 1 = back dir N L 1 + (-dir.outwardSign * n) * (planeDir 0) 1
      have hp : (planeDir 0 : PlaneCoord) 1 = 0 := by simp [planeDir]
      rw [back_one, back_one, hre, hp, mul_zero, add_zero]
  have hs : ∃ m : ℤ, (m : ℝ) = -dir.outwardSign * n := by
    cases dir
    · exact ⟨-n, by simp [EndDirection.outwardSign]⟩
    · exact ⟨n, by simp [EndDirection.outwardSign]⟩
  obtain ⟨m, hm⟩ := hs
  refine ⟨m, ?_⟩
  have := congrArg (back dir N) hn
  rw [back_ell, hback, back_ell] at this
  rw [hm]
  exact this

theorem contDiff_bubbleParam (r : ℕ) : ContDiff ℝ r (bubbleParam dir N) := by
  have h0 : ContDiff ℝ r fun y : PlaneCoord => y 0 := contDiff_euclidean.1 contDiff_id 0
  have h1 : ContDiff ℝ r fun y : PlaneCoord => y 1 := contDiff_euclidean.1 contDiff_id 1
  have hd : ContDiff ℝ r fun y => (dir.region N).distance y := by
    simp_rw [distance_eq]
    exact contDiff_const.mul (h1.sub contDiff_const)
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · show ContDiff ℝ r fun y : PlaneCoord => Real.exp (-(dir.region N).distance y) *
      Real.cos (-dir.outwardSign * (2 * Real.pi) * y 0)
    exact hd.neg.exp.mul (contDiff_const.mul h0).cos
  · show ContDiff ℝ r fun y : PlaneCoord => Real.exp (-(dir.region N).distance y) *
      Real.sin (-dir.outwardSign * (2 * Real.pi) * y 0)
    exact hd.neg.exp.mul (contDiff_const.mul h0).sin

theorem contDiff_back (r : ℕ) : ContDiff ℝ r (back dir N) := by
  refine contDiff_euclidean.2 fun i => ?_
  have hre : ContDiff ℝ r fun L : ℂ => L.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ r fun L : ℂ => L.im := Complex.imCLM.contDiff
  fin_cases i
  · show ContDiff ℝ r fun L : ℂ => -dir.outwardSign * L.im / (2 * Real.pi)
    exact (contDiff_const.mul him).div_const _
  · show ContDiff ℝ r fun L : ℂ => N - dir.outwardSign * L.re
    exact contDiff_const.sub (contDiff_const.mul hre)

/-- A smooth local inverse of the bubble parameter. -/
structure Branch (dir : EndDirection) (N : ℝ) where
  dom : Set PlaneCoord
  map : PlaneCoord → PlaneCoord
  isOpen_dom : IsOpen dom
  ne_zero : ∀ z ∈ dom, z ≠ 0
  smooth : ∀ r : ℕ, ContDiffOn ℝ r map dom
  right_inv : ∀ z ∈ dom, bubbleParam dir N (map z) = z
  distance : ∀ z ∈ dom, (dir.region N).distance (map z) = -Real.log ‖z‖
  bound : ∀ z ∈ dom, |map z 0| ≤ 1

theorem norm_toPlane_symm (z : PlaneCoord) : Complex.abs (toPlane.symm z) = ‖z‖ := by
  rw [← Complex.norm_eq_abs, toPlane.symm.norm_map]

theorem contDiffAt_log_plane {z : PlaneCoord} {f : ℂ → ℂ} (hf : ∀ n : ℕ, ContDiff ℝ n f)
    (hz : f (toPlane.symm z) ∈ Complex.slitPlane) (r : ℕ) :
    ContDiffAt ℝ r (fun x => Complex.log (f (toPlane.symm x))) z := by
  have h1 : ContDiffAt ℝ r Complex.log (f (toPlane.symm z)) :=
    (Complex.contDiffAt_log hz).restrict_scalars ℝ
  exact h1.comp z (((hf r).comp toPlane.symm.toContinuousLinearEquiv.contDiff).contDiffAt)

/-- The principal branch, away from the negative real axis. -/
def branchPos : Branch dir N where
  dom := {z | toPlane.symm z ∈ Complex.slitPlane}
  map z := back dir N (Complex.log (toPlane.symm z))
  isOpen_dom := Complex.isOpen_slitPlane.preimage toPlane.symm.continuous
  ne_zero z hz h := by
    refine Complex.slitPlane_ne_zero hz ?_
    rw [h]
    exact map_zero _
  smooth r z hz := ((contDiff_back dir N r).contDiffAt.comp z
    (contDiffAt_log_plane (f := id) (fun _ => contDiff_id) hz r)).contDiffWithinAt
  right_inv z hz := by
    rw [bubbleParam_eq, ell_back, Complex.exp_log (Complex.slitPlane_ne_zero hz),
      LinearIsometryEquiv.apply_symm_apply]
  distance z _ := by
    rw [distance_back, Complex.log_re, norm_toPlane_symm]
  bound z _ := by
    show |back dir N (Complex.log (toPlane.symm z)) 0| ≤ 1
    rw [back_zero, Complex.log_im, abs_div, abs_mul, abs_neg, abs_sigma, one_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), div_le_one (by positivity)]
    exact (Complex.abs_arg_le_pi _).trans (by linarith [Real.pi_pos])

/-- The branch away from the positive real axis. -/
def branchNeg : Branch dir N where
  dom := {z | -toPlane.symm z ∈ Complex.slitPlane}
  map z := back dir N (Complex.log (-toPlane.symm z) + Real.pi * Complex.I)
  isOpen_dom := Complex.isOpen_slitPlane.preimage toPlane.symm.continuous.neg
  ne_zero z hz h := by
    refine Complex.slitPlane_ne_zero hz ?_
    rw [h, map_zero, neg_zero]
  smooth r z hz := ((contDiff_back dir N r).contDiffAt.comp z
    ((contDiffAt_log_plane (f := Neg.neg) (fun _ => contDiff_neg) hz r).add
      contDiffAt_const)).contDiffWithinAt
  right_inv z hz := by
    rw [bubbleParam_eq, ell_back, Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero hz),
      Complex.exp_pi_mul_I, mul_neg_one, neg_neg, LinearIsometryEquiv.apply_symm_apply]
  distance z _ := by
    have h : (Complex.log (-toPlane.symm z) + Real.pi * Complex.I).re = Real.log ‖z‖ := by
      rw [Complex.add_re, Complex.log_re, map_neg_eq_map, norm_toPlane_symm]
      simp
    rw [distance_back, h]
  bound z _ := by
    have h : (Complex.log (-toPlane.symm z) + Real.pi * Complex.I).im =
        Complex.arg (-toPlane.symm z) + Real.pi := by
      rw [Complex.add_im, Complex.log_im]
      simp
    show |back dir N (Complex.log (-toPlane.symm z) + Real.pi * Complex.I) 0| ≤ 1
    rw [back_zero, h, abs_div, abs_mul, abs_neg, abs_sigma, one_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), div_le_one (by positivity)]
    have h1 := Complex.neg_pi_lt_arg (-toPlane.symm z)
    have h2 := Complex.arg_le_pi (-toPlane.symm z)
    rw [abs_of_pos (by linarith)]
    linarith

def branch (i : Fin 2) : Branch dir N := if i = 0 then branchPos dir N else branchNeg dir N

theorem exists_branch {z : PlaneCoord} (hz : z ≠ 0) : ∃ i, z ∈ (branch dir N i).dom := by
  have hw : toPlane.symm z ≠ 0 := fun h => hz (by
    have := congrArg toPlane h
    simpa using this)
  by_cases h : toPlane.symm z ∈ Complex.slitPlane
  · exact ⟨0, h⟩
  · refine ⟨1, ?_⟩
    show -toPlane.symm z ∈ Complex.slitPlane
    rw [Complex.mem_slitPlane_iff] at h ⊢
    push_neg at h
    refine Or.inl ?_
    rw [Complex.neg_re, neg_pos]
    refine lt_of_le_of_ne h.1 fun h0 => hw ?_
    exact Complex.ext h0 h.2

namespace Branch

variable {dir N} (b : Branch dir N)

theorem mapsTo_strip {z : PlaneCoord} (hz : z ∈ b.dom) (h1 : z ∈ bubbleDisc) :
    b.map z ∈ (dir.region N).strip := by
  rw [mem_strip_iff, b.distance z hz]
  have h2 : ‖z‖ < 1 := mem_ball_zero_iff.1 h1
  have hpos : 0 < ‖z‖ := norm_pos_iff.2 (b.ne_zero z hz)
  linarith [Real.log_neg hpos h2]

theorem shift {y : PlaneCoord} (hy : bubbleParam dir N y ∈ b.dom) :
    ∃ m : ℤ, b.map (bubbleParam dir N y) = y + (m : ℝ) • planeDir 0 :=
  param_shift dir N (b.right_inv _ hy)

theorem hasInverse {S : Set PlaneCoord} (hS : IsOpen S) (hSd : S ⊆ b.dom) :
    HasSmoothChartInverse S b.map := by
  refine ⟨?_, bubbleParam dir N, fun r => (contDiff_bubbleParam dir N r).contDiffOn,
    fun z hz => b.right_inv z (hSd hz)⟩
  set T := bubbleParam dir N ⁻¹' S with hT
  have hPc : Continuous (bubbleParam dir N) := (contDiff_bubbleParam dir N 0).continuous
  have hTo : IsOpen T := hS.preimage hPc
  set g : PlaneCoord → ℝ := fun y => b.map (bubbleParam dir N y) 0 - y 0 with hg
  have h0 : Continuous fun y : PlaneCoord => y 0 := continuous_apply 0
  have hgc : ContinuousOn g T := by
    have h1 : ContinuousOn (fun y => b.map (bubbleParam dir N y)) T :=
      ((b.smooth 0).continuousOn.comp hPc.continuousOn fun y hy => hSd hy)
    exact (h0.comp_continuousOn h1).sub h0.continuousOn
  have hval : ∀ (y : PlaneCoord) (m : ℤ),
      b.map (bubbleParam dir N y) = y + (m : ℝ) • planeDir 0 → g y = m := by
    intro y m hm
    have hp : (planeDir 0 : PlaneCoord) 0 = 1 := by simp [planeDir]
    simp only [hg, hm, PiLp.add_apply, PiLp.smul_apply, hp, smul_eq_mul, mul_one]
    ring
  have e : b.map '' S = T ∩ g ⁻¹' Ioo (-(1 / 2)) (1 / 2) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      have h := b.right_inv z (hSd hz)
      refine ⟨by rw [hT, mem_preimage, h]; exact hz, ?_⟩
      simp only [hg, mem_preimage, h, sub_self, mem_Ioo]
      norm_num
    · rintro ⟨hyT, hyg⟩
      obtain ⟨m, hm⟩ := b.shift (hSd hyT)
      rw [mem_preimage, hval y m hm, mem_Ioo] at hyg
      have h1 : -1 < m := by exact_mod_cast (by linarith : (-1 : ℝ) < m)
      have h2 : m < 1 := by exact_mod_cast (by linarith : (m : ℝ) < 1)
      have hm0 : m = 0 := by omega
      refine ⟨_, hyT, ?_⟩
      rw [hm, hm0, Int.cast_zero, zero_smul, add_zero]
  rw [e]
  exact hgc.isOpen_inter_preimage hTo isOpen_Ioo

end Branch

/-- A null set of the disc has a null preimage on the strip. -/
theorem ae_strip_of_ae_disc {p : PlaneCoord → Prop}
    (h : ∀ᵐ z ∂volume.restrict bubbleDisc, p z) :
    ∀ᵐ y ∂volume.restrict (dir.region N).strip, p (bubbleParam dir N y) := by
  have hd : MeasurableSet bubbleDisc := Metric.isOpen_ball.measurableSet
  rw [ae_restrict_iff' hd, ae_iff] at h
  rw [ae_restrict_iff' (dir.region N).isOpen_strip.measurableSet, ae_iff]
  set B := {z : PlaneCoord | ¬ (z ∈ bubbleDisc → p z)} with hB
  have hsub : {y | ¬ (y ∈ (dir.region N).strip → p (bubbleParam dir N y))} ⊆
      ⋃ m : ℤ, ⋃ i : Fin 2,
        (fun x => x + (m : ℝ) • planeDir 0) ''
          ((branch dir N i).map '' (B ∩ (branch dir N i).dom)) := by
    intro y hy
    rw [mem_setOf_eq, Classical.not_imp] at hy
    obtain ⟨hys, hpy⟩ := hy
    have hm := ImplicitAtlas.Full.EL.bubbleParam_mem dir N y hys
    obtain ⟨i, hi⟩ := exists_branch dir N hm.2
    obtain ⟨m, hmm⟩ := (branch dir N i).shift hi
    refine mem_iUnion.2 ⟨-m, mem_iUnion.2 ⟨i, (branch dir N i).map (bubbleParam dir N y),
      ⟨bubbleParam dir N y, ⟨fun h' => hpy (h' hm.1), hi⟩, rfl⟩, ?_⟩⟩
    simp only [hmm, Int.cast_neg, neg_smul, add_neg_cancel_right]
  refine measure_mono_null hsub (measure_iUnion_null fun m => measure_iUnion_null fun i => ?_)
  have h0 : volume ((branch dir N i).map '' (B ∩ (branch dir N i).dom)) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      ((((branch dir N i).smooth 1).differentiableOn (by norm_num)).mono inter_subset_right)
      (measure_mono_null inter_subset_left h)
  rw [image_add_right, measure_preimage_add_right]
  exact h0

/-- A property of the parameter values a.e. on the strip holds a.e. on the disc. -/
theorem ae_disc_of_ae_strip {q : PlaneCoord → Prop}
    (h : ∀ᵐ y ∂volume.restrict (dir.region N).strip, q (bubbleParam dir N y)) :
    ∀ᵐ z ∂volume.restrict bubbleDisc, q z := by
  have hd : MeasurableSet bubbleDisc := Metric.isOpen_ball.measurableSet
  rw [ae_restrict_iff' (dir.region N).isOpen_strip.measurableSet, ae_iff] at h
  rw [ae_restrict_iff' hd, ae_iff]
  set B := {y : PlaneCoord | ¬ (y ∈ (dir.region N).strip → q (bubbleParam dir N y))} with hB
  have hsub : {z : PlaneCoord | ¬ (z ∈ bubbleDisc → q z)} ⊆ bubbleParam dir N '' B ∪ {0} := by
    intro z hz
    rw [mem_setOf_eq, Classical.not_imp] at hz
    obtain ⟨hzd, hqz⟩ := hz
    by_cases h0 : z = 0
    · exact Or.inr h0
    obtain ⟨i, hi⟩ := exists_branch dir N h0
    refine Or.inl ⟨(branch dir N i).map z, ?_, (branch dir N i).right_inv z hi⟩
    intro h'
    have := h' ((branch dir N i).mapsTo_strip hi hzd)
    rw [(branch dir N i).right_inv z hi] at this
    exact hqz this
  refine measure_mono_null hsub (measure_union_null ?_ (measure_singleton _))
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    ((contDiff_bubbleParam dir N 1).differentiable (by norm_num)).differentiableOn h

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Lifting
