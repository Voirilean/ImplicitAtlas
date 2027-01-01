import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.Bundles
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Pointwise.EndInvert

/-!
# Cylindrical Bubble Ends on `g.D.Riem p`

Constructs `modelEndGeom : NodeEnd g p → WeightedEndGeom (G.UnitFrame (I := I)) (modelChartSystem hg hp)`
and verifies `ValidCollarGluing`, pairwise disjointness of `filledDiscSurf`, coordinate and frame
compatibility on the collars, core regularity, end strip regularity, and excised disc coverage.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Pointwise
open Set Metric Topology Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

/-! ### Target frame matrix at a node end -/

/-- Almost-complex structure at `g.node j` expressed in the `g.nodeFrame j` basis. -/
def endJ {I : Context} (g : G I) (j : Fin g.D.N) :
    Matrix (G.UnitFrame (I := I)) (G.UnitFrame (I := I)) ℝ :=
  LinearMap.toMatrix'
    ((g.nodeFrame j).toLinearMap.comp
      ((I.J.ac.endo (g.node j)).toLinearMap.comp (g.nodeFrame j).symm.toLinearMap))

lemma endJ_sq {I : Context} (g : G I) (j : Fin g.D.N) :
    endJ g j * endJ g j = -1 := by
  unfold endJ
  rw [← LinearMap.toMatrix'_comp]
  have hcomp :
      ((g.nodeFrame j).toLinearMap.comp
        ((I.J.ac.endo (g.node j)).toLinearMap.comp (g.nodeFrame j).symm.toLinearMap)).comp
      ((g.nodeFrame j).toLinearMap.comp
        ((I.J.ac.endo (g.node j)).toLinearMap.comp (g.nodeFrame j).symm.toLinearMap)) =
      -LinearMap.id := by
    apply LinearMap.ext
    intro v
    change (g.nodeFrame j)
      (I.J.ac.endo (g.node j)
        ((g.nodeFrame j).symm
          ((g.nodeFrame j)
            (I.J.ac.endo (g.node j) ((g.nodeFrame j).symm v))))) = -v
    rw [LinearEquiv.symm_apply_apply, I.J.ac.sq, map_neg, LinearEquiv.apply_symm_apply]
  rw [hcomp, map_neg, LinearMap.toMatrix'_id]

/-- Target frame change matrix from cylindrical coordinates `y` to the node disc chart at `j`. -/
def nodeTgtFrame {I : Context} (g : G I) (j : Fin g.D.N) (y : PlaneCoord) :
    Matrix (G.UnitFrame (I := I)) (G.UnitFrame (I := I)) ℝ :=
  Real.exp (y 1) •
    ((-Real.cos (2 * Real.pi * y 0)) • (1 : Matrix (G.UnitFrame (I := I)) (G.UnitFrame (I := I)) ℝ) +
      Real.sin (2 * Real.pi * y 0) • endJ g j)

/-- Explicit inverse of `nodeTgtFrame g j y`. -/
def nodeTgtFrameInv {I : Context} (g : G I) (j : Fin g.D.N) (y : PlaneCoord) :
    Matrix (G.UnitFrame (I := I)) (G.UnitFrame (I := I)) ℝ :=
  Real.exp (-y 1) •
    ((-Real.cos (2 * Real.pi * y 0)) • (1 : Matrix (G.UnitFrame (I := I)) (G.UnitFrame (I := I)) ℝ) -
      Real.sin (2 * Real.pi * y 0) • endJ g j)

lemma nodeTgtFrame_mul_inv {I : Context} (g : G I) (j : Fin g.D.N) (y : PlaneCoord) :
    nodeTgtFrame g j y * nodeTgtFrameInv g j y = 1 := by
  unfold nodeTgtFrame nodeTgtFrameInv
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
    one_smul]
  rw [add_mul, mul_sub, mul_sub]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_one, one_mul, endJ_sq, smul_neg]
  have htrig :
      (-Real.cos (2 * Real.pi * y 0) * -Real.cos (2 * Real.pi * y 0)) •
          (1 : Matrix (G.UnitFrame (I := I)) (G.UnitFrame (I := I)) ℝ) +
        (Real.sin (2 * Real.pi * y 0) * Real.sin (2 * Real.pi * y 0)) • 1 = 1 := by
    rw [← add_smul]
    have hcs : -Real.cos (2 * Real.pi * y 0) * -Real.cos (2 * Real.pi * y 0) +
        Real.sin (2 * Real.pi * y 0) * Real.sin (2 * Real.pi * y 0) = 1 := by
      nlinarith [Real.cos_sq_add_sin_sq (2 * Real.pi * y 0)]
    rw [hcs, one_smul]
  have hcross :
      (-Real.cos (2 * Real.pi * y 0) * Real.sin (2 * Real.pi * y 0)) • endJ g j =
        (Real.sin (2 * Real.pi * y 0) * -Real.cos (2 * Real.pi * y 0)) • endJ g j := by
    rw [mul_comm]
  rw [hcross]
  abel_nf
  simp only [neg_smul, one_smul]
  exact htrig

lemma nodeTgtFrame_inv_mul {I : Context} (g : G I) (j : Fin g.D.N) (y : PlaneCoord) :
    nodeTgtFrameInv g j y * nodeTgtFrame g j y = 1 := by
  unfold nodeTgtFrame nodeTgtFrameInv
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
    one_smul]
  rw [sub_mul, mul_add, mul_add]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_one, one_mul, endJ_sq, smul_neg]
  have htrig :
      (-Real.cos (2 * Real.pi * y 0) * -Real.cos (2 * Real.pi * y 0)) •
          (1 : Matrix (G.UnitFrame (I := I)) (G.UnitFrame (I := I)) ℝ) +
        (Real.sin (2 * Real.pi * y 0) * Real.sin (2 * Real.pi * y 0)) • 1 = 1 := by
    rw [← add_smul]
    have hcs : -Real.cos (2 * Real.pi * y 0) * -Real.cos (2 * Real.pi * y 0) +
        Real.sin (2 * Real.pi * y 0) * Real.sin (2 * Real.pi * y 0) = 1 := by
      nlinarith [Real.cos_sq_add_sin_sq (2 * Real.pi * y 0)]
    rw [hcs, one_smul]
  have hcross :
      (-Real.cos (2 * Real.pi * y 0) * Real.sin (2 * Real.pi * y 0)) • endJ g j =
        (Real.sin (2 * Real.pi * y 0) * -Real.cos (2 * Real.pi * y 0)) • endJ g j := by
    rw [mul_comm]
  rw [hcross]
  abel_nf
  simp only [neg_smul, one_smul]
  exact htrig

lemma nodeTgtFrame_isUnit {I : Context} (g : G I) (j : Fin g.D.N) (y : PlaneCoord) :
    IsUnit (nodeTgtFrame g j y) :=
  isUnit_iff_exists.mpr ⟨nodeTgtFrameInv g j y, nodeTgtFrame_mul_inv g j y, nodeTgtFrame_inv_mul g j y⟩

lemma nodeTgtFrame_periodic {I : Context} (g : G I) (j : Fin g.D.N) (y : PlaneCoord) :
    nodeTgtFrame g j (y + planeDir 0) = nodeTgtFrame g j y := by
  unfold nodeTgtFrame
  have h0 : (y + planeDir 0) 0 = y 0 + 1 := by simp [planeDir, EuclideanSpace.single_apply]
  have h1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir, EuclideanSpace.single_apply]
  rw [h0, h1, mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]

lemma nodeTgtFrame_contDiff {I : Context} (g : G I) (j : Fin g.D.N) :
    ContDiff ℝ ∞ (fun y : PlaneCoord => fun r c => nodeTgtFrame g j y r c) := by
  rw [contDiff_pi]
  intro r
  rw [contDiff_pi]
  intro c
  have h0 : ContDiff ℝ ∞ (fun y : PlaneCoord => y 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ ∞ (fun y : PlaneCoord => y 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff
  have hexp : ContDiff ℝ ∞ (fun y : PlaneCoord => Real.exp (y 1)) := Real.contDiff_exp.comp h1
  have hcos : ContDiff ℝ ∞ (fun y : PlaneCoord => Real.cos (2 * Real.pi * y 0)) :=
    Real.contDiff_cos.comp (contDiff_const.mul h0)
  have hsin : ContDiff ℝ ∞ (fun y : PlaneCoord => Real.sin (2 * Real.pi * y 0)) :=
    Real.contDiff_sin.comp (contDiff_const.mul h0)
  have hfun : (fun y : PlaneCoord => nodeTgtFrame g j y r c) =
      fun y => Real.exp (y 1) *
        ((-Real.cos (2 * Real.pi * y 0)) * (1 : Matrix (G.UnitFrame (I := I)) (G.UnitFrame (I := I)) ℝ) r c +
          Real.sin (2 * Real.pi * y 0) * endJ g j r c) := by
    funext y
    simp [nodeTgtFrame, Matrix.smul_apply, Matrix.add_apply]
  rw [hfun]
  exact hexp.mul ((hcos.neg.mul contDiff_const).add (hsin.mul contDiff_const))

/-! ### Analytic properties of `endToDisc` -/

/-- The `ℝ`-linear map `y ↦ -(y 1) - (2π y 0) i` so that `planeToC (endToDisc y) = exp (endExpArg y)`. -/
def endExpArg : PlaneCoord →L[ℝ] ℂ :=
  -(Complex.ofRealCLM.comp (EuclideanSpace.proj (1 : Fin 2))) -
    ((2 * Real.pi : ℝ) •
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) Complex.I).restrictScalars ℝ).comp
        (Complex.ofRealCLM.comp (EuclideanSpace.proj (0 : Fin 2))))

lemma endExpArg_apply (y : PlaneCoord) :
    endExpArg y = -(y 1 : ℂ) - (2 * Real.pi * y 0 : ℂ) * Complex.I := by
  simp [endExpArg, Complex.real_smul]
  ring

lemma endExpArg_re (y : PlaneCoord) : (endExpArg y).re = -y 1 := by
  rw [endExpArg_apply]; simp

lemma endExpArg_im (y : PlaneCoord) : (endExpArg y).im = -(2 * Real.pi * y 0) := by
  rw [endExpArg_apply]; simp

lemma endExpArg_bijective : Function.Bijective endExpArg := by
  refine Function.bijective_iff_has_inverse.mpr ⟨fun z : ℂ => !₂[-z.im / (2 * Real.pi), -z.re], ?_, ?_⟩
  · intro y
    ext i
    fin_cases i
    · simp only [endExpArg_im, neg_neg, Matrix.cons_val_zero]
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      field_simp [h2pi]
    · simp [endExpArg_re]
  · intro z
    apply Complex.ext
    · simp [endExpArg_re]
    · simp only [endExpArg_im, Matrix.cons_val_zero]
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      field_simp [h2pi]

lemma planeToC_endToDisc_eq_exp (y : PlaneCoord) :
    planeToC (endToDisc y) = Complex.exp (endExpArg y) := by
  apply Complex.ext
  · change Real.exp (-y 1) * Real.cos (2 * Real.pi * y 0) = (Complex.exp (endExpArg y)).re
    rw [Complex.exp_re, endExpArg_re, endExpArg_im, Real.cos_neg]
  · change -(Real.exp (-y 1) * Real.sin (2 * Real.pi * y 0)) = (Complex.exp (endExpArg y)).im
    rw [Complex.exp_im, endExpArg_re, endExpArg_im, Real.sin_neg, mul_neg]

lemma norm_endToDisc (y : PlaneCoord) : ‖endToDisc y‖ = Real.exp (-y 1) := by
  rw [← norm_planeToC, planeToC_endToDisc_eq_exp, Complex.norm_eq_abs, Complex.abs_exp, endExpArg_re]

lemma endToDisc_contDiff : ContDiff ℝ ∞ endToDisc := by
  have h : endToDisc = fun y => planeToC.symm (Complex.exp (endExpArg y)) := by
    funext y
    rw [← planeToC_endToDisc_eq_exp, planeToC.symm_apply_apply]
  rw [h]
  exact planeToC.symm.contDiff.comp (Complex.contDiff_exp.comp endExpArg.contDiff)

lemma hasFDerivAt_endToDisc (y : PlaneCoord) :
    HasFDerivAt endToDisc
      (planeToC.symm.toContinuousLinearMap.comp
        (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (Complex.exp (endExpArg y))).restrictScalars ℝ).comp
          endExpArg)) y := by
  have h1 : HasFDerivAt (fun w => Complex.exp (endExpArg w))
      (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (Complex.exp (endExpArg y))).restrictScalars ℝ).comp
        endExpArg) y :=
    ((Complex.hasDerivAt_exp (endExpArg y)).hasFDerivAt.restrictScalars ℝ).comp y
      endExpArg.hasFDerivAt
  have h2 := planeToC.symm.toContinuousLinearMap.hasFDerivAt.comp y h1
  exact h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => by
    simp only [Function.comp_apply, ContinuousLinearEquiv.coe_coe, ← planeToC_endToDisc_eq_exp,
      planeToC.symm_apply_apply])

lemma fderiv_endToDisc_bijective (y : PlaneCoord) :
    Function.Bijective (fderiv ℝ endToDisc y) := by
  rw [(hasFDerivAt_endToDisc y).fderiv]
  simp only [ContinuousLinearMap.coe_comp', ContinuousLinearEquiv.coe_coe]
  refine planeToC.symm.bijective.comp (Function.Bijective.comp ?_ endExpArg_bijective)
  have hexp_ne : Complex.exp (endExpArg y) ≠ 0 := Complex.exp_ne_zero _
  refine Function.bijective_iff_has_inverse.mpr ⟨fun z : ℂ => (Complex.exp (endExpArg y))⁻¹ * z, ?_, ?_⟩
  · intro z
    change (Complex.exp (endExpArg y))⁻¹ * (z * Complex.exp (endExpArg y)) = z
    rw [mul_comm z, ← mul_assoc, inv_mul_cancel₀ hexp_ne, one_mul]
  · intro z
    change ((Complex.exp (endExpArg y))⁻¹ * z) * Complex.exp (endExpArg y) = z
    rw [mul_comm ((Complex.exp (endExpArg y))⁻¹), mul_assoc, inv_mul_cancel₀ hexp_ne, mul_one]

lemma fderiv_endToDisc_planeDir_one (y : PlaneCoord) :
    fderiv ℝ endToDisc y (planeDir 1) = -endToDisc y := by
  rw [(hasFDerivAt_endToDisc y).fderiv]
  simp only [ContinuousLinearMap.comp_apply]
  apply planeToC.injective
  rw [ContinuousLinearEquiv.coe_coe, planeToC.apply_symm_apply, map_neg, planeToC_endToDisc_eq_exp]
  change endExpArg (planeDir 1) * Complex.exp (endExpArg y) = -Complex.exp (endExpArg y)
  have h1 : endExpArg (planeDir 1) = -1 := by
    rw [endExpArg_apply]
    simp [planeDir, EuclideanSpace.single_apply]
  rw [h1, neg_one_mul]

lemma endToDisc_eq_iff (y₁ y₂ : PlaneCoord) :
    endToDisc y₁ = endToDisc y₂ ↔ ∃ m : ℤ, y₁ = y₂ + (m : ℝ) • planeDir 0 := by
  constructor
  · intro h
    have hc : Complex.exp (endExpArg y₁) = Complex.exp (endExpArg y₂) := by
      rw [← planeToC_endToDisc_eq_exp, ← planeToC_endToDisc_eq_exp, h]
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hc
    refine ⟨-k, ?_⟩
    ext i
    fin_cases i
    · have him := congrArg Complex.im hk
      simp [endExpArg_im] at him
      have h0 : y₁ 0 = y₂ 0 + ((-k : ℤ) : ℝ) := by
        push_cast
        nlinarith [Real.pi_pos]
      simpa [planeDir, EuclideanSpace.single_apply] using h0
    · have hre := congrArg Complex.re hk
      simp [endExpArg_re] at hre
      have h1 : y₁ 1 = y₂ 1 := by linarith
      simpa [planeDir, EuclideanSpace.single_apply] using h1
  · rintro ⟨m, rfl⟩
    apply planeToC.injective
    rw [planeToC_endToDisc_eq_exp, planeToC_endToDisc_eq_exp]
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨-m, ?_⟩
    apply Complex.ext
    · simp [endExpArg_re, planeDir, EuclideanSpace.single_apply]
    · simp [endExpArg_im, planeDir, EuclideanSpace.single_apply]

/-! ### Cylindrical end geometric data -/

/-- The geometric cylindrical end data at a node end `e : NodeEnd g p`. -/
def modelEndGeom {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (e : NodeEnd g p) :
    WeightedEndGeom (G.UnitFrame (I := I)) (modelChartSystem hg hp) where
  direction := .positive
  start := 1
  chartIdx := .inr (.inl e)
  collar := (EndDirection.positive.region 1).collarStrip 1
  isOpen_collar := (EndDirection.positive.region 1).isOpen_collarStrip 1
  collar_sub := CylinderRegion.collarStrip_subset_strip .positive 1 1
  excised := Metric.closedBall (0 : PlaneCoord) (Real.exp (-2))
  isCompact_excised := isCompact_closedBall (0 : PlaneCoord) (Real.exp (-2))
  excised_sub := by
    intro z hz
    simp only [Metric.mem_closedBall, dist_zero_right] at hz
    change z ∈ disk 1
    simp only [disk, Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt hz (Real.exp_lt_one_iff.mpr (by norm_num))
  change := endToDisc
  change_mem := by
    intro y hy
    have hy1 : 1 < y 1 := by
      simpa [EndDirection.region, CylinderRegion.collarStrip, CylinderRegion.distance, sub_pos] using hy.1
    change endToDisc y ∈ disk 1
    simp only [disk, Metric.mem_ball, dist_zero_right, norm_endToDisc]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  contDiffOn_change :=
    endToDisc_contDiff.contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top)
  srcFrame := fun _ => 1
  tgtFrame := nodeTgtFrame g e.1.1
  contDiffOn_srcFrame := contDiffOn_const
  contDiffOn_tgtFrame :=
    (nodeTgtFrame_contDiff g e.1.1).contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top)
  isUnit_srcFrame := fun _ _ => isUnit_one
  isUnit_tgtFrame := fun y _ => nodeTgtFrame_isUnit g e.1.1 y

lemma modelEndGeom_validCollarGluing {I : Context} {g : G I} (hg : g.Good) {p : g.D.P}
    (hp : p ∈ g.D.Ω) (e : NodeEnd g p) :
    ((modelEndGeom hg hp e).toCylindricalEnd (dummyOp _) (dummyLimit _) (dummySpectral _)).ValidCollarGluing := by
  refine ⟨1, 1 / 2, zero_lt_one, by norm_num, by norm_num, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    have hy1 : 1 / 2 < y 1 := by
      have h := hy.1
      simp only [WeightedEndGeom.toCylindricalEnd, CylindricalEnd.region, modelEndGeom,
        EndDirection.region, CylinderRegion.distance] at h
      linarith
    change endToDisc y ∈ disk 1
    simp only [disk, Metric.mem_ball, dist_zero_right, norm_endToDisc]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  · intro m
    exact endToDisc_contDiff.contDiffOn.of_le (by exact_mod_cast le_top)
  · intro y _
    exact fderiv_endToDisc_bijective y
  · intro y₁ _ y₂ _
    exact endToDisc_eq_iff y₁ y₂
  · intro m
    exact (contDiffOn_const (c := fun r c => (1 : Matrix (G.UnitFrame (I := I)) (G.UnitFrame (I := I)) ℝ) r c))
  · intro m
    exact (nodeTgtFrame_contDiff g e.1.1).contDiffOn.of_le (by exact_mod_cast le_top)
  · intro _ _
    exact isUnit_one
  · intro y _
    exact nodeTgtFrame_isUnit g e.1.1 y
  · intro _ _
    rfl
  · intro y _
    exact nodeTgtFrame_periodic g e.1.1 y
  · intro y _
    change endToDisc y ∈ Metric.closedBall (0 : PlaneCoord) (Real.exp (-2)) ↔
      1 ≤ y 1 - 1
    simp only [Metric.mem_closedBall, dist_zero_right, norm_endToDisc, Real.exp_le_exp]
    constructor <;> intro h <;> linarith
  · intro z hz
    have hcl : z ∈ Metric.closedBall (0 : PlaneCoord) (Real.exp (-2)) := by
      rw [← (isCompact_closedBall (0 : PlaneCoord) (Real.exp (-2))).isClosed.closure_eq]
      exact hz.1
    have hnotball : z ∉ Metric.ball (0 : PlaneCoord) (Real.exp (-2)) := fun hb =>
      hz.2 (interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball hb)
    simp only [Metric.mem_closedBall, dist_zero_right] at hcl
    simp only [Metric.mem_ball, dist_zero_right, not_lt] at hnotball
    have hnorm : ‖z‖ = Real.exp (-2) := le_antisymm hcl hnotball
    have hw_ne : planeToC z ≠ 0 := by
      intro h0
      have : ‖z‖ = 0 := by rw [← norm_planeToC, h0, norm_zero]
      linarith [Real.exp_pos (-2 : ℝ)]
    obtain ⟨y, _, _, hy1, hdisc⟩ := exists_endToDisc_eq hw_ne
    refine ⟨y, ?_, ?_⟩
    · change y 1 - 1 = 1
      rw [hy1, norm_planeToC, hnorm, Real.log_exp]
      ring
    · apply planeToC.injective
      exact hdisc

lemma modelEndGeom_ends_disjoint {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) :
    Pairwise fun e₁ e₂ : NodeEnd g p =>
      Disjoint
        ((modelEndGeom hg hp e₁).toCylindricalEnd (dummyOp _) (dummyLimit _) (dummySpectral _)).filledDiscSurf
        ((modelEndGeom hg hp e₂).toCylindricalEnd (dummyOp _) (dummyLimit _) (dummySpectral _)).filledDiscSurf := by
  intro e₁ e₂ hne
  have hsub : ∀ e : NodeEnd g p,
      ((modelEndGeom hg hp e).toCylindricalEnd (dummyOp _) (dummyLimit _) (dummySpectral _)).filledDiscSurf ⊆
        (nodeDiscChart hg hp e).source := by
    intro e x hx
    rcases hx with ⟨z, hz, rfl⟩
    refine ⟨z, ?_, rfl⟩
    rcases hz with hz | ⟨y, hy, rfl⟩
    · exact (modelEndGeom hg hp e).excised_sub hz
    · exact (modelEndGeom hg hp e).change_mem y hy
  refine Set.disjoint_left.mpr fun x hx₁ hx₂ => ?_
  obtain ⟨z₁, hz₁, rfl⟩ := hsub e₁ hx₁
  obtain ⟨z₂, hz₂, hxeq⟩ := hsub e₂ hx₂
  have hnode := hg.2.2.1.2 p hp
  have hw_ann : ∀ (e : NodeEnd g p) (z : PlaneCoord), z ∈ disk 1 →
      (if e.1.2 then (planeToC z, (0 : ℂ)) else ((0 : ℂ), planeToC z)) ∈ ann (p.1 e.1.1) 2 := by
    intro e z hz
    have hz2 : ‖planeToC z‖ < 2 := by
      rw [norm_planeToC]; linarith [show ‖z‖ < 1 by simpa [disk, Metric.mem_ball] using hz]
    rw [e.2]; cases e.1.2 <;> simp [ann, ← Complex.norm_eq_abs, hz2]
  by_cases hj : e₁.1.1 = e₂.1.1
  · have hb_ne : e₁.1.2 ≠ e₂.1.2 := fun hb =>
      hne (Subtype.ext (Prod.ext hj hb))
    have hxy := (hnode.2.2 e₁.1.1).2.2.1
    have h1 : g.c.xy e₁.1.1 ((g.D.norm p).ν (nodeDiscMap hg hp e₁ z₁)).val =
        (if e₁.1.2 then (planeToC z₁, 0) else (0, planeToC z₁)) := by
      rw [nodeDiscMap_nu hg hp e₁ hz₁]; exact hxy _ (hw_ann e₁ z₁ hz₁)
    have h2 : g.c.xy e₁.1.1 ((g.D.norm p).ν (nodeDiscMap hg hp e₂ z₂)).val =
        (if e₂.1.2 then (planeToC z₂, 0) else (0, planeToC z₂)) := by
      rw [nodeDiscMap_nu hg hp e₂ hz₂, ← hj]; exact hxy _ (hj ▸ hw_ann e₂ z₂ hz₂)
    have h3 : (if e₁.1.2 then (planeToC z₁, (0 : ℂ)) else (0, planeToC z₁)) =
        (if e₂.1.2 then (planeToC z₂, (0 : ℂ)) else (0, planeToC z₂)) := by
      rw [← h1, ← hxeq, h2]
    have hz10 : z₁ = 0 := by
      cases hb1 : e₁.1.2 <;> cases hb2 : e₂.1.2
      · exact absurd (hb1.trans hb2.symm) hb_ne
      · simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte] at h3
        exact planeToC.injective (by rw [(Prod.mk.inj h3).2, map_zero])
      · simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte] at h3
        exact planeToC.injective (by rw [(Prod.mk.inj h3).1, map_zero])
      · exact absurd (hb1.trans hb2.symm) hb_ne
    have hz20 : z₂ = 0 := by
      cases hb1 : e₁.1.2 <;> cases hb2 : e₂.1.2
      · exact absurd (hb1.trans hb2.symm) hb_ne
      · simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte] at h3
        exact planeToC.injective (by rw [(Prod.mk.inj h3).1.symm, map_zero])
      · simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte] at h3
        exact planeToC.injective (by rw [(Prod.mk.inj h3).2.symm, map_zero])
      · exact absurd (hb1.trans hb2.symm) hb_ne
    subst hz10; subst hz20
    have hzero_ne : nodeDiscMap hg hp e₁ 0 ≠ nodeDiscMap hg hp e₂ 0 := by
      rcases e₁ with ⟨⟨j₁, b₁⟩, ha₁⟩
      rcases e₂ with ⟨⟨j₂, b₂⟩, ha₂⟩
      dsimp only at hj hb_ne
      subst hj
      cases b₁ <;> cases b₂
      · exact absurd rfl hb_ne
      · exact (nodeDiscMap_zero_ne hg hp j₁ ha₁).symm
      · exact nodeDiscMap_zero_ne hg hp j₁ ha₁
      · exact absurd rfl hb_ne
    exact hzero_ne hxeq.symm
  · have hν : (g.D.norm p).ν (nodeDiscMap hg hp e₁ z₁) = (g.D.norm p).ν (nodeDiscMap hg hp e₂ z₂) :=
      congrArg (g.D.norm p).ν hxeq.symm
    rw [nodeDiscMap_nu hg hp e₁ hz₁, nodeDiscMap_nu hg hp e₂ hz₂] at hν
    exact Set.disjoint_left.mp (hnode.2.1 e₁.1.1 e₂.1.1 hj)
      ⟨_, hw_ann e₁ z₁ hz₁, rfl⟩ ⟨_, hw_ann e₂ z₂ hz₂, hν.symm⟩

lemma modelEndGeom_change_eq {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (e : NodeEnd g p) {y : PlaneCoord} (hy : y ∈ (modelEndGeom hg hp e).collar) :
    ((modelChartSystem hg hp).chart (modelEndGeom hg hp e).chartIdx).symm
        ((modelEndGeom hg hp e).change y) =
      g.c.cyl p e.1.1 e.1.2 y := by
  have hy1 : 0 < y 1 := by
    have h := hy.1
    simp only [modelEndGeom, EndDirection.region, CylinderRegion.distance] at h
    linarith
  exact nodeDiscMap_endToDisc hg hp e hy1

lemma modelEndGeom_srcFrame_eq {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (e : NodeEnd g p) {y : PlaneCoord} (_hy : y ∈ (modelEndGeom hg hp e).collar) (v : I.V) :
    modelSrcTriv hg hp (modelEndGeom hg hp e).chartIdx (g.c.cyl p e.1.1 e.1.2 y) v =
      ((modelEndGeom hg hp e).srcFrame y).mulVec (g.anchored p e.1.1 e.1.2 y v) := by
  change g.nodeFrame e.1.1
      (g.tube.pt (g.u p ((g.D.norm p).ν (g.c.cyl p e.1.1 e.1.2 y))) (g.node e.1.1) v) =
    (1 : Matrix (G.UnitFrame (I := I)) (G.UnitFrame (I := I)) ℝ).mulVec
      (g.anchored p e.1.1 e.1.2 y v)
  rw [Matrix.one_mulVec]
  rfl

lemma modelEndGeom_tgtFrame_eq {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (e : NodeEnd g p) {y : PlaneCoord} (hy : y ∈ (modelEndGeom hg hp e).collar)
    (h : ℂ →ₗ[ℝ] I.V)
    (hanti : ∀ v : ℂ, h (Complex.I * v) = -I.J.ac.endo (g.u p (g.c.endPt p e.1.1 e.1.2 y)) (h v)) :
    modelTgtTriv hg hp (modelEndGeom hg hp e).chartIdx (g.c.cyl p e.1.1 e.1.2 y)
        (h (modelTgtVec hg hp (modelEndGeom hg hp e).chartIdx (g.c.cyl p e.1.1 e.1.2 y))) =
      ((modelEndGeom hg hp e).tgtFrame y).mulVec
        (g.anchored p e.1.1 e.1.2 y (h (g.deriv p (g.c.cyl p e.1.1 e.1.2) y (planeDir 1)))) := by
  have hy1 : 0 < y 1 := by
    have h1 := hy.1
    simp only [modelEndGeom, EndDirection.region, CylinderRegion.distance] at h1
    linarith
  have hz_disk : endToDisc y ∈ disk 1 := (modelEndGeom hg hp e).change_mem y hy
  have hν : (g.D.norm p).ν (g.c.cyl p e.1.1 e.1.2 y) = g.c.endPt p e.1.1 e.1.2 y := rfl
  have hcyl_eq : g.c.cyl p e.1.1 e.1.2 y = nodeDiscMap hg hp e (endToDisc y) :=
    (nodeDiscMap_endToDisc hg hp e hy1).symm
  -- Step 1: relate `g.deriv p (g.c.cyl ...) y (planeDir 1)` to `modelTgtVec`
  have hopen_pos : IsOpen {w : PlaneCoord | (0 : ℝ) < w 1} :=
    isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous
  have hev : g.c.cyl p e.1.1 e.1.2 =ᶠ[𝓝 y] (nodeDiscMap hg hp e ∘ endToDisc) := by
    filter_upwards [hopen_pos.mem_nhds hy1] with w hw
    exact (nodeDiscMap_endToDisc hg hp e hw).symm
  have hmd1 : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (nodeDiscMap hg hp e) (endToDisc y) :=
    ((nodeDiscMap_contMDiffOn hg hp e).contMDiffAt
      (Metric.isOpen_ball.mem_nhds hz_disk)).mdifferentiableAt (by simp)
  have hmd2 : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, PlaneCoord) endToDisc y :=
    (endToDisc_contDiff.contMDiff.mdifferentiable (by simp)) y
  have hmf_cyl : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p e.1.1 e.1.2) y =
      (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (nodeDiscMap hg hp e) (endToDisc y)).comp
        (fderiv ℝ endToDisc y) := by
    rw [hev.mfderiv_eq, mfderiv_comp y hmd1 hmd2, mfderiv_eq_fderiv]
  have hchart_cyl : nodeDiscChart hg hp e (g.c.cyl p e.1.1 e.1.2 y) = endToDisc y := by
    rw [hcyl_eq]
    exact (nodeDiscChart hg hp e).right_inv hz_disk
  have hv0_eq : modelTgtVec hg hp (.inr (.inl e)) (g.c.cyl p e.1.1 e.1.2 y) =
      g.deriv p (nodeDiscMap hg hp e) (endToDisc y) (planeDir 0) := by
    change g.deriv p (nodeDiscMap hg hp e) (nodeDiscChart hg hp e (g.c.cyl p e.1.1 e.1.2 y)) (planeDir 0) = _
    rw [hchart_cyl]
  have hdecomp : endToDisc y = (endToDisc y 0) • planeDir 0 + (endToDisc y 1) • planeDir 1 := by
    ext i; fin_cases i <;> simp [planeDir, EuclideanSpace.single_apply]
  have hderiv_rel : g.deriv p (g.c.cyl p e.1.1 e.1.2) y (planeDir 1) =
      (-planeToC (endToDisc y)) * modelTgtVec hg hp (.inr (.inl e)) (g.c.cyl p e.1.1 e.1.2 y) := by
    change mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.cyl p e.1.1 e.1.2) y (planeDir 1) = _
    rw [hmf_cyl]
    change mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (nodeDiscMap hg hp e) (endToDisc y)
        (fderiv ℝ endToDisc y (planeDir 1)) = _
    rw [fderiv_endToDisc_planeDir_one, map_neg]
    have h_lin : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (nodeDiscMap hg hp e) (endToDisc y) (endToDisc y) =
        (endToDisc y 0) • g.deriv p (nodeDiscMap hg hp e) (endToDisc y) (planeDir 0) +
        (endToDisc y 1) • g.deriv p (nodeDiscMap hg hp e) (endToDisc y) (planeDir 1) := by
      let L := mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (nodeDiscMap hg hp e) (endToDisc y)
      exact (congrArg L hdecomp).trans (by rw [map_add, map_smul, map_smul]; rfl)
    rw [h_lin]
    rw [nodeDiscMap_holo hg hp e hz_disk, ← hv0_eq]
    simp only [Complex.real_smul]
    have hptc : planeToC (endToDisc y) = (endToDisc y 0 : ℂ) + (endToDisc y 1 : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [planeToC]
    rw [hptc]
    change -((endToDisc y 0 : ℂ) * (modelTgtVec hg hp (.inr (.inl e)) (g.c.cyl p e.1.1 e.1.2 y) : ℂ) +
        (endToDisc y 1 : ℂ) * (Complex.I * (modelTgtVec hg hp (.inr (.inl e)) (g.c.cyl p e.1.1 e.1.2 y) : ℂ))) =
      -((endToDisc y 0 : ℂ) + (endToDisc y 1 : ℂ) * Complex.I) *
        (modelTgtVec hg hp (.inr (.inl e)) (g.c.cyl p e.1.1 e.1.2 y) : ℂ)
    ring
  -- Step 2: invert `-planeToC (endToDisc y)`
  let c : ℂ := -Complex.exp (-endExpArg y)
  have hc_mul : c * (-planeToC (endToDisc y)) = 1 := by
    simp only [c, planeToC_endToDisc_eq_exp, neg_mul_neg, ← Complex.exp_add, neg_add_cancel,
      Complex.exp_zero]
  have hv0_from_cyl : modelTgtVec hg hp (.inr (.inl e)) (g.c.cyl p e.1.1 e.1.2 y) =
      c * g.deriv p (g.c.cyl p e.1.1 e.1.2) y (planeDir 1) := by
    rw [hderiv_rel, ← mul_assoc, hc_mul, one_mul]
  have hc_re : c.re = Real.exp (y 1) * (-Real.cos (2 * Real.pi * y 0)) := by
    simp only [c, Complex.neg_re, Complex.exp_re, Complex.neg_im, endExpArg_re, endExpArg_im,
      neg_neg]
    ring
  have hc_im : c.im = -(Real.exp (y 1) * Real.sin (2 * Real.pi * y 0)) := by
    simp only [c, Complex.neg_im, Complex.exp_im, Complex.neg_re, endExpArg_re, endExpArg_im,
      neg_neg]
  -- Step 3: apply `complexEndo_antilinear` and `g.tube.pt` commutation with `I.J.ac.endo`
  have hv_apply := complexEndo_antilinear I (g.u p (g.c.endPt p e.1.1 e.1.2 y)) h hanti c
    (g.deriv p (g.c.cyl p e.1.1 e.1.2) y (planeDir 1))
  rw [← hv0_from_cyl] at hv_apply
  have htarget : (g.u p (g.c.endPt p e.1.1 e.1.2 y), g.node e.1.1) ∈ g.tube.target := by
    rw [← hν, hcyl_eq]
    exact (nodeDiscMap_tube_target hg hp e hz_disk).1
  have hpt_J : ∀ v : I.V,
      g.tube.pt (g.u p (g.c.endPt p e.1.1 e.1.2 y)) (g.node e.1.1)
        (I.J.ac.endo (g.u p (g.c.endPt p e.1.1 e.1.2 y)) v) =
      I.J.ac.endo (g.node e.1.1)
        (g.tube.pt (g.u p (g.c.endPt p e.1.1 e.1.2 y)) (g.node e.1.1) v) :=
    fun v => ((hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htarget).2.2.2 v).2
  have hJ_frame : ∀ u : I.V,
      g.nodeFrame e.1.1 (I.J.ac.endo (g.node e.1.1) u) =
      (endJ g e.1.1).mulVec (g.nodeFrame e.1.1 u) := by
    intro u
    unfold endJ
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
    change (g.nodeFrame e.1.1) (I.J.ac.endo (g.node e.1.1) u) =
      (g.nodeFrame e.1.1) (I.J.ac.endo (g.node e.1.1) ((g.nodeFrame e.1.1).symm (g.nodeFrame e.1.1 u)))
    rw [LinearEquiv.symm_apply_apply]
  change g.nodeFrame e.1.1
      (g.tube.pt (g.u p ((g.D.norm p).ν (g.c.cyl p e.1.1 e.1.2 y))) (g.node e.1.1)
        (h (modelTgtVec hg hp (.inr (.inl e)) (g.c.cyl p e.1.1 e.1.2 y)))) =
    (nodeTgtFrame g e.1.1 y).mulVec
      (g.anchored p e.1.1 e.1.2 y (h (g.deriv p (g.c.cyl p e.1.1 e.1.2) y (planeDir 1))))
  rw [hν, hv_apply, complexEndo_apply, map_sub, map_smul, map_smul, map_sub, map_smul, map_smul,
    hpt_J, hJ_frame, hc_re, hc_im]
  unfold nodeTgtFrame
  rw [Matrix.smul_mulVec_assoc, Matrix.add_mulVec, Matrix.smul_mulVec_assoc, Matrix.smul_mulVec_assoc,
    Matrix.one_mulVec]
  simp only [mul_neg, neg_smul, smul_neg, sub_neg_eq_add, smul_add, smul_smul]
  rfl

lemma modelEndGeom_coreSurf_reg {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (z : g.D.Riem p)
    (hz : ∀ e : NodeEnd g p, z ∉ ((modelChartSystem hg hp).chart (modelEndGeom hg hp e).chartIdx).symm ''
      (modelEndGeom hg hp e).excised) :
    ((g.D.norm p).ν z).val ∈ g.D.reg := by
  by_contra hsing
  have hnode := hg.2.2.1.2 p hp
  obtain ⟨j, ha, hq⟩ := (hnode.1 ((g.D.norm p).ν z)).mp hsing
  obtain ⟨z₁, z₂, _, hlifts⟩ := (g.D.norm p).two_lifts ((g.D.norm p).ν z) hsing
  let eT : NodeEnd g p := ⟨(j, true), ha⟩
  let eF : NodeEnd g p := ⟨(j, false), ha⟩
  have hT0 : (g.D.norm p).ν (nodeDiscMap hg hp eT 0) = (g.D.norm p).ν z := by
    rw [nodeDiscMap_zero_nu, hq]
  have hF0 : (g.D.norm p).ν (nodeDiscMap hg hp eF 0) = (g.D.norm p).ν z := by
    rw [nodeDiscMap_zero_nu, hq]
  have hTF_ne : nodeDiscMap hg hp eT 0 ≠ nodeDiscMap hg hp eF 0 :=
    nodeDiscMap_zero_ne hg hp j ha
  have hT_mem := (hlifts _).mp hT0
  have hF_mem := (hlifts _).mp hF0
  have hz_mem := (hlifts z).mp rfl
  have hz_cases : z = nodeDiscMap hg hp eT 0 ∨ z = nodeDiscMap hg hp eF 0 := by
    rcases hT_mem with hT1 | hT2 <;> rcases hF_mem with hF1 | hF2
    · exact absurd (hT1.trans hF1.symm) hTF_ne
    · rcases hz_mem with rfl | rfl
      · exact Or.inl hT1.symm
      · exact Or.inr hF2.symm
    · rcases hz_mem with rfl | rfl
      · exact Or.inr hF1.symm
      · exact Or.inl hT2.symm
    · exact absurd (hT2.trans hF2.symm) hTF_ne
  have h0_exc : (0 : PlaneCoord) ∈ Metric.closedBall (0 : PlaneCoord) (Real.exp (-2)) :=
    Metric.mem_closedBall_self (Real.exp_pos _).le
  rcases hz_cases with h | h
  · exact hz eT ⟨0, h0_exc, h.symm⟩
  · exact hz eF ⟨0, h0_exc, h.symm⟩

lemma modelEndGeom_end_strip_cover {I : Context} {g : G I} (hg : g.Good) {p : g.D.P}
    (hp : p ∈ g.D.Ω) (e : NodeEnd g p) {y : PlaneCoord}
    (hy : y ∈ ((modelEndGeom hg hp e).direction.region (modelEndGeom hg hp e).start).strip) :
    (g.c.endPt p e.1.1 e.1.2 y).val ∈ g.D.reg := by
  have hy1 : 1 < y 1 := hy
  have hwide : y ∈ wide (p.1 e.1.1) := ⟨by linarith, Or.inl e.2⟩
  have hnode := hg.2.2.1.2 p hp
  have hend_eq : g.c.endPt p e.1.1 e.1.2 y = g.c.pair p e.1.1 (box (p.1 e.1.1) e.1.2 y) :=
    (((hnode.2.2 e.1.1).2.2.2 e.1.2).2 y hwide).1
  have hdisc_ne : disc y ≠ 0 := by
    have : disc y = planeToC (endToDisc y) := rfl
    rw [this, planeToC_endToDisc_eq_exp]
    exact Complex.exp_ne_zero _
  have hbox_ann : box (p.1 e.1.1) e.1.2 y ∈ ann (p.1 e.1.1) 2 := by
    have hnorm : ‖disc y‖ < 2 := by
      have : disc y = planeToC (endToDisc y) := rfl
      rw [this, norm_planeToC, norm_endToDisc]
      exact lt_trans (Real.exp_lt_one_iff.mpr (by linarith)) (by norm_num)
    cases hb : e.1.2 <;> simp [box, hb, e.2, zero_div, ann, ← Complex.norm_eq_abs, hnorm]
  by_contra hsing
  obtain ⟨l, hl0, hql⟩ := (hnode.1 (g.c.endPt p e.1.1 e.1.2 y)).mp hsing
  have hlj : l = e.1.1 := by
    by_contra hne
    have h0_ann : (0 : ℂ × ℂ) ∈ ann (p.1 l) 2 := by simp [ann, hl0]
    exact Set.disjoint_left.mp (hnode.2.1 l e.1.1 hne)
      ⟨0, h0_ann, hql.symm⟩ ⟨box (p.1 e.1.1) e.1.2 y, hbox_ann, hend_eq.symm⟩
  rw [hlj] at hl0 hql
  have hxy := (hnode.2.2 e.1.1).2.2.1
  have h0_ann : (0 : ℂ × ℂ) ∈ ann (p.1 e.1.1) 2 := by simp [ann, hl0]
  have hbox0 : box (p.1 e.1.1) e.1.2 y = 0 := by
    rw [← hxy _ hbox_ann, ← hend_eq, hql, hxy 0 h0_ann]
  simp only [box, e.2, zero_div] at hbox0
  cases hb : e.1.2
  · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hbox0
    exact hdisc_ne (Prod.mk.inj hbox0).2
  · simp only [hb, ↓reduceIte] at hbox0
    exact hdisc_ne (Prod.mk.inj hbox0).1

lemma modelEndGeom_excised_subset_end {I : Context} {g : G I} (hg : g.Good) {p : g.D.P}
    (hp : p ∈ g.D.Ω) (e : NodeEnd g p) {y : PlaneCoord}
    (hy : y ∈ (modelEndGeom hg hp e).excised)
    (hreg : ((g.D.norm p).ν (((modelChartSystem hg hp).chart (modelEndGeom hg hp e).chartIdx).symm y)).val ∈ g.D.reg) :
    ∃ y' ∈ ((modelEndGeom hg hp e).direction.region (modelEndGeom hg hp e).start).strip,
      ((modelChartSystem hg hp).chart (modelEndGeom hg hp e).chartIdx).symm y =
        g.c.cyl p e.1.1 e.1.2 y' := by
  have hy_ne : y ≠ 0 := by
    intro h0
    subst h0
    have hsing : ((g.D.norm p).ν (nodeDiscMap hg hp e 0)).val ∉ g.D.reg := by
      rw [nodeDiscMap_zero_nu]
      exact ((hg.2.2.1.2 p hp).1 _).mpr ⟨e.1.1, e.2, rfl⟩
    exact hsing hreg
  have hw_ne : planeToC y ≠ 0 := fun h0 => hy_ne (planeToC.injective (by rw [h0, map_zero]))
  obtain ⟨y', _, _, hy'1, hdisc⟩ := exists_endToDisc_eq hw_ne
  have hy_norm_le : ‖y‖ ≤ Real.exp (-2) := by
    simpa [modelEndGeom, Metric.mem_closedBall, dist_zero_right] using hy
  have hy_norm_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
  have hlog : Real.log ‖y‖ ≤ -2 := by
    rw [Real.log_le_iff_le_exp hy_norm_pos]
    exact hy_norm_le
  have hy'1_gt : 1 < y' 1 := by
    rw [hy'1, norm_planeToC]
    linarith
  refine ⟨y', hy'1_gt, ?_⟩
  have hend : endToDisc y' = y := planeToC.injective hdisc
  change nodeDiscMap hg hp e y = g.c.cyl p e.1.1 e.1.2 y'
  rw [← hend]
  exact nodeDiscMap_endToDisc hg hp e (by linarith)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas
