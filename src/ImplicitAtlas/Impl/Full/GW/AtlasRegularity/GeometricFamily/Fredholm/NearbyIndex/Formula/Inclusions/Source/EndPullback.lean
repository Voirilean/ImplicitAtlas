import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Inclusions.Source.BoundedStrip
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.Ends
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion.PlaneEmbed
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion.PlaneSobolev
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.WeakPullback.Basic
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.WeakMultiplier.Basic
import ImplicitAtlas.Impl.Full.EL.SobolevChartBanach.JetAlgebra
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Converge.NeckAux

/-!
# Weighted Tail Integrability for Pullback along `endToDisc`

Proves that if `F : PlaneCoord → ι → ℝ` is `W^{k,2}` (`k ≥ 3`) and continuous on `ball 0 r₂`,
`0 < δ < 1`, `0 < r₃ < r₂`, `T > 0` with `Real.exp (-T) < r₃`, `f` agrees with `F ∘ endToDisc`
on `{y | T < y 1}`, and `H` is a `HasCovJet` of `f - F 0` on `PieceKind.bubbleEnd.region.strip`,
then:
1. `PieceKind.bubbleEnd.IsConstant f (F 0)`, and
2. `IntegrableOn (fun y => jE k H y * Real.exp (2 * δ * y 1)) (tailBox T) volume`.
-/

noncomputable section
open scoped Topology BigOperators ContDiff ENNReal
open Set Filter MeasureTheory Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Decode.Converge

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Inclusions.Source

/-! ### 1. Tail regions and measure comparison -/

def openTail (T : ℝ) : Set PlaneCoord :=
  {y | (0 : ℝ) < y 0 ∧ y 0 < 1 ∧ T < y 1}

def tailBox (T : ℝ) : Set PlaneCoord :=
  {y | (0 : ℝ) ≤ y 0 ∧ y 0 < 1 ∧ T ≤ y 1}

lemma isOpen_openTail (T : ℝ) : IsOpen (openTail T) := by
  have h0 : Continuous (fun y : PlaneCoord => y 0) := (EuclideanSpace.proj (0 : Fin 2)).continuous
  have h1 : Continuous (fun y : PlaneCoord => y 1) := (EuclideanSpace.proj (1 : Fin 2)).continuous
  exact (isOpen_lt continuous_const h0).inter
    ((isOpen_lt h0 continuous_const).inter (isOpen_lt continuous_const h1))

lemma volume_vert_line_zero (c : ℝ) : volume {y : PlaneCoord | y 0 = c} = 0 := by
  let K : Submodule ℝ PlaneCoord :=
    LinearMap.ker (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).toLinearMap
  have hK_ne : K ≠ ⊤ := by
    intro htop
    have hmem : (!₂[1, 0] : PlaneCoord) ∈ K := by rw [htop]; trivial
    have h0 : (!₂[1, 0] : PlaneCoord) 0 = 0 := hmem
    norm_num at h0
  have hK_zero : volume (K : Set PlaneCoord) = 0 :=
    MeasureTheory.Measure.addHaar_submodule volume K hK_ne
  have hshift : {y : PlaneCoord | y 0 = c} = (fun y : PlaneCoord => y + !₂[-c, 0]) ⁻¹' (K : Set PlaneCoord) := by
    ext y
    change y 0 = c ↔ (y + !₂[-c, 0]) 0 = 0
    simp [sub_eq_zero, add_neg_eq_zero]
  rw [hshift, MeasureTheory.measure_preimage_add_right, hK_zero]

lemma measure_tailBox_le_openTail (T : ℝ) :
    volume.restrict (tailBox T) ≤ volume.restrict (openTail T) := by
  refine Measure.le_iff.mpr fun s hs => ?_
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs]
  have hdiff : s ∩ tailBox T ⊆ (s ∩ openTail T) ∪ ({y : PlaneCoord | y 0 = 0} ∪ {y : PlaneCoord | y 1 = T}) := by
    rintro y ⟨hys, hy0, hy1, hy2⟩
    by_cases h0' : y 0 = 0
    · exact Or.inr (Or.inl h0')
    · by_cases hT' : y 1 = T
      · exact Or.inr (Or.inr hT')
      · exact Or.inl ⟨hys, lt_of_le_of_ne hy0 (Ne.symm h0'), hy1, lt_of_le_of_ne hy2 (Ne.symm hT')⟩
  calc volume (s ∩ tailBox T)
      ≤ volume ((s ∩ openTail T) ∪ ({y : PlaneCoord | y 0 = 0} ∪ {y : PlaneCoord | y 1 = T})) :=
        measure_mono hdiff
    _ ≤ volume (s ∩ openTail T) + (volume {y : PlaneCoord | y 0 = 0} + volume {y : PlaneCoord | y 1 = T}) :=
        (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
    _ = volume (s ∩ openTail T) := by rw [volume_vert_line_zero 0, volume_horiz_line_zero T, add_zero, add_zero]

lemma integrableOn_exp_openTail {c : ℝ} (hc : 0 < c) (T : ℝ) :
    IntegrableOn (fun y : PlaneCoord => Real.exp (-c * y 1)) (openTail T) volume := by
  let e1 : PlaneCoord ≃ᵐ (Fin 2 → ℝ) := EuclideanSpace.measurableEquiv (Fin 2)
  let e2 : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  let e : PlaneCoord ≃ᵐ ℝ × ℝ := e1.trans e2
  have he : MeasurePreserving e volume (volume.prod volume) :=
    (EuclideanSpace.volume_preserving_measurableEquiv (Fin 2)).trans
      (MeasureTheory.volume_preserving_finTwoArrow ℝ)
  have hpre : openTail T = e ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ Ioi T) := by
    ext y
    change ((0 : ℝ) < y 0 ∧ y 0 < 1 ∧ T < y 1) ↔ ((0 : ℝ) < y 0 ∧ y 0 < 1) ∧ T < y 1
    tauto
  rw [hpre]
  have hfn : (fun y : PlaneCoord => Real.exp (-c * y 1)) =
      (fun q : ℝ × ℝ => (1 : ℝ) * Real.exp (-c * q.2)) ∘ e := by
    funext y
    change Real.exp (-c * y 1) = (1 : ℝ) * Real.exp (-c * y 1)
    rw [one_mul]
  rw [hfn, he.integrableOn_comp_preimage e.measurableEmbedding]
  have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    integrableOn_const.mpr (Or.inr measure_Ioo_lt_top)
  have h2 : Integrable (fun s : ℝ => Real.exp (-c * s)) (volume.restrict (Ioi T)) :=
    exp_neg_integrableOn_Ioi T hc
  rw [IntegrableOn, ← Measure.prod_restrict]
  exact h1.prod_mul h2

/-! ### 2. `endToDisc`: derivatives, Jacobian determinant, and smooth inverse on `openTail T` -/

lemma fderiv_endToDisc_planeDir_zero (y : PlaneCoord) :
    planeToC (fderiv ℝ endToDisc y (planeDir 0)) =
      (-(2 * Real.pi : ℂ) * Complex.I) * Complex.exp (endExpArg y) := by
  rw [(hasFDerivAt_endToDisc y).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    planeToC.apply_symm_apply]
  change endExpArg (planeDir 0) * Complex.exp (endExpArg y) = _
  congr 1
  apply Complex.ext
  · simp [endExpArg_re, planeDir, EuclideanSpace.single_apply]
  · simp [endExpArg_im, planeDir, EuclideanSpace.single_apply]

lemma fderiv_endToDisc_coords (y : PlaneCoord) :
    (fderiv ℝ endToDisc y (planeDir 0) 0 =
      Real.exp (-y 1) * (-(2 * Real.pi) * Real.sin (2 * Real.pi * y 0))) ∧
    (fderiv ℝ endToDisc y (planeDir 0) 1 =
      Real.exp (-y 1) * (-(2 * Real.pi) * Real.cos (2 * Real.pi * y 0))) ∧
    (fderiv ℝ endToDisc y (planeDir 1) 0 =
      Real.exp (-y 1) * (-Real.cos (2 * Real.pi * y 0))) ∧
    (fderiv ℝ endToDisc y (planeDir 1) 1 =
      Real.exp (-y 1) * Real.sin (2 * Real.pi * y 0)) := by
  have h0 := fderiv_endToDisc_planeDir_zero y
  have h1 := fderiv_endToDisc_planeDir_one y
  have h0re : fderiv ℝ endToDisc y (planeDir 0) 0 =
      ((-(2 * Real.pi : ℂ) * Complex.I) * Complex.exp (endExpArg y)).re :=
    congrArg Complex.re h0
  have h0im : fderiv ℝ endToDisc y (planeDir 0) 1 =
      ((-(2 * Real.pi : ℂ) * Complex.I) * Complex.exp (endExpArg y)).im :=
    congrArg Complex.im h0
  simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.exp_re, Complex.exp_im, endExpArg_re, endExpArg_im,
    Real.cos_neg, Real.sin_neg, Complex.re_ofNat, Complex.im_ofNat] at h0re h0im
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · have h := congrFun h1 0
    change fderiv ℝ endToDisc y (planeDir 1) 0 = -(endToDisc y 0) at h
    rw [endToDisc_zero] at h
    linarith
  · have h := congrFun h1 1
    change fderiv ℝ endToDisc y (planeDir 1) 1 = -(endToDisc y 1) at h
    rw [endToDisc_one] at h
    linarith

lemma abs_det_fderiv_endToDisc (y : PlaneCoord) :
    |(fderiv ℝ endToDisc y).det| = 2 * Real.pi * Real.exp (-2 * y 1) := by
  have hdet : (fderiv ℝ endToDisc y).det =
      fderiv ℝ endToDisc y (planeDir 0) 0 * fderiv ℝ endToDisc y (planeDir 1) 1 -
      fderiv ℝ endToDisc y (planeDir 1) 0 * fderiv ℝ endToDisc y (planeDir 0) 1 := by
    rw [ContinuousLinearMap.det,
      ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, planeDir]
  obtain ⟨h00, h01, h10, h11⟩ := fderiv_endToDisc_coords y
  rw [hdet, h00, h01, h10, h11]
  have htrig : Real.sin (2 * Real.pi * y 0) ^ 2 + Real.cos (2 * Real.pi * y 0) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq _
  have hexp : Real.exp (-y 1) * Real.exp (-y 1) = Real.exp (-2 * y 1) := by
    rw [← Real.exp_add]; ring_nf
  have hval : Real.exp (-y 1) * (-(2 * Real.pi) * Real.sin (2 * Real.pi * y 0)) *
      (Real.exp (-y 1) * Real.sin (2 * Real.pi * y 0)) -
      Real.exp (-y 1) * (-Real.cos (2 * Real.pi * y 0)) *
      (Real.exp (-y 1) * (-(2 * Real.pi) * Real.cos (2 * Real.pi * y 0))) =
      -(2 * Real.pi * Real.exp (-2 * y 1)) := by
    calc _ = -(2 * Real.pi) * (Real.exp (-y 1) * Real.exp (-y 1)) *
              (Real.sin (2 * Real.pi * y 0) ^ 2 + Real.cos (2 * Real.pi * y 0) ^ 2) := by ring
      _ = -(2 * Real.pi * Real.exp (-2 * y 1)) := by rw [hexp, htrig]; ring
  rw [hval, abs_neg, abs_of_pos (by positivity)]

lemma injOn_endToDisc_openTail (T : ℝ) : InjOn endToDisc (openTail T) := by
  intro y₁ hy₁ y₂ hy₂ heq
  obtain ⟨m, hm⟩ := (endToDisc_eq_iff y₁ y₂).mp heq
  have h0 : y₁ 0 = y₂ 0 + (m : ℝ) := by
    have := congrFun hm 0
    simpa [planeDir, EuclideanSpace.single_apply] using this
  have hm0 : m = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      linarith [hy₁.1, hy₂.2.1]
    · have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
      linarith [hy₁.2.1, hy₂.1]
  subst hm0
  simpa using hm

/-- Explicit inverse of `endToDisc` on `openTail T`: uses `Complex.log (-planeToC x)`. -/
def endTailInv (x : PlaneCoord) : PlaneCoord :=
  !₂[(Real.pi - (Complex.log (-planeToC x)).im) / (2 * Real.pi),
     -(Complex.log (-planeToC x)).re]

lemma neg_planeToC_endToDisc_mem_slitPlane {y : PlaneCoord} (h0 : 0 < y 0) (h1 : y 0 < 1) :
    -planeToC (endToDisc y) ∈ Complex.slitPlane := by
  have hexp : -planeToC (endToDisc y) =
      Complex.exp (-(y 1 : ℂ) + (Real.pi - 2 * Real.pi * y 0 : ℝ) * Complex.I) := by
    rw [planeToC_endToDisc_eq_exp]
    have harg : (-(y 1 : ℂ) + (Real.pi - 2 * Real.pi * y 0 : ℝ) * Complex.I) =
        endExpArg y + (Real.pi : ℂ) * Complex.I := by
      apply Complex.ext
      · simp [endExpArg_re]
      · simp [endExpArg_im]; ring
    rw [harg, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  rw [hexp, Complex.mem_slitPlane_iff]
  by_cases him : Real.sin (Real.pi - 2 * Real.pi * y 0) = 0
  · left
    have hpos : 0 < Real.cos (Real.pi - 2 * Real.pi * y 0) := by
      have harg_lt : -(Real.pi) < Real.pi - 2 * Real.pi * y 0 := by nlinarith [Real.pi_pos]
      have harg_gt : Real.pi - 2 * Real.pi * y 0 < Real.pi := by nlinarith [Real.pi_pos]
      have hzero : Real.pi - 2 * Real.pi * y 0 = 0 := by
        rcases Real.sin_eq_zero_iff.mp him with ⟨k, hk⟩
        have hk0 : k = 0 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
            nlinarith [Real.pi_pos]
          · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
            nlinarith [Real.pi_pos]
        subst hk0; simp at hk; linarith
      rw [hzero, Real.cos_zero]; norm_num
    rw [Complex.exp_re]
    simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
      zero_add, Complex.add_im, Complex.neg_im, Complex.mul_im, zero_mul, neg_zero]
    exact mul_pos (Real.exp_pos _) hpos
  · right
    rw [Complex.exp_im]
    simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
      zero_add, Complex.add_im, Complex.neg_im, Complex.mul_im, zero_mul, neg_zero]
    exact mul_ne_zero (Real.exp_ne_zero _) him

lemma endTailInv_leftInvOn (T : ℝ) : LeftInvOn endTailInv endToDisc (openTail T) := by
  intro y hy
  have hexp : -planeToC (endToDisc y) =
      Complex.exp (-(y 1 : ℂ) + (Real.pi - 2 * Real.pi * y 0 : ℝ) * Complex.I) := by
    rw [planeToC_endToDisc_eq_exp]
    have harg : (-(y 1 : ℂ) + (Real.pi - 2 * Real.pi * y 0 : ℝ) * Complex.I) =
        endExpArg y + (Real.pi : ℂ) * Complex.I := by
      apply Complex.ext
      · simp [endExpArg_re]
      · simp [endExpArg_im]; ring
    rw [harg, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  have hlog : Complex.log (-planeToC (endToDisc y)) =
      -(y 1 : ℂ) + (Real.pi - 2 * Real.pi * y 0 : ℝ) * Complex.I := by
    rw [hexp]
    refine Complex.log_exp ?_ ?_
    · simp only [Complex.add_im, Complex.neg_im, Complex.ofReal_im, neg_zero, zero_add,
        Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero]
      nlinarith [Real.pi_pos, hy.2.1]
    · simp only [Complex.add_im, Complex.neg_im, Complex.ofReal_im, neg_zero, zero_add,
        Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero]
      nlinarith [Real.pi_pos, hy.1]
  ext i
  fin_cases i
  · change (Real.pi - (Complex.log (-planeToC (endToDisc y))).im) / (2 * Real.pi) = y 0
    rw [hlog]
    simp only [Complex.add_im, Complex.neg_im, Complex.ofReal_im, neg_zero, zero_add,
      Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero]
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    field_simp [h2pi]
  · change -(Complex.log (-planeToC (endToDisc y))).re = y 1
    rw [hlog]
    simp

lemma endToDisc_image_openTail (T : ℝ) :
    endToDisc '' openTail T =
      {x : PlaneCoord | ‖x‖ < Real.exp (-T) ∧ -planeToC x ∈ Complex.slitPlane} := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨?_, neg_planeToC_endToDisc_mem_slitPlane hy.1 hy.2.1⟩
    rw [norm_endToDisc]
    exact Real.exp_lt_exp.mpr (by linarith [hy.2.2])
  · rintro ⟨hnorm, hslit⟩
    have hne : -planeToC x ≠ 0 := Complex.slitPlane_ne_zero hslit
    have harg_gt : -Real.pi < Complex.arg (-planeToC x) := Complex.neg_pi_lt_arg (-planeToC x)
    have harg_lt : Complex.arg (-planeToC x) < Real.pi := by
      have hle := Complex.arg_le_pi (-planeToC x)
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact hlt
      · exfalso
        rw [Complex.mem_slitPlane_iff] at hslit
        have hsin : (-planeToC x).im = 0 := by
          have := Complex.sin_arg (-planeToC x)
          rw [heq, Real.sin_pi] at this
          have hnorm_pos : 0 < ‖-planeToC x‖ := norm_pos_iff.mpr hne
          have hzero : (-planeToC x).im / ‖-planeToC x‖ = 0 := by simpa [Complex.norm_eq_abs] using this.symm
          exact (div_eq_zero_iff.mp hzero).resolve_right hnorm_pos.ne'
        have hcos : (-planeToC x).re ≤ 0 := by
          have := Complex.cos_arg hne
          rw [heq, Real.cos_pi] at this
          have hnorm_pos : 0 < ‖-planeToC x‖ := norm_pos_iff.mpr hne
          have hneg : (-planeToC x).re / ‖-planeToC x‖ = -1 := by simpa [Complex.norm_eq_abs] using this.symm
          have : (-planeToC x).re = -‖-planeToC x‖ := by
            rw [← mul_one ((-planeToC x).re), ← div_mul_cancel₀ ((-planeToC x).re) hnorm_pos.ne', hneg]
            ring
          linarith
        rcases hslit with hre | him
        · linarith
        · exact him hsin
    have hmem : endTailInv x ∈ openTail T := by
      refine ⟨?_, ?_, ?_⟩
      · change 0 < (Real.pi - (Complex.log (-planeToC x)).im) / (2 * Real.pi)
        rw [Complex.log_im]
        exact div_pos (by linarith) (by positivity)
      · change (Real.pi - (Complex.log (-planeToC x)).im) / (2 * Real.pi) < 1
        rw [Complex.log_im, div_lt_one (by positivity)]
        linarith
      · change T < -(Complex.log (-planeToC x)).re
        rw [Complex.log_re, ← Complex.norm_eq_abs, norm_neg, norm_planeToC]
        have hxpos : 0 < ‖x‖ := by
          rw [← norm_planeToC, ← norm_neg]; exact norm_pos_iff.mpr hne
        have hloglt : Real.log ‖x‖ < -T := by
          rw [← Real.log_exp (-T)]
          exact Real.log_lt_log hxpos hnorm
        linarith
    refine ⟨endTailInv x, hmem, ?_⟩
    apply planeToC.injective
    rw [planeToC_endToDisc_eq_exp]
    have harg : endExpArg (endTailInv x) = Complex.log (-planeToC x) - (Real.pi : ℂ) * Complex.I := by
      apply Complex.ext
      · simp [endExpArg_re, endTailInv]
      · simp only [endExpArg_im, endTailInv, Matrix.cons_val_zero, Complex.sub_im,
          Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
          Complex.I_re, mul_zero, add_zero]
        have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
        field_simp [h2pi]
    rw [harg, Complex.exp_sub, Complex.exp_pi_mul_I, Complex.exp_log hne]
    ring

lemma hasSmoothChartInverse_endToDisc (T : ℝ) : HasSmoothChartInverse (openTail T) endToDisc := by
  have hopen : IsOpen (endToDisc '' openTail T) := by
    rw [endToDisc_image_openTail]
    exact (isOpen_lt continuous_norm continuous_const).inter
      (Complex.isOpen_slitPlane.preimage planeToC.continuous.neg)
  refine ⟨hopen, endTailInv, fun r => ?_, endTailInv_leftInvOn T⟩
  have hlog_diff : DifferentiableOn ℂ Complex.log Complex.slitPlane := fun z hz =>
    (Complex.hasDerivAt_log hz).differentiableAt.differentiableWithinAt
  have hlog_smooth : ContDiffOn ℝ ∞ Complex.log Complex.slitPlane :=
    (hlog_diff.contDiffOn Complex.isOpen_slitPlane).restrict_scalars ℝ
  have hcomp : ContDiffOn ℝ ∞ (fun x : PlaneCoord => Complex.log (-planeToC x))
      (endToDisc '' openTail T) := by
    refine hlog_smooth.comp (planeToC.contDiff.neg.contDiffOn) ?_
    intro x hx
    rw [endToDisc_image_openTail] at hx
    exact hx.2
  have h0 : ContDiffOn ℝ ∞
      (fun x : PlaneCoord => (Real.pi - (Complex.log (-planeToC x)).im) / (2 * Real.pi))
      (endToDisc '' openTail T) :=
    (contDiffOn_const.sub (Complex.imCLM.contDiff.comp_contDiffOn hcomp)).div_const _
  have h1 : ContDiffOn ℝ ∞
      (fun x : PlaneCoord => -(Complex.log (-planeToC x)).re)
      (endToDisc '' openTail T) :=
    (Complex.reCLM.contDiff.comp_contDiffOn hcomp).neg
  have hpi : ContDiffOn ℝ ∞
      (fun x : PlaneCoord => (![(Real.pi - (Complex.log (-planeToC x)).im) / (2 * Real.pi),
        -(Complex.log (-planeToC x)).re] : Fin 2 → ℝ))
      (endToDisc '' openTail T) := by
    rw [contDiffOn_pi]
    intro i; fin_cases i
    · exact h0
    · exact h1
  have hfull : ContDiffOn ℝ ∞ endTailInv (endToDisc '' openTail T) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn hpi
  exact hfull.of_le (by exact_mod_cast le_top)

/-! ### 3. Pullback of `L²` and a.e. equality along `endToDisc` -/

lemma ae_comp_endToDisc {r₃ T : ℝ} (hT : Real.exp (-T) < r₃) {g₁ g₂ : PlaneCoord → ℝ}
    (hae : g₁ =ᵐ[volume.restrict (ball 0 r₃)] g₂) :
    (fun y => g₁ (endToDisc y)) =ᵐ[volume.restrict (openTail T)] fun y => g₂ (endToDisc y) := by
  have hsub : endToDisc '' openTail T ⊆ ball 0 r₃ := by
    rintro _ ⟨y, hy, rfl⟩
    rw [mem_ball_zero_iff, norm_endToDisc]
    exact lt_trans (Real.exp_lt_exp.mpr (by linarith [hy.2.2])) hT
  have hae' : g₁ =ᵐ[volume.restrict (endToDisc '' openTail T)] g₂ :=
    ae_restrict_of_ae_restrict_of_subset hsub hae
  have hder : ∀ y ∈ openTail T, HasFDerivWithinAt endToDisc (fderiv ℝ endToDisc y) (openTail T) y :=
    fun y _ => (hasFDerivAt_endToDisc y).fderiv ▸ (hasFDerivAt_endToDisc y).hasFDerivWithinAt
  have hmeas_ne : volume.restrict (endToDisc '' openTail T) {x | g₁ x ≠ g₂ x} = 0 := by
    simpa [Filter.EventuallyEq, ae_iff] using hae'
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hmeas_ne
  have hlint : ∫⁻ y in openTail T,
      ENNReal.ofReal |(fderiv ℝ endToDisc y).det| * N.indicator (fun _ => (1 : ℝ≥0∞)) (endToDisc y) = 0 := by
    rw [← MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
      (isOpen_openTail T).measurableSet hder (injOn_endToDisc_openTail T)
      (N.indicator fun _ => (1 : ℝ≥0∞))]
    rw [lintegral_indicator hN_meas]
    simpa using hN_zero
  have hmeas_ind : Measurable (fun y => ENNReal.ofReal |(fderiv ℝ endToDisc y).det| *
      N.indicator (fun _ => (1 : ℝ≥0∞)) (endToDisc y)) := by
    have hdet_m : Measurable (fun y => ENNReal.ofReal |(fderiv ℝ endToDisc y).det|) := by
      have : (fun y => ENNReal.ofReal |(fderiv ℝ endToDisc y).det|) =
          fun y => ENNReal.ofReal (2 * Real.pi * Real.exp (-2 * y 1)) := by
        funext y; rw [abs_det_fderiv_endToDisc]
      rw [this]
      exact ENNReal.measurable_ofReal.comp
        (continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul (EuclideanSpace.proj (1 : Fin 2)).continuous))).measurable
    exact hdet_m.mul ((measurable_const.indicator hN_meas).comp endToDisc_contDiff.continuous.measurable)
  have hae_zero := (lintegral_eq_zero_iff hmeas_ind).mp hlint
  filter_upwards [hae_zero] with y hy
  by_contra hne
  have hmemN : endToDisc y ∈ N := hN_sub hne
  rw [Set.indicator_of_mem hmemN, mul_one, abs_det_fderiv_endToDisc] at hy
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (2 * Real.pi * Real.exp (-2 * y 1)) :=
    ENNReal.ofReal_pos.mpr (by positivity)
  exact hpos.ne' hy

lemma integrableOn_sq_comp_endToDisc {r₃ T : ℝ} (hT : Real.exp (-T) < r₃)
    {g : PlaneCoord → ℝ} (hg : Memℒp g 2 (volume.restrict (ball 0 r₃))) :
    IntegrableOn (fun y => (g (endToDisc y)) ^ 2 * Real.exp (-2 * y 1)) (openTail T) volume := by
  have hsub : endToDisc '' openTail T ⊆ ball 0 r₃ := by
    rintro _ ⟨y, hy, rfl⟩
    rw [mem_ball_zero_iff, norm_endToDisc]
    exact lt_trans (Real.exp_lt_exp.mpr (by linarith [hy.2.2])) hT
  have hsq : IntegrableOn (fun x => (g x) ^ 2) (ball 0 r₃) volume := hg.integrable_sq
  have hsq_img : IntegrableOn (fun x => (g x) ^ 2) (endToDisc '' openTail T) volume :=
    hsq.mono_set hsub
  let g' : PlaneCoord → ℝ := hg.1.mk g
  have hg'_meas : Measurable g' := hg.1.stronglyMeasurable_mk.measurable
  have hg'_ae : g =ᵐ[volume.restrict (ball 0 r₃)] g' := hg.1.ae_eq_mk
  have hg'_ae_tail := ae_comp_endToDisc hT hg'_ae
  have hfn_ae : (fun y => (g (endToDisc y)) ^ 2 * Real.exp (-2 * y 1)) =ᵐ[volume.restrict (openTail T)]
      fun y => (g' (endToDisc y)) ^ 2 * Real.exp (-2 * y 1) := by
    filter_upwards [hg'_ae_tail] with y hy
    rw [hy]
  refine (integrable_congr hfn_ae).mpr ?_
  have hmeas_fn : Measurable (fun y => (g' (endToDisc y)) ^ 2 * Real.exp (-2 * y 1)) :=
    ((hg'_meas.comp endToDisc_contDiff.continuous.measurable).pow_const 2).mul
      (Real.continuous_exp.comp
        (continuous_const.mul (EuclideanSpace.proj (1 : Fin 2)).continuous)).measurable
  refine ⟨hmeas_fn.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
  have hder : ∀ y ∈ openTail T, HasFDerivWithinAt endToDisc (fderiv ℝ endToDisc y) (openTail T) y :=
    fun y _ => (hasFDerivAt_endToDisc y).fderiv ▸ (hasFDerivAt_endToDisc y).hasFDerivWithinAt
  have hcov := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    (isOpen_openTail T).measurableSet hder (injOn_endToDisc_openTail T)
    (fun x => ENNReal.ofReal ((g' x) ^ 2))
  have hfin_img : ∫⁻ x in endToDisc '' openTail T, ENNReal.ofReal ((g' x) ^ 2) < ⊤ := by
    have hsq' : IntegrableOn (fun x => (g' x) ^ 2) (endToDisc '' openTail T) volume :=
      hsq_img.congr_fun_ae ((ae_restrict_of_ae_restrict_of_subset hsub hg'_ae).mono fun x hx => by
        dsimp only; rw [hx])
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => sq_nonneg _)).mp hsq'.2
  have hmul_eq : ∀ y, ENNReal.ofReal |(fderiv ℝ endToDisc y).det| * ENNReal.ofReal ((g' (endToDisc y)) ^ 2) =
      ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal ((g' (endToDisc y)) ^ 2 * Real.exp (-2 * y 1)) := by
    intro y
    rw [abs_det_fderiv_endToDisc,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  simp_rw [hmul_eq] at hcov
  have hpull : (∫⁻ y in openTail T,
      ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal ((g' (endToDisc y)) ^ 2 * Real.exp (-2 * y 1))) =
      ENNReal.ofReal (2 * Real.pi) *
        ∫⁻ y in openTail T, ENNReal.ofReal ((g' (endToDisc y)) ^ 2 * Real.exp (-2 * y 1)) :=
    lintegral_const_mul _ (ENNReal.measurable_ofReal.comp hmeas_fn)
  rw [hpull] at hcov
  have h2pi_ne : ENNReal.ofReal (2 * Real.pi) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  rw [hcov] at hfin_img
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  rw [htop, ENNReal.mul_top h2pi_ne] at hfin_img
  exact lt_irrefl ⊤ hfin_img

/-! ### 4. Chain rule expansion for `endToDisc` with exact exponential-periodic structure -/

private abbrev ETerm : Type := (PlaneCoord → ℝ) × (ℕ × ℕ)

private def eEval (L : List ETerm) (G : ℕ × ℕ → PlaneCoord → ℝ) : PlaneCoord → ℝ :=
  fun y => (L.map fun t => t.1 y * G t.2 (endToDisc y)).sum

private def eStep (d : Fin 2) : List ETerm → List ETerm
  | [] => []
  | t :: L =>
      (fun y => fderiv ℝ t.1 y (planeDir d), t.2) ::
      (fun y => t.1 y * (fderiv ℝ endToDisc y (planeDir d)) 0, (t.2.1 + 1, t.2.2)) ::
      (fun y => t.1 y * (fderiv ℝ endToDisc y (planeDir d)) 1, (t.2.1, t.2.2 + 1)) ::
      eStep d L

private def eTerms : List (Fin 2) → List ETerm
  | [] => [(fun _ => 1, (0, 0))]
  | d :: w => eStep d (eTerms w)

private lemma eStep_mem (d : Fin 2) (L : List ETerm) (s : ETerm) (hs : s ∈ eStep d L) :
    ∃ t ∈ L,
      s = (fun y => fderiv ℝ t.1 y (planeDir d), t.2) ∨
      s = (fun y => t.1 y * (fderiv ℝ endToDisc y (planeDir d)) 0, (t.2.1 + 1, t.2.2)) ∨
      s = (fun y => t.1 y * (fderiv ℝ endToDisc y (planeDir d)) 1, (t.2.1, t.2.2 + 1)) := by
  induction L with
  | nil => simp [eStep] at hs
  | cons t L ih =>
    simp only [eStep, List.mem_cons] at hs
    rcases hs with h | h | h | h
    · exact ⟨t, List.mem_cons_self _ _, Or.inl h⟩
    · exact ⟨t, List.mem_cons_self _ _, Or.inr (Or.inl h)⟩
    · exact ⟨t, List.mem_cons_self _ _, Or.inr (Or.inr h)⟩
    · obtain ⟨u, hu, h'⟩ := ih h
      exact ⟨u, List.mem_cons_of_mem _ hu, h'⟩

/-- A coefficient of exponential degree `m` with smooth `1`-periodic angular part. -/
private def IsExpPeriodic (m : ℕ) (a : PlaneCoord → ℝ) : Prop :=
  ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ θ, g (θ + 1) = g θ) ∧
    ∀ y : PlaneCoord, a y = Real.exp (-(m : ℝ) * y 1) * g (y 0)

private lemma isExpPeriodic_contDiff {m : ℕ} {a : PlaneCoord → ℝ} (ha : IsExpPeriodic m a) :
    ContDiff ℝ ∞ a := by
  obtain ⟨g, hg, _, hEq⟩ := ha
  have h1 : ContDiff ℝ ∞ (fun y : PlaneCoord => Real.exp (-(m : ℝ) * y 1)) :=
    Real.contDiff_exp.comp (contDiff_const.mul
      (ContinuousLinearMap.contDiff (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ)))
  have h2 : ContDiff ℝ ∞ (fun y : PlaneCoord => g (y 0)) :=
    hg.comp (ContinuousLinearMap.contDiff (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ))
  have : a = fun y : PlaneCoord => Real.exp (-(m : ℝ) * y 1) * g (y 0) := funext hEq
  rw [this]
  exact h1.mul h2

private lemma isExpPeriodic_fderiv {m : ℕ} {a : PlaneCoord → ℝ} (ha : IsExpPeriodic m a)
    (d : Fin 2) :
    IsExpPeriodic m (fun y => fderiv ℝ a y (planeDir d)) := by
  obtain ⟨g, hg, hper, hEq⟩ := ha
  have ha_eq : a = fun y : PlaneCoord => Real.exp (-(m : ℝ) * y 1) * g (y 0) := funext hEq
  fin_cases d
  · have hdg : ContDiff ℝ ∞ (deriv g) :=
      contDiff_infty.mpr fun n =>
        (contDiff_succ_iff_deriv.mp (contDiff_infty.mp hg (n + 1))).2.2
    refine ⟨deriv g, hdg, fun θ => ?_, fun y => ?_⟩
    · have h1 : HasDerivAt (fun t => g (t + 1)) (deriv g (θ + 1)) θ := by
        have := (hg.differentiable (by norm_num) (θ + 1)).hasDerivAt.comp θ
          ((hasDerivAt_id θ).add_const (1 : ℝ))
        simpa using this
      have h2 : (fun t => g (t + 1)) = g := funext hper
      rw [h2] at h1
      exact h1.deriv.symm
    · rw [ha_eq]
      have hfd1 : HasFDerivAt (fun z : PlaneCoord => Real.exp (-(m : ℝ) * z 1))
          (Real.exp (-(m : ℝ) * y 1) • ((-(m : ℝ)) • (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ))) y := by
        have hlin : HasFDerivAt (fun z : PlaneCoord => -(m : ℝ) * z 1)
            ((-(m : ℝ)) • (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ)) y :=
          (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).hasFDerivAt.const_mul (-(m : ℝ))
        simpa using (Real.hasDerivAt_exp (-(m : ℝ) * y 1)).comp_hasFDerivAt y hlin
      have hfd2 : HasFDerivAt (fun z : PlaneCoord => g (z 0))
          (deriv g (y 0) • (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ)) y := by
        simpa using (hg.differentiable (by norm_num) (y 0)).hasDerivAt.comp_hasFDerivAt y
          (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).hasFDerivAt
      have hmul := hfd1.mul hfd2
      dsimp only
      rw [hmul.fderiv]
      simp [planeDir, EuclideanSpace.single_apply]
  · refine ⟨fun θ => -(m : ℝ) * g θ, contDiff_const.mul hg, fun θ => by dsimp only; rw [hper], fun y => ?_⟩
    rw [ha_eq]
    have hfd1 : HasFDerivAt (fun z : PlaneCoord => Real.exp (-(m : ℝ) * z 1))
        (Real.exp (-(m : ℝ) * y 1) • ((-(m : ℝ)) • (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ))) y := by
      have hlin : HasFDerivAt (fun z : PlaneCoord => -(m : ℝ) * z 1)
          ((-(m : ℝ)) • (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ)) y :=
        (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).hasFDerivAt.const_mul (-(m : ℝ))
      simpa using (Real.hasDerivAt_exp (-(m : ℝ) * y 1)).comp_hasFDerivAt y hlin
    have hfd2 : HasFDerivAt (fun z : PlaneCoord => g (z 0))
        (deriv g (y 0) • (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ)) y := by
      simpa using (hg.differentiable (by norm_num) (y 0)).hasDerivAt.comp_hasFDerivAt y
        (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).hasFDerivAt
    have hmul := hfd1.mul hfd2
    dsimp only
    rw [hmul.fderiv]
    simp [planeDir, EuclideanSpace.single_apply]
    ring

private lemma isExpPeriodic_fderiv_endToDisc (d j : Fin 2) :
    IsExpPeriodic 1 (fun y => (fderiv ℝ endToDisc y (planeDir d)) j) := by
  fin_cases d <;> fin_cases j
  · refine ⟨fun θ => -(2 * Real.pi) * Real.sin (2 * Real.pi * θ),
      contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)),
      fun θ => ?_, fun y => by simpa using (fderiv_endToDisc_coords y).1⟩
    dsimp only
    have : 2 * Real.pi * (θ + 1) = 2 * Real.pi * θ + 2 * Real.pi := by ring
    rw [this, Real.sin_add_two_pi]
  · refine ⟨fun θ => -(2 * Real.pi) * Real.cos (2 * Real.pi * θ),
      contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)),
      fun θ => ?_, fun y => by simpa using (fderiv_endToDisc_coords y).2.1⟩
    dsimp only
    have : 2 * Real.pi * (θ + 1) = 2 * Real.pi * θ + 2 * Real.pi := by ring
    rw [this, Real.cos_add_two_pi]
  · refine ⟨fun θ => -Real.cos (2 * Real.pi * θ),
      (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).neg,
      fun θ => ?_, fun y => by simpa using (fderiv_endToDisc_coords y).2.2.1⟩
    dsimp only
    have : 2 * Real.pi * (θ + 1) = 2 * Real.pi * θ + 2 * Real.pi := by ring
    rw [this, Real.cos_add_two_pi]
  · refine ⟨fun θ => Real.sin (2 * Real.pi * θ),
      Real.contDiff_sin.comp (contDiff_const.mul contDiff_id),
      fun θ => ?_, fun y => by simpa using (fderiv_endToDisc_coords y).2.2.2⟩
    dsimp only
    have : 2 * Real.pi * (θ + 1) = 2 * Real.pi * θ + 2 * Real.pi := by ring
    rw [this, Real.sin_add_two_pi]

private lemma isExpPeriodic_mul {m₁ m₂ : ℕ} {a₁ a₂ : PlaneCoord → ℝ}
    (h₁ : IsExpPeriodic m₁ a₁) (h₂ : IsExpPeriodic m₂ a₂) :
    IsExpPeriodic (m₁ + m₂) (fun y => a₁ y * a₂ y) := by
  obtain ⟨g₁, hg₁, hp₁, he₁⟩ := h₁
  obtain ⟨g₂, hg₂, hp₂, he₂⟩ := h₂
  refine ⟨fun θ => g₁ θ * g₂ θ, hg₁.mul hg₂, fun θ => by dsimp only; rw [hp₁, hp₂], fun y => ?_⟩
  dsimp only
  rw [he₁ y, he₂ y]
  push_cast
  have hexp : Real.exp (-((m₁ : ℝ) + (m₂ : ℝ)) * y 1) =
      Real.exp (-(m₁ : ℝ) * y 1) * Real.exp (-(m₂ : ℝ) * y 1) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]; ring

private lemma isExpPeriodic_bound {m : ℕ} {a : PlaneCoord → ℝ} (ha : IsExpPeriodic m a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : PlaneCoord, |a y| ≤ C * Real.exp (-(m : ℝ) * y 1) := by
  obtain ⟨g, hg, hper, hEq⟩ := ha
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hg.continuous.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun y => ?_⟩
  rw [hEq y, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have hper_int : ∀ (k : ℤ) (θ : ℝ), g (θ + k) = g θ := by
    intro k
    induction k using Int.induction_on with
    | hz => intro θ; simp
    | hp n ih =>
      intro θ
      have h1 : θ + ((↑n + 1 : ℤ) : ℝ) = (θ + (n : ℝ)) + 1 := by push_cast; ring
      rw [h1, hper]
      simpa using ih θ
    | hn n ih =>
      intro θ
      have h1 : θ + ((-↑n - 1 : ℤ) : ℝ) + 1 = θ + ((-↑n : ℤ) : ℝ) := by push_cast; ring
      rw [← hper (θ + ((-↑n - 1 : ℤ) : ℝ)), h1]
      exact ih θ
  set θ₀ : ℝ := y 0 - (⌊y 0⌋ : ℝ)
  have hθ₀ : θ₀ ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have hgy : g (y 0) = g θ₀ := by
    have : y 0 = θ₀ + (⌊y 0⌋ : ℤ) := by simp [θ₀]
    rw [this, hper_int]
  rw [hgy, ← Real.norm_eq_abs]
  exact (hM θ₀ hθ₀).trans (le_max_left _ _)

private lemma eTerms_props (w : List (Fin 2)) :
    ∀ t ∈ eTerms w,
      t.2.1 + t.2.2 ≤ w.length ∧
      IsExpPeriodic (t.2.1 + t.2.2) t.1 ∧
      (w ≠ [] → t.2.1 + t.2.2 = 0 → ∀ y, t.1 y = 0) := by
  induction w with
  | nil =>
    intro t ht
    simp only [eTerms, List.mem_singleton] at ht
    subst ht
    refine ⟨le_rfl, ⟨fun _ => 1, contDiff_const, fun _ => rfl, fun y => by simp⟩,
      fun h => absurd rfl h⟩
  | cons d w ih =>
    intro s hs
    obtain ⟨t, ht, hcase⟩ := eStep_mem d _ s hs
    obtain ⟨hord, hexp, hzero⟩ := ih t ht
    rw [List.length_cons]
    rcases hcase with rfl | rfl | rfl
    · refine ⟨by show t.2.1 + t.2.2 ≤ _; omega, isExpPeriodic_fderiv hexp d, fun _ hm0 y => ?_⟩
      by_cases hw : w = []
      · subst hw
        simp only [eTerms, List.mem_singleton] at ht
        subst ht
        simp [fderiv_const]
      · have h0 : t.1 = fun _ => 0 := funext (hzero hw hm0)
        rw [h0]
        simp [fderiv_const]
    · refine ⟨by show t.2.1 + 1 + t.2.2 ≤ _; omega, ?_, fun _ hm0 => by simp at hm0⟩
      have hm : (t.2.1 + 1) + t.2.2 = (t.2.1 + t.2.2) + 1 := by omega
      rw [hm]
      exact isExpPeriodic_mul hexp (isExpPeriodic_fderiv_endToDisc d 0)
    · refine ⟨by show t.2.1 + (t.2.2 + 1) ≤ _; omega, ?_, fun _ hm0 => by simp at hm0⟩
      have hm : t.2.1 + (t.2.2 + 1) = (t.2.1 + t.2.2) + 1 := by omega
      rw [hm]
      exact isExpPeriodic_mul hexp (isExpPeriodic_fderiv_endToDisc d 1)

/-! ### 5. Weak derivative chain rule on `openTail T` -/

private lemma chartWeakDeriv_zero_open (U : Set PlaneCoord) (v : PlaneCoord) :
    chartWeakDeriv U v (fun _ => 0) (fun _ => 0) := by
  have hz : LocallyIntegrableOn (fun _ : PlaneCoord => (0 : ℝ)) U volume :=
    (locallyIntegrable_const (0 : ℝ)).locallyIntegrableOn U
  exact ⟨hz, hz, fun _ _ => by simp⟩

private lemma chartWeakDeriv_add_open {U : Set PlaneCoord} {v : PlaneCoord}
    {f g F G : PlaneCoord → ℝ} (hf : chartWeakDeriv U v f F) (hg : chartWeakDeriv U v g G) :
    chartWeakDeriv U v (fun y => f y + g y) (fun y => F y + G y) := by
  refine ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, fun φ hφ => ?_⟩
  have h1 : IntegrableOn (fun y => f y * fderiv ℝ φ y v) U volume := by
    have hK := hf.1.integrableOn_compact_subset hφ.2.2 hφ.2.1
    have hd : Continuous (fun y => fderiv ℝ φ y v) :=
      ((hφ.1 1).continuous_fderiv (by norm_num)).clm_apply continuous_const
    have hsupp : Function.support (fun y => f y * fderiv ℝ φ y v) ⊆ tsupport φ := fun y hy => by
      by_contra h
      have h0 : φ =ᶠ[𝓝 y] fun _ => (0 : ℝ) := not_mem_tsupport_iff_eventuallyEq.mp h
      have : fderiv ℝ φ y v = 0 := by rw [h0.fderiv_eq, fderiv_const_apply]; rfl
      exact hy (by simp [this])
    exact ((integrableOn_iff_integrable_of_support_subset hsupp).mp
      (hK.mul_continuousOn hd.continuousOn hφ.2.1)).integrableOn
  have h2 : IntegrableOn (fun y => g y * fderiv ℝ φ y v) U volume := by
    have hK := hg.1.integrableOn_compact_subset hφ.2.2 hφ.2.1
    have hd : Continuous (fun y => fderiv ℝ φ y v) :=
      ((hφ.1 1).continuous_fderiv (by norm_num)).clm_apply continuous_const
    have hsupp : Function.support (fun y => g y * fderiv ℝ φ y v) ⊆ tsupport φ := fun y hy => by
      by_contra h
      have h0 : φ =ᶠ[𝓝 y] fun _ => (0 : ℝ) := not_mem_tsupport_iff_eventuallyEq.mp h
      have : fderiv ℝ φ y v = 0 := by rw [h0.fderiv_eq, fderiv_const_apply]; rfl
      exact hy (by simp [this])
    exact ((integrableOn_iff_integrable_of_support_subset hsupp).mp
      (hK.mul_continuousOn hd.continuousOn hφ.2.1)).integrableOn
  have h3 : IntegrableOn (fun y => F y * φ y) U volume := by
    have hK := hf.2.1.integrableOn_compact_subset hφ.2.2 hφ.2.1
    have hsupp : Function.support (fun y => F y * φ y) ⊆ tsupport φ := fun y hy =>
      subset_tsupport φ (right_ne_zero_of_mul hy)
    exact ((integrableOn_iff_integrable_of_support_subset hsupp).mp
      (hK.mul_continuousOn (hφ.1 0).continuous.continuousOn hφ.2.1)).integrableOn
  have h4 : IntegrableOn (fun y => G y * φ y) U volume := by
    have hK := hg.2.1.integrableOn_compact_subset hφ.2.2 hφ.2.1
    have hsupp : Function.support (fun y => G y * φ y) ⊆ tsupport φ := fun y hy =>
      subset_tsupport φ (right_ne_zero_of_mul hy)
    exact ((integrableOn_iff_integrable_of_support_subset hsupp).mp
      (hK.mul_continuousOn (hφ.1 0).continuous.continuousOn hφ.2.1)).integrableOn
  simp only [add_mul]
  rw [integral_add h1 h2, integral_add h3 h4, hf.2.2 φ hφ, hg.2.2 φ hφ, neg_add]

private lemma weakPullback_endToDisc {r₂ r₃ T : ℝ} (_hr₃ : 0 < r₃) (hr₂₃ : r₃ < r₂)
    (hT : Real.exp (-T) < r₃)
    {g : PlaneCoord → ℝ} {g₀ g₁ : PlaneCoord → ℝ}
    (hg : Memℒp g 2 (volume.restrict (ball 0 r₃)))
    (hd0 : chartWeakDeriv (ball 0 r₃) (planeDir 0) g g₀ ∧ Memℒp g₀ 2 (volume.restrict (ball 0 r₃)))
    (hd1 : chartWeakDeriv (ball 0 r₃) (planeDir 1) g g₁ ∧ Memℒp g₁ 2 (volume.restrict (ball 0 r₃)))
    (d : Fin 2) :
    chartWeakDeriv (openTail T) (planeDir d) (fun y => g (endToDisc y))
      (fun y => (fderiv ℝ endToDisc y (planeDir d)) 0 * g₀ (endToDisc y) +
        (fderiv ℝ endToDisc y (planeDir d)) 1 * g₁ (endToDisc y)) := by
  refine localDeriv (isOpen_openTail T) fun W => ?_
  have hV'rc : IsChartRelCompact (ball (0 : PlaneCoord) r₃) (ball 0 r₂) :=
    ⟨(isCompact_closedBall 0 r₃).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall,
      closure_ball_subset_closedBall.trans (closedBall_subset_ball hr₂₃)⟩
  have hmaps_U : MapsTo endToDisc (openTail T) (ball 0 r₂) := fun y hy => by
    rw [mem_ball_zero_iff, norm_endToDisc]
    exact lt_trans (lt_trans (Real.exp_lt_exp.mpr (by linarith [hy.2.2])) hT) hr₂₃
  have hmaps_W : MapsTo endToDisc (closure W.val) (ball 0 r₃) := fun y hy => by
    have hyT : y ∈ openTail T := W.property.2.2 hy
    rw [mem_ball_zero_iff, norm_endToDisc]
    exact lt_trans (Real.exp_lt_exp.mpr (by linarith [hyT.2.2])) hT
  have hwp := weakPullback (openTail T) (ball 0 r₂) (isOpen_openTail T) isOpen_ball
    endToDisc (fun r => (endToDisc_contDiff.of_le (by exact_mod_cast le_top)).contDiffOn)
    hmaps_U (hasSmoothChartInverse_endToDisc T)
    W.val W.property.1 W.property.2 (ball 0 r₃) isOpen_ball hV'rc hmaps_W
    2 ⟨by norm_num, by norm_num⟩ g (fun i => if i = 0 then g₀ else g₁) hg
    (fun i => by fin_cases i; exact hd0; exact hd1) (planeDir d)
  simpa [Fin.sum_univ_two] using hwp

private lemma eWeak {T : ℝ} {d : Fin 2} {G : ℕ × ℕ → PlaneCoord → ℝ} (L : List ETerm)
    (hs : ∀ t ∈ L, ∀ r : ℕ, ContDiffOn ℝ r t.1 (openTail T))
    (hG : ∀ t ∈ L, chartWeakDeriv (openTail T) (planeDir d) (fun y => G t.2 (endToDisc y))
      (fun y => (fderiv ℝ endToDisc y (planeDir d)) 0 * G (t.2.1 + 1, t.2.2) (endToDisc y) +
        (fderiv ℝ endToDisc y (planeDir d)) 1 * G (t.2.1, t.2.2 + 1) (endToDisc y))) :
    chartWeakDeriv (openTail T) (planeDir d) (eEval L G) (eEval (eStep d L) G) := by
  induction L with
  | nil => exact chartWeakDeriv_zero_open (openTail T) (planeDir d)
  | cons t L ih =>
    have h1 := weakMultiplier (openTail T) (isOpen_openTail T) (planeDir d)
      t.1 (fun y => G t.2 (endToDisc y)) _
      (hs t (List.mem_cons_self _ _)) (hG t (List.mem_cons_self _ _))
    have h2 := ih (fun u hu => hs u (List.mem_cons_of_mem _ hu))
      (fun u hu => hG u (List.mem_cons_of_mem _ hu))
    have hadd := chartWeakDeriv_add_open h1 h2
    have e1 : (fun y => t.1 y * G t.2 (endToDisc y) + eEval L G y) = eEval (t :: L) G := by
      funext y; simp [eEval]
    have e2 : (fun y => t.1 y * ((fderiv ℝ endToDisc y (planeDir d)) 0 * G (t.2.1 + 1, t.2.2) (endToDisc y) +
        (fderiv ℝ endToDisc y (planeDir d)) 1 * G (t.2.1, t.2.2 + 1) (endToDisc y)) +
        G t.2 (endToDisc y) * fderiv ℝ t.1 y (planeDir d) + eEval (eStep d L) G y) =
        eEval (eStep d (t :: L)) G := by
      funext y; simp [eEval, eStep]; ring
    rwa [e1, e2] at hadd

private lemma jet_partials {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ}
    {f₀ : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ}
    (hG : HasChartWeakJet U k 2 f₀ G) :
    ∀ a b : ℕ, a + b + 1 ≤ k →
      chartWeakDeriv U (planeDir 0) (G (a, b)) (G (a + 1, b)) ∧
      chartWeakDeriv U (planeDir 1) (G (a, b)) (G (a, b + 1)) := by
  have hmem : ∀ a b : ℕ, a + b ≤ k → (a, b) ∈ chartMultiIndices k := fun a b h => by
    simp [chartMultiIndices]; omega
  have hstep : ∀ {v : PlaneCoord} {m m' : ℕ × ℕ},
      m ∈ chartMultiIndices k → m' ∈ chartMultiIndices k →
      chartDirectionWord m' = v :: chartDirectionWord m →
      chartWeakDeriv U v (G m) (G m') := by
    intro v m m' hm hm' hw
    obtain ⟨ha, hap⟩ := hG m hm
    obtain ⟨hb, _⟩ := hG m' hm'
    unfold chartWeakDerivMulti at ha hb
    rw [hw] at hb
    obtain ⟨c, hc, hd⟩ := hb
    have e := weakWordUnique_ae U hU _ f₀ f₀ (G m) c EventuallyEq.rfl ha hc
    refine ⟨locallyIntegrableOn_of_locallyIntegrable_restrict (hap.locallyIntegrable (by norm_num)),
      hd.2.1, fun φ hφ => ?_⟩
    rw [← hd.2.2 φ hφ]
    exact integral_congr_ae (e.mono fun x hx => by dsimp only; rw [hx])
  have hx : ∀ a b : ℕ, a + b + 1 ≤ k →
      chartWeakDeriv U (planeDir 0) (G (a, b)) (G (a + 1, b)) := fun a b h =>
    hstep (hmem a b (by omega)) (hmem (a + 1) b (by omega)) (by simp [chartDirectionWord, List.replicate_succ])
  have hcomm : ∀ {v w : PlaneCoord} {h g h' q : PlaneCoord → ℝ},
      chartWeakDeriv U v h g → chartWeakDeriv U w h h' → chartWeakDeriv U v h' q →
      chartWeakDeriv U w g q := by
    intro v w h g h' q ha hb hc
    have htest : ∀ {φ : PlaneCoord → ℝ} (hφ : IsChartTestFunction U φ) (u : PlaneCoord),
        IsChartTestFunction U (fun x => fderiv ℝ φ x u) := fun {φ} hφ u => by
      have hs : tsupport (fun x => fderiv ℝ φ x u) ⊆ tsupport φ :=
        closure_minimal (fun x hx => support_fderiv_subset ℝ fun hz => hx (by simp [hz])) isClosed_closure
      refine ⟨fun m => ((hφ.1 (m + 1)).fderiv_right (by exact_mod_cast le_rfl)).clm_apply contDiff_const,
        hφ.2.1.of_isClosed_subset isClosed_closure hs, hs.trans hφ.2.2⟩
    refine ⟨ha.2.1, hc.2.1, fun φ hφ => ?_⟩
    have h1 := ha.2.2 _ (htest hφ w)
    have h2 := hb.2.2 _ (htest hφ v)
    have h3 := hc.2.2 φ hφ
    have hsymm : ∀ x, fderiv ℝ (fun y => fderiv ℝ φ y w) x v =
        fderiv ℝ (fun y => fderiv ℝ φ y v) x w := by
      intro x
      have h1' : ∀ y, HasFDerivAt φ (fderiv ℝ φ y) y := fun y =>
        ((hφ.1 1).differentiable le_rfl y).hasFDerivAt
      have hd : ContDiff ℝ 1 (fderiv ℝ φ) := (hφ.1 2).fderiv_right (by exact_mod_cast le_rfl)
      have h2' : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) x) x :=
        (hd.differentiable le_rfl x).hasFDerivAt
      have he : ∀ u : PlaneCoord, fderiv ℝ (fun y => fderiv ℝ φ y u) x =
          (fderiv ℝ (fderiv ℝ φ) x).flip u := fun u => by
        have h := h2'.clm_apply (hasFDerivAt_const u x)
        rw [h.fderiv, ContinuousLinearMap.comp_zero, zero_add]
      rw [he w, he v, ContinuousLinearMap.flip_apply, ContinuousLinearMap.flip_apply]
      exact second_derivative_symmetric h1' h2' v w
    have e : (fun x => h x * fderiv ℝ (fun y => fderiv ℝ φ y w) x v) =
        fun x => h x * fderiv ℝ (fun y => fderiv ℝ φ y v) x w :=
      funext fun x => by rw [hsymm x]
    rw [e] at h1
    linarith
  intro a b h
  refine ⟨hx a b h, ?_⟩
  induction a generalizing b with
  | zero =>
    exact hstep (hmem 0 b (by omega)) (hmem 0 (b + 1) (by omega))
      (by simp [chartDirectionWord, List.replicate_succ])
  | succ a ih =>
    exact hcomm (hx a b (by omega)) (ih b (by omega)) (hx a (b + 1) (by omega))

private lemma eTerms_chartWeakDerivWord {r₂ r₃ T : ℝ} (hr₃ : 0 < r₃) (hr₂₃ : r₃ < r₂)
    (hT : Real.exp (-T) < r₃) {k : ℕ} {f₀ : PlaneCoord → ℝ}
    {G : ℕ × ℕ → PlaneCoord → ℝ} (hG : HasChartWeakJet (ball 0 r₃) k 2 f₀ G) :
    ∀ w : List (Fin 2), w.length ≤ k →
      chartWeakDerivWord (openTail T) (w.map planeDir) (fun y => f₀ (endToDisc y)) (eEval (eTerms w) G) := by
  have hpart := jet_partials isOpen_ball hG
  have hmem : ∀ a b : ℕ, a + b ≤ k → (a, b) ∈ chartMultiIndices k := fun a b h => by
    simp [chartMultiIndices]; omega
  intro w
  induction w with
  | nil =>
    intro _
    have hae0 : f₀ =ᵐ[volume.restrict (ball 0 r₃)] G (0, 0) :=
      (hG (0, 0) (hmem 0 0 (Nat.zero_le _))).1
    have hae_tail := ae_comp_endToDisc hT hae0
    refine hae_tail.mono fun y hy => ?_
    simp [eEval, eTerms, hy]
  | cons d w ih =>
    intro hw
    have hw' : w.length ≤ k := Nat.le_of_succ_le hw
    refine ⟨eEval (eTerms w) G, ih hw', ?_⟩
    refine eWeak (eTerms w) (fun t ht r => ((isExpPeriodic_contDiff (eTerms_props w t ht).2.1).of_le
      (by exact_mod_cast le_top)).contDiffOn) fun t ht => ?_
    have hord : t.2.1 + t.2.2 + 1 ≤ k := by
      have := (eTerms_props w t ht).1
      rw [List.length_cons] at hw
      omega
    have h0 := (hpart t.2.1 t.2.2 hord).1
    have h1 := (hpart t.2.1 t.2.2 hord).2
    exact weakPullback_endToDisc hr₃ hr₂₃ hT
      (hG t.2 (hmem t.2.1 t.2.2 (by omega))).2
      ⟨h0, (hG (t.2.1 + 1, t.2.2) (hmem (t.2.1 + 1) t.2.2 (by omega))).2⟩
      ⟨h1, (hG (t.2.1, t.2.2 + 1) (hmem t.2.1 (t.2.2 + 1) (by omega))).2⟩
      d

/-! ### 6. Main theorems for `EndPullback` -/

/-- If `f` agrees with `F ∘ endToDisc` on `{y | T < y 1}` and `F` is continuous on `ball 0 r₂`
(`r₂ > 0`), then `F 0` is the constant mode of `f` on `PieceKind.bubbleEnd`. -/
lemma bubbleEnd_isConstant_of_endToDisc {ι : Type} [Fintype ι]
    {r₂ T : ℝ} (hr₂ : 0 < r₂) {F f : PlaneCoord → ι → ℝ}
    (hFc : ContinuousOn F (ball 0 r₂))
    (heq : ∀ y : PlaneCoord, T < y 1 → f y = F (endToDisc y)) :
    PieceKind.bubbleEnd.IsConstant f (F 0) := by
  intro ε hε
  have hcont0 : ContinuousAt F 0 := hFc.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr₂))
  obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.continuousAt_iff.mp hcont0 ε hε
  refine ⟨max (T + 1) (-Real.log ρ + 1), fun y _ hyR => ?_⟩
  have hyT : T < y 1 := by linarith [le_max_left (T + 1) (-Real.log ρ + 1)]
  rw [heq y hyT]
  have hlt : ‖endToDisc y‖ < ρ := by
    rw [norm_endToDisc]
    have hlog : -Real.log ρ < y 1 := by linarith [le_max_right (T + 1) (-Real.log ρ + 1)]
    have : Real.exp (-y 1) < Real.exp (Real.log ρ) := Real.exp_lt_exp.mpr (by linarith)
    rwa [Real.exp_log hρ_pos] at this
  have hd : dist (F (endToDisc y)) (F 0) < ε := hρ (by simpa [dist_zero_right] using hlt)
  simpa [dist_eq_norm] using hd

private lemma hasCovWord_to_chartWeakDerivWord {ι : Type} [Fintype ι]
    {U : Set PlaneCoord} {f g : PlaneCoord → ι → ℝ} :
    ∀ (w : List (Fin 2)), chartWeakCovWord U 0 w f g →
      ∀ i : ι, chartWeakDerivWord U (w.map planeDir) (fun y => f y i) (fun y => g y i)
  | [], h, i => h.mono fun _ hy => congrFun hy i
  | _ :: w, ⟨h, hw, hd⟩, i =>
    ⟨fun y => h y i, hasCovWord_to_chartWeakDerivWord w hw i, (cov_iff.1 hd) i⟩

/-- Weighted tail integrability of `jE k H * exp (2 δ y 1)` on `tailBox T = [0, 1) × [T, ∞)`. -/
theorem integrableOn_weighted_tailBox {ι : Type} [Fintype ι]
    {k : ℕ} (hk : 3 ≤ k) {δ r₂ r₃ T : ℝ}
    (hδ1 : δ < 1) (hr₃ : 0 < r₃) (hr₂₃ : r₃ < r₂) (hT0 : 0 < T) (hT : Real.exp (-T) < r₃)
    {F f : PlaneCoord → ι → ℝ}
    (hF : IsChartSobolevVec (ball 0 r₂) k 2 F)
    (hFc : ContinuousOn F (ball 0 r₂))
    (heq : ∀ y : PlaneCoord, T < y 1 → f y = F (endToDisc y))
    {H : List (Fin 2) → PlaneCoord → ι → ℝ}
    (hH : HasCovJet PieceKind.bubbleEnd.region.strip 0 k (fun y => f y - F 0) H) :
    IntegrableOn (fun y => jE k H y * Real.exp (2 * δ * y 1)) (tailBox T) volume := by
  refine Integrable.mono_measure ?_ (measure_tailBox_le_openTail T)
  have hopenT : IsOpen (openTail T) := isOpen_openTail T
  have htail_sub_strip : openTail T ⊆ PieceKind.bubbleEnd.region.strip := fun y hy => by
    show (0 : ℝ) < y 1
    linarith [hy.2.2]
  have hF_c1 : ∀ i : ι, ContDiffOn ℝ (1 : ℕ) (fun x => F x i) (ball 0 r₂) := fun i =>
    contDiffOn_of_isChartSobolev_two isOpen_ball (by omega : 1 + 2 ≤ k) (hF i)
      ((continuous_apply i).comp_continuousOn hFc)
  have hF_r₃ : ∀ i : ι, IsChartSobolev (ball 0 r₃) k 2 (fun x => F x i) := fun i =>
    restrictChart isOpen_ball isOpen_ball (ball_subset_ball hr₂₃.le) (hF i)
  have hrew : (fun y => jE k H y * Real.exp (2 * δ * y 1)) =
      fun y => ∑ w : Word k, ∑ i : ι, (H w.1 y i) ^ 2 * Real.exp (2 * δ * y 1) := by
    funext y
    simp only [jE, frameNormSq, Finset.sum_mul]
  rw [hrew]
  refine integrable_finset_sum Finset.univ fun w _ =>
    integrable_finset_sum Finset.univ fun i _ => ?_
  by_cases hw_nil : w.1 = []
  · have hae0 : (fun y => H w.1 y i) =ᵐ[volume.restrict (openTail T)]
        fun y => F (endToDisc y) i - F 0 i := by
      have hcov0 := restrictWord PieceKind.bubbleEnd.region.isOpen_strip hopenT htail_sub_strip
        (hH w.1 w.2)
      rw [hw_nil] at hcov0
      have hcomp := (hcov0.symm).mono fun y hy => congrFun hy i
      filter_upwards [hcomp, ae_restrict_mem hopenT.measurableSet] with y hy hyT
      rw [hw_nil, hy]
      simp [heq y hyT.2.2]
    have hae_sq : (fun y => (H w.1 y i) ^ 2 * Real.exp (2 * δ * y 1)) =ᵐ[volume.restrict (openTail T)]
        fun y => (F (endToDisc y) i - F 0 i) ^ 2 * Real.exp (2 * δ * y 1) :=
      hae0.mono fun y hy => by dsimp only at hy ⊢; rw [hy]
    refine (integrable_congr hae_sq).mpr ?_
    have hfd_cont : ContinuousOn (fun x => fderiv ℝ (fun z => F z i) x) (ball 0 r₂) :=
      (hF_c1 i).continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : PlaneCoord) r₃).exists_bound_of_continuousOn
      (hfd_cont.mono (closedBall_subset_ball hr₂₃))
    set L : ℝ := max M 0
    have hlip : ∀ x ∈ closedBall (0 : PlaneCoord) r₃, |F x i - F 0 i| ≤ L * ‖x‖ := by
      intro x hx
      have hdiff : ∀ z ∈ closedBall (0 : PlaneCoord) r₃,
          DifferentiableAt ℝ (fun u => F u i) z := fun z hz =>
        ((hF_c1 i).contDiffAt (isOpen_ball.mem_nhds (closedBall_subset_ball hr₂₃ hz))).differentiableAt
          (by norm_num)
      have hbound : ∀ z ∈ closedBall (0 : PlaneCoord) r₃,
          ‖fderiv ℝ (fun u => F u i) z‖ ≤ L := fun z hz =>
        (hM z hz).trans (le_max_left _ _)
      have h0mem : (0 : PlaneCoord) ∈ closedBall 0 r₃ := mem_closedBall_self hr₃.le
      have hmv := (convex_closedBall (0 : PlaneCoord) r₃).norm_image_sub_le_of_norm_fderiv_le
        hdiff hbound h0mem hx
      simpa [Real.norm_eq_abs, sub_zero] using hmv
    have hdom : IntegrableOn (fun y => L ^ 2 * Real.exp (-(2 * (1 - δ)) * y 1)) (openTail T) volume :=
      (integrableOn_exp_openTail (by linarith : 0 < 2 * (1 - δ)) T).const_mul (L ^ 2)
    have hmeas : AEStronglyMeasurable
        (fun y => (F (endToDisc y) i - F 0 i) ^ 2 * Real.exp (2 * δ * y 1))
        (volume.restrict (openTail T)) := by
      have hF_end_cont : ContinuousOn (fun y => F (endToDisc y) i) (openTail T) :=
        ((continuous_apply i).comp_continuousOn hFc).comp endToDisc_contDiff.continuous.continuousOn
          fun y hy => by
            rw [mem_ball_zero_iff, norm_endToDisc]
            exact lt_trans (lt_trans (Real.exp_lt_exp.mpr (by linarith [hy.2.2])) hT) hr₂₃
      exact ((hF_end_cont.sub continuousOn_const).pow 2).mul
        (Real.continuous_exp.comp
          (continuous_const.mul (EuclideanSpace.proj (1 : Fin 2)).continuous)).continuousOn
        |>.aestronglyMeasurable hopenT.measurableSet
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem hopenT.measurableSet] with y hy
    have hy_mem : endToDisc y ∈ closedBall (0 : PlaneCoord) r₃ := by
      rw [mem_closedBall_zero_iff, norm_endToDisc]
      exact (lt_trans (Real.exp_lt_exp.mpr (by linarith [hy.2.2])) hT).le
    have h1 := hlip (endToDisc y) hy_mem
    rw [norm_endToDisc] at h1
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
    have hsq : (F (endToDisc y) i - F 0 i) ^ 2 ≤ (L * Real.exp (-y 1)) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    calc (F (endToDisc y) i - F 0 i) ^ 2 * Real.exp (2 * δ * y 1)
        ≤ (L * Real.exp (-y 1)) ^ 2 * Real.exp (2 * δ * y 1) :=
          mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
      _ = L ^ 2 * Real.exp (-(2 * (1 - δ)) * y 1) := by
          rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
          congr 2; push_cast; ring
  · obtain ⟨G, hG⟩ := hF_r₃ i
    have hwd_H : chartWeakDerivWord (openTail T) (w.1.map planeDir)
        (fun y => F (endToDisc y) i) (fun y => H w.1 y i) := by
      have hcov_sub : chartWeakCovWord (openTail T) 0 w.1 (fun y => f y - F 0) (H w.1) :=
        restrictWord PieceKind.bubbleEnd.region.isOpen_strip hopenT htail_sub_strip (hH w.1 w.2)
      have hcov_f : chartWeakCovWord (openTail T) 0 w.1 f (H w.1) := by
        have hsum := word_add hopenT w.1 hcov_sub (word_const hopenT (F 0) w.1)
        have hf_eq : (fun y m => (f y - F 0) m + F 0 m) = f := by
          funext y m; simp
        have hH_eq : (fun y m => H w.1 y m + (if w.1 = [] then F 0 else 0) m) = H w.1 := by
          funext y m; simp [hw_nil]
        rwa [hf_eq, hH_eq] at hsum
      have hcov_F : chartWeakCovWord (openTail T) 0 w.1 (fun y => F (endToDisc y)) (H w.1) := by
        refine word_congr w.1 hcov_f ?_ EventuallyEq.rfl
        filter_upwards [ae_restrict_mem hopenT.measurableSet] with y hy
        exact heq y hy.2.2
      exact hasCovWord_to_chartWeakDerivWord w.1 hcov_F i
    have hwd_E := eTerms_chartWeakDerivWord hr₃ hr₂₃ hT hG w.1 w.2
    have hae_H : (fun y => H w.1 y i) =ᵐ[volume.restrict (openTail T)] eEval (eTerms w.1) G :=
      weakWordUnique_ae (openTail T) hopenT (w.1.map planeDir) _ _ _ _ EventuallyEq.rfl hwd_H hwd_E
    have hae_sq : (fun y => (H w.1 y i) ^ 2 * Real.exp (2 * δ * y 1)) =ᵐ[volume.restrict (openTail T)]
        fun y => (eEval (eTerms w.1) G y) ^ 2 * Real.exp (2 * δ * y 1) :=
      hae_H.mono fun y hy => by dsimp only at hy ⊢; rw [hy]
    refine (integrable_congr hae_sq).mpr ?_
    set L := eTerms w.1
    have hlist_sq : ∀ (M : List ETerm) (y : PlaneCoord),
        (eEval M G y) ^ 2 ≤ (M.length : ℝ) * (M.map fun t => (t.1 y * G t.2 (endToDisc y)) ^ 2).sum := by
      intro M y
      induction M with
      | nil => simp [eEval]
      | cons t M ih =>
        simp only [eEval, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        by_cases hM : M.length = 0
        · have hM' : M = [] := List.eq_nil_of_length_eq_zero hM
          subst hM'
          simp
        · have hMpos : (0 : ℝ) < (M.length : ℝ) := by positivity
          have hcs : (t.1 y * G t.2 (endToDisc y) + eEval M G y) ^ 2 ≤
              (1 + (M.length : ℝ)) * ((t.1 y * G t.2 (endToDisc y)) ^ 2 +
                (eEval M G y) ^ 2 / (M.length : ℝ)) := by
            have hnn : 0 ≤ ((M.length : ℝ) * (t.1 y * G t.2 (endToDisc y)) - eEval M G y) ^ 2 / (M.length : ℝ) :=
              div_nonneg (sq_nonneg _) hMpos.le
            have hident : (1 + (M.length : ℝ)) * ((t.1 y * G t.2 (endToDisc y)) ^ 2 +
                (eEval M G y) ^ 2 / (M.length : ℝ)) -
                (t.1 y * G t.2 (endToDisc y) + eEval M G y) ^ 2 =
                ((M.length : ℝ) * (t.1 y * G t.2 (endToDisc y)) - eEval M G y) ^ 2 / (M.length : ℝ) := by
              field_simp [hMpos.ne']; ring
            linarith
          have hdiv : (eEval M G y) ^ 2 / (M.length : ℝ) ≤
              (M.map fun u => (u.1 y * G u.2 (endToDisc y)) ^ 2).sum :=
            (div_le_iff₀ hMpos).mpr (by linarith)
          calc (t.1 y * G t.2 (endToDisc y) + eEval M G y) ^ 2
              ≤ (1 + (M.length : ℝ)) * ((t.1 y * G t.2 (endToDisc y)) ^ 2 +
                  (M.map fun u => (u.1 y * G u.2 (endToDisc y)) ^ 2).sum) :=
                hcs.trans (mul_le_mul_of_nonneg_left (add_le_add_left hdiv _) (by positivity))
            _ = ((M.length : ℝ) + 1) * ((t.1 y * G t.2 (endToDisc y)) ^ 2 +
                  (M.map fun u => (u.1 y * G u.2 (endToDisc y)) ^ 2).sum) := by ring
    have hterm_int : ∀ t ∈ L,
        IntegrableOn (fun y => (t.1 y * G t.2 (endToDisc y)) ^ 2 * Real.exp (2 * δ * y 1))
          (openTail T) volume := by
      intro t ht
      obtain ⟨hord, hexp, hzero⟩ := eTerms_props w.1 t ht
      obtain ⟨C, hC0, hC⟩ := isExpPeriodic_bound hexp
      have hm_le_k : t.2.1 + t.2.2 ≤ k := le_trans hord w.2
      have hG_lp : Memℒp (G t.2) 2 (volume.restrict (ball 0 r₃)) :=
        (hG t.2 (by simp [chartMultiIndices]; omega)).2
      have hG_meas : AEStronglyMeasurable (fun y => G t.2 (endToDisc y))
          (volume.restrict (openTail T)) := by
        have hae' := ae_comp_endToDisc hT hG_lp.1.ae_eq_mk
        exact (hG_lp.1.stronglyMeasurable_mk.measurable.comp
          endToDisc_contDiff.continuous.measurable).aestronglyMeasurable.congr hae'.symm
      have hmeas_t : AEStronglyMeasurable
          (fun y => (t.1 y * G t.2 (endToDisc y)) ^ 2 * Real.exp (2 * δ * y 1))
          (volume.restrict (openTail T)) :=
        (((isExpPeriodic_contDiff hexp).continuous.aestronglyMeasurable.mul hG_meas).pow 2).mul
          (Real.continuous_exp.comp
            (continuous_const.mul (EuclideanSpace.proj (1 : Fin 2)).continuous)).aestronglyMeasurable
      by_cases hm0 : t.2.1 + t.2.2 = 0
      · have h0 : (fun y => (t.1 y * G t.2 (endToDisc y)) ^ 2 * Real.exp (2 * δ * y 1)) = fun _ => 0 := by
          funext y; simp [hzero hw_nil hm0 y]
        rw [h0]; exact integrableOn_zero
      · by_cases hm1 : t.2.1 + t.2.2 = 1
        · have hfd_cont : ContinuousOn (fun x => fderiv ℝ (fun z => F z i) x) (ball 0 r₂) :=
            (hF_c1 i).continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)
          obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : PlaneCoord) r₃).exists_bound_of_continuousOn
            (hfd_cont.mono (closedBall_subset_ball hr₂₃))
          set B : ℝ := max M 0
          have hFloc : LocallyIntegrableOn (fun x => F x i) (ball 0 r₃) volume :=
            ((hF_c1 i).continuousOn.mono (ball_subset_ball hr₂₃.le)).locallyIntegrableOn
              isOpen_ball.measurableSet
          have hG_ae_fd : ∃ d₀ : Fin 2,
              G t.2 =ᵐ[volume.restrict (ball 0 r₃)]
                fun x => fderiv ℝ (fun z => F z i) x (planeDir d₀) := by
            have hcases : t.2 = (1, 0) ∨ t.2 = (0, 1) := by
              rcases t with ⟨_, ⟨a, b⟩⟩; dsimp at hm1 ⊢; simp only [Prod.mk.injEq]; omega
            rcases hcases with heq10 | heq01
            · refine ⟨0, ?_⟩
              have hwd1 : chartWeakDeriv (ball 0 r₃) (planeDir 0) (fun x => F x i) (G (1, 0)) := by
                have hjet := (hG (1, 0) (by simp [chartMultiIndices]; omega)).1
                unfold chartWeakDerivMulti at hjet
                simp only [chartDirectionWord, List.replicate_one, List.replicate_zero,
                  List.append_nil] at hjet
                obtain ⟨h₀, hh₀, hd⟩ := hjet
                exact ⟨hFloc, hd.2.1, fun φ hφ => by
                  rw [← hd.2.2 φ hφ]
                  exact integral_congr_ae (hh₀.mono fun x hx => by dsimp only at hx ⊢; rw [hx])⟩
              have hwd2 : chartWeakDeriv (ball 0 r₃) (planeDir 0) (fun x => F x i)
                  (fun x => fderiv ℝ (fun z => F z i) x (planeDir 0)) :=
                chartWeakDeriv_of_contDiffOn isOpen_ball ((hF_c1 i).mono (ball_subset_ball hr₂₃.le)) 0
              rw [heq10]
              exact chartWeakDeriv.ae_unique isOpen_ball hwd1 hwd2
            · refine ⟨1, ?_⟩
              have hwd1 : chartWeakDeriv (ball 0 r₃) (planeDir 1) (fun x => F x i) (G (0, 1)) := by
                have hjet := (hG (0, 1) (by simp [chartMultiIndices]; omega)).1
                unfold chartWeakDerivMulti at hjet
                simp only [chartDirectionWord, List.replicate_one, List.replicate_zero,
                  List.nil_append] at hjet
                obtain ⟨h₀, hh₀, hd⟩ := hjet
                exact ⟨hFloc, hd.2.1, fun φ hφ => by
                  rw [← hd.2.2 φ hφ]
                  exact integral_congr_ae (hh₀.mono fun x hx => by dsimp only at hx ⊢; rw [hx])⟩
              have hwd2 : chartWeakDeriv (ball 0 r₃) (planeDir 1) (fun x => F x i)
                  (fun x => fderiv ℝ (fun z => F z i) x (planeDir 1)) :=
                chartWeakDeriv_of_contDiffOn isOpen_ball ((hF_c1 i).mono (ball_subset_ball hr₂₃.le)) 1
              rw [heq01]
              exact chartWeakDeriv.ae_unique isOpen_ball hwd1 hwd2
          obtain ⟨d₀, hG_ae⟩ := hG_ae_fd
          have hG_tail_ae := ae_comp_endToDisc hT hG_ae
          have hdom : IntegrableOn (fun y => (C * B) ^ 2 * Real.exp (-(2 * (1 - δ)) * y 1))
              (openTail T) volume :=
            (integrableOn_exp_openTail (by linarith : 0 < 2 * (1 - δ)) T).const_mul ((C * B) ^ 2)
          refine hdom.mono' hmeas_t ?_
          filter_upwards [hG_tail_ae, ae_restrict_mem hopenT.measurableSet] with y hyG hy
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
          have hy_mem : endToDisc y ∈ closedBall (0 : PlaneCoord) r₃ := by
            rw [mem_closedBall_zero_iff, norm_endToDisc]
            exact (lt_trans (Real.exp_lt_exp.mpr (by linarith [hy.2.2])) hT).le
          have hG_bd : |G t.2 (endToDisc y)| ≤ B := by
            rw [hyG, ← Real.norm_eq_abs]
            have hpd : ‖planeDir d₀‖ = 1 := by
              simp [planeDir, EuclideanSpace.norm_single]
            calc ‖fderiv ℝ (fun z => F z i) (endToDisc y) (planeDir d₀)‖
                ≤ ‖fderiv ℝ (fun z => F z i) (endToDisc y)‖ * ‖planeDir d₀‖ :=
                  ContinuousLinearMap.le_opNorm _ _
              _ = ‖fderiv ℝ (fun z => F z i) (endToDisc y)‖ := by rw [hpd, mul_one]
              _ ≤ B := (hM _ hy_mem).trans (le_max_left _ _)
          have ht_bd : |t.1 y| ≤ C * Real.exp (-y 1) := by
            have := hC y
            rw [hm1] at this
            simpa using this
          have hprod : |t.1 y * G t.2 (endToDisc y)| ≤ (C * B) * Real.exp (-y 1) := by
            rw [abs_mul]
            calc |t.1 y| * |G t.2 (endToDisc y)|
                ≤ (C * Real.exp (-y 1)) * B :=
                  mul_le_mul ht_bd hG_bd (abs_nonneg _) (mul_nonneg hC0 (Real.exp_pos _).le)
              _ = (C * B) * Real.exp (-y 1) := by ring
          have hsq : (t.1 y * G t.2 (endToDisc y)) ^ 2 ≤ ((C * B) * Real.exp (-y 1)) ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) hprod 2
          calc (t.1 y * G t.2 (endToDisc y)) ^ 2 * Real.exp (2 * δ * y 1)
              ≤ ((C * B) * Real.exp (-y 1)) ^ 2 * Real.exp (2 * δ * y 1) :=
                mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
            _ = (C * B) ^ 2 * Real.exp (-(2 * (1 - δ)) * y 1) := by
                rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
                congr 2; push_cast; ring
        · have hm2 : 2 ≤ t.2.1 + t.2.2 := by omega
          have hdom : IntegrableOn
              (fun y => C ^ 2 * ((G t.2 (endToDisc y)) ^ 2 * Real.exp (-2 * y 1)))
              (openTail T) volume :=
            (integrableOn_sq_comp_endToDisc hT hG_lp).const_mul (C ^ 2)
          refine hdom.mono' hmeas_t ?_
          filter_upwards [ae_restrict_mem hopenT.measurableSet] with y hy
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
          have ht_sq : (t.1 y) ^ 2 ≤ C ^ 2 * Real.exp (-2 * ((t.2.1 + t.2.2 : ℕ) : ℝ) * y 1) := by
            rw [← sq_abs]
            have h1 := pow_le_pow_left₀ (abs_nonneg _) (hC y) 2
            rw [mul_pow, ← Real.exp_nat_mul] at h1
            convert h1 using 2; push_cast; ring
          have hexp_le : Real.exp (-2 * ((t.2.1 + t.2.2 : ℕ) : ℝ) * y 1) * Real.exp (2 * δ * y 1) ≤
              Real.exp (-2 * y 1) := by
            rw [← Real.exp_add]
            refine Real.exp_le_exp.mpr ?_
            have hm2' : (2 : ℝ) ≤ ((t.2.1 + t.2.2 : ℕ) : ℝ) := by exact_mod_cast hm2
            have hypos : 0 < y 1 := lt_trans hT0 hy.2.2
            nlinarith
          calc (t.1 y * G t.2 (endToDisc y)) ^ 2 * Real.exp (2 * δ * y 1)
              = (t.1 y) ^ 2 * Real.exp (2 * δ * y 1) * (G t.2 (endToDisc y)) ^ 2 := by ring
            _ ≤ (C ^ 2 * Real.exp (-2 * ((t.2.1 + t.2.2 : ℕ) : ℝ) * y 1)) *
                  Real.exp (2 * δ * y 1) * (G t.2 (endToDisc y)) ^ 2 :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right ht_sq (Real.exp_pos _).le) (sq_nonneg _)
            _ = C ^ 2 * ((G t.2 (endToDisc y)) ^ 2 *
                  (Real.exp (-2 * ((t.2.1 + t.2.2 : ℕ) : ℝ) * y 1) * Real.exp (2 * δ * y 1))) := by ring
            _ ≤ C ^ 2 * ((G t.2 (endToDisc y)) ^ 2 * Real.exp (-2 * y 1)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hexp_le (sq_nonneg _)) (sq_nonneg _)
    have hsum_int : IntegrableOn
        (fun y => (L.length : ℝ) *
          (L.map fun t => (t.1 y * G t.2 (endToDisc y)) ^ 2 * Real.exp (2 * δ * y 1)).sum)
        (openTail T) volume := by
      refine Integrable.const_mul ?_ _
      have : ∀ (M : List ETerm),
          (∀ t ∈ M, IntegrableOn (fun y => (t.1 y * G t.2 (endToDisc y)) ^ 2 * Real.exp (2 * δ * y 1))
            (openTail T) volume) →
          IntegrableOn (fun y => (M.map fun t => (t.1 y * G t.2 (endToDisc y)) ^ 2 * Real.exp (2 * δ * y 1)).sum)
            (openTail T) volume := by
        intro M
        induction M with
        | nil => intro _; simp [integrableOn_zero]
        | cons t M ih =>
          intro hM
          simpa only [List.map_cons, List.sum_cons] using
            (hM t (List.mem_cons_self _ _)).add (ih fun u hu => hM u (List.mem_cons_of_mem _ hu))
      exact this L hterm_int
    have hmeas_eval : AEStronglyMeasurable
        (fun y => (eEval L G y) ^ 2 * Real.exp (2 * δ * y 1))
        (volume.restrict (openTail T)) := by
      have hmeas_L : ∀ (M : List ETerm), (∀ t ∈ M, t ∈ L) →
          AEStronglyMeasurable (eEval M G) (volume.restrict (openTail T)) := by
        intro M
        induction M with
        | nil => intro _; exact aestronglyMeasurable_const
        | cons t M ih =>
          intro hM
          have ht := hM t (List.mem_cons_self _ _)
          have hexp := (eTerms_props w.1 t ht).2.1
          have hm_le_k : t.2.1 + t.2.2 ≤ k := le_trans (eTerms_props w.1 t ht).1 w.2
          have hG_lp : Memℒp (G t.2) 2 (volume.restrict (ball 0 r₃)) :=
            (hG t.2 (by simp [chartMultiIndices]; omega)).2
          have hG_meas : AEStronglyMeasurable (fun y => G t.2 (endToDisc y))
              (volume.restrict (openTail T)) :=
            (hG_lp.1.stronglyMeasurable_mk.measurable.comp
              endToDisc_contDiff.continuous.measurable).aestronglyMeasurable.congr
              (ae_comp_endToDisc hT hG_lp.1.ae_eq_mk).symm
          have h1 := (isExpPeriodic_contDiff hexp).continuous.aestronglyMeasurable.mul hG_meas
          exact h1.add (ih fun u hu => hM u (List.mem_cons_of_mem _ hu))
      exact ((hmeas_L L fun _ h => h).pow 2).mul
        (Real.continuous_exp.comp
          (continuous_const.mul (EuclideanSpace.proj (1 : Fin 2)).continuous)).aestronglyMeasurable
    refine hsum_int.mono' hmeas_eval (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
    have hmul_sum : ∀ (M : List ETerm),
        (M.map fun t => (t.1 y * G t.2 (endToDisc y)) ^ 2).sum * Real.exp (2 * δ * y 1) =
        (M.map fun t => (t.1 y * G t.2 (endToDisc y)) ^ 2 * Real.exp (2 * δ * y 1)).sum := by
      intro M; induction M with
      | nil => simp
      | cons t M ih => simp [add_mul, ih]
    calc (eEval L G y) ^ 2 * Real.exp (2 * δ * y 1)
        ≤ ((L.length : ℝ) * (L.map fun t => (t.1 y * G t.2 (endToDisc y)) ^ 2).sum) *
            Real.exp (2 * δ * y 1) :=
          mul_le_mul_of_nonneg_right (hlist_sq L y) (Real.exp_pos _).le
      _ = (L.length : ℝ) *
            (L.map fun t => (t.1 y * G t.2 (endToDisc y)) ^ 2 * Real.exp (2 * δ * y 1)).sum := by
          rw [mul_assoc, hmul_sum L]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Inclusions.Source
