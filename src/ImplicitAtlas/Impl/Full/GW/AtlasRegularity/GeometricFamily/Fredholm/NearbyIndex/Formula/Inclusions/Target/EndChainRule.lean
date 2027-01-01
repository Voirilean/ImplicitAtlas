import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Nodes.Annuli
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small.WeightedSplit
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.WeakPullback.Basic
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.WeakMultiplier.Basic
import ImplicitAtlas.Impl.Full.EL.SobolevChartBanach.JetAlgebra
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op.Glue

/-!
# Complex-Plane Equivalences, Exponential Decay, and Faà di Bruno Weak Chain Rule

Pure Euclidean/complex calculus and weak-derivative chain rule for `phiDisc y = (Re(disc y), Im(disc y))`
on the half-cylinder, independent of bundle/manifold setup so it compiles in parallel.
-/

noncomputable section

open scoped ContDiff Topology ENNReal
open MeasureTheory Set Metric Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Nodes
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Inclusions.Target

set_option maxHeartbeats 800000

section ComplexPlaneEquiv

/-- Continuous `ℝ`-linear map `PlaneCoord →L[ℝ] ℂ`, `x ↦ x 0 + i x 1`. -/
def pToC : PlaneCoord →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => ⟨x 0, x 1⟩
      map_add' := fun x y => by apply Complex.ext <;> simp
      map_smul' := fun r x => by apply Complex.ext <;> simp }

/-- Continuous `ℝ`-linear map `ℂ →L[ℝ] PlaneCoord`, `z ↦ (z.re, z.im)`. -/
def cToP : ℂ →L[ℝ] PlaneCoord :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![z.re, z.im]
      map_add' := fun z w => by
        ext i; fin_cases i <;> simp [EuclideanSpace.equiv]
      map_smul' := fun r z => by
        ext i; fin_cases i <;> simp [EuclideanSpace.equiv] }

lemma pToC_re (x : PlaneCoord) : (pToC x).re = x 0 := rfl
lemma pToC_im (x : PlaneCoord) : (pToC x).im = x 1 := rfl

lemma cToP_apply_0 (z : ℂ) : cToP z 0 = z.re := rfl
lemma cToP_apply_1 (z : ℂ) : cToP z 1 = z.im := rfl

lemma pToC_cToP (z : ℂ) : pToC (cToP z) = z := by
  apply Complex.ext <;> rfl

lemma cToP_pToC (x : PlaneCoord) : cToP (pToC x) = x := by
  ext i; fin_cases i <;> rfl

lemma pToC_planeDir_0 : pToC (planeDir 0) = (1 : ℂ) := by
  apply Complex.ext <;> simp [pToC_re, pToC_im, planeDir, EuclideanSpace.single_apply]

lemma pToC_planeDir_1 : pToC (planeDir 1) = Complex.I := by
  apply Complex.ext <;> simp [pToC_re, pToC_im, planeDir, EuclideanSpace.single_apply]

lemma norm_pToC (x : PlaneCoord) : ‖pToC x‖ = ‖x‖ := by
  rw [Complex.norm_eq_abs, Complex.abs_apply, Complex.normSq_apply, EuclideanSpace.norm_eq,
    Fin.sum_univ_two]
  simp only [pToC_re, pToC_im, Real.norm_eq_abs, sq_abs]
  rw [sq, sq]

lemma norm_cToP (z : ℂ) : ‖cToP z‖ = ‖z‖ := by
  rw [← norm_pToC (cToP z), pToC_cToP]

/-- The real-coordinate disc map `φ : PlaneCoord → PlaneCoord`, `y ↦ (Re(disc y), Im(disc y))`. -/
def phiDisc (y : PlaneCoord) : PlaneCoord := cToP (disc y)

lemma phiDisc_0 (y : PlaneCoord) :
    phiDisc y 0 = Real.exp (-y 1) * Real.cos (2 * Real.pi * y 0) := by
  change (disc y).re = _
  rw [disc_exp, Complex.exp_re]
  simp [logDisc, Real.cos_neg]

lemma phiDisc_1 (y : PlaneCoord) :
    phiDisc y 1 = -(Real.exp (-y 1) * Real.sin (2 * Real.pi * y 0)) := by
  change (disc y).im = _
  rw [disc_exp, Complex.exp_im]
  simp [logDisc, Real.sin_neg]

lemma norm_phiDisc (y : PlaneCoord) : ‖phiDisc y‖ = Real.exp (-y 1) := by
  rw [phiDisc, norm_cToP, disc_norm]

lemma contDiff_logDisc : ContDiff ℝ ∞ logDisc := by
  have hre : ContDiff ℝ ∞ (fun y : PlaneCoord => -y 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.neg
  have him : ContDiff ℝ ∞ (fun y : PlaneCoord => -(2 * Real.pi * y 0)) :=
    (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).neg
  have h : logDisc = fun y => Complex.equivRealProdCLM.symm (-y 1, -(2 * Real.pi * y 0)) := by
    funext y; apply Complex.ext <;> rfl
  rw [h]
  exact Complex.equivRealProdCLM.symm.contDiff.comp (hre.prod him)

lemma contDiff_disc_inf : ContDiff ℝ ∞ disc := by
  have h : disc = fun y => Complex.exp (logDisc y) := funext disc_exp
  rw [h]
  exact ((Complex.contDiff_exp (𝕜 := ℂ) (n := ∞)).restrict_scalars ℝ).comp contDiff_logDisc

lemma contDiff_phiDisc : ContDiff ℝ ∞ phiDisc :=
  cToP.contDiff.comp contDiff_disc_inf

lemma hasFDerivAt_disc (y : PlaneCoord) :
    HasFDerivAt disc
      ((ContinuousLinearMap.mul ℝ ℂ (disc y)).comp (fderiv ℝ logDisc y)) y := by
  have h1 : HasFDerivAt logDisc (fderiv ℝ logDisc y) y :=
    (contDiff_logDisc.differentiable (by simp) y).hasFDerivAt
  have h2 : HasFDerivAt (Complex.exp : ℂ → ℂ)
      (ContinuousLinearMap.mul ℝ ℂ (Complex.exp (logDisc y))) (logDisc y) := by
    have hd := (Complex.hasDerivAt_exp (logDisc y)).hasFDerivAt.restrictScalars ℝ
    convert hd using 1
    ext z
    simp [mul_comm]
  have hcomp := h2.comp y h1
  have heq : Complex.exp ∘ logDisc = disc := funext fun z => (disc_exp z).symm
  rw [heq, ← disc_exp] at hcomp
  exact hcomp

lemma fderiv_logDisc_0 (y : PlaneCoord) :
    fderiv ℝ logDisc y (planeDir 0) = -(2 * Real.pi) * Complex.I := by
  let L : PlaneCoord →L[ℝ] ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := logDisc
        map_add' := fun a b => by apply Complex.ext <;> (simp [logDisc]; ring)
        map_smul' := fun r a => by apply Complex.ext <;> (simp [logDisc]; try ring) }
  have hL : fderiv ℝ logDisc y = L := L.hasFDerivAt.fderiv
  rw [hL]
  apply Complex.ext <;> simp [L, logDisc, planeDir, EuclideanSpace.single_apply]

lemma fderiv_logDisc_1 (y : PlaneCoord) :
    fderiv ℝ logDisc y (planeDir 1) = (-1 : ℂ) := by
  let L : PlaneCoord →L[ℝ] ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := logDisc
        map_add' := fun a b => by apply Complex.ext <;> (simp [logDisc]; ring)
        map_smul' := fun r a => by apply Complex.ext <;> (simp [logDisc]; try ring) }
  have hL : fderiv ℝ logDisc y = L := L.hasFDerivAt.fderiv
  rw [hL]
  apply Complex.ext <;> simp [L, logDisc, planeDir, EuclideanSpace.single_apply]

lemma fderiv_disc_0 (y : PlaneCoord) :
    fderiv ℝ disc y (planeDir 0) =
      (2 * Real.pi * phiDisc y 1) • (1 : ℂ) + (-(2 * Real.pi * phiDisc y 0)) • Complex.I := by
  rw [(hasFDerivAt_disc y).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', fderiv_logDisc_0]
  apply Complex.ext <;> simp [phiDisc, cToP_apply_0, cToP_apply_1] <;> ring

lemma fderiv_disc_1 (y : PlaneCoord) :
    fderiv ℝ disc y (planeDir 1) =
      (-(phiDisc y 0)) • (1 : ℂ) + (-(phiDisc y 1)) • Complex.I := by
  rw [(hasFDerivAt_disc y).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', fderiv_logDisc_1]
  apply Complex.ext <;> simp [phiDisc, cToP_apply_0, cToP_apply_1]

lemma fderiv_phiDisc_0 (y : PlaneCoord) :
    fderiv ℝ phiDisc y (planeDir 0) 0 = 2 * Real.pi * phiDisc y 1 ∧
    fderiv ℝ phiDisc y (planeDir 0) 1 = -(2 * Real.pi * phiDisc y 0) := by
  have hc : fderiv ℝ phiDisc y = cToP.comp (fderiv ℝ disc y) :=
    (cToP.hasFDerivAt.comp y (contDiff_disc_inf.differentiable (by simp) y).hasFDerivAt).fderiv
  rw [hc, ContinuousLinearMap.comp_apply, fderiv_disc_0]
  constructor
  · change ((2 * Real.pi * phiDisc y 1) • (1 : ℂ) + (-(2 * Real.pi * phiDisc y 0)) • Complex.I).re = _
    simp
  · change ((2 * Real.pi * phiDisc y 1) • (1 : ℂ) + (-(2 * Real.pi * phiDisc y 0)) • Complex.I).im = _
    simp

lemma fderiv_phiDisc_1 (y : PlaneCoord) :
    fderiv ℝ phiDisc y (planeDir 1) 0 = -(phiDisc y 0) ∧
    fderiv ℝ phiDisc y (planeDir 1) 1 = -(phiDisc y 1) := by
  have hc : fderiv ℝ phiDisc y = cToP.comp (fderiv ℝ disc y) :=
    (cToP.hasFDerivAt.comp y (contDiff_disc_inf.differentiable (by simp) y).hasFDerivAt).fderiv
  rw [hc, ContinuousLinearMap.comp_apply, fderiv_disc_1]
  constructor
  · change ((-(phiDisc y 0)) • (1 : ℂ) + (-(phiDisc y 1)) • Complex.I).re = _
    simp
  · change ((-(phiDisc y 0)) • (1 : ℂ) + (-(phiDisc y 1)) • Complex.I).im = _
    simp

lemma abs_det_fderiv_phiDisc (y : PlaneCoord) :
    |(fderiv ℝ phiDisc y).det| = 2 * Real.pi * Real.exp (-2 * y 1) := by
  have hdet : (fderiv ℝ phiDisc y).det =
      fderiv ℝ phiDisc y (planeDir 0) 0 * fderiv ℝ phiDisc y (planeDir 1) 1 -
      fderiv ℝ phiDisc y (planeDir 1) 0 * fderiv ℝ phiDisc y (planeDir 0) 1 := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,
      Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, planeDir]
  rw [hdet, (fderiv_phiDisc_0 y).1, (fderiv_phiDisc_0 y).2,
    (fderiv_phiDisc_1 y).1, (fderiv_phiDisc_1 y).2]
  have hsq : (phiDisc y 0) ^ 2 + (phiDisc y 1) ^ 2 = Real.exp (-2 * y 1) := by
    rw [phiDisc_0, phiDisc_1]
    have htrig := Real.cos_sq_add_sin_sq (2 * Real.pi * y 0)
    have hexp : Real.exp (-y 1) ^ 2 = Real.exp (-2 * y 1) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    nlinarith
  have hval : (2 * Real.pi * phiDisc y 1) * (-(phiDisc y 1)) -
      (-(phiDisc y 0)) * (-(2 * Real.pi * phiDisc y 0)) =
      -(2 * Real.pi * Real.exp (-2 * y 1)) := by
    calc (2 * Real.pi * phiDisc y 1) * (-(phiDisc y 1)) -
          (-(phiDisc y 0)) * (-(2 * Real.pi * phiDisc y 0))
        = -(2 * Real.pi * ((phiDisc y 0) ^ 2 + (phiDisc y 1) ^ 2)) := by ring
      _ = -(2 * Real.pi * Real.exp (-2 * y 1)) := by rw [hsq]
  rw [hval, abs_neg, abs_of_pos (by positivity)]

lemma bijective_fderiv_phiDisc (y : PlaneCoord) :
    Function.Bijective (fderiv ℝ phiDisc y) := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hne : (LinearMap.toMatrix b b (fderiv ℝ phiDisc y).toLinearMap).det ≠ 0 := by
    intro h0
    have habs := abs_det_fderiv_phiDisc y
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, h0, abs_zero] at habs
    have hpos : (0 : ℝ) < 2 * Real.pi * Real.exp (-2 * y 1) := by positivity
    linarith
  exact (LinearEquiv.ofIsUnitDet (isUnit_iff_ne_zero.mpr hne)).bijective

lemma injOn_phiDisc_tail (R : ℝ) :
    Set.InjOn phiDisc {y : PlaneCoord | 0 < y 0 ∧ y 0 < 1 ∧ R < y 1} := by
  intro y₁ hy₁ y₂ hy₂ heq
  have hd : disc y₁ = disc y₂ := by
    have := congrArg pToC heq
    simpa only [phiDisc, pToC_cToP] using this
  have hnorm : Real.exp (-y₁ 1) = Real.exp (-y₂ 1) := by
    rw [← disc_norm y₁, ← disc_norm y₂, hd]
  have hy1_eq : y₁ 1 = y₂ 1 := by
    linarith [Real.exp_injective hnorm]
  rw [disc_exp, disc_exp, Complex.exp_eq_exp_iff_exists_int] at hd
  obtain ⟨k, hk⟩ := hd
  have him := congrArg Complex.im hk
  simp only [logDisc, Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.intCast_re,
    Complex.intCast_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat, mul_one, mul_zero, add_zero, zero_mul, sub_zero] at him
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  have hdiff : (k : ℝ) = y₂ 0 - y₁ 0 := by
    have : 2 * Real.pi * (k : ℝ) = 2 * Real.pi * (y₂ 0 - y₁ 0) := by linarith
    exact mul_left_cancel₀ hpi this
  have hk_lt : (k : ℝ) < 1 := by linarith [hy₁.1, hy₂.2.1]
  have hk_gt : (-1 : ℝ) < (k : ℝ) := by linarith [hy₁.2.1, hy₂.1]
  have hk0 : k = 0 := by
    have h1 : k < 1 := by exact_mod_cast hk_lt
    have h2 : (-1 : ℤ) < k := by exact_mod_cast hk_gt
    omega
  have hy0_eq : y₁ 0 = y₂ 0 := by
    rw [hk0, Int.cast_zero] at hdiff; linarith
  ext i; fin_cases i
  · exact hy0_eq
  · exact hy1_eq

lemma integrableOn_comp_phiDisc_sq {r R : ℝ} (hr : 0 < r) (hR : -Real.log r ≤ R)
    {g : PlaneCoord → ℝ} (hg : Memℒp g 2 (volume.restrict (Metric.ball (0 : PlaneCoord) r))) :
    IntegrableOn (fun y => Real.exp (-2 * y 1) * (g (phiDisc y)) ^ 2)
      {y : PlaneCoord | 0 < y 0 ∧ y 0 < 1 ∧ R < y 1} volume := by
  let T : Set PlaneCoord := {y : PlaneCoord | 0 < y 0 ∧ y 0 < 1 ∧ R < y 1}
  have hT_open : IsOpen T :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous continuous_const).inter
        (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous))
  have hT_sub : phiDisc '' T ⊆ Metric.ball (0 : PlaneCoord) r := by
    rintro _ ⟨y, hy, rfl⟩
    rw [Metric.mem_ball, dist_zero_right, norm_phiDisc]
    calc Real.exp (-y 1) < Real.exp (Real.log r) := Real.exp_lt_exp.mpr (by linarith [hy.2.2])
      _ = r := Real.exp_log hr
  have hg2_ball : IntegrableOn (fun x => (g x) ^ 2) (Metric.ball (0 : PlaneCoord) r) volume := by
    have h := hg.integrable_sq
    simpa [IntegrableOn] using h
  have hg2_img : IntegrableOn (fun x => (g x) ^ 2) (phiDisc '' T) volume :=
    hg2_ball.mono_set hT_sub
  have hder : ∀ y ∈ T, HasFDerivWithinAt phiDisc (fderiv ℝ phiDisc y) T y := fun y _ =>
    (contDiff_phiDisc.differentiable (by simp) y).hasFDerivAt.hasFDerivWithinAt
  have hcov := (MeasureTheory.integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
    (f := phiDisc) (f' := fderiv ℝ phiDisc) volume hT_open.measurableSet hder (injOn_phiDisc_tail R)
    (g := fun x => (g x) ^ 2)).mp hg2_img
  have heq : (fun y => |(fderiv ℝ phiDisc y).det| • (g (phiDisc y)) ^ 2) =
      fun y => (2 * Real.pi) * (Real.exp (-2 * y 1) * (g (phiDisc y)) ^ 2) := by
    funext y
    rw [smul_eq_mul, abs_det_fderiv_phiDisc, mul_assoc]
  rw [heq] at hcov
  have hpi : (2 * Real.pi)⁻¹ * (2 * Real.pi) = 1 := by
    have : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    field_simp
  have hscaled := hcov.const_mul (2 * Real.pi)⁻¹
  refine hscaled.congr (ae_of_all _ fun y => ?_)
  dsimp only
  rw [← mul_assoc, hpi, one_mul]

end ComplexPlaneEquiv

section ExpDecayAndChainRule

/-- Iterated directional derivative along a word `w : List (Fin 2)`. -/
def pWord : List (Fin 2) → (PlaneCoord → ℝ) → PlaneCoord → ℝ
  | [], f => f
  | d :: w, f => fun y => fderiv ℝ (pWord w f) y (planeDir d)

/-- Smooth function on `PlaneCoord` all of whose partial derivatives decay like `e^{-m y 1}`. -/
def ExpDecay (m : ℕ) (f : PlaneCoord → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ w : List (Fin 2), ∃ C : ℝ, 0 ≤ C ∧
    ∀ y : PlaneCoord, |pWord w f y| ≤ C * Real.exp (-(m : ℝ) * y 1)

lemma contDiff_pWord {f : PlaneCoord → ℝ} (hf : ContDiff ℝ ∞ f) (w : List (Fin 2)) :
    ContDiff ℝ ∞ (pWord w f) := by
  induction w with
  | nil => exact hf
  | cons d w ih => exact (ih.fderiv_right (by simp)).clm_apply contDiff_const

lemma expDecay_deriv {m : ℕ} {f : PlaneCoord → ℝ} (hf : ExpDecay m f) (d : Fin 2) :
    ExpDecay m (fun y => fderiv ℝ f y (planeDir d)) := by
  refine ⟨(hf.1.fderiv_right (by simp)).clm_apply contDiff_const, fun w => ?_⟩
  have hpw : ∀ u : List (Fin 2), pWord u (fun y => fderiv ℝ f y (planeDir d)) =
      pWord (u ++ [d]) f := by
    intro u
    induction u with
    | nil => rfl
    | cons e u ih =>
      change (fun y => fderiv ℝ (pWord u _) y (planeDir e)) =
        fun y => fderiv ℝ (pWord (u ++ [d]) f) y (planeDir e)
      rw [ih]
  rw [hpw w]
  exact hf.2 (w ++ [d])

lemma expDecay_mul {m₁ m₂ : ℕ} {f₁ f₂ : PlaneCoord → ℝ}
    (h₁ : ExpDecay m₁ f₁) (h₂ : ExpDecay m₂ f₂) :
    ExpDecay (m₁ + m₂) (fun y => f₁ y * f₂ y) := by
  refine ⟨h₁.1.mul h₂.1, fun w => ?_⟩
  have hgen : ∀ (n : ℕ) (w : List (Fin 2)), w.length = n →
      ∀ (a b : PlaneCoord → ℝ), ExpDecay m₁ a → ExpDecay m₂ b →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ y : PlaneCoord,
          |pWord w (fun z => a z * b z) y| ≤ C * Real.exp (-((m₁ + m₂ : ℕ) : ℝ) * y 1) := by
    intro n
    induction n with
    | zero =>
      intro w hw a b ha hb
      rw [List.length_eq_zero] at hw
      subst hw
      obtain ⟨C₁, hC₁, hB₁⟩ := ha.2 []
      obtain ⟨C₂, hC₂, hB₂⟩ := hb.2 []
      refine ⟨C₁ * C₂, mul_nonneg hC₁ hC₂, fun y => ?_⟩
      change |a y * b y| ≤ _
      rw [abs_mul]
      calc |a y| * |b y|
          ≤ (C₁ * Real.exp (-(m₁ : ℝ) * y 1)) * (C₂ * Real.exp (-(m₂ : ℝ) * y 1)) :=
            mul_le_mul (hB₁ y) (hB₂ y) (abs_nonneg _) (mul_nonneg hC₁ (Real.exp_pos _).le)
        _ = (C₁ * C₂) * (Real.exp (-(m₁ : ℝ) * y 1) * Real.exp (-(m₂ : ℝ) * y 1)) := by ring
        _ = (C₁ * C₂) * Real.exp (-((m₁ + m₂ : ℕ) : ℝ) * y 1) := by
            rw [← Real.exp_add]; congr 2; push_cast; ring
    | succ n ih =>
      intro w hw a b ha hb
      cases w with
      | nil => simp at hw
      | cons d u =>
        have hu : u.length = n := by simpa using hw
        have hstep : pWord (d :: u) (fun z => a z * b z) =
            fun y => pWord u (fun z => fderiv ℝ a z (planeDir d) * b z) y +
              pWord u (fun z => a z * fderiv ℝ b z (planeDir d)) y := by
          have hadd : ∀ (v : List (Fin 2)) (g₁ g₂ : PlaneCoord → ℝ),
              ContDiff ℝ ∞ g₁ → ContDiff ℝ ∞ g₂ →
              pWord v (fun z => g₁ z + g₂ z) = fun y => pWord v g₁ y + pWord v g₂ y := by
            intro v
            induction v with
            | nil => intro _ _ _ _; rfl
            | cons e v ihv =>
              intro g₁ g₂ hg₁ hg₂
              funext y
              change fderiv ℝ (pWord v (fun z => g₁ z + g₂ z)) y (planeDir e) = _
              rw [ihv g₁ g₂ hg₁ hg₂,
                fderiv_add ((contDiff_pWord hg₁ v).differentiable (by simp) y)
                  ((contDiff_pWord hg₂ v).differentiable (by simp) y)]
              rfl
          have hcomm : ∀ (v : List (Fin 2)) (g : PlaneCoord → ℝ), ContDiff ℝ ∞ g →
              pWord (d :: v) g = pWord (v ++ [d]) g := by
            intro v
            induction v with
            | nil => intro _ _; rfl
            | cons e v ihv =>
              intro g hg
              have hsym : ∀ (h : PlaneCoord → ℝ), ContDiff ℝ ∞ h →
                  ∀ y, fderiv ℝ (fun z => fderiv ℝ h z (planeDir e)) y (planeDir d) =
                    fderiv ℝ (fun z => fderiv ℝ h z (planeDir d)) y (planeDir e) := by
                intro h hh y
                have h1 : ∀ z, HasFDerivAt h (fderiv ℝ h z) z := fun z =>
                  (hh.differentiable (by simp) z).hasFDerivAt
                have h2 : HasFDerivAt (fderiv ℝ h) (fderiv ℝ (fderiv ℝ h) y) y :=
                  ((hh.fderiv_right (m := ∞) (by simp)).differentiable (by simp) y).hasFDerivAt
                have he : ∀ u : PlaneCoord, fderiv ℝ (fun z => fderiv ℝ h z u) y =
                    (fderiv ℝ (fderiv ℝ h) y).flip u := fun u => by
                  have hc := h2.clm_apply (hasFDerivAt_const u y)
                  rw [hc.fderiv, ContinuousLinearMap.comp_zero, zero_add]
                rw [he (planeDir e), he (planeDir d), ContinuousLinearMap.flip_apply,
                  ContinuousLinearMap.flip_apply]
                exact second_derivative_symmetric h1 h2 (planeDir d) (planeDir e)
              funext y
              change fderiv ℝ (fun z => fderiv ℝ (pWord v g) z (planeDir e)) y (planeDir d) =
                fderiv ℝ (pWord (v ++ [d]) g) y (planeDir e)
              rw [hsym (pWord v g) (contDiff_pWord hg v), ← ihv g hg]
              rfl
          rw [hcomm u _ (ha.1.mul hb.1)]
          have hcomp : ∀ (v : List (Fin 2)), pWord (v ++ [d]) (fun z => a z * b z) =
              pWord v (pWord [d] (fun z => a z * b z)) := by
            intro v
            induction v with
            | nil => rfl
            | cons e v ihv =>
              change (fun y => fderiv ℝ (pWord (v ++ [d]) _) y (planeDir e)) =
                fun y => fderiv ℝ (pWord v _) y (planeDir e)
              rw [ihv]
          have hbase : pWord [d] (fun z => a z * b z) =
              fun z => fderiv ℝ a z (planeDir d) * b z +
                a z * fderiv ℝ b z (planeDir d) := by
            funext z
            change fderiv ℝ (fun t => a t * b t) z (planeDir d) = _
            rw [fderiv_mul (ha.1.differentiable (by simp) z) (hb.1.differentiable (by simp) z)]
            simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
            ring
          rw [hcomp u, hbase]
          exact hadd u _ _ (((ha.1.fderiv_right (by simp)).clm_apply contDiff_const).mul hb.1)
            (ha.1.mul ((hb.1.fderiv_right (by simp)).clm_apply contDiff_const))
        obtain ⟨C₁, hC₁, hB₁⟩ := ih u hu _ b (expDecay_deriv ha d) hb
        obtain ⟨C₂, hC₂, hB₂⟩ := ih u hu a _ ha (expDecay_deriv hb d)
        refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun y => ?_⟩
        rw [hstep, add_mul]
        exact (abs_add_le _ _).trans (add_le_add (hB₁ y) (hB₂ y))
  exact hgen w.length w rfl f₁ f₂ h₁ h₂

lemma expDecay_const_mul {m : ℕ} {f : PlaneCoord → ℝ} (c : ℝ) (hf : ExpDecay m f) :
    ExpDecay m (fun y => c * f y) := by
  have hc : ExpDecay 0 (fun _ : PlaneCoord => c) := by
    refine ⟨contDiff_const, fun w => ?_⟩
    cases w with
    | nil =>
      refine ⟨|c|, abs_nonneg c, fun y => ?_⟩
      simp [pWord]
    | cons d u =>
      have h0' : ∀ (v : List (Fin 2)), v ≠ [] → pWord v (fun _ => c) = fun _ => 0 := by
        intro v
        induction v with
        | nil => intro h; exact absurd rfl h
        | cons e v ihv =>
          intro _
          by_cases hv : v = []
          · subst hv; funext y; change fderiv ℝ (fun _ => c) y (planeDir e) = 0; simp
          · funext y
            change fderiv ℝ (pWord v (fun _ => c)) y (planeDir e) = 0
            rw [ihv hv]; simp
      refine ⟨0, le_rfl, fun y => ?_⟩
      rw [h0' (d :: u) (List.cons_ne_nil _ _)]; simp
  simpa using expDecay_mul hc hf

lemma expDecay_phiDisc (i : Fin 2) : ExpDecay 1 (fun y => phiDisc y i) := by
  have hcs : ∀ (n : ℕ) (w : List (Fin 2)), w.length = n →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ y : PlaneCoord,
        |pWord w (fun z => phiDisc z 0) y| ≤ C * Real.exp (-y 1) ∧
        |pWord w (fun z => phiDisc z 1) y| ≤ C * Real.exp (-y 1) := by
    intro n
    induction n with
    | zero =>
      intro w hw
      rw [List.length_eq_zero] at hw; subst hw
      refine ⟨1, zero_le_one, fun y => ?_⟩
      constructor
      · change |phiDisc y 0| ≤ 1 * Real.exp (-y 1)
        rw [one_mul, phiDisc_0, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
      · change |phiDisc y 1| ≤ 1 * Real.exp (-y 1)
        rw [one_mul, phiDisc_1, abs_neg, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one _)
    | succ n ih =>
      intro w hw
      have hne : w ≠ [] := by intro h; rw [h] at hw; simp at hw
      have hex_snoc : ∃ u d, w = u ++ [d] := by
        cases hrev : w.reverse with
        | nil => exact absurd (List.reverse_eq_nil_iff.mp hrev) hne
        | cons d u => exact ⟨u.reverse, d, by simpa using congrArg List.reverse hrev⟩
      obtain ⟨u, d, rfl⟩ := hex_snoc
      have hu : u.length = n := by simpa using hw
      obtain ⟨C, hC0, hC⟩ := ih u hu
      have hstep : ∀ (v : List (Fin 2)) (f : PlaneCoord → ℝ),
          pWord (v ++ [d]) f = pWord v (fun z => fderiv ℝ f z (planeDir d)) := by
        intro v f
        induction v with
        | nil => rfl
        | cons e v ihv =>
          change (fun y => fderiv ℝ (pWord (v ++ [d]) f) y (planeDir e)) =
            fun y => fderiv ℝ (pWord v _) y (planeDir e)
          rw [ihv]
      have hsmul : ∀ (v : List (Fin 2)) (c : ℝ) (g : PlaneCoord → ℝ), ContDiff ℝ ∞ g →
          pWord v (fun z => c * g z) = fun y => c * pWord v g y := by
        intro v c g hg
        induction v with
        | nil => rfl
        | cons e v ihv =>
          funext y
          change fderiv ℝ (pWord v (fun z => c * g z)) y (planeDir e) = _
          rw [ihv, fderiv_const_mul ((contDiff_pWord hg v).differentiable (by simp) y)]
          rfl
      have h0cd : ContDiff ℝ ∞ (fun z => phiDisc z 0) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_phiDisc
      have h1cd : ContDiff ℝ ∞ (fun z => phiDisc z 1) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_phiDisc
      have hd0 : ∀ z, fderiv ℝ (fun t => phiDisc t 0) z (planeDir d) =
          if d = 0 then (2 * Real.pi) * phiDisc z 1 else (-1) * phiDisc z 0 := by
        intro z
        have hcomp : fderiv ℝ (fun t => phiDisc t 0) z =
            (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp (fderiv ℝ phiDisc z) :=
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp z
            (contDiff_phiDisc.differentiable (by simp) z).hasFDerivAt).fderiv
        rw [hcomp, ContinuousLinearMap.comp_apply]
        fin_cases d
        · simp [(fderiv_phiDisc_0 z).1]
        · simp [(fderiv_phiDisc_1 z).1]
      have hd1 : ∀ z, fderiv ℝ (fun t => phiDisc t 1) z (planeDir d) =
          if d = 0 then (-(2 * Real.pi)) * phiDisc z 0 else (-1) * phiDisc z 1 := by
        intro z
        have hcomp : fderiv ℝ (fun t => phiDisc t 1) z =
            (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp (fderiv ℝ phiDisc z) :=
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp z
            (contDiff_phiDisc.differentiable (by simp) z).hasFDerivAt).fderiv
        rw [hcomp, ContinuousLinearMap.comp_apply]
        fin_cases d
        · simp [(fderiv_phiDisc_0 z).2]
        · simp [(fderiv_phiDisc_1 z).2]
      refine ⟨max (2 * Real.pi) 1 * C, mul_nonneg (le_trans zero_le_one (le_max_right _ _)) hC0,
        fun y => ?_⟩
      rw [hstep u, hstep u]
      fin_cases d
      · dsimp only [Fin.zero_eta]
        have e0 : (fun z => fderiv ℝ (fun t => phiDisc t 0) z (planeDir 0)) =
            fun z => (2 * Real.pi) * phiDisc z 1 := funext fun z => by simpa using hd0 z
        have e1 : (fun z => fderiv ℝ (fun t => phiDisc t 1) z (planeDir 0)) =
            fun z => (-(2 * Real.pi)) * phiDisc z 0 := funext fun z => by simpa using hd1 z
        rw [e0, e1, hsmul u _ _ h1cd, hsmul u _ _ h0cd]
        constructor
        · rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
          calc (2 * Real.pi) * |pWord u (fun z => phiDisc z 1) y|
              ≤ max (2 * Real.pi) 1 * (C * Real.exp (-y 1)) :=
                mul_le_mul (le_max_left _ _) (hC y).2 (abs_nonneg _)
                  (le_trans zero_le_one (le_max_right _ _))
            _ = max (2 * Real.pi) 1 * C * Real.exp (-y 1) := (mul_assoc _ _ _).symm
        · rw [abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
          calc (2 * Real.pi) * |pWord u (fun z => phiDisc z 0) y|
              ≤ max (2 * Real.pi) 1 * (C * Real.exp (-y 1)) :=
                mul_le_mul (le_max_left _ _) (hC y).1 (abs_nonneg _)
                  (le_trans zero_le_one (le_max_right _ _))
            _ = max (2 * Real.pi) 1 * C * Real.exp (-y 1) := (mul_assoc _ _ _).symm
      · dsimp only [Fin.mk_one]
        have e0 : (fun z => fderiv ℝ (fun t => phiDisc t 0) z (planeDir 1)) =
            fun z => (-1 : ℝ) * phiDisc z 0 := funext fun z => by simpa using hd0 z
        have e1 : (fun z => fderiv ℝ (fun t => phiDisc t 1) z (planeDir 1)) =
            fun z => (-1 : ℝ) * phiDisc z 1 := funext fun z => by simpa using hd1 z
        rw [e0, e1, hsmul u _ _ h0cd, hsmul u _ _ h1cd]
        constructor
        · rw [abs_mul, abs_neg, abs_one, one_mul, mul_assoc]
          calc |pWord u (fun z => phiDisc z 0) y|
              ≤ 1 * (C * Real.exp (-y 1)) := by rw [one_mul]; exact (hC y).1
            _ ≤ max (2 * Real.pi) 1 * (C * Real.exp (-y 1)) :=
                mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hC0 (Real.exp_pos _).le)
        · rw [abs_mul, abs_neg, abs_one, one_mul, mul_assoc]
          calc |pWord u (fun z => phiDisc z 1) y|
              ≤ 1 * (C * Real.exp (-y 1)) := by rw [one_mul]; exact (hC y).2
            _ ≤ max (2 * Real.pi) 1 * (C * Real.exp (-y 1)) :=
                mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hC0 (Real.exp_pos _).le)
  refine ⟨(EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_phiDisc, fun w => ?_⟩
  obtain ⟨C, hC0, hC⟩ := hcs w.length w rfl
  refine ⟨C, hC0, fun y => ?_⟩
  have h1 : -((1 : ℕ) : ℝ) * y 1 = -y 1 := by simp
  rw [h1]
  fin_cases i
  · exact (hC y).1
  · exact (hC y).2

/-- Chain rule term `(coeff, (a, b))` for differentiating `a(y) * F(phiDisc y)`. -/
abbrev ETerm : Type := (PlaneCoord → ℝ) × (ℕ × ℕ)

def eEval (L : List ETerm) (G : ℕ × ℕ → PlaneCoord → ℝ) : PlaneCoord → ℝ :=
  fun y => (L.map fun t => t.1 y * G t.2 (phiDisc y)).sum

def eStep (d : Fin 2) : List ETerm → List ETerm
  | [] => []
  | t :: L =>
      (fun y => fderiv ℝ t.1 y (planeDir d), t.2) ::
      (fun y => t.1 y * (fderiv ℝ phiDisc y (planeDir d)) 0, (t.2.1 + 1, t.2.2)) ::
      (fun y => t.1 y * (fderiv ℝ phiDisc y (planeDir d)) 1, (t.2.1, t.2.2 + 1)) ::
      eStep d L

def eTerms (a : PlaneCoord → ℝ) : List (Fin 2) → List ETerm
  | [] => [(a, (0, 0))]
  | d :: w => eStep d (eTerms a w)

lemma eStep_mem (d : Fin 2) (L : List ETerm) (s : ETerm) (hs : s ∈ eStep d L) :
    ∃ t ∈ L,
      s = (fun y => fderiv ℝ t.1 y (planeDir d), t.2) ∨
      s = (fun y => t.1 y * (fderiv ℝ phiDisc y (planeDir d)) 0, (t.2.1 + 1, t.2.2)) ∨
      s = (fun y => t.1 y * (fderiv ℝ phiDisc y (planeDir d)) 1, (t.2.1, t.2.2 + 1)) := by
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

lemma eTerms_order (a : PlaneCoord → ℝ) (w : List (Fin 2)) :
    ∀ t ∈ eTerms a w, t.2.1 + t.2.2 ≤ w.length := by
  induction w with
  | nil =>
    intro t ht; simp only [eTerms, List.mem_singleton] at ht; subst ht; simp
  | cons d w ih =>
    intro s hs
    obtain ⟨t, ht, h⟩ := eStep_mem d _ s hs
    have hle := ih t ht
    rw [List.length_cons]
    rcases h with rfl | rfl | rfl <;> (dsimp only; omega)

lemma eTerms_decay {a : PlaneCoord → ℝ} (ha : ExpDecay 1 a) (w : List (Fin 2)) :
    ∀ t ∈ eTerms a w, ExpDecay (1 + t.2.1 + t.2.2) t.1 := by
  have hd_phi : ∀ (d i : Fin 2), ExpDecay 1 (fun y => (fderiv ℝ phiDisc y (planeDir d)) i) := by
    intro d i
    have h := expDecay_deriv (expDecay_phiDisc i) d
    have heq : (fun y => fderiv ℝ (fun z => phiDisc z i) y (planeDir d)) =
        fun y => (fderiv ℝ phiDisc y (planeDir d)) i := by
      funext y
      have hc : fderiv ℝ (fun z => phiDisc z i) y =
          (EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ phiDisc y) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp y
          (contDiff_phiDisc.differentiable (by simp) y).hasFDerivAt).fderiv
      rw [hc, ContinuousLinearMap.comp_apply]
      rfl
    rwa [heq] at h
  induction w with
  | nil =>
    intro t ht
    simp only [eTerms, List.mem_singleton] at ht; subst ht
    simpa using ha
  | cons d w ih =>
    intro s hs
    obtain ⟨t, ht, h⟩ := eStep_mem d _ s hs
    have hdec := ih t ht
    rcases h with rfl | rfl | rfl
    · exact expDecay_deriv hdec d
    · have hm := expDecay_mul hdec (hd_phi d 0)
      have hadd : 1 + t.2.1 + t.2.2 + 1 = 1 + (t.2.1 + 1) + t.2.2 := by omega
      rwa [hadd] at hm
    · have hm := expDecay_mul hdec (hd_phi d 1)
      have hadd : 1 + t.2.1 + t.2.2 + 1 = 1 + t.2.1 + (t.2.2 + 1) := by omega
      rwa [hadd] at hm

private lemma pbTest_loc {U : Set PlaneCoord} {φ : PlaneCoord → ℝ}
    (hφ : IsChartTestFunction U φ) (v : PlaneCoord) :
    IsChartTestFunction U (fun x => fderiv ℝ φ x v) := by
  have hs : tsupport (fun x => fderiv ℝ φ x v) ⊆ tsupport φ := by
    apply closure_minimal _ isClosed_closure
    intro x hx
    apply support_fderiv_subset ℝ
    intro hzero
    exact hx (by simp [hzero])
  refine ⟨?_, hφ.2.1.of_isClosed_subset isClosed_closure hs, hs.trans hφ.2.2⟩
  intro m
  exact ((hφ.1 (m + 1)).fderiv_right (by exact_mod_cast le_rfl)).clm_apply contDiff_const

lemma pbAdd_loc {U : Set PlaneCoord} (hU : IsOpen U) {v : PlaneCoord}
    {f g F G : PlaneCoord → ℝ} (hf : chartWeakDeriv U v f F) (hg : chartWeakDeriv U v g G) :
    chartWeakDeriv U v (fun x => f x + g x) (fun x => F x + G x) := by
  refine ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, fun φ hφ => ?_⟩
  have hd := pbTest_loc hφ v
  simp only [add_mul]
  rw [integral_add (hd.integrableOn_mul hU hf.1) (hd.integrableOn_mul hU hg.1),
    integral_add (hφ.integrableOn_mul hU hf.2.1) (hφ.integrableOn_mul hU hg.2.1),
    hf.2.2 φ hφ, hg.2.2 φ hφ, neg_add]

private lemma pbZero_loc (U : Set PlaneCoord) (v : PlaneCoord) :
    chartWeakDeriv U v (fun _ => 0) (fun _ => 0) :=
  ⟨(locallyIntegrable_const (0 : ℝ)).locallyIntegrableOn U,
    (locallyIntegrable_const (0 : ℝ)).locallyIntegrableOn U, fun _ _ => by simp⟩

private lemma pbComm_loc {U : Set PlaneCoord} {v w : PlaneCoord} {h g h' q : PlaneCoord → ℝ}
    (a : chartWeakDeriv U v h g) (b : chartWeakDeriv U w h h') (c : chartWeakDeriv U v h' q) :
    chartWeakDeriv U w g q := by
  refine ⟨a.2.1, c.2.1, fun φ hφ => ?_⟩
  have h1 := a.2.2 _ (pbTest_loc hφ w)
  have h2 := b.2.2 _ (pbTest_loc hφ v)
  have h3 := c.2.2 φ hφ
  have e : (fun x => h x * fderiv ℝ (fun y => fderiv ℝ φ y w) x v) =
      fun x => h x * fderiv ℝ (fun y => fderiv ℝ φ y v) x w := by
    funext x
    have h1' : ∀ y, HasFDerivAt φ (fderiv ℝ φ y) y := fun y =>
      ((hφ.1 1).differentiable le_rfl y).hasFDerivAt
    have hd : ContDiff ℝ (1 : ℕ) (fderiv ℝ φ) := (hφ.1 2).fderiv_right (by exact_mod_cast le_rfl)
    have h2' : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) x) x :=
      (hd.differentiable le_rfl x).hasFDerivAt
    have he : ∀ u : PlaneCoord, fderiv ℝ (fun y => fderiv ℝ φ y u) x =
        (fderiv ℝ (fderiv ℝ φ) x).flip u := fun u => by
      have hc := h2'.clm_apply (hasFDerivAt_const u x)
      rw [hc.fderiv, ContinuousLinearMap.comp_zero, zero_add]
    rw [he w, he v, ContinuousLinearMap.flip_apply, ContinuousLinearMap.flip_apply,
      second_derivative_symmetric h1' h2' v w]
  rw [e] at h1
  linarith

private lemma pbPartials_loc {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ}
    {f : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ}
    (hG : HasChartWeakJet U k 2 f G) :
    ∀ a b : ℕ, a + b + 1 ≤ k →
      chartWeakDeriv U (planeDir 0) (G (a, b)) (G (a + 1, b)) ∧
      chartWeakDeriv U (planeDir 1) (G (a, b)) (G (a, b + 1)) := by
  have hp : IsSobolevExponent (2 : ℝ≥0∞) := ⟨by norm_num, ENNReal.ofNat_lt_top⟩
  have hmem : ∀ m : ℕ × ℕ, m ∈ chartMultiIndices k ↔ m.1 + m.2 ≤ k := by
    intro m; simp [chartMultiIndices]; omega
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
    have e := weakWordUnique_ae U hU _ f f (G m) c Filter.EventuallyEq.rfl ha hc
    refine ⟨locallyIntegrableOn_of_locallyIntegrable_restrict (hap.locallyIntegrable hp.1.le),
      hd.2.1, fun φ hφ => ?_⟩
    rw [← hd.2.2 φ hφ]
    refine integral_congr_ae ?_
    filter_upwards [e] with x hx; rw [hx]
  have hx : ∀ a b : ℕ, a + b + 1 ≤ k →
      chartWeakDeriv U (planeDir 0) (G (a, b)) (G (a + 1, b)) := fun a b h =>
    hstep ((hmem _).2 (by omega)) ((hmem _).2 (by omega)) (by simp [chartDirectionWord, List.replicate_succ])
  intro a b h
  refine ⟨hx a b h, ?_⟩
  induction a generalizing b with
  | zero =>
    exact hstep ((hmem _).2 (by omega)) ((hmem _).2 (by omega))
      (by simp [chartDirectionWord, List.replicate_succ])
  | succ a ih =>
    exact pbComm_loc (hx a b (by omega)) (ih b (by omega)) (hx a (b + 1) (by omega))

private lemma eStep_weak {W : Set PlaneCoord} (hW : IsOpen W) {d : Fin 2}
    {G : ℕ × ℕ → PlaneCoord → ℝ} (L : List ETerm)
    (hs : ∀ t ∈ L, ContDiff ℝ ∞ t.1)
    (hG : ∀ t ∈ L, chartWeakDeriv W (planeDir d) (fun y => G t.2 (phiDisc y))
      (fun y => (fderiv ℝ phiDisc y (planeDir d)) 0 * G (t.2.1 + 1, t.2.2) (phiDisc y) +
        (fderiv ℝ phiDisc y (planeDir d)) 1 * G (t.2.1, t.2.2 + 1) (phiDisc y))) :
    chartWeakDeriv W (planeDir d) (eEval L G) (eEval (eStep d L) G) := by
  induction L with
  | nil =>
    change chartWeakDeriv W (planeDir d) (fun _ => 0) (fun _ => 0)
    exact pbZero_loc W (planeDir d)
  | cons t L ih =>
    have ht_sm : ∀ r : ℕ, ContDiffOn ℝ r t.1 W := fun r =>
      ((hs t (List.mem_cons_self _ _)).of_le (by exact_mod_cast le_top)).contDiffOn
    have hm := weakMultiplier W hW (planeDir d) t.1 (fun y => G t.2 (phiDisc y)) _ ht_sm
      (hG t (List.mem_cons_self _ _))
    have hrec := ih (fun u hu => hs u (List.mem_cons_of_mem _ hu))
      (fun u hu => hG u (List.mem_cons_of_mem _ hu))
    have hsum := pbAdd_loc hW hm hrec
    have heq : (fun y =>
        (t.1 y * ((fderiv ℝ phiDisc y (planeDir d)) 0 * G (t.2.1 + 1, t.2.2) (phiDisc y) +
          (fderiv ℝ phiDisc y (planeDir d)) 1 * G (t.2.1, t.2.2 + 1) (phiDisc y)) +
          G t.2 (phiDisc y) * fderiv ℝ t.1 y (planeDir d)) + eEval (eStep d L) G y) =
        eEval (eStep d (t :: L)) G := by
      funext y; simp only [eEval, eStep, List.map_cons, List.sum_cons]; ring
    rw [heq] at hsum
    exact hsum

/-- Local weak derivative identity for `a(y) * F(phiDisc y)` on a small ball in `{y | R < y 1}`. -/
lemma eTerms_weak_ball {r : ℝ} (hr : 0 < r) {m : ℕ}
    {F : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ}
    (hG : HasChartWeakJet (Metric.ball (0 : PlaneCoord) r) m 2 F G)
    {a : PlaneCoord → ℝ} (ha : ExpDecay 1 a)
    {y₀ : PlaneCoord} (hy₀ : -Real.log (r / 2) < y₀ 1) :
    ∃ B : Set PlaneCoord, IsOpen B ∧ y₀ ∈ B ∧
      ∀ w : List (Fin 2), w.length ≤ m →
        chartWeakDerivWord B (w.map planeDir)
          (fun y => a y * F (phiDisc y)) (eEval (eTerms a w) G) := by
  have hr2 : 0 < r / 2 := by linarith
  let U₀ : Set PlaneCoord := {y : PlaneCoord | -Real.log (r / 2) < y 1}
  have hU₀_open : IsOpen U₀ :=
    isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  obtain ⟨U₁, U₁', σ, hU₁_open, hU₁'_open, hy₀U₁, hU₁_sub, hσ_sm, hmaps_1, hmaps_2, hleft, hright⟩ :=
    ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op.local_inverse hU₀_open
      (fun r' => (contDiff_phiDisc.of_le (by exact_mod_cast le_top)).contDiffOn)
      (fun y _ => bijective_fderiv_phiDisc y) hy₀
  have hU₁_img : phiDisc '' U₁ = U₁' := by
    refine Subset.antisymm (hmaps_1.image_subset) ?_
    intro z hz
    exact ⟨σ z, hmaps_2 hz, hright z hz⟩
  have hinvU₁ : HasSmoothChartInverse U₁ phiDisc :=
    ⟨by rw [hU₁_img]; exact hU₁'_open, σ, fun r' => by rw [hU₁_img]; exact hσ_sm r',
      fun x hx => hleft x hx⟩
  obtain ⟨ε, hε, hball_sub⟩ := Metric.isOpen_iff.mp hU₁_open y₀ hy₀U₁
  let B : Set PlaneCoord := Metric.ball y₀ (ε / 2)
  have hB_open : IsOpen B := Metric.isOpen_ball
  have hy₀B : y₀ ∈ B := Metric.mem_ball_self (by linarith)
  have hB_rel : IsChartRelCompact B U₁ := by
    have hcl : closure B ⊆ Metric.closedBall y₀ (ε / 2) :=
      closure_minimal Metric.ball_subset_closedBall (isCompact_closedBall y₀ (ε / 2)).isClosed
    exact ⟨(isCompact_closedBall y₀ (ε / 2)).of_isClosed_subset isClosed_closure hcl,
      hcl.trans ((Metric.closedBall_subset_ball (by linarith : ε / 2 < ε)).trans hball_sub)⟩
  let V' : Set PlaneCoord := Metric.ball (0 : PlaneCoord) (3 * r / 4)
  have hV'_open : IsOpen V' := Metric.isOpen_ball
  have hV'_rel : IsChartRelCompact V' (Metric.ball (0 : PlaneCoord) r) := by
    have hcl : closure V' ⊆ Metric.closedBall (0 : PlaneCoord) (3 * r / 4) :=
      closure_minimal Metric.ball_subset_closedBall
        (isCompact_closedBall (0 : PlaneCoord) (3 * r / 4)).isClosed
    exact ⟨(isCompact_closedBall (0 : PlaneCoord) (3 * r / 4)).of_isClosed_subset isClosed_closure hcl,
      hcl.trans (Metric.closedBall_subset_ball (by linarith))⟩
  have hmaps_U₁ : MapsTo phiDisc U₁ (Metric.ball (0 : PlaneCoord) r) := by
    intro y hy
    have hy1 : -Real.log (r / 2) < y 1 := hU₁_sub hy
    rw [Metric.mem_ball, dist_zero_right, norm_phiDisc]
    calc Real.exp (-y 1) < Real.exp (Real.log (r / 2)) :=
          Real.exp_lt_exp.mpr (by linarith)
      _ = r / 2 := Real.exp_log hr2
      _ < r := by linarith
  have hmaps_clB : MapsTo phiDisc (closure B) V' := by
    intro y hy
    have hy1 : -Real.log (r / 2) < y 1 := hU₁_sub (hB_rel.2 hy)
    rw [Metric.mem_ball, dist_zero_right, norm_phiDisc]
    calc Real.exp (-y 1) < Real.exp (Real.log (r / 2)) :=
          Real.exp_lt_exp.mpr (by linarith)
      _ = r / 2 := Real.exp_log hr2
      _ < 3 * r / 4 := by linarith
  have hp : IsSobolevExponent (2 : ℝ≥0∞) := ⟨by norm_num, ENNReal.ofNat_lt_top⟩
  have hV'_sub : V' ⊆ Metric.ball (0 : PlaneCoord) r := subset_closure.trans hV'_rel.2
  have hpart := pbPartials_loc Metric.isOpen_ball hG
  have hwd_sub : ∀ {v : PlaneCoord} {f₀ g₀ : PlaneCoord → ℝ},
      chartWeakDeriv (Metric.ball (0 : PlaneCoord) r) v f₀ g₀ → chartWeakDeriv V' v f₀ g₀ := by
    intro v f₀ g₀ h
    refine ⟨h.1.mono_set hV'_sub, h.2.1.mono_set hV'_sub, fun φ hφ => ?_⟩
    have hφU : IsChartTestFunction (Metric.ball (0 : PlaneCoord) r) φ :=
      ⟨hφ.1, hφ.2.1, hφ.2.2.trans hV'_sub⟩
    have hzero_fd : ∀ {S : Set PlaneCoord}, tsupport φ ⊆ S → ∀ x ∈ Sᶜ, fderiv ℝ φ x = 0 := by
      intro S hS x hx
      have hnot : x ∉ tsupport φ := fun hm => hx (hS hm)
      have hloc : φ =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with y hy
        exact image_eq_zero_of_nmem_tsupport hy
      rw [hloc.fderiv_eq]
      change fderiv ℝ (fun _ : PlaneCoord => (0 : ℝ)) x = 0
      simp
    have h1 : (∫ x in V', f₀ x * fderiv ℝ φ x v) =
        ∫ x in Metric.ball (0 : PlaneCoord) r, f₀ x * fderiv ℝ φ x v :=
      (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        simp [hzero_fd hφ.2.2 x hx]).trans
      (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        simp [hzero_fd hφU.2.2 x hx]).symm
    have h2 : (∫ x in V', g₀ x * φ x) = ∫ x in Metric.ball (0 : PlaneCoord) r, g₀ x * φ x :=
      (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        simp [image_eq_zero_of_nmem_tsupport fun hm => hx (hφ.2.2 hm)]).trans
      (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        simp [image_eq_zero_of_nmem_tsupport fun hm => hx (hφU.2.2 hm)]).symm
    rw [h1, h2]
    exact h.2.2 φ hφU
  have hpull_G : ∀ (α : ℕ × ℕ), α.1 + α.2 + 1 ≤ m → ∀ d : Fin 2,
      chartWeakDeriv B (planeDir d) (fun y => G α (phiDisc y))
        (fun y => (fderiv ℝ phiDisc y (planeDir d)) 0 * G (α.1 + 1, α.2) (phiDisc y) +
          (fderiv ℝ phiDisc y (planeDir d)) 1 * G (α.1, α.2 + 1) (phiDisc y)) := by
    intro α hα d
    have hm0 : α ∈ chartMultiIndices m := by simp [chartMultiIndices]; omega
    have hm1 : (α.1 + 1, α.2) ∈ chartMultiIndices m := by simp [chartMultiIndices]; omega
    have hm2 : (α.1, α.2 + 1) ∈ chartMultiIndices m := by simp [chartMultiIndices]; omega
    have hwp := weakPullback U₁ (Metric.ball 0 r) hU₁_open Metric.isOpen_ball phiDisc
      (fun r' => (contDiff_phiDisc.of_le (by exact_mod_cast le_top)).contDiffOn)
      hmaps_U₁ hinvU₁ B hB_open hB_rel V' hV'_open hV'_rel hmaps_clB 2 hp (G α)
      (fun i => if i = 0 then G (α.1 + 1, α.2) else G (α.1, α.2 + 1))
      ((hG α hm0).2.mono_measure (Measure.restrict_mono hV'_sub le_rfl))
      (fun i => by
        fin_cases i
        · exact ⟨hwd_sub (hpart α.1 α.2 hα).1,
            (hG _ hm1).2.mono_measure (Measure.restrict_mono hV'_sub le_rfl)⟩
        · exact ⟨hwd_sub (hpart α.1 α.2 hα).2,
            (hG _ hm2).2.mono_measure (Measure.restrict_mono hV'_sub le_rfl)⟩)
      (planeDir d)
    simpa [Fin.sum_univ_two] using hwp
  refine ⟨B, hB_open, hy₀B, fun w hw => ?_⟩
  induction w with
  | nil =>
    change (fun y => a y * F (phiDisc y)) =ᵐ[volume.restrict B] eEval [(a, (0, 0))] G
    have h0 : F =ᵐ[volume.restrict (Metric.ball 0 r)] G (0, 0) :=
      (hG (0, 0) (by simp [chartMultiIndices])).1
    have h0V' : F =ᵐ[volume.restrict V'] G (0, 0) :=
      ae_restrict_of_ae_restrict_of_subset hV'_sub h0
    obtain ⟨M, _, hmap⟩ := map_restrict_le U₁ hU₁_open phiDisc
      (fun r' => (contDiff_phiDisc.of_le (by exact_mod_cast le_top)).contDiffOn)
      hinvU₁ B hB_open hB_rel V' hV'_open hmaps_clB
    have hcomp_ae : (fun y => F (phiDisc y)) =ᵐ[volume.restrict B] fun y => G (0, 0) (phiDisc y) := by
      have hae_map : ∀ᵐ z ∂(Measure.map phiDisc (volume.restrict B)), F z = G (0, 0) z :=
        (Measure.absolutelyContinuous_of_le_smul hmap) h0V'
      exact ae_of_ae_map (contDiff_phiDisc.continuous.aemeasurable) hae_map
    filter_upwards [hcomp_ae] with y hy
    simp [eEval, hy]
  | cons d w ih =>
    have hw_lt : w.length < m := by simpa using hw
    refine ⟨eEval (eTerms a w) G, ih (le_of_lt hw_lt), ?_⟩
    exact eStep_weak hB_open (eTerms a w)
      (fun t ht => (eTerms_decay ha w t ht).1)
      (fun t ht => hpull_G t.2 (by have := eTerms_order a w t ht; omega) d)

def det2 (L : PlaneCoord →L[ℝ] PlaneCoord) : ℝ :=
  L (planeDir 0) 0 * L (planeDir 1) 1 - L (planeDir 0) 1 * L (planeDir 1) 0

lemma det2_ne_zero_iff_bijective (L : PlaneCoord →L[ℝ] PlaneCoord) :
    det2 L ≠ 0 ↔ Function.Bijective L := by
  have hp00 : planeDir 0 0 = 1 := by simp [planeDir, EuclideanSpace.single_apply]
  have hp01 : planeDir 0 1 = 0 := by simp [planeDir, EuclideanSpace.single_apply]
  have hp10 : planeDir 1 0 = 0 := by simp [planeDir, EuclideanSpace.single_apply]
  have hp11 : planeDir 1 1 = 1 := by simp [planeDir, EuclideanSpace.single_apply]
  constructor
  · intro hdet
    have hinjL : Function.Injective L := by
      intro v w hvw
      set u := v - w
      have hLu : L u = 0 := by simp [u, map_sub, hvw]
      have hu_dec : u = u 0 • planeDir 0 + u 1 • planeDir 1 := by
        ext k; fin_cases k <;> simp [hp00, hp01, hp10, hp11]
      have hLu_dec : L u = u 0 • L (planeDir 0) + u 1 • L (planeDir 1) := by
        conv_lhs => rw [hu_dec, map_add, _root_.map_smul, _root_.map_smul]
      have e0 : u 0 * L (planeDir 0) 0 + u 1 * L (planeDir 1) 0 = 0 := by
        have := congrFun hLu_dec 0; rw [hLu] at this; simpa using this.symm
      have e1 : u 0 * L (planeDir 0) 1 + u 1 * L (planeDir 1) 1 = 0 := by
        have := congrFun hLu_dec 1; rw [hLu] at this; simpa using this.symm
      have hu0 : u 0 = 0 := by
        have : u 0 * det2 L = 0 := by
          dsimp [det2]; linear_combination L (planeDir 1) 1 * e0 - L (planeDir 1) 0 * e1
        exact (mul_eq_zero.mp this).resolve_right hdet
      have hu1 : u 1 = 0 := by
        have : u 1 * det2 L = 0 := by
          dsimp [det2]; linear_combination L (planeDir 0) 0 * e1 - L (planeDir 0) 1 * e0
        exact (mul_eq_zero.mp this).resolve_right hdet
      ext k; fin_cases k
      · exact sub_eq_zero.mp hu0
      · exact sub_eq_zero.mp hu1
    exact ⟨hinjL, LinearMap.surjective_of_injective (f := L.toLinearMap) hinjL⟩
  · intro hbijL hdet
    by_cases h00 : L (planeDir 0) 0 ≠ 0
    · let v : PlaneCoord := L (planeDir 1) 0 • planeDir 0 - L (planeDir 0) 0 • planeDir 1
      have hv_ne : v ≠ 0 := fun hv => h00 (by
        have := congrFun hv 1
        simp only [v, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, hp01, hp11] at this
        linarith)
      have hLv : L v = 0 := by
        ext k; fin_cases k
        · simp only [v, map_sub, _root_.map_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
          change L (planeDir 1) 0 * L (planeDir 0) 0 - L (planeDir 0) 0 * L (planeDir 1) 0 = 0
          ring
        · simp only [v, map_sub, _root_.map_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
          change L (planeDir 1) 0 * L (planeDir 0) 1 - L (planeDir 0) 0 * L (planeDir 1) 1 = 0
          dsimp [det2] at hdet; linarith
      exact hv_ne (hbijL.1 (by rw [hLv, map_zero]))
    · push_neg at h00
      by_cases h01 : L (planeDir 0) 1 ≠ 0
      · let v : PlaneCoord := L (planeDir 1) 1 • planeDir 0 - L (planeDir 0) 1 • planeDir 1
        have hv_ne : v ≠ 0 := fun hv => h01 (by
          have := congrFun hv 1
          simp only [v, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, hp01, hp11] at this
          linarith)
        have hLv : L v = 0 := by
          ext k; fin_cases k
          · simp only [v, map_sub, _root_.map_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
            change L (planeDir 1) 1 * L (planeDir 0) 0 - L (planeDir 0) 1 * L (planeDir 1) 0 = 0
            dsimp [det2] at hdet; linarith
          · simp only [v, map_sub, _root_.map_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
            change L (planeDir 1) 1 * L (planeDir 0) 1 - L (planeDir 0) 1 * L (planeDir 1) 1 = 0
            ring
        exact hv_ne (hbijL.1 (by rw [hLv, map_zero]))
      · push_neg at h01
        have hL0 : L (planeDir 0) = 0 := by ext k; fin_cases k <;> assumption
        have hne0 : planeDir 0 ≠ 0 := fun h => by
          have := congrFun h 0; simp [hp00] at this
        exact hne0 (hbijL.1 (by rw [hL0, map_zero]))

lemma mat_mulVec_sub_eq {ι : Type*} [Fintype ι] (a₀ a₁ : ℝ)
    (N J : Matrix ι ι ℝ) (v : ι → ℝ) (i : ι) :
    ∑ j, N i j * (a₀ * v j - a₁ * (J.mulVec v) j) =
      ∑ j, (a₀ * N i j - a₁ * (N * J) i j) * v j := by
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => by ring
  · simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => by ring

end ExpDecayAndChainRule

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Inclusions.Target
end
