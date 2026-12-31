import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small.Linearity
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small.DiscDecay

/-!
# Helper Lemmas for Removable Singularity on Cylinder Ends

Provides `discLogInvCLM` (the inverse of `discLogCLM`), `differentiableAt_complex_of_real_fderiv`,
and `isConnected_punctured_ball` (proved directly as the continuous `disc`-image of a half-plane).
-/

noncomputable section

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open Set Topology Filter
open scoped ContDiff

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small

lemma plane_apply_one (s t : ℝ) : (plane s t) 1 = s := by
  change (!₂[t, s] : PlaneCoord) 1 = s
  simp

lemma plane_apply_zero (s t : ℝ) : (plane s t) 0 = t := by
  change (!₂[t, s] : PlaneCoord) 0 = t
  simp

/-- Continuous linear inverse of `discLogCLM`. -/
def discLogInvCLM : ℂ →L[ℝ] PlaneCoord :=
  ((-(1 / (2 * Real.pi))) • Complex.imCLM).smulRight (planeDir 0) +
  ((-1 : ℝ) • Complex.reCLM).smulRight (planeDir 1)

lemma discLogCLM_comp_inv (z : ℂ) : discLogCLM (discLogInvCLM z) = z := by
  have hpi : (2 : ℝ) * Real.pi ≠ 0 := by positivity
  simp only [discLogInvCLM, map_add, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply,
    Complex.imCLM_apply, Complex.reCLM_apply, map_smul, discLogCLM_planeDir, discDirCoeff,
    ↓reduceIte, Fin.one_eq_zero_iff, OfNat.one_ne_ofNat]
  apply Complex.ext
  · simp
  · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, mul_zero, mul_one, zero_mul, add_zero, zero_add, neg_zero]
    field_simp [hpi]

lemma discLogInvCLM_comp (y : PlaneCoord) : discLogInvCLM (discLogCLM y) = y := by
  have hpi : (2 : ℝ) * Real.pi ≠ 0 := by positivity
  ext i
  fin_cases i
  · simp only [discLogInvCLM, discLogCLM_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply,
      Complex.imCLM_apply, Complex.reCLM_apply, PiLp.add_apply, PiLp.smul_apply,
      planeDir, EuclideanSpace.single_apply, ↓reduceIte, Fin.zero_eta, Fin.mk_one,
      Fin.one_eq_zero_iff, OfNat.one_ne_ofNat, smul_zero, add_zero]
    simp only [Complex.add_im, Complex.neg_im, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_ofNat,
      mul_zero, mul_one, zero_mul, add_zero, neg_zero, smul_eq_mul]
    field_simp [hpi]
  · simp only [discLogInvCLM, discLogCLM_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply,
      Complex.imCLM_apply, Complex.reCLM_apply, PiLp.add_apply, PiLp.smul_apply,
      planeDir, EuclideanSpace.single_apply, ↓reduceIte, Fin.zero_eta, Fin.mk_one,
      Fin.zero_eq_one_iff, OfNat.zero_ne_ofNat, smul_zero, zero_add]
    simp [smul_eq_mul]

/-- A real Fréchet derivative `L : ℂ →L[ℝ] ℂ` commuting with `I * ·` gives `DifferentiableAt ℂ`. -/
lemma differentiableAt_complex_of_real_fderiv {f : ℂ → ℂ} {L : ℂ →L[ℝ] ℂ} {z : ℂ}
    (hf : HasFDerivAt f L z) (hI : ∀ v : ℂ, L (Complex.I * v) = Complex.I * L v) :
    DifferentiableAt ℂ f z := by
  have hmul : ∀ v : ℂ, L v = v * L 1 := by
    intro v
    have hv : v = v.re • (1 : ℂ) + v.im • (Complex.I * 1) := by
      apply Complex.ext <;> simp
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul, hI 1]
    simp only [Complex.real_smul]
    rw [← mul_assoc, ← add_mul]
    congr 1
    apply Complex.ext <;> simp
  have hderiv : HasDerivAt f (L 1) z := by
    rw [hasDerivAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero]
    rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hf
    refine hf.congr' (Eventually.of_forall fun h => ?_) EventuallyEq.rfl
    have hsm : (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (L 1)) h = L h := by
      change h * L 1 = L h
      exact (hmul h).symm
    dsimp only; rw [hsm]
  exact hderiv.differentiableAt

/-- Punctured open ball in `ℂ` is connected (it is the continuous `disc`-image of a half-plane). -/
lemma isConnected_punctured_ball {r : ℝ} (hr : 0 < r) :
    IsConnected (Metric.ball (0 : ℂ) r \ {0}) := by
  let H : Set PlaneCoord := {y : PlaneCoord | -Real.log r < y 1}
  have hH_conv : Convex ℝ H :=
    (convex_Ioi (-Real.log r)).linear_preimage
      (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).toLinearMap
  have hH_ne : H.Nonempty := ⟨plane (-Real.log r + 1) 0, by simp [H, plane_apply_one]⟩
  have hH_conn : IsConnected H := ⟨hH_ne, hH_conv.isPreconnected⟩
  have himg : disc '' H = Metric.ball (0 : ℂ) r \ {0} := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right, norm_disc]
        have : -y 1 < Real.log r := by linarith [show -Real.log r < y 1 from hy]
        calc Real.exp (-y 1) < Real.exp (Real.log r) := Real.exp_lt_exp.mpr this
          _ = r := Real.exp_log hr
      · rw [mem_singleton_iff]
        intro h0
        exact (Real.exp_pos (-y 1)).ne' (by rw [← norm_disc y, h0, norm_zero])
    · rintro ⟨hzr, hz0⟩
      have hnpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have hnlt : ‖z‖ < r := by simpa [Metric.mem_ball] using hzr
      refine ⟨plane (-Real.log ‖z‖) (-Complex.arg z / (2 * Real.pi)), ?_, disc_plane_log_arg hz0⟩
      show -Real.log r < (plane (-Real.log ‖z‖) (-Complex.arg z / (2 * Real.pi))) 1
      rw [plane_apply_one]
      linarith [Real.log_lt_log hnpos hnlt]
  rw [← himg]
  exact hH_conn.image disc contDiff_disc.continuous.continuousOn

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small
