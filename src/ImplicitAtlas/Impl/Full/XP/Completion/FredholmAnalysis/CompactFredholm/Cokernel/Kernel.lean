import ImplicitAtlas.Specs.Full.EL.NormalizedElliptic
import ImplicitAtlas.Impl.Full.DM.Deformation.RiemannRoch.MittagLeffler.Solve

/-!
# The Cauchy kernel `z / |z|²` on the coordinate plane

The two real components of the Cauchy kernel give a bounded operator on compactly supported `L²`
data which solves the constant coefficient equation `∂̄` in the weak sense.  This is the local right
inverse used to show that `∇^{0,1}` on the compact normalization has finite dimensional cokernel.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Cokernel

open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.DM.Impl.Deformation.RiemannRoch.ResidueAux (dbar)
open ImplicitAtlas.Full.DM.Impl.Deformation.RiemannRoch.MittagLeffler.SolveAux
  (pompeiu locallyIntegrable_inv)
open MeasureTheory Set Metric Filter
open scoped ENNReal Topology

/-- The `j`-th component of the kernel `z / |z|²`. -/
def kj (j : Fin 2) (z : PlaneCoord) : ℝ := z j / ‖z‖ ^ 2

/-- Convolution with the `j`-th kernel. -/
def solT (j : Fin 2) (g : PlaneCoord → ℝ) (x : PlaneCoord) : ℝ := ∫ y, kj j (x - y) * g y

/-- The coordinate plane as the complex plane. -/
def plane : PlaneCoord ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

theorem plane_apply (z : PlaneCoord) : plane z = z 0 + z 1 * Complex.I :=
  Complex.orthonormalBasisOneI_repr_symm_apply z

theorem plane_dir0 : plane (planeDir 0) = 1 := by
  rw [plane_apply]; simp [planeDir]

theorem plane_dir1 : plane (planeDir 1) = Complex.I := by
  rw [plane_apply]; simp [planeDir]

theorem measurable_kj (j : Fin 2) : Measurable (kj j) := by
  have h : Measurable fun z : PlaneCoord => z j :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable
  exact h.div (measurable_norm.pow_const 2)

theorem abs_kj_le (j : Fin 2) (z : PlaneCoord) : |kj j z| ≤ ‖z‖⁻¹ := by
  unfold kj
  rcases eq_or_ne z 0 with h | h
  · simp [h]
  have hz : 0 < ‖z‖ := norm_pos_iff.2 h
  have h1 : |z j| ≤ ‖z‖ := by
    rw [EuclideanSpace.norm_eq]
    refine Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun i => ‖z i‖ ^ 2) (fun i _ => sq_nonneg _)
      (Finset.mem_univ j)
  rw [abs_div, abs_of_pos (pow_pos hz 2), div_le_iff₀ (pow_pos hz 2)]
  refine h1.trans_eq ?_
  field_simp
  ring

theorem integrableOn_inv_norm (R : ℝ) :
    IntegrableOn (fun z : PlaneCoord => ‖z‖⁻¹) (closedBall 0 R) := by
  have h : IntegrableOn (fun u : ℂ => ‖u⁻¹‖) (closedBall 0 R) :=
    (locallyIntegrable_inv.integrableOn_isCompact (isCompact_closedBall _ _)).norm
  have h2 := (plane.measurePreserving.integrableOn_comp_preimage
    plane.toHomeomorph.measurableEmbedding).2 h
  have e1 : plane ⁻¹' closedBall 0 R = closedBall 0 R := by
    ext z
    simp [plane.norm_map]
  have e2 : (fun u : ℂ => ‖u⁻¹‖) ∘ plane = fun z => ‖z‖⁻¹ := by
    funext z
    rw [Function.comp_apply, norm_inv, plane.norm_map]
  rwa [e1, e2] at h2

/-- The kernel cut off at radius `R`. -/
def tk (j : Fin 2) (R : ℝ) : PlaneCoord → ℝ := (closedBall 0 R).indicator (kj j)

theorem integrable_tk (j : Fin 2) (R : ℝ) : Integrable (tk j R) := by
  refine (integrable_indicator_iff measurableSet_closedBall).2 ?_
  exact Integrable.mono' (integrableOn_inv_norm R) (measurable_kj j).aestronglyMeasurable
    (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact abs_kj_le j z)

theorem measurable_tk (j : Fin 2) (R : ℝ) : Measurable (tk j R) :=
  (measurable_kj j).indicator measurableSet_closedBall

theorem kj_mul_eq {g : PlaneCoord → ℝ} {c x : PlaneCoord} {ρ ρ' : ℝ} (j : Fin 2)
    (hg : ∀ y ∉ closedBall c ρ, g y = 0) (hx : x ∈ closedBall c ρ') (y : PlaneCoord) :
    kj j (x - y) * g y = tk j (ρ + ρ') (x - y) * g y := by
  by_cases hy : y ∈ closedBall c ρ
  · have h : x - y ∈ closedBall (0 : PlaneCoord) (ρ + ρ') := by
      rw [mem_closedBall_zero_iff, ← dist_eq_norm]
      refine (dist_triangle x c y).trans ?_
      rw [mem_closedBall] at hx hy
      rw [dist_comm c y]
      linarith
    unfold tk
    rw [indicator_of_mem h]
  · rw [hg y hy, mul_zero, mul_zero]

/-- Schur's test for a convolution kernel, in `ℝ≥0∞`. -/
theorem schur {K G : PlaneCoord → ℝ≥0∞} (hK : Measurable K) (hG : Measurable G) :
    ∫⁻ x, (∫⁻ y, K (x - y) * G y) ^ 2 ≤ (∫⁻ z, K z) ^ 2 * ∫⁻ y, G y ^ 2 := by
  have half : ∀ a : ℝ≥0∞, a ^ (1 / 2 : ℝ) * a ^ (1 / 2 : ℝ) = a := fun a => by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  have sq2 : ∀ a : ℝ≥0∞, (a ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = a := fun a => by
    rw [← ENNReal.rpow_mul]
    norm_num
  have sq2n : ∀ a : ℝ≥0∞, (a ^ (1 / 2 : ℝ)) ^ 2 = a := fun a => by
    rw [pow_two, half]
  have hsh : ∀ x : PlaneCoord, Measurable fun y => K (x - y) := fun x =>
    hK.comp (measurable_const.sub measurable_id)
  have hpt : ∀ x, (∫⁻ y, K (x - y) * G y) ^ 2 ≤
      (∫⁻ z, K z) * ∫⁻ y, K (x - y) * G y ^ 2 := by
    intro x
    have hpq : Real.IsConjExponent 2 2 := ⟨by norm_num, by norm_num⟩
    have hu : Measurable fun y => K (x - y) ^ (1 / 2 : ℝ) := (hsh x).pow_const _
    have hv : Measurable fun y => K (x - y) ^ (1 / 2 : ℝ) * G y := hu.mul hG
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq hu.aemeasurable hv.aemeasurable
    have e1 : (∫⁻ y, ((fun y => K (x - y) ^ (1 / 2 : ℝ)) *
        fun y => K (x - y) ^ (1 / 2 : ℝ) * G y) y) = ∫⁻ y, K (x - y) * G y := by
      refine lintegral_congr fun y => ?_
      rw [Pi.mul_apply, ← mul_assoc, half]
    have e2 : (∫⁻ y, (K (x - y) ^ (1 / 2 : ℝ)) ^ (2 : ℝ)) = ∫⁻ z, K z := by
      rw [← (Measure.measurePreserving_sub_left volume x).lintegral_comp hK]
      exact lintegral_congr fun y => sq2 _
    have e3 : (∫⁻ y, (K (x - y) ^ (1 / 2 : ℝ) * G y) ^ (2 : ℝ)) =
        ∫⁻ y, K (x - y) * G y ^ 2 := by
      refine lintegral_congr fun y => ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), sq2, ENNReal.rpow_two]
    rw [e1, e2, e3] at h
    refine (pow_le_pow_left' h 2).trans_eq ?_
    rw [mul_pow, sq2n, sq2n]
  have hm : Measurable fun p : PlaneCoord × PlaneCoord => K (p.1 - p.2) * G p.2 ^ 2 :=
    (hK.comp (measurable_fst.sub measurable_snd)).mul ((hG.comp measurable_snd).pow_const 2)
  calc ∫⁻ x, (∫⁻ y, K (x - y) * G y) ^ 2
      ≤ ∫⁻ x, (∫⁻ z, K z) * ∫⁻ y, K (x - y) * G y ^ 2 := lintegral_mono hpt
    _ = (∫⁻ z, K z) * ∫⁻ x, ∫⁻ y, K (x - y) * G y ^ 2 :=
        lintegral_const_mul _ hm.lintegral_prod_right'
    _ = (∫⁻ z, K z) * ∫⁻ y, ∫⁻ x, K (x - y) * G y ^ 2 := by
        rw [lintegral_lintegral_swap (f := fun x y => K (x - y) * G y ^ 2) hm.aemeasurable]
    _ = (∫⁻ z, K z) * ∫⁻ y, (∫⁻ z, K z) * G y ^ 2 := by
        refine congrArg _ (lintegral_congr fun y => ?_)
        have hy : Measurable fun x => K (x - y) := hK.comp (measurable_id.sub measurable_const)
        rw [lintegral_mul_const _ hy,
          ← (measurePreserving_sub_right volume y).lintegral_comp hK]
    _ = (∫⁻ z, K z) ^ 2 * ∫⁻ y, G y ^ 2 := by
        rw [lintegral_const_mul _ (hG.pow_const 2), pow_two, mul_assoc]

theorem eLpNorm_two_sq (f : PlaneCoord → ℝ) (μ : Measure PlaneCoord) :
    eLpNorm f 2 μ = (∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num), ENNReal.toReal_ofNat]
  simp only [ENNReal.rpow_two]

/-- The solution operator is bounded from compactly supported `L²` to `L²` on bounded sets. -/
theorem solT_bound (j : Fin 2) (c : PlaneCoord) (ρ ρ' : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : PlaneCoord → ℝ, (∀ y ∉ closedBall c ρ, g y = 0) →
      AEStronglyMeasurable g volume →
      AEStronglyMeasurable (solT j g) (volume.restrict (closedBall c ρ')) ∧
      eLpNorm (solT j g) 2 (volume.restrict (closedBall c ρ')) ≤ C * eLpNorm g 2 volume := by
  refine ⟨∫⁻ z, ‖tk j (ρ + ρ') z‖ₑ, (integrable_tk j _).hasFiniteIntegral.ne,
    fun g hg hgm => ?_⟩
  set g' := hgm.mk g with hg'
  have hg'm : Measurable g' := hgm.stronglyMeasurable_mk.measurable
  have hae : g =ᵐ[volume] g' := hgm.ae_eq_mk
  have hx : ∀ x ∈ closedBall c ρ', solT j g x = ∫ y, tk j (ρ + ρ') (x - y) * g' y := by
    intro x hx
    unfold solT
    refine integral_congr_ae ?_
    filter_upwards [hae] with y hy
    rw [kj_mul_eq j hg hx, hy]
  have hF : Measurable fun p : PlaneCoord × PlaneCoord =>
      tk j (ρ + ρ') (p.1 - p.2) * g' p.2 :=
    ((measurable_tk j _).comp (measurable_fst.sub measurable_snd)).mul
      (hg'm.comp measurable_snd)
  have hS : AEStronglyMeasurable (solT j g) (volume.restrict (closedBall c ρ')) := by
    refine (hF.stronglyMeasurable.integral_prod_right' (ν := volume)).aestronglyMeasurable.congr
      ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with x h
    exact (hx x h).symm
  refine ⟨hS, ?_⟩
  have hle : ∀ᵐ x ∂volume.restrict (closedBall c ρ'),
      ‖solT j g x‖ₑ ^ 2 ≤ (∫⁻ y, ‖tk j (ρ + ρ') (x - y)‖ₑ * ‖g' y‖ₑ) ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with x h
    refine pow_le_pow_left' ?_ 2
    rw [hx x h]
    refine (enorm_integral_le_lintegral_enorm _).trans_eq (lintegral_congr fun y => ?_)
    rw [enorm_mul]
  have hs := schur (K := fun z => ‖tk j (ρ + ρ') z‖ₑ) (G := fun y => ‖g' y‖ₑ)
    (measurable_tk j _).enorm hg'm.enorm
  have htot : ∫⁻ x in closedBall c ρ', ‖solT j g x‖ₑ ^ 2 ≤
      (∫⁻ z, ‖tk j (ρ + ρ') z‖ₑ) ^ 2 * ∫⁻ y, ‖g' y‖ₑ ^ 2 :=
    ((lintegral_mono_ae hle).trans (setLIntegral_le_lintegral _ _)).trans hs
  rw [eLpNorm_two_sq, eLpNorm_congr_ae hae, eLpNorm_two_sq]
  refine (ENNReal.rpow_le_rpow htot (by norm_num)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← ENNReal.rpow_natCast (∫⁻ z, ‖tk j (ρ + ρ') z‖ₑ) 2, ← ENNReal.rpow_mul]
  norm_num

theorem integrable_tk_pair {g : PlaneCoord → ℝ} (hg : Integrable g) (j : Fin 2) (R : ℝ) :
    Integrable (fun p : PlaneCoord × PlaneCoord => g p.2 * tk j R (p.1 - p.2))
      (volume.prod volume) :=
  Integrable.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hg (integrable_tk j R)

theorem ae_integrable_kj {g : PlaneCoord → ℝ} (hg : Integrable g) {c : PlaneCoord} {ρ : ℝ}
    (hs : ∀ y ∉ closedBall c ρ, g y = 0) (j : Fin 2) (ρ' : ℝ) :
    ∀ᵐ x ∂volume.restrict (closedBall c ρ'), Integrable fun y => kj j (x - y) * g y := by
  have h := (integrable_tk_pair hg j (ρ + ρ')).prod_right_ae
  filter_upwards [ae_restrict_of_ae h, ae_restrict_mem measurableSet_closedBall] with x h1 h2
  refine h1.congr (Eventually.of_forall fun y => ?_)
  show g y * tk j (ρ + ρ') (x - y) = kj j (x - y) * g y
  rw [kj_mul_eq j hs h2, mul_comm]

theorem solT_add {g₁ g₂ : PlaneCoord → ℝ} (h₁ : Integrable g₁) (h₂ : Integrable g₂)
    {c : PlaneCoord} {ρ : ℝ} (hs₁ : ∀ y ∉ closedBall c ρ, g₁ y = 0)
    (hs₂ : ∀ y ∉ closedBall c ρ, g₂ y = 0) (j : Fin 2) (ρ' : ℝ) :
    ∀ᵐ x ∂volume.restrict (closedBall c ρ'),
      solT j (fun y => g₁ y + g₂ y) x = solT j g₁ x + solT j g₂ x := by
  filter_upwards [ae_integrable_kj h₁ hs₁ j ρ', ae_integrable_kj h₂ hs₂ j ρ'] with x a b
  unfold solT
  rw [← integral_add a b]
  exact integral_congr_ae (Eventually.of_forall fun y => mul_add _ _ _)

theorem solT_smul (r : ℝ) (g : PlaneCoord → ℝ) (j : Fin 2) (x : PlaneCoord) :
    solT j (fun y => r * g y) x = r * solT j g x := by
  unfold solT
  rw [← integral_mul_left]
  exact integral_congr_ae (Eventually.of_forall fun y => by ring)

theorem solT_congr {g g' : PlaneCoord → ℝ} (h : g =ᵐ[volume] g') (j : Fin 2) :
    solT j g = solT j g' := by
  funext x
  unfold solT
  refine integral_congr_ae ?_
  filter_upwards [h] with y hy
  rw [hy]

/-- A locally integrable kernel paired with a compactly supported continuous function. -/
theorem integrable_kj_mul (j : Fin 2) {h : PlaneCoord → ℝ} (hc : Continuous h)
    (hs : HasCompactSupport h) : Integrable fun z => kj j z * h z := by
  obtain ⟨R, hR⟩ := hs.isCompact.isBounded.subset_closedBall 0
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hc
  have e : (fun z => kj j z * h z) = fun z => h z * tk j R z := by
    funext z
    by_cases hz : z ∈ closedBall (0 : PlaneCoord) R
    · unfold tk; rw [indicator_of_mem hz, mul_comm]
    · have : h z = 0 := image_eq_zero_of_nmem_tsupport fun hh => hz (hR hh)
      rw [this, mul_zero, zero_mul]
  rw [e]
  exact (integrable_tk j R).bdd_mul' hc.aestronglyMeasurable (Eventually.of_forall hC)

/-- The Cauchy kernel is a fundamental solution: Pompeiu's formula in real components. -/
theorem kernel_identity {ψ : PlaneCoord → ℝ} (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) :
    (∫ z, (kj 0 z * fderiv ℝ ψ z (planeDir 0) + kj 1 z * fderiv ℝ ψ z (planeDir 1))) =
        -(2 * Real.pi) * ψ 0 ∧
    (∫ z, (kj 0 z * fderiv ℝ ψ z (planeDir 1) - kj 1 z * fderiv ℝ ψ z (planeDir 0))) = 0 := by
  set Ψ : ℂ → ℂ := fun w => (ψ (plane.symm w) : ℂ) with hΨ
  have hΨd : ContDiff ℝ 1 Ψ :=
    Complex.ofRealCLM.contDiff.comp
      (hψ.comp plane.symm.toContinuousLinearEquiv.contDiff)
  have hΨc : HasCompactSupport Ψ :=
    (hc.comp_homeomorph plane.symm.toHomeomorph).comp_left Complex.ofReal_zero
  have P := pompeiu hΨd hΨc
  have hfd : ∀ z v, fderiv ℝ Ψ (plane z) v = ((fderiv ℝ ψ z (plane.symm v) : ℝ) : ℂ) := by
    intro z v
    have h1 : HasFDerivAt ψ (fderiv ℝ ψ z) (plane.symm (plane z)) := by
      rw [plane.symm_apply_apply]
      exact (hψ.differentiable le_rfl z).hasFDerivAt
    have h2 := Complex.ofRealCLM.hasFDerivAt.comp (plane z)
      (h1.comp (plane z) plane.symm.toContinuousLinearEquiv.hasFDerivAt)
    have e : HasFDerivAt Ψ (Complex.ofRealCLM.comp ((fderiv ℝ ψ z).comp
        (plane.symm.toContinuousLinearEquiv : ℂ →L[ℝ] PlaneCoord))) (plane z) := h2
    rw [e.fderiv]
    rfl
  have s0 : plane.symm 1 = planeDir 0 := by rw [← plane_dir0, plane.symm_apply_apply]
  have s1 : plane.symm Complex.I = planeDir 1 := by rw [← plane_dir1, plane.symm_apply_apply]
  set d0 : PlaneCoord → ℝ := fun z => fderiv ℝ ψ z (planeDir 0) with hd0
  set d1 : PlaneCoord → ℝ := fun z => fderiv ℝ ψ z (planeDir 1) with hd1
  have hdc : ∀ v : PlaneCoord, Continuous (fun z => fderiv ℝ ψ z v) ∧
      HasCompactSupport (fun z => fderiv ℝ ψ z v) := fun v =>
    ⟨(hψ.continuous_fderiv le_rfl).clm_apply continuous_const, hc.fderiv_apply (𝕜 := ℝ) v⟩
  have i00 := integrable_kj_mul 0 (hdc (planeDir 0)).1 (hdc (planeDir 0)).2
  have i11 := integrable_kj_mul 1 (hdc (planeDir 1)).1 (hdc (planeDir 1)).2
  have i01 := integrable_kj_mul 0 (hdc (planeDir 1)).1 (hdc (planeDir 1)).2
  have i10 := integrable_kj_mul 1 (hdc (planeDir 0)).1 (hdc (planeDir 0)).2
  set A : PlaneCoord → ℝ := fun z => kj 0 z * d0 z + kj 1 z * d1 z with hA
  set B : PlaneCoord → ℝ := fun z => kj 0 z * d1 z - kj 1 z * d0 z with hB
  have iA : Integrable A := i00.add i11
  have iB : Integrable B := i01.sub i10
  have hpt : ∀ z, dbar Ψ (plane z) * (plane z)⁻¹ = (A z : ℂ) + (B z : ℂ) * Complex.I := by
    intro z
    have hn : Complex.normSq (plane z) = ‖z‖ ^ 2 := by
      rw [Complex.normSq_eq_norm_sq, plane.norm_map]
    have hre : (plane z).re = z 0 := by rw [plane_apply]; simp
    have him : (plane z).im = z 1 := by rw [plane_apply]; simp
    have hinv : (plane z)⁻¹ = (kj 0 z : ℂ) - (kj 1 z : ℂ) * Complex.I := by
      apply Complex.ext
      · rw [Complex.inv_re, hn, hre]
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, mul_one, sub_zero, sub_self]
        rfl
      · rw [Complex.inv_im, hn, him]
        simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
          Complex.ofReal_re, Complex.I_im, mul_zero, zero_mul, mul_one, add_zero, zero_sub]
        unfold kj
        ring
    unfold dbar
    rw [hfd, hfd, s0, s1, hinv]
    simp only [hA, hB, hd0, hd1, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub]
    linear_combination (-((fderiv ℝ ψ z (planeDir 1) : ℂ) * (kj 1 z : ℂ))) * Complex.I_mul_I
  have hcv : (∫ w, dbar Ψ w * w⁻¹) = ∫ z, dbar Ψ (plane z) * (plane z)⁻¹ :=
    (plane.measurePreserving.integral_comp plane.toHomeomorph.measurableEmbedding
      (fun w => dbar Ψ w * w⁻¹)).symm
  have hsum : (∫ z, ((A z : ℂ) + (B z : ℂ) * Complex.I)) =
      ((∫ z, A z : ℝ) : ℂ) + ((∫ z, B z : ℝ) : ℂ) * Complex.I := by
    have ha : (∫ z, (A z : ℂ)) = ((∫ z, A z : ℝ) : ℂ) := integral_ofReal
    have hb : (∫ z, (B z : ℂ)) = ((∫ z, B z : ℝ) : ℂ) := integral_ofReal
    have iA' : Integrable (fun z => (A z : ℂ)) := iA.ofReal
    have iB' : Integrable (fun z => (B z : ℂ) * Complex.I) := iB.ofReal.mul_const _
    rw [integral_add iA' iB', integral_mul_right, ha, hb]
  have h0 : Ψ 0 = (ψ 0 : ℂ) := by simp [hΨ]
  rw [hcv, integral_congr_ae (Eventually.of_forall hpt), hsum, h0] at P
  have hre := congrArg Complex.re P
  have him := congrArg Complex.im P
  simp at hre him
  exact ⟨by rw [neg_mul]; exact hre, him⟩

/-- Pairing the solution with a test derivative moves the kernel onto the test function. -/
theorem solT_pair (j : Fin 2) {g : PlaneCoord → ℝ} (hg : Integrable g) {c : PlaneCoord} {ρ : ℝ}
    (hs : ∀ y ∉ closedBall c ρ, g y = 0) {ψ : PlaneCoord → ℝ} (hψ : Continuous ψ)
    (hc : HasCompactSupport ψ) :
    Integrable (fun x => solT j g x * ψ x) ∧
    (∫ x, solT j g x * ψ x) = ∫ y, g y * ∫ z, kj j z * ψ (z + y) := by
  obtain ⟨ρ', hρ'⟩ := hc.isCompact.isBounded.subset_closedBall c
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hψ
  set F : PlaneCoord → PlaneCoord → ℝ := fun x y => kj j (x - y) * g y * ψ x with hFdef
  have hF : ∀ x y, F x y = ψ x * (g y * tk j (ρ + ρ') (x - y)) := by
    intro x y
    by_cases hx : x ∈ closedBall c ρ'
    · simp only [hFdef]
      rw [kj_mul_eq j hs hx]
      ring
    · have : ψ x = 0 := image_eq_zero_of_nmem_tsupport fun hh => hx (hρ' hh)
      simp only [hFdef, this, mul_zero, zero_mul]
  have hFi : Integrable (Function.uncurry F) (volume.prod volume) := by
    have e : Function.uncurry F = fun p : PlaneCoord × PlaneCoord =>
        ψ p.1 * (g p.2 * tk j (ρ + ρ') (p.1 - p.2)) := by
      funext p
      exact hF p.1 p.2
    rw [e]
    exact (integrable_tk_pair hg j _).bdd_mul'
      (hψ.comp continuous_fst).aestronglyMeasurable (Eventually.of_forall fun p => hC p.1)
  have h1 : ∀ x, (∫ y, F x y) = solT j g x * ψ x := by
    intro x
    exact integral_mul_right _ _
  have h2 : ∀ y, (∫ x, F x y) = g y * ∫ z, kj j z * ψ (z + y) := by
    intro y
    rw [← integral_add_right_eq_self (fun x => F x y) y, ← integral_mul_left]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [hFdef, add_sub_cancel_right]
    ring
  refine ⟨hFi.integral_prod_left.congr (Eventually.of_forall h1), ?_⟩
  rw [← integral_congr_ae (Eventually.of_forall h1), integral_integral_swap hFi,
    integral_congr_ae (Eventually.of_forall h2)]

/-- The weak equations solved by the two convolutions. -/
theorem solT_weak {g : PlaneCoord → ℝ} (hg : Integrable g) {c : PlaneCoord} {ρ : ℝ}
    (hs : ∀ y ∉ closedBall c ρ, g y = 0) {φ : PlaneCoord → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) :
    (∫ x, (solT 0 g x * fderiv ℝ φ x (planeDir 0) + solT 1 g x * fderiv ℝ φ x (planeDir 1))) =
        -(2 * Real.pi) * ∫ y, g y * φ y ∧
    (∫ x, (solT 0 g x * fderiv ℝ φ x (planeDir 1) - solT 1 g x * fderiv ℝ φ x (planeDir 0))) =
        0 := by
  have hdc : ∀ v : PlaneCoord, Continuous (fun z => fderiv ℝ φ z v) ∧
      HasCompactSupport (fun z => fderiv ℝ φ z v) := fun v =>
    ⟨(hφ.continuous_fderiv le_rfl).clm_apply continuous_const, hc.fderiv_apply (𝕜 := ℝ) v⟩
  have P := fun (j : Fin 2) (v : PlaneCoord) => solT_pair j hg hs (hdc v).1 (hdc v).2
  have shift : ∀ y : PlaneCoord, ContDiff ℝ 1 (fun z => φ (z + y)) ∧
      HasCompactSupport (fun z => φ (z + y)) ∧
      ∀ z, fderiv ℝ (fun z => φ (z + y)) z = fderiv ℝ φ (z + y) := by
    intro y
    refine ⟨hφ.comp (contDiff_id.add contDiff_const),
      hc.comp_homeomorph (Homeomorph.addRight y), fun z => ?_⟩
    exact fderiv_comp_add_right y
  have ik : ∀ (j : Fin 2) (v y : PlaneCoord),
      Integrable fun z => kj j z * fderiv ℝ φ (z + y) v := fun j v y =>
    integrable_kj_mul j ((hdc v).1.comp (continuous_id.add continuous_const))
      ((hdc v).2.comp_homeomorph (Homeomorph.addRight y))
  have I : ∀ (j : Fin 2) (v : PlaneCoord),
      Integrable fun y => g y * ∫ z, kj j z * fderiv ℝ φ (z + y) v := by
    intro j v
    obtain ⟨ρ', hρ'⟩ := (hdc v).2.isCompact.isBounded.subset_closedBall c
    obtain ⟨C, hC⟩ := (hdc v).2.exists_bound_of_continuous (hdc v).1
    have hFi : Integrable (fun p : PlaneCoord × PlaneCoord =>
        kj j (p.1 - p.2) * g p.2 * fderiv ℝ φ p.1 v) (volume.prod volume) := by
      have e : (fun p : PlaneCoord × PlaneCoord => kj j (p.1 - p.2) * g p.2 * fderiv ℝ φ p.1 v) =
          fun p => fderiv ℝ φ p.1 v * (g p.2 * tk j (ρ + ρ') (p.1 - p.2)) := by
        funext p
        by_cases hx : p.1 ∈ closedBall c ρ'
        · rw [kj_mul_eq j hs hx]; ring
        · have : fderiv ℝ φ p.1 v = 0 := image_eq_zero_of_nmem_tsupport
            (f := fun z => fderiv ℝ φ z v) fun hh => hx (hρ' hh)
          rw [this, mul_zero, zero_mul]
      rw [e]
      exact (integrable_tk_pair hg j _).bdd_mul'
        ((hdc v).1.comp continuous_fst).aestronglyMeasurable
        (Eventually.of_forall fun p => hC p.1)
    refine hFi.integral_prod_right.congr (Eventually.of_forall fun y => ?_)
    show (∫ x, kj j (x - y) * g y * fderiv ℝ φ x v) = g y * ∫ z, kj j z * fderiv ℝ φ (z + y) v
    rw [← integral_add_right_eq_self (fun x => kj j (x - y) * g y * fderiv ℝ φ x v) y,
      ← integral_mul_left]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [add_sub_cancel_right]
    ring
  have K := fun y : PlaneCoord => kernel_identity (shift y).1 (shift y).2.1
  simp only [(shift _).2.2, zero_add] at K
  constructor
  · rw [integral_add (P 0 (planeDir 0)).1 (P 1 (planeDir 1)).1, (P 0 (planeDir 0)).2,
      (P 1 (planeDir 1)).2, ← integral_add (I 0 (planeDir 0)) (I 1 (planeDir 1)),
      ← integral_mul_left]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    rw [← mul_add, ← integral_add (ik 0 _ y) (ik 1 _ y), (K y).1]
    ring
  · rw [integral_sub (P 0 (planeDir 1)).1 (P 1 (planeDir 0)).1, (P 0 (planeDir 1)).2,
      (P 1 (planeDir 0)).2, ← integral_sub (I 0 (planeDir 1)) (I 1 (planeDir 0))]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
    simp only [Pi.zero_apply]
    rw [← mul_sub, ← integral_sub (ik 0 _ y) (ik 1 _ y), (K y).2, mul_zero]

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Cokernel

end
