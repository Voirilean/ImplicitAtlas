import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvTargetOps
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.NeckNorm
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.MatrixMultiplier.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Compact.Bounds

/-!
# Neck-Supported Target Split Bound (`StabHom.RightInvTargetBound`)

Proves that for any `(0, 1)`-form `y ∈ d.glued.Y` with representative `η` supported in the neck
`|s| ≤ 2`, the split norm `‖ts.S₁ y‖ + ‖ts.S₂ y‖` is bounded by
`C * exp (δ * L) * Defect.neckFormNorm d A η` with `C > 0` independent of `L` and `d`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvTargetBound

open Filter Topology Set MeasureTheory Metric
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus (matrixMultiplier)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
  (component four_le_pred_order)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
  (chartWeakDerivWord_comp_add_right)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Models
  (isChartSobolev_of_compact_local)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Compact
  (floerTailNorm_le_jet)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap
  (word_restrict word_unique)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.NeckNorm
  (neckOpenBox isOpen_neckOpenBox isCompact_closure_neckOpenBox neckTubeExpr neckFormNorm)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvBase
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvSplit
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvTarget
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvTube
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvTargetOps
open scoped Manifold ContDiff ENNReal

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 400000

/-! ### 1. Zero-norm, reflection, and measure helpers -/

section Helpers

private theorem two_exp : IsSobolevExponent (2 : ℝ≥0∞) := ⟨by norm_num, by simp⟩

private lemma volume_coord1_eq_zero (c : ℝ) :
    volume {y : PlaneCoord | y 1 = c} = 0 := by
  let S : Submodule ℝ PlaneCoord :=
    LinearMap.ker (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).toLinearMap
  have hS_ne : S ≠ ⊤ := by
    intro h
    have hmem : planeDir 1 ∈ S := by rw [h]; trivial
    have h1 : (planeDir 1) 1 = 0 := hmem
    simp [planeDir] at h1
  have hpre : {y : PlaneCoord | y 1 = c} =
      (fun y : PlaneCoord => y + (-c) • planeDir 1) ⁻¹' (S : Set PlaneCoord) := by
    ext y
    change y 1 = c ↔ (y + (-c) • planeDir 1) 1 = 0
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planeDir,
      EuclideanSpace.single_apply, ↓reduceIte, mul_one]
    constructor <;> intro h <;> linarith
  rw [hpre, MeasureTheory.measure_preimage_add_right,
    MeasureTheory.Measure.addHaar_submodule volume S hS_ne]

private theorem chartWeakDerivWord_zero_on {U : Set PlaneCoord} (w : List PlaneCoord)
    {f : PlaneCoord → ℝ} (hf : f =ᵐ[volume.restrict U] (fun _ => (0 : ℝ))) :
    chartWeakDerivWord U w f (fun _ => 0) := by
  induction w generalizing f with
  | nil => exact hf
  | cons v ws ih =>
    refine ⟨fun _ => 0, ih hf, locallyIntegrableOn_zero, locallyIntegrableOn_zero,
      fun φ _ => by simp⟩

private theorem chartSobolevNorm_eq_zero_of_eq_zero_open {U : Set PlaneCoord} (hU : IsOpen U)
    {m : ℕ} {f : PlaneCoord → ℝ} (hf : ∀ y ∈ U, f y = 0) :
    chartSobolevNorm U m 2 f = 0 := by
  have hjet : HasChartWeakJet U m 2 f (fun _ _ => 0) := by
    intro ab _
    refine ⟨chartWeakDerivWord_zero_on _ ?_, Memℒp.zero⟩
    filter_upwards [ae_restrict_mem hU.measurableSet] with y hy
    exact hf y hy
  have hpow : chartJetNormPow U m 2 (fun _ _ => 0) = 0 := by
    unfold chartJetNormPow
    simp only [nnnorm_zero, ENNReal.coe_zero,
      ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal),
      lintegral_zero, Finset.sum_const_zero]
  have hle : chartSobolevNormPow U m 2 f ≤ 0 := by
    unfold chartSobolevNormPow
    exact (iInf₂_le (fun _ _ => 0) hjet).trans hpow.le
  have h0 : chartSobolevNormPow U m 2 f = 0 := le_antisymm hle (zero_le _)
  unfold chartSobolevNorm chartSobolevENorm
  rw [h0, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / (2 : ℝ≥0∞).toReal)]
  exact ENNReal.zero_toReal

private theorem chartSobolevNormVec_eq_zero_of_eq_zero_open {ι : Type*} [Fintype ι]
    {U : Set PlaneCoord} (hU : IsOpen U) {m : ℕ}
    {f : PlaneCoord → ι → ℝ} (hf : ∀ y ∈ U, f y = 0) :
    chartSobolevNormVec U m 2 f = 0 := by
  unfold chartSobolevNormVec
  refine Finset.sum_eq_zero fun i _ => chartSobolevNorm_eq_zero_of_eq_zero_open hU fun y hy => ?_
  exact congrFun (hf y hy) i

private theorem floerTailNorm_eq_zero_of_eq_zero {n m : ℕ} {δ N : ℝ}
    {f : PlaneCoord → Fin n → ℝ} (hf : ∀ y ∈ endStrip N, f y = 0) :
    floerTailNorm m δ N f = 0 := by
  have hO : IsOpen (endStrip N) :=
    isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
  let G0 : Fin n → ℕ × ℕ → PlaneCoord → ℝ := fun _ _ _ => 0
  have hjet : FloerTailJet m N f G0 := by
    intro i ab _
    refine ⟨chartWeakDerivWord_zero_on _ ?_, fun _ => rfl, aestronglyMeasurable_const⟩
    filter_upwards [ae_restrict_mem hO.measurableSet] with y hy
    exact congrFun (hf y hy) i
  have hpow : floerTailJetPow m δ N G0 = 0 := by
    unfold floerTailJetPow G0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      ENNReal.ofReal_zero, lintegral_zero, Finset.sum_const_zero]
  have hsq : floerTailNorm m δ N f ^ 2 ≤ 0 :=
    floerTailNorm_le_jet hjet le_rfl (by rw [hpow]; simp)
  have h0 : floerTailNorm m δ N f ^ 2 = 0 := le_antisymm hsq (sq_nonneg _)
  exact sq_eq_zero_iff.mp h0

private theorem mfderiv_log_congr {T : FloerTarget} {q : FloerEnd T} (A : FloerTube q)
    {t₁ t₂ : FloerTime} {x₁ x₂ : T.M} (ht : t₁ = t₂) (hx : x₁ = x₂)
    {v₁ : TangentSpace T.I x₁} {v₂ : TangentSpace T.I x₂} (hv : HEq v₁ v₂) :
    mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log t₁) x₁ v₁ =
      mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log t₂) x₂ v₂ := by
  subst ht; subst hx; cases hv; rfl

private theorem tubeTransport_congr {T : FloerTarget} {q : FloerEnd T} (A : FloerTube q)
    (t : FloerTime) {x₁ x₂ y₁ y₂ : T.M} (hx : x₁ = x₂) (hy : y₁ = y₂) (v : T.E) :
    tubeTransport A t x₁ y₁ v = tubeTransport A t x₂ y₂ v := by
  subst hx; subst hy; rfl

/-- Linear isometry reflecting the second coordinate: `y ↦ (y 0, -y 1)`. -/
private def reflect1Iso : PlaneCoord ≃ₗᵢ[ℝ] PlaneCoord :=
  { toFun := fun y => reflectAt false y
    invFun := fun y => reflectAt false y
    left_inv := fun y => by
      ext i; fin_cases i <;> simp [reflectAt, planeDir] <;> ring
    right_inv := fun y => by
      ext i; fin_cases i <;> simp [reflectAt, planeDir] <;> ring
    map_add' := fun x y => by
      ext i; fin_cases i <;> simp [reflectAt, planeDir] <;> ring
    map_smul' := fun c x => by
      ext i; fin_cases i <;> simp [reflectAt, planeDir] <;> ring
    norm_map' := fun y => by
      change ‖reflectAt false y‖ = ‖y‖
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, reflectAt, planeDir,
        PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single_apply,
        ↓reduceIte, Fin.isValue]
      norm_num
      ring }

private lemma reflect1Iso_apply (y : PlaneCoord) : reflect1Iso y = reflectAt false y := rfl

private lemma reflect1Iso_invol (y : PlaneCoord) : reflect1Iso (reflect1Iso y) = y :=
  reflect1Iso.left_inv y

private lemma reflectAt_false_0 (y : PlaneCoord) : reflectAt false y 0 = y 0 := by
  simp [reflectAt, planeDir]

private lemma reflectAt_false_1 (y : PlaneCoord) : reflectAt false y 1 = -y 1 := by
  simp [reflectAt, planeDir]; ring

private lemma reflect1Iso_planeDir0 : reflect1Iso (planeDir 0) = planeDir 0 := by
  ext i; fin_cases i <;> simp [reflect1Iso, reflectAt, planeDir]

private lemma reflect1Iso_planeDir1 : reflect1Iso (planeDir 1) = -planeDir 1 := by
  ext i; fin_cases i
  · simp [reflect1Iso, reflectAt, planeDir]
  · simp [reflect1Iso, reflectAt, planeDir]; norm_num

private theorem chartWeakDeriv_comp_reflect1 {U : Set PlaneCoord} {v : PlaneCoord}
    {f g : PlaneCoord → ℝ} (h : chartWeakDeriv U v f g) :
    chartWeakDeriv (reflect1Iso ⁻¹' U) (reflect1Iso v) (fun y => f (reflect1Iso y))
      (fun y => g (reflect1Iso y)) := by
  have hmp : MeasurePreserving reflect1Iso volume volume := reflect1Iso.measurePreserving
  have hme : MeasurableEmbedding reflect1Iso := reflect1Iso.toHomeomorph.measurableEmbedding
  have hloc : ∀ {h₀ : PlaneCoord → ℝ}, LocallyIntegrableOn h₀ U volume →
      LocallyIntegrableOn (fun y => h₀ (reflect1Iso y)) (reflect1Iso ⁻¹' U) volume := by
    intro h₀ hh₀ x hx
    obtain ⟨s, hs, hsint⟩ := hh₀ (reflect1Iso x) hx
    refine ⟨reflect1Iso ⁻¹' s,
      (reflect1Iso.continuous.continuousWithinAt.tendsto_nhdsWithin
        (fun y hy => hy)).eventually hs, ?_⟩
    have hmpS : MeasurePreserving reflect1Iso (volume.restrict (reflect1Iso ⁻¹' s))
        (volume.restrict s) := hmp.restrict_preimage_emb hme s
    exact (hmpS.integrable_comp_emb hme).2 hsint
  refine ⟨hloc h.1, hloc h.2.1, fun φ hφ => ?_⟩
  let ψ : PlaneCoord → ℝ := fun x => φ (reflect1Iso x)
  have hψ_test : IsChartTestFunction U ψ := by
    refine ⟨fun m => (hφ.1 m).comp reflect1Iso.toContinuousLinearEquiv.contDiff, ?_, ?_⟩
    · have hsupp : Function.support ψ = reflect1Iso ⁻¹' Function.support φ := rfl
      have htsupp : tsupport ψ = reflect1Iso ⁻¹' tsupport φ := by
        rw [tsupport, tsupport, hsupp]
        exact (reflect1Iso.toHomeomorph.preimage_closure _).symm
      rw [HasCompactSupport, htsupp]
      exact reflect1Iso.toHomeomorph.isCompact_preimage.2 hφ.2.1
    · have hsupp : Function.support ψ = reflect1Iso ⁻¹' Function.support φ := rfl
      have htsupp : tsupport ψ = reflect1Iso ⁻¹' tsupport φ := by
        rw [tsupport, tsupport, hsupp]
        exact (reflect1Iso.toHomeomorph.preimage_closure _).symm
      rw [htsupp]
      intro x hx
      have h1 : reflect1Iso x ∈ reflect1Iso ⁻¹' U := hφ.2.2 hx
      change reflect1Iso (reflect1Iso x) ∈ U at h1
      rwa [reflect1Iso_invol] at h1
  have hfderiv : ∀ y : PlaneCoord,
      fderiv ℝ φ y (reflect1Iso v) = fderiv ℝ ψ (reflect1Iso y) v := by
    intro y
    have hdiff : DifferentiableAt ℝ φ (reflect1Iso (reflect1Iso y)) :=
      (hφ.1 1).differentiable le_rfl _
    have hcomp : HasFDerivAt ψ
        ((fderiv ℝ φ (reflect1Iso (reflect1Iso y))).comp
          reflect1Iso.toContinuousLinearEquiv.toContinuousLinearMap)
        (reflect1Iso y) :=
      hdiff.hasFDerivAt.comp (reflect1Iso y)
        reflect1Iso.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, reflect1Iso_invol]
    rfl
  have hres : MeasurePreserving reflect1Iso (volume.restrict (reflect1Iso ⁻¹' U))
      (volume.restrict U) := hmp.restrict_preimage_emb hme U
  have hL : (∫ y in reflect1Iso ⁻¹' U, f (reflect1Iso y) * (fderiv ℝ φ y) (reflect1Iso v)) =
      ∫ x in U, f x * (fderiv ℝ ψ x) v := by
    have h1 : (fun y => f (reflect1Iso y) * (fderiv ℝ φ y) (reflect1Iso v)) =
        fun y => (fun x => f x * (fderiv ℝ ψ x) v) (reflect1Iso y) := by
      funext y; rw [hfderiv y]
    rw [h1]
    exact hres.integral_comp hme (fun x => f x * (fderiv ℝ ψ x) v)
  have hR : (∫ y in reflect1Iso ⁻¹' U, g (reflect1Iso y) * φ y) =
      ∫ x in U, g x * ψ x := by
    have h1 : (fun y => g (reflect1Iso y) * φ y) =
        fun y => (fun x => g x * ψ x) (reflect1Iso y) := by
      funext y; simp [ψ, reflect1Iso_invol]
    rw [h1]
    exact hres.integral_comp hme (fun x => g x * ψ x)
  rw [hL, hR]
  exact h.2.2 ψ hψ_test

private theorem chartWeakDeriv_neg_dir {U : Set PlaneCoord} {v : PlaneCoord}
    {f g : PlaneCoord → ℝ} (h : chartWeakDeriv U (-v) f g) :
    chartWeakDeriv U v f (fun y => -g y) := by
  refine ⟨h.1, h.2.1.neg, fun φ hφ => ?_⟩
  have h1 := h.2.2 φ hφ
  have hL : (∫ x in U, f x * (fderiv ℝ φ x) (-v)) =
      -(∫ x in U, f x * (fderiv ℝ φ x) v) := by
    simp_rw [map_neg, mul_neg, integral_neg]
  have hR : (∫ x in U, (-g x) * φ x) = -(∫ x in U, g x * φ x) := by
    simp_rw [neg_mul, integral_neg]
  rw [hL] at h1
  rw [hR]
  linarith

private theorem chartWeakDeriv_smul {U : Set PlaneCoord} {v : PlaneCoord} (c : ℝ)
    {f g : PlaneCoord → ℝ} (h : chartWeakDeriv U v f g) :
    chartWeakDeriv U v (fun y => c * f y) (fun y => c * g y) := by
  have hloc : ∀ {h₀ : PlaneCoord → ℝ}, LocallyIntegrableOn h₀ U volume →
      LocallyIntegrableOn (fun y => c * h₀ y) U volume := fun hh₀ x hx => by
    obtain ⟨s, hs, hsint⟩ := hh₀ x hx
    exact ⟨s, hs, hsint.const_mul c⟩
  refine ⟨hloc h.1, hloc h.2.1, fun φ hφ => ?_⟩
  have hL : (∫ x in U, (c * f x) * (fderiv ℝ φ x) v) =
      c * ∫ x in U, f x * (fderiv ℝ φ x) v := by
    simp_rw [mul_assoc, integral_mul_left]
  have hR : (∫ x in U, (c * g x) * φ x) = c * ∫ x in U, g x * φ x := by
    simp_rw [mul_assoc, integral_mul_left]
  rw [hL, hR, h.2.2 φ hφ, mul_neg]

private theorem chartWeakDerivWord_comp_reflect1_dir1 {U : Set PlaneCoord} (b : ℕ)
    {f g : PlaneCoord → ℝ} (h : chartWeakDerivWord U (List.replicate b (planeDir 1)) f g) :
    chartWeakDerivWord (reflect1Iso ⁻¹' U) (List.replicate b (planeDir 1))
      (fun y => f (reflect1Iso y)) (fun y => (-1 : ℝ) ^ b * g (reflect1Iso y)) := by
  have hmp : MeasurePreserving reflect1Iso volume volume := reflect1Iso.measurePreserving
  have hme : MeasurableEmbedding reflect1Iso := reflect1Iso.toHomeomorph.measurableEmbedding
  have hres : MeasurePreserving reflect1Iso (volume.restrict (reflect1Iso ⁻¹' U))
      (volume.restrict U) := hmp.restrict_preimage_emb hme U
  induction b generalizing f g with
  | zero =>
    simp only [List.replicate_zero, pow_zero, one_mul] at h ⊢
    exact hres.quasiMeasurePreserving.ae_eq_comp h
  | succ b ih =>
    simp only [List.replicate_succ] at h ⊢
    obtain ⟨h0, hws, hv⟩ := h
    refine ⟨fun y => (-1 : ℝ) ^ b * h0 (reflect1Iso y), ih hws, ?_⟩
    have hv1 := chartWeakDeriv_comp_reflect1 hv
    rw [reflect1Iso_planeDir1] at hv1
    have hv2 := chartWeakDeriv_neg_dir hv1
    have hv3 := chartWeakDeriv_smul ((-1 : ℝ) ^ b) hv2
    have hfun : (fun y => (-1 : ℝ) ^ b * (-g (reflect1Iso y))) =
        fun y => (-1 : ℝ) ^ (b + 1) * g (reflect1Iso y) := by
      funext y; rw [pow_succ]; ring
    rwa [hfun] at hv3

private theorem chartWeakDerivMulti_comp_reflect1 {U : Set PlaneCoord} (ab : ℕ × ℕ)
    {f g : PlaneCoord → ℝ} (h : chartWeakDerivMulti U ab f g) :
    chartWeakDerivMulti (reflect1Iso ⁻¹' U) ab (fun y => f (reflect1Iso y))
      (fun y => (-1 : ℝ) ^ ab.2 * g (reflect1Iso y)) := by
  rcases ab with ⟨a, b⟩
  unfold chartWeakDerivMulti chartDirectionWord at h ⊢
  dsimp only at h ⊢
  induction a generalizing f g with
  | zero =>
    simpa using chartWeakDerivWord_comp_reflect1_dir1 b h
  | succ a ih =>
    simp only [List.replicate_succ, List.cons_append] at h ⊢
    obtain ⟨h0, hws, hv⟩ := h
    refine ⟨fun y => (-1 : ℝ) ^ b * h0 (reflect1Iso y), ih hws, ?_⟩
    have hv1 := chartWeakDeriv_comp_reflect1 hv
    rw [reflect1Iso_planeDir0] at hv1
    exact chartWeakDeriv_smul ((-1 : ℝ) ^ b) hv1

/-! ### 2. `floerTailNorm` bounded by `chartSobolevNormVec` on `neckOpenBox` -/

private theorem ofReal_sq_eq_enorm_rpow (r : ℝ) :
    ENNReal.ofReal (r ^ 2) = (‖r‖₊ : ℝ≥0∞) ^ (2 : ℝ≥0∞).toReal := by
  rw [ENNReal.toReal_ofNat, ENNReal.rpow_two, ← sq_abs r, ENNReal.ofReal_pow (abs_nonneg r),
    ← Real.enorm_eq_ofReal_abs]
  rfl

private theorem chartJetNormPow_eq_sobolev {U : Set PlaneCoord} (hU : IsOpen U) {m : ℕ}
    {f : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ} (hG : HasChartWeakJet U m 2 f G) :
    chartJetNormPow U m 2 G = ENNReal.ofReal (chartSobolevNorm U m 2 f ^ 2) := by
  have hnorm : chartSobolevNorm U m 2 f =
      (chartJetNormPow U m 2 G ^ (1 / (2 : ℝ≥0∞).toReal)).toReal := by
    unfold chartSobolevNorm chartSobolevENorm
    rw [weakJetNormAgreement_ae U hU m 2 f G hG]
  have hfin : chartJetNormPow U m 2 G ≠ ⊤ := by
    unfold chartJetNormPow
    refine (ENNReal.sum_lt_top.2 fun ab hab => ?_).ne
    have hlt := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (by norm_num) (by simp) (hG ab hab).2.2
    simpa [ENNReal.toReal_ofNat, ENNReal.rpow_two] using hlt
  rw [hnorm, ENNReal.toReal_ofNat]
  rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
  norm_num
  exact (ENNReal.ofReal_toReal hfin).symm

private theorem sum_sq_le_sq_sum {ι : Type*} [Fintype ι] (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ∑ i, (a i) ^ 2 ≤ (∑ i, a i) ^ 2 := by
  have hle : ∀ i, (a i) ^ 2 ≤ a i * ∑ j, a j := fun i => by
    have h1 : a i ≤ ∑ j, a j := Finset.single_le_sum (fun j _ => ha j) (Finset.mem_univ i)
    rw [sq]
    exact mul_le_mul_of_nonneg_left h1 (ha i)
  calc
    ∑ i, (a i) ^ 2 ≤ ∑ i, a i * ∑ j, a j := Finset.sum_le_sum fun i _ => hle i
    _ = (∑ i, a i) * (∑ j, a j) := by rw [← Finset.sum_mul]
    _ = (∑ i, a i) ^ 2 := by rw [sq]

/-- Tail bound when `f y = g (reflectAt false y + !₂[0, L])` on `endStrip N`, with `g` supported
in `|z 1| ≤ 2` and `W^{m, 2}` on `neckOpenBox`. -/
private theorem floerTailNorm_le_of_neck_reflect {n m : ℕ} {δ N L : ℝ}
    (hδ : 0 < δ) (hNL : N + 3 ≤ L)
    {g : PlaneCoord → Fin n → ℝ} (hg_sob : IsChartSobolevVec neckOpenBox m 2 g)
    (hg_supp : ∀ z : PlaneCoord, 2 < |z 1| → g z = 0)
    {f : PlaneCoord → Fin n → ℝ} (hf_tail : IsFloerTail m δ N f)
    (hf_eq : ∀ y ∈ endStrip N, f y = g (reflectAt false y + !₂[0, L])) :
    floerTailNorm m δ N f ≤
      Real.exp (2 * δ) * Real.exp (δ * L) * chartSobolevNormVec neckOpenBox m 2 g := by
  obtain ⟨G, hG, _⟩ := hf_tail
  choose H hH using hg_sob
  have hO_strip : IsOpen (endStrip N) :=
    isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
  let U_out1 : Set PlaneCoord := {y : PlaneCoord | N < y 1 ∧ y 1 < L - 2}
  let U_out2 : Set PlaneCoord := {y : PlaneCoord | L + 2 < y 1}
  let U_mid : Set PlaneCoord :=
    {y : PlaneCoord | -(1 / 2 : ℝ) < y 0 ∧ y 0 < 3 / 2 ∧ L - 3 < y 1 ∧ y 1 < L + 3}
  have hO_out1 : IsOpen U_out1 :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).inter
      (isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const)
  have hO_out2 : IsOpen U_out2 :=
    isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous
  have hO_mid : IsOpen U_mid :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
      ((isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const).inter
        ((isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).inter
          (isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const)))
  have hsub_out1 : U_out1 ⊆ endStrip N := fun y hy => hy.1
  have hsub_out2 : U_out2 ⊆ endStrip N := fun y hy => by change N < y 1; linarith [show L + 2 < y 1 from hy]
  have hsub_mid : U_mid ⊆ endStrip N := fun y hy => by change N < y 1; linarith [hy.2.2.1]
  let vL : PlaneCoord := !₂[0, L]
  let Φ : PlaneCoord → PlaneCoord := fun y => reflect1Iso y + vL
  have hΦ_mp : MeasurePreserving Φ volume volume :=
    (measurePreserving_add_right volume vL).comp reflect1Iso.measurePreserving
  have hΦ_me : MeasurableEmbedding Φ :=
    (Homeomorph.addRight vL).measurableEmbedding.comp reflect1Iso.toHomeomorph.measurableEmbedding
  have hΦ_pre : Φ ⁻¹' neckOpenBox = U_mid := by
    ext y
    have h0 : Φ y 0 = y 0 := by simp [Φ, reflect1Iso, reflectAt_false_0, vL]
    have h1 : Φ y 1 = L - y 1 := by simp [Φ, reflect1Iso, reflectAt_false_1, vL]; ring
    simp only [Set.mem_preimage, neckOpenBox, U_mid, Set.mem_setOf_eq, h0, h1, abs_lt]
    constructor
    · rintro ⟨a, b, c, d⟩; exact ⟨a, b, by linarith, by linarith⟩
    · rintro ⟨a, b, c, d⟩; exact ⟨a, b, by linarith, by linarith⟩
  have hΦ_res : MeasurePreserving Φ (volume.restrict U_mid) (volume.restrict neckOpenBox) := by
    have := hΦ_mp.restrict_preimage_emb hΦ_me neckOpenBox
    rwa [hΦ_pre] at this
  have hG_out1 : ∀ i, ∀ ab ∈ chartMultiIndices m,
      G i ab =ᵐ[volume.restrict U_out1] fun _ => (0 : ℝ) := by
    intro i ab hab
    have h1 : chartWeakDerivMulti U_out1 ab (fun y => f y i) (G i ab) :=
      word_restrict hO_out1 hO_strip hsub_out1 _ _ _ (hG i ab hab).1
    have h2 : chartWeakDerivMulti U_out1 ab (fun y => f y i) (fun _ => 0) := by
      refine chartWeakDerivWord_zero_on _ ?_
      filter_upwards [ae_restrict_mem hO_out1.measurableSet] with y hy
      rw [hf_eq y (hsub_out1 hy)]
      have hgt : 2 < |(reflectAt false y + !₂[0, L]) 1| := by
        have h1 : (reflectAt false y + !₂[0, L]) 1 = L - y 1 := by
          simp [reflectAt_false_1]; ring
        rw [h1, abs_of_pos (by linarith [hy.2])]
        linarith [hy.2]
      exact congrFun (hg_supp _ hgt) i
    exact word_unique hO_out1 _ _ _ _ h1 h2
  have hG_out2 : ∀ i, ∀ ab ∈ chartMultiIndices m,
      G i ab =ᵐ[volume.restrict U_out2] fun _ => (0 : ℝ) := by
    intro i ab hab
    have h1 : chartWeakDerivMulti U_out2 ab (fun y => f y i) (G i ab) :=
      word_restrict hO_out2 hO_strip hsub_out2 _ _ _ (hG i ab hab).1
    have h2 : chartWeakDerivMulti U_out2 ab (fun y => f y i) (fun _ => 0) := by
      refine chartWeakDerivWord_zero_on _ ?_
      filter_upwards [ae_restrict_mem hO_out2.measurableSet] with y hy
      rw [hf_eq y (hsub_out2 hy)]
      have hgt : 2 < |(reflectAt false y + !₂[0, L]) 1| := by
        have h1 : (reflectAt false y + !₂[0, L]) 1 = L - y 1 := by
          simp [reflectAt_false_1]; ring
        rw [h1, abs_of_neg (by linarith [show L + 2 < y 1 from hy])]
        linarith [show L + 2 < y 1 from hy]
      exact congrFun (hg_supp _ hgt) i
    exact word_unique hO_out2 _ _ _ _ h1 h2
  have hG_mid : ∀ i, ∀ ab ∈ chartMultiIndices m,
      G i ab =ᵐ[volume.restrict U_mid] fun y => (-1 : ℝ) ^ ab.2 * H i ab (Φ y) := by
    intro i ab hab
    have h1 : chartWeakDerivMulti U_mid ab (fun y => f y i) (G i ab) :=
      word_restrict hO_mid hO_strip hsub_mid _ _ _ (hG i ab hab).1
    let V_shift : Set PlaneCoord := (fun z => z + vL) ⁻¹' neckOpenBox
    have him_shift : (fun z => z + vL) '' V_shift = neckOpenBox :=
      Set.image_preimage_eq neckOpenBox (add_right_surjective vL)
    have hH_shift : chartWeakDerivMulti V_shift ab
        (fun z => g (z + vL) i) (fun z => H i ab (z + vL)) := by
      have hh := (hH i ab hab).1
      rw [← him_shift] at hh
      exact chartWeakDerivWord_comp_add_right _ hh
    have hH_ref : chartWeakDerivMulti (reflect1Iso ⁻¹' V_shift) ab
        (fun y => g (Φ y) i) (fun y => (-1 : ℝ) ^ ab.2 * H i ab (Φ y)) :=
      chartWeakDerivMulti_comp_reflect1 ab hH_shift
    have hpre_eq : reflect1Iso ⁻¹' V_shift = U_mid := hΦ_pre
    rw [hpre_eq] at hH_ref
    have h2 : chartWeakDerivMulti U_mid ab (fun y => f y i)
        (fun y => (-1 : ℝ) ^ ab.2 * H i ab (Φ y)) := by
      refine (chartWeakDerivWord_congr U_mid _ ?_ _).2 hH_ref
      filter_upwards [ae_restrict_mem hO_mid.measurableSet] with y hy
      exact congrFun (hf_eq y (hsub_mid hy)) i
    exact word_unique hO_mid _ _ _ _ h1 h2
  have hterm : ∀ i, ∀ ab ∈ chartMultiIndices m,
      (∫⁻ y in endPeriod N, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1))) ≤
        ENNReal.ofReal (Real.exp (4 * δ) * Real.exp (2 * δ * L)) *
          ∫⁻ z in neckOpenBox, (‖H i ab z‖₊ : ℝ≥0∞) ^ (2 : ℝ≥0∞).toReal := by
    intro i ab hab
    let E_mid : Set PlaneCoord := endPeriod N ∩ {y : PlaneCoord | L - 2 ≤ y 1 ∧ y 1 ≤ L + 2}
    let E_bdry : Set PlaneCoord := {y : PlaneCoord | y 1 = N}
    have hcov : endPeriod N ⊆ E_mid ∪ U_out1 ∪ U_out2 ∪ E_bdry := by
      intro y hy
      by_cases h1 : y 1 = N
      · exact Or.inr h1
      · have hgtN : N < y 1 := lt_of_le_of_ne hy.2.2 (Ne.symm h1)
        by_cases h2 : y 1 < L - 2
        · exact Or.inl (Or.inl (Or.inr ⟨hgtN, h2⟩))
        · by_cases h3 : L + 2 < y 1
          · exact Or.inl (Or.inr h3)
          · exact Or.inl (Or.inl (Or.inl ⟨hy, le_of_not_lt h2, le_of_not_lt h3⟩))
    have hE_mid_sub : E_mid ⊆ U_mid := by
      intro y hy
      exact ⟨by linarith [hy.1.1], by linarith [hy.1.2.1], by linarith [hy.2.1], by linarith [hy.2.2]⟩
    have hexp_cont : Continuous (fun y : PlaneCoord => Real.exp (2 * δ * y 1)) :=
      Real.continuous_exp.comp (continuous_const.mul (EuclideanSpace.proj (1 : Fin 2)).continuous)
    have hzero1 : (∫⁻ y in U_out1, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1))) = 0 := by
      refine (lintegral_eq_zero_iff' ?_).2 ?_
      · exact (((hG i ab hab).2.2.mono_measure (Measure.restrict_mono hsub_out1 le_rfl)).aemeasurable.pow_const 2
          |>.mul hexp_cont.aemeasurable).ennreal_ofReal
      · filter_upwards [hG_out1 i ab hab] with y hy
        simp [hy]
    have hzero2 : (∫⁻ y in U_out2, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1))) = 0 := by
      refine (lintegral_eq_zero_iff' ?_).2 ?_
      · exact (((hG i ab hab).2.2.mono_measure (Measure.restrict_mono hsub_out2 le_rfl)).aemeasurable.pow_const 2
          |>.mul hexp_cont.aemeasurable).ennreal_ofReal
      · filter_upwards [hG_out2 i ab hab] with y hy
        simp [hy]
    have hzero_bdry : (∫⁻ y in E_bdry, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1))) = 0 := by
      rw [setLIntegral_measure_zero E_bdry _ (volume_coord1_eq_zero N)]
    have hsplit : (∫⁻ y in endPeriod N, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1))) ≤
        ∫⁻ y in E_mid, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1)) := by
      calc
        (∫⁻ y in endPeriod N, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1)))
            ≤ ∫⁻ y in E_mid ∪ U_out1 ∪ U_out2 ∪ E_bdry,
                ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1)) :=
              lintegral_mono_set hcov
        _ ≤ (∫⁻ y in E_mid ∪ U_out1 ∪ U_out2,
                ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1))) +
              ∫⁻ y in E_bdry, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1)) :=
              lintegral_union_le _ _ _
        _ ≤ ((∫⁻ y in E_mid ∪ U_out1,
                ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1))) +
              ∫⁻ y in U_out2, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1))) + 0 := by
              rw [hzero_bdry]
              exact add_le_add_right (lintegral_union_le _ _ _) 0
        _ ≤ ((∫⁻ y in E_mid, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1))) +
              ∫⁻ y in U_out1, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1))) + 0 + 0 := by
              rw [hzero2]
              exact add_le_add_right (add_le_add_right (lintegral_union_le _ _ _) 0) 0
        _ = ∫⁻ y in E_mid, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1)) := by
              rw [hzero1]; simp
    have hE_mid_meas : MeasurableSet E_mid := by
      have h1 : MeasurableSet (endPeriod N) :=
        (measurableSet_le measurable_const (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable).inter
          ((measurableSet_lt (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable measurable_const).inter
            (measurableSet_le measurable_const (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable))
      have h2 : MeasurableSet {y : PlaneCoord | L - 2 ≤ y 1 ∧ y 1 ≤ L + 2} :=
        (measurableSet_le measurable_const (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable).inter
          (measurableSet_le (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable measurable_const)
      exact h1.inter h2
    have hmid_bd : (∫⁻ y in E_mid, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1))) ≤
        ENNReal.ofReal (Real.exp (4 * δ) * Real.exp (2 * δ * L)) *
          ∫⁻ y in U_mid, ENNReal.ofReal ((H i ab (Φ y)) ^ 2) := by
      have hae_E : ∀ᵐ y ∂(volume.restrict E_mid),
          ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1)) ≤
            ENNReal.ofReal (Real.exp (4 * δ) * Real.exp (2 * δ * L)) *
              ENNReal.ofReal ((H i ab (Φ y)) ^ 2) := by
        filter_upwards [ae_restrict_mem hE_mid_meas,
          ae_restrict_of_ae_restrict_of_subset hE_mid_sub (hG_mid i ab hab)] with y hy hGy
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hsq : (G i ab y) ^ 2 = (H i ab (Φ y)) ^ 2 := by
          rw [hGy, mul_pow, ← pow_mul, mul_comm ab.2 2, pow_mul]
          norm_num
        rw [hsq]
        have hexp : Real.exp (2 * δ * y 1) ≤ Real.exp (4 * δ) * Real.exp (2 * δ * L) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by nlinarith [hy.2.2])
        calc
          (H i ab (Φ y)) ^ 2 * Real.exp (2 * δ * y 1)
              ≤ (H i ab (Φ y)) ^ 2 * (Real.exp (4 * δ) * Real.exp (2 * δ * L)) :=
                mul_le_mul_of_nonneg_left hexp (sq_nonneg _)
          _ = Real.exp (4 * δ) * Real.exp (2 * δ * L) * (H i ab (Φ y)) ^ 2 := by ring
      calc
        (∫⁻ y in E_mid, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1)))
            ≤ ∫⁻ y in E_mid,
                ENNReal.ofReal (Real.exp (4 * δ) * Real.exp (2 * δ * L)) *
                  ENNReal.ofReal ((H i ab (Φ y)) ^ 2) := lintegral_mono_ae hae_E
        _ = ENNReal.ofReal (Real.exp (4 * δ) * Real.exp (2 * δ * L)) *
              ∫⁻ y in E_mid, ENNReal.ofReal ((H i ab (Φ y)) ^ 2) :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (Real.exp (4 * δ) * Real.exp (2 * δ * L)) *
              ∫⁻ y in U_mid, ENNReal.ofReal ((H i ab (Φ y)) ^ 2) :=
              mul_le_mul_left' (lintegral_mono_set hE_mid_sub) _
    have hch : (∫⁻ y in U_mid, ENNReal.ofReal ((H i ab (Φ y)) ^ 2)) =
        ∫⁻ z in neckOpenBox, ENNReal.ofReal ((H i ab z) ^ 2) :=
      hΦ_res.lintegral_comp_emb hΦ_me (fun z => ENNReal.ofReal ((H i ab z) ^ 2))
    calc
      (∫⁻ y in endPeriod N, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1)))
          ≤ ENNReal.ofReal (Real.exp (4 * δ) * Real.exp (2 * δ * L)) *
              ∫⁻ z in neckOpenBox, ENNReal.ofReal ((H i ab z) ^ 2) := by
            rw [← hch]; exact hsplit.trans hmid_bd
      _ = ENNReal.ofReal (Real.exp (4 * δ) * Real.exp (2 * δ * L)) *
            ∫⁻ z in neckOpenBox, (‖H i ab z‖₊ : ℝ≥0∞) ^ (2 : ℝ≥0∞).toReal := by
          congr 1; exact lintegral_congr fun z => ofReal_sq_eq_enorm_rpow (H i ab z)
  have hpow_le : floerTailJetPow m δ N G ≤
      ENNReal.ofReal ((Real.exp (2 * δ) * Real.exp (δ * L) *
        chartSobolevNormVec neckOpenBox m 2 g) ^ 2) := by
    have h1 : floerTailJetPow m δ N G ≤
        ENNReal.ofReal (Real.exp (4 * δ) * Real.exp (2 * δ * L)) *
          ∑ i : Fin n, chartJetNormPow neckOpenBox m 2 (H i) := by
      unfold floerTailJetPow chartJetNormPow
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun ab hab => hterm i ab hab
    have hsum_eq : (∑ i : Fin n, chartJetNormPow neckOpenBox m 2 (H i)) =
        ENNReal.ofReal (∑ i : Fin n, chartSobolevNorm neckOpenBox m 2 (fun z => g z i) ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _)]
      exact Finset.sum_congr rfl fun i _ => chartJetNormPow_eq_sobolev isOpen_neckOpenBox (hH i)
    have hsum_le : (∑ i : Fin n, chartSobolevNorm neckOpenBox m 2 (fun z => g z i) ^ 2) ≤
        chartSobolevNormVec neckOpenBox m 2 g ^ 2 :=
      sum_sq_le_sq_sum _ (fun _ => ENNReal.toReal_nonneg)
    calc
      floerTailJetPow m δ N G
          ≤ ENNReal.ofReal (Real.exp (4 * δ) * Real.exp (2 * δ * L)) *
              ENNReal.ofReal (∑ i : Fin n, chartSobolevNorm neckOpenBox m 2 (fun z => g z i) ^ 2) := by
            rw [← hsum_eq]; exact h1
      _ = ENNReal.ofReal ((Real.exp (4 * δ) * Real.exp (2 * δ * L)) *
            ∑ i : Fin n, chartSobolevNorm neckOpenBox m 2 (fun z => g z i) ^ 2) :=
            (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ ENNReal.ofReal ((Real.exp (4 * δ) * Real.exp (2 * δ * L)) *
            chartSobolevNormVec neckOpenBox m 2 g ^ 2) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsum_le (by positivity))
      _ = ENNReal.ofReal ((Real.exp (2 * δ) * Real.exp (δ * L) *
            chartSobolevNormVec neckOpenBox m 2 g) ^ 2) := by
            congr 1
            have he1 : Real.exp (2 * δ) ^ 2 = Real.exp (4 * δ) := by
              rw [sq, ← Real.exp_add]; congr 1; ring
            have he2 : Real.exp (δ * L) ^ 2 = Real.exp (2 * δ * L) := by
              rw [sq, ← Real.exp_add]; congr 1; ring
            rw [mul_pow, mul_pow, he1, he2]
  have hsq := floerTailNorm_le_jet hG (sq_nonneg _) hpow_le
  have hrhs_nn : 0 ≤ Real.exp (2 * δ) * Real.exp (δ * L) *
      chartSobolevNormVec neckOpenBox m 2 g :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
  nlinarith [show (0 : ℝ) ≤ floerTailNorm m δ N f from ENNReal.toReal_nonneg]

/-- Tail bound when `f y = g (y + !₂[0, -L])` on `endStrip N`, with `g` supported in `|z 1| ≤ 2`
and `W^{m, 2}` on `neckOpenBox`. -/
private theorem floerTailNorm_le_of_neck_shift {n m : ℕ} {δ N L : ℝ}
    (hδ : 0 < δ) (hNL : N + 3 ≤ L)
    {g : PlaneCoord → Fin n → ℝ} (hg_sob : IsChartSobolevVec neckOpenBox m 2 g)
    (hg_supp : ∀ z : PlaneCoord, 2 < |z 1| → g z = 0)
    {f : PlaneCoord → Fin n → ℝ} (hf_tail : IsFloerTail m δ N f)
    (hf_eq : ∀ y ∈ endStrip N, f y = g (y + !₂[0, -L])) :
    floerTailNorm m δ N f ≤
      Real.exp (2 * δ) * Real.exp (δ * L) * chartSobolevNormVec neckOpenBox m 2 g := by
  obtain ⟨G, hG, _⟩ := hf_tail
  choose H hH using hg_sob
  have hO_strip : IsOpen (endStrip N) :=
    isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
  let U_out1 : Set PlaneCoord := {y : PlaneCoord | N < y 1 ∧ y 1 < L - 2}
  let U_out2 : Set PlaneCoord := {y : PlaneCoord | L + 2 < y 1}
  let U_mid : Set PlaneCoord :=
    {y : PlaneCoord | -(1 / 2 : ℝ) < y 0 ∧ y 0 < 3 / 2 ∧ L - 3 < y 1 ∧ y 1 < L + 3}
  have hO_out1 : IsOpen U_out1 :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).inter
      (isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const)
  have hO_out2 : IsOpen U_out2 :=
    isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous
  have hO_mid : IsOpen U_mid :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
      ((isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const).inter
        ((isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).inter
          (isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const)))
  have hsub_out1 : U_out1 ⊆ endStrip N := fun y hy => hy.1
  have hsub_out2 : U_out2 ⊆ endStrip N := fun y hy => by change N < y 1; linarith [show L + 2 < y 1 from hy]
  have hsub_mid : U_mid ⊆ endStrip N := fun y hy => by change N < y 1; linarith [hy.2.2.1]
  let vL : PlaneCoord := !₂[0, -L]
  let Ψ : PlaneCoord → PlaneCoord := fun y => y + vL
  have hΨ_mp : MeasurePreserving Ψ volume volume := measurePreserving_add_right volume vL
  have hΨ_me : MeasurableEmbedding Ψ := (Homeomorph.addRight vL).measurableEmbedding
  have hΨ_pre : Ψ ⁻¹' neckOpenBox = U_mid := by
    ext y
    have h0 : Ψ y 0 = y 0 := by simp [Ψ, vL]
    have h1 : Ψ y 1 = y 1 - L := by simp [Ψ, vL]; ring
    simp only [Set.mem_preimage, neckOpenBox, U_mid, Set.mem_setOf_eq, h0, h1, abs_lt]
    constructor
    · rintro ⟨a, b, c, d⟩; exact ⟨a, b, by linarith, by linarith⟩
    · rintro ⟨a, b, c, d⟩; exact ⟨a, b, by linarith, by linarith⟩
  have hΨ_res : MeasurePreserving Ψ (volume.restrict U_mid) (volume.restrict neckOpenBox) := by
    have := hΨ_mp.restrict_preimage_emb hΨ_me neckOpenBox
    rwa [hΨ_pre] at this
  have hG_out1 : ∀ i, ∀ ab ∈ chartMultiIndices m,
      G i ab =ᵐ[volume.restrict U_out1] fun _ => (0 : ℝ) := by
    intro i ab hab
    have h1 : chartWeakDerivMulti U_out1 ab (fun y => f y i) (G i ab) :=
      word_restrict hO_out1 hO_strip hsub_out1 _ _ _ (hG i ab hab).1
    have h2 : chartWeakDerivMulti U_out1 ab (fun y => f y i) (fun _ => 0) := by
      refine chartWeakDerivWord_zero_on _ ?_
      filter_upwards [ae_restrict_mem hO_out1.measurableSet] with y hy
      rw [hf_eq y (hsub_out1 hy)]
      have hgt : 2 < |(y + !₂[0, -L]) 1| := by
        have h1 : (y + !₂[0, -L]) 1 = y 1 - L := by simp; ring
        rw [h1, abs_of_neg (by linarith [hy.2])]
        linarith [hy.2]
      exact congrFun (hg_supp _ hgt) i
    exact word_unique hO_out1 _ _ _ _ h1 h2
  have hG_out2 : ∀ i, ∀ ab ∈ chartMultiIndices m,
      G i ab =ᵐ[volume.restrict U_out2] fun _ => (0 : ℝ) := by
    intro i ab hab
    have h1 : chartWeakDerivMulti U_out2 ab (fun y => f y i) (G i ab) :=
      word_restrict hO_out2 hO_strip hsub_out2 _ _ _ (hG i ab hab).1
    have h2 : chartWeakDerivMulti U_out2 ab (fun y => f y i) (fun _ => 0) := by
      refine chartWeakDerivWord_zero_on _ ?_
      filter_upwards [ae_restrict_mem hO_out2.measurableSet] with y hy
      rw [hf_eq y (hsub_out2 hy)]
      have hgt : 2 < |(y + !₂[0, -L]) 1| := by
        have h1 : (y + !₂[0, -L]) 1 = y 1 - L := by simp; ring
        rw [h1, abs_of_pos (by linarith [show L + 2 < y 1 from hy])]
        linarith [show L + 2 < y 1 from hy]
      exact congrFun (hg_supp _ hgt) i
    exact word_unique hO_out2 _ _ _ _ h1 h2
  have hG_mid : ∀ i, ∀ ab ∈ chartMultiIndices m,
      G i ab =ᵐ[volume.restrict U_mid] fun y => H i ab (Ψ y) := by
    intro i ab hab
    have h1 : chartWeakDerivMulti U_mid ab (fun y => f y i) (G i ab) :=
      word_restrict hO_mid hO_strip hsub_mid _ _ _ (hG i ab hab).1
    have him : Ψ '' U_mid = neckOpenBox := by
      rw [← hΨ_pre]; exact Set.image_preimage_eq neckOpenBox (add_right_surjective vL)
    have hH_shift : chartWeakDerivMulti U_mid ab
        (fun y => g (Ψ y) i) (fun y => H i ab (Ψ y)) := by
      have hh := (hH i ab hab).1
      rw [← him] at hh
      exact chartWeakDerivWord_comp_add_right _ hh
    have h2 : chartWeakDerivMulti U_mid ab (fun y => f y i) (fun y => H i ab (Ψ y)) := by
      refine (chartWeakDerivWord_congr U_mid _ ?_ _).2 hH_shift
      filter_upwards [ae_restrict_mem hO_mid.measurableSet] with y hy
      exact congrFun (hf_eq y (hsub_mid hy)) i
    exact word_unique hO_mid _ _ _ _ h1 h2
  have hterm : ∀ i, ∀ ab ∈ chartMultiIndices m,
      (∫⁻ y in endPeriod N, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1))) ≤
        ENNReal.ofReal (Real.exp (4 * δ) * Real.exp (2 * δ * L)) *
          ∫⁻ z in neckOpenBox, (‖H i ab z‖₊ : ℝ≥0∞) ^ (2 : ℝ≥0∞).toReal := by
    intro i ab hab
    let E_mid : Set PlaneCoord := endPeriod N ∩ {y : PlaneCoord | L - 2 ≤ y 1 ∧ y 1 ≤ L + 2}
    let E_bdry : Set PlaneCoord := {y : PlaneCoord | y 1 = N}
    have hcov : endPeriod N ⊆ E_mid ∪ U_out1 ∪ U_out2 ∪ E_bdry := by
      intro y hy
      by_cases h1 : y 1 = N
      · exact Or.inr h1
      · have hgtN : N < y 1 := lt_of_le_of_ne hy.2.2 (Ne.symm h1)
        by_cases h2 : y 1 < L - 2
        · exact Or.inl (Or.inl (Or.inr ⟨hgtN, h2⟩))
        · by_cases h3 : L + 2 < y 1
          · exact Or.inl (Or.inr h3)
          · exact Or.inl (Or.inl (Or.inl ⟨hy, le_of_not_lt h2, le_of_not_lt h3⟩))
    have hE_mid_sub : E_mid ⊆ U_mid := by
      intro y hy
      exact ⟨by linarith [hy.1.1], by linarith [hy.1.2.1], by linarith [hy.2.1], by linarith [hy.2.2]⟩
    have hexp_cont : Continuous (fun y : PlaneCoord => Real.exp (2 * δ * y 1)) :=
      Real.continuous_exp.comp (continuous_const.mul (EuclideanSpace.proj (1 : Fin 2)).continuous)
    have hzero1 : (∫⁻ y in U_out1, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1))) = 0 := by
      refine (lintegral_eq_zero_iff' ?_).2 ?_
      · exact (((hG i ab hab).2.2.mono_measure (Measure.restrict_mono hsub_out1 le_rfl)).aemeasurable.pow_const 2
          |>.mul hexp_cont.aemeasurable).ennreal_ofReal
      · filter_upwards [hG_out1 i ab hab] with y hy
        simp [hy]
    have hzero2 : (∫⁻ y in U_out2, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1))) = 0 := by
      refine (lintegral_eq_zero_iff' ?_).2 ?_
      · exact (((hG i ab hab).2.2.mono_measure (Measure.restrict_mono hsub_out2 le_rfl)).aemeasurable.pow_const 2
          |>.mul hexp_cont.aemeasurable).ennreal_ofReal
      · filter_upwards [hG_out2 i ab hab] with y hy
        simp [hy]
    have hzero_bdry : (∫⁻ y in E_bdry, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1))) = 0 := by
      rw [setLIntegral_measure_zero E_bdry _ (volume_coord1_eq_zero N)]
    have hsplit : (∫⁻ y in endPeriod N, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1))) ≤
        ∫⁻ y in E_mid, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1)) := by
      calc
        (∫⁻ y in endPeriod N, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1)))
            ≤ ∫⁻ y in E_mid ∪ U_out1 ∪ U_out2 ∪ E_bdry,
                ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1)) :=
              lintegral_mono_set hcov
        _ ≤ (∫⁻ y in E_mid ∪ U_out1 ∪ U_out2,
                ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1))) +
              ∫⁻ y in E_bdry, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1)) :=
              lintegral_union_le _ _ _
        _ ≤ ((∫⁻ y in E_mid ∪ U_out1,
                ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1))) +
              ∫⁻ y in U_out2, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1))) + 0 := by
              rw [hzero_bdry]
              exact add_le_add_right (lintegral_union_le _ _ _) 0
        _ ≤ ((∫⁻ y in E_mid, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1))) +
              ∫⁻ y in U_out1, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1))) + 0 + 0 := by
              rw [hzero2]
              exact add_le_add_right (add_le_add_right (lintegral_union_le _ _ _) 0) 0
        _ = ∫⁻ y in E_mid, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1)) := by
              rw [hzero1]; simp
    have hE_mid_meas : MeasurableSet E_mid := by
      have h1 : MeasurableSet (endPeriod N) :=
        (measurableSet_le measurable_const (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable).inter
          ((measurableSet_lt (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable measurable_const).inter
            (measurableSet_le measurable_const (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable))
      have h2 : MeasurableSet {y : PlaneCoord | L - 2 ≤ y 1 ∧ y 1 ≤ L + 2} :=
        (measurableSet_le measurable_const (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable).inter
          (measurableSet_le (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable measurable_const)
      exact h1.inter h2
    have hmid_bd : (∫⁻ y in E_mid, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1))) ≤
        ENNReal.ofReal (Real.exp (4 * δ) * Real.exp (2 * δ * L)) *
          ∫⁻ y in U_mid, ENNReal.ofReal ((H i ab (Ψ y)) ^ 2) := by
      have hae_E : ∀ᵐ y ∂(volume.restrict E_mid),
          ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1)) ≤
            ENNReal.ofReal (Real.exp (4 * δ) * Real.exp (2 * δ * L)) *
              ENNReal.ofReal ((H i ab (Ψ y)) ^ 2) := by
        filter_upwards [ae_restrict_mem hE_mid_meas,
          ae_restrict_of_ae_restrict_of_subset hE_mid_sub (hG_mid i ab hab)] with y hy hGy
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hGy]
        have hexp : Real.exp (2 * δ * y 1) ≤ Real.exp (4 * δ) * Real.exp (2 * δ * L) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by nlinarith [hy.2.2])
        calc
          (H i ab (Ψ y)) ^ 2 * Real.exp (2 * δ * y 1)
              ≤ (H i ab (Ψ y)) ^ 2 * (Real.exp (4 * δ) * Real.exp (2 * δ * L)) :=
                mul_le_mul_of_nonneg_left hexp (sq_nonneg _)
          _ = Real.exp (4 * δ) * Real.exp (2 * δ * L) * (H i ab (Ψ y)) ^ 2 := by ring
      calc
        (∫⁻ y in E_mid, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1)))
            ≤ ∫⁻ y in E_mid,
                ENNReal.ofReal (Real.exp (4 * δ) * Real.exp (2 * δ * L)) *
                  ENNReal.ofReal ((H i ab (Ψ y)) ^ 2) := lintegral_mono_ae hae_E
        _ = ENNReal.ofReal (Real.exp (4 * δ) * Real.exp (2 * δ * L)) *
              ∫⁻ y in E_mid, ENNReal.ofReal ((H i ab (Ψ y)) ^ 2) :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (Real.exp (4 * δ) * Real.exp (2 * δ * L)) *
              ∫⁻ y in U_mid, ENNReal.ofReal ((H i ab (Ψ y)) ^ 2) :=
              mul_le_mul_left' (lintegral_mono_set hE_mid_sub) _
    have hch : (∫⁻ y in U_mid, ENNReal.ofReal ((H i ab (Ψ y)) ^ 2)) =
        ∫⁻ z in neckOpenBox, ENNReal.ofReal ((H i ab z) ^ 2) :=
      hΨ_res.lintegral_comp_emb hΨ_me (fun z => ENNReal.ofReal ((H i ab z) ^ 2))
    calc
      (∫⁻ y in endPeriod N, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1)))
          ≤ ENNReal.ofReal (Real.exp (4 * δ) * Real.exp (2 * δ * L)) *
              ∫⁻ z in neckOpenBox, ENNReal.ofReal ((H i ab z) ^ 2) := by
            rw [← hch]; exact hsplit.trans hmid_bd
      _ = ENNReal.ofReal (Real.exp (4 * δ) * Real.exp (2 * δ * L)) *
            ∫⁻ z in neckOpenBox, (‖H i ab z‖₊ : ℝ≥0∞) ^ (2 : ℝ≥0∞).toReal := by
          congr 1; exact lintegral_congr fun z => ofReal_sq_eq_enorm_rpow (H i ab z)
  have hpow_le : floerTailJetPow m δ N G ≤
      ENNReal.ofReal ((Real.exp (2 * δ) * Real.exp (δ * L) *
        chartSobolevNormVec neckOpenBox m 2 g) ^ 2) := by
    have h1 : floerTailJetPow m δ N G ≤
        ENNReal.ofReal (Real.exp (4 * δ) * Real.exp (2 * δ * L)) *
          ∑ i : Fin n, chartJetNormPow neckOpenBox m 2 (H i) := by
      unfold floerTailJetPow chartJetNormPow
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun ab hab => hterm i ab hab
    have hsum_eq : (∑ i : Fin n, chartJetNormPow neckOpenBox m 2 (H i)) =
        ENNReal.ofReal (∑ i : Fin n, chartSobolevNorm neckOpenBox m 2 (fun z => g z i) ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _)]
      exact Finset.sum_congr rfl fun i _ => chartJetNormPow_eq_sobolev isOpen_neckOpenBox (hH i)
    have hsum_le : (∑ i : Fin n, chartSobolevNorm neckOpenBox m 2 (fun z => g z i) ^ 2) ≤
        chartSobolevNormVec neckOpenBox m 2 g ^ 2 :=
      sum_sq_le_sq_sum _ (fun _ => ENNReal.toReal_nonneg)
    calc
      floerTailJetPow m δ N G
          ≤ ENNReal.ofReal (Real.exp (4 * δ) * Real.exp (2 * δ * L)) *
              ENNReal.ofReal (∑ i : Fin n, chartSobolevNorm neckOpenBox m 2 (fun z => g z i) ^ 2) := by
            rw [← hsum_eq]; exact h1
      _ = ENNReal.ofReal ((Real.exp (4 * δ) * Real.exp (2 * δ * L)) *
            ∑ i : Fin n, chartSobolevNorm neckOpenBox m 2 (fun z => g z i) ^ 2) :=
            (ENNReal.ofReal_mul (by positivity)).symm
      _ ≤ ENNReal.ofReal ((Real.exp (4 * δ) * Real.exp (2 * δ * L)) *
            chartSobolevNormVec neckOpenBox m 2 g ^ 2) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsum_le (by positivity))
      _ = ENNReal.ofReal ((Real.exp (2 * δ) * Real.exp (δ * L) *
            chartSobolevNormVec neckOpenBox m 2 g) ^ 2) := by
            congr 1
            have he1 : Real.exp (2 * δ) ^ 2 = Real.exp (4 * δ) := by
              rw [sq, ← Real.exp_add]; congr 1; ring
            have he2 : Real.exp (δ * L) ^ 2 = Real.exp (2 * δ * L) := by
              rw [sq, ← Real.exp_add]; congr 1; ring
            rw [mul_pow, mul_pow, he1, he2]
  have hsq := floerTailNorm_le_jet hG (sq_nonneg _) hpow_le
  have hrhs_nn : 0 ≤ Real.exp (2 * δ) * Real.exp (δ * L) *
      chartSobolevNormVec neckOpenBox m 2 g :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
  nlinarith [show (0 : ℝ) ≤ floerTailNorm m δ N f from ENNReal.toReal_nonneg]

end Helpers

/-! ### 3. Main neck-supported split norm bound -/

section NeckSplitBound

variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}

/-- Uniform bound on `|z 1|` over all patch regions of a fixed `FloerNormChoice`. -/
private theorem exists_patch_s_bound {X : FloerCylinderInput} (c : FloerNormChoice X) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (j : Fin c.m) (z : PlaneCoord), z ∈ (c.patch j).region → |z 1| ≤ B := by
  have hbd : ∀ j : Fin c.m, ∃ Bj : ℝ, 0 ≤ Bj ∧ ∀ z ∈ (c.patch j).region, |z 1| ≤ Bj := by
    intro j
    have hcomp : IsCompact (closure (c.patch j).region) := (c.patch j).isCompact_closure
    have him : IsCompact ((fun z : PlaneCoord => |z 1|) '' closure (c.patch j).region) :=
      hcomp.image (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.abs
    obtain ⟨Bj, hBj⟩ := him.bddAbove
    refine ⟨max Bj 0, le_max_right _ _, fun z hz => ?_⟩
    exact (hBj ⟨z, subset_closure hz, rfl⟩).trans (le_max_left _ _)
  choose Bj hBj0 hBj using hbd
  refine ⟨∑ j : Fin c.m, Bj j, Finset.sum_nonneg fun j _ => hBj0 j, fun j z hz => ?_⟩
  exact (hBj j z hz).trans (Finset.single_le_sum (fun i _ => hBj0 i) (Finset.mem_univ j))

/-- For any `(0, 1)`-form `y ∈ d.glued.Y` with representative `η` supported in `|s| ≤ 2`,
the split norm `‖ts.S₁ y‖ + ‖ts.S₂ y‖` is bounded by `C * exp (δ * L) * neckFormNorm d A η`
with `C > 0` and `L₀` independent of `L` and `d`. -/
theorem exists_neck_split_bound
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ)
    (A : FloerTube q) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℝ, ∀ (L : ℝ) (d : FloerGluingDiagram m₁ m₂),
      d.IsPregluing A L →
      (∀ y : PlaneCoord, |y 1| ≤ 3 →
        m₁.stage.map.u ((y 0 : FloerTime), y 1 - L) ∈ A.image (y 0 : FloerTime) ∧
        m₂.stage.map.u ((y 0 : FloerTime), y 1 + L) ∈ A.image (y 0 : FloerTime) ∧
        d.glued.stage.map.u ((y 0 : FloerTime), y 1) ∈ A.image (y 0 : FloerTime)) →
      ∀ (ts : TargetSplitData d A L), L₀ ≤ L →
      ∀ (y : d.glued.Y) (η : FloerForms d.glued.stage.includeData.1.raw),
        d.glued.tgt.rel y η →
        (∀ z : PlaneCoord, 2 < |z 1| → η z = 0) →
        ‖ts.S₁ y‖ + ‖ts.S₂ y‖ ≤ C * Real.exp (δ * L) * neckFormNorm d A η := by
  obtain ⟨c₁, _, hc₁_tube⟩ := exists_tube_normChoice_left m₁ A
  obtain ⟨c₂, _, hc₂_tube⟩ := exists_tube_normChoice_right m₂ A
  obtain ⟨K₁, hK₁_pos, hK₁⟩ := target_norm_le_dir1 m₁ c₁
  obtain ⟨K₂, hK₂_pos, hK₂⟩ := target_norm_le_dir1 m₂ c₂
  obtain ⟨B₁, hB₁_nn, hB₁⟩ := exists_patch_s_bound c₁
  obtain ⟨B₂, hB₂_nn, hB₂⟩ := exists_patch_s_bound c₂
  let M₁ : PlaneCoord → Matrix (Fin A.n) (Fin A.n) ℝ :=
    fun z => floerStep (z 1) • (1 : Matrix (Fin A.n) (Fin A.n) ℝ)
  let M₂ : PlaneCoord → Matrix (Fin A.n) (Fin A.n) ℝ :=
    fun z => (1 - floerStep (z 1)) • (1 : Matrix (Fin A.n) (Fin A.n) ℝ)
  have hM₁_smooth : ∀ r : ℕ, ContDiffOn ℝ r (fun z i j => M₁ z i j) Set.univ := by
    intro r
    refine contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j => ?_
    have hstep : ContDiff ℝ r (fun z : PlaneCoord => floerStep (z 1)) :=
      (contDiff_floerStep.of_le (WithTop.coe_le_coe.2 le_top)).comp
        (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff
    have hcent : (fun z : PlaneCoord => M₁ z i j) =
        fun z => floerStep (z 1) * (1 : Matrix (Fin A.n) (Fin A.n) ℝ) i j := by
      funext z; simp [M₁]
    rw [hcent]
    exact (hstep.mul contDiff_const).contDiffOn
  have hM₂_smooth : ∀ r : ℕ, ContDiffOn ℝ r (fun z i j => M₂ z i j) Set.univ := by
    intro r
    refine contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j => ?_
    have hstep : ContDiff ℝ r (fun z : PlaneCoord => 1 - floerStep (z 1)) :=
      contDiff_const.sub ((contDiff_floerStep.of_le (WithTop.coe_le_coe.2 le_top)).comp
        (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff)
    have hcent : (fun z : PlaneCoord => M₂ z i j) =
        fun z => (1 - floerStep (z 1)) * (1 : Matrix (Fin A.n) (Fin A.n) ℝ) i j := by
      funext z; simp [M₂]
    rw [hcent]
    exact (hstep.mul contDiff_const).contDiffOn
  have hrel : IsChartRelCompact neckOpenBox Set.univ :=
    ⟨isCompact_closure_neckOpenBox, subset_univ _⟩
  obtain ⟨Cm₁, hCm₁_pos, hCm₁⟩ :=
    matrixMultiplier (Fin A.n) Set.univ isOpen_univ M₁ hM₁_smooth (k - 1) 2 two_exp
      neckOpenBox isOpen_neckOpenBox hrel
  obtain ⟨Cm₂, hCm₂_pos, hCm₂⟩ :=
    matrixMultiplier (Fin A.n) Set.univ isOpen_univ M₂ hM₂_smooth (k - 1) 2 two_exp
      neckOpenBox isOpen_neckOpenBox hrel
  let C : ℝ := (K₁ * Cm₁ + K₂ * Cm₂) * Real.exp (2 * δ)
  let L₀ : ℝ := max (max (B₁ + 3) (B₂ + 3)) (max (c₁.cut + 4) (c₂.cut + 4))
  refine ⟨C, by positivity, L₀, fun L d hd htube ts hL y η hη hsupp => ?_⟩
  have hδ_pos : 0 < δ := m₁.stage.small.2.1
  have hL_B1 : B₁ + 3 ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have hL_B2 : B₂ + 3 ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have hL_c1 : c₁.cut + 4 ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hL_c2 : c₂.cut + 4 ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have hneck_sob : IsChartSobolevVec neckOpenBox (k - 1) 2 (neckTubeExpr d A η) := by
    let U4 : Set PlaneCoord := {z : PlaneCoord | |z 1| < 4}
    have hU4_open : IsOpen U4 :=
      isOpen_lt (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.abs continuous_const
    have hin4 : ∀ z ∈ U4, d.glued.stage.map.outward true z ∈ A.image (z 0 : FloerTime) := by
      intro z hz
      change |z 1| < 4 at hz
      by_cases h3 : |z 1| ≤ 3
      · exact (htube z h3).2.2
      · push_neg at h3
        rcases lt_or_gt_of_ne (show z 1 ≠ 0 by intro h0; simp [h0] at h3; linarith) with hneg | hpos
        · have hz1 : z 1 ≤ -1 := by
            have := abs_of_neg hneg; linarith
          have heq : d.glued.stage.map.u ((z 0 : FloerTime), z 1) =
              m₂.stage.map.u ((z 0 : FloerTime), z 1 + L) := hd.2.2.2.2.2.2.1 (z 0 : FloerTime) (z 1) hz1
          change d.glued.stage.map.u ((z 0 : FloerTime), z 1) ∈ A.image (z 0 : FloerTime)
          rw [heq]
          have hcut : c₂.cut ≤ z 1 + L := by
            have := abs_of_neg hneg; linarith
          have hin2 := c₂.inTube true (z + !₂[0, L]) (by simp; linarith)
          rw [hc₂_tube] at hin2
          simpa [FloerCylinderMap.outward, reflectAt] using hin2
        · have hz1 : 1 ≤ z 1 := by
            have := abs_of_pos hpos; linarith
          have heq : d.glued.stage.map.u ((z 0 : FloerTime), z 1) =
              m₁.stage.map.u ((z 0 : FloerTime), z 1 - L) := hd.2.2.2.2.2.1 (z 0 : FloerTime) (z 1) hz1
          change d.glued.stage.map.u ((z 0 : FloerTime), z 1) ∈ A.image (z 0 : FloerTime)
          rw [heq]
          have hcut : c₁.cut ≤ L - z 1 := by
            have := abs_of_pos hpos; linarith
          have hin1 := c₁.inTube false (!₂[z 0, L - z 1]) (by simp; linarith)
          rw [hc₁_tube] at hin1
          have hneg_eq : -(L - z 1) = z 1 - L := by ring
          simpa [FloerCylinderMap.outward, reflectAt, hneg_eq] using hin1
    have hcl_sub : closure neckOpenBox ⊆ U4 := by
      have hsub : neckOpenBox ⊆ {z : PlaneCoord | |z 1| ≤ 3} := fun z hz => hz.2.2.le
      have hclosed : IsClosed {z : PlaneCoord | |z 1| ≤ 3} :=
        isClosed_le (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.abs continuous_const
      exact (closure_minimal hsub hclosed).trans fun z hz =>
        lt_of_le_of_lt (show |z 1| ≤ 3 from hz) (by norm_num)
    have hloc_η : d.glued.stage.includeData.1.raw.IsLocalSobolev (k - 1) (fun z => η z (planeDir 1)) :=
      ((d.glued.tgt.isRealization.rep_mem y η hη).2.2 1).1
    intro i
    refine isChartSobolev_of_compact_local isOpen_neckOpenBox isCompact_closure_neckOpenBox
      (fun z hz => ?_)
    obtain ⟨V, hV_open, hzV, _, hV_sob⟩ :=
      tubeCoord_local_sobolev (x := d.glued.stage.includeData.1) A
        (four_le_pred_order d.glued.stage.includeData.1) (Nat.sub_le k 1)
        hU4_open hin4 hloc_η (hcl_sub hz)
    exact ⟨V, hV_open, hzV, hV_sob i⟩
  let g₁ : PlaneCoord → Fin A.n → ℝ := fun z => floerStep (z 1) • neckTubeExpr d A η z
  let g₂ : PlaneCoord → Fin A.n → ℝ := fun z => (1 - floerStep (z 1)) • neckTubeExpr d A η z
  have hg₁_eq : g₁ = fun z => (M₁ z).mulVec (neckTubeExpr d A η z) := by
    funext z; ext i; simp [g₁, M₁, Matrix.mulVec, dotProduct, Matrix.one_apply]
  have hg₂_eq : g₂ = fun z => (M₂ z).mulVec (neckTubeExpr d A η z) := by
    funext z; ext i; simp [g₂, M₂, Matrix.mulVec, dotProduct, Matrix.one_apply]
  obtain ⟨hg₁_sob, hg₁_bd⟩ := hCm₁ (neckTubeExpr d A η) hneck_sob
  obtain ⟨hg₂_sob, hg₂_bd⟩ := hCm₂ (neckTubeExpr d A η) hneck_sob
  rw [← hg₁_eq] at hg₁_sob hg₁_bd
  rw [← hg₂_eq] at hg₂_sob hg₂_bd
  have hg₁_supp : ∀ z : PlaneCoord, 2 < |z 1| → g₁ z = 0 := by
    intro z hz
    have h0 : η z (planeDir 1) = 0 := by rw [hsupp z hz]; rfl
    change floerStep (z 1) • mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (z 0 : FloerTime))
      (floerPoint d.glued.stage.map z) (η z (planeDir 1)) = 0
    rw [h0, map_zero, smul_zero]
  have hg₂_supp : ∀ z : PlaneCoord, 2 < |z 1| → g₂ z = 0 := by
    intro z hz
    have h0 : η z (planeDir 1) = 0 := by rw [hsupp z hz]; rfl
    change (1 - floerStep (z 1)) • mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (z 0 : FloerTime))
      (floerPoint d.glued.stage.map z) (η z (planeDir 1)) = 0
    rw [h0, map_zero, smul_zero]
  have hS₁_rel : m₁.tgt.rel (ts.S₁ y) (split₁Rep d A L η) := ts.S₁_rel y η hη
  have hS₁_norm : ‖ts.S₁ y‖ ≤ K₁ * c₁.alongNorm (k - 1) δ (split₁Dir1 d A L η) := by
    have h1 := hK₁ (ts.S₁ y) (split₁Rep d A L η) hS₁_rel
    have hcomp : (fun z => split₁Rep d A L η z (planeDir 1)) = split₁Dir1 d A L η := by
      funext z; exact mkAntiLinear_dir1 _ _ _
    rwa [hcomp] at h1
  have hS₁_patches : (∑ j : Fin c₁.m,
      chartSobolevNormVec (c₁.patch j).region (k - 1) 2
        ((c₁.patch j).expr (split₁Dir1 d A L η))) = 0 := by
    refine Finset.sum_eq_zero fun j _ =>
      chartSobolevNormVec_eq_zero_of_eq_zero_open (c₁.patch j).isOpen_region fun z hz => ?_
    have hgt : 2 < |(z + !₂[0, L]) 1| := by
      have hzB : |z 1| ≤ B₁ := hB₁ j z hz
      have h1 : (z + !₂[0, L]) 1 = z 1 + L := by simp
      rw [h1, abs_of_pos (by linarith [neg_le_abs (z 1), le_abs_self (z 1)])]
      linarith [neg_le_abs (z 1)]
    have hdir0 : split₁Dir1 d A L η z = 0 := by
      unfold split₁Dir1
      simp [hsupp _ hgt]
    simp [FloerPatch.expr, hdir0]
  have hS₁_tail_true : floerTailNorm (k - 1) δ c₁.cut
      (m₁.stage.includeData.1.raw.tubeExpr true (c₁.tube true) (split₁Dir1 d A L η)) = 0 := by
    refine floerTailNorm_eq_zero_of_eq_zero fun z hz => ?_
    have hgt : 2 < |(z + !₂[0, L]) 1| := by
      have h1 : (z + !₂[0, L]) 1 = z 1 + L := by simp
      rw [h1, abs_of_pos (by linarith [show c₁.cut < z 1 from hz, c₁.zero_le_cut])]
      linarith [show c₁.cut < z 1 from hz, c₁.zero_le_cut]
    have hdir0 : split₁Dir1 d A L η z = 0 := by
      unfold split₁Dir1
      simp [hsupp _ hgt]
    simp [FloerCylinderInput.tubeExpr, reflectAt, hdir0]
  have hS₁_tail_false_mem : IsFloerTail (k - 1) δ c₁.cut
      (m₁.stage.includeData.1.raw.tubeExpr false A (split₁Dir1 d A L η)) := by
    have hsub := FloerModels.targetSpace_sub (x := m₁.stage.includeData.1) m₁.tgt.choice c₁
    have hmem : split₁Rep d A L η ∈ (FloerModels.targetSpace m₁.tgt.choice).sub :=
      m₁.tgt.isRealization.rep_mem (ts.S₁ y) (split₁Rep d A L η) hS₁_rel
    rw [hsub] at hmem
    have ht := (hmem.2.2 1).2 false
    rw [hc₁_tube] at ht
    have hcomp : (fun z => (split₁Rep d A L η z) (planeDir 1)) =
        split₁Dir1 d A L η := by
      funext z; exact mkAntiLinear_dir1 _ _ _
    rwa [hcomp] at ht
  have hS₁_tail_false_eq : ∀ z ∈ endStrip c₁.cut,
      m₁.stage.includeData.1.raw.tubeExpr false A (split₁Dir1 d A L η) z =
        g₁ (reflectAt false z + !₂[0, L]) := by
    intro z _
    let w : PlaneCoord := reflectAt false z + !₂[0, L]
    have hw0 : (w 0 : FloerTime) = (z 0 : FloerTime) := by simp [w, reflectAt_false_0]
    have hw1 : w 1 = L - z 1 := by simp [w, reflectAt_false_1]; ring
    by_cases hgt : 2 < |w 1|
    · have h0 : η w = 0 := hsupp w hgt
      have h0' : η w (planeDir 1) = 0 := by rw [h0]; rfl
      have hdir0 : split₁Dir1 d A L η (reflectAt false z) = 0 := by
        unfold split₁Dir1; simp [w, h0]
      change _ = g₁ w
      simp only [FloerCylinderInput.tubeExpr, hdir0, map_zero]
      change 0 = floerStep (w 1) • mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (w 0 : FloerTime))
        (floerPoint d.glued.stage.map w) (η w (planeDir 1))
      rw [h0', map_zero, smul_zero]
    · push_neg at hgt
      have h3 : |w 1| ≤ 3 := hgt.trans (by norm_num)
      have htu := htube w h3
      have hpt_m1 : m₁.stage.map.outward false z = m₁.stage.map.u ((w 0 : FloerTime), w 1 - L) := by
        change m₁.stage.map.u ((z 0 : FloerTime), -z 1) = m₁.stage.map.u ((w 0 : FloerTime), w 1 - L)
        rw [hw0, hw1]; congr 1; congr 1; ring
      have hpt_m1' : m₁.stage.map.outward true (reflectAt false z) = m₁.stage.map.outward false z := by
        change m₁.stage.map.u (((reflectAt false z) 0 : FloerTime), (reflectAt false z) 1) =
          m₁.stage.map.u ((z 0 : FloerTime), -z 1)
        rw [reflectAt_false_0, reflectAt_false_1]
      have htime_ref : ((reflectAt false z) 0 : FloerTime) = (z 0 : FloerTime) := by
        rw [reflectAt_false_0]
      unfold FloerCylinderInput.tubeExpr split₁Dir1
      dsimp only
      rw [_root_.map_smul]
      change floerStep (w 1) •
        mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (z 0 : FloerTime)) (m₁.stage.map.outward false z)
          (if 1 ≤ w 1 then η w (planeDir 1)
           else tubeTransport A ((reflectAt false z) 0 : FloerTime)
             (d.glued.stage.map.outward true w) (m₁.stage.map.outward true (reflectAt false z))
             (η w (planeDir 1))) =
        floerStep (w 1) • neckTubeExpr d A η w
      congr 1
      split_ifs with h1
      · have hpre : d.glued.stage.map.u ((w 0 : FloerTime), w 1) =
            m₁.stage.map.u ((w 0 : FloerTime), w 1 - L) := hd.2.2.2.2.2.1 (w 0 : FloerTime) (w 1) h1
        have hpt_eq : m₁.stage.map.outward false z = floerPoint d.glued.stage.map w := by
          rw [hpt_m1, ← hpre]; rfl
        exact mfderiv_log_congr A hw0.symm hpt_eq HEq.rfl
      · have hm1_in : m₁.stage.map.outward false z ∈ A.image (z 0 : FloerTime) := by
          rw [hpt_m1, ← hw0]; exact htu.1
        have htr : tubeTransport A ((reflectAt false z) 0 : FloerTime)
            (d.glued.stage.map.outward true w) (m₁.stage.map.outward true (reflectAt false z))
            (η w (planeDir 1)) =
            tubeTransport A (z 0 : FloerTime)
              (floerPoint d.glued.stage.map w) (m₁.stage.map.outward false z)
              (η w (planeDir 1)) := by
          rw [htime_ref]
          exact tubeTransport_congr A (z 0 : FloerTime) rfl hpt_m1' _
        rw [htr, mfderiv_log_tubeTransport A (z 0 : FloerTime) _ hm1_in _]
        exact mfderiv_log_congr A hw0.symm rfl HEq.rfl
  have hS₁_tail_false_bd : floerTailNorm (k - 1) δ c₁.cut
      (m₁.stage.includeData.1.raw.tubeExpr false (c₁.tube false) (split₁Dir1 d A L η)) ≤
      Real.exp (2 * δ) * Real.exp (δ * L) * (Cm₁ * neckFormNorm d A η) := by
    rw [hc₁_tube]
    exact (floerTailNorm_le_of_neck_reflect hδ_pos (by linarith) hg₁_sob hg₁_supp
      hS₁_tail_false_mem hS₁_tail_false_eq).trans
      (mul_le_mul_of_nonneg_left hg₁_bd (by positivity))
  have hS₁_bd : ‖ts.S₁ y‖ ≤ K₁ * Cm₁ * Real.exp (2 * δ) * Real.exp (δ * L) * neckFormNorm d A η := by
    have halong : c₁.alongNorm (k - 1) δ (split₁Dir1 d A L η) =
        floerTailNorm (k - 1) δ c₁.cut
          (m₁.stage.includeData.1.raw.tubeExpr false (c₁.tube false) (split₁Dir1 d A L η)) := by
      unfold FloerNormChoice.alongNorm
      rw [hS₁_patches, zero_add, Fintype.sum_bool, hS₁_tail_true, zero_add]
    calc
      ‖ts.S₁ y‖ ≤ K₁ * c₁.alongNorm (k - 1) δ (split₁Dir1 d A L η) := hS₁_norm
      _ = K₁ * floerTailNorm (k - 1) δ c₁.cut
            (m₁.stage.includeData.1.raw.tubeExpr false (c₁.tube false) (split₁Dir1 d A L η)) := by
          rw [halong]
      _ ≤ K₁ * (Real.exp (2 * δ) * Real.exp (δ * L) * (Cm₁ * neckFormNorm d A η)) :=
          mul_le_mul_of_nonneg_left hS₁_tail_false_bd hK₁_pos.le
      _ = K₁ * Cm₁ * Real.exp (2 * δ) * Real.exp (δ * L) * neckFormNorm d A η := by ring
  have hS₂_rel : m₂.tgt.rel (ts.S₂ y) (split₂Rep d A L η) := ts.S₂_rel y η hη
  have hS₂_norm : ‖ts.S₂ y‖ ≤ K₂ * c₂.alongNorm (k - 1) δ (split₂Dir1 d A L η) := by
    have h1 := hK₂ (ts.S₂ y) (split₂Rep d A L η) hS₂_rel
    have hcomp : (fun z => split₂Rep d A L η z (planeDir 1)) = split₂Dir1 d A L η := by
      funext z; exact mkAntiLinear_dir1 _ _ _
    rwa [hcomp] at h1
  have hS₂_patches : (∑ j : Fin c₂.m,
      chartSobolevNormVec (c₂.patch j).region (k - 1) 2
        ((c₂.patch j).expr (split₂Dir1 d A L η))) = 0 := by
    refine Finset.sum_eq_zero fun j _ =>
      chartSobolevNormVec_eq_zero_of_eq_zero_open (c₂.patch j).isOpen_region fun z hz => ?_
    have hgt : 2 < |(z + !₂[0, -L]) 1| := by
      have hzB : |z 1| ≤ B₂ := hB₂ j z hz
      have h1 : (z + !₂[0, -L]) 1 = z 1 - L := by simp; ring
      rw [h1, abs_of_neg (by linarith [le_abs_self (z 1)])]
      linarith [le_abs_self (z 1)]
    have hdir0 : split₂Dir1 d A L η z = 0 := by
      unfold split₂Dir1
      simp [hsupp _ hgt]
    simp [FloerPatch.expr, hdir0]
  have hS₂_tail_false : floerTailNorm (k - 1) δ c₂.cut
      (m₂.stage.includeData.1.raw.tubeExpr false (c₂.tube false) (split₂Dir1 d A L η)) = 0 := by
    refine floerTailNorm_eq_zero_of_eq_zero fun z hz => ?_
    have hgt : 2 < |(reflectAt false z + !₂[0, -L]) 1| := by
      have h1 : (reflectAt false z + !₂[0, -L]) 1 = -z 1 - L := by simp [reflectAt_false_1]; ring
      rw [h1, abs_of_neg (by linarith [show c₂.cut < z 1 from hz, c₂.zero_le_cut])]
      linarith [show c₂.cut < z 1 from hz, c₂.zero_le_cut]
    have hdir0 : split₂Dir1 d A L η (reflectAt false z) = 0 := by
      unfold split₂Dir1
      simp [hsupp _ hgt]
    simp [FloerCylinderInput.tubeExpr, hdir0]
  have hS₂_tail_true_mem : IsFloerTail (k - 1) δ c₂.cut
      (m₂.stage.includeData.1.raw.tubeExpr true A (split₂Dir1 d A L η)) := by
    have hsub := FloerModels.targetSpace_sub (x := m₂.stage.includeData.1) m₂.tgt.choice c₂
    have hmem : split₂Rep d A L η ∈ (FloerModels.targetSpace m₂.tgt.choice).sub :=
      m₂.tgt.isRealization.rep_mem (ts.S₂ y) (split₂Rep d A L η) hS₂_rel
    rw [hsub] at hmem
    have ht := (hmem.2.2 1).2 true
    rw [hc₂_tube] at ht
    have hcomp : (fun z => (split₂Rep d A L η z) (planeDir 1)) =
        split₂Dir1 d A L η := by
      funext z; exact mkAntiLinear_dir1 _ _ _
    rwa [hcomp] at ht
  have hS₂_tail_true_eq : ∀ z ∈ endStrip c₂.cut,
      m₂.stage.includeData.1.raw.tubeExpr true A (split₂Dir1 d A L η) z =
        g₂ (z + !₂[0, -L]) := by
    intro z _
    let w : PlaneCoord := z + !₂[0, -L]
    have hw0 : (w 0 : FloerTime) = (z 0 : FloerTime) := by simp [w]
    have hw1 : w 1 = z 1 - L := by simp [w]; ring
    by_cases hgt : 2 < |w 1|
    · have h0 : η w = 0 := hsupp w hgt
      have h0' : η w (planeDir 1) = 0 := by rw [h0]; rfl
      have hdir0 : split₂Dir1 d A L η z = 0 := by
        unfold split₂Dir1; simp [w, h0]
      change _ = g₂ w
      simp only [FloerCylinderInput.tubeExpr, reflectAt, ↓reduceIte, hdir0, map_zero]
      change 0 = (1 - floerStep (w 1)) • mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (w 0 : FloerTime))
        (floerPoint d.glued.stage.map w) (η w (planeDir 1))
      rw [h0', map_zero, smul_zero]
    · push_neg at hgt
      have h3 : |w 1| ≤ 3 := hgt.trans (by norm_num)
      have htu := htube w h3
      have hpt_m2 : m₂.stage.map.outward true z = m₂.stage.map.u ((w 0 : FloerTime), w 1 + L) := by
        change m₂.stage.map.u ((z 0 : FloerTime), z 1) = m₂.stage.map.u ((w 0 : FloerTime), w 1 + L)
        rw [hw0, hw1]; congr 1; congr 1; ring
      unfold FloerCylinderInput.tubeExpr split₂Dir1
      dsimp only [reflectAt]
      simp only [↓reduceIte, _root_.map_smul]
      change (1 - floerStep (w 1)) •
        mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (z 0 : FloerTime)) (m₂.stage.map.outward true z)
          (if w 1 ≤ -1 then η w (planeDir 1)
           else tubeTransport A (z 0 : FloerTime)
             (d.glued.stage.map.outward true w) (m₂.stage.map.outward true z)
             (η w (planeDir 1))) =
        (1 - floerStep (w 1)) • neckTubeExpr d A η w
      congr 1
      split_ifs with h1
      · have hpre : d.glued.stage.map.u ((w 0 : FloerTime), w 1) =
            m₂.stage.map.u ((w 0 : FloerTime), w 1 + L) := hd.2.2.2.2.2.2.1 (w 0 : FloerTime) (w 1) h1
        have hpt_eq : m₂.stage.map.outward true z = floerPoint d.glued.stage.map w := by
          rw [hpt_m2, ← hpre]; rfl
        exact mfderiv_log_congr A hw0.symm hpt_eq HEq.rfl
      · have hm2_in : m₂.stage.map.outward true z ∈ A.image (z 0 : FloerTime) := by
          rw [hpt_m2, ← hw0]; exact htu.2.1
        rw [mfderiv_log_tubeTransport A (z 0 : FloerTime) _ hm2_in _]
        exact mfderiv_log_congr A hw0.symm rfl HEq.rfl
  have hS₂_tail_true_bd : floerTailNorm (k - 1) δ c₂.cut
      (m₂.stage.includeData.1.raw.tubeExpr true (c₂.tube true) (split₂Dir1 d A L η)) ≤
      Real.exp (2 * δ) * Real.exp (δ * L) * (Cm₂ * neckFormNorm d A η) := by
    rw [hc₂_tube]
    exact (floerTailNorm_le_of_neck_shift hδ_pos (by linarith) hg₂_sob hg₂_supp
      hS₂_tail_true_mem hS₂_tail_true_eq).trans
      (mul_le_mul_of_nonneg_left hg₂_bd (by positivity))
  have hS₂_bd : ‖ts.S₂ y‖ ≤ K₂ * Cm₂ * Real.exp (2 * δ) * Real.exp (δ * L) * neckFormNorm d A η := by
    have halong : c₂.alongNorm (k - 1) δ (split₂Dir1 d A L η) =
        floerTailNorm (k - 1) δ c₂.cut
          (m₂.stage.includeData.1.raw.tubeExpr true (c₂.tube true) (split₂Dir1 d A L η)) := by
      unfold FloerNormChoice.alongNorm
      rw [hS₂_patches, zero_add, Fintype.sum_bool, hS₂_tail_false, add_zero]
    calc
      ‖ts.S₂ y‖ ≤ K₂ * c₂.alongNorm (k - 1) δ (split₂Dir1 d A L η) := hS₂_norm
      _ = K₂ * floerTailNorm (k - 1) δ c₂.cut
            (m₂.stage.includeData.1.raw.tubeExpr true (c₂.tube true) (split₂Dir1 d A L η)) := by
          rw [halong]
      _ ≤ K₂ * (Real.exp (2 * δ) * Real.exp (δ * L) * (Cm₂ * neckFormNorm d A η)) :=
          mul_le_mul_of_nonneg_left hS₂_tail_true_bd hK₂_pos.le
      _ = K₂ * Cm₂ * Real.exp (2 * δ) * Real.exp (δ * L) * neckFormNorm d A η := by ring
  calc
    ‖ts.S₁ y‖ + ‖ts.S₂ y‖
        ≤ K₁ * Cm₁ * Real.exp (2 * δ) * Real.exp (δ * L) * neckFormNorm d A η +
            K₂ * Cm₂ * Real.exp (2 * δ) * Real.exp (δ * L) * neckFormNorm d A η :=
          add_le_add hS₁_bd hS₂_bd
    _ = C * Real.exp (δ * L) * neckFormNorm d A η := by simp only [C]; ring

end NeckSplitBound

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvTargetBound

end
