import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal.TailHelpers
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Geom.StageCont
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Models.Local
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.Smooth.Gluing
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp.General
import ImplicitAtlas.Specs.Full.EL.FloerGluingTubeIndepCtrlSplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerDerivative.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Basic

/-!
# Neck cutoff stages `neckShift1Stage`, `neckShift2Stage`, `neckDeformStage`

Constructs a general `FloerStage T q q k δ 0` from any periodic `A₁`-logarithm vector `v`
supported in `|y 1| ≤ 2`, proves the uniform neighborhood criterion `mkNeckStage_mem_nhds` into
`(FloerStage T q q k δ 0, FloerStage.standard T q q k δ 0)`, and instantiates it for:
1. `neckShift1Stage`: agrees with `m₁(·, · - L)` on `|s| ≤ 3 / 2`, converges to `sq` as `L → ∞`.
2. `neckShift2Stage`: agrees with `m₂(·, · + L)` on `|s| ≤ 3 / 2`, converges to `sq` as `L → ∞`.
3. `neckDeformStage`: agrees with `deformMap P L hL τ` on `|s| ≤ 3 / 2`, converges to `sq` as
   `L → ∞` uniformly in `τ ∈ unitInterval`, and is continuous in `τ` for fixed `L`.
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal

open Filter Topology Set MeasureTheory Metric
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Geom
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Neck
  (measurableSet_endPeriod')
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.Smooth
  (enorm_le_sum_cover comp_enorm_tendsto)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Models
  (isChartSobolev_of_compact_local)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp
  (compositionGeneralBound)
open scoped Manifold ContDiff ENNReal

/-! ### 1. Rectangular neck boxes, translations, reflections, and tail-to-box Sobolev bounds -/

section NeckBoxHelpers

/-- Open rectangular box `{y | a < y 0 ∧ y 0 < b ∧ |y 1| < c}` in `PlaneCoord`. -/
def rectBox (a b c : ℝ) : Set PlaneCoord :=
  {y : PlaneCoord | a < y 0 ∧ y 0 < b ∧ |y 1| < c}

/-- Standard neck box `(-1, 2) × (-3, 3)` covering `[0, 1] × [-2, 2]` with margin `1`. -/
def neckBox : Set PlaneCoord := rectBox (-1) 2 3

/-- Enlarged neck box `(-2, 3) × (-7/2, 7/2)` relatively containing `neckBox`. -/
def neckBoxBig : Set PlaneCoord := rectBox (-2) 3 (7 / 2)

theorem isOpen_rectBox (a b c : ℝ) : IsOpen (rectBox a b c) :=
  (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).inter
    ((isOpen_lt (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous continuous_const).inter
      (isOpen_lt (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.abs continuous_const))

theorem isOpen_neckBox : IsOpen neckBox := isOpen_rectBox _ _ _

theorem isOpen_neckBoxBig : IsOpen neckBoxBig := isOpen_rectBox _ _ _

theorem isCompact_closure_rectBox (a b c : ℝ) : IsCompact (closure (rectBox a b c)) := by
  let R : ℝ := max (max |a| |b|) |c| + 1
  have hsub : rectBox a b c ⊆ Metric.closedBall (0 : PlaneCoord) (2 * R) := by
    intro y ⟨ha, hb, hc⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have h0 : |y 0| ≤ R := by
      rw [abs_le]
      have ha' : -|a| ≤ a := neg_abs_le a
      have hb' : b ≤ |b| := le_abs_self b
      have hma : |a| ≤ max |a| |b| := le_max_left _ _
      have hmb : |b| ≤ max |a| |b| := le_max_right _ _
      have hm : max |a| |b| ≤ R := by dsimp [R]; linarith [le_max_left (max |a| |b|) |c|]
      exact ⟨by linarith, by linarith⟩
    have h1 : |y 1| ≤ R := by
      have hc' : c ≤ |c| := le_abs_self c
      have hm : |c| ≤ R := by dsimp [R]; linarith [le_max_right (max |a| |b|) |c|]
      linarith
    have hR : 0 ≤ R := by dsimp [R]; positivity
    have hsq : ‖y‖ ^ 2 ≤ (2 * R) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Fin.sum_univ_two]
      have s0 : ‖y 0‖ ^ 2 ≤ R ^ 2 := by rw [Real.norm_eq_abs]; nlinarith [abs_nonneg (y 0)]
      have s1 : ‖y 1‖ ^ 2 ≤ R ^ 2 := by rw [Real.norm_eq_abs]; nlinarith [abs_nonneg (y 1)]
      nlinarith
    exact le_of_sq_le_sq hsq (by positivity)
  exact (isCompact_closedBall (0 : PlaneCoord) (2 * R)).of_isClosed_subset isClosed_closure
    (closure_minimal hsub (isClosed_le (continuous_id.dist continuous_const) continuous_const))

theorem isCompact_closure_neckBox : IsCompact (closure neckBox) := isCompact_closure_rectBox _ _ _

theorem isCompact_closure_neckBoxBig : IsCompact (closure neckBoxBig) := isCompact_closure_rectBox _ _ _

theorem neckBox_relCompact_neckBoxBig : IsChartRelCompact neckBox neckBoxBig := by
  refine ⟨isCompact_closure_neckBox, fun y hy => ?_⟩
  have hcl : closure neckBox ⊆ {z : PlaneCoord | -1 ≤ z 0 ∧ z 0 ≤ 2 ∧ |z 1| ≤ 3} := by
    refine closure_minimal (fun z hz => ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩) ?_
    exact (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).inter
      ((isClosed_le (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous continuous_const).inter
        (isClosed_le (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.abs continuous_const))
  obtain ⟨h1, h2, h3⟩ := hcl hy
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Translation invariance of `chartWeakDeriv` by any vector `v₀ : PlaneCoord`. -/
private theorem chartWeakDeriv_translate {U : Set PlaneCoord} (hU : IsOpen U) (v₀ d : PlaneCoord)
    {f g : PlaneCoord → ℝ} (hfg : chartWeakDeriv U d f g) :
    chartWeakDeriv ((fun y => y + v₀) ⁻¹' U) d (fun y => f (y + v₀)) (fun y => g (y + v₀)) := by
  have hloc : ∀ {h : PlaneCoord → ℝ}, LocallyIntegrableOn h U volume →
      LocallyIntegrableOn (fun y => h (y + v₀)) ((fun y => y + v₀) ⁻¹' U) volume := by
    intro h hh x hx
    obtain ⟨s, hs, hint⟩ := hh (x + v₀) hx
    rw [nhdsWithin_eq_nhds.2 (hU.mem_nhds hx)] at hs
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hs
    refine ⟨Metric.ball x r, nhdsWithin_le_nhds (Metric.ball_mem_nhds x hr), ?_⟩
    have hmp : MeasurePreserving (fun y : PlaneCoord => y + v₀) volume volume :=
      measurePreserving_add_right volume v₀
    have hsub : (fun y => y + v₀) '' Metric.ball x r ⊆ s := by
      rintro _ ⟨y, hy, rfl⟩
      refine hball ?_
      simpa [Metric.mem_ball, dist_eq_norm, add_sub_add_right_eq_sub] using hy
    have h1 : IntegrableOn h ((fun y => y + v₀) '' Metric.ball x r) volume := hint.mono_set hsub
    have heq : (fun y => y + v₀) ⁻¹' ((fun y => y + v₀) '' Metric.ball x r) = Metric.ball x r :=
      Set.preimage_image_eq _ (add_left_injective v₀)
    have h2 := (hmp.integrableOn_comp_preimage (Homeomorph.addRight v₀).measurableEmbedding
      (s := (fun y => y + v₀) '' Metric.ball x r)).2 h1
    rwa [heq] at h2
  refine ⟨hloc hfg.1, hloc hfg.2.1, fun φ hφ => ?_⟩
  let ψ : PlaneCoord → ℝ := fun z => φ (z - v₀)
  have hψ_sm : ∀ m : ℕ, ContDiff ℝ m ψ := fun m =>
    (hφ.1 m).comp (contDiff_id.sub contDiff_const)
  have hψ_supp : tsupport ψ = (fun y => y + v₀) '' tsupport φ := by
    have h1 : Function.support ψ = (fun y => y + v₀) '' Function.support φ := by
      ext z
      simp only [Function.mem_support, Set.mem_image, ψ]
      constructor
      · intro hz; exact ⟨z - v₀, hz, sub_add_cancel z v₀⟩
      · rintro ⟨y, hy, rfl⟩; simpa only [add_sub_cancel_right] using hy
    change closure (Function.support ψ) = (Homeomorph.addRight v₀) '' closure (Function.support φ)
    rw [(Homeomorph.addRight v₀).image_closure]
    exact congrArg closure h1
  have hψ_test : IsChartTestFunction U ψ := by
    refine ⟨hψ_sm, ?_, ?_⟩
    · change IsCompact (tsupport ψ); rw [hψ_supp]; exact hφ.2.1.image (continuous_id.add continuous_const)
    · rw [hψ_supp]
      rintro _ ⟨y, hy, rfl⟩
      exact hφ.2.2 hy
  have hfderiv : ∀ y, fderiv ℝ φ y d = fderiv ℝ ψ (y + v₀) d := fun y => by
    have h1 : HasFDerivAt ψ ((fderiv ℝ φ y).comp (ContinuousLinearMap.id ℝ PlaneCoord)) (y + v₀) := by
      have hφ' : HasFDerivAt φ (fderiv ℝ φ y) (y + v₀ - v₀) := by
        rw [add_sub_cancel_right]
        exact ((hφ.1 1).differentiable (by norm_num) y).hasFDerivAt
      have hsub' : HasFDerivAt (fun z : PlaneCoord => z - v₀) (ContinuousLinearMap.id ℝ PlaneCoord) (y + v₀) :=
        (hasFDerivAt_id (y + v₀)).sub_const v₀
      exact hφ'.comp (y + v₀) hsub'
    rw [h1.fderiv]; rfl
  have hmp : MeasurePreserving (fun y : PlaneCoord => y + v₀) volume volume :=
    measurePreserving_add_right volume v₀
  have hL : (∫ y in (fun y => y + v₀) ⁻¹' U, f (y + v₀) * fderiv ℝ φ y d) =
      ∫ z in U, f z * fderiv ℝ ψ z d := by
    have h1 : (∫ y in (fun y => y + v₀) ⁻¹' U, f (y + v₀) * fderiv ℝ φ y d) =
        ∫ y in (fun y => y + v₀) ⁻¹' U, f (y + v₀) * fderiv ℝ ψ (y + v₀) d :=
      setIntegral_congr_fun (hU.preimage (continuous_id.add continuous_const)).measurableSet
        fun y _ => by rw [hfderiv y]
    rw [h1]
    exact hmp.setIntegral_preimage_emb (Homeomorph.addRight v₀).measurableEmbedding
      (fun z => f z * fderiv ℝ ψ z d) U
  have hR : (∫ y in (fun y => y + v₀) ⁻¹' U, g (y + v₀) * φ y) = ∫ z in U, g z * ψ z := by
    have h1 : (∫ y in (fun y => y + v₀) ⁻¹' U, g (y + v₀) * φ y) =
        ∫ y in (fun y => y + v₀) ⁻¹' U, g (y + v₀) * ψ (y + v₀) :=
      setIntegral_congr_fun (hU.preimage (continuous_id.add continuous_const)).measurableSet
        fun y _ => by simp only [ψ, add_sub_cancel_right]
    rw [h1]
    exact hmp.setIntegral_preimage_emb (Homeomorph.addRight v₀).measurableEmbedding
      (fun z => g z * ψ z) U
  rw [hL, hR]
  exact hfg.2.2 ψ hψ_test

private theorem word_translate {U : Set PlaneCoord} (hU : IsOpen U) (v₀ : PlaneCoord) :
    ∀ (w : List PlaneCoord) {f g : PlaneCoord → ℝ},
      chartWeakDerivWord U w f g →
      chartWeakDerivWord ((fun y => y + v₀) ⁻¹' U) w (fun y => f (y + v₀)) (fun y => g (y + v₀))
  | [], f, g, h => by
    have hmp : MeasurePreserving (fun y : PlaneCoord => y + v₀) volume volume :=
      measurePreserving_add_right volume v₀
    change f =ᵐ[volume.restrict U] g at h
    have h1 : ∀ᵐ z ∂volume, z ∈ U → f z = g z := (ae_restrict_iff' hU.measurableSet).1 h
    have h2 : ∀ᵐ y ∂volume, y + v₀ ∈ U → f (y + v₀) = g (y + v₀) := hmp.quasiMeasurePreserving.ae h1
    change (fun y => f (y + v₀)) =ᵐ[volume.restrict ((fun y => y + v₀) ⁻¹' U)] (fun y => g (y + v₀))
    exact (ae_restrict_iff' (hU.preimage (continuous_id.add continuous_const)).measurableSet).2 h2
  | d :: w, _, _, ⟨m, hw, hd⟩ =>
    ⟨fun y => m (y + v₀), word_translate hU v₀ w hw, chartWeakDeriv_translate hU v₀ d hd⟩

/-- Translation preserves `IsChartSobolev` and does not increase `chartSobolevENorm`. -/
theorem chartSobolev_translate {U : Set PlaneCoord} (hU : IsOpen U) (v₀ : PlaneCoord) {k : ℕ}
    {f : PlaneCoord → ℝ} (hf : IsChartSobolev U k 2 f) :
    IsChartSobolev ((fun y => y + v₀) ⁻¹' U) k 2 (fun y => f (y + v₀)) ∧
    chartSobolevENorm ((fun y => y + v₀) ⁻¹' U) k 2 (fun y => f (y + v₀)) ≤
      chartSobolevENorm U k 2 f := by
  have hmp : MeasurePreserving (fun y : PlaneCoord => y + v₀) volume volume :=
    measurePreserving_add_right volume v₀
  have hjet_trans : ∀ {G : ℕ × ℕ → PlaneCoord → ℝ},
      HasChartWeakJet U k 2 f G →
      HasChartWeakJet ((fun y => y + v₀) ⁻¹' U) k 2 (fun y => f (y + v₀)) (fun ab y => G ab (y + v₀)) ∧
      chartJetNormPow ((fun y => y + v₀) ⁻¹' U) k 2 (fun ab y => G ab (y + v₀)) =
        chartJetNormPow U k 2 G := by
    intro G hG
    refine ⟨fun ab hab => ⟨word_translate hU v₀ _ (hG ab hab).1, ?_⟩, ?_⟩
    · have hmeas : AEStronglyMeasurable (fun y => G ab (y + v₀))
          (volume.restrict ((fun y => y + v₀) ⁻¹' U)) :=
        (hG ab hab).2.1.comp_quasiMeasurePreserving
          (hmp.restrict_preimage_emb (Homeomorph.addRight v₀).measurableEmbedding U).quasiMeasurePreserving
      refine ⟨hmeas, ?_⟩
      have hsn : eLpNorm (fun y => G ab (y + v₀)) 2 (volume.restrict ((fun y => y + v₀) ⁻¹' U)) =
          eLpNorm (G ab) 2 (volume.restrict U) :=
        eLpNorm_comp_measurePreserving (hG ab hab).2.1
          (hmp.restrict_preimage_emb (Homeomorph.addRight v₀).measurableEmbedding U)
      rw [hsn]; exact (hG ab hab).2.2
    · rw [Tube.jetPow_eq, Tube.jetPow_eq]
      refine Finset.sum_congr rfl fun ab _ => ?_
      exact hmp.setLIntegral_comp_preimage_emb (Homeomorph.addRight v₀).measurableEmbedding
        (fun z => ENNReal.ofReal ((G ab z) ^ 2)) U
  refine ⟨?_, ?_⟩
  · obtain ⟨G, hG⟩ := hf
    exact ⟨fun ab y => G ab (y + v₀), (hjet_trans hG).1⟩
  · unfold chartSobolevENorm
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    unfold chartSobolevNormPow
    refine le_iInf₂ fun G hG => ?_
    obtain ⟨hG', heq⟩ := hjet_trans hG
    rw [← heq]
    exact iInf₂_le (fun ab y => G ab (y + v₀)) hG'

/-- Reflection `y ↦ !₂[y 0, L - y 1]` on `PlaneCoord`. -/
def reflectAxis (L : ℝ) (y : PlaneCoord) : PlaneCoord :=
  !₂[y 0, L - y 1]

theorem reflectAxis_continuous (L : ℝ) : Continuous (reflectAxis L) := by
  have h0 : Continuous (fun y : PlaneCoord => y 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
  have h1 : Continuous (fun y : PlaneCoord => L - y 1) :=
    continuous_const.sub (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
  rw [continuous_iff_continuousAt]
  intro y
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.continuousAt.comp
    (continuousAt_pi.2 fun i => by fin_cases i; exact h0.continuousAt; exact h1.continuousAt)

private def reflectAxisHomeo (L : ℝ) : PlaneCoord ≃ₜ PlaneCoord where
  toFun := reflectAxis L
  invFun := reflectAxis L
  left_inv y := by ext i; fin_cases i <;> simp [reflectAxis]
  right_inv y := by ext i; fin_cases i <;> simp [reflectAxis]
  continuous_toFun := reflectAxis_continuous L
  continuous_invFun := reflectAxis_continuous L

private theorem reflectAxis_measurePreserving (L : ℝ) :
    MeasurePreserving (reflectAxis L) volume volume := by
  have hR_eq : reflectAxis L = (fun y => y + L • planeDir 1) ∘ Tube.refl1 := by
    ext y i; fin_cases i <;> simp [reflectAxis, Tube.refl1, planeDir, sub_eq_add_neg, add_comm]
  rw [hR_eq]
  exact (measurePreserving_add_right volume (L • planeDir 1)).comp Tube.refl1.measurePreserving

private theorem chartWeakDeriv_reflectAxis {U : Set PlaneCoord} (hU : IsOpen U) (L : ℝ) (i : Fin 2)
    {f g : PlaneCoord → ℝ} (hfg : chartWeakDeriv U (planeDir i) f g) :
    chartWeakDeriv (reflectAxis L ⁻¹' U) (planeDir i)
      (fun y => f (reflectAxis L y))
      (fun y => (if i = 0 then (1 : ℝ) else -1) * g (reflectAxis L y)) := by
  have hmp := reflectAxis_measurePreserving L
  have hemb := (reflectAxisHomeo L).measurableEmbedding
  have hloc : ∀ {h : PlaneCoord → ℝ}, LocallyIntegrableOn h U volume →
      LocallyIntegrableOn (fun y => h (reflectAxis L y)) (reflectAxis L ⁻¹' U) volume := by
    intro h hh x hx
    obtain ⟨s, hs, hint⟩ := hh (reflectAxis L x) hx
    rw [nhdsWithin_eq_nhds.2 (hU.mem_nhds hx)] at hs
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hs
    refine ⟨Metric.ball x r, nhdsWithin_le_nhds (Metric.ball_mem_nhds x hr), ?_⟩
    have hsub : reflectAxis L '' Metric.ball x r ⊆ s := by
      rintro _ ⟨y, hy, rfl⟩
      refine hball ?_
      rw [Metric.mem_ball] at hy ⊢
      have hd : dist (reflectAxis L y) (reflectAxis L x) = dist y x := by
        rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
          Fin.sum_univ_two, Fin.sum_univ_two]
        congr 1
        have h0 : (reflectAxis L y - reflectAxis L x) 0 = (y - x) 0 := by simp [reflectAxis]
        have h1 : (reflectAxis L y - reflectAxis L x) 1 = -((y - x) 1) := by
          change (L - y 1) - (L - x 1) = -(y 1 - x 1); ring
        rw [h0, h1, norm_neg]
      rwa [hd]
    have h1 : IntegrableOn h (reflectAxis L '' Metric.ball x r) volume := hint.mono_set hsub
    have heq : reflectAxis L ⁻¹' (reflectAxis L '' Metric.ball x r) = Metric.ball x r :=
      Set.preimage_image_eq _ (reflectAxisHomeo L).injective
    have h2 := (hmp.integrableOn_comp_preimage hemb (s := reflectAxis L '' Metric.ball x r)).2 h1
    rwa [heq] at h2
  refine ⟨hloc hfg.1, fun x hx => let ⟨t, ht, hi⟩ := hloc hfg.2.1 x hx; ⟨t, ht, hi.const_mul _⟩, fun φ hφ => ?_⟩
  let ψ : PlaneCoord → ℝ := fun z => φ (reflectAxis L z)
  have hR_cd : ContDiff ℝ ∞ (reflectAxis L) := by
    have h1 : ContDiff ℝ ∞ (fun y : PlaneCoord => (![y 0, L - y 1] : Fin 2 → ℝ)) :=
      contDiff_pi.2 fun j => by
        fin_cases j
        · exact (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff
        · exact contDiff_const.sub (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp h1
  have hψ_sm : ∀ m : ℕ, ContDiff ℝ m ψ := fun m =>
    (hφ.1 m).comp (hR_cd.of_le (by exact_mod_cast le_top))
  have hinv_R : ∀ x : PlaneCoord, reflectAxis L (reflectAxis L x) = x := (reflectAxisHomeo L).left_inv
  have hψ_supp : tsupport ψ = reflectAxis L '' tsupport φ := by
    have h1 : Function.support ψ = reflectAxis L '' Function.support φ := by
      ext z
      simp only [Function.mem_support, Set.mem_image, ψ]
      constructor
      · intro hz; exact ⟨reflectAxis L z, hz, hinv_R z⟩
      · rintro ⟨y, hy, rfl⟩; simpa only [hinv_R] using hy
    change closure (Function.support ψ) = (reflectAxisHomeo L) '' closure (Function.support φ)
    rw [(reflectAxisHomeo L).image_closure]
    exact congrArg closure h1
  have hψ_test : IsChartTestFunction U ψ := by
    refine ⟨hψ_sm, ?_, ?_⟩
    · change IsCompact (tsupport ψ); rw [hψ_supp]; exact hφ.2.1.image (reflectAxis_continuous L)
    · rw [hψ_supp]; rintro _ ⟨y, hy, rfl⟩; exact hφ.2.2 hy
  have hfderiv : ∀ y, fderiv ℝ φ y (planeDir i) =
      (if i = 0 then (1 : ℝ) else -1) * fderiv ℝ ψ (reflectAxis L y) (planeDir i) := by
    intro y
    let S : PlaneCoord →L[ℝ] PlaneCoord :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
        ((ContinuousLinearMap.pi fun j : Fin 2 =>
          if j = 0 then (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ)
          else -(EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ)))
    have hS_app : ∀ v : PlaneCoord, S v = !₂[v 0, -v 1] := fun v => by
      ext j; fin_cases j <;> simp [S, EuclideanSpace.equiv]
    have hR_fd : HasFDerivAt (reflectAxis L) S (reflectAxis L y) := by
      have haff : reflectAxis L = fun z => S z + L • planeDir 1 := by
        ext z j; fin_cases j <;> simp [reflectAxis, hS_app, planeDir, sub_eq_add_neg, add_comm]
      rw [haff]
      exact (S.hasFDerivAt).add_const (L • planeDir 1)
    have hφ' : HasFDerivAt φ (fderiv ℝ φ y) (reflectAxis L (reflectAxis L y)) := by
      rw [hinv_R]
      exact ((hφ.1 1).differentiable (by norm_num) y).hasFDerivAt
    have hcomp : HasFDerivAt ψ ((fderiv ℝ φ y).comp S) (reflectAxis L y) :=
      hφ'.comp (reflectAxis L y) hR_fd
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
    fin_cases i
    · have hS0 : S (planeDir 0) = planeDir 0 := by ext j; fin_cases j <;> simp [hS_app, planeDir]
      simp [hS0]
    · have hS1 : S (planeDir 1) = -planeDir 1 := by ext j; fin_cases j <;> simp [hS_app, planeDir]
      simp [hS1]
  have hL : (∫ y in reflectAxis L ⁻¹' U, f (reflectAxis L y) * fderiv ℝ φ y (planeDir i)) =
      (if i = 0 then (1 : ℝ) else -1) * ∫ z in U, f z * fderiv ℝ ψ z (planeDir i) := by
    have h1 : (∫ y in reflectAxis L ⁻¹' U, f (reflectAxis L y) * fderiv ℝ φ y (planeDir i)) =
        ∫ y in reflectAxis L ⁻¹' U,
          (if i = 0 then (1 : ℝ) else -1) * (f (reflectAxis L y) * fderiv ℝ ψ (reflectAxis L y) (planeDir i)) :=
      setIntegral_congr_fun (hU.preimage (reflectAxis_continuous L)).measurableSet
        fun y _ => by rw [hfderiv y]; ring
    rw [h1, integral_mul_left]
    congr 1
    exact hmp.setIntegral_preimage_emb hemb (fun z => f z * fderiv ℝ ψ z (planeDir i)) U
  have hR : (∫ y in reflectAxis L ⁻¹' U, ((if i = 0 then (1 : ℝ) else -1) * g (reflectAxis L y)) * φ y) =
      (if i = 0 then (1 : ℝ) else -1) * ∫ z in U, g z * ψ z := by
    have h1 : (∫ y in reflectAxis L ⁻¹' U, ((if i = 0 then (1 : ℝ) else -1) * g (reflectAxis L y)) * φ y) =
        ∫ y in reflectAxis L ⁻¹' U,
          (if i = 0 then (1 : ℝ) else -1) * (g (reflectAxis L y) * ψ (reflectAxis L y)) :=
      setIntegral_congr_fun (hU.preimage (reflectAxis_continuous L)).measurableSet
        fun y _ => by dsimp only [ψ]; rw [hinv_R y]; ring
    rw [h1, integral_mul_left]
    congr 1
    exact hmp.setIntegral_preimage_emb hemb (fun z => g z * ψ z) U
  rw [hL, hR, hfg.2.2 ψ hψ_test]
  by_cases h0 : i = 0 <;> simp only [h0, ↓reduceIte, one_mul, neg_one_mul, neg_neg]

theorem chartWeakDeriv_const_mul_left {U : Set PlaneCoord} {v : PlaneCoord} (c : ℝ)
    {f g : PlaneCoord → ℝ} (hfg : chartWeakDeriv U v f g) :
    chartWeakDeriv U v (fun y => c * f y) (fun y => c * g y) := by
  refine ⟨fun x hx => let ⟨t, ht, hi⟩ := hfg.1 x hx; ⟨t, ht, hi.const_mul c⟩,
    fun x hx => let ⟨t, ht, hi⟩ := hfg.2.1 x hx; ⟨t, ht, hi.const_mul c⟩, fun φ hφ => ?_⟩
  have h1 : (∫ y in U, (c * f y) * fderiv ℝ φ y v) = c * ∫ y in U, f y * fderiv ℝ φ y v := by
    rw [← integral_mul_left]; exact integral_congr_ae (Filter.Eventually.of_forall fun y => by ring)
  have h2 : (∫ y in U, (c * g y) * φ y) = c * ∫ y in U, g y * φ y := by
    rw [← integral_mul_left]; exact integral_congr_ae (Filter.Eventually.of_forall fun y => by ring)
  rw [h1, h2, hfg.2.2 φ hφ]; ring

private def reflectWordSign : List (Fin 2) → ℝ
  | [] => 1
  | i :: w => (if i = 0 then (1 : ℝ) else -1) * reflectWordSign w

private theorem reflectWordSign_sq : ∀ w : List (Fin 2), (reflectWordSign w) ^ 2 = 1
  | [] => by simp [reflectWordSign]
  | i :: w => by
    simp only [reflectWordSign, mul_pow, reflectWordSign_sq w, mul_one]
    fin_cases i <;> norm_num

private theorem word_reflectAxis_list {U : Set PlaneCoord} (hU : IsOpen U) (L : ℝ) :
    ∀ (w : List (Fin 2)) {f g : PlaneCoord → ℝ},
      chartWeakDerivWord U (w.map planeDir) f g →
      chartWeakDerivWord (reflectAxis L ⁻¹' U) (w.map planeDir)
        (fun y => f (reflectAxis L y))
        (fun y => reflectWordSign w * g (reflectAxis L y))
  | [], f, g, h => by
    have hmp := reflectAxis_measurePreserving L
    change f =ᵐ[volume.restrict U] g at h
    have h1 : ∀ᵐ z ∂volume, z ∈ U → f z = g z := (ae_restrict_iff' hU.measurableSet).1 h
    have h2 := hmp.quasiMeasurePreserving.ae h1
    change (fun y => f (reflectAxis L y)) =ᵐ[volume.restrict (reflectAxis L ⁻¹' U)]
      (fun y => reflectWordSign [] * g (reflectAxis L y))
    exact (ae_restrict_iff' (hU.preimage (reflectAxis_continuous L)).measurableSet).2 (by
      filter_upwards [h2] with y hy hmem
      simp only [reflectWordSign, one_mul]
      exact hy hmem)
  | i :: w, f, g, ⟨m, hw, hd⟩ => by
    refine ⟨fun y => reflectWordSign w * m (reflectAxis L y),
      word_reflectAxis_list hU L w hw, ?_⟩
    have h1 := chartWeakDeriv_const_mul_left (reflectWordSign w) (chartWeakDeriv_reflectAxis hU L i hd)
    have heq : (fun y => reflectWordSign (i :: w) * g (reflectAxis L y)) =
        fun y => reflectWordSign w * ((if i = 0 then (1 : ℝ) else -1) * g (reflectAxis L y)) := by
      ext y; simp only [reflectWordSign]; ring
    rw [heq]
    exact h1

private theorem chartDirectionWord_eq_map (ab : ℕ × ℕ) :
    chartDirectionWord ab = (List.replicate ab.1 (0 : Fin 2) ++ List.replicate ab.2 (1 : Fin 2)).map planeDir := by
  simp [chartDirectionWord, List.map_append, List.map_replicate]

/-- Periodic-strip integral bound: integrating a `1`-periodic nonnegative function on
`rectBox (-m) (m + 1) c` shifted/reflected into `z 1 > L - c` is at most `(2 * m + 1)` times
the weighted `endPeriod (L - c)` integral (when `0 < δ` and `0 ≤ L - c`). -/
private theorem lintegral_periodic_strips_le {m : ℕ} {δ R : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R)
    {h : PlaneCoord → ℝ} (hper : ∀ y, h (y + planeDir 0) = h y) :
    (∫⁻ z in {z : PlaneCoord | -(m : ℝ) < z 0 ∧ z 0 < (m : ℝ) + 1 ∧ R < z 1},
      ENNReal.ofReal ((h z) ^ 2)) ≤
    ((2 * m + 1 : ℕ) : ℝ≥0∞) *
      ∫⁻ z in endPeriod R, ENNReal.ofReal ((h z) ^ 2 * Real.exp (2 * δ * z 1)) := by
  have hper_nat : ∀ (r : ℕ) (y : PlaneCoord), h (y + (r : ℝ) • planeDir 0) = h y := fun r => by
    induction r with
    | zero => intro y; simp
    | succ r ih =>
      intro y
      have heq : y + ((r + 1 : ℕ) : ℝ) • planeDir 0 = (y + (r : ℝ) • planeDir 0) + planeDir 0 := by
        push_cast; rw [add_smul, one_smul, add_assoc]
      rw [heq, hper, ih]
  have hper_int : ∀ (r : ℤ) (y : PlaneCoord), h (y + (r : ℝ) • planeDir 0) = h y := fun r y => by
    rcases r with r | r
    · exact hper_nat r y
    · have h1 := hper_nat (r + 1) (y + ((Int.negSucc r : ℤ) : ℝ) • planeDir 0)
      have heq : y + ((Int.negSucc r : ℤ) : ℝ) • planeDir 0 + ((r + 1 : ℕ) : ℝ) • planeDir 0 = y := by
        have hzero : ((Int.negSucc r : ℤ) : ℝ) + ((r + 1 : ℕ) : ℝ) = 0 := by
          rw [Int.cast_negSucc]; push_cast; ring
        rw [add_assoc, ← add_smul, hzero, zero_smul, add_zero]
      rw [heq] at h1
      exact h1.symm
  let S : Finset ℤ := Finset.Icc (-(m : ℤ)) (m : ℤ)
  let strip (r : ℤ) : Set PlaneCoord := (fun z => z + (-(r : ℝ)) • planeDir 0) ⁻¹' endPeriod R
  have hcov : {z : PlaneCoord | -(m : ℝ) < z 0 ∧ z 0 < (m : ℝ) + 1 ∧ R < z 1} ⊆ ⋃ r ∈ S, strip r := by
    intro z ⟨h1, h2, h3⟩
    let r : ℤ := ⌊z 0⌋
    have hrS : r ∈ S := by
      rw [Finset.mem_Icc]
      refine ⟨?_, ?_⟩
      · exact Int.le_floor.2 (by exact_mod_cast h1.le)
      · have hlt : (r : ℝ) < (m : ℝ) + 1 := lt_of_le_of_lt (Int.floor_le (z 0)) h2
        have hltz : r < (m : ℤ) + 1 := by exact_mod_cast hlt
        omega
    refine Set.mem_iUnion₂.2 ⟨r, hrS, ?_⟩
    change 0 ≤ (z + (-(r : ℝ)) • planeDir 0) 0 ∧ (z + (-(r : ℝ)) • planeDir 0) 0 < 1 ∧
      R ≤ (z + (-(r : ℝ)) • planeDir 0) 1
    have hc0 : (z + (-(r : ℝ)) • planeDir 0) 0 = z 0 - (r : ℝ) := by simp [planeDir, sub_eq_add_neg]
    have hc1 : (z + (-(r : ℝ)) • planeDir 0) 1 = z 1 := by simp [planeDir]
    rw [hc0, hc1]
    exact ⟨sub_nonneg.2 (Int.floor_le (z 0)), by linarith [Int.lt_floor_add_one (z 0)], h3.le⟩
  have heach : ∀ r : ℤ,
      (∫⁻ z in strip r, ENNReal.ofReal ((h z) ^ 2)) ≤
      ∫⁻ z in endPeriod R, ENNReal.ofReal ((h z) ^ 2 * Real.exp (2 * δ * z 1)) := by
    intro r
    have hmp := measurePreserving_add_right volume ((-(r : ℝ)) • planeDir 0)
    have heq_f : ∀ z, h z = h (z + (-(r : ℝ)) • planeDir 0) := fun z => by
      have := hper_int (-r) z
      simpa only [Int.cast_neg] using this.symm
    have h1 : (∫⁻ z in strip r, ENNReal.ofReal ((h z) ^ 2)) =
        ∫⁻ z in endPeriod R, ENNReal.ofReal ((h z) ^ 2) := by
      have hcongr : (∫⁻ z in strip r, ENNReal.ofReal ((h z) ^ 2)) =
          ∫⁻ z in strip r, ENNReal.ofReal ((h (z + (-(r : ℝ)) • planeDir 0)) ^ 2) :=
        setLIntegral_congr_fun (measurableSet_endPeriod' R |>.preimage
          (continuous_id.add continuous_const).measurable) (Filter.Eventually.of_forall fun z _ => by rw [← heq_f z])
      rw [hcongr]
      exact hmp.setLIntegral_comp_preimage_emb (Homeomorph.addRight ((-(r : ℝ)) • planeDir 0)).measurableEmbedding
        (fun w => ENNReal.ofReal ((h w) ^ 2)) (endPeriod R)
    rw [h1]
    refine lintegral_mono_ae (ae_restrict_of_forall_mem (measurableSet_endPeriod' R) fun z hz => ?_)
    refine ENNReal.ofReal_le_ofReal ?_
    have hexp : 1 ≤ Real.exp (2 * δ * z 1) := Real.one_le_exp (by nlinarith [hz.2.2])
    nlinarith [sq_nonneg (h z)]
  have hbiU : ∀ T : Finset ℤ, (∫⁻ z in ⋃ r ∈ T, strip r, ENNReal.ofReal ((h z) ^ 2)) ≤
      ∑ r ∈ T, ∫⁻ z in strip r, ENNReal.ofReal ((h z) ^ 2) := fun T => by
    classical
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a T ha ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
      exact (lintegral_union_le _ _ _).trans (add_le_add_left ih _)
  calc (∫⁻ z in {z : PlaneCoord | -(m : ℝ) < z 0 ∧ z 0 < (m : ℝ) + 1 ∧ R < z 1}, ENNReal.ofReal ((h z) ^ 2))
      ≤ ∫⁻ z in ⋃ r ∈ S, strip r, ENNReal.ofReal ((h z) ^ 2) := lintegral_mono_set hcov
    _ ≤ ∑ r ∈ S, ∫⁻ z in strip r, ENNReal.ofReal ((h z) ^ 2) := hbiU S
    _ ≤ ∑ _r ∈ S, ∫⁻ z in endPeriod R, ENNReal.ofReal ((h z) ^ 2 * Real.exp (2 * δ * z 1)) :=
        Finset.sum_le_sum fun r _ => heach r
    _ = (S.card : ℝ≥0∞) * ∫⁻ z in endPeriod R, ENNReal.ofReal ((h z) ^ 2 * Real.exp (2 * δ * z 1)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = ((2 * m + 1 : ℕ) : ℝ≥0∞) * ∫⁻ z in endPeriod R, ENNReal.ofReal ((h z) ^ 2 * Real.exp (2 * δ * z 1)) := by
        congr 2
        dsimp only [S]
        rw [Int.card_Icc]
        have hcard : (m : ℤ) + 1 - -(m : ℤ) = ((2 * m + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [hcard, Int.toNat_natCast]

/-- Positive shift tail-to-box bound: on `rectBox (-m) (m + 1) c`, `y ↦ f !₂[y 0, y 1 + L]`
is controlled by `Real.sqrt (2 * m + 1) * floerTailNorm k δ (L - c) f`. -/
theorem chartSobolev_shift_le_floerTailNorm {n k m : ℕ} {δ N L c : ℝ}
    (hδ : 0 < δ) (hNL : N ≤ L - c) (hLc : 0 ≤ L - c)
    {f : PlaneCoord → Fin n → ℝ} (hf : IsFloerTail k δ N f) (i : Fin n) :
    IsChartSobolev (rectBox (-(m : ℝ)) ((m : ℝ) + 1) c) k 2 (fun y => f !₂[y 0, y 1 + L] i) ∧
    chartSobolevENorm (rectBox (-(m : ℝ)) ((m : ℝ) + 1) c) k 2 (fun y => f !₂[y 0, y 1 + L] i) ≤
      ENNReal.ofReal (Real.sqrt (2 * m + 1) * floerTailNorm k δ (L - c) f) := by
  let B := rectBox (-(m : ℝ)) ((m : ℝ) + 1) c
  let v₀ : PlaneCoord := L • planeDir 1
  have hv_eq : ∀ y : PlaneCoord, !₂[y 0, y 1 + L] = y + v₀ := fun y => by
    ext j; fin_cases j <;> simp [v₀, planeDir]
  have hB_sub : B ⊆ (fun y => y + v₀) ⁻¹' endStrip N := fun y hy => by
    change N < (y + v₀) 1
    have h1 : (y + v₀) 1 = y 1 + L := by simp [v₀, planeDir]
    rw [h1]; linarith [(abs_lt.1 hy.2.2).1]
  have hB_img : (fun y => y + v₀) '' B ⊆
      {z : PlaneCoord | -(m : ℝ) < z 0 ∧ z 0 < (m : ℝ) + 1 ∧ L - c < z 1} := by
    rintro _ ⟨y, hy, rfl⟩
    change -(m : ℝ) < (y + v₀) 0 ∧ (y + v₀) 0 < (m : ℝ) + 1 ∧ L - c < (y + v₀) 1
    have hc0 : (y + v₀) 0 = y 0 := by simp [v₀, planeDir]
    have hc1 : (y + v₀) 1 = y 1 + L := by simp [v₀, planeDir]
    rw [hc0, hc1]
    exact ⟨hy.1, hy.2.1, by linarith [(abs_lt.1 hy.2.2).1]⟩
  have hmp := measurePreserving_add_right volume v₀
  have hemb := (Homeomorph.addRight v₀).measurableEmbedding
  have hjet_le : ∀ {G : Fin n → ℕ × ℕ → PlaneCoord → ℝ}, FloerTailJet k N f G →
      floerTailJetPow k δ (L - c) G < ⊤ →
      HasChartWeakJet B k 2 (fun y => f !₂[y 0, y 1 + L] i) (fun ab y => G i ab (y + v₀)) ∧
      chartJetNormPow B k 2 (fun ab y => G i ab (y + v₀)) ≤
        ((2 * m + 1 : ℕ) : ℝ≥0∞) * floerTailJetPow k δ (L - c) G := by
    intro G hG hfin
    have hint_le : ∀ ab ∈ chartMultiIndices k,
        (∫⁻ y in B, ENNReal.ofReal ((G i ab (y + v₀)) ^ 2)) ≤
        ((2 * m + 1 : ℕ) : ℝ≥0∞) *
          ∫⁻ z in endPeriod (L - c), ENNReal.ofReal ((G i ab z) ^ 2 * Real.exp (2 * δ * z 1)) := by
      intro ab hab
      have h1 : (∫⁻ y in B, ENNReal.ofReal ((G i ab (y + v₀)) ^ 2)) =
          ∫⁻ z in (fun y => y + v₀) '' B, ENNReal.ofReal ((G i ab z) ^ 2) := by
        have hpre : (fun y => y + v₀) ⁻¹' ((fun y => y + v₀) '' B) = B :=
          Set.preimage_image_eq B (add_left_injective v₀)
        have h := hmp.setLIntegral_comp_preimage_emb hemb (fun z => ENNReal.ofReal ((G i ab z) ^ 2))
          ((fun y => y + v₀) '' B)
        rwa [hpre] at h
      rw [h1]
      exact (lintegral_mono_set hB_img).trans
        (lintegral_periodic_strips_le hδ hLc (hG i ab hab).2.1)
    have hpow_le : chartJetNormPow B k 2 (fun ab y => G i ab (y + v₀)) ≤
        ((2 * m + 1 : ℕ) : ℝ≥0∞) * floerTailJetPow k δ (L - c) G := by
      rw [Tube.jetPow_eq]
      calc (∑ ab ∈ chartMultiIndices k, ∫⁻ y in B, ENNReal.ofReal ((G i ab (y + v₀)) ^ 2))
          ≤ ∑ ab ∈ chartMultiIndices k, ((2 * m + 1 : ℕ) : ℝ≥0∞) *
              ∫⁻ z in endPeriod (L - c), ENNReal.ofReal ((G i ab z) ^ 2 * Real.exp (2 * δ * z 1)) :=
            Finset.sum_le_sum fun ab hab => hint_le ab hab
        _ = ((2 * m + 1 : ℕ) : ℝ≥0∞) * ∑ ab ∈ chartMultiIndices k,
              ∫⁻ z in endPeriod (L - c), ENNReal.ofReal ((G i ab z) ^ 2 * Real.exp (2 * δ * z 1)) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ ((2 * m + 1 : ℕ) : ℝ≥0∞) * floerTailJetPow k δ (L - c) G := by
            refine mul_le_mul_left' ?_ _
            exact Finset.single_le_sum
              (f := fun j : Fin n => ∑ ab ∈ chartMultiIndices k,
                ∫⁻ z in endPeriod (L - c), ENNReal.ofReal ((G j ab z) ^ 2 * Real.exp (2 * δ * z 1)))
              (fun _ _ => zero_le _) (Finset.mem_univ i)
    refine ⟨fun ab hab => ⟨?_, ?_⟩, hpow_le⟩
    · have htr := word_translate (isOpen_endStrip' N) v₀ _ (hG i ab hab).1
      have hres := ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap.word_restrict
        (isOpen_rectBox _ _ _) ((isOpen_endStrip' N).preimage (continuous_id.add continuous_const)) hB_sub _ _ _ htr
      have hae : (fun y => f !₂[y 0, y 1 + L] i) =ᵐ[volume.restrict B] (fun y => f (y + v₀) i) :=
        Filter.Eventually.of_forall fun y => by dsimp only; rw [hv_eq y]
      exact (chartWeakDerivWord_congr _ _ hae _).2 hres
    · have hmeas : AEStronglyMeasurable (fun y => G i ab (y + v₀)) (volume.restrict B) := by
        have hm1 : AEStronglyMeasurable (fun y => G i ab (y + v₀))
            (volume.restrict ((fun y => y + v₀) ⁻¹' endStrip N)) :=
          (hG i ab hab).2.2.comp_quasiMeasurePreserving
            (hmp.restrict_preimage_emb hemb (endStrip N)).quasiMeasurePreserving
        exact hm1.mono_measure (Measure.restrict_mono hB_sub le_rfl)
      refine ⟨hmeas, ?_⟩
      have hlt_top : (∫⁻ y in B, ENNReal.ofReal ((G i ab (y + v₀)) ^ 2)) < ⊤ := by
        have hle1 : (∫⁻ y in B, ENNReal.ofReal ((G i ab (y + v₀)) ^ 2)) ≤
            ((2 * m + 1 : ℕ) : ℝ≥0∞) * floerTailJetPow k δ (L - c) G := by
          refine (hint_le ab hab).trans (mul_le_mul_left' ?_ _)
          exact (Finset.single_le_sum
              (f := fun ab => ∫⁻ z in endPeriod (L - c), ENNReal.ofReal ((G i ab z) ^ 2 * Real.exp (2 * δ * z 1)))
              (fun _ _ => zero_le _) hab).trans
            (Finset.single_le_sum
              (f := fun j : Fin n => ∑ ab ∈ chartMultiIndices k,
                ∫⁻ z in endPeriod (L - c), ENNReal.ofReal ((G j ab z) ^ 2 * Real.exp (2 * δ * z 1)))
              (fun _ _ => zero_le _) (Finset.mem_univ i))
        exact lt_of_le_of_lt hle1 (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hfin)
      have heq_lp : eLpNorm (fun y => G i ab (y + v₀)) 2 (volume.restrict B) =
          (∫⁻ y in B, ENNReal.ofReal ((G i ab (y + v₀)) ^ 2)) ^ (1 / (2 : ℝ)) := by
        rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
        simp only [ENNReal.toReal_ofNat, one_div]
        congr 1
        refine lintegral_congr fun y => ?_
        rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
          Real.rpow_two, sq_abs]
      rw [heq_lp]
      exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hlt_top.ne
  have hfLc : IsFloerTail k δ (L - c) f := by
    obtain ⟨G, hG, hlt⟩ := hf
    have hsub_s : endStrip (L - c) ⊆ endStrip N := fun y hy => lt_of_le_of_lt hNL hy
    have hsub_p : endPeriod (L - c) ⊆ endPeriod N := fun y hy => ⟨hy.1, hy.2.1, hNL.trans hy.2.2⟩
    refine ⟨G, fun j ab hab => ⟨ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap.word_restrict
      (isOpen_endStrip' (L - c)) (isOpen_endStrip' N) hsub_s _ _ _ (hG j ab hab).1,
      (hG j ab hab).2.1, (hG j ab hab).2.2.mono_measure (Measure.restrict_mono hsub_s le_rfl)⟩, ?_⟩
    exact lt_of_le_of_lt (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => lintegral_mono_set hsub_p) hlt
  refine ⟨?_, ?_⟩
  · obtain ⟨G, hG, hlt⟩ := hf
    have hsub_p : endPeriod (L - c) ⊆ endPeriod N := fun y hy => ⟨hy.1, hy.2.1, hNL.trans hy.2.2⟩
    have hfin : floerTailJetPow k δ (L - c) G < ⊤ :=
      lt_of_le_of_lt (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => lintegral_mono_set hsub_p) hlt
    exact ⟨_, (hjet_le hG hfin).1⟩
  · -- Note: use `exists_jet_close_floerTailNorm` on `hfLc` (after extending jet to `endStrip (L - c)`!)
    -- Actually `B` maps directly into `endStrip (L - c)` since `|y 1| < c => y 1 + L > L - c`!
    have hB_sub_Lc : B ⊆ (fun y => y + v₀) ⁻¹' endStrip (L - c) := fun y hy => by
      change L - c < (y + v₀) 1
      have h1 : (y + v₀) 1 = y 1 + L := by simp [v₀, planeDir]
      rw [h1]; linarith [(abs_lt.1 hy.2.2).1]
    have hle_eps : ∀ ε : ℝ, 0 < ε →
        chartSobolevENorm B k 2 (fun y => f !₂[y 0, y 1 + L] i) ≤
          ENNReal.ofReal (Real.sqrt (2 * m + 1) * (floerTailNorm k δ (L - c) f + ε)) := by
      intro ε hε
      obtain ⟨G, hG, hpow⟩ := exists_jet_close_floerTailNorm hfLc hε
      have hfin : floerTailJetPow k δ (L - c) G < ⊤ := lt_of_le_of_lt hpow ENNReal.ofReal_lt_top
      -- Apply the exact same jet construction with `N := L - c`
      have hjet_Lc : HasChartWeakJet B k 2 (fun y => f !₂[y 0, y 1 + L] i) (fun ab y => G i ab (y + v₀)) ∧
          chartJetNormPow B k 2 (fun ab y => G i ab (y + v₀)) ≤
            ((2 * m + 1 : ℕ) : ℝ≥0∞) * floerTailJetPow k δ (L - c) G := by
        have hint_le : ∀ ab ∈ chartMultiIndices k,
            (∫⁻ y in B, ENNReal.ofReal ((G i ab (y + v₀)) ^ 2)) ≤
            ((2 * m + 1 : ℕ) : ℝ≥0∞) *
              ∫⁻ z in endPeriod (L - c), ENNReal.ofReal ((G i ab z) ^ 2 * Real.exp (2 * δ * z 1)) := by
          intro ab hab
          have h1 : (∫⁻ y in B, ENNReal.ofReal ((G i ab (y + v₀)) ^ 2)) =
              ∫⁻ z in (fun y => y + v₀) '' B, ENNReal.ofReal ((G i ab z) ^ 2) := by
            have hpre : (fun y => y + v₀) ⁻¹' ((fun y => y + v₀) '' B) = B :=
              Set.preimage_image_eq B (add_left_injective v₀)
            have h := hmp.setLIntegral_comp_preimage_emb hemb (fun z => ENNReal.ofReal ((G i ab z) ^ 2))
              ((fun y => y + v₀) '' B)
            rwa [hpre] at h
          rw [h1]
          exact (lintegral_mono_set hB_img).trans
            (lintegral_periodic_strips_le hδ hLc (hG i ab hab).2.1)
        have hpow_le : chartJetNormPow B k 2 (fun ab y => G i ab (y + v₀)) ≤
            ((2 * m + 1 : ℕ) : ℝ≥0∞) * floerTailJetPow k δ (L - c) G := by
          rw [Tube.jetPow_eq]
          calc (∑ ab ∈ chartMultiIndices k, ∫⁻ y in B, ENNReal.ofReal ((G i ab (y + v₀)) ^ 2))
              ≤ ∑ ab ∈ chartMultiIndices k, ((2 * m + 1 : ℕ) : ℝ≥0∞) *
                  ∫⁻ z in endPeriod (L - c), ENNReal.ofReal ((G i ab z) ^ 2 * Real.exp (2 * δ * z 1)) :=
                Finset.sum_le_sum fun ab hab => hint_le ab hab
            _ = ((2 * m + 1 : ℕ) : ℝ≥0∞) * ∑ ab ∈ chartMultiIndices k,
                  ∫⁻ z in endPeriod (L - c), ENNReal.ofReal ((G i ab z) ^ 2 * Real.exp (2 * δ * z 1)) :=
                (Finset.mul_sum _ _ _).symm
            _ ≤ ((2 * m + 1 : ℕ) : ℝ≥0∞) * floerTailJetPow k δ (L - c) G := by
                refine mul_le_mul_left' ?_ _
                exact Finset.single_le_sum
                  (f := fun j : Fin n => ∑ ab ∈ chartMultiIndices k,
                    ∫⁻ z in endPeriod (L - c), ENNReal.ofReal ((G j ab z) ^ 2 * Real.exp (2 * δ * z 1)))
                  (fun _ _ => zero_le _) (Finset.mem_univ i)
        refine ⟨fun ab hab => ⟨?_, ?_⟩, hpow_le⟩
        · have htr := word_translate (isOpen_endStrip' (L - c)) v₀ _ (hG i ab hab).1
          have hres := ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap.word_restrict
            (isOpen_rectBox _ _ _) ((isOpen_endStrip' (L - c)).preimage (continuous_id.add continuous_const))
            hB_sub_Lc _ _ _ htr
          have hae : (fun y => f !₂[y 0, y 1 + L] i) =ᵐ[volume.restrict B] (fun y => f (y + v₀) i) :=
            Filter.Eventually.of_forall fun y => by dsimp only; rw [hv_eq y]
          exact (chartWeakDerivWord_congr _ _ hae _).2 hres
        · have hmeas : AEStronglyMeasurable (fun y => G i ab (y + v₀)) (volume.restrict B) :=
            ((hG i ab hab).2.2.comp_quasiMeasurePreserving
              (hmp.restrict_preimage_emb hemb (endStrip (L - c))).quasiMeasurePreserving).mono_measure
              (Measure.restrict_mono hB_sub_Lc le_rfl)
          refine ⟨hmeas, ?_⟩
          have hlt_top : (∫⁻ y in B, ENNReal.ofReal ((G i ab (y + v₀)) ^ 2)) < ⊤ := by
            have hle1 : (∫⁻ y in B, ENNReal.ofReal ((G i ab (y + v₀)) ^ 2)) ≤
                ((2 * m + 1 : ℕ) : ℝ≥0∞) * floerTailJetPow k δ (L - c) G := by
              refine (hint_le ab hab).trans (mul_le_mul_left' ?_ _)
              exact (Finset.single_le_sum
                  (f := fun ab => ∫⁻ z in endPeriod (L - c), ENNReal.ofReal ((G i ab z) ^ 2 * Real.exp (2 * δ * z 1)))
                  (fun _ _ => zero_le _) hab).trans
                (Finset.single_le_sum
                  (f := fun j : Fin n => ∑ ab ∈ chartMultiIndices k,
                    ∫⁻ z in endPeriod (L - c), ENNReal.ofReal ((G j ab z) ^ 2 * Real.exp (2 * δ * z 1)))
                  (fun _ _ => zero_le _) (Finset.mem_univ i))
            exact lt_of_le_of_lt hle1 (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hfin)
          have heq_lp : eLpNorm (fun y => G i ab (y + v₀)) 2 (volume.restrict B) =
              (∫⁻ y in B, ENNReal.ofReal ((G i ab (y + v₀)) ^ 2)) ^ (1 / (2 : ℝ)) := by
            rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
            simp only [ENNReal.toReal_ofNat, one_div]
            congr 1; refine lintegral_congr fun y => ?_
            rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
              Real.rpow_two, sq_abs]
          rw [heq_lp]
          exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hlt_top.ne
      have hbd_pow : chartJetNormPow B k 2 (fun ab y => G i ab (y + v₀)) ≤
          ENNReal.ofReal ((Real.sqrt (2 * m + 1) * (floerTailNorm k δ (L - c) f + ε)) ^ 2) := by
        refine hjet_Lc.2.trans ((mul_le_mul_left' hpow _).trans_eq ?_)
        have hm0 : (0 : ℝ) ≤ (2 * m + 1 : ℕ) := by positivity
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hm0]
        congr 1
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        push_cast; ring
      have hnn : 0 ≤ Real.sqrt (2 * m + 1) * (floerTailNorm k δ (L - c) f + ε) :=
        mul_nonneg (Real.sqrt_nonneg _) (by linarith [floerTailNorm_nonneg (k := k) (δ := δ) (N := L - c) (f := f)])
      refine (Tube.enorm_le_jet hjet_Lc.1).trans ((ENNReal.rpow_le_rpow hbd_pow (by norm_num)).trans_eq ?_)
      rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), ← Real.rpow_two, ← Real.rpow_mul hnn]
      norm_num
    have hfin_en : chartSobolevENorm B k 2 (fun y => f !₂[y 0, y 1 + L] i) ≠ ⊤ := by
      have h1 := hle_eps 1 zero_lt_one
      exact (lt_of_le_of_lt h1 ENNReal.ofReal_lt_top).ne
    rw [← ENNReal.ofReal_toReal hfin_en]
    refine ENNReal.ofReal_le_ofReal ?_
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hpos : 0 < Real.sqrt (2 * m + 1) := Real.sqrt_pos.2 (by positivity)
    have h1 := hle_eps (ε / Real.sqrt (2 * m + 1)) (div_pos hε hpos)
    rw [← ENNReal.ofReal_toReal hfin_en] at h1
    have h2 := (ENNReal.ofReal_le_ofReal_iff (by
      exact mul_nonneg hpos.le (by linarith [floerTailNorm_nonneg (k := k) (δ := δ) (N := L - c) (f := f), div_pos hε hpos]))).1 h1
    calc (chartSobolevENorm B k 2 (fun y => f !₂[y 0, y 1 + L] i)).toReal
        ≤ Real.sqrt (2 * m + 1) * (floerTailNorm k δ (L - c) f + ε / Real.sqrt (2 * m + 1)) := h2
      _ = Real.sqrt (2 * m + 1) * floerTailNorm k δ (L - c) f + ε := by
          rw [mul_add, mul_div_cancel₀ _ hpos.ne']

/-- Reflected shift tail-to-box bound: on `rectBox (-m) (m + 1) c`, `y ↦ f !₂[y 0, L - y 1]`
is controlled by `Real.sqrt (2 * m + 1) * floerTailNorm k δ (L - c) f`. -/
theorem chartSobolev_reflect_le_floerTailNorm {n k m : ℕ} {δ N L c : ℝ}
    (hδ : 0 < δ) (hNL : N ≤ L - c) (hLc : 0 ≤ L - c)
    {f : PlaneCoord → Fin n → ℝ} (hf : IsFloerTail k δ N f) (i : Fin n) :
    IsChartSobolev (rectBox (-(m : ℝ)) ((m : ℝ) + 1) c) k 2 (fun y => f !₂[y 0, L - y 1] i) ∧
    chartSobolevENorm (rectBox (-(m : ℝ)) ((m : ℝ) + 1) c) k 2 (fun y => f !₂[y 0, L - y 1] i) ≤
      ENNReal.ofReal (Real.sqrt (2 * m + 1) * floerTailNorm k δ (L - c) f) := by
  let B := rectBox (-(m : ℝ)) ((m : ℝ) + 1) c
  have hB_sub_Lc : B ⊆ reflectAxis L ⁻¹' endStrip (L - c) := fun y hy => by
    change L - c < L - y 1
    linarith [(abs_lt.1 hy.2.2).2]
  have hB_img : reflectAxis L '' B ⊆
      {z : PlaneCoord | -(m : ℝ) < z 0 ∧ z 0 < (m : ℝ) + 1 ∧ L - c < z 1} := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨hy.1, hy.2.1, by change L - c < L - y 1; linarith [(abs_lt.1 hy.2.2).2]⟩
  have hmp := reflectAxis_measurePreserving L
  have hemb := (reflectAxisHomeo L).measurableEmbedding
  have hfLc : IsFloerTail k δ (L - c) f := by
    obtain ⟨G, hG, hlt⟩ := hf
    have hsub_s : endStrip (L - c) ⊆ endStrip N := fun y hy => lt_of_le_of_lt hNL hy
    have hsub_p : endPeriod (L - c) ⊆ endPeriod N := fun y hy => ⟨hy.1, hy.2.1, hNL.trans hy.2.2⟩
    refine ⟨G, fun j ab hab => ⟨ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap.word_restrict
      (isOpen_endStrip' (L - c)) (isOpen_endStrip' N) hsub_s _ _ _ (hG j ab hab).1,
      (hG j ab hab).2.1, (hG j ab hab).2.2.mono_measure (Measure.restrict_mono hsub_s le_rfl)⟩, ?_⟩
    exact lt_of_le_of_lt (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => lintegral_mono_set hsub_p) hlt
  have hjet_of : ∀ {G : Fin n → ℕ × ℕ → PlaneCoord → ℝ}, FloerTailJet k (L - c) f G →
      floerTailJetPow k δ (L - c) G < ⊤ →
      let G' : ℕ × ℕ → PlaneCoord → ℝ := fun ab y =>
        reflectWordSign (List.replicate ab.1 (0 : Fin 2) ++ List.replicate ab.2 (1 : Fin 2)) *
          G i ab (reflectAxis L y)
      HasChartWeakJet B k 2 (fun y => f !₂[y 0, L - y 1] i) G' ∧
      chartJetNormPow B k 2 G' ≤ ((2 * m + 1 : ℕ) : ℝ≥0∞) * floerTailJetPow k δ (L - c) G := by
    intro G hG hfin
    dsimp only
    let G' : ℕ × ℕ → PlaneCoord → ℝ := fun ab y =>
      reflectWordSign (List.replicate ab.1 (0 : Fin 2) ++ List.replicate ab.2 (1 : Fin 2)) *
        G i ab (reflectAxis L y)
    have hsq_eq : ∀ ab y, (G' ab y) ^ 2 = (G i ab (reflectAxis L y)) ^ 2 := fun ab y => by
      dsimp only [G']
      rw [mul_pow, reflectWordSign_sq, one_mul]
    have hint_le : ∀ ab ∈ chartMultiIndices k,
        (∫⁻ y in B, ENNReal.ofReal ((G' ab y) ^ 2)) ≤
        ((2 * m + 1 : ℕ) : ℝ≥0∞) *
          ∫⁻ z in endPeriod (L - c), ENNReal.ofReal ((G i ab z) ^ 2 * Real.exp (2 * δ * z 1)) := by
      intro ab hab
      have h0 : (∫⁻ y in B, ENNReal.ofReal ((G' ab y) ^ 2)) =
          ∫⁻ y in B, ENNReal.ofReal ((G i ab (reflectAxis L y)) ^ 2) :=
        lintegral_congr fun y => by rw [hsq_eq]
      rw [h0]
      have h1 : (∫⁻ y in B, ENNReal.ofReal ((G i ab (reflectAxis L y)) ^ 2)) =
          ∫⁻ z in reflectAxis L '' B, ENNReal.ofReal ((G i ab z) ^ 2) := by
        have hpre : reflectAxis L ⁻¹' (reflectAxis L '' B) = B :=
          Set.preimage_image_eq B (reflectAxisHomeo L).injective
        have h := hmp.setLIntegral_comp_preimage_emb hemb (fun z => ENNReal.ofReal ((G i ab z) ^ 2))
          (reflectAxis L '' B)
        rwa [hpre] at h
      rw [h1]
      exact (lintegral_mono_set hB_img).trans
        (lintegral_periodic_strips_le hδ hLc (hG i ab hab).2.1)
    have hpow_le : chartJetNormPow B k 2 G' ≤
        ((2 * m + 1 : ℕ) : ℝ≥0∞) * floerTailJetPow k δ (L - c) G := by
      rw [Tube.jetPow_eq]
      calc (∑ ab ∈ chartMultiIndices k, ∫⁻ y in B, ENNReal.ofReal ((G' ab y) ^ 2))
          ≤ ∑ ab ∈ chartMultiIndices k, ((2 * m + 1 : ℕ) : ℝ≥0∞) *
              ∫⁻ z in endPeriod (L - c), ENNReal.ofReal ((G i ab z) ^ 2 * Real.exp (2 * δ * z 1)) :=
            Finset.sum_le_sum fun ab hab => hint_le ab hab
        _ = ((2 * m + 1 : ℕ) : ℝ≥0∞) * ∑ ab ∈ chartMultiIndices k,
              ∫⁻ z in endPeriod (L - c), ENNReal.ofReal ((G i ab z) ^ 2 * Real.exp (2 * δ * z 1)) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ ((2 * m + 1 : ℕ) : ℝ≥0∞) * floerTailJetPow k δ (L - c) G := by
            refine mul_le_mul_left' ?_ _
            exact Finset.single_le_sum
              (f := fun j : Fin n => ∑ ab ∈ chartMultiIndices k,
                ∫⁻ z in endPeriod (L - c), ENNReal.ofReal ((G j ab z) ^ 2 * Real.exp (2 * δ * z 1)))
              (fun _ _ => zero_le _) (Finset.mem_univ i)
    refine ⟨fun ab hab => ⟨?_, ?_⟩, hpow_le⟩
    · have h1 : chartWeakDerivWord (endStrip (L - c)) (chartDirectionWord ab) (fun y => f y i) (G i ab) :=
        (hG i ab hab).1
      change chartWeakDerivWord B (chartDirectionWord ab) _ _
      rw [chartDirectionWord_eq_map ab] at h1 ⊢
      have h2 := word_reflectAxis_list (isOpen_endStrip' (L - c)) L _ h1
      exact ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap.word_restrict
        (isOpen_rectBox _ _ _) ((isOpen_endStrip' (L - c)).preimage (reflectAxis_continuous L))
        hB_sub_Lc _ _ _ h2
    · have hmeas : AEStronglyMeasurable (G' ab) (volume.restrict B) :=
        (((hG i ab hab).2.2.comp_quasiMeasurePreserving
          (hmp.restrict_preimage_emb hemb (endStrip (L - c))).quasiMeasurePreserving).mono_measure
          (Measure.restrict_mono hB_sub_Lc le_rfl)).const_mul _
      refine ⟨hmeas, ?_⟩
      have hlt_top : (∫⁻ y in B, ENNReal.ofReal ((G' ab y) ^ 2)) < ⊤ := by
        have hle1 : (∫⁻ y in B, ENNReal.ofReal ((G' ab y) ^ 2)) ≤
            ((2 * m + 1 : ℕ) : ℝ≥0∞) * floerTailJetPow k δ (L - c) G := by
          refine (hint_le ab hab).trans (mul_le_mul_left' ?_ _)
          exact (Finset.single_le_sum
              (f := fun ab => ∫⁻ z in endPeriod (L - c), ENNReal.ofReal ((G i ab z) ^ 2 * Real.exp (2 * δ * z 1)))
              (fun _ _ => zero_le _) hab).trans
            (Finset.single_le_sum
              (f := fun j : Fin n => ∑ ab ∈ chartMultiIndices k,
                ∫⁻ z in endPeriod (L - c), ENNReal.ofReal ((G j ab z) ^ 2 * Real.exp (2 * δ * z 1)))
              (fun _ _ => zero_le _) (Finset.mem_univ i))
        exact lt_of_le_of_lt hle1 (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hfin)
      have heq_lp : eLpNorm (G' ab) 2 (volume.restrict B) =
          (∫⁻ y in B, ENNReal.ofReal ((G' ab y) ^ 2)) ^ (1 / (2 : ℝ)) := by
        rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
        simp only [ENNReal.toReal_ofNat, one_div]
        congr 1; refine lintegral_congr fun y => ?_
        rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
          Real.rpow_two, sq_abs]
      rw [heq_lp]
      exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hlt_top.ne
  refine ⟨?_, ?_⟩
  · obtain ⟨G, hG, hlt⟩ := hfLc
    exact ⟨_, (hjet_of hG hlt).1⟩
  · have hle_eps : ∀ ε : ℝ, 0 < ε →
        chartSobolevENorm B k 2 (fun y => f !₂[y 0, L - y 1] i) ≤
          ENNReal.ofReal (Real.sqrt (2 * m + 1) * (floerTailNorm k δ (L - c) f + ε)) := by
      intro ε hε
      obtain ⟨G, hG, hpow⟩ := exists_jet_close_floerTailNorm hfLc hε
      have hfin : floerTailJetPow k δ (L - c) G < ⊤ := lt_of_le_of_lt hpow ENNReal.ofReal_lt_top
      obtain ⟨hjw, hjpow⟩ := hjet_of hG hfin
      have hbd_pow : chartJetNormPow B k 2
          (fun ab y => reflectWordSign (List.replicate ab.1 (0 : Fin 2) ++ List.replicate ab.2 (1 : Fin 2)) *
            G i ab (reflectAxis L y)) ≤
          ENNReal.ofReal ((Real.sqrt (2 * m + 1) * (floerTailNorm k δ (L - c) f + ε)) ^ 2) := by
        refine hjpow.trans ((mul_le_mul_left' hpow _).trans_eq ?_)
        have hm0 : (0 : ℝ) ≤ (2 * m + 1 : ℕ) := by positivity
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hm0]
        congr 1; rw [mul_pow, Real.sq_sqrt (by positivity)]; push_cast; ring
      have hnn : 0 ≤ Real.sqrt (2 * m + 1) * (floerTailNorm k δ (L - c) f + ε) :=
        mul_nonneg (Real.sqrt_nonneg _) (by linarith [floerTailNorm_nonneg (k := k) (δ := δ) (N := L - c) (f := f)])
      refine (Tube.enorm_le_jet hjw).trans ((ENNReal.rpow_le_rpow hbd_pow (by norm_num)).trans_eq ?_)
      rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), ← Real.rpow_two, ← Real.rpow_mul hnn]
      norm_num
    have hfin_en : chartSobolevENorm B k 2 (fun y => f !₂[y 0, L - y 1] i) ≠ ⊤ :=
      (lt_of_le_of_lt (hle_eps 1 zero_lt_one) ENNReal.ofReal_lt_top).ne
    rw [← ENNReal.ofReal_toReal hfin_en]
    refine ENNReal.ofReal_le_ofReal ?_
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hpos : 0 < Real.sqrt (2 * m + 1) := Real.sqrt_pos.2 (by positivity)
    have h1 := hle_eps (ε / Real.sqrt (2 * m + 1)) (div_pos hε hpos)
    rw [← ENNReal.ofReal_toReal hfin_en] at h1
    have h2 := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hpos.le
      (by linarith [floerTailNorm_nonneg (k := k) (δ := δ) (N := L - c) (f := f), div_pos hε hpos]))).1 h1
    calc (chartSobolevENorm B k 2 (fun y => f !₂[y 0, L - y 1] i)).toReal
        ≤ Real.sqrt (2 * m + 1) * (floerTailNorm k δ (L - c) f + ε / Real.sqrt (2 * m + 1)) := h2
      _ = Real.sqrt (2 * m + 1) * floerTailNorm k δ (L - c) f + ε := by
          rw [mul_add, mul_div_cancel₀ _ hpos.ne']

end NeckBoxHelpers

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal

end
