import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.NeckNorm
import ImplicitAtlas.Specs.Full.EL.FloerGluingLinearSplit
import ImplicitAtlas.Specs.Full.EL.SobolevLegality
import ImplicitAtlas.Impl.Full.EL.SobolevChartBanach.JetAlgebra
import ImplicitAtlas.Impl.Full.EL.SobolevChartBanach.JetNorm
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.MatrixMultiplier.Basic
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.WeakMultiplier.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue.SectionPreglue
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue.SobolevHelpers
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorBound.RegularityTail.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage.PointEval
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Coordinate.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection.LeviCivita.Basic

/-!
# Exponentially small neck-supported defect of preglued stabilized kernel elements

Proves that for fixed matching Floer data `(m₁, m₂)`, tube `A`, and compactly supported
stabilizations `(C₁, C₂)`, the defect
`r = stabilizedValue d.glued.op L₃ (d.preglueKernel e C₁.L C₂.L x)` of any preglued stabilized
kernel element `x ∈ K₁ × K₂` at a sufficiently long neck `L ≥ L₀` has a representative `η`
vanishing for `|y 1| > 2` and satisfying
`Real.exp (δ * L) * neckFormNorm d A η ≤ δ_err * ‖x‖`,
where `neckFormNorm d A η` is the `W^{k - 1, 2}` norm of `neckTubeExpr d A η` over the open neck
box `neckOpenBox = (-1/2, 3/2) × (-3, 3)`.
-/
noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.Defect

open MeasureTheory Filter Topology Set Metric
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
  (sourceSpace sourceSpace_sub)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage
  (canonicalPatch)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open scoped Manifold ContDiff ENNReal

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

local instance : T2Space PlaneCoord :=
  ⟨fun x y hxy => by
    have hd : 0 < dist x y := dist_pos.2 hxy
    refine ⟨Metric.ball x (dist x y / 2), Metric.ball y (dist x y / 2),
      Metric.isOpen_ball, Metric.isOpen_ball, Metric.mem_ball_self (by linarith),
      Metric.mem_ball_self (by linarith), Set.disjoint_left.2 fun z hx hy => ?_⟩
    have h1 : dist z x < dist x y / 2 := Metric.mem_ball.1 hx
    have h2 : dist z y < dist x y / 2 := Metric.mem_ball.1 hy
    have h3 : dist x y ≤ dist x z + dist z y := dist_triangle x z y
    rw [dist_comm x z] at h3
    linarith⟩

local instance : WeaklyLocallyCompactSpace PlaneCoord := by
  let e : PlaneCoord ≃L[ℝ] (ℝ × ℝ) :=
    { toFun := fun y => (y 0, y 1)
      invFun := fun z => z.1 • planeDir 0 + z.2 • planeDir 1
      left_inv := fun y => by ext i; fin_cases i <;> simp [planeDir]
      right_inv := fun z => by ext <;> simp [planeDir]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      continuous_toFun := (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.prod_mk
        (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
      continuous_invFun := (continuous_fst.smul continuous_const).add
        (continuous_snd.smul continuous_const) }
  refine ⟨fun x => ?_⟩
  refine ⟨e.symm '' (Set.Icc (x 0 - 1) (x 0 + 1) ×ˢ Set.Icc (x 1 - 1) (x 1 + 1)),
    (isCompact_Icc.prod isCompact_Icc).image e.symm.continuous, ?_⟩
  have hmem : e.symm '' (Set.Icc (x 0 - 1) (x 0 + 1) ×ˢ Set.Icc (x 1 - 1) (x 1 + 1)) =
      e ⁻¹' (Set.Icc (x 0 - 1) (x 0 + 1) ×ˢ Set.Icc (x 1 - 1) (x 1 + 1)) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩; simpa using hz
    · intro hy; exact ⟨e y, hy, e.left_inv y⟩
  rw [hmem]
  refine e.continuous.continuousAt.preimage_mem_nhds ?_
  change Set.Icc (x 0 - 1) (x 0 + 1) ×ˢ Set.Icc (x 1 - 1) (x 1 + 1) ∈ 𝓝 (x 0, x 1)
  rw [nhds_prod_eq]
  exact Filter.prod_mem_prod (Icc_mem_nhds (by linarith) (by linarith))
    (Icc_mem_nhds (by linarith) (by linarith))

local instance : SecondCountableTopology PlaneCoord := by
  let e : PlaneCoord ≃L[ℝ] (ℝ × ℝ) :=
    { toFun := fun y => (y 0, y 1)
      invFun := fun z => z.1 • planeDir 0 + z.2 • planeDir 1
      left_inv := fun y => by ext i; fin_cases i <;> simp [planeDir]
      right_inv := fun z => by ext <;> simp [planeDir]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      continuous_toFun := (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.prod_mk
        (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
      continuous_invFun := (continuous_fst.smul continuous_const).add
        (continuous_snd.smul continuous_const) }
  exact e.toHomeomorph.isInducing.secondCountableTopology

/-! ### 1. Open neck box and `W^{k - 1, 2}` neck norm -/

export ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.NeckNorm
  (neckOpenBox isOpen_neckOpenBox isCompact_closure_neckOpenBox neckTubeExpr neckFormNorm)

private theorem two_exp : IsSobolevExponent (2 : ℝ≥0∞) := ⟨by norm_num, by simp⟩

private theorem chartSobolevNorm_eq_jet {U : Set PlaneCoord} (hU : IsOpen U) {m : ℕ}
    {f : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ} (hG : HasChartWeakJet U m 2 f G) :
    chartSobolevNorm U m 2 f = (chartJetNormPow U m 2 G ^ (1 / (2 : ℝ≥0∞).toReal)).toReal := by
  unfold chartSobolevNorm chartSobolevENorm
  rw [weakJetNormAgreement_ae U hU m 2 f G hG]

private lemma locallyIntegrableOn_congr_ae {U : Set PlaneCoord} {f₁ f₂ : PlaneCoord → ℝ}
    (h : LocallyIntegrableOn f₁ U volume) (heq : f₁ =ᵐ[volume.restrict U] f₂) :
    LocallyIntegrableOn f₂ U volume := by
  intro x hx
  obtain ⟨s, hs, hsint⟩ := h x hx
  refine ⟨s ∩ U, Filter.inter_mem hs self_mem_nhdsWithin, ?_⟩
  exact (hsint.mono_set Set.inter_subset_left).congr
    (ae_restrict_of_ae_restrict_of_subset Set.inter_subset_right heq)

private lemma locallyIntegrableOn_const_mul {U : Set PlaneCoord} (c : ℝ) {f : PlaneCoord → ℝ}
    (h : LocallyIntegrableOn f U volume) :
    LocallyIntegrableOn (fun y => c * f y) U volume := by
  intro x hx
  obtain ⟨s, hs, hsint⟩ := h x hx
  exact ⟨s, hs, hsint.const_mul c⟩

private theorem chartWeakDeriv_congr_ae {U : Set PlaneCoord} {v : PlaneCoord}
    {f₁ f₂ g₁ g₂ : PlaneCoord → ℝ} (hf : f₁ =ᵐ[volume.restrict U] f₂)
    (hg : g₁ =ᵐ[volume.restrict U] g₂) (h : chartWeakDeriv U v f₁ g₁) :
    chartWeakDeriv U v f₂ g₂ := by
  refine ⟨locallyIntegrableOn_congr_ae h.1 hf, locallyIntegrableOn_congr_ae h.2.1 hg, fun φ hφ => ?_⟩
  have hL : ∫ x in U, f₂ x * (fderiv ℝ φ x) v = ∫ x in U, f₁ x * (fderiv ℝ φ x) v := by
    refine integral_congr_ae ?_
    filter_upwards [hf] with x hx
    rw [hx]
  have hR : ∫ x in U, g₂ x * φ x = ∫ x in U, g₁ x * φ x := by
    refine integral_congr_ae ?_
    filter_upwards [hg] with x hx
    rw [hx]
  rw [hL, hR]
  exact h.2.2 φ hφ

private theorem chartWeakDerivWord_congr_ae {U : Set PlaneCoord} (w : List PlaneCoord)
    {f₁ f₂ g₁ g₂ : PlaneCoord → ℝ} (hf : f₁ =ᵐ[volume.restrict U] f₂)
    (hg : g₁ =ᵐ[volume.restrict U] g₂) (h : chartWeakDerivWord U w f₁ g₁) :
    chartWeakDerivWord U w f₂ g₂ := by
  induction w generalizing f₁ f₂ g₁ g₂ with
  | nil => exact (hf.symm.trans h).trans hg
  | cons v ws ih =>
    obtain ⟨h0, hw, hd⟩ := h
    exact ⟨h0, ih hf EventuallyEq.rfl hw, chartWeakDeriv_congr_ae EventuallyEq.rfl hg hd⟩

private theorem chartSobolevNorm_congr_ae {U : Set PlaneCoord} {m : ℕ} {f g : PlaneCoord → ℝ}
    (h : f =ᵐ[volume.restrict U] g) :
    chartSobolevNorm U m 2 f = chartSobolevNorm U m 2 g := by
  have hjet : ∀ G, HasChartWeakJet U m 2 f G ↔ HasChartWeakJet U m 2 g G := by
    intro G
    refine forall₂_congr fun ab _ => and_congr_left fun _ =>
      ⟨chartWeakDerivWord_congr_ae _ h EventuallyEq.rfl,
       chartWeakDerivWord_congr_ae _ h.symm EventuallyEq.rfl⟩
  unfold chartSobolevNorm chartSobolevENorm chartSobolevNormPow
  congr 3
  ext r
  simp only [Set.mem_setOf_eq, hjet]

private theorem chartSobolevNormVec_congr_ae {ι : Type*} [Fintype ι] {U : Set PlaneCoord} {m : ℕ}
    {f g : PlaneCoord → ι → ℝ} (h : f =ᵐ[volume.restrict U] g) :
    chartSobolevNormVec U m 2 f = chartSobolevNormVec U m 2 g := by
  unfold chartSobolevNormVec
  refine Finset.sum_congr rfl fun i _ => chartSobolevNorm_congr_ae ?_
  filter_upwards [h] with y hy
  exact congrFun hy i

private theorem chartSobolevNormVec_add_le {ι : Type*} [Fintype ι] {U : Set PlaneCoord}
    (hU : IsOpen U) {m : ℕ} {f g : PlaneCoord → ι → ℝ}
    (hf : IsChartSobolevVec U m 2 f) (hg : IsChartSobolevVec U m 2 g) :
    chartSobolevNormVec U m 2 (fun y => f y + g y) ≤
      chartSobolevNormVec U m 2 f + chartSobolevNormVec U m 2 g := by
  unfold chartSobolevNormVec
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  obtain ⟨F, hF⟩ := hf i
  obtain ⟨G, hG⟩ := hg i
  have hadd : HasChartWeakJet U m 2 (fun y => f y i + g y i) (fun ab y => F ab y + G ab y) :=
    addJet U hU m 2 two_exp _ _ F G hF hG
  dsimp only [Pi.add_apply]
  rw [chartSobolevNorm_eq_jet hU hadd, chartSobolevNorm_eq_jet hU hF, chartSobolevNorm_eq_jet hU hG]
  exact jetNormAdd U hU m 2 two_exp F G (fun ab hab => (hF ab hab).2) (fun ab hab => (hG ab hab).2)

private theorem chartSobolevNorm_smul_le {U : Set PlaneCoord} (hU : IsOpen U) {m : ℕ}
    (c : ℝ) {f : PlaneCoord → ℝ} (hf : IsChartSobolev U m 2 f) :
    chartSobolevNorm U m 2 (fun y => c * f y) ≤ |c| * chartSobolevNorm U m 2 f := by
  obtain ⟨F, hF⟩ := hf
  have hsm : HasChartWeakJet U m 2 (fun y => c * f y) (fun ab y => c * F ab y) :=
    smulJet U m 2 c f F hF
  rw [chartSobolevNorm_eq_jet hU hsm, chartSobolevNorm_eq_jet hU hF]
  have hpow : chartJetNormPow U m 2 (fun ab y => c * F ab y) =
      ((‖c‖₊ : ℝ≥0∞) ^ (2 : ℝ≥0∞).toReal) * chartJetNormPow U m 2 F := by
    unfold chartJetNormPow
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ab _ => ?_
    rw [← lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.coe_ne_top).ne]
    refine lintegral_congr fun x => ?_
    rw [nnnorm_mul, ENNReal.coe_mul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  rw [hpow, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  have hc : (((‖c‖₊ : ℝ≥0∞) ^ (2 : ℝ≥0∞).toReal) ^ (1 / (2 : ℝ≥0∞).toReal)) = (‖c‖₊ : ℝ≥0∞) := by
    rw [← ENNReal.rpow_mul]
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [h2]
    norm_num
  rw [hc, ENNReal.toReal_mul, ENNReal.coe_toReal, coe_nnnorm, Real.norm_eq_abs]

private theorem chartSobolevNormVec_smul_le {ι : Type*} [Fintype ι] {U : Set PlaneCoord}
    (hU : IsOpen U) {m : ℕ} (c : ℝ) {f : PlaneCoord → ι → ℝ} (hf : IsChartSobolevVec U m 2 f) :
    chartSobolevNormVec U m 2 (fun y => c • f y) ≤ |c| * chartSobolevNormVec U m 2 f := by
  unfold chartSobolevNormVec
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => chartSobolevNorm_smul_le hU c (hf i)

/-! ### 2. Tail decay in `W^{m, 2}(neckOpenBox)` under shift and reflection -/

section TailDecay

/-- Reflection-plus-shift map `y ↦ reflectAt false (y + !₂[0, -L])`, i.e., `(t, s) ↦ (t, L - s)`. -/
private def reflectShift (L : ℝ) (y : PlaneCoord) : PlaneCoord :=
  reflectAt false (y + !₂[0, -L])

private lemma reflectShift_apply0 (L : ℝ) (y : PlaneCoord) :
    (reflectShift L y) 0 = y 0 := by
  simp [reflectShift, reflectAt, planeDir]

private lemma reflectShift_apply1 (L : ℝ) (y : PlaneCoord) :
    (reflectShift L y) 1 = L - y 1 := by
  simp [reflectShift, reflectAt, planeDir]
  ring

private lemma reflectShift_invol (L : ℝ) (y : PlaneCoord) :
    reflectShift L (reflectShift L y) = y := by
  ext i; fin_cases i
  · simp [reflectShift_apply0]
  · simp [reflectShift_apply1]

private def reflectShiftHomeo (L : ℝ) : PlaneCoord ≃ₜ PlaneCoord where
  toFun := reflectShift L
  invFun := reflectShift L
  left_inv := reflectShift_invol L
  right_inv := reflectShift_invol L
  continuous_toFun := by
    have hc : Continuous (fun y : PlaneCoord => y + !₂[0, -L]) := continuous_id.add continuous_const
    exact hc.sub ((continuous_const.mul ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp hc)).smul
      continuous_const)
  continuous_invFun := by
    have hc : Continuous (fun y : PlaneCoord => y + !₂[0, -L]) := continuous_id.add continuous_const
    exact hc.sub ((continuous_const.mul ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp hc)).smul
      continuous_const)

private def reflectLinear : PlaneCoord ≃ₗᵢ[ℝ] PlaneCoord :=
  { toFun := fun y => y - (2 * y 1) • planeDir 1
    invFun := fun y => y - (2 * y 1) • planeDir 1
    left_inv := fun y => by
      ext i; fin_cases i <;> (simp [planeDir]; try ring)
    right_inv := fun y => by
      ext i; fin_cases i <;> (simp [planeDir]; try ring)
    map_add' := fun x y => by
      ext i; fin_cases i <;> (simp [planeDir]; try ring)
    map_smul' := fun c x => by
      ext i; fin_cases i <;> (simp [planeDir]; try ring)
    norm_map' := fun y => by
      have hsq : ‖y - (2 * y 1) • planeDir 1‖ ^ 2 = ‖y‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
          PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, planeDir, EuclideanSpace.single_apply]
        norm_num
        ring
      change ‖y - (2 * y 1) • planeDir 1‖ = ‖y‖
      nlinarith [norm_nonneg (y - (2 * y 1) • planeDir 1), norm_nonneg y] }

private lemma reflectShift_eq_linear (L : ℝ) (y : PlaneCoord) :
    reflectShift L y = reflectLinear y + !₂[0, L] := by
  ext i; fin_cases i
  · simp [reflectShift_apply0, reflectLinear, planeDir]
  · simp [reflectShift_apply1, reflectLinear, planeDir]; ring

private lemma measurePreserving_reflectShift (L : ℝ) :
    MeasurePreserving (reflectShift L) volume volume := by
  have h1 : MeasurePreserving (fun y : PlaneCoord => reflectLinear y) volume volume :=
    reflectLinear.measurePreserving
  have h2 : MeasurePreserving (fun y : PlaneCoord => y + !₂[0, L]) volume volume :=
    measurePreserving_add_right volume !₂[0, L]
  have heq : reflectShift L = (fun y => y + !₂[0, L]) ∘ (fun y => reflectLinear y) := by
    funext y; exact reflectShift_eq_linear L y
  rw [heq]
  exact h2.comp h1

private lemma measurePreserving_reflectShift_restrict (U : Set PlaneCoord) (L : ℝ) :
    MeasurePreserving (reflectShift L) (volume.restrict U)
      (volume.restrict (reflectShift L '' U)) := by
  have hmp := measurePreserving_reflectShift L
  have hme : MeasurableEmbedding (reflectShift L) := (reflectShiftHomeo L).measurableEmbedding
  have hpre : reflectShift L ⁻¹' (reflectShift L '' U) = U :=
    Set.preimage_image_eq U (reflectShiftHomeo L).injective
  have hres := hmp.restrict_preimage_emb hme (reflectShift L '' U)
  rwa [hpre] at hres

private lemma chartWeakDeriv_comp_reflectShift {U : Set PlaneCoord} (L : ℝ) (d : Fin 2)
    {f g : PlaneCoord → ℝ}
    (h : chartWeakDeriv (reflectShift L '' U) (planeDir d) f g) :
    chartWeakDeriv U (planeDir d) (fun y => f (reflectShift L y))
      (fun y => (if d = 0 then (1 : ℝ) else -1) * g (reflectShift L y)) := by
  have hmp := measurePreserving_reflectShift L
  have hme : MeasurableEmbedding (reflectShift L) := (reflectShiftHomeo L).measurableEmbedding
  have hres := measurePreserving_reflectShift_restrict U L
  have hloc : ∀ {hfn : PlaneCoord → ℝ},
      LocallyIntegrableOn hfn (reflectShift L '' U) volume →
      LocallyIntegrableOn (fun y => hfn (reflectShift L y)) U volume := by
    intro hfn hfn_loc x hx
    obtain ⟨s, hs, hsint⟩ := hfn_loc (reflectShift L x) (Set.mem_image_of_mem _ hx)
    refine ⟨reflectShift L ⁻¹' s, ?_, ?_⟩
    · have hcont : ContinuousAt (reflectShift L) x := (reflectShiftHomeo L).continuous.continuousAt
      have hmap : Filter.Tendsto (reflectShift L) (𝓝[U] x) (𝓝[reflectShift L '' U] (reflectShift L x)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (hcont.mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun y hy => Set.mem_image_of_mem _ hy)
      exact hmap hs
    · exact (hmp.integrableOn_comp_preimage hme).2 hsint
  refine ⟨hloc h.1, locallyIntegrableOn_const_mul (if d = 0 then (1 : ℝ) else -1) (hloc h.2.1), fun φ hφ => ?_⟩
  let ψ : PlaneCoord → ℝ := fun x => φ (reflectShift L x)
  have hsmooth_rs : ContDiff ℝ ∞ (reflectShift L) := by
    have heq : reflectShift L = fun y => reflectLinear.toContinuousLinearMap y + !₂[0, L] := by
      funext y; exact reflectShift_eq_linear L y
    rw [heq]
    exact reflectLinear.toContinuousLinearMap.contDiff.add contDiff_const
  have hts : tsupport ψ ⊆ reflectShift L '' tsupport φ := by
    have hsub : Function.support ψ ⊆ reflectShift L '' Function.support φ := by
      intro x hx
      exact ⟨reflectShift L x, hx, reflectShift_invol L x⟩
    have hcl : IsClosed (reflectShift L '' tsupport φ) :=
      (reflectShiftHomeo L).isClosedMap _ isClosed_closure
    exact closure_minimal (hsub.trans (Set.image_subset _ subset_closure)) hcl
  have hψ : IsChartTestFunction (reflectShift L '' U) ψ :=
    ⟨fun m => (hφ.1 m).comp (hsmooth_rs.of_le (by exact_mod_cast le_top)),
      (hφ.2.1.image (reflectShiftHomeo L).continuous).of_isClosed_subset isClosed_closure hts,
      hts.trans (Set.image_subset _ hφ.2.2)⟩
  have hlin_dir : reflectLinear (planeDir d) = (if d = 0 then (1 : ℝ) else -1) • planeDir d := by
    fin_cases d <;> (ext i; fin_cases i <;> simp [reflectLinear, planeDir] <;> norm_num)
  have hderiv : ∀ y : PlaneCoord,
      fderiv ℝ ψ (reflectShift L y) (planeDir d) =
        (if d = 0 then (1 : ℝ) else -1) * fderiv ℝ φ y (planeDir d) := by
    intro y
    have h1 : HasFDerivAt (reflectShift L) reflectLinear.toContinuousLinearMap (reflectShift L y) := by
      have heq : reflectShift L = fun z => reflectLinear.toContinuousLinearMap z + !₂[0, L] := by
        funext z; exact reflectShift_eq_linear L z
      rw [heq]
      exact (reflectLinear.toContinuousLinearMap.hasFDerivAt).add_const !₂[0, L]
    have h2 : HasFDerivAt φ (fderiv ℝ φ y) (reflectShift L (reflectShift L y)) := by
      rw [reflectShift_invol L y]
      exact ((hφ.1 1).differentiable le_rfl y).hasFDerivAt
    have hcomp := h2.comp (reflectShift L y) h1
    have hval := congrArg (fun M : PlaneCoord →L[ℝ] ℝ => M (planeDir d)) hcomp.fderiv
    change fderiv ℝ ψ (reflectShift L y) (planeDir d) = _ at hval
    rw [hval]
    dsimp only
    rw [ContinuousLinearMap.comp_apply]
    change fderiv ℝ φ y (reflectLinear (planeDir d)) = _
    rw [hlin_dir, _root_.map_smul, smul_eq_mul]
  have hlhs : (if d = 0 then (1 : ℝ) else -1) * (∫ y in U, f (reflectShift L y) * fderiv ℝ φ y (planeDir d)) =
      ∫ x in reflectShift L '' U, f x * fderiv ℝ ψ x (planeDir d) := by
    rw [← integral_mul_left, ← hres.integral_comp hme (fun x => f x * fderiv ℝ ψ x (planeDir d))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    rw [hderiv y]; ring
  have hrhs : ∫ y in U, ((if d = 0 then (1 : ℝ) else -1) * g (reflectShift L y)) * φ y =
      (if d = 0 then (1 : ℝ) else -1) * ∫ x in reflectShift L '' U, g x * ψ x := by
    rw [← hres.integral_comp hme (fun x => g x * ψ x), ← integral_mul_left]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only [ψ]
    rw [reflectShift_invol]; ring
  have hsign_sq : (if d = 0 then (1 : ℝ) else -1) * (if d = 0 then (1 : ℝ) else -1) = 1 := by
    fin_cases d <;> norm_num
  have hkey := h.2.2 ψ hψ
  rw [hrhs]
  calc ∫ x in U, f (reflectShift L x) * (fderiv ℝ φ x) (planeDir d)
      = 1 * ∫ x in U, f (reflectShift L x) * (fderiv ℝ φ x) (planeDir d) := (one_mul _).symm
    _ = ((if d = 0 then (1 : ℝ) else -1) * (if d = 0 then (1 : ℝ) else -1)) *
          ∫ x in U, f (reflectShift L x) * (fderiv ℝ φ x) (planeDir d) := by rw [hsign_sq]
    _ = (if d = 0 then (1 : ℝ) else -1) *
          ((if d = 0 then (1 : ℝ) else -1) *
            ∫ x in U, f (reflectShift L x) * (fderiv ℝ φ x) (planeDir d)) := by ring
    _ = (if d = 0 then (1 : ℝ) else -1) * (-∫ x in reflectShift L '' U, g x * ψ x) := by
          rw [hlhs, hkey]
    _ = -((if d = 0 then (1 : ℝ) else -1) * ∫ x in reflectShift L '' U, g x * ψ x) := by ring

private lemma chartWeakDeriv_const_mul {U : Set PlaneCoord} {v : PlaneCoord} (c : ℝ)
    {f g : PlaneCoord → ℝ} (h : chartWeakDeriv U v f g) :
    chartWeakDeriv U v (fun y => c * f y) (fun y => c * g y) := by
  refine ⟨locallyIntegrableOn_const_mul c h.1, locallyIntegrableOn_const_mul c h.2.1, fun φ hφ => ?_⟩
  have hL : ∫ x in U, (c * f x) * (fderiv ℝ φ x) v =
      c * ∫ x in U, f x * (fderiv ℝ φ x) v := by
    rw [← integral_mul_left]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
  have hR : ∫ x in U, (c * g x) * φ x = c * ∫ x in U, g x * φ x := by
    rw [← integral_mul_left]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
  rw [hL, hR, h.2.2 φ hφ]; ring

private lemma chartWeakDerivMulti_comp_reflectShift {U : Set PlaneCoord} (L : ℝ) (ab : ℕ × ℕ)
    {f g : PlaneCoord → ℝ}
    (h : chartWeakDerivMulti (reflectShift L '' U) ab f g) :
    chartWeakDerivMulti U ab (fun y => f (reflectShift L y))
      (fun y => (-1 : ℝ) ^ ab.2 * g (reflectShift L y)) := by
  have hword : ∀ (a b : ℕ) (f g : PlaneCoord → ℝ),
      chartWeakDerivWord (reflectShift L '' U)
        (List.replicate a (planeDir 0) ++ List.replicate b (planeDir 1)) f g →
      chartWeakDerivWord U
        (List.replicate a (planeDir 0) ++ List.replicate b (planeDir 1))
        (fun y => f (reflectShift L y))
        (fun y => (-1 : ℝ) ^ b * g (reflectShift L y)) := by
    intro a
    induction a with
    | zero =>
      intro b
      induction b with
      | zero =>
        intro f g hfg
        simp only [List.replicate_zero, List.append_nil, chartWeakDerivWord, pow_zero, one_mul] at hfg ⊢
        exact (measurePreserving_reflectShift_restrict U L).quasiMeasurePreserving.ae_eq_comp hfg
      | succ b ih =>
        intro f g hfg
        simp only [List.replicate_zero, List.nil_append, List.replicate_succ, chartWeakDerivWord] at hfg ⊢
        obtain ⟨h0, hw, hd⟩ := hfg
        refine ⟨fun y => (-1 : ℝ) ^ b * h0 (reflectShift L y), ih f h0 hw, ?_⟩
        have hstep := chartWeakDeriv_comp_reflectShift L 1 hd
        have h10 : ((1 : Fin 2) = 0) = False := by decide
        simp only [h10, ↓reduceIte] at hstep
        have hsm := chartWeakDeriv_const_mul ((-1 : ℝ) ^ b) hstep
        have hfun : (fun y => (-1 : ℝ) ^ b * ((-1 : ℝ) * g (reflectShift L y))) =
            fun y => (-1 : ℝ) ^ (b + 1) * g (reflectShift L y) := by
          funext y; rw [pow_succ]; ring
        rwa [hfun] at hsm
    | succ a ih =>
      intro b f g hfg
      simp only [List.replicate_succ, List.cons_append, chartWeakDerivWord] at hfg ⊢
      obtain ⟨h0, hw, hd⟩ := hfg
      refine ⟨fun y => (-1 : ℝ) ^ b * h0 (reflectShift L y), ih b f h0 hw, ?_⟩
      have hstep := chartWeakDeriv_comp_reflectShift L 0 hd
      simp only [↓reduceIte, one_mul] at hstep
      exact chartWeakDeriv_const_mul ((-1 : ℝ) ^ b) hstep
  exact hword ab.1 ab.2 f g h

/-- Tail decay of `∫⁻_{endPeriod (L - 3)} G(x)^2 * e^{2δ x 1}` as `L → ∞`. -/
private lemma tendsto_tail_lintegral {δ N : ℝ} {g : PlaneCoord → ℝ}
    (hmeas : AEStronglyMeasurable g (volume.restrict (endStrip N)))
    (hfin : (∫⁻ x in endPeriod N, ENNReal.ofReal ((g x) ^ 2 * Real.exp (2 * δ * x 1))) < ⊤) :
    Tendsto (fun L : ℝ => ∫⁻ x in endPeriod (L - 3),
      ENNReal.ofReal ((g x) ^ 2 * Real.exp (2 * δ * x 1))) atTop (𝓝 0) := by
  let F : PlaneCoord → ℝ≥0∞ := fun x => ENNReal.ofReal ((g x) ^ 2 * Real.exp (2 * δ * x 1))
  let B : Set PlaneCoord := endPeriod (N + 1)
  have hB_sub_strip : B ⊆ endStrip N := fun x hx => by
    change N < x 1; linarith [hx.2.2]
  have hB_sub_per : B ⊆ endPeriod N := fun x hx => ⟨hx.1, hx.2.1, by linarith [hx.2.2]⟩
  have hF_meas : AEMeasurable F (volume.restrict B) := by
    have hgB : AEStronglyMeasurable g (volume.restrict B) :=
      hmeas.mono_measure (Measure.restrict_mono hB_sub_strip le_rfl)
    have hexp : AEStronglyMeasurable (fun x : PlaneCoord => Real.exp (2 * δ * x 1)) (volume.restrict B) :=
      (Real.continuous_exp.comp (continuous_const.mul (EuclideanSpace.proj (1 : Fin 2)).continuous)).aestronglyMeasurable
    exact (((hgB.pow 2).mul hexp).aemeasurable).ennreal_ofReal
  have hB_fin : (∫⁻ x in B, F x) ≠ ⊤ :=
    (lt_of_le_of_lt (lintegral_mono_set hB_sub_per) hfin).ne
  have hset_meas : ∀ L : ℝ, MeasurableSet (endPeriod (L - 3)) := fun L => by
    have h1 : MeasurableSet {x : PlaneCoord | (0 : ℝ) ≤ x 0} :=
      (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).measurableSet
    have h2 : MeasurableSet {x : PlaneCoord | x 0 < 1} :=
      (isOpen_lt (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const).measurableSet
    have h3 : MeasurableSet {x : PlaneCoord | L - 3 ≤ x 1} :=
      (isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).measurableSet
    exact h1.inter (h2.inter h3)
  have hseq : Tendsto (fun L : ℝ => ∫⁻ x in B, (endPeriod (L - 3)).indicator F x) atTop (𝓝 0) := by
    let F' : PlaneCoord → ℝ≥0∞ := hF_meas.mk F
    have hF'_eq : F =ᵐ[volume.restrict B] F' := hF_meas.ae_eq_mk
    have hB'_fin : (∫⁻ x in B, F' x) ≠ ⊤ := by
      rwa [← lintegral_congr_ae hF'_eq]
    have hseq' : Tendsto (fun L : ℝ => ∫⁻ x in B, (endPeriod (L - 3)).indicator F' x) atTop (𝓝 0) := by
      have h0 : (0 : ℝ≥0∞) = ∫⁻ _ in B, (0 : ℝ≥0∞) := by simp
      rw [h0]
      refine tendsto_lintegral_filter_of_dominated_convergence (μ := volume.restrict B) F' ?_ ?_ hB'_fin ?_
      · exact Eventually.of_forall fun L => hF_meas.measurable_mk.indicator (hset_meas L)
      · exact Eventually.of_forall fun L => Eventually.of_forall fun x => Set.indicator_le_self _ F' x
      · refine Eventually.of_forall fun x => ?_
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop (x 1 + 3)] with L hL
        have hx_not : x ∉ endPeriod (L - 3) := fun hx => by linarith [hx.2.2]
        exact (Set.indicator_of_not_mem hx_not F').symm
    refine hseq'.congr fun L => ?_
    refine lintegral_congr_ae ?_
    filter_upwards [hF'_eq] with x hx
    by_cases hmem : x ∈ endPeriod (L - 3)
    · simp [Set.indicator_of_mem hmem, hx]
    · simp [Set.indicator_of_not_mem hmem]
  refine hseq.congr' ?_
  filter_upwards [eventually_ge_atTop (N + 4)] with L hL
  have hsub : endPeriod (L - 3) ⊆ B := fun x hx => ⟨hx.1, hx.2.1, by linarith [hx.2.2]⟩
  rw [lintegral_indicator (hset_meas L), Measure.restrict_restrict (hset_meas L),
    Set.inter_eq_self_of_subset_left hsub]

/-- Cover `(-1/2, 3/2)` by 3 unit translates of `[0, 1)` to bound the integral of a `1`-periodic
nonnegative function over `(-1/2, 3/2) × (L - 3, L + 3)` by `3` times its integral over
`endPeriod (L - 3)`. -/
private lemma lintegral_neck_le_three_endPeriod {L : ℝ} {h : PlaneCoord → ℝ≥0∞}
    (hper : Function.Periodic h (planeDir 0)) :
    (∫⁻ x in {x : PlaneCoord | -(1 / 2 : ℝ) < x 0 ∧ x 0 < 3 / 2 ∧ L - 3 < x 1 ∧ x 1 < L + 3}, h x) ≤
      3 * ∫⁻ x in endPeriod (L - 3), h x := by
  let S : Set PlaneCoord :=
    {x : PlaneCoord | -(1 / 2 : ℝ) < x 0 ∧ x 0 < 3 / 2 ∧ L - 3 < x 1 ∧ x 1 < L + 3}
  let T0 : Set PlaneCoord := endPeriod (L - 3)
  let Tm : Set PlaneCoord := (fun y => y + planeDir 0) ⁻¹' T0
  let Tp : Set PlaneCoord := (fun y => y + (-planeDir 0)) ⁻¹' T0
  have hsub : S ⊆ Tm ∪ T0 ∪ Tp := by
    intro x hx
    by_cases h1 : x 0 < 0
    · left; left
      change (0 : ℝ) ≤ (x + planeDir 0) 0 ∧ (x + planeDir 0) 0 < 1 ∧ L - 3 ≤ (x + planeDir 0) 1
      have ha : (x + planeDir 0) 0 = x 0 + 1 := by simp [planeDir]
      have hb : (x + planeDir 0) 1 = x 1 := by simp [planeDir]
      rw [ha, hb]; exact ⟨by linarith [hx.1], by linarith, hx.2.2.1.le⟩
    · by_cases h2 : x 0 < 1
      · left; right
        exact ⟨not_lt.1 h1, h2, hx.2.2.1.le⟩
      · right
        change (0 : ℝ) ≤ (x + (-planeDir 0)) 0 ∧ (x + (-planeDir 0)) 0 < 1 ∧
          L - 3 ≤ (x + (-planeDir 0)) 1
        have ha : (x + (-planeDir 0)) 0 = x 0 - 1 := by simp [planeDir]; ring
        have hb : (x + (-planeDir 0)) 1 = x 1 := by simp [planeDir]
        rw [ha, hb]; exact ⟨by linarith [not_lt.1 h2], by linarith [hx.2.1], hx.2.2.1.le⟩
  have hTm : ∫⁻ x in Tm, h x = ∫⁻ x in T0, h x := by
    have hmp := measurePreserving_add_right volume (planeDir 0)
    have hme := (Homeomorph.addRight (planeDir 0)).measurableEmbedding
    have hres := hmp.restrict_preimage_emb hme T0
    have heq : (fun x => h x) = fun x => h (x + planeDir 0) := funext fun x => (hper x).symm
    conv_lhs => rw [heq]
    exact hres.lintegral_comp_emb hme h
  have hTp : ∫⁻ x in Tp, h x = ∫⁻ x in T0, h x := by
    have hmp := measurePreserving_add_right volume (-planeDir 0)
    have hme := (Homeomorph.addRight (-planeDir 0)).measurableEmbedding
    have hres := hmp.restrict_preimage_emb hme T0
    have hper' : ∀ x, h (x + (-planeDir 0)) = h x := fun x => by
      have := hper (x + (-planeDir 0))
      rw [add_assoc, neg_add_cancel, add_zero] at this
      exact this.symm
    have heq : (fun x => h x) = fun x => h (x + (-planeDir 0)) := funext fun x => (hper' x).symm
    conv_lhs => rw [heq]
    exact hres.lintegral_comp_emb hme h
  calc ∫⁻ x in S, h x
      ≤ ∫⁻ x in (Tm ∪ T0) ∪ Tp, h x := lintegral_mono_set hsub
    _ ≤ (∫⁻ x in Tm ∪ T0, h x) + ∫⁻ x in Tp, h x := lintegral_union_le _ _ _
    _ ≤ (∫⁻ x in Tm, h x) + (∫⁻ x in T0, h x) + ∫⁻ x in Tp, h x :=
        add_le_add_right (lintegral_union_le _ _ _) _
    _ = (∫⁻ x in T0, h x) + (∫⁻ x in T0, h x) + (∫⁻ x in T0, h x) := by rw [hTm, hTp]
    _ = 3 * ∫⁻ x in T0, h x := by ring

/-- Exponentially weighted `W^{m, 2}(neckOpenBox)` norm of `f ∘ reflectShift L` tends to `0` as
`L → ∞` whenever `IsFloerTail m δ N f` and `0 ≤ δ`. -/
theorem tendsto_exp_neck_reflectShift {n m : ℕ} {δ N : ℝ} (hδ : 0 ≤ δ) {f : PlaneCoord → Fin n → ℝ}
    (hf : IsFloerTail m δ N f) :
    Tendsto (fun L : ℝ => Real.exp (δ * L) *
      chartSobolevNormVec neckOpenBox m 2 (fun y => f (reflectShift L y))) atTop (𝓝 0) ∧
    ∀ L : ℝ, N + 3 ≤ L → IsChartSobolevVec neckOpenBox m 2 (fun y => f (reflectShift L y)) := by
  obtain ⟨G, hG, hfin⟩ := hf
  have hfin_each : ∀ i ab, ab ∈ chartMultiIndices m →
      (∫⁻ x in endPeriod N, ENNReal.ofReal ((G i ab x) ^ 2 * Real.exp (2 * δ * x 1))) < ⊤ := by
    intro i ab hab
    have h1 := Finset.single_le_sum
      (f := fun ab' => ∫⁻ x in endPeriod N, ENNReal.ofReal ((G i ab' x) ^ 2 * Real.exp (2 * δ * x 1)))
      (fun _ _ => zero_le _) hab
    have h2 := Finset.single_le_sum
      (f := fun i' => ∑ ab' ∈ chartMultiIndices m,
        ∫⁻ x in endPeriod N, ENNReal.ofReal ((G i' ab' x) ^ 2 * Real.exp (2 * δ * x 1)))
      (fun _ _ => zero_le _) (Finset.mem_univ i)
    exact lt_of_le_of_lt (h1.trans h2) hfin
  have him_eq : ∀ L : ℝ, reflectShift L '' neckOpenBox =
      {x : PlaneCoord | -(1 / 2 : ℝ) < x 0 ∧ x 0 < 3 / 2 ∧ L - 3 < x 1 ∧ x 1 < L + 3} := by
    intro L
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have h0 : (reflectShift L y) 0 = y 0 := reflectShift_apply0 L y
      have h1 : (reflectShift L y) 1 = L - y 1 := reflectShift_apply1 L y
      have habs := abs_lt.mp hy.2.2
      exact ⟨by rw [h0]; exact hy.1, by rw [h0]; exact hy.2.1, by rw [h1]; linarith, by rw [h1]; linarith⟩
    · intro hx
      refine ⟨reflectShift L x, ?_, reflectShift_invol L x⟩
      have h0 : (reflectShift L x) 0 = x 0 := reflectShift_apply0 L x
      have h1 : (reflectShift L x) 1 = L - x 1 := reflectShift_apply1 L x
      exact ⟨by rw [h0]; exact hx.1, by rw [h0]; exact hx.2.1,
        by rw [h1]; exact abs_lt.mpr ⟨by linarith [hx.2.2.2], by linarith [hx.2.2.1]⟩⟩
  have hjet : ∀ (L : ℝ), N + 3 ≤ L → ∀ i : Fin n,
      HasChartWeakJet neckOpenBox m 2 (fun y => f (reflectShift L y) i)
        (fun ab y => (-1 : ℝ) ^ ab.2 * G i ab (reflectShift L y)) ∧
      (chartJetNormPow neckOpenBox m 2 (fun ab y => (-1 : ℝ) ^ ab.2 * G i ab (reflectShift L y))) ≤
        ENNReal.ofReal (3 * Real.exp (6 * δ) * Real.exp (-(2 * δ * L))) *
          ∑ ab ∈ chartMultiIndices m,
            ∫⁻ x in endPeriod (L - 3), ENNReal.ofReal ((G i ab x) ^ 2 * Real.exp (2 * δ * x 1)) := by
    intro L hL i
    have hO_im : IsOpen (reflectShift L '' neckOpenBox) :=
      (reflectShiftHomeo L).isOpenMap _ isOpen_neckOpenBox
    have hO_strip : IsOpen (endStrip N) :=
      isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous
    have hsub_strip : reflectShift L '' neckOpenBox ⊆ endStrip N := by
      rw [him_eq L]
      intro x hx
      change N < x 1; linarith [hx.2.2.1]
    have hres := measurePreserving_reflectShift_restrict neckOpenBox L
    have hme := (reflectShiftHomeo L).measurableEmbedding
    have hterm_le : ∀ ab ∈ chartMultiIndices m,
        (∫⁻ y in neckOpenBox, (‖(-1 : ℝ) ^ ab.2 * G i ab (reflectShift L y)‖₊ : ℝ≥0∞) ^ (2 : ℝ≥0∞).toReal) ≤
          ENNReal.ofReal (3 * Real.exp (6 * δ) * Real.exp (-(2 * δ * L))) *
            ∫⁻ x in endPeriod (L - 3), ENNReal.ofReal ((G i ab x) ^ 2 * Real.exp (2 * δ * x 1)) := by
      intro ab hab
      have hsq_eq : ∀ y : PlaneCoord,
          (‖(-1 : ℝ) ^ ab.2 * G i ab (reflectShift L y)‖₊ : ℝ≥0∞) ^ (2 : ℝ≥0∞).toReal =
            ENNReal.ofReal ((G i ab (reflectShift L y)) ^ 2) := by
        intro y
        have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
        rw [h2, ← ENNReal.ofReal_coe_nnreal, coe_nnnorm, norm_mul, norm_pow, norm_neg,
          norm_one, one_pow, one_mul, Real.norm_eq_abs,
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_two, sq_abs]
      simp_rw [hsq_eq]
      rw [hres.lintegral_comp_emb hme (fun x => ENNReal.ofReal ((G i ab x) ^ 2)), him_eq L]
      let hfn : PlaneCoord → ℝ≥0∞ := fun x =>
        if N < x 1 then ENNReal.ofReal ((G i ab x) ^ 2) else 0
      have hper_h : Function.Periodic hfn (planeDir 0) := by
        intro x
        have h1 : (x + planeDir 0) 1 = x 1 := by simp [planeDir]
        simp only [hfn, h1, (hG i ab hab).2.1 x]
      have hcongr1 : (∫⁻ x in {x : PlaneCoord | -(1 / 2 : ℝ) < x 0 ∧ x 0 < 3 / 2 ∧ L - 3 < x 1 ∧ x 1 < L + 3},
            ENNReal.ofReal ((G i ab x) ^ 2)) =
          ∫⁻ x in {x : PlaneCoord | -(1 / 2 : ℝ) < x 0 ∧ x 0 < 3 / 2 ∧ L - 3 < x 1 ∧ x 1 < L + 3}, hfn x := by
        refine setLIntegral_congr_fun ?_ (Eventually.of_forall fun x hx => ?_)
        · rw [← him_eq L]; exact hO_im.measurableSet
        · have hNx : N < x 1 := by linarith [hx.2.2.1]
          simp [hfn, hNx]
      rw [hcongr1]
      refine (lintegral_neck_le_three_endPeriod hper_h).trans ?_
      have hpt : ∀ x ∈ endPeriod (L - 3),
          hfn x ≤ ENNReal.ofReal (Real.exp (6 * δ) * Real.exp (-(2 * δ * L))) *
            ENNReal.ofReal ((G i ab x) ^ 2 * Real.exp (2 * δ * x 1)) := by
        intro x hx
        by_cases hNx : N < x 1
        · simp only [hfn, hNx, ↓reduceIte]
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hexp_ge : 1 ≤ Real.exp (6 * δ) * Real.exp (-(2 * δ * L)) * Real.exp (2 * δ * x 1) := by
            rw [← Real.exp_add, ← Real.exp_add]
            refine Real.one_le_exp ?_
            have hx1 : L - 3 ≤ x 1 := hx.2.2
            nlinarith
          nlinarith [sq_nonneg (G i ab x)]
        · simp only [hfn, hNx, ↓reduceIte]; exact zero_le _
      have hmeas_per : MeasurableSet (endPeriod (L - 3)) := by
        have h1 : MeasurableSet {x : PlaneCoord | (0 : ℝ) ≤ x 0} :=
          (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet
        have h2 : MeasurableSet {x : PlaneCoord | x 0 < (1 : ℝ)} :=
          (isOpen_lt (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous continuous_const).measurableSet
        have h3 : MeasurableSet {x : PlaneCoord | L - 3 ≤ x 1} :=
          (isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet
        exact h1.inter (h2.inter h3)
      calc 3 * ∫⁻ x in endPeriod (L - 3), hfn x
          ≤ 3 * ∫⁻ x in endPeriod (L - 3),
              ENNReal.ofReal (Real.exp (6 * δ) * Real.exp (-(2 * δ * L))) *
                ENNReal.ofReal ((G i ab x) ^ 2 * Real.exp (2 * δ * x 1)) :=
            mul_le_mul_left' (setLIntegral_mono_ae' hmeas_per (Eventually.of_forall hpt)) 3
        _ = 3 * (ENNReal.ofReal (Real.exp (6 * δ) * Real.exp (-(2 * δ * L))) *
              ∫⁻ x in endPeriod (L - 3), ENNReal.ofReal ((G i ab x) ^ 2 * Real.exp (2 * δ * x 1))) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ = ENNReal.ofReal (3 * Real.exp (6 * δ) * Real.exp (-(2 * δ * L))) *
              ∫⁻ x in endPeriod (L - 3), ENNReal.ofReal ((G i ab x) ^ 2 * Real.exp (2 * δ * x 1)) := by
            rw [← mul_assoc]
            congr 1
            have h3 : (3 : ℝ≥0∞) = ENNReal.ofReal 3 := by norm_num
            rw [h3, ← ENNReal.ofReal_mul (by norm_num)]
            congr 1; ring
    refine ⟨fun ab hab => ⟨?_, ?_⟩, ?_⟩
    · have hw_sub : chartWeakDerivMulti (reflectShift L '' neckOpenBox) ab (fun y => f y i) (G i ab) :=
        ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap.word_restrict
          hO_im hO_strip hsub_strip _ _ _ (hG i ab hab).1
      exact chartWeakDerivMulti_comp_reflectShift L ab hw_sub
    · refine ⟨(((hG i ab hab).2.2.mono_measure (Measure.restrict_mono hsub_strip le_rfl)).comp_quasiMeasurePreserving
        hres.quasiMeasurePreserving).const_mul _, ?_⟩
      rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by simp)]
      have hsub_per : endPeriod (L - 3) ⊆ endPeriod N := fun x hx => ⟨hx.1, hx.2.1, by linarith [hx.2.2]⟩
      have hlt : ∫⁻ x in endPeriod (L - 3), ENNReal.ofReal ((G i ab x) ^ 2 * Real.exp (2 * δ * x 1)) < ⊤ :=
        lt_of_le_of_lt (lintegral_mono_set hsub_per) (hfin_each i ab hab)
      have hfin_int := lt_of_le_of_lt (hterm_le ab hab) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlt)
      exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hfin_int.ne
    · unfold chartJetNormPow
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun ab hab => hterm_le ab hab
  refine ⟨?_, fun L hL i => ⟨_, (hjet L hL i).1⟩⟩
  have hsum_zero : Tendsto (fun L : ℝ => ∑ i : Fin n,
      ((ENNReal.ofReal (3 * Real.exp (6 * δ)) *
        ∑ ab ∈ chartMultiIndices m,
          ∫⁻ x in endPeriod (L - 3), ENNReal.ofReal ((G i ab x) ^ 2 * Real.exp (2 * δ * x 1))) ^
        (1 / (2 : ℝ≥0∞).toReal)).toReal) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑ _i : Fin n, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_finset_sum Finset.univ fun i _ => ?_
    have hinner : Tendsto (fun L : ℝ =>
        ENNReal.ofReal (3 * Real.exp (6 * δ)) *
          ∑ ab ∈ chartMultiIndices m,
            ∫⁻ x in endPeriod (L - 3), ENNReal.ofReal ((G i ab x) ^ 2 * Real.exp (2 * δ * x 1)))
        atTop (𝓝 0) := by
      have hsum : Tendsto (fun L : ℝ => ∑ ab ∈ chartMultiIndices m,
          ∫⁻ x in endPeriod (L - 3), ENNReal.ofReal ((G i ab x) ^ 2 * Real.exp (2 * δ * x 1)))
          atTop (𝓝 0) := by
        have hz : (0 : ℝ≥0∞) = ∑ _ab ∈ chartMultiIndices m, (0 : ℝ≥0∞) := by simp
        rw [hz]
        exact tendsto_finset_sum _ fun ab hab =>
          tendsto_tail_lintegral (hG i ab hab).2.2 (hfin_each i ab hab)
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul hsum (Or.inr ENNReal.ofReal_ne_top)
    have hpow : Tendsto (fun L : ℝ =>
        (ENNReal.ofReal (3 * Real.exp (6 * δ)) *
          ∑ ab ∈ chartMultiIndices m,
            ∫⁻ x in endPeriod (L - 3), ENNReal.ofReal ((G i ab x) ^ 2 * Real.exp (2 * δ * x 1))) ^
          (1 / (2 : ℝ≥0∞).toReal)) atTop (𝓝 0) := by
      have h2 : (0 : ℝ≥0∞) = (0 : ℝ≥0∞) ^ (1 / (2 : ℝ≥0∞).toReal) := by
        rw [ENNReal.zero_rpow_of_pos (by norm_num)]
      rw [h2]
      exact (ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ≥0∞).toReal)).tendsto 0 |>.comp hinner
    simpa only [ENNReal.zero_toReal] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hpow
  refine squeeze_zero' ?_ ?_ hsum_zero
  · refine Eventually.of_forall fun L => mul_nonneg (Real.exp_pos _).le ?_
    exact Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  · filter_upwards [eventually_ge_atTop (N + 3)] with L hL
    unfold chartSobolevNormVec
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    obtain ⟨hJi, hBdi⟩ := hjet L hL i
    rw [chartSobolevNorm_eq_jet isOpen_neckOpenBox hJi]
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    have hexp_eq : Real.exp (δ * L) = (ENNReal.ofReal (Real.exp (2 * δ * L)) ^ (1 / (2 : ℝ≥0∞).toReal)).toReal := by
      rw [h2, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ENNReal.toReal_ofReal (by positivity),
        ← Real.exp_mul]
      congr 1; ring
    rw [hexp_eq, ← ENNReal.toReal_mul, ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    have hfin_rhs : ENNReal.ofReal (3 * Real.exp (6 * δ)) *
        ∑ ab ∈ chartMultiIndices m,
          ∫⁻ x in endPeriod (L - 3), ENNReal.ofReal ((G i ab x) ^ 2 * Real.exp (2 * δ * x 1)) ≠ ⊤ := by
      have hsub_per : endPeriod (L - 3) ⊆ endPeriod N := fun x hx => ⟨hx.1, hx.2.1, by linarith [hx.2.2]⟩
      refine (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.sum_lt_top.2 fun ab hab =>
        lt_of_le_of_lt (lintegral_mono_set hsub_per) (hfin_each i ab hab))).ne
    refine ENNReal.toReal_mono (ENNReal.rpow_lt_top_of_nonneg (by positivity) hfin_rhs).ne ?_
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    calc ENNReal.ofReal (Real.exp (2 * δ * L)) *
            chartJetNormPow neckOpenBox m 2 (fun ab y => (-1 : ℝ) ^ ab.2 * G i ab (reflectShift L y))
        ≤ ENNReal.ofReal (Real.exp (2 * δ * L)) *
            (ENNReal.ofReal (3 * Real.exp (6 * δ) * Real.exp (-(2 * δ * L))) *
              ∑ ab ∈ chartMultiIndices m,
                ∫⁻ x in endPeriod (L - 3), ENNReal.ofReal ((G i ab x) ^ 2 * Real.exp (2 * δ * x 1))) :=
          mul_le_mul_left' hBdi _
      _ = ENNReal.ofReal (3 * Real.exp (6 * δ)) *
            ∑ ab ∈ chartMultiIndices m,
              ∫⁻ x in endPeriod (L - 3), ENNReal.ofReal ((G i ab x) ^ 2 * Real.exp (2 * δ * x 1)) := by
          rw [← mul_assoc]
          congr 1
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
          congr 1
          have hcancel : Real.exp (2 * δ * L) * Real.exp (-(2 * δ * L)) = 1 := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          calc Real.exp (2 * δ * L) * (3 * Real.exp (6 * δ) * Real.exp (-(2 * δ * L)))
              = 3 * Real.exp (6 * δ) * (Real.exp (2 * δ * L) * Real.exp (-(2 * δ * L))) := by ring
            _ = 3 * Real.exp (6 * δ) := by rw [hcancel, mul_one]

/-- Exponentially weighted `W^{m, 2}(neckOpenBox)` norm of `y ↦ f (y + !₂[0, L])` tends to `0` as
`L → ∞` whenever `IsFloerTail m δ N f` and `0 ≤ δ`. -/
theorem tendsto_exp_neck_addShift {n m : ℕ} {δ N : ℝ} (hδ : 0 ≤ δ) {f : PlaneCoord → Fin n → ℝ}
    (hf : IsFloerTail m δ N f) :
    Tendsto (fun L : ℝ => Real.exp (δ * L) *
      chartSobolevNormVec neckOpenBox m 2 (fun y => f (y + !₂[0, L]))) atTop (𝓝 0) ∧
    ∀ L : ℝ, N + 3 ≤ L → IsChartSobolevVec neckOpenBox m 2 (fun y => f (y + !₂[0, L])) := by
  obtain ⟨G, hG, hfin⟩ := hf
  have hfin_each : ∀ i ab, ab ∈ chartMultiIndices m →
      (∫⁻ x in endPeriod N, ENNReal.ofReal ((G i ab x) ^ 2 * Real.exp (2 * δ * x 1))) < ⊤ := by
    intro i ab hab
    have h1 := Finset.single_le_sum
      (f := fun ab' => ∫⁻ x in endPeriod N, ENNReal.ofReal ((G i ab' x) ^ 2 * Real.exp (2 * δ * x 1)))
      (fun _ _ => zero_le _) hab
    have h2 := Finset.single_le_sum
      (f := fun i' => ∑ ab' ∈ chartMultiIndices m,
        ∫⁻ x in endPeriod N, ENNReal.ofReal ((G i' ab' x) ^ 2 * Real.exp (2 * δ * x 1)))
      (fun _ _ => zero_le _) (Finset.mem_univ i)
    exact lt_of_le_of_lt (h1.trans h2) hfin
  have him_eq : ∀ L : ℝ, (fun y : PlaneCoord => y + !₂[0, L]) '' neckOpenBox =
      {x : PlaneCoord | -(1 / 2 : ℝ) < x 0 ∧ x 0 < 3 / 2 ∧ L - 3 < x 1 ∧ x 1 < L + 3} := by
    intro L
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have h0 : (y + !₂[0, L]) 0 = y 0 := by simp
      have h1 : (y + !₂[0, L]) 1 = y 1 + L := by simp
      have habs := abs_lt.mp hy.2.2
      exact ⟨by dsimp only; rw [h0]; exact hy.1, by dsimp only; rw [h0]; exact hy.2.1,
        by dsimp only; rw [h1]; linarith, by dsimp only; rw [h1]; linarith⟩
    · intro hx
      refine ⟨x - !₂[0, L], ?_, sub_add_cancel x _⟩
      have h0 : (x - !₂[0, L]) 0 = x 0 := by simp
      have h1 : (x - !₂[0, L]) 1 = x 1 - L := by simp
      exact ⟨by rw [h0]; exact hx.1, by rw [h0]; exact hx.2.1,
        by rw [h1]; exact abs_lt.mpr ⟨by linarith [hx.2.2.1], by linarith [hx.2.2.2]⟩⟩
  have hjet : ∀ (L : ℝ), N + 3 ≤ L → ∀ i : Fin n,
      HasChartWeakJet neckOpenBox m 2 (fun y => f (y + !₂[0, L]) i)
        (fun ab y => G i ab (y + !₂[0, L])) ∧
      (chartJetNormPow neckOpenBox m 2 (fun ab y => G i ab (y + !₂[0, L]))) ≤
        ENNReal.ofReal (3 * Real.exp (6 * δ) * Real.exp (-(2 * δ * L))) *
          ∑ ab ∈ chartMultiIndices m,
            ∫⁻ x in endPeriod (L - 3), ENNReal.ofReal ((G i ab x) ^ 2 * Real.exp (2 * δ * x 1)) := by
    intro L hL i
    let v : PlaneCoord := !₂[0, L]
    have hO_im : IsOpen ((fun y => y + v) '' neckOpenBox) :=
      (Homeomorph.addRight v).isOpenMap _ isOpen_neckOpenBox
    have hO_strip : IsOpen (endStrip N) :=
      isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous
    have hsub_strip : (fun y => y + v) '' neckOpenBox ⊆ endStrip N := by
      rw [him_eq L]
      intro x hx
      change N < x 1; linarith [hx.2.2.1]
    have hmp := measurePreserving_add_right volume v
    have hme := (Homeomorph.addRight v).measurableEmbedding
    have hpre : (fun y => y + v) ⁻¹' ((fun y => y + v) '' neckOpenBox) = neckOpenBox :=
      Set.preimage_image_eq neckOpenBox (add_left_injective v)
    have hres : MeasurePreserving (fun y => y + v) (volume.restrict neckOpenBox)
        (volume.restrict ((fun y => y + v) '' neckOpenBox)) := by
      have := hmp.restrict_preimage_emb hme ((fun y => y + v) '' neckOpenBox)
      rwa [hpre] at this
    have hterm_le : ∀ ab ∈ chartMultiIndices m,
        (∫⁻ y in neckOpenBox, (‖G i ab (y + v)‖₊ : ℝ≥0∞) ^ (2 : ℝ≥0∞).toReal) ≤
          ENNReal.ofReal (3 * Real.exp (6 * δ) * Real.exp (-(2 * δ * L))) *
            ∫⁻ x in endPeriod (L - 3), ENNReal.ofReal ((G i ab x) ^ 2 * Real.exp (2 * δ * x 1)) := by
      intro ab hab
      have hsq_eq : ∀ y : PlaneCoord,
          (‖G i ab (y + v)‖₊ : ℝ≥0∞) ^ (2 : ℝ≥0∞).toReal =
            ENNReal.ofReal ((G i ab (y + v)) ^ 2) := by
        intro y
        have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
        rw [h2, ← ENNReal.ofReal_coe_nnreal, coe_nnnorm, Real.norm_eq_abs,
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_two, sq_abs]
      simp_rw [hsq_eq]
      rw [hres.lintegral_comp_emb hme (fun x => ENNReal.ofReal ((G i ab x) ^ 2)), him_eq L]
      let hfn : PlaneCoord → ℝ≥0∞ := fun x =>
        if N < x 1 then ENNReal.ofReal ((G i ab x) ^ 2) else 0
      have hper_h : Function.Periodic hfn (planeDir 0) := by
        intro x
        have h1 : (x + planeDir 0) 1 = x 1 := by simp [planeDir]
        simp only [hfn, h1, (hG i ab hab).2.1 x]
      have hcongr1 : (∫⁻ x in {x : PlaneCoord | -(1 / 2 : ℝ) < x 0 ∧ x 0 < 3 / 2 ∧ L - 3 < x 1 ∧ x 1 < L + 3},
            ENNReal.ofReal ((G i ab x) ^ 2)) =
          ∫⁻ x in {x : PlaneCoord | -(1 / 2 : ℝ) < x 0 ∧ x 0 < 3 / 2 ∧ L - 3 < x 1 ∧ x 1 < L + 3}, hfn x := by
        refine setLIntegral_congr_fun ?_ (Eventually.of_forall fun x hx => ?_)
        · rw [← him_eq L]; exact hO_im.measurableSet
        · have hNx : N < x 1 := by linarith [hx.2.2.1]
          simp [hfn, hNx]
      rw [hcongr1]
      refine (lintegral_neck_le_three_endPeriod hper_h).trans ?_
      have hpt : ∀ x ∈ endPeriod (L - 3),
          hfn x ≤ ENNReal.ofReal (Real.exp (6 * δ) * Real.exp (-(2 * δ * L))) *
            ENNReal.ofReal ((G i ab x) ^ 2 * Real.exp (2 * δ * x 1)) := by
        intro x hx
        by_cases hNx : N < x 1
        · simp only [hfn, hNx, ↓reduceIte]
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hexp_ge : 1 ≤ Real.exp (6 * δ) * Real.exp (-(2 * δ * L)) * Real.exp (2 * δ * x 1) := by
            rw [← Real.exp_add, ← Real.exp_add]
            refine Real.one_le_exp ?_
            have hx1 : L - 3 ≤ x 1 := hx.2.2
            nlinarith
          nlinarith [sq_nonneg (G i ab x)]
        · simp only [hfn, hNx, ↓reduceIte]; exact zero_le _
      have hmeas_per : MeasurableSet (endPeriod (L - 3)) := by
        have h1 : MeasurableSet {x : PlaneCoord | (0 : ℝ) ≤ x 0} :=
          (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet
        have h2 : MeasurableSet {x : PlaneCoord | x 0 < (1 : ℝ)} :=
          (isOpen_lt (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous continuous_const).measurableSet
        have h3 : MeasurableSet {x : PlaneCoord | L - 3 ≤ x 1} :=
          (isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet
        exact h1.inter (h2.inter h3)
      calc 3 * ∫⁻ x in endPeriod (L - 3), hfn x
          ≤ 3 * ∫⁻ x in endPeriod (L - 3),
              ENNReal.ofReal (Real.exp (6 * δ) * Real.exp (-(2 * δ * L))) *
                ENNReal.ofReal ((G i ab x) ^ 2 * Real.exp (2 * δ * x 1)) :=
            mul_le_mul_left' (setLIntegral_mono_ae' hmeas_per (Eventually.of_forall hpt)) 3
        _ = 3 * (ENNReal.ofReal (Real.exp (6 * δ) * Real.exp (-(2 * δ * L))) *
              ∫⁻ x in endPeriod (L - 3), ENNReal.ofReal ((G i ab x) ^ 2 * Real.exp (2 * δ * x 1))) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ = ENNReal.ofReal (3 * Real.exp (6 * δ) * Real.exp (-(2 * δ * L))) *
              ∫⁻ x in endPeriod (L - 3), ENNReal.ofReal ((G i ab x) ^ 2 * Real.exp (2 * δ * x 1)) := by
            rw [← mul_assoc]
            congr 1
            have h3 : (3 : ℝ≥0∞) = ENNReal.ofReal 3 := by norm_num
            rw [h3, ← ENNReal.ofReal_mul (by norm_num)]
            congr 1; ring
    refine ⟨fun ab hab => ⟨?_, ?_⟩, ?_⟩
    · have hw_sub : chartWeakDerivMulti ((fun y => y + v) '' neckOpenBox) ab (fun y => f y i) (G i ab) :=
        ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap.word_restrict
          hO_im hO_strip hsub_strip _ _ _ (hG i ab hab).1
      exact chartWeakDerivWord_comp_add_right _ hw_sub
    · refine ⟨((hG i ab hab).2.2.mono_measure (Measure.restrict_mono hsub_strip le_rfl)).comp_quasiMeasurePreserving
        hres.quasiMeasurePreserving, ?_⟩
      rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by simp)]
      have hsub_per : endPeriod (L - 3) ⊆ endPeriod N := fun x hx => ⟨hx.1, hx.2.1, by linarith [hx.2.2]⟩
      have hlt : ∫⁻ x in endPeriod (L - 3), ENNReal.ofReal ((G i ab x) ^ 2 * Real.exp (2 * δ * x 1)) < ⊤ :=
        lt_of_le_of_lt (lintegral_mono_set hsub_per) (hfin_each i ab hab)
      have hfin_int := lt_of_le_of_lt (hterm_le ab hab) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlt)
      exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hfin_int.ne
    · unfold chartJetNormPow
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun ab hab => hterm_le ab hab
  refine ⟨?_, fun L hL i => ⟨_, (hjet L hL i).1⟩⟩
  have hsum_zero : Tendsto (fun L : ℝ => ∑ i : Fin n,
      ((ENNReal.ofReal (3 * Real.exp (6 * δ)) *
        ∑ ab ∈ chartMultiIndices m,
          ∫⁻ x in endPeriod (L - 3), ENNReal.ofReal ((G i ab x) ^ 2 * Real.exp (2 * δ * x 1))) ^
        (1 / (2 : ℝ≥0∞).toReal)).toReal) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑ _i : Fin n, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_finset_sum Finset.univ fun i _ => ?_
    have hinner : Tendsto (fun L : ℝ =>
        ENNReal.ofReal (3 * Real.exp (6 * δ)) *
          ∑ ab ∈ chartMultiIndices m,
            ∫⁻ x in endPeriod (L - 3), ENNReal.ofReal ((G i ab x) ^ 2 * Real.exp (2 * δ * x 1)))
        atTop (𝓝 0) := by
      have hsum : Tendsto (fun L : ℝ => ∑ ab ∈ chartMultiIndices m,
          ∫⁻ x in endPeriod (L - 3), ENNReal.ofReal ((G i ab x) ^ 2 * Real.exp (2 * δ * x 1)))
          atTop (𝓝 0) := by
        have hz : (0 : ℝ≥0∞) = ∑ _ab ∈ chartMultiIndices m, (0 : ℝ≥0∞) := by simp
        rw [hz]
        exact tendsto_finset_sum _ fun ab hab =>
          tendsto_tail_lintegral (hG i ab hab).2.2 (hfin_each i ab hab)
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul hsum (Or.inr ENNReal.ofReal_ne_top)
    have hpow : Tendsto (fun L : ℝ =>
        (ENNReal.ofReal (3 * Real.exp (6 * δ)) *
          ∑ ab ∈ chartMultiIndices m,
            ∫⁻ x in endPeriod (L - 3), ENNReal.ofReal ((G i ab x) ^ 2 * Real.exp (2 * δ * x 1))) ^
          (1 / (2 : ℝ≥0∞).toReal)) atTop (𝓝 0) := by
      have h2 : (0 : ℝ≥0∞) = (0 : ℝ≥0∞) ^ (1 / (2 : ℝ≥0∞).toReal) := by
        rw [ENNReal.zero_rpow_of_pos (by norm_num)]
      rw [h2]
      exact (ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ≥0∞).toReal)).tendsto 0 |>.comp hinner
    simpa only [ENNReal.zero_toReal] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hpow
  refine squeeze_zero' ?_ ?_ hsum_zero
  · refine Eventually.of_forall fun L => mul_nonneg (Real.exp_pos _).le ?_
    exact Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  · filter_upwards [eventually_ge_atTop (N + 3)] with L hL
    unfold chartSobolevNormVec
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    obtain ⟨hJi, hBdi⟩ := hjet L hL i
    rw [chartSobolevNorm_eq_jet isOpen_neckOpenBox hJi]
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    have hexp_eq : Real.exp (δ * L) = (ENNReal.ofReal (Real.exp (2 * δ * L)) ^ (1 / (2 : ℝ≥0∞).toReal)).toReal := by
      rw [h2, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ENNReal.toReal_ofReal (by positivity),
        ← Real.exp_mul]
      congr 1; ring
    rw [hexp_eq, ← ENNReal.toReal_mul, ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    have hfin_rhs : ENNReal.ofReal (3 * Real.exp (6 * δ)) *
        ∑ ab ∈ chartMultiIndices m,
          ∫⁻ x in endPeriod (L - 3), ENNReal.ofReal ((G i ab x) ^ 2 * Real.exp (2 * δ * x 1)) ≠ ⊤ := by
      have hsub_per : endPeriod (L - 3) ⊆ endPeriod N := fun x hx => ⟨hx.1, hx.2.1, by linarith [hx.2.2]⟩
      refine (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.sum_lt_top.2 fun ab hab =>
        lt_of_le_of_lt (lintegral_mono_set hsub_per) (hfin_each i ab hab))).ne
    refine ENNReal.toReal_mono (ENNReal.rpow_lt_top_of_nonneg (by positivity) hfin_rhs).ne ?_
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    calc ENNReal.ofReal (Real.exp (2 * δ * L)) *
            chartJetNormPow neckOpenBox m 2 (fun ab y => G i ab (y + !₂[0, L]))
        ≤ ENNReal.ofReal (Real.exp (2 * δ * L)) *
            (ENNReal.ofReal (3 * Real.exp (6 * δ) * Real.exp (-(2 * δ * L))) *
              ∑ ab ∈ chartMultiIndices m,
                ∫⁻ x in endPeriod (L - 3), ENNReal.ofReal ((G i ab x) ^ 2 * Real.exp (2 * δ * x 1))) :=
          mul_le_mul_left' hBdi _
      _ = ENNReal.ofReal (3 * Real.exp (6 * δ)) *
            ∑ ab ∈ chartMultiIndices m,
              ∫⁻ x in endPeriod (L - 3), ENNReal.ofReal ((G i ab x) ^ 2 * Real.exp (2 * δ * x 1)) := by
          rw [← mul_assoc]
          congr 1
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
          congr 1
          have hcancel : Real.exp (2 * δ * L) * Real.exp (-(2 * δ * L)) = 1 := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          calc Real.exp (2 * δ * L) * (3 * Real.exp (6 * δ) * Real.exp (-(2 * δ * L)))
              = 3 * Real.exp (6 * δ) * (Real.exp (2 * δ * L) * Real.exp (-(2 * δ * L))) := by ring
            _ = 3 * Real.exp (6 * δ) := by rw [hcancel, mul_one]

end TailDecay

/-! ### 3. Pointwise a.e. defect formula on the gluing neck -/

section PointwiseDefect

private theorem ae_restrict_of_local_ball {U : Set PlaneCoord} (_hU : IsOpen U)
    {P : PlaneCoord → Prop}
    (hloc : ∀ z ∈ U, ∃ r : ℝ, 0 < r ∧ ball z r ⊆ U ∧ ∀ᵐ y ∂(volume.restrict (ball z r)), P y) :
    ∀ᵐ y ∂(volume.restrict U), P y := by
  choose r hr_pos hr_sub hr_ae using fun z : U => hloc z.1 z.2
  have hcov : U = ⋃ z : U, ball z.1 (r z) := by
    ext y; constructor
    · intro hy; exact Set.mem_iUnion.2 ⟨⟨y, hy⟩, Metric.mem_ball_self (hr_pos ⟨y, hy⟩)⟩
    · intro hy; obtain ⟨z, hz⟩ := Set.mem_iUnion.1 hy; exact hr_sub z hz
  obtain ⟨s, hs_cnt, hs_eq⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun z : U => ball z.1 (r z)) (fun _ => isOpen_ball)
  rw [hcov, ← hs_eq, ae_restrict_iff' (isOpen_biUnion fun z _ => isOpen_ball).measurableSet]
  have hall : ∀ z ∈ s, ∀ᵐ y ∂volume, y ∈ ball z.1 (r z) → P y := fun z _ =>
    (ae_restrict_iff' isOpen_ball.measurableSet).mp (hr_ae z)
  have hbi := (ae_ball_iff hs_cnt).mpr hall
  filter_upwards [hbi] with y hy hmem
  obtain ⟨z, hzs, hyz⟩ := Set.mem_iUnion₂.mp hmem
  exact hy z hzs hyz

private theorem targetCarrier_ae_closed {x : FloerOperatorDatum} (c : FloerNormChoice x.raw)
    {η η' : FloerForms x.raw} (hη : η ∈ c.targetCarrier) (heq : AEEqOnPlane η' η) :
    η' ∈ c.targetCarrier := by
  refine ⟨?_, ?_, fun d => ⟨?_, fun b => ?_⟩⟩
  · have hmp : MeasurePreserving (fun y : PlaneCoord => y + planeDir 0) volume volume :=
      measurePreserving_add_right volume (planeDir 0)
    have hshift : (fun y => η' (y + planeDir 0)) =ᵐ[volume] (fun y => η (y + planeDir 0)) :=
      hmp.quasiMeasurePreserving.ae_eq_comp heq
    filter_upwards [hshift, hη.1, heq] with y h1 h2 h3
    rw [h1, h2, ← h3]
  · filter_upwards [heq, hη.2.1] with y hy ha v
    rw [hy, ha v]
  · intro P i
    obtain ⟨G, hG⟩ := (hη.2.2 d).1 P i
    refine ⟨G, fun ab hab => ?_⟩
    have hcongr : (fun y => P.expr (fun z => η z (planeDir d)) y i) =ᵐ[volume.restrict P.region]
        (fun y => P.expr (fun z => η' z (planeDir d)) y i) := by
      filter_upwards [ae_restrict_of_ae heq] with y hy
      show P.expr (fun z => η z (planeDir d)) y i = P.expr (fun z => η' z (planeDir d)) y i
      simp only [FloerPatch.expr, hy]
    exact ⟨chartWeakDerivWord_congr_ae (chartDirectionWord ab) hcongr EventuallyEq.rfl
      (hG ab hab).1, (hG ab hab).2⟩
  · obtain ⟨G, hG, hfin⟩ := (hη.2.2 d).2 b
    refine ⟨G, fun i ab hab => ⟨?_, (hG i ab hab).2.1, (hG i ab hab).2.2⟩, hfin⟩
    have hmp : MeasurePreserving (reflectAt b) volume volume := by
      cases b with
      | true => simpa [reflectAt] using MeasurePreserving.id volume
      | false =>
        have hEq : reflectAt false = reflectLinear := by
          funext y; simp [reflectAt, reflectLinear]
        rw [hEq]
        exact reflectLinear.measurePreserving
    have hcomp : (fun y => η' (reflectAt b y)) =ᵐ[volume] (fun y => η (reflectAt b y)) :=
      hmp.quasiMeasurePreserving.ae_eq_comp heq
    have hcongr : (fun y => x.raw.tubeExpr b (c.tube b) (fun z => η z (planeDir d)) y i) =ᵐ[
        volume.restrict (endStrip c.cut)]
        (fun y => x.raw.tubeExpr b (c.tube b) (fun z => η' z (planeDir d)) y i) := by
      filter_upwards [ae_restrict_of_ae hcomp] with y hy
      simp only [FloerCylinderInput.tubeExpr, hy]
    exact chartWeakDerivWord_congr_ae (chartDirectionWord ab) hcongr EventuallyEq.rfl
      (hG i ab hab).1

private theorem complexAt_eq_of_J' {T : FloerTarget} {p₁ q₁ p₂ q₂ : FloerEnd T} {k : ℕ} {δ : ℝ}
    {R₁ R₂ : ℕ} (st₀ : FloerStage T p₁ q₁ k δ R₁) (st₁ : FloerStage T p₂ q₂ k δ R₂)
    {s₀ s₁ : ℝ} (hJ : st₀.path.J s₀ = st₁.path.J s₁) (a : T.M) :
    st₀.includeData.1.raw.complexAt s₀ a = st₁.includeData.1.raw.complexAt s₁ a := by
  funext y
  simp only [FloerCylinderInput.complexAt, FloerStage.includeData, hJ]
  rfl

private theorem fieldAt_eq_of_H' {T : FloerTarget} {p₁ q₁ p₂ q₂ : FloerEnd T} {k : ℕ} {δ : ℝ}
    {R₁ R₂ : ℕ} (st₀ : FloerStage T p₁ q₁ k δ R₁) (st₁ : FloerStage T p₂ q₂ k δ R₂)
    {s₀ s₁ t : ℝ} (hH : st₀.path.H s₀ = st₁.path.H s₁) (a : T.M) :
    st₀.includeData.1.raw.fieldAt (t, s₀) a = st₁.includeData.1.raw.fieldAt (t, s₁) a := by
  funext y
  simp only [FloerCylinderInput.fieldAt, FloerStage.includeData, hH]
  rfl

private theorem corrected_eq_of_J' {T : FloerTarget} {p₁ q₁ p₂ q₂ : FloerEnd T} {k : ℕ} {δ : ℝ}
    {R₁ R₂ : ℕ} (st₀ : FloerStage T p₁ q₁ k δ R₁) (st₁ : FloerStage T p₂ q₂ k δ R₂)
    (C₀ : FloerConnectionData st₀.includeData.1.raw)
    (C₁ : FloerConnectionData st₁.includeData.1.raw)
    {s₀ s₁ : ℝ} (hJ : st₀.path.J s₀ = st₁.path.J s₁) (a : T.M) {y : T.E}
    (hy : y ∈ (st₀.includeData.1.raw.localChart a).target) :
    C₀.corrected s₀ a y = C₁.corrected s₁ a y := by
  have hm : st₀.includeData.1.raw.metricAt s₀ a = st₁.includeData.1.raw.metricAt s₁ a := by
    funext z v w
    simp only [FloerCylinderInput.metricAt, FloerCylinderInput.floerMetric,
      FloerStage.includeData, hJ]
    rfl
  have hl : C₀.lc s₀ a y = C₁.lc s₁ a y := by
    ext u v
    refine FloerConnectionSection.Connection.connection_unique st₀.includeData.1.raw
      (FloerConnectionSection.Connection.gAt st₀.includeData.1.raw s₀ a y)
      (FloerConnectionSection.Connection.gAt_symm st₀.includeData.1.raw s₀ a hy)
      (fun _ hv => FloerConnectionSection.Connection.gAt_pos st₀.includeData.1.raw s₀ a hy hv)
      (fun u v => C₀.lc s₀ a y u v) (fun u v => C₁.lc s₁ a y u v)
      (C₀.symmetric s₀ a y hy) (C₁.symmetric s₁ a y hy) (fun u p' q' => ?_) u v
    simp only [← FloerConnectionSection.Connection.metricAt_eq st₀.includeData.1.raw s₀ a hy]
    rw [← C₀.metric s₀ a y hy, hm, ← C₁.metric s₁ a y hy]
    rfl
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  have h0 := FloerConnectionData.corrected_apply C₀ s₀ a y v w
  have h1 := FloerConnectionData.corrected_apply C₁ s₁ a y v w
  exact h0.trans ((by rw [complexAt_eq_of_J' st₀ st₁ hJ a, hl]; rfl : _ = _).trans h1.symm)

private theorem floerPrincipalTensor_cutoff {F : FloerCylinderInput} (C : FloerConnectionData F)
    (mode : FloerHamiltonianConvention) (a : F.target.M) (z : ℝ × ℝ) (y ξ : F.target.E)
    (du dξ : (ℝ × ℝ) →L[ℝ] F.target.E) (c dc : ℝ) :
    floerPrincipalTensor C mode a z y (c • ξ) du
        (c • dξ + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (dc • ξ)) =
      c • floerPrincipalTensor C mode a z y ξ du dξ +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (dc • ξ) := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [floerPrincipalTensor, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.smulRight_apply, _root_.map_smul]
  module

private theorem floerPrincipalValue_cutoff_axis {F : FloerCylinderInput} (C : FloerConnectionData F)
    (mode : FloerHamiltonianConvention) (a : F.target.M) (z : ℝ × ℝ) (ξ : F.target.E)
    (du dξ : (ℝ × ℝ) →L[ℝ] F.target.E) (c dc : ℝ) :
    floerPrincipalValue C mode a z (c • ξ) du
        (c • dξ + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (dc • ξ)) (0, 1) =
      c • floerPrincipalValue C mode a z ξ du dξ (0, 1) + ((1 / 2 : ℝ) * dc) • ξ := by
  unfold floerPrincipalValue
  dsimp only
  rw [floerPrincipalTensor_cutoff]
  have hr : cylinderRotation (0, 1) = (1, 0) := by
    change ((1 : ℝ), -(0 : ℝ)) = (1, 0); rw [neg_zero]
  simp only [cylinderProject, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, hr,
    map_add, _root_.map_smul, zero_smul, map_zero, add_zero, one_smul, smul_smul]
  module

private theorem floerPrincipalValue_cutoff_const {F : FloerCylinderInput}
    (C : FloerConnectionData F) (mode : FloerHamiltonianConvention) (a : F.target.M)
    (z : ℝ × ℝ) (ξ : F.target.E) (du dξ : (ℝ × ℝ) →L[ℝ] F.target.E) (c : ℝ) (v : ℝ × ℝ) :
    floerPrincipalValue C mode a z (c • ξ) du (c • dξ) v =
      c • floerPrincipalValue C mode a z ξ du dξ v := by
  have h := floerPrincipalTensor_cutoff C mode a z (F.localMap a z) ξ du dξ c 0
  have h0 : (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ((0 : ℝ) • ξ) = 0 := by
    refine ContinuousLinearMap.ext fun w => ?_
    simp
  rw [h0, add_zero, add_zero] at h
  unfold floerPrincipalValue
  dsimp only
  rw [h]
  simp only [cylinderProject, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, _root_.map_smul]
  module

private theorem floerPrincipalValue_zero {F : FloerCylinderInput} (C : FloerConnectionData F)
    (mode : FloerHamiltonianConvention) (a : F.target.M) (z : ℝ × ℝ)
    (du : (ℝ × ℝ) →L[ℝ] F.target.E) (v : ℝ × ℝ) :
    floerPrincipalValue C mode a z 0 du 0 v = 0 := by
  have h := floerPrincipalValue_cutoff_const C mode a z 0 du 0 0 v
  simpa using h

private theorem fderiv_comp_proj1 {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (y : PlaneCoord) :
    fderiv ℝ (fun z : PlaneCoord => g (z 1)) y (planeDir 0) = 0 ∧
    fderiv ℝ (fun z : PlaneCoord => g (z 1)) y (planeDir 1) = deriv g (y 1) := by
  have hg1 : HasDerivAt g (deriv g (y 1)) (y 1) :=
    (hg.differentiable (by simp) (y 1)).hasDerivAt
  have hd : HasFDerivAt (fun z : PlaneCoord => g (z 1))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv g (y 1))).comp
        (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ)) y :=
    hg1.hasFDerivAt.comp y (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).hasFDerivAt
  rw [hd.fderiv]
  simp [planeDir, EuclideanSpace.single_apply]

private theorem shifted_cutoff_formula_ball
    {T : FloerTarget} {p₀ q₀ p₁ q₁ : FloerEnd T} {k : ℕ} {δ : ℝ} {R₀ R₁ : ℕ}
    (st₀ : FloerStage T p₀ q₀ k δ R₀) (st₁ : FloerStage T p₁ q₁ k δ R₁)
    (shift : PlaneCoord) (hshift0 : shift 0 = 0)
    (C₀ : FloerConnectionData st₀.includeData.1.raw)
    (C₁ : FloerConnectionData st₁.includeData.1.raw)
    (ξ₀ : FloerAlong st₀.includeData.1.raw) (η₀ : FloerForms st₀.includeData.1.raw)
    (ξ₁ : FloerAlong st₁.includeData.1.raw) (η₁ : FloerForms st₁.includeData.1.raw)
    (hw₀ : FloerWeakEquation C₀ .trajectory ξ₀ η₀)
    (hw₁ : FloerWeakEquation C₁ .trajectory ξ₁ η₁)
    (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g)
    {z : PlaneCoord} {rad : ℝ} (hrad : 0 < rad)
    (hagree : ∀ y ∈ closedBall z rad,
      st₀.path.H (y 1) = st₁.path.H (y 1 + shift 1) ∧
      st₀.path.J (y 1) = st₁.path.J (y 1 + shift 1) ∧
      st₀.includeData.1.raw.liftMap y = st₁.includeData.1.raw.liftMap (y + shift))
    (hchart : closedBall z rad ⊆
      st₀.includeData.1.raw.liftMap ⁻¹'
        (st₀.includeData.1.raw.localChart (st₀.includeData.1.raw.liftMap z)).source)
    (hξ : ξ₀ =ᵐ[volume.restrict (ball z rad)] fun y => g (y 1) • ξ₁ (y + shift)) :
    ∀ᵐ y ∂(volume.restrict (ball z rad)),
      (η₀ y (planeDir 1) = g (y 1) • η₁ (y + shift) (planeDir 1) +
        ((1 / 2 : ℝ) * deriv g (y 1)) • ξ₁ (y + shift)) ∧
      (deriv g (y 1) = 0 → η₀ y = g (y 1) • η₁ (y + shift)) := by
  haveI := T.σ.manifold
  haveI := T.σ.finite
  let P_ref := (canonicalPatch st₀.includeData.1 z).1
  let n : ℕ := P_ref.dim
  let eE : T.E ≃L[ℝ] (Fin n → ℝ) := P_ref.frame
  have hbc : IsCompact (closure (ball z rad)) :=
    (isCompact_closedBall z rad).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
  have hbc1 : IsCompact (closure (ball (z + shift) rad)) :=
    (isCompact_closedBall (z + shift) rad).of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall
  have hcl : closure (ball z rad) ⊆ closedBall z rad := closure_ball_subset_closedBall
  have him : (fun y : PlaneCoord => y + shift) '' ball z rad = ball (z + shift) rad := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩
      rw [Metric.mem_ball] at hy ⊢; simpa [dist_eq_norm] using hy
    · intro hx
      refine ⟨x - shift, ?_, sub_add_cancel x shift⟩
      rw [Metric.mem_ball, dist_eq_norm] at hx ⊢
      rwa [show x - shift - z = x - (z + shift) by abel]
  let base : T.M := st₀.includeData.1.raw.liftMap z
  let P₀ : FloerPatch st₀.includeData.1.raw :=
    { base := base
      dim := n
      frame := eE
      region := ball z rad
      isOpen_region := isOpen_ball
      isCompact_closure := hbc
      inPatch := fun y hy => hchart (hcl hy) }
  let P₁ : FloerPatch st₁.includeData.1.raw :=
    { base := base
      dim := n
      frame := eE
      region := ball (z + shift) rad
      isOpen_region := isOpen_ball
      isCompact_closure := hbc1
      inPatch := fun x hx => by
        have hx' : x ∈ closedBall (z + shift) rad := closure_ball_subset_closedBall hx
        have hy_mem : x - shift ∈ closedBall z rad := by
          rw [Metric.mem_closedBall, dist_eq_norm] at hx' ⊢
          rwa [show x - shift - z = x - (z + shift) by abel]
        have heq := (hagree (x - shift) hy_mem).2.2
        rw [sub_add_cancel] at heq
        change st₁.includeData.1.raw.liftMap x ∈ _
        rw [← heq]
        exact hchart hy_mem }
  obtain ⟨⟨U₁, V₁, hjet₁⟩, hform₁⟩ := hw₁ P₁
  let U₀ : FloerColumns st₀.includeData.1.raw := fun d y => U₁ d (y + shift)
  let V_sh : FloerColumns st₀.includeData.1.raw := fun d y => V₁ d (y + shift)
  let V₀ : FloerColumns st₀.includeData.1.raw := fun d y =>
    g (y 1) • V_sh d y +
      if d = 1 then deriv g (y 1) • P₀.vCoord (fun w => ξ₁ (w + shift)) y else 0
  have hU₀ : P₀.WeakColumns P₀.uCoord U₀ := by
    intro d i
    have h1 : chartWeakDeriv ((fun y : PlaneCoord => y + shift) '' ball z rad) (planeDir d)
        (fun y => eE (P₁.uCoord y) i) (fun y => eE (U₁ d y) i) := by
      rw [him]; exact hjet₁.1 d i
    have hsh := chartWeakDeriv_comp_add_right h1
    refine chartWeakDeriv_congr_ae ?_ EventuallyEq.rfl hsh
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
    have heq := (hagree y (ball_subset_closedBall hy)).2.2
    show eE (st₁.includeData.1.raw.localChart base (st₁.includeData.1.raw.liftMap (y + shift))) i =
      eE (st₀.includeData.1.raw.localChart base (st₀.includeData.1.raw.liftMap y)) i
    rw [← heq]
    rfl
  have hV_sh : P₀.WeakColumns (P₀.vCoord (fun w => ξ₁ (w + shift))) V_sh := by
    intro d i
    have h1 : chartWeakDeriv ((fun y : PlaneCoord => y + shift) '' ball z rad) (planeDir d)
        (fun y => eE (P₁.vCoord ξ₁ y) i) (fun y => eE (V₁ d y) i) := by
      rw [him]; exact hjet₁.2 d i
    have hsh := chartWeakDeriv_comp_add_right h1
    refine chartWeakDeriv_congr_ae ?_ EventuallyEq.rfl hsh
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
    have heq := (hagree y (ball_subset_closedBall hy)).2.2
    show eE (st₁.includeData.1.raw.toCoords base (st₁.includeData.1.raw.liftMap (y + shift))
        (ξ₁ (y + shift))) i =
      eE (st₀.includeData.1.raw.toCoords base (st₀.includeData.1.raw.liftMap y) (ξ₁ (y + shift))) i
    rw [← heq]
    rfl
  have hV₀ : P₀.WeakColumns (P₀.vCoord ξ₀) V₀ := by
    intro d i
    have ha : ∀ r : ℕ, ContDiffOn ℝ r (fun y : PlaneCoord => g (y 1)) (ball z rad) := fun r =>
      ((contDiff_infty.mp hg r).comp
        (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff).contDiffOn
    have hwm := weakMultiplier (ball z rad) isOpen_ball (planeDir d)
      (fun y => g (y 1)) (fun y => eE (P₀.vCoord (fun w => ξ₁ (w + shift)) y) i)
      (fun y => eE (V_sh d y) i) ha (hV_sh d i)
    refine chartWeakDeriv_congr_ae ?_ ?_ hwm
    · filter_upwards [hξ] with y hy
      show g (y 1) * eE (P₀.vCoord (fun w => ξ₁ (w + shift)) y) i = eE (P₀.vCoord ξ₀ y) i
      simp only [FloerPatch.vCoord, hy, _root_.map_smul, Pi.smul_apply, smul_eq_mul]
    · filter_upwards with y
      have hfd := fderiv_comp_proj1 hg y
      fin_cases d
      · dsimp only [P₀]
        simp only [Fin.zero_eta, Fin.isValue, hfd.1, mul_zero, add_zero, V₀,
          show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte, _root_.map_smul, Pi.smul_apply, smul_eq_mul]
        rfl
      · simp only [Fin.mk_one, Fin.isValue, hfd.2, V₀, ↓reduceIte, map_add, _root_.map_smul,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        dsimp only [P₀]
        rw [mul_comm (deriv g (y 1))]
        rfl
  have h0_ae := (hw₀ P₀).2 U₀ V₀ ⟨hU₀, hV₀⟩
  have h1_ae_sh : ∀ᵐ y ∂(volume.restrict (ball z rad)), ∀ v : PlaneCoord,
      st₁.includeData.1.raw.toCoords base (st₁.includeData.1.raw.liftMap (y + shift))
          (η₁ (y + shift) v) =
        floerPrincipalValue C₁ .trajectory base (floerTS (y + shift))
          (P₁.vCoord ξ₁ (y + shift))
          (FloerColumns.atPoint (F := st₁.includeData.1.raw) U₁ (y + shift))
          (FloerColumns.atPoint (F := st₁.includeData.1.raw) V₁ (y + shift)) (floerTS v) := by
    have hmp : MeasurePreserving (fun y : PlaneCoord => y + shift) volume volume :=
      measurePreserving_add_right volume shift
    have hpre : (fun y : PlaneCoord => y + shift) ⁻¹' (ball (z + shift) rad) = ball z rad := by
      rw [← him, Set.preimage_image_eq _ (add_left_injective shift)]
    have hres : MeasurePreserving (fun y : PlaneCoord => y + shift)
        (volume.restrict (ball z rad)) (volume.restrict (ball (z + shift) rad)) := by
      rw [← hpre]
      exact hmp.restrict_preimage isOpen_ball.measurableSet
    exact hres.quasiMeasurePreserving.ae (hform₁ U₁ V₁ hjet₁)
  filter_upwards [h0_ae, h1_ae_sh, hξ, ae_restrict_mem isOpen_ball.measurableSet] with y hy0 hy1 hξy hy
  have hy_cl : y ∈ closedBall z rad := ball_subset_closedBall hy
  obtain ⟨hH, hJ, hu⟩ := hagree y hy_cl
  have hmem_src : st₀.includeData.1.raw.liftMap y ∈
      (st₀.includeData.1.raw.localChart base).source := hchart hy_cl
  have hmem_tgt : st₀.includeData.1.raw.localChart base (st₀.includeData.1.raw.liftMap y) ∈
      (st₀.includeData.1.raw.localChart base).target :=
    (st₀.includeData.1.raw.localChart base).map_source hmem_src
  have hmem_chart : st₀.includeData.1.raw.liftMap y ∈ (chartAt T.B base).source := by
    rwa [show st₀.includeData.1.raw.localChart base = extChartAt T.I base from rfl,
      extChartAt_source] at hmem_src
  have hcorr := corrected_eq_of_J' st₀ st₁ C₀ C₁ hJ base hmem_tgt
  have hcx := complexAt_eq_of_J' st₀ st₁ hJ base
  have hfld := fieldAt_eq_of_H' st₀ st₁ hH base (t := y 0)
  have hts_sh : floerTS (y + shift) = (y 0, y 1 + shift 1) := by
    simp [floerTS, hshift0]
  have huc : st₀.includeData.1.raw.localMap base (y 0, y 1) =
      st₁.includeData.1.raw.localMap base (y 0, y 1 + shift 1) := by
    have h1 : st₁.includeData.1.raw.localMap base (y 0, y 1 + shift 1) =
        st₁.includeData.1.raw.localChart base (st₁.includeData.1.raw.liftMap (y + shift)) := by
      simp [FloerCylinderInput.localMap, FloerCylinderInput.liftMap, FloerCylinderMap.outward,
        hshift0]
    rw [h1, ← hu]; rfl
  have htor : C₀.torsion (y 1) base (st₀.includeData.1.raw.localMap base (y 0, y 1)) =
      C₁.torsion (y 1 + shift 1) base (st₀.includeData.1.raw.localMap base (y 0, y 1)) := by
    ext a' b'
    have h0 := FloerConnectionData.torsion_apply C₀ (y 1) base
      (st₀.includeData.1.raw.localMap base (y 0, y 1)) a' b'
    have h1 := FloerConnectionData.torsion_apply C₁ (y 1 + shift 1) base
      (st₀.includeData.1.raw.localMap base (y 0, y 1)) a' b'
    have hloc : st₀.includeData.1.raw.localMap base (y 0, y 1) =
        st₀.includeData.1.raw.localChart base (st₀.includeData.1.raw.liftMap y) := rfl
    refine h0.trans ?_
    rw [hloc, hcorr, ← hloc]
    exact h1.symm
  have hval_eq : ∀ (ξv : T.E) (duv dξv : (ℝ × ℝ) →L[ℝ] T.E) (w : ℝ × ℝ),
      floerPrincipalValue C₀ .trajectory base (floerTS y) ξv duv dξv w =
        floerPrincipalValue C₁ .trajectory base (floerTS (y + shift)) ξv duv dξv w := by
    intro ξv duv dξv w
    unfold floerPrincipalValue floerPrincipalTensor
    rw [hts_sh]
    dsimp only [floerTS]
    rw [← huc, hcx, hfld, htor,
      show st₀.includeData.1.raw.localMap base (y 0, y 1) =
        st₀.includeData.1.raw.localChart base (st₀.includeData.1.raw.liftMap y) from rfl,
      hcorr]
    rfl
  have hv_sh : P₀.vCoord (fun w => ξ₁ (w + shift)) y = P₁.vCoord ξ₁ (y + shift) := by
    show st₀.includeData.1.raw.toCoords base (st₀.includeData.1.raw.liftMap y) (ξ₁ (y + shift)) =
      st₁.includeData.1.raw.toCoords base (st₁.includeData.1.raw.liftMap (y + shift)) (ξ₁ (y + shift))
    rw [← hu]; rfl
  have hV0_at : FloerColumns.atPoint (F := st₀.includeData.1.raw) V₀ y =
      g (y 1) • FloerColumns.atPoint (F := st₁.includeData.1.raw) V₁ (y + shift) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          (deriv g (y 1) • P₁.vCoord ξ₁ (y + shift)) := by
    have hV0_0 : V₀ 0 y = g (y 1) • V₁ 0 (y + shift) := by
      simp only [V₀, V_sh, show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte, add_zero]
    have hV0_1 : V₀ 1 y =
        g (y 1) • V₁ 1 (y + shift) + deriv g (y 1) • P₁.vCoord ξ₁ (y + shift) := by
      simp only [V₀, V_sh, hv_sh, ↓reduceIte]
    refine ContinuousLinearMap.ext fun w => ?_
    change w.1 • V₀ 0 y + w.2 • V₀ 1 y =
      g (y 1) • (w.1 • V₁ 0 (y + shift) + w.2 • V₁ 1 (y + shift)) +
        w.2 • (deriv g (y 1) • P₁.vCoord ξ₁ (y + shift))
    rw [hV0_0, hV0_1]
    simp only [smul_add, smul_smul]
    rw [mul_comm w.1 (g (y 1)), mul_comm w.2 (g (y 1)), add_assoc]
  have hU0_at : FloerColumns.atPoint (F := st₀.includeData.1.raw) U₀ y =
      FloerColumns.atPoint (F := st₁.includeData.1.raw) U₁ (y + shift) := rfl
  have hv0_eq : P₀.vCoord ξ₀ y = g (y 1) • P₁.vCoord ξ₁ (y + shift) := by
    show st₀.includeData.1.raw.toCoords base (st₀.includeData.1.raw.liftMap y) (ξ₀ y) =
      g (y 1) • P₁.vCoord ξ₁ (y + shift)
    rw [hξy, _root_.map_smul, ← hv_sh]
    rfl
  constructor
  · have hstep := hy0 (planeDir 1)
    dsimp only [P₀] at hstep
    rw [hv0_eq, hU0_at, hV0_at, floerTS_axis, floerPrincipalValue_cutoff_axis, hval_eq,
      ← floerTS_axis, ← hy1 (planeDir 1)] at hstep
    have hto1 : st₁.includeData.1.raw.toCoords base (st₁.includeData.1.raw.liftMap (y + shift))
        (η₁ (y + shift) (planeDir 1)) =
        st₀.includeData.1.raw.toCoords base (st₀.includeData.1.raw.liftMap y)
          (η₁ (y + shift) (planeDir 1)) := by
      rw [← hu]; rfl
    have hto2 : P₁.vCoord ξ₁ (y + shift) =
        st₀.includeData.1.raw.toCoords base (st₀.includeData.1.raw.liftMap y) (ξ₁ (y + shift)) := by
      rw [← hv_sh]; rfl
    rw [hto1, hto2, ← _root_.map_smul, ← _root_.map_smul, ← map_add] at hstep
    have hfc := congrArg (st₀.includeData.1.raw.fromCoords base
      (st₀.includeData.1.raw.localChart base (st₀.includeData.1.raw.liftMap y))) hstep
    have hinv1 := FloerConnectionSection.Connection.fromCoords_toCoords st₀.includeData.1.raw
      base hmem_chart ((η₀ y) (planeDir 1))
    have hinv2 := FloerConnectionSection.Connection.fromCoords_toCoords st₀.includeData.1.raw
      base hmem_chart (g (y 1) • (η₁ (y + shift)) (planeDir 1) +
        ((1 / 2 : ℝ) * deriv g (y 1)) • ξ₁ (y + shift))
    exact hinv1.symm.trans (hfc.trans hinv2)
  · intro hdg
    refine ContinuousLinearMap.ext fun v => ?_
    have hstep := hy0 v
    dsimp only [P₀] at hstep
    have h0sr : (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ((0 : ℝ) • P₁.vCoord ξ₁ (y + shift)) = 0 := by
      refine ContinuousLinearMap.ext fun w => ?_
      simp
    rw [hv0_eq, hU0_at, hV0_at, hdg, h0sr, add_zero,
      floerPrincipalValue_cutoff_const, hval_eq, ← hy1 v] at hstep
    have hto1 : st₁.includeData.1.raw.toCoords base (st₁.includeData.1.raw.liftMap (y + shift))
        (η₁ (y + shift) v) =
        st₀.includeData.1.raw.toCoords base (st₀.includeData.1.raw.liftMap y)
          (η₁ (y + shift) v) := by
      rw [← hu]; rfl
    rw [hto1, ← _root_.map_smul] at hstep
    have hfc := congrArg (st₀.includeData.1.raw.fromCoords base
      (st₀.includeData.1.raw.localChart base (st₀.includeData.1.raw.liftMap y))) hstep
    have hinv1 := FloerConnectionSection.Connection.fromCoords_toCoords st₀.includeData.1.raw
      base hmem_chart ((η₀ y) v)
    have hinv2 := FloerConnectionSection.Connection.fromCoords_toCoords st₀.includeData.1.raw
      base hmem_chart (g (y 1) • (η₁ (y + shift)) v)
    exact hinv1.symm.trans (hfc.trans hinv2)

private theorem ae_zero_of_xi_ae_zero_ball
    {T : FloerTarget} {p₀ q₀ : FloerEnd T} {k : ℕ} {δ : ℝ} {R₀ : ℕ}
    (st₀ : FloerStage T p₀ q₀ k δ R₀)
    (C₀ : FloerConnectionData st₀.includeData.1.raw)
    (ξ₀ : FloerAlong st₀.includeData.1.raw) (η₀ : FloerForms st₀.includeData.1.raw)
    (hw₀ : FloerWeakEquation C₀ .trajectory ξ₀ η₀)
    {z : PlaneCoord} {rad : ℝ}
    (hchart : closedBall z rad ⊆
      st₀.includeData.1.raw.liftMap ⁻¹'
        (st₀.includeData.1.raw.localChart (st₀.includeData.1.raw.liftMap z)).source)
    (hξ : ξ₀ =ᵐ[volume.restrict (ball z rad)] (fun _ => 0)) :
    ∀ᵐ y ∂(volume.restrict (ball z rad)), η₀ y = 0 := by
  haveI := T.σ.manifold
  haveI := T.σ.finite
  let P_ref := (canonicalPatch st₀.includeData.1 z).1
  let n : ℕ := P_ref.dim
  let eE : T.E ≃L[ℝ] (Fin n → ℝ) := P_ref.frame
  have hbc : IsCompact (closure (ball z rad)) :=
    (isCompact_closedBall z rad).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
  let base : T.M := st₀.includeData.1.raw.liftMap z
  let P₀ : FloerPatch st₀.includeData.1.raw :=
    { base := base
      dim := n
      frame := eE
      region := ball z rad
      isOpen_region := isOpen_ball
      isCompact_closure := hbc
      inPatch := fun y hy => hchart (closure_ball_subset_closedBall hy) }
  obtain ⟨⟨U₀, _, hU₀, _⟩, hform₀⟩ := hw₀ P₀
  let V₀ : FloerColumns st₀.includeData.1.raw := fun _ _ => 0
  have hV₀ : P₀.WeakColumns (P₀.vCoord ξ₀) V₀ := by
    intro d i
    have h0 : chartWeakDeriv (ball z rad) (planeDir d) (fun _ => (0 : ℝ)) (fun _ => 0) := by
      refine ⟨locallyIntegrableOn_const 0, locallyIntegrableOn_const 0, fun φ _ => ?_⟩
      simp
    refine chartWeakDeriv_congr_ae ?_ (EventuallyEq.of_eq (by funext x; simp [P₀, V₀])) h0
    filter_upwards [hξ] with y hy
    show (0 : ℝ) = eE (P₀.vCoord ξ₀ y) i
    simp [FloerPatch.vCoord, hy]
  have h0_ae := hform₀ U₀ V₀ ⟨hU₀, hV₀⟩
  filter_upwards [h0_ae, hξ, ae_restrict_mem isOpen_ball.measurableSet] with y hy0 hξy hy
  have hy_cl : y ∈ closedBall z rad := ball_subset_closedBall hy
  have hmem_src : st₀.includeData.1.raw.liftMap y ∈
      (st₀.includeData.1.raw.localChart base).source := hchart hy_cl
  have hmem_chart : st₀.includeData.1.raw.liftMap y ∈ (chartAt T.B base).source := by
    rwa [show st₀.includeData.1.raw.localChart base = extChartAt T.I base from rfl,
      extChartAt_source] at hmem_src
  refine ContinuousLinearMap.ext fun v => ?_
  have hstep := hy0 v
  dsimp only [P₀] at hstep
  have hvc : P₀.vCoord ξ₀ y = 0 := by simp [FloerPatch.vCoord, hξy]
  have hV0_at : FloerColumns.atPoint (F := st₀.includeData.1.raw) V₀ y = 0 := by
    refine ContinuousLinearMap.ext fun w => ?_
    simp [FloerColumns.atPoint, V₀]
  rw [hvc, hV0_at, floerPrincipalValue_zero] at hstep
  have hfc := congrArg (st₀.includeData.1.raw.fromCoords base
    (st₀.includeData.1.raw.localChart base (st₀.includeData.1.raw.liftMap y))) hstep
  have hinv := FloerConnectionSection.Connection.fromCoords_toCoords st₀.includeData.1.raw
    base hmem_chart ((η₀ y) v)
  rw [map_zero] at hfc
  exact hinv.symm.trans hfc

private theorem deriv_floerCut_eq_zero_of_lt_one {x : ℝ} (hx : x < 1) :
    deriv floerCut x = 0 := by
  have h : floerCut =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact floerCut_zero_of_le_one hy.le
  rw [h.deriv_eq, deriv_const]

private theorem deriv_floerCut_eq_zero_of_two_lt {x : ℝ} (hx : 2 < x) :
    deriv floerCut x = 0 := by
  have h : floerCut =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact floerCut_one_of_two_le hy.le
  rw [h.deriv_eq, deriv_const]

private theorem deriv_floerCut_neg (x : ℝ) :
    deriv (fun s : ℝ => floerCut (-s)) x = -(deriv floerCut (-x)) := by
  have h1 : HasDerivAt (fun s : ℝ => -s) (-1) x := hasDerivAt_neg x
  have h2 : HasDerivAt floerCut (deriv floerCut (-x)) (-x) :=
    (contDiff_floerCut.differentiable (by simp) (-x)).hasDerivAt
  have h3 := h2.comp x h1
  simpa [mul_neg, mul_one] using h3.deriv

private theorem exists_chart_ball {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R : ℕ}
    (st : FloerStage T p q k δ R) {U : Set PlaneCoord} (hU : IsOpen U) {z : PlaneCoord} (hz : z ∈ U) :
    ∃ rad : ℝ, 0 < rad ∧ closedBall z rad ⊆ U ∧
      closedBall z rad ⊆
        st.includeData.1.raw.liftMap ⁻¹'
          (st.includeData.1.raw.localChart (st.includeData.1.raw.liftMap z)).source := by
  haveI := T.σ.manifold
  have hcont : Continuous (st.includeData.1.raw.liftMap : PlaneCoord → T.M) := by
    have hq : Continuous (fun y : PlaneCoord => ((y 0 : FloerTime), y 1)) :=
      (QuotientAddGroup.continuous_mk.comp
        (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).prod_mk
        (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
    exact st.map.u.continuous.comp hq
  let base : T.M := st.includeData.1.raw.liftMap z
  have hopen_src : IsOpen ((st.includeData.1.raw.liftMap : PlaneCoord → T.M) ⁻¹'
      (extChartAt T.I base).source) :=
    (isOpen_extChartAt_source (I := T.I) base).preimage hcont
  have hz_src : z ∈ (st.includeData.1.raw.liftMap : PlaneCoord → T.M) ⁻¹'
      (extChartAt T.I base).source :=
    mem_extChartAt_source (I := T.I) base
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hU.inter hopen_src) z ⟨hz, hz_src⟩
  refine ⟨ε / 2, by linarith, ?_, ?_⟩
  · exact (closedBall_subset_ball (by linarith)).trans (hball.trans Set.inter_subset_left)
  · exact (closedBall_subset_ball (by linarith)).trans (hball.trans Set.inter_subset_right)

private theorem defect_ae_formula
    {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    (A : FloerTube q)
    (C₁ : FloerCompactStabilization m₁) (C₂ : FloerCompactStabilization m₂)
    (x : stabilizedKernel m₁.op C₁.L × stabilizedKernel m₂.op C₂.L)
    {ξ₁ : FloerAlong m₁.stage.includeData.1.raw}
    {ξ₂ : FloerAlong m₂.stage.includeData.1.raw}
    (hξ₁ : m₁.src.rel (x.1 : Aux C₁.n × m₁.W).2 ξ₁)
    (hξ₂ : m₂.src.rel (x.2 : Aux C₂.n × m₂.W).2 ξ₂)
    {ηL₁ : FloerForms m₁.stage.includeData.1.raw}
    {ηL₂ : FloerForms m₂.stage.includeData.1.raw}
    (hηL₁ : m₁.tgt.rel (C₁.L (x.1 : Aux C₁.n × m₁.W).1) ηL₁)
    (hηL₂ : m₂.tgt.rel (C₂.L (x.2 : Aux C₂.n × m₂.W).1) ηL₂)
    {R₁ R₂ : ℝ}
    (hR₁ : ∀ y : PlaneCoord, R₁ ≤ |y 1| → ηL₁ y = 0)
    (hR₂ : ∀ y : PlaneCoord, R₂ ≤ |y 1| → ηL₂ y = 0)
    {L : ℝ} {d : FloerGluingDiagram m₁ m₂}
    (hpre : d.IsPregluing A L) (hL : max R₁ R₂ + 3 ≤ L)
    {L₃ : Aux (C₁.n + C₂.n) →ₗ[ℝ] d.glued.Y}
    {e : (Aux C₁.n × Aux C₂.n) ≃ₗ[ℝ] Aux (C₁.n + C₂.n)}
    (hstab : IsGluedStab d C₁ C₂ L₃ e) :
    ∃ η : PlaneCoord → (PlaneCoord →L[ℝ] T.E),
      d.glued.tgt.rel (stabilizedValue d.glued.op L₃ (d.preglueKernel e C₁.L C₂.L x)) η ∧
      (∀ y : PlaneCoord, 2 < |y 1| → η y = 0) ∧
      ∀ᵐ y ∂(volume.restrict neckOpenBox),
        neckTubeExpr d A η y =
          ((1 / 2 : ℝ) * deriv floerCut (y 1)) •
            m₁.stage.includeData.1.raw.tubeExpr false A ξ₁ (reflectShift L y) +
          (-(1 / 2 : ℝ) * deriv floerCut (-(y 1))) •
            m₂.stage.includeData.1.raw.tubeExpr true A ξ₂ (y + !₂[0, L]) := by
  let a₁ := (x.1 : Aux C₁.n × m₁.W).1
  let w₁ := (x.1 : Aux C₁.n × m₁.W).2
  let a₂ := (x.2 : Aux C₂.n × m₂.W).1
  let w₂ := (x.2 : Aux C₂.n × m₂.W).2
  have hker₁ : m₁.op w₁ = -(C₁.L a₁) := by
    have h : C₁.L a₁ + m₁.op w₁ = 0 := x.1.property
    exact eq_neg_of_add_eq_zero_right h
  have hker₂ : m₂.op w₂ = -(C₂.L a₂) := by
    have h : C₂.L a₂ + m₂.op w₂ = 0 := x.2.property
    exact eq_neg_of_add_eq_zero_right h
  have hηD₁ : m₁.tgt.rel (m₁.op w₁) (-ηL₁) := by
    rw [hker₁]
    simpa only [neg_one_smul] using m₁.tgt.isRealization.rel_smul (-1) _ _ hηL₁
  have hηD₂ : m₂.tgt.rel (m₂.op w₂) (-ηL₂) := by
    rw [hker₂]
    simpa only [neg_one_smul] using m₂.tgt.isRealization.rel_smul (-1) _ _ hηL₂
  obtain ⟨ξ₃, hξ₃_rel, hξ₃_ae⟩ := d.preglue_rep w₁ w₂ ξ₁ ξ₂ hξ₁ hξ₂
  obtain ⟨ηL₃, hηL₃_rel, hηL₃_ae⟩ := hstab.2.2 a₁ a₂ ηL₁ ηL₂ hηL₁ hηL₂
  obtain ⟨ηD₃, hηD₃_rel⟩ := d.glued.tgt.isRealization.exists_rep (d.glued.op (d.preglue (w₁, w₂)))
  let ηD₃' : PlaneCoord → (PlaneCoord →L[ℝ] T.E) := ηD₃
  let η_raw : PlaneCoord → (PlaneCoord →L[ℝ] T.E) := fun y => ηL₃ y + ηD₃' y
  have hη_raw_rel :
      d.glued.tgt.rel (stabilizedValue d.glued.op L₃ (d.preglueKernel e C₁.L C₂.L x)) η_raw := by
    show d.glued.tgt.rel (L₃ (e.toLinearMap (a₁, a₂)) + d.glued.op (d.preglue (w₁, w₂)))
      (ηL₃ + ηD₃')
    exact d.glued.tgt.isRealization.rel_add _ _ _ _ hηL₃_rel hηD₃_rel
  obtain ⟨C_g⟩ := d.glued.models.1
  obtain ⟨C_m₁⟩ := m₁.models.1
  obtain ⟨C_m₂⟩ := m₂.models.1
  have hw_g : FloerWeakEquation C_g .trajectory ξ₃ ηD₃ := d.glued.models.weak C_g hξ₃_rel hηD₃_rel
  have hw₁ : FloerWeakEquation C_m₁ .trajectory ξ₁ (-ηL₁) := m₁.models.weak C_m₁ hξ₁ hηD₁
  have hw₂ : FloerWeakEquation C_m₂ .trajectory ξ₂ (-ηL₂) := m₂.models.weak C_m₂ hξ₂ hηD₂
  rcases hpre with ⟨hshift_eq, _, _, hHJ_pos, hHJ_neg, hmap_pos, hmap_neg, _⟩
  have hshift_neg : -d.shift = !₂[0, L] := by
    rw [hshift_eq]; ext i; fin_cases i <;> simp
  -- Positive half-plane `y 1 > 1`
  have hUpos_open : IsOpen {y : PlaneCoord | 1 < y 1} :=
    isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
  have hpos_ae : ∀ᵐ y ∂(volume.restrict {y : PlaneCoord | 1 < y 1}),
      (ηD₃ y (planeDir 1) = floerCut (y 1) • (-ηL₁) (y + d.shift) (planeDir 1) +
        ((1 / 2 : ℝ) * deriv floerCut (y 1)) • ξ₁ (y + d.shift)) ∧
      (deriv floerCut (y 1) = 0 → ηD₃ y = floerCut (y 1) • (-ηL₁) (y + d.shift)) := by
    refine ae_restrict_of_local_ball hUpos_open fun z hz => ?_
    obtain ⟨rad, hrad, hsubU, hchart⟩ := exists_chart_ball d.glued.stage hUpos_open hz
    refine ⟨rad, hrad, ball_subset_closedBall.trans hsubU, ?_⟩
    refine shifted_cutoff_formula_ball d.glued.stage m₁.stage d.shift (by simp [hshift_eq])
      C_g C_m₁ ξ₃ ηD₃ ξ₁ (-ηL₁) hw_g hw₁ floerCut contDiff_floerCut hrad ?_ hchart ?_
    · intro y hy
      have hy1 : 1 < y 1 := hsubU hy
      have hsh1 : y 1 + d.shift 1 = y 1 - L := by simp [hshift_eq, sub_eq_add_neg]
      rw [hsh1]
      refine ⟨(hHJ_pos (y 1) (by linarith)).1, (hHJ_pos (y 1) (by linarith)).2, ?_⟩
      change d.glued.stage.map.u ((y 0 : FloerTime), y 1) =
        m₁.stage.map.u (((y + d.shift) 0 : FloerTime), (y + d.shift) 1)
      have h0 : (y + d.shift) 0 = y 0 := by simp [hshift_eq]
      have h1 : (y + d.shift) 1 = y 1 - L := by simp [hshift_eq, sub_eq_add_neg]
      rw [h0, h1]
      exact hmap_pos (y 0 : FloerTime) (y 1) hy1.le
    · filter_upwards [ae_restrict_of_ae hξ₃_ae, ae_restrict_mem isOpen_ball.measurableSet] with y hy hyB
      have hy1 : 1 < y 1 := hsubU (ball_subset_closedBall hyB)
      rw [hy, floerCut_zero_of_le_one (show -(y 1) ≤ 1 by linarith), zero_smul, add_zero]
  -- Negative half-plane `y 1 < -1`
  have hUneg_open : IsOpen {y : PlaneCoord | y 1 < -1} :=
    isOpen_lt (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous continuous_const
  have hneg_ae : ∀ᵐ y ∂(volume.restrict {y : PlaneCoord | y 1 < -1}),
      (ηD₃ y (planeDir 1) = floerCut (-(y 1)) • (-ηL₂) (y + (-d.shift)) (planeDir 1) +
        ((1 / 2 : ℝ) * deriv (fun s : ℝ => floerCut (-s)) (y 1)) • ξ₂ (y + (-d.shift))) ∧
      (deriv (fun s : ℝ => floerCut (-s)) (y 1) = 0 →
        ηD₃ y = floerCut (-(y 1)) • (-ηL₂) (y + (-d.shift))) := by
    refine ae_restrict_of_local_ball hUneg_open fun z hz => ?_
    obtain ⟨rad, hrad, hsubU, hchart⟩ := exists_chart_ball d.glued.stage hUneg_open hz
    refine ⟨rad, hrad, ball_subset_closedBall.trans hsubU, ?_⟩
    refine shifted_cutoff_formula_ball d.glued.stage m₂.stage (-d.shift) (by rw [hshift_neg]; simp)
      C_g C_m₂ ξ₃ ηD₃ ξ₂ (-ηL₂) hw_g hw₂ (fun s => floerCut (-s))
      (contDiff_floerCut.comp contDiff_neg) hrad ?_ hchart ?_
    · intro y hy
      have hy1 : y 1 < -1 := hsubU hy
      have hsh1 : y 1 + (-d.shift) 1 = y 1 + L := by rw [hshift_neg]; simp
      rw [hsh1]
      refine ⟨(hHJ_neg (y 1) (by linarith)).1, (hHJ_neg (y 1) (by linarith)).2, ?_⟩
      change d.glued.stage.map.u ((y 0 : FloerTime), y 1) =
        m₂.stage.map.u (((y + (-d.shift)) 0 : FloerTime), (y + (-d.shift)) 1)
      have h0 : (y + (-d.shift)) 0 = y 0 := by rw [hshift_neg]; simp
      have h1 : (y + (-d.shift)) 1 = y 1 + L := by rw [hshift_neg]; simp
      rw [h0, h1]
      exact hmap_neg (y 0 : FloerTime) (y 1) hy1.le
    · filter_upwards [ae_restrict_of_ae hξ₃_ae, ae_restrict_mem isOpen_ball.measurableSet] with y hy hyB
      have hy1 : y 1 < -1 := hsubU (ball_subset_closedBall hyB)
      rw [hy, floerCut_zero_of_le_one (show y 1 ≤ 1 by linarith), zero_smul, zero_add, sub_eq_add_neg]
  -- Middle strip `|y 1| < 1`
  have hUmid_open : IsOpen {y : PlaneCoord | |y 1| < 1} :=
    isOpen_lt (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.abs continuous_const
  have hmid_ae : ∀ᵐ y ∂(volume.restrict {y : PlaneCoord | |y 1| < 1}), ηD₃ y = 0 := by
    refine ae_restrict_of_local_ball hUmid_open fun z hz => ?_
    obtain ⟨rad, hrad, hsubU, hchart⟩ := exists_chart_ball d.glued.stage hUmid_open hz
    refine ⟨rad, hrad, ball_subset_closedBall.trans hsubU, ?_⟩
    refine ae_zero_of_xi_ae_zero_ball d.glued.stage C_g ξ₃ ηD₃ hw_g hchart ?_
    filter_upwards [ae_restrict_of_ae hξ₃_ae, ae_restrict_mem isOpen_ball.measurableSet] with y hy hyB
    have habs : |y 1| < 1 := hsubU (ball_subset_closedBall hyB)
    have hlt := abs_lt.mp habs
    rw [hy, floerCut_zero_of_le_one (by linarith), floerCut_zero_of_le_one (by linarith)]
    simp
  -- Vanishing of `η_raw` a.e. on `2 < |y 1|`
  have houter_ae : ∀ᵐ y ∂volume, 2 < |y 1| → η_raw y = 0 := by
    have hpos_v := (ae_restrict_iff' hUpos_open.measurableSet).mp hpos_ae
    have hneg_v := (ae_restrict_iff' hUneg_open.measurableSet).mp hneg_ae
    filter_upwards [hpos_v, hneg_v, hηL₃_ae] with y hpy hny hLy h2
    rcases lt_or_gt_of_ne (by intro h0; rw [h0, abs_zero] at h2; linarith : y 1 ≠ 0) with hlt | hgt
    · have hy_neg : y 1 < -2 := by rw [abs_of_neg hlt] at h2; linarith
      have hdg : deriv (fun s : ℝ => floerCut (-s)) (y 1) = 0 := by
        rw [deriv_floerCut_neg, deriv_floerCut_eq_zero_of_two_lt (by linarith), neg_zero]
      have hD := (hny (by linarith)).2 hdg
      rw [floerCut_one_of_two_le (by linarith), one_smul] at hD
      have hL_eq : ηL₃ y = ηL₂ (y - d.shift) := by
        rw [hLy, floerCut_zero_of_le_one (by linarith), floerCut_one_of_two_le (by linarith)]
        simp
      have hD' : ηD₃' y = -ηL₂ (y - d.shift) := by
        simpa only [ηD₃', ← sub_eq_add_neg, Pi.neg_apply] using hD
      show ηL₃ y + ηD₃' y = 0
      rw [hL_eq, hD', add_neg_cancel]
    · have hy_pos : 2 < y 1 := by rw [abs_of_pos hgt] at h2; linarith
      have hdg : deriv floerCut (y 1) = 0 := deriv_floerCut_eq_zero_of_two_lt hy_pos
      have hD := (hpy (by linarith)).2 hdg
      rw [floerCut_one_of_two_le (by linarith), one_smul] at hD
      have hL_eq : ηL₃ y = ηL₁ (y + d.shift) := by
        rw [hLy, floerCut_one_of_two_le (by linarith), floerCut_zero_of_le_one (by linarith)]
        simp
      have hD' : ηD₃' y = -ηL₁ (y + d.shift) := by
        simpa only [ηD₃', Pi.neg_apply] using hD
      show ηL₃ y + ηD₃' y = 0
      rw [hL_eq, hD', add_neg_cancel]
  -- Define `η` by zeroing out `2 < |y 1|`
  let η : PlaneCoord → (PlaneCoord →L[ℝ] T.E) :=
    fun y => if 2 < |y 1| then 0 else η_raw y
  have hη_ae : AEEqOnPlane η η_raw := by
    filter_upwards [houter_ae] with y hy
    by_cases h2 : 2 < |y 1|
    · simp only [η, h2, ↓reduceIte, hy h2]
    · simp only [η, h2, ↓reduceIte]
  have hη_rel :
      d.glued.tgt.rel (stabilizedValue d.glued.op L₃ (d.preglueKernel e C₁.L C₂.L x)) η :=
    d.glued.tgt.ae_rep _ _ _ hη_raw_rel (Filter.EventuallyEq.symm hη_ae)
      (targetCarrier_ae_closed d.glued.tgt.choice (d.glued.tgt.isRealization.rep_mem _ _ hη_raw_rel)
        hη_ae)
  refine ⟨η, hη_rel, fun y hy => by simp only [η, hy, ↓reduceIte], ?_⟩
  -- Assemble the global a.e. identity on `neckOpenBox`
  have hpos_v := (ae_restrict_iff' hUpos_open.measurableSet).mp hpos_ae
  have hneg_v := (ae_restrict_iff' hUneg_open.measurableSet).mp hneg_ae
  have hmid_v := (ae_restrict_iff' hUmid_open.measurableSet).mp hmid_ae
  have hnull : ∀ c : ℝ, ∀ᵐ (y : PlaneCoord) ∂volume, y 1 ≠ c := fun c => by
    have hset : {y : PlaneCoord | ¬ y 1 ≠ c} = {y : PlaneCoord | y 1 = c} := by
      ext y; simp
    rw [ae_iff, hset]
    exact FloerEndMap.level_null c
  have hnull_m2 := hnull (-2)
  have hnull_m1 := hnull (-1)
  have hnull_p1 := hnull 1
  have hnull_p2 := hnull 2
  filter_upwards [ae_restrict_of_ae hpos_v, ae_restrict_of_ae hneg_v, ae_restrict_of_ae hmid_v,
    ae_restrict_of_ae hηL₃_ae, ae_restrict_of_ae hη_ae,
    ae_restrict_of_ae hnull_m2, ae_restrict_of_ae hnull_m1,
    ae_restrict_of_ae hnull_p1, ae_restrict_of_ae hnull_p2] with
    y hpy hny hmy hLy hηy hm2 hm1 hp1 hp2
  by_cases h2 : 2 < |y 1|
  · have hη0 : η y = 0 := by simp only [η, h2, ↓reduceIte]
    have hd1 : deriv floerCut (y 1) = 0 := by
      rcases lt_or_gt_of_ne (by intro h0; rw [h0, abs_zero] at h2; linarith : y 1 ≠ 0) with hlt | hgt
      · exact deriv_floerCut_eq_zero_of_lt_one (by rw [abs_of_neg hlt] at h2; linarith)
      · exact deriv_floerCut_eq_zero_of_two_lt (by rw [abs_of_pos hgt] at h2; linarith)
    have hd2 : deriv floerCut (-(y 1)) = 0 := by
      rcases lt_or_gt_of_ne (by intro h0; rw [h0, abs_zero] at h2; linarith : y 1 ≠ 0) with hlt | hgt
      · exact deriv_floerCut_eq_zero_of_two_lt (by rw [abs_of_neg hlt] at h2; linarith)
      · exact deriv_floerCut_eq_zero_of_lt_one (by rw [abs_of_pos hgt] at h2; linarith)
    simp only [neckTubeExpr, hη0, ContinuousLinearMap.zero_apply, map_zero, hd1, hd2,
      mul_zero, zero_smul, add_zero]
  · push_neg at h2
    have h2' := abs_le.mp h2
    by_cases hlt1 : |y 1| < 1
    · have hlt1' := abs_lt.mp hlt1
      have hD0 : ηD₃' y = 0 := hmy hlt1
      have hL0 : ηL₃ y = 0 := by
        rw [hLy, floerCut_zero_of_le_one (by linarith), floerCut_zero_of_le_one (by linarith)]
        simp
      have hη0 : η y = 0 := by rw [hηy]; show ηL₃ y + ηD₃' y = 0; rw [hL0, hD0, add_zero]
      have hd1 : deriv floerCut (y 1) = 0 := deriv_floerCut_eq_zero_of_lt_one hlt1'.2
      have hd2 : deriv floerCut (-(y 1)) = 0 := deriv_floerCut_eq_zero_of_lt_one (by linarith)
      simp only [neckTubeExpr, hη0, ContinuousLinearMap.zero_apply, map_zero, hd1, hd2,
        mul_zero, zero_smul, add_zero]
    · push_neg at hlt1
      rcases lt_or_gt_of_ne (by intro h0; rw [h0, abs_zero] at hlt1; linarith : y 1 ≠ 0) with hneg | hpos
      · -- Case `-2 < y 1 < -1`
        have hy_gt : -2 < y 1 := lt_of_le_of_ne h2'.1 (Ne.symm hm2)
        have hy_lt : y 1 < -1 := lt_of_le_of_ne (by rw [abs_of_neg hneg] at hlt1; linarith) hm1
        have hηL2_zero : ηL₂ (y + (-d.shift)) = 0 := by
          refine hR₂ (y + (-d.shift)) ?_
          have h1 : (y + (-d.shift)) 1 = y 1 + L := by simp [hshift_neg]
          rw [h1]
          by_cases hR₂0 : 0 ≤ R₂
          · rw [abs_of_nonneg (by linarith [le_max_right R₁ R₂])]
            linarith [le_max_right R₁ R₂]
          · exact le_trans (by linarith) (abs_nonneg _)
        have hL0 : ηL₃ y = 0 := by
          rw [hLy, floerCut_zero_of_le_one (by linarith), sub_eq_add_neg, hηL2_zero]
          simp
        have hD := (hny hy_lt).1
        rw [Pi.neg_apply, hηL2_zero, neg_zero, ContinuousLinearMap.zero_apply, smul_zero, zero_add,
          deriv_floerCut_neg] at hD
        have hD' : ηD₃' y (planeDir 1) =
            ((1 / 2 : ℝ) * -deriv floerCut (-(y 1))) • ξ₂ (y + (-d.shift)) := hD
        have hη_val : η y (planeDir 1) =
            (-(1 / 2 : ℝ) * deriv floerCut (-(y 1))) • ξ₂ (y + !₂[0, L]) := by
          rw [hηy]; show ηL₃ y (planeDir 1) + ηD₃' y (planeDir 1) = _
          rw [hL0, ContinuousLinearMap.zero_apply, zero_add, hD', hshift_neg]
          congr 1; ring
        have hd1 : deriv floerCut (y 1) = 0 := deriv_floerCut_eq_zero_of_lt_one (by linarith)
        have hpt : floerPoint d.glued.stage.map y = m₂.stage.map.outward true (y + !₂[0, L]) := by
          change d.glued.stage.map.u ((y 0 : FloerTime), y 1) =
            m₂.stage.map.u (((y + !₂[0, L]) 0 : FloerTime), (y + !₂[0, L]) 1)
          have h0 : (y + !₂[0, L]) 0 = y 0 := by simp
          have h1 : (y + !₂[0, L]) 1 = y 1 + L := by simp
          rw [h0, h1]
          exact hmap_neg (y 0 : FloerTime) (y 1) hy_lt.le
        have h0_eq : ((y + !₂[0, L]) 0 : FloerTime) = (y 0 : FloerTime) := by simp
        simp only [neckTubeExpr, FloerCylinderInput.tubeExpr, reflectAt, ↓reduceIte,
          hη_val, _root_.map_smul, hd1, mul_zero, zero_smul, zero_add]
        congr 1
        exact congrArg (fun p : FloerTime × T.M =>
          mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log p.1) p.2 (ξ₂ (y + !₂[0, L])))
          (show ((y 0 : FloerTime), floerPoint d.glued.stage.map y) =
            (((y + !₂[0, L]) 0 : FloerTime), m₂.stage.map.outward true (y + !₂[0, L]))
            from Prod.ext h0_eq.symm hpt)
      · -- Case `1 < y 1 < 2`
        have hy_gt : 1 < y 1 := lt_of_le_of_ne (by rw [abs_of_pos hpos] at hlt1; linarith) (Ne.symm hp1)
        have hy_lt : y 1 < 2 := lt_of_le_of_ne h2'.2 hp2
        have hηL1_zero : ηL₁ (y + d.shift) = 0 := by
          refine hR₁ (y + d.shift) ?_
          have h1 : (y + d.shift) 1 = y 1 - L := by simp [hshift_eq, sub_eq_add_neg]
          rw [h1]
          by_cases hR₁0 : 0 ≤ R₁
          · rw [abs_of_neg (by linarith [le_max_left R₁ R₂])]
            linarith [le_max_left R₁ R₂]
          · exact le_trans (by linarith) (abs_nonneg _)
        have hL0 : ηL₃ y = 0 := by
          rw [hLy, hηL1_zero, smul_zero, zero_add, floerCut_zero_of_le_one (by linarith), zero_smul]
        have hD := (hpy hy_gt).1
        rw [Pi.neg_apply, hηL1_zero, neg_zero, ContinuousLinearMap.zero_apply, smul_zero, zero_add] at hD
        have hD' : ηD₃' y (planeDir 1) =
            ((1 / 2 : ℝ) * deriv floerCut (y 1)) • ξ₁ (y + d.shift) := hD
        have hη_val : η y (planeDir 1) =
            ((1 / 2 : ℝ) * deriv floerCut (y 1)) • ξ₁ (y + !₂[0, -L]) := by
          rw [hηy]; show ηL₃ y (planeDir 1) + ηD₃' y (planeDir 1) = _
          rw [hL0, ContinuousLinearMap.zero_apply, zero_add, hD', hshift_eq]
        have hd2 : deriv floerCut (-(y 1)) = 0 := deriv_floerCut_eq_zero_of_lt_one (by linarith)
        have href_eq : reflectAt false (reflectShift L y) = y + !₂[0, -L] := by
          ext i; fin_cases i <;>
            simp [reflectAt, reflectShift, planeDir, EuclideanSpace.single_apply, sub_eq_add_neg] <;>
            ring
        have hpt : floerPoint d.glued.stage.map y =
            m₁.stage.map.outward false (reflectShift L y) := by
          change d.glued.stage.map.u ((y 0 : FloerTime), y 1) =
            m₁.stage.map.u (((reflectShift L y) 0 : FloerTime), -((reflectShift L y) 1))
          have h0 : (reflectShift L y) 0 = y 0 := by
            simp [reflectShift, reflectAt, planeDir, EuclideanSpace.single_apply]
          have h1 : -((reflectShift L y) 1) = y 1 - L := by
            simp [reflectShift, reflectAt, planeDir, EuclideanSpace.single_apply, sub_eq_add_neg]
            ring
          rw [h0, h1]
          exact hmap_pos (y 0 : FloerTime) (y 1) hy_gt.le
        have h0_eq : ((reflectShift L y) 0 : FloerTime) = (y 0 : FloerTime) := by
          simp [reflectShift, reflectAt, planeDir, EuclideanSpace.single_apply]
        simp only [neckTubeExpr, FloerCylinderInput.tubeExpr, hη_val, _root_.map_smul, hd2,
          mul_zero, zero_smul, add_zero, href_eq]
        congr 1
        exact congrArg (fun p : FloerTime × T.M =>
          mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log p.1) p.2 (ξ₁ (y + !₂[0, -L])))
          (show ((y 0 : FloerTime), floerPoint d.glued.stage.map y) =
            (((reflectShift L y) 0 : FloerTime), m₁.stage.map.outward false (reflectShift L y))
            from Prod.ext h0_eq.symm hpt)

end PointwiseDefect

/-! ### 4. Main exponential neck-defect bound -/

section MainTheorem

private theorem mkEndTubeChoice {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m : FloerModelledDatum T p q k δ) (b : Bool) (A : FloerTube (floerOrbitAt p q b)) :
    ∃ c' : FloerNormChoice m.stage.includeData.1.raw, c'.tube b = A := by
  let x := m.stage.includeData.1
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_inTube m.stage.map b A)
  let M : ℝ := max (max m.src.choice.cut 0) (max N 0)
  have hM0 : 0 ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hM_cut : m.src.choice.cut ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hM_N : N ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  let K : Set PlaneCoord := {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 ≤ 1 ∧ |y 1| ≤ M}
  have hKc : IsCompact K := by
    let e : PlaneCoord ≃L[ℝ] (ℝ × ℝ) :=
      { toFun := fun y => (y 0, y 1)
        invFun := fun z => z.1 • planeDir 0 + z.2 • planeDir 1
        left_inv := fun y => by ext i; fin_cases i <;> simp [planeDir]
        right_inv := fun z => by ext <;> simp [planeDir]
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        continuous_toFun := (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.prod_mk
          (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
        continuous_invFun := (continuous_fst.smul continuous_const).add
          (continuous_snd.smul continuous_const) }
    have hKeq : K = e.symm '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-M) M) := by
      ext y; constructor
      · intro hy; exact ⟨(y 0, y 1), ⟨⟨hy.1, hy.2.1⟩, abs_le.mp hy.2.2⟩, e.left_inv y⟩
      · rintro ⟨z, ⟨⟨h0, h1⟩, h2, h3⟩, rfl⟩
        have hz0 : (e.symm z) 0 = z.1 := by
          change (z.1 • planeDir 0 + z.2 • planeDir 1) 0 = z.1; simp [planeDir]
        have hz1 : (e.symm z) 1 = z.2 := by
          change (z.1 • planeDir 0 + z.2 • planeDir 1) 1 = z.2; simp [planeDir]
        exact ⟨by linarith, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    rw [hKeq]
    exact (isCompact_Icc.prod isCompact_Icc).image e.symm.continuous
  have hcov := hKc.elim_finite_subcover (fun y : PlaneCoord => (canonicalPatch x y).1.region)
    (fun y => (canonicalPatch x y).1.isOpen_region)
    (fun y _ => Set.mem_iUnion.mpr ⟨y, (canonicalPatch x y).2⟩)
  let t := Classical.choose hcov
  have ht := Classical.choose_spec hcov
  let eqv := t.equivFin
  let tubeFn : ∀ b' : Bool, FloerTube (floerOrbitAt p q b') := fun b' =>
    if h : b' = b then h ▸ A else m.src.choice.tube b'
  refine ⟨{ cut := M
            zero_le_cut := hM0
            tube := tubeFn
            inTube := fun b' y hy => by
              by_cases h : b' = b
              · subst h
                simpa only [tubeFn, ↓reduceDIte] using hN M hM_N y hy
              · simp only [tubeFn, h, ↓reduceDIte]
                exact m.src.choice.inTube b' y (hM_cut.trans hy)
            m := t.card
            patch := fun j => (canonicalPatch x (eqv.symm j).1).1
            covers := fun y hy => by
              obtain ⟨z, hzt, hyz⟩ := Set.mem_iUnion₂.mp (ht hy)
              refine Set.mem_iUnion.mpr ⟨eqv ⟨z, hzt⟩, ?_⟩
              dsimp only
              rw [Equiv.symm_apply_apply]
              exact hyz }, ?_⟩
  simp [tubeFn]

private theorem isFloerTail_mono_order {n k m : ℕ} {δ N : ℝ} {f : PlaneCoord → Fin n → ℝ}
    (hmk : m ≤ k) (hf : IsFloerTail k δ N f) : IsFloerTail m δ N f := by
  obtain ⟨G, hG, hfin⟩ := hf
  have hsub : chartMultiIndices m ⊆ chartMultiIndices k := by
    intro ab hab
    simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab ⊢
    exact ⟨⟨lt_of_lt_of_le hab.1.1 (Nat.succ_le_succ hmk),
      lt_of_lt_of_le hab.1.2 (Nat.succ_le_succ hmk)⟩, hab.2.trans hmk⟩
  refine ⟨G, fun i ab hab => hG i ab (hsub hab), ?_⟩
  refine lt_of_le_of_lt ?_ hfin
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset hsub

private theorem isChartSobolevVec_add {ι : Type*} [Fintype ι] {U : Set PlaneCoord}
    (hU : IsOpen U) {m : ℕ} {f g : PlaneCoord → ι → ℝ}
    (hf : IsChartSobolevVec U m 2 f) (hg : IsChartSobolevVec U m 2 g) :
    IsChartSobolevVec U m 2 (fun y => f y + g y) := fun i => by
  obtain ⟨F, hF⟩ := hf i
  obtain ⟨G, hG⟩ := hg i
  exact ⟨fun ab y => F ab y + G ab y, addJet U hU m 2 two_exp _ _ F G hF hG⟩

private theorem isChartSobolevVec_smul {ι : Type*} [Fintype ι] {U : Set PlaneCoord}
    {m : ℕ} (c : ℝ) {f : PlaneCoord → ι → ℝ}
    (hf : IsChartSobolevVec U m 2 f) :
    IsChartSobolevVec U m 2 (fun y => c • f y) := fun i => by
  obtain ⟨F, hF⟩ := hf i
  exact ⟨fun ab y => c * F ab y, smulJet U m 2 c _ F hF⟩

private theorem chartSobolevNormVec_zero_le {ι : Type} [Fintype ι] {U : Set PlaneCoord}
    (hU : IsOpen U) {m : ℕ} :
    IsChartSobolevVec U m 2 (fun _ : PlaneCoord => (0 : ι → ℝ)) ∧
      chartSobolevNormVec U m 2 (fun _ : PlaneCoord => (0 : ι → ℝ)) = 0 := by
  have hjet : ∀ i : ι, HasChartWeakJet U m 2 (fun _ : PlaneCoord => (0 : ℝ)) (fun _ _ => 0) := by
    intro i ab _
    refine ⟨?_, Memℒp.zero⟩
    have hword : ∀ w : List PlaneCoord,
        chartWeakDerivWord U w (fun _ : PlaneCoord => (0 : ℝ)) (fun _ => 0) := by
      intro w; induction w with
      | nil => exact EventuallyEq.rfl
      | cons v w ih =>
        refine ⟨fun _ => 0, ih, locallyIntegrableOn_const 0, locallyIntegrableOn_const 0,
          fun _ _ => by simp⟩
    exact hword (chartDirectionWord ab)
  refine ⟨fun i => ⟨_, hjet i⟩, ?_⟩
  unfold chartSobolevNormVec
  refine Finset.sum_eq_zero fun i _ => ?_
  change chartSobolevNorm U m 2 (fun _ : PlaneCoord => (0 : ℝ)) = 0
  rw [chartSobolevNorm_eq_jet hU (hjet i)]
  have hp : chartJetNormPow U m 2 (fun _ _ => (0 : ℝ)) = 0 := by
    unfold chartJetNormPow; simp
  rw [hp, ENNReal.zero_rpow_of_pos (by norm_num), ENNReal.zero_toReal]

private theorem single_defect_exp_tendsto
    {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ)
    (A : FloerTube q)
    (C₁ : FloerCompactStabilization m₁) (C₂ : FloerCompactStabilization m₂)
    (x : stabilizedKernel m₁.op C₁.L × stabilizedKernel m₂.op C₂.L)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ L₀ : ℝ, ∀ (L : ℝ) (d : FloerGluingDiagram m₁ m₂),
      d.IsPregluing A L → L₀ ≤ L →
      ∀ (L₃ : Aux (C₁.n + C₂.n) →ₗ[ℝ] d.glued.Y)
        (e : (Aux C₁.n × Aux C₂.n) ≃ₗ[ℝ] Aux (C₁.n + C₂.n)),
        IsGluedStab d C₁ C₂ L₃ e →
        ∃ η : PlaneCoord → (PlaneCoord →L[ℝ] T.E),
          d.glued.tgt.rel (stabilizedValue d.glued.op L₃ (d.preglueKernel e C₁.L C₂.L x)) η ∧
          (∀ y : PlaneCoord, 2 < |y 1| → η y = 0) ∧
          IsChartSobolevVec neckOpenBox (k - 1) 2 (neckTubeExpr d A η) ∧
          Real.exp (δ * L) * neckFormNorm d A η ≤ ε := by
  obtain ⟨ξ₁, hξ₁⟩ := m₁.src.isRealization.exists_rep (x.1 : Aux C₁.n × m₁.W).2
  obtain ⟨ξ₂, hξ₂⟩ := m₂.src.isRealization.exists_rep (x.2 : Aux C₂.n × m₂.W).2
  obtain ⟨ηL₁, hηL₁, R₁, hR₁⟩ := C₁.away (x.1 : Aux C₁.n × m₁.W).1
  obtain ⟨ηL₂, hηL₂, R₂, hR₂⟩ := C₂.away (x.2 : Aux C₂.n × m₂.W).1
  -- Switch `m₁` (negative end `false`) and `m₂` (positive end `true`) to tube `A`
  obtain ⟨c₁', hc₁'⟩ := mkEndTubeChoice m₁ false A
  obtain ⟨c₂', hc₂'⟩ := mkEndTubeChoice m₂ true A
  have hξ₁_mem : ξ₁ ∈ c₁'.sourceCarrier := by
    have hmem := m₁.src.isRealization.rep_mem _ _ hξ₁
    have heq := sourceSpace_sub m₁.src.choice c₁'
    exact (Set.ext_iff.mp (congrArg SetLike.coe heq) ξ₁).mp hmem
  have hξ₂_mem : ξ₂ ∈ c₂'.sourceCarrier := by
    have hmem := m₂.src.isRealization.rep_mem _ _ hξ₂
    have heq := sourceSpace_sub m₂.src.choice c₂'
    exact (Set.ext_iff.mp (congrArg SetLike.coe heq) ξ₂).mp hmem
  have htail₁ : IsFloerTail (k - 1) δ c₁'.cut (m₁.stage.includeData.1.raw.tubeExpr false A ξ₁) := by
    have h := hξ₁_mem.2.2 false
    rw [hc₁'] at h
    exact isFloerTail_mono_order (Nat.sub_le k 1) h
  have htail₂ : IsFloerTail (k - 1) δ c₂'.cut (m₂.stage.includeData.1.raw.tubeExpr true A ξ₂) := by
    have h := hξ₂_mem.2.2 true
    rw [hc₂'] at h
    exact isFloerTail_mono_order (Nat.sub_le k 1) h
  -- Smooth scalar matrix multipliers on `neckOpenBox ⋐ Set.univ`
  let M₁ : PlaneCoord → Matrix (Fin A.n) (Fin A.n) ℝ := fun y =>
    ((1 / 2 : ℝ) * deriv floerCut (y 1)) • (1 : Matrix (Fin A.n) (Fin A.n) ℝ)
  let M₂ : PlaneCoord → Matrix (Fin A.n) (Fin A.n) ℝ := fun y =>
    (-(1 / 2 : ℝ) * deriv floerCut (-(y 1))) • (1 : Matrix (Fin A.n) (Fin A.n) ℝ)
  have hrel : IsChartRelCompact neckOpenBox Set.univ :=
    ⟨isCompact_closure_neckOpenBox, Set.subset_univ _⟩
  have hM₁_sm : ∀ r : ℕ, ContDiffOn ℝ r (fun y i j => M₁ y i j) Set.univ := by
    intro r
    refine contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j => ?_
    have hdc : ContDiff ℝ ∞ (deriv floerCut) := (contDiff_infty_iff_deriv.mp contDiff_floerCut).2
    have h1 : ContDiff ℝ r (fun y : PlaneCoord => (1 / 2 : ℝ) * deriv floerCut (y 1)) :=
      contDiff_const.mul ((contDiff_infty.mp hdc r).comp
        (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff)
    by_cases hij : i = j
    · subst hij
      simpa only [M₁, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] using h1.contDiffOn
    · simpa only [M₁, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_eq_mul, mul_zero] using
        (contDiffOn_const (c := (0 : ℝ)))
  have hM₂_sm : ∀ r : ℕ, ContDiffOn ℝ r (fun y i j => M₂ y i j) Set.univ := by
    intro r
    refine contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j => ?_
    have hdc : ContDiff ℝ ∞ (deriv floerCut) := (contDiff_infty_iff_deriv.mp contDiff_floerCut).2
    have h1 : ContDiff ℝ r (fun y : PlaneCoord => -(1 / 2 : ℝ) * deriv floerCut (-(y 1))) :=
      contDiff_const.mul ((contDiff_infty.mp hdc r).comp
        (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff.neg)
    by_cases hij : i = j
    · subst hij
      simpa only [M₂, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] using h1.contDiffOn
    · simpa only [M₂, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_eq_mul, mul_zero] using
        (contDiffOn_const (c := (0 : ℝ)))
  obtain ⟨K₁, hK₁_pos, hK₁⟩ := matrixMultiplier (Fin A.n) Set.univ isOpen_univ M₁ hM₁_sm (k - 1) 2
    two_exp neckOpenBox isOpen_neckOpenBox hrel
  obtain ⟨K₂, hK₂_pos, hK₂⟩ := matrixMultiplier (Fin A.n) Set.univ isOpen_univ M₂ hM₂_sm (k - 1) 2
    two_exp neckOpenBox isOpen_neckOpenBox hrel
  -- Exponential tail decay for both shifted pieces
  have hδ0 : 0 ≤ δ := m₁.stage.small.2.1.le
  obtain ⟨htend₁, hsob₁⟩ := tendsto_exp_neck_reflectShift hδ0 htail₁
  obtain ⟨htend₂, hsob₂⟩ := tendsto_exp_neck_addShift hδ0 htail₂
  have hcomb_tend : Tendsto (fun L : ℝ =>
      K₁ * (Real.exp (δ * L) * chartSobolevNormVec neckOpenBox (k - 1) 2
          (fun y => m₁.stage.includeData.1.raw.tubeExpr false A ξ₁ (reflectShift L y))) +
      K₂ * (Real.exp (δ * L) * chartSobolevNormVec neckOpenBox (k - 1) 2
          (fun y => m₂.stage.includeData.1.raw.tubeExpr true A ξ₂ (y + !₂[0, L]))))
      atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (htend₁.const_mul K₁).add (htend₂.const_mul K₂)
  obtain ⟨L_tend, hL_tend⟩ := eventually_atTop.mp
    (hcomb_tend.eventually (Iio_mem_nhds hε))
  refine ⟨max (max (max R₁ R₂ + 3) L_tend) (max (c₁'.cut + 3) (c₂'.cut + 3)), ?_⟩
  intro L d hpre hL L₃ e hstab
  have hL_R : max R₁ R₂ + 3 ≤ L :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hL_t : L_tend ≤ L :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hL_c1 : c₁'.cut + 3 ≤ L :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hL_c2 : c₂'.cut + 3 ≤ L :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  obtain ⟨η, hη_rel, hη_zero, hη_ae⟩ :=
    defect_ae_formula A C₁ C₂ x hξ₁ hξ₂ hηL₁ hηL₂ hR₁ hR₂ hpre hL_R hstab
  have h1 := hK₁ _ (hsob₁ L hL_c1)
  have h2 := hK₂ _ (hsob₂ L hL_c2)
  have hM1_eq : (fun y => (M₁ y).mulVec
      (m₁.stage.includeData.1.raw.tubeExpr false A ξ₁ (reflectShift L y))) =
      fun y => ((1 / 2 : ℝ) * deriv floerCut (y 1)) •
        m₁.stage.includeData.1.raw.tubeExpr false A ξ₁ (reflectShift L y) := by
    funext y; ext i; simp [M₁, Matrix.mulVec, dotProduct, Matrix.one_apply]
  have hM2_eq : (fun y => (M₂ y).mulVec
      (m₂.stage.includeData.1.raw.tubeExpr true A ξ₂ (y + !₂[0, L]))) =
      fun y => (-(1 / 2 : ℝ) * deriv floerCut (-(y 1))) •
        m₂.stage.includeData.1.raw.tubeExpr true A ξ₂ (y + !₂[0, L]) := by
    funext y; ext i; simp [M₂, Matrix.mulVec, dotProduct, Matrix.one_apply]
  rw [hM1_eq] at h1
  rw [hM2_eq] at h2
  have hsob_sum := isChartSobolevVec_add isOpen_neckOpenBox h1.1 h2.1
  have hbd_sum := chartSobolevNormVec_add_le isOpen_neckOpenBox h1.1 h2.1
  have hsob_η : IsChartSobolevVec neckOpenBox (k - 1) 2 (neckTubeExpr d A η) := by
    intro i
    obtain ⟨G, hG⟩ := hsob_sum i
    refine ⟨G, fun ab hab => ?_⟩
    have hcongr : (fun y => (((1 / 2 : ℝ) * deriv floerCut (y 1)) •
        m₁.stage.includeData.1.raw.tubeExpr false A ξ₁ (reflectShift L y) +
        (-(1 / 2 : ℝ) * deriv floerCut (-(y 1))) •
        m₂.stage.includeData.1.raw.tubeExpr true A ξ₂ (y + !₂[0, L])) i) =ᵐ[
        volume.restrict neckOpenBox] (fun y => neckTubeExpr d A η y i) := by
      filter_upwards [hη_ae] with y hy
      exact congrFun hy.symm i
    exact ⟨chartWeakDerivWord_congr_ae (chartDirectionWord ab) hcongr EventuallyEq.rfl
      (hG ab hab).1, (hG ab hab).2⟩
  refine ⟨η, hη_rel, hη_zero, hsob_η, ?_⟩
  unfold neckFormNorm
  rw [chartSobolevNormVec_congr_ae hη_ae]
  have hexp_pos : 0 ≤ Real.exp (δ * L) := (Real.exp_pos _).le
  calc Real.exp (δ * L) * chartSobolevNormVec neckOpenBox (k - 1) 2 _
      ≤ Real.exp (δ * L) *
          (chartSobolevNormVec neckOpenBox (k - 1) 2
            (fun y => ((1 / 2 : ℝ) * deriv floerCut (y 1)) •
              m₁.stage.includeData.1.raw.tubeExpr false A ξ₁ (reflectShift L y)) +
           chartSobolevNormVec neckOpenBox (k - 1) 2
            (fun y => (-(1 / 2 : ℝ) * deriv floerCut (-(y 1))) •
              m₂.stage.includeData.1.raw.tubeExpr true A ξ₂ (y + !₂[0, L]))) :=
        mul_le_mul_of_nonneg_left hbd_sum hexp_pos
    _ ≤ Real.exp (δ * L) *
          (K₁ * chartSobolevNormVec neckOpenBox (k - 1) 2
            (fun y => m₁.stage.includeData.1.raw.tubeExpr false A ξ₁ (reflectShift L y)) +
           K₂ * chartSobolevNormVec neckOpenBox (k - 1) 2
            (fun y => m₂.stage.includeData.1.raw.tubeExpr true A ξ₂ (y + !₂[0, L]))) :=
        mul_le_mul_of_nonneg_left (add_le_add h1.2 h2.2) hexp_pos
    _ = K₁ * (Real.exp (δ * L) * chartSobolevNormVec neckOpenBox (k - 1) 2
            (fun y => m₁.stage.includeData.1.raw.tubeExpr false A ξ₁ (reflectShift L y))) +
        K₂ * (Real.exp (δ * L) * chartSobolevNormVec neckOpenBox (k - 1) 2
            (fun y => m₂.stage.includeData.1.raw.tubeExpr true A ξ₂ (y + !₂[0, L]))) := by ring
    _ ≤ ε := (hL_tend L hL_t).le

private lemma finBasis_coord_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ (n : ℕ) (b : Basis (Fin n) ℝ E) (C : ℝ), 0 ≤ C ∧
      ∀ x : E, (∑ j : Fin n, |b.repr x j|) ≤ C * ‖x‖ := by
  let b := Module.finBasis ℝ E
  let coordMap : E →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
    b.equivFun.toLinearMap.toContinuousLinearMap
  refine ⟨_, b, ∑ j, ‖(ContinuousLinearMap.proj j).comp coordMap‖,
    Finset.sum_nonneg fun _ _ => norm_nonneg _, fun x => ?_⟩
  calc ∑ j, |b.repr x j|
      = ∑ j, ‖((ContinuousLinearMap.proj j).comp coordMap) x‖ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [coordMap, Real.norm_eq_abs]
    _ ≤ ∑ j, ‖(ContinuousLinearMap.proj j).comp coordMap‖ * ‖x‖ :=
        Finset.sum_le_sum fun j _ => ((ContinuousLinearMap.proj j).comp coordMap).le_opNorm x
    _ = (∑ j, ‖(ContinuousLinearMap.proj j).comp coordMap‖) * ‖x‖ :=
        (Finset.sum_mul _ _ _).symm

/-- Main theorem of `StabHom/Defect`: preglued stabilized kernel elements have neck-supported
defects whose exponentially amplified `W^{k - 1, 2}` neck norm is arbitrarily small relative to
`‖x‖` at sufficiently long necks. -/
theorem preglue_defect_exp_small {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ)
    (_hm : m₁.stage.path.matches m₂.stage.path)
    (A : FloerTube q)
    (C₁ : FloerCompactStabilization m₁) (C₂ : FloerCompactStabilization m₂)
    (δ_err : ℝ) (hδ_err : 0 < δ_err) :
    ∃ L₀ : ℝ, ∀ (L : ℝ) (d : FloerGluingDiagram m₁ m₂),
      d.IsPregluing A L → L₀ ≤ L →
      ∀ (L₃ : Aux (C₁.n + C₂.n) →ₗ[ℝ] d.glued.Y)
        (e : (Aux C₁.n × Aux C₂.n) ≃ₗ[ℝ] Aux (C₁.n + C₂.n)),
        IsGluedStab d C₁ C₂ L₃ e →
        ∀ x : stabilizedKernel m₁.op C₁.L × stabilizedKernel m₂.op C₂.L,
          ∃ η : PlaneCoord → (PlaneCoord →L[ℝ] T.E),
            d.glued.tgt.rel (stabilizedValue d.glued.op L₃ (d.preglueKernel e C₁.L C₂.L x)) η ∧
            (∀ y : PlaneCoord, 2 < |y 1| → η y = 0) ∧
            Real.exp (δ * L) * neckFormNorm d A η ≤ δ_err * ‖x‖ := by
  let K := stabilizedKernel m₁.op C₁.L × stabilizedKernel m₂.op C₂.L
  haveI : FiniteDimensional ℝ (stabilizedKernel m₁.op C₁.L) :=
    stabilized_finite m₁.op C₁.L m₁.fredholm
  haveI : FiniteDimensional ℝ (stabilizedKernel m₂.op C₂.L) :=
    stabilized_finite m₂.op C₂.L m₂.fredholm
  haveI : FiniteDimensional ℝ K := inferInstance
  obtain ⟨nK, b, C_b, hCb_nonneg, hCb_le⟩ := finBasis_coord_bound (E := K)
  let ε : ℝ := δ_err / (C_b + 1)
  have hε : 0 < ε := div_pos hδ_err (by linarith)
  choose L_b hL_b using fun j : Fin nK =>
    single_defect_exp_tendsto m₁ m₂ A C₁ C₂ (b j) ε hε
  let L₀' : ℝ := ∑ j : Fin nK, max 0 (L_b j)
  refine ⟨L₀', fun L d hpre hL L₃ e hstab x => ?_⟩
  have hL_each : ∀ j : Fin nK, L_b j ≤ L := fun j =>
    (le_max_right 0 (L_b j)).trans
      ((Finset.single_le_sum (fun _ _ => le_max_left 0 _) (Finset.mem_univ j)).trans hL)
  choose η_b hη_b_rel hη_b_zero hη_b_sob hη_b_bd using fun j : Fin nK =>
    hL_b j L d hpre (hL_each j) L₃ e hstab
  -- Linear combination `η = ∑ j, (b.repr x j) • η_b j`
  let η : PlaneCoord → (PlaneCoord →L[ℝ] T.E) := fun y => ∑ j, b.repr x j • η_b j y
  -- Define the linear map `T_def : K →ₗ[ℝ] d.glued.Y`
  let T_def : K →ₗ[ℝ] d.glued.Y :=
    { toFun := fun z => stabilizedValue d.glued.op L₃ (d.preglueKernel e C₁.L C₂.L z)
      map_add' := fun z₁ z₂ => by
        simp only [FloerGluingDiagram.preglueKernel, Prod.fst_add, Prod.snd_add,
          Submodule.coe_add, Prod.mk_add_mk, ← map_add]
        rfl
      map_smul' := fun c z => by
        simp only [FloerGluingDiagram.preglueKernel, Prod.smul_fst, Prod.smul_snd,
          Submodule.coe_smul_of_tower, RingHom.id_apply]
        change stabilizedValue d.glued.op L₃
            (e (c • ((z.1 : Aux C₁.n × m₁.W).1, (z.2 : Aux C₂.n × m₂.W).1)),
             d.preglue (c • ((z.1 : Aux C₁.n × m₁.W).2, (z.2 : Aux C₂.n × m₂.W).2))) = _
        rw [_root_.map_smul, _root_.map_smul, ← Prod.smul_mk]
        exact _root_.map_smul (stabilizedValue d.glued.op L₃) c _ }
  have hrel_sum : ∀ s : Finset (Fin nK),
      d.glued.tgt.rel (∑ j ∈ s, b.repr x j • T_def (b j))
        (fun y => ∑ j ∈ s, b.repr x j • η_b j y) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨η0, hη0⟩ := d.glued.tgt.isRealization.exists_rep 0
      simpa [zero_smul] using d.glued.tgt.isRealization.rel_smul 0 0 η0 hη0
    | @insert j s hjs ih =>
      rw [Finset.sum_insert hjs]
      have hterm := d.glued.tgt.isRealization.rel_smul (b.repr x j) _ _ (hη_b_rel j)
      have hadd := d.glued.tgt.isRealization.rel_add _ _ _ _ hterm ih
      convert hadd using 1
      funext y
      exact Finset.sum_insert hjs
  have hη_rel : d.glued.tgt.rel (T_def x) η := by
    have hx_eq : x = ∑ j, b.repr x j • b j := (b.sum_repr x).symm
    conv_lhs => rw [hx_eq, map_sum]
    simp only [_root_.map_smul]
    exact hrel_sum Finset.univ
  have hη_zero : ∀ y : PlaneCoord, 2 < |y 1| → η y = 0 := fun y hy =>
    Finset.sum_eq_zero fun j _ => by rw [hη_b_zero j y hy, smul_zero]
  have hneck_sum : ∀ s : Finset (Fin nK),
      IsChartSobolevVec neckOpenBox (k - 1) 2
          (fun y => ∑ j ∈ s, b.repr x j • neckTubeExpr d A (η_b j) y) ∧
        chartSobolevNormVec neckOpenBox (k - 1) 2
            (fun y => ∑ j ∈ s, b.repr x j • neckTubeExpr d A (η_b j) y) ≤
          ∑ j ∈ s, |b.repr x j| * neckFormNorm d A (η_b j) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      have hz := chartSobolevNormVec_zero_le (ι := Fin A.n) isOpen_neckOpenBox (m := k - 1)
      refine ⟨by simpa using hz.1, by simpa using hz.2.le⟩
    | @insert j s hjs ih =>
      have hsm_s := isChartSobolevVec_smul (b.repr x j) (hη_b_sob j)
      have hsm_b := chartSobolevNormVec_smul_le isOpen_neckOpenBox (b.repr x j) (hη_b_sob j)
      have hadd_s := isChartSobolevVec_add isOpen_neckOpenBox hsm_s ih.1
      have hadd_b := chartSobolevNormVec_add_le isOpen_neckOpenBox hsm_s ih.1
      have hfun : (fun y => b.repr x j • neckTubeExpr d A (η_b j) y +
          ∑ l ∈ s, b.repr x l • neckTubeExpr d A (η_b l) y) =
          fun y => ∑ l ∈ insert j s, b.repr x l • neckTubeExpr d A (η_b l) y := by
        funext y
        exact (Finset.sum_insert (f := fun l => b.repr x l • neckTubeExpr d A (η_b l) y) hjs).symm
      rw [hfun] at hadd_s hadd_b
      refine ⟨hadd_s, hadd_b.trans ?_⟩
      rw [Finset.sum_insert hjs]
      exact add_le_add hsm_b ih.2
  have hη_expr : neckTubeExpr d A η =
      fun y => ∑ j, b.repr x j • neckTubeExpr d A (η_b j) y := by
    funext y
    simp only [neckTubeExpr, η, ContinuousLinearMap.coe_sum', Finset.sum_apply,
      ContinuousLinearMap.coe_smul', Pi.smul_apply, map_sum, _root_.map_smul]
  refine ⟨η, hη_rel, hη_zero, ?_⟩
  have hbd := (hneck_sum Finset.univ).2
  unfold neckFormNorm
  rw [hη_expr]
  have hexp_pos : 0 ≤ Real.exp (δ * L) := (Real.exp_pos _).le
  calc Real.exp (δ * L) * chartSobolevNormVec neckOpenBox (k - 1) 2
          (fun y => ∑ j, b.repr x j • neckTubeExpr d A (η_b j) y)
      ≤ Real.exp (δ * L) * ∑ j, |b.repr x j| * neckFormNorm d A (η_b j) :=
        mul_le_mul_of_nonneg_left hbd hexp_pos
    _ = ∑ j, |b.repr x j| * (Real.exp (δ * L) * neckFormNorm d A (η_b j)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ ∑ j, |b.repr x j| * ε :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hη_b_bd j) (abs_nonneg _)
    _ = (∑ j, |b.repr x j|) * ε := (Finset.sum_mul _ _ _).symm
    _ ≤ (C_b * ‖x‖) * ε := mul_le_mul_of_nonneg_right (hCb_le x) hε.le
    _ ≤ ((C_b + 1) * ‖x‖) * ε := by
        refine mul_le_mul_of_nonneg_right ?_ hε.le
        nlinarith [norm_nonneg x]
    _ = δ_err * ‖x‖ := by
        have hne : C_b + 1 ≠ 0 := by linarith
        dsimp only [ε]
        field_simp [hne]
        ring

end MainTheorem

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.Defect

end
