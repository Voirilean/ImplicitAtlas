import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers.Weight.WeightRay
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.FamilyTransport.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage.Stabilization
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Correction.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Formula.Basic

/-! # Weighted Sobolev inclusions, continuous weight-ray stabilization families, and gluing compatibility

Provides:
1. `sourceIncl` / `targetIncl`: continuous linear inclusions `m_hi.W →L[ℝ] m_lo.W` and
   `m_hi.Y →L[ℝ] m_lo.Y` for `0 < δ' ≤ δ` at fixed `(stage.path, stage.map)`, preserving
   representatives verbatim, injective, dense-range on target, and intertwining `m_hi.op` / `m_lo.op`.
2. `WeightRay.sourceMultExp` / `WeightRay.targetMultExp`: continuous families along `ray : WeightRay`
   multiplying representatives by `expWeight (τ * (δ - δ'))`.
3. `weightRay_stabilizationScalar_compat`: `ray.orientUp h` intertwines `stabilizationScalar`
   between `L_hi` and `targetIncl ∘ L_hi`.
4. `weightRay_gluing_compat`: `ray₁, ray₂, ray₃` intertwine `FloerGluingFormula` orientations.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 250000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers.Weight

open Set Filter Topology MeasureTheory
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.EL.FloerGluingAssoc
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.Weight
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.FamilyTransport
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Formula
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.DeterminantFamily.Correction
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.IntegralOrientation
open scoped Manifold ContDiff ENNReal TensorProduct

/-! ### Monotonicity of weighted tail norms and Sobolev inclusions -/

private lemma measurableSet_endPeriod' (N : ℝ) : MeasurableSet (endPeriod N) := by
  have h0 : Measurable (fun y : PlaneCoord => y 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.measurable
  have h1 : Measurable (fun y : PlaneCoord => y 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.measurable
  have heq : endPeriod N = ((fun y : PlaneCoord => y 0) ⁻¹' Set.Ico 0 1) ∩
      ((fun y : PlaneCoord => y 1) ⁻¹' Set.Ici N) := by
    ext y; simp [endPeriod, Set.mem_Ico, Set.mem_Ici, and_assoc]
  rw [heq]
  exact (measurableSet_Ico.preimage h0).inter (measurableSet_Ici.preimage h1)

private lemma floerTailJetPow_mono {n m : ℕ} {δ₁ δ₂ N : ℝ} (hN : 0 ≤ N) (hle : δ₁ ≤ δ₂)
    (G : Fin n → ℕ × ℕ → PlaneCoord → ℝ) :
    floerTailJetPow m δ₁ N G ≤ floerTailJetPow m δ₂ N G := by
  unfold floerTailJetPow
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun ab _ => ?_
  refine MeasureTheory.setLIntegral_mono' (measurableSet_endPeriod' N) fun y hy => ?_
  refine ENNReal.ofReal_le_ofReal ?_
  have hy1 : 0 ≤ y 1 := hN.trans hy.2.2
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (sq_nonneg _)

private lemma isFloerTail_mono {n m : ℕ} {δ₁ δ₂ N : ℝ} (hN : 0 ≤ N) (hle : δ₁ ≤ δ₂)
    {f : PlaneCoord → Fin n → ℝ} (hf : IsFloerTail m δ₂ N f) :
    IsFloerTail m δ₁ N f := by
  obtain ⟨G, hG, hfin⟩ := hf
  exact ⟨G, hG, lt_of_le_of_lt (floerTailJetPow_mono hN hle G) hfin⟩

private lemma floerTailNorm_mono {n m : ℕ} {δ₁ δ₂ N : ℝ} (hN : 0 ≤ N) (hle : δ₁ ≤ δ₂)
    {f : PlaneCoord → Fin n → ℝ} (hf : IsFloerTail m δ₂ N f) :
    floerTailNorm m δ₁ N f ≤ floerTailNorm m δ₂ N f := by
  unfold floerTailNorm
  have hle_e : ((⨅ G, ⨅ (_ : FloerTailJet m N f G), floerTailJetPow m δ₁ N G) ^ (1 / 2 : ℝ)) ≤
      ((⨅ G, ⨅ (_ : FloerTailJet m N f G), floerTailJetPow m δ₂ N G) ^ (1 / 2 : ℝ)) := by
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    refine le_iInf₂ fun G hG => iInf₂_le_of_le G hG (floerTailJetPow_mono hN hle G)
  have hfin₂ : ((⨅ G, ⨅ (_ : FloerTailJet m N f G), floerTailJetPow m δ₂ N G) ^ (1 / 2 : ℝ)) ≠ ⊤ := by
    obtain ⟨G, hG, hfin⟩ := hf
    have h1 : ((⨅ G', ⨅ (_ : FloerTailJet m N f G'), floerTailJetPow m δ₂ N G') ^ (1 / 2 : ℝ)) ≤
        (floerTailJetPow m δ₂ N G) ^ (1 / 2 : ℝ) :=
      ENNReal.rpow_le_rpow (iInf₂_le G hG) (by norm_num)
    exact ne_top_of_le_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hfin.ne) h1
  exact ENNReal.toReal_mono hfin₂ hle_e

private lemma isLocalSobolev_mono {X : FloerCylinderInput} {δ' : ℝ} {hδ' : 0 < δ'} {hle : δ' ≤ X.δ}
    {m : ℕ} {ξ : PlaneCoord → X.target.E} (hξ : X.IsLocalSobolev m ξ) :
    (withWeightInput X hδ' hle).IsLocalSobolev m ξ := fun P =>
  hξ ⟨P.base, P.dim, P.frame, P.region, P.isOpen_region, P.isCompact_closure, P.inPatch⟩

private lemma sourceCarrier_mono {x : FloerOperatorDatum} {δ' : ℝ} {hδ' : 0 < δ'}
    {hle : δ' ≤ x.raw.δ} (c : FloerNormChoice x.raw) {ξ : PlaneCoord → x.raw.target.E}
    (hξ : ξ ∈ c.sourceCarrier) :
    ξ ∈ (transportChoice (hδ' := hδ') (hle := hle) c).sourceCarrier :=
  ⟨hξ.1, isLocalSobolev_mono hξ.2.1, fun b => isFloerTail_mono c.zero_le_cut hle (hξ.2.2 b)⟩

private lemma targetCarrier_mono {x : FloerOperatorDatum} {δ' : ℝ} {hδ' : 0 < δ'}
    {hle : δ' ≤ x.raw.δ} (c : FloerNormChoice x.raw)
    {η : PlaneCoord → (PlaneCoord →L[ℝ] x.raw.target.E)}
    (hη : η ∈ c.targetCarrier) :
    η ∈ (transportChoice (hδ' := hδ') (hle := hle) c).targetCarrier :=
  ⟨hη.1, hη.2.1, fun d => ⟨isLocalSobolev_mono (hη.2.2 d).1,
    fun b => isFloerTail_mono c.zero_le_cut hle ((hη.2.2 d).2 b)⟩⟩

private lemma sourceNorm_mono {x : FloerOperatorDatum} {δ' : ℝ} {hδ' : 0 < δ'}
    {hle : δ' ≤ x.raw.δ} (c : FloerNormChoice x.raw) {ξ : PlaneCoord → x.raw.target.E}
    (hξ : ξ ∈ c.sourceCarrier) :
    (transportChoice (hδ' := hδ') (hle := hle) c).sourceNorm ξ ≤ c.sourceNorm ξ := by
  unfold FloerNormChoice.sourceNorm FloerNormChoice.alongNorm
  refine add_le_add le_rfl (Finset.sum_le_sum fun b _ => ?_)
  exact floerTailNorm_mono c.zero_le_cut hle (hξ.2.2 b)

private lemma targetNorm_mono {x : FloerOperatorDatum} {δ' : ℝ} {hδ' : 0 < δ'}
    {hle : δ' ≤ x.raw.δ} (c : FloerNormChoice x.raw)
    {η : PlaneCoord → (PlaneCoord →L[ℝ] x.raw.target.E)}
    (hη : η ∈ c.targetCarrier) :
    (transportChoice (hδ' := hδ') (hle := hle) c).targetNorm η ≤ c.targetNorm η := by
  unfold FloerNormChoice.targetNorm FloerNormChoice.alongNorm
  refine Finset.sum_le_sum fun d _ => add_le_add le_rfl (Finset.sum_le_sum fun b _ => ?_)
  exact floerTailNorm_mono c.zero_le_cut hle ((hη.2.2 d).2 b)

/-- Continuous linear inclusion of source models from higher weight `x.raw.δ` to lower weight `δ'`. -/
def sourceInclModel {x : FloerOperatorDatum} {δ' : ℝ} (hδ' : 0 < δ') (hle : δ' ≤ x.raw.δ)
    {W_hi W_lo : Type} [NormedAddCommGroup W_hi] [NormedSpace ℝ W_hi]
    [NormedAddCommGroup W_lo] [NormedSpace ℝ W_lo] [CompleteSpace W_lo]
    (ms_hi : FloerSourceModel x W_hi)
    (ms_lo : FloerSourceModel (withWeightDatum x hδ' hle) W_lo) :
    W_hi →L[ℝ] W_lo := by
  let c' := transportChoice (hδ' := hδ') (hle := hle) ms_hi.choice
  have hcan := FloerModels.proved.1 (withWeightDatum x hδ' hle) c'
  let W' := hcan.choose
  let instW'g := hcan.choose_spec.choose
  let instW's := hcan.choose_spec.choose_spec.choose
  let hW'c := hcan.choose_spec.choose_spec.choose_spec.1
  let ms' := hcan.choose_spec.choose_spec.choose_spec.2.choose
  have hms'c : ms'.choice = c' := hcan.choose_spec.choose_spec.choose_spec.2.choose_spec
  letI := instW'g; letI := instW's; letI := hW'c
  have hsec : FloerSectionAnalysis := FloerLinearization.proved.2.2.2.2.1
  have heq := hsec.2.2.2.1 (withWeightDatum x hδ' hle) W' W_lo ms' ms_lo
  let e : W' ≃L[ℝ] W_lo := heq.choose
  have hex : ∀ w : W_hi, ∃ w' : W', ∀ ξ, ms_hi.rel w ξ → ms'.rel w' ξ := by
    intro w
    obtain ⟨ξ, hξ⟩ := ms_hi.isRealization.exists_rep w
    have hξ' : ξ ∈ ms'.choice.sourceCarrier := hms'c.symm ▸ sourceCarrier_mono ms_hi.choice
      (ms_hi.isRealization.rep_mem w ξ hξ)
    obtain ⟨w', hw'⟩ := ms'.isRealization.surj ξ hξ'
    refine ⟨w', fun ζ hζ => ?_⟩
    have hae := FloerOperatorBound.source_rep_ae ms_hi hξ hζ
    have hζ' : ζ ∈ ms'.choice.sourceCarrier := hms'c.symm ▸ sourceCarrier_mono ms_hi.choice
      (ms_hi.isRealization.rep_mem w ζ hζ)
    exact ms'.ae_rep w' ξ ζ hw' hae hζ'
  let fFun : W_hi → W' := fun w => (hex w).choose
  have hfRep : ∀ w ξ, ms_hi.rel w ξ → ms'.rel (fFun w) ξ := fun w => (hex w).choose_spec
  let fLin : W_hi →ₗ[ℝ] W' :=
    { toFun := fFun
      map_add' := fun w₁ w₂ => by
        obtain ⟨ξ₁, hξ₁⟩ := ms_hi.isRealization.exists_rep w₁
        obtain ⟨ξ₂, hξ₂⟩ := ms_hi.isRealization.exists_rep w₂
        exact ms'.isRealization.unique _ _ _
          (hfRep _ _ (ms_hi.isRealization.rel_add _ _ _ _ hξ₁ hξ₂))
          (ms'.isRealization.rel_add _ _ _ _ (hfRep _ _ hξ₁) (hfRep _ _ hξ₂))
      map_smul' := fun r w => by
        obtain ⟨ξ, hξ⟩ := ms_hi.isRealization.exists_rep w
        exact ms'.isRealization.unique _ _ _
          (hfRep _ _ (ms_hi.isRealization.rel_smul r _ _ hξ))
          (ms'.isRealization.rel_smul r _ _ (hfRep _ _ hξ)) }
  let fCont : W_hi →L[ℝ] W' := fLin.mkContinuous 1 fun w => by
    obtain ⟨ξ, hξ⟩ := ms_hi.isRealization.exists_rep w
    have h1 := ms'.isRealization.norm_rep (fFun w) ξ (hfRep w ξ hξ)
    have h2 := ms_hi.isRealization.norm_rep w ξ hξ
    rw [one_mul, show fLin w = fFun w from rfl, h1, h2, hms'c]
    exact sourceNorm_mono ms_hi.choice (ms_hi.isRealization.rep_mem w ξ hξ)
  exact e.toContinuousLinearMap.comp fCont

theorem sourceInclModel_rep {x : FloerOperatorDatum} {δ' : ℝ} (hδ' : 0 < δ') (hle : δ' ≤ x.raw.δ)
    {W_hi W_lo : Type} [NormedAddCommGroup W_hi] [NormedSpace ℝ W_hi]
    [NormedAddCommGroup W_lo] [NormedSpace ℝ W_lo] [CompleteSpace W_lo]
    (ms_hi : FloerSourceModel x W_hi)
    (ms_lo : FloerSourceModel (withWeightDatum x hδ' hle) W_lo)
    (w : W_hi) (ξ : PlaneCoord → x.raw.target.E) (hξ : ms_hi.rel w ξ) :
    ms_lo.rel (sourceInclModel hδ' hle ms_hi ms_lo w) ξ := by
  unfold sourceInclModel
  dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  set hcan := FloerModels.proved.1 (withWeightDatum x hδ' hle)
    (transportChoice (hδ' := hδ') (hle := hle) ms_hi.choice)
  letI := hcan.choose_spec.choose
  letI := hcan.choose_spec.choose_spec.choose
  letI := hcan.choose_spec.choose_spec.choose_spec.1
  set ms' := hcan.choose_spec.choose_spec.choose_spec.2.choose
  set hsec : FloerSectionAnalysis := FloerLinearization.proved.2.2.2.2.1
  set heq := hsec.2.2.2.1 (withWeightDatum x hδ' hle) hcan.choose W_lo ms' ms_lo
  exact heq.choose_spec.1 _ ξ
    (Classical.choose_spec (p := fun w' => ∀ ξ, ms_hi.rel w ξ → ms'.rel w' ξ) _ ξ hξ)

theorem sourceInclModel_injective {x : FloerOperatorDatum} {δ' : ℝ} (hδ' : 0 < δ')
    (hle : δ' ≤ x.raw.δ) {W_hi W_lo : Type} [NormedAddCommGroup W_hi] [NormedSpace ℝ W_hi]
    [NormedAddCommGroup W_lo] [NormedSpace ℝ W_lo] [CompleteSpace W_lo]
    (ms_hi : FloerSourceModel x W_hi)
    (ms_lo : FloerSourceModel (withWeightDatum x hδ' hle) W_lo) :
    Function.Injective (sourceInclModel hδ' hle ms_hi ms_lo) := by
  intro w₁ w₂ h
  have h0 : sourceInclModel hδ' hle ms_hi ms_lo (w₁ - w₂) = 0 := by
    rw [map_sub, h, sub_self]
  obtain ⟨ξ, hξ⟩ := ms_hi.isRealization.exists_rep (w₁ - w₂)
  have hξ_lo : ms_lo.rel 0 ξ := h0 ▸ sourceInclModel_rep hδ' hle ms_hi ms_lo (w₁ - w₂) ξ hξ
  have h0_lo : ms_lo.rel 0 (0 : PlaneCoord → x.raw.target.E) := by
    simpa using ms_lo.isRealization.rel_smul (0 : ℝ) 0 ξ hξ_lo
  have hae := FloerOperatorBound.source_rep_ae ms_lo hξ_lo h0_lo
  have h0_hi : ms_hi.rel 0 (0 : PlaneCoord → x.raw.target.E) := by
    simpa using ms_hi.isRealization.rel_smul (0 : ℝ) (w₁ - w₂) ξ hξ
  have hw0 : w₁ - w₂ = 0 := ms_hi.isRealization.unique _ _ _
    (ms_hi.ae_rep (w₁ - w₂) ξ 0 hξ hae (ms_hi.isRealization.rep_mem 0 0 h0_hi)) h0_hi
  exact sub_eq_zero.mp hw0

/-- Continuous linear inclusion of target models from higher weight `x.raw.δ` to lower weight `δ'`. -/
def targetInclModel {x : FloerOperatorDatum} {δ' : ℝ} (hδ' : 0 < δ') (hle : δ' ≤ x.raw.δ)
    {Y_hi Y_lo : Type} [NormedAddCommGroup Y_hi] [NormedSpace ℝ Y_hi]
    [NormedAddCommGroup Y_lo] [NormedSpace ℝ Y_lo] [CompleteSpace Y_lo]
    (mt_hi : FloerTargetModel x Y_hi)
    (mt_lo : FloerTargetModel (withWeightDatum x hδ' hle) Y_lo) :
    Y_hi →L[ℝ] Y_lo := by
  let c' := transportChoice (hδ' := hδ') (hle := hle) mt_hi.choice
  have hcan := FloerModels.proved.2.1 (withWeightDatum x hδ' hle) c'
  let Y' := hcan.choose
  let instY'g := hcan.choose_spec.choose
  let instY's := hcan.choose_spec.choose_spec.choose
  let hY'c := hcan.choose_spec.choose_spec.choose_spec.1
  let mt' := hcan.choose_spec.choose_spec.choose_spec.2.choose
  have hmt'c : mt'.choice = c' := hcan.choose_spec.choose_spec.choose_spec.2.choose_spec
  letI := instY'g; letI := instY's; letI := hY'c
  have hsec : FloerSectionAnalysis := FloerLinearization.proved.2.2.2.2.1
  have heq := hsec.2.2.2.2.1 (withWeightDatum x hδ' hle) Y' Y_lo mt' mt_lo
  let e : Y' ≃L[ℝ] Y_lo := heq.choose
  have hex : ∀ v : Y_hi, ∃ v' : Y', ∀ η, mt_hi.rel v η → mt'.rel v' η := by
    intro v
    obtain ⟨η, hη⟩ := mt_hi.isRealization.exists_rep v
    have hη' : η ∈ mt'.choice.targetCarrier := hmt'c.symm ▸ targetCarrier_mono mt_hi.choice
      (mt_hi.isRealization.rep_mem v η hη)
    obtain ⟨v', hv'⟩ := mt'.isRealization.surj η hη'
    refine ⟨v', fun ζ hζ => ?_⟩
    have hae := FloerOperatorBound.target_rep_ae mt_hi hη hζ
    have hζ' : ζ ∈ mt'.choice.targetCarrier := hmt'c.symm ▸ targetCarrier_mono mt_hi.choice
      (mt_hi.isRealization.rep_mem v ζ hζ)
    exact mt'.ae_rep v' η ζ hv' hae hζ'
  let fFun : Y_hi → Y' := fun v => (hex v).choose
  have hfRep : ∀ v η, mt_hi.rel v η → mt'.rel (fFun v) η := fun v => (hex v).choose_spec
  let fLin : Y_hi →ₗ[ℝ] Y' :=
    { toFun := fFun
      map_add' := fun v₁ v₂ => by
        obtain ⟨η₁, hη₁⟩ := mt_hi.isRealization.exists_rep v₁
        obtain ⟨η₂, hη₂⟩ := mt_hi.isRealization.exists_rep v₂
        exact mt'.isRealization.unique _ _ _
          (hfRep _ _ (mt_hi.isRealization.rel_add _ _ _ _ hη₁ hη₂))
          (mt'.isRealization.rel_add _ _ _ _ (hfRep _ _ hη₁) (hfRep _ _ hη₂))
      map_smul' := fun r v => by
        obtain ⟨η, hη⟩ := mt_hi.isRealization.exists_rep v
        exact mt'.isRealization.unique _ _ _
          (hfRep _ _ (mt_hi.isRealization.rel_smul r _ _ hη))
          (mt'.isRealization.rel_smul r _ _ (hfRep _ _ hη)) }
  let fCont : Y_hi →L[ℝ] Y' := fLin.mkContinuous 1 fun v => by
    obtain ⟨η, hη⟩ := mt_hi.isRealization.exists_rep v
    have h1 := mt'.isRealization.norm_rep (fFun v) η (hfRep v η hη)
    have h2 := mt_hi.isRealization.norm_rep v η hη
    rw [one_mul, show fLin v = fFun v from rfl, h1, h2, hmt'c]
    exact targetNorm_mono mt_hi.choice (mt_hi.isRealization.rep_mem v η hη)
  exact e.toContinuousLinearMap.comp fCont

theorem targetInclModel_rep {x : FloerOperatorDatum} {δ' : ℝ} (hδ' : 0 < δ') (hle : δ' ≤ x.raw.δ)
    {Y_hi Y_lo : Type} [NormedAddCommGroup Y_hi] [NormedSpace ℝ Y_hi]
    [NormedAddCommGroup Y_lo] [NormedSpace ℝ Y_lo] [CompleteSpace Y_lo]
    (mt_hi : FloerTargetModel x Y_hi)
    (mt_lo : FloerTargetModel (withWeightDatum x hδ' hle) Y_lo)
    (v : Y_hi) (η : PlaneCoord → (PlaneCoord →L[ℝ] x.raw.target.E)) (hη : mt_hi.rel v η) :
    mt_lo.rel (targetInclModel hδ' hle mt_hi mt_lo v) η := by
  unfold targetInclModel
  dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  set hcan := FloerModels.proved.2.1 (withWeightDatum x hδ' hle)
    (transportChoice (hδ' := hδ') (hle := hle) mt_hi.choice)
  letI := hcan.choose_spec.choose
  letI := hcan.choose_spec.choose_spec.choose
  letI := hcan.choose_spec.choose_spec.choose_spec.1
  set mt' := hcan.choose_spec.choose_spec.choose_spec.2.choose
  set hsec : FloerSectionAnalysis := FloerLinearization.proved.2.2.2.2.1
  set heq := hsec.2.2.2.2.1 (withWeightDatum x hδ' hle) hcan.choose Y_lo mt' mt_lo
  exact heq.choose_spec.1 _ η
    (Classical.choose_spec (p := fun v' => ∀ η, mt_hi.rel v η → mt'.rel v' η) _ η hη)

theorem targetInclModel_injective {x : FloerOperatorDatum} {δ' : ℝ} (hδ' : 0 < δ')
    (hle : δ' ≤ x.raw.δ) {Y_hi Y_lo : Type} [NormedAddCommGroup Y_hi] [NormedSpace ℝ Y_hi]
    [NormedAddCommGroup Y_lo] [NormedSpace ℝ Y_lo] [CompleteSpace Y_lo]
    (mt_hi : FloerTargetModel x Y_hi)
    (mt_lo : FloerTargetModel (withWeightDatum x hδ' hle) Y_lo) :
    Function.Injective (targetInclModel hδ' hle mt_hi mt_lo) := by
  intro v₁ v₂ h
  have h0 : targetInclModel hδ' hle mt_hi mt_lo (v₁ - v₂) = 0 := by
    rw [map_sub, h, sub_self]
  obtain ⟨η, hη⟩ := mt_hi.isRealization.exists_rep (v₁ - v₂)
  have hη_lo : mt_lo.rel 0 η := h0 ▸ targetInclModel_rep hδ' hle mt_hi mt_lo (v₁ - v₂) η hη
  have h0_lo : mt_lo.rel 0 (0 : PlaneCoord → (PlaneCoord →L[ℝ] x.raw.target.E)) := by
    simpa using mt_lo.isRealization.rel_smul (0 : ℝ) 0 η hη_lo
  have hae := FloerOperatorBound.target_rep_ae mt_lo hη_lo h0_lo
  have h0_hi : mt_hi.rel 0 (0 : PlaneCoord → (PlaneCoord →L[ℝ] x.raw.target.E)) := by
    simpa using mt_hi.isRealization.rel_smul (0 : ℝ) (v₁ - v₂) η hη
  have hv0 : v₁ - v₂ = 0 := mt_hi.isRealization.unique _ _ _
    (mt_hi.ae_rep (v₁ - v₂) η 0 hη hae (mt_hi.isRealization.rep_mem 0 0 h0_hi)) h0_hi
  exact sub_eq_zero.mp hv0

private lemma isFloerTail_zero {n m : ℕ} {δ N : ℝ} {f : PlaneCoord → Fin n → ℝ}
    (hf : ∀ y ∈ endStrip N, f y = 0) : IsFloerTail m δ N f := by
  have hzero_loc : LocallyIntegrableOn (fun _ : PlaneCoord => (0 : ℝ)) (endStrip N) volume :=
    fun _ _ => ⟨Set.univ, Filter.univ_mem, integrableOn_zero⟩
  refine ⟨fun _ _ _ => 0, fun i ab _ => ?_, ?_⟩
  · refine ⟨?_, fun _ => rfl, aestronglyMeasurable_const⟩
    have hae : (fun y => f y i) =ᵐ[volume.restrict (endStrip N)] fun _ => (0 : ℝ) :=
      (ae_restrict_mem (Seminorm.isOpen_endStrip' N).measurableSet).mono fun y hy => by
        simp [hf y hy]
    have h0 : chartWeakDerivMulti (endStrip N) ab (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ)) := by
      have hconst : ∀ a b, chartWeakDerivMulti (endStrip N) (a, b) (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ)) := by
        intro a
        induction a with
        | zero =>
          intro b
          induction b with
          | zero => exact EventuallyEq.rfl
          | succ b ih =>
            refine ⟨fun _ => 0, ih, ?_⟩
            exact ⟨hzero_loc, hzero_loc, fun φ _ => by simp⟩
        | succ a ih =>
          intro b
          refine ⟨fun _ => 0, ih b, ?_⟩
          exact ⟨hzero_loc, hzero_loc, fun φ _ => by simp⟩
      exact hconst ab.1 ab.2
    exact Tube.word_congr_left hae.symm _ _ h0
  · unfold floerTailJetPow
    simp only [zero_pow (by norm_num : 2 ≠ 0), zero_mul, ENNReal.ofReal_zero, lintegral_zero,
      Finset.sum_const_zero]
    exact ENNReal.zero_lt_top

/-- Every compactly supported target element at weight `δ'` lies in the range of `targetInclModel`,
hence `targetInclModel` has dense range. -/
theorem targetInclModel_denseRange {x : FloerOperatorDatum} {δ' : ℝ} (hδ' : 0 < δ')
    (hle : δ' ≤ x.raw.δ) {Y_hi Y_lo : Type} [NormedAddCommGroup Y_hi] [NormedSpace ℝ Y_hi]
    [CompleteSpace Y_hi] [NormedAddCommGroup Y_lo] [NormedSpace ℝ Y_lo] [CompleteSpace Y_lo]
    (mt_hi : FloerTargetModel x Y_hi)
    (mt_lo : FloerTargetModel (withWeightDatum x hδ' hle) Y_lo) :
    DenseRange (targetInclModel hδ' hle mt_hi mt_lo) := by
  have hsub : (compactSupportTarget mt_lo : Set Y_lo) ⊆ Set.range (targetInclModel hδ' hle mt_hi mt_lo) := by
    rintro v ⟨η, hη, R, hR⟩
    obtain ⟨c', hc'⟩ := exists_largeCut_choice mt_hi.choice (R + 1)
    have hsec : FloerSectionAnalysis := FloerLinearization.proved.2.2.2.2.1
    obtain ⟨Y', _, _, _, mt', hmt'c⟩ := hsec.2.2.1 x c'
    obtain ⟨e, he, _⟩ := hsec.2.2.2.2.1 x Y' Y_hi mt' mt_hi
    have hη_lo_mem := mt_lo.isRealization.rep_mem v η hη
    have hη_hi_mem : η ∈ mt'.choice.targetCarrier := by
      rw [hmt'c]
      refine ⟨hη_lo_mem.1, hη_lo_mem.2.1, fun d => ⟨?_, fun b => ?_⟩⟩
      · intro P
        exact (hη_lo_mem.2.2 d).1
          ⟨P.base, P.dim, P.frame, P.region, P.isOpen_region, P.isCompact_closure, P.inPatch⟩
      · refine isFloerTail_zero fun y hy => ?_
        have hcut : R + 1 ≤ c'.cut := (le_max_right _ _).trans hc'
        have hy1 : R ≤ |(reflectAt b y) 1| := by
          have hyc : c'.cut < y 1 := hy
          cases b with
          | true =>
            have : (reflectAt true y) 1 = y 1 := rfl
            rw [this, abs_of_nonneg (by linarith [mt_hi.choice.zero_le_cut, le_max_left mt_hi.choice.cut (R + 1)])]
            linarith
          | false =>
            have : (reflectAt false y) 1 = -(y 1) := by simp [reflectAt, planeDir]; ring
            rw [this, abs_neg, abs_of_nonneg (by linarith [mt_hi.choice.zero_le_cut, le_max_left mt_hi.choice.cut (R + 1)])]
            linarith
        ext i
        simp [FloerCylinderInput.tubeExpr, hR _ hy1, Pi.zero_apply]; rfl
    obtain ⟨v', hv'⟩ := mt'.isRealization.surj η hη_hi_mem
    refine ⟨e v', ?_⟩
    have hrel_hi : mt_hi.rel (e v') η := he v' η hv'
    have hrel_lo : mt_lo.rel (targetInclModel hδ' hle mt_hi mt_lo (e v')) η :=
      targetInclModel_rep hδ' hle mt_hi mt_lo (e v') η hrel_hi
    exact mt_lo.isRealization.unique _ _ _ hrel_lo hη
  exact (dense_compactSupportTarget mt_lo).mono hsub

/-- `sourceInclModel` and `targetInclModel` intertwine operators modelling the same datum at
different weights. -/
theorem op_sourceInclModel {x : FloerOperatorDatum} {δ' : ℝ} (hδ' : 0 < δ') (hle : δ' ≤ x.raw.δ)
    {W_hi Y_hi W_lo Y_lo : Type}
    [NormedAddCommGroup W_hi] [NormedSpace ℝ W_hi] [NormedAddCommGroup Y_hi] [NormedSpace ℝ Y_hi]
    [NormedAddCommGroup W_lo] [NormedSpace ℝ W_lo] [CompleteSpace W_lo]
    [NormedAddCommGroup Y_lo] [NormedSpace ℝ Y_lo] [CompleteSpace Y_lo]
    (ms_hi : FloerSourceModel x W_hi) (mt_hi : FloerTargetModel x Y_hi)
    (ms_lo : FloerSourceModel (withWeightDatum x hδ' hle) W_lo)
    (mt_lo : FloerTargetModel (withWeightDatum x hδ' hle) Y_lo)
    (D_hi : W_hi →L[ℝ] Y_hi) (hD_hi : IsFloerLinearizationOn ms_hi mt_hi D_hi)
    (D_lo : W_lo →L[ℝ] Y_lo) (hD_lo : IsFloerLinearizationOn ms_lo mt_lo D_lo)
    (w : W_hi) :
    D_lo (sourceInclModel hδ' hle ms_hi ms_lo w) = targetInclModel hδ' hle mt_hi mt_lo (D_hi w) := by
  obtain ⟨ξ, hξ⟩ := ms_hi.isRealization.exists_rep w
  obtain ⟨η_hi, hη_hi⟩ := mt_hi.isRealization.exists_rep (D_hi w)
  obtain ⟨η_lo, hη_lo⟩ := mt_lo.isRealization.exists_rep (D_lo (sourceInclModel hδ' hle ms_hi ms_lo w))
  have hξ_lo : ms_lo.rel (sourceInclModel hδ' hle ms_hi ms_lo w) ξ :=
    sourceInclModel_rep hδ' hle ms_hi ms_lo w ξ hξ
  have hη_hi_lo : mt_lo.rel (targetInclModel hδ' hle mt_hi mt_lo (D_hi w)) η_hi :=
    targetInclModel_rep hδ' hle mt_hi mt_lo (D_hi w) η_hi hη_hi
  obtain ⟨C⟩ := hD_hi.1
  let C_lo : FloerConnectionData (withWeightDatum x hδ' hle).raw :=
    transportConn x.raw.small.2.1 le_rfl hδ' hle C
  have h1 : FloerWeakEquation C_lo .trajectory ξ η_lo := hD_lo.weak C_lo hξ_lo hη_lo
  have h2 : FloerWeakEquation C .trajectory ξ η_hi := hD_hi.weak C hξ hη_hi
  have h1' : FloerWeakEquation C .trajectory ξ η_lo := weakEquation_of_transportConn h1
  have hae : AEEqOnPlane η_lo η_hi :=
    FloerOperatorBound.weak_unique_ae C h1' h2
  exact mt_lo.isRealization.unique _ _ _
    (mt_lo.ae_rep _ η_lo η_hi hη_lo hae (mt_lo.isRealization.rep_mem _ _ hη_hi_lo)) hη_hi_lo

/-! ### Smooth 1D-axial multiplier Sobolev continuity -/

private lemma locallyIntegrableOn_continuous_mul' {U : Set PlaneCoord} {a f : PlaneCoord → ℝ}
    (ha : Continuous a) (hf : LocallyIntegrableOn f U volume) :
    LocallyIntegrableOn (fun y => a y * f y) U volume := by
  intro x hx
  obtain ⟨s, hs, hint⟩ := hf x hx
  let t : Set PlaneCoord := {y | ‖a y‖ ≤ ‖a x‖ + 1}
  have ht : t ∈ 𝓝 x := ha.continuousAt.norm.eventually (Iic_mem_nhds (lt_add_one _))
  refine ⟨s ∩ t, Filter.inter_mem hs (nhdsWithin_le_nhds ht), ?_⟩
  have hmeas : MeasurableSet t := (isClosed_le ha.norm continuous_const).measurableSet
  have hbdd : ∀ᵐ y ∂volume.restrict (s ∩ t), ‖a y‖ ≤ ‖a x‖ + 1 :=
    ae_mono (Measure.restrict_mono inter_subset_right le_rfl)
      ((ae_restrict_mem hmeas).mono fun y hy => hy)
  exact (hint.mono_set inter_subset_left).bdd_mul' ha.aestronglyMeasurable hbdd

private lemma locallyIntegrableOn_congr_ae' {U : Set PlaneCoord} {f f' : PlaneCoord → ℝ}
    (hf : f =ᵐ[volume.restrict U] f') (h : LocallyIntegrableOn f U volume) :
    LocallyIntegrableOn f' U volume := by
  intro x hx
  obtain ⟨s, hs, hint⟩ := h x hx
  refine ⟨s ∩ U, Filter.inter_mem hs self_mem_nhdsWithin, ?_⟩
  exact (hint.mono_set inter_subset_left).congr_fun_ae
    (ae_mono (Measure.restrict_mono inter_subset_right le_rfl) hf)

private lemma weakDeriv_congr_both' {U : Set PlaneCoord} (_hU : IsOpen U) {v : PlaneCoord}
    {f f' g g' : PlaneCoord → ℝ}
    (hf : f =ᵐ[volume.restrict U] f') (hg : g =ᵐ[volume.restrict U] g')
    (h : chartWeakDeriv U v f g) : chartWeakDeriv U v f' g' := by
  refine ⟨locallyIntegrableOn_congr_ae' hf h.1, locallyIntegrableOn_congr_ae' hg h.2.1, ?_⟩
  intro φ hφ
  have h1 : (∫ x in U, f' x * fderiv ℝ φ x v) = ∫ x in U, f x * fderiv ℝ φ x v :=
    integral_congr_ae (hf.symm.mono fun x hx => by dsimp only; rw [hx])
  have h2 : (∫ x in U, g' x * φ x) = ∫ x in U, g x * φ x :=
    integral_congr_ae (hg.symm.mono fun x hx => by dsimp only; rw [hx])
  rw [h1, h2, h.2.2 φ hφ]

private lemma word_unique' {U : Set PlaneCoord} (hU : IsOpen U) (w : List PlaneCoord)
    {f g₁ g₂ : PlaneCoord → ℝ}
    (h₁ : chartWeakDerivWord U w f g₁) (h₂ : chartWeakDerivWord U w f g₂) :
    g₁ =ᵐ[volume.restrict U] g₂ := by
  induction w generalizing g₁ g₂ with
  | nil => exact h₁.symm.trans h₂
  | cons v w ih =>
    obtain ⟨a₁, hw₁, hd₁⟩ := h₁
    obtain ⟨a₂, hw₂, hd₂⟩ := h₂
    have ha := ih hw₁ hw₂
    have hd₁' := weakDeriv_congr_both' hU ha EventuallyEq.rfl hd₁
    exact ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Bridge.weak_unique
      hU hd₁' hd₂

private lemma weakDeriv_finset_sum' {ι : Type*} (s : Finset ι) {U : Set PlaneCoord}
    (hU : IsOpen U) {v : PlaneCoord} {f g : ι → PlaneCoord → ℝ}
    (h : ∀ j ∈ s, chartWeakDeriv U v (f j) (g j)) :
    chartWeakDeriv U v (fun y => ∑ j ∈ s, f j y) (fun y => ∑ j ∈ s, g j y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Seminorm.weakDeriv_zero U v
  | insert ha ih =>
    rename_i a s
    simp only [Finset.sum_insert ha]
    exact Seminorm.weakDeriv_add hU (h a (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma weakDeriv_mul_smooth_open {U : Set PlaneCoord} (hU : IsOpen U) {v : PlaneCoord}
    {a f g : PlaneCoord → ℝ} (ha : ContDiff ℝ ∞ a) (hfg : chartWeakDeriv U v f g) :
    chartWeakDeriv U v (fun y => a y * f y)
      (fun y => a y * g y + fderiv ℝ a y v * f y) := by
  have ha1 : ContDiff ℝ 1 a := ha.of_le (by simp)
  have hda : Continuous (fun y => fderiv ℝ a y v) :=
    (ha1.continuous_fderiv le_rfl).clm_apply continuous_const
  have hloc1 : LocallyIntegrableOn (fun y => a y * f y) U volume :=
    locallyIntegrableOn_continuous_mul' ha.continuous hfg.1
  have hloc2 : LocallyIntegrableOn (fun y => a y * g y + fderiv ℝ a y v * f y) U volume :=
    (locallyIntegrableOn_continuous_mul' ha.continuous hfg.2.1).add
      (locallyIntegrableOn_continuous_mul' hda hfg.1)
  refine ⟨hloc1, hloc2, fun φ hφ => ?_⟩
  have haφ : IsChartTestFunction U (fun y => a y * φ y) := by
    refine ⟨fun m => (ha.of_le (mod_cast le_top)).mul (hφ.1 m),
      hφ.2.1.mul_left, (tsupport_mul_subset_right (f := a) (g := φ)).trans hφ.2.2⟩
  have hfderiv : ∀ y, fderiv ℝ (fun z => a z * φ z) y v =
      a y * fderiv ℝ φ y v + fderiv ℝ a y v * φ y := by
    intro y
    have hda' : HasFDerivAt a (fderiv ℝ a y) y := (ha.differentiable (by simp) y).hasFDerivAt
    have hdφ' : HasFDerivAt φ (fderiv ℝ φ y) y := ((hφ.1 1).differentiable le_rfl y).hasFDerivAt
    have hmul := (hda'.mul hdφ').fderiv
    have := congrArg (fun L => L v) hmul
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul] at this
    linarith
  have hstep := hfg.2.2 (fun y => a y * φ y) haφ
  have hφ1 : ContDiff ℝ 1 φ := hφ.1 1
  have hdφc : Continuous (fun y => fderiv ℝ φ y v) :=
    (hφ1.continuous_fderiv le_rfl).clm_apply continuous_const
  have hd0 : ∀ y, y ∉ tsupport φ → fderiv ℝ φ y v = 0 := by
    intro y hy
    have : fderiv ℝ φ y = 0 := by
      by_contra hne
      exact hy (support_fderiv_subset ℝ hne)
    rw [this]; rfl
  have h0 : ∀ y, y ∉ tsupport φ → φ y = 0 := fun y hy => image_eq_zero_of_nmem_tsupport hy
  have i1 : IntegrableOn (fun y => (a y * f y) * fderiv ℝ φ y v) U volume :=
    Seminorm.integrableOn_mul_test hU hloc1 hdφc hφ.2.1 hφ.2.2 hd0
  have i2 : IntegrableOn (fun y => (fderiv ℝ a y v * f y) * φ y) U volume :=
    Seminorm.integrableOn_mul_test hU
      (locallyIntegrableOn_continuous_mul' hda hfg.1) hφ1.continuous hφ.2.1 hφ.2.2 h0
  have i3 : IntegrableOn (fun y => (a y * g y) * φ y) U volume :=
    Seminorm.integrableOn_mul_test hU
      (locallyIntegrableOn_continuous_mul' ha.continuous hfg.2.1) hφ1.continuous hφ.2.1 hφ.2.2 h0
  have hlhs : (∫ y in U, f y * fderiv ℝ (fun z => a z * φ z) y v) =
      (∫ y in U, (a y * f y) * fderiv ℝ φ y v) +
      (∫ y in U, (fderiv ℝ a y v * f y) * φ y) := by
    rw [← integral_add i1 i2]
    refine setIntegral_congr_fun hU.measurableSet fun y _ => ?_
    rw [hfderiv y]; ring
  have hrhs : (∫ y in U, g y * (a y * φ y)) = ∫ y in U, (a y * g y) * φ y :=
    setIntegral_congr_fun hU.measurableSet fun y _ => by ring
  rw [hlhs, hrhs] at hstep
  have hadd : (∫ y in U, (a y * g y + fderiv ℝ a y v * f y) * φ y) =
      (∫ y in U, (a y * g y) * φ y) + (∫ y in U, (fderiv ℝ a y v * f y) * φ y) := by
    rw [← integral_add i3 i2]
    exact setIntegral_congr_fun hU.measurableSet fun y _ => by ring
  rw [hadd]; linarith

/-- 1D axial Leibniz jet for multiplying `f` by a smooth function `a (y 1)`. -/
private def axialJet (a : ℝ → ℝ) (G : ℕ × ℕ → PlaneCoord → ℝ) (ab : ℕ × ℕ) (y : PlaneCoord) : ℝ :=
  ∑ j ∈ Finset.range (ab.2 + 1),
    (Nat.choose ab.2 j : ℝ) * iteratedDeriv (ab.2 - j) a (y 1) * G (ab.1, j) y

private lemma mem_multiIndices_iff' {m : ℕ} {ab : ℕ × ℕ} :
    ab ∈ chartMultiIndices m ↔ ab.1 + ab.2 ≤ m := by
  simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

private lemma contDiff_iteratedDeriv' {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (r : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv r a) := by
  induction r with
  | zero => simpa using ha
  | succ r ih =>
    rw [iteratedDeriv_succ]
    exact (contDiff_infty_iff_deriv.mp ih).2

private lemma iteratedDeriv_axial_cont (a : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) (r : ℕ) :
    ContDiff ℝ ∞ (fun y : PlaneCoord => iteratedDeriv r a (y 1)) :=
  (contDiff_iteratedDeriv' ha r).comp
    (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff

private lemma fderiv_axial_apply (a : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) (y : PlaneCoord) (d : Fin 2) :
    fderiv ℝ (fun z : PlaneCoord => a (z 1)) y (planeDir d) =
      if d = 1 then deriv a (y 1) else 0 := by
  have h1 : HasFDerivAt (fun z : PlaneCoord => z 1)
      (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ) y :=
    (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).hasFDerivAt
  have h2 : HasDerivAt a (deriv a (y 1)) (y 1) :=
    (ha.differentiable (by simp) (y 1)).hasDerivAt
  have hc := h2.hasFDerivAt.comp y h1
  change fderiv ℝ (a ∘ fun z : PlaneCoord => z 1) y (planeDir d) = _
  rw [hc.fderiv]
  fin_cases d <;> simp [planeDir, EuclideanSpace.single_apply]

private lemma axialJet_weak {U : Set PlaneCoord} (hU : IsOpen U) {m : ℕ}
    {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    {f : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ}
    (hG : ∀ ab ∈ chartMultiIndices m, chartWeakDerivMulti U ab f (G ab))
    {p q : ℕ} (hpq : p + q ≤ m) :
    chartWeakDerivMulti U (p, q) (fun y => a (y 1) * f y) (axialJet a G (p, q)) := by
  induction p with
  | zero =>
    induction q with
    | zero =>
      have h0 := hG (0, 0) (mem_multiIndices_iff'.2 (by omega))
      change f =ᵐ[volume.restrict U] G (0, 0) at h0
      refine h0.mono fun y hy => ?_
      simp [axialJet, hy]
    | succ q ih =>
      have hstep : ∀ j ≤ q, chartWeakDeriv U (planeDir 1) (G (0, j)) (G (0, j + 1)) := by
        intro j hj
        have h1 := hG (0, j + 1) (mem_multiIndices_iff'.2 (by omega))
        change ∃ h, chartWeakDerivMulti U (0, j) f h ∧
          chartWeakDeriv U (planeDir 1) h (G (0, j + 1)) at h1
        obtain ⟨h, hh, hd⟩ := h1
        have heq := word_unique' hU _ hh (hG (0, j) (mem_multiIndices_iff'.2 (by omega)))
        exact weakDeriv_congr_both' hU heq EventuallyEq.rfl hd
      have hmul : ∀ j ∈ Finset.range (q + 1),
          chartWeakDeriv U (planeDir 1)
            (fun y => (Nat.choose q j : ℝ) * (iteratedDeriv (q - j) a (y 1) * G (0, j) y))
            (fun y => (Nat.choose q j : ℝ) *
              (iteratedDeriv (q - j) a (y 1) * G (0, j + 1) y +
                iteratedDeriv (q - j + 1) a (y 1) * G (0, j) y)) := by
        intro j hj
        have hjq : j ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hcd : ContDiff ℝ ∞ (iteratedDeriv (q - j) a) :=
          contDiff_iteratedDeriv' ha (q - j)
        have hd := weakDeriv_mul_smooth_open hU (iteratedDeriv_axial_cont a ha (q - j)) (hstep j hjq)
        have hd' : chartWeakDeriv U (planeDir 1)
            (fun y => iteratedDeriv (q - j) a (y 1) * G (0, j) y)
            (fun y => iteratedDeriv (q - j) a (y 1) * G (0, j + 1) y +
              iteratedDeriv (q - j + 1) a (y 1) * G (0, j) y) :=
          weakDeriv_congr_both' hU EventuallyEq.rfl
            (Eventually.of_forall fun y => by
              rw [fderiv_axial_apply (iteratedDeriv (q - j) a) hcd y 1, if_pos rfl,
                ← iteratedDeriv_succ]) hd
        exact Seminorm.weakDeriv_smul _ hd'
      have hsum := weakDeriv_finset_sum' (Finset.range (q + 1)) hU hmul
      refine ⟨axialJet a G (0, q), ih (by omega), ?_⟩
      refine weakDeriv_congr_both' hU
        (Eventually.of_forall fun y => by
          simp only [axialJet]
          exact Finset.sum_congr rfl fun j _ => by ring)
        (Eventually.of_forall fun y => ?_) hsum
      simp only [axialJet]
      have hsplit :
          (∑ j ∈ Finset.range (q + 1),
            (Nat.choose q j : ℝ) *
              (iteratedDeriv (q - j) a (y 1) * G (0, j + 1) y +
                iteratedDeriv (q - j + 1) a (y 1) * G (0, j) y)) =
          (∑ j ∈ Finset.range (q + 1),
            (Nat.choose q j : ℝ) * iteratedDeriv (q - j) a (y 1) * G (0, j + 1) y) +
          (∑ j ∈ Finset.range (q + 1),
            (Nat.choose q j : ℝ) * iteratedDeriv (q + 1 - j) a (y 1) * G (0, j) y) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjq : j ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hp : q + 1 - j = q - j + 1 := by omega
        rw [hp]; ring
      rw [hsplit]
      rw [Finset.sum_range_succ' (f := fun j =>
        (Nat.choose (q + 1) j : ℝ) * iteratedDeriv (q + 1 - j) a (y 1) * G (0, j) y)]
      rw [Finset.sum_range_succ (f := fun j =>
        (Nat.choose q j : ℝ) * iteratedDeriv (q - j) a (y 1) * G (0, j + 1) y)]
      rw [Finset.sum_range_succ' (f := fun j =>
        (Nat.choose q j : ℝ) * iteratedDeriv (q + 1 - j) a (y 1) * G (0, j) y)]
      rw [Finset.sum_range_succ (f := fun j =>
        (Nat.choose (q + 1) (j + 1) : ℝ) * iteratedDeriv (q + 1 - (j + 1)) a (y 1) * G (0, j + 1) y)]
      have hcomb : ∀ k ∈ Finset.range q,
          (Nat.choose q k : ℝ) * iteratedDeriv (q - k) a (y 1) * G (0, k + 1) y +
          (Nat.choose q (k + 1) : ℝ) * iteratedDeriv (q + 1 - (k + 1)) a (y 1) * G (0, k + 1) y =
          (Nat.choose (q + 1) (k + 1) : ℝ) * iteratedDeriv (q + 1 - (k + 1)) a (y 1) * G (0, k + 1) y := by
        intro k _
        have hch : (Nat.choose (q + 1) (k + 1) : ℝ) = (Nat.choose q k : ℝ) + (Nat.choose q (k + 1) : ℝ) := by
          exact_mod_cast Nat.choose_succ_succ q k
        have hsub : q + 1 - (k + 1) = q - k := by omega
        rw [hsub, hch]; ring
      have hsum_eq :
          (∑ k ∈ Finset.range q,
            (Nat.choose q k : ℝ) * iteratedDeriv (q - k) a (y 1) * G (0, k + 1) y) +
          (∑ k ∈ Finset.range q,
            (Nat.choose q (k + 1) : ℝ) * iteratedDeriv (q + 1 - (k + 1)) a (y 1) * G (0, k + 1) y) =
          ∑ k ∈ Finset.range q,
            (Nat.choose (q + 1) (k + 1) : ℝ) * iteratedDeriv (q + 1 - (k + 1)) a (y 1) * G (0, k + 1) y := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl hcomb
      have hq0 : q + 1 - (q + 1) = 0 := by omega
      have hqq : q - q = 0 := by omega
      simp only [hq0, hqq, Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, one_mul,
        Nat.sub_zero]
      linarith
  | succ p ih =>
    have hstep : ∀ j ≤ q, chartWeakDeriv U (planeDir 0) (G (p, j)) (G (p + 1, j)) := by
      intro j hj
      have h1 := hG (p + 1, j) (mem_multiIndices_iff'.2 (by omega))
      change ∃ h, chartWeakDerivMulti U (p, j) f h ∧
        chartWeakDeriv U (planeDir 0) h (G (p + 1, j)) at h1
      obtain ⟨h, hh, hd⟩ := h1
      have heq := word_unique' hU _ hh (hG (p, j) (mem_multiIndices_iff'.2 (by omega)))
      exact weakDeriv_congr_both' hU heq EventuallyEq.rfl hd
    have hmul : ∀ j ∈ Finset.range (q + 1),
        chartWeakDeriv U (planeDir 0)
          (fun y => (Nat.choose q j : ℝ) * (iteratedDeriv (q - j) a (y 1) * G (p, j) y))
          (fun y => (Nat.choose q j : ℝ) * (iteratedDeriv (q - j) a (y 1) * G (p + 1, j) y)) := by
      intro j hj
      have hjq : j ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hcd : ContDiff ℝ ∞ (iteratedDeriv (q - j) a) :=
        contDiff_iteratedDeriv' ha (q - j)
      have hd := weakDeriv_mul_smooth_open hU (iteratedDeriv_axial_cont a ha (q - j)) (hstep j hjq)
      have hd' : chartWeakDeriv U (planeDir 0)
          (fun y => iteratedDeriv (q - j) a (y 1) * G (p, j) y)
          (fun y => iteratedDeriv (q - j) a (y 1) * G (p + 1, j) y) :=
        weakDeriv_congr_both' hU EventuallyEq.rfl
          (Eventually.of_forall fun y => by
            rw [fderiv_axial_apply (iteratedDeriv (q - j) a) hcd y 0,
              if_neg (by decide : (0 : Fin 2) ≠ 1), zero_mul, add_zero]) hd
      exact Seminorm.weakDeriv_smul _ hd'
    have hsum := weakDeriv_finset_sum' (Finset.range (q + 1)) hU hmul
    refine ⟨axialJet a G (p, q), ih (by omega), ?_⟩
    refine weakDeriv_congr_both' hU
      (Eventually.of_forall fun y => by simp only [axialJet]; exact Finset.sum_congr rfl fun _ _ => by ring)
      (Eventually.of_forall fun y => by simp only [axialJet]; exact Finset.sum_congr rfl fun _ _ => by ring)
      hsum

private lemma chartSobolevENorm_mul_axial_le {U : Set PlaneCoord} (hU : IsOpen U) {m : ℕ}
    {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ j ≤ m, ∀ y ∈ U, |iteratedDeriv j a (y 1)| ≤ M)
    {f : PlaneCoord → ℝ} (hf : IsChartSobolev U m 2 f) :
    chartSobolevENorm U m 2 (fun y => a (y 1) * f y) ≤
      ENNReal.ofReal ((m + 1 : ℝ) * (2 : ℝ) ^ m * M) * chartSobolevENorm U m 2 f := by
  set C : ℝ := (m + 1 : ℝ) * (2 : ℝ) ^ m * M
  have hC0 : 0 ≤ C := by positivity
  have hjet_le : ∀ G, HasChartWeakJet U m 2 f G →
      chartSobolevENorm U m 2 (fun y => a (y 1) * f y) ≤
        ENNReal.ofReal C * (chartJetNormPow U m 2 G) ^ (1 / (2 : ℝ≥0∞).toReal) := by
    intro G hG
    have hax : HasChartWeakJet U m 2 (fun y => a (y 1) * f y) (axialJet a G) := by
      intro ab hab
      have hmem : ab.1 + ab.2 ≤ m := mem_multiIndices_iff'.1 hab
      refine ⟨axialJet_weak hU ha (fun cd hcd => (hG cd hcd).1) hmem, ?_⟩
      have hfn : axialJet a G ab = fun y => ∑ j ∈ Finset.range (ab.2 + 1),
          (Nat.choose ab.2 j : ℝ) * iteratedDeriv (ab.2 - j) a (y 1) * G (ab.1, j) y := rfl
      rw [hfn]
      refine memℒp_finset_sum (Finset.range (ab.2 + 1)) fun j hj => ?_
      have hjab : j ≤ ab.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hcd : (ab.1, j) ∈ chartMultiIndices m := mem_multiIndices_iff'.2 (by omega)
      have hmeas : AEStronglyMeasurable
          (fun y => (Nat.choose ab.2 j : ℝ) * iteratedDeriv (ab.2 - j) a (y 1) * G (ab.1, j) y)
          (volume.restrict U) :=
        (aestronglyMeasurable_const.mul
          (iteratedDeriv_axial_cont a ha (ab.2 - j)).continuous.aestronglyMeasurable).mul
          (hG _ hcd).2.aestronglyMeasurable
      refine ((hG _ hcd).2.norm.const_mul ((Nat.choose ab.2 j : ℝ) * M)).mono' hmeas ?_
      refine (ae_restrict_mem hU.measurableSet).mono fun y hy => ?_
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), mul_assoc, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      exact mul_le_mul_of_nonneg_right (hbd (ab.2 - j) (by omega) y hy) (abs_nonneg _)
    have hpow_le : chartJetNormPow U m 2 (axialJet a G) ≤
        ENNReal.ofReal (C ^ 2) * chartJetNormPow U m 2 G := by
      unfold chartJetNormPow
      rw [Finset.mul_sum]
      have htwo : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      simp only [htwo]
      have hterm : ∀ ab ∈ chartMultiIndices m,
          ∫⁻ y in U, (‖axialJet a G ab y‖₊ : ℝ≥0∞) ^ (2 : ℝ) ≤
            ENNReal.ofReal (((2 : ℝ) ^ m * M) ^ 2) *
              ∑ j ∈ Finset.range (ab.2 + 1),
                ∫⁻ y in U, (‖G (ab.1, j) y‖₊ : ℝ≥0∞) ^ (2 : ℝ) := by
        intro ab hab
        have hmem : ab.1 + ab.2 ≤ m := mem_multiIndices_iff'.1 hab
        rw [← lintegral_finset_sum' _ (fun j _ => by
          have hj : j ≤ ab.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ‹_›)
          have hcd : (ab.1, j) ∈ chartMultiIndices m := mem_multiIndices_iff'.2 (by omega)
          exact (hG _ hcd).2.aestronglyMeasurable.enorm.pow_const (2 : ℝ))]
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine MeasureTheory.setLIntegral_mono_ae' hU.measurableSet (Eventually.of_forall fun y hy => ?_)
        have hsq_eq : ∀ r : ℝ, (‖r‖₊ : ℝ≥0∞) ^ (2 : ℝ) = ENNReal.ofReal (r ^ 2) := fun r => by
          rw [ENNReal.rpow_two, ← ENNReal.coe_pow, ENNReal.ofReal_eq_coe_nnreal (sq_nonneg r)]
          congr 1; ext; simp [sq_abs]
        simp only [hsq_eq]
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
          ← ENNReal.ofReal_mul (sq_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hcs : (axialJet a G ab y) ^ 2 ≤
            (∑ j ∈ Finset.range (ab.2 + 1),
              ((Nat.choose ab.2 j : ℝ) * iteratedDeriv (ab.2 - j) a (y 1)) ^ 2) *
            (∑ j ∈ Finset.range (ab.2 + 1), (G (ab.1, j) y) ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
        refine hcs.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        have hsum_ch : ∑ j ∈ Finset.range (ab.2 + 1),
            ((Nat.choose ab.2 j : ℝ) * iteratedDeriv (ab.2 - j) a (y 1)) ^ 2 ≤
            (∑ j ∈ Finset.range (ab.2 + 1), (Nat.choose ab.2 j : ℝ) * M) ^ 2 := by
          have h1 : ∀ j ∈ Finset.range (ab.2 + 1),
              ((Nat.choose ab.2 j : ℝ) * iteratedDeriv (ab.2 - j) a (y 1)) ^ 2 ≤
                ((Nat.choose ab.2 j : ℝ) * M) ^ 2 := fun j hj => by
            have hjab : j ≤ ab.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            rw [mul_pow, mul_pow]
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            rw [← sq_abs (iteratedDeriv (ab.2 - j) a (y 1))]
            exact pow_le_pow_left₀ (abs_nonneg _) (hbd (ab.2 - j) (by omega) y hy) 2
          refine (Finset.sum_le_sum h1).trans ?_
          exact Finset.sum_sq_le_sq_sum_of_nonneg fun j _ =>
            mul_nonneg (Nat.cast_nonneg _) hM
        refine hsum_ch.trans ?_
        rw [← Finset.sum_mul]
        have hbinom : (∑ j ∈ Finset.range (ab.2 + 1), (Nat.choose ab.2 j : ℝ)) = (2 : ℝ) ^ ab.2 := by
          exact_mod_cast Nat.sum_range_choose ab.2
        rw [hbinom]
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num) (by omega : ab.2 ≤ m)) hM
      calc ∑ ab ∈ chartMultiIndices m, ∫⁻ y in U, (‖axialJet a G ab y‖₊ : ℝ≥0∞) ^ (2 : ℝ)
          ≤ ∑ ab ∈ chartMultiIndices m,
              ENNReal.ofReal (((2 : ℝ) ^ m * M) ^ 2) *
                ∑ j ∈ Finset.range (ab.2 + 1), ∫⁻ y in U, (‖G (ab.1, j) y‖₊ : ℝ≥0∞) ^ (2 : ℝ) :=
            Finset.sum_le_sum hterm
        _ ≤ ∑ ab ∈ chartMultiIndices m,
              ENNReal.ofReal (((2 : ℝ) ^ m * M) ^ 2) *
                ∑ cd ∈ chartMultiIndices m, ∫⁻ y in U, (‖G cd y‖₊ : ℝ≥0∞) ^ (2 : ℝ) := by
            refine Finset.sum_le_sum fun ab hab => mul_le_mul_left' ?_ _
            have hmem : ab.1 + ab.2 ≤ m := mem_multiIndices_iff'.1 hab
            have hinj : Function.Injective (fun j : ℕ => (ab.1, j)) := fun _ _ h => (Prod.mk.inj h).2
            rw [← Finset.sum_image (f := fun cd => ∫⁻ y in U, (‖G cd y‖₊ : ℝ≥0∞) ^ (2 : ℝ))
              (fun _ _ _ _ h => hinj h)]
            refine Finset.sum_le_sum_of_subset ?_
            intro cd hcd
            rcases Finset.mem_image.mp hcd with ⟨j, hj, rfl⟩
            have hjab : j ≤ ab.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            exact mem_multiIndices_iff'.2 (by omega)
        _ = (chartMultiIndices m).card * ENNReal.ofReal (((2 : ℝ) ^ m * M) ^ 2) *
              ∑ cd ∈ chartMultiIndices m, ∫⁻ y in U, (‖G cd y‖₊ : ℝ≥0∞) ^ (2 : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
        _ ≤ ENNReal.ofReal (C ^ 2) *
              ∑ cd ∈ chartMultiIndices m, ∫⁻ y in U, (‖G cd y‖₊ : ℝ≥0∞) ^ (2 : ℝ) := by
            refine mul_le_mul_right' ?_ _
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hcard : ((chartMultiIndices m).card : ℝ) ≤ ((m + 1 : ℝ) ^ 2) := by
              have hsub : chartMultiIndices m ⊆ Finset.range (m + 1) ×ˢ Finset.range (m + 1) :=
                Finset.filter_subset _ _
              have hc : (chartMultiIndices m).card ≤ (m + 1) * (m + 1) := by
                simpa [Finset.card_product, Finset.card_range] using Finset.card_le_card hsub
              have hc' : ((chartMultiIndices m).card : ℝ) ≤ ((m + 1 : ℝ) * (m + 1 : ℝ)) := by
                exact_mod_cast hc
              simpa [sq] using hc'
            have hCsq : C ^ 2 = (m + 1 : ℝ) ^ 2 * ((2 : ℝ) ^ m * M) ^ 2 := by
              dsimp only [C]; ring
            rw [hCsq]
            exact mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
        _ = ∑ cd ∈ chartMultiIndices m,
              ENNReal.ofReal (C ^ 2) * ∫⁻ y in U, (‖G cd y‖₊ : ℝ≥0∞) ^ (2 : ℝ) := by
            rw [Finset.mul_sum]
    have hinf : chartSobolevENorm U m 2 (fun y => a (y 1) * f y) ≤
        (chartJetNormPow U m 2 (axialJet a G)) ^ (1 / (2 : ℝ≥0∞).toReal) := by
      unfold chartSobolevENorm chartSobolevNormPow
      exact ENNReal.rpow_le_rpow (iInf₂_le (axialJet a G) hax) (by positivity)
    refine hinf.trans ?_
    have hr := ENNReal.rpow_le_rpow hpow_le (show (0 : ℝ) ≤ 1 / (2 : ℝ≥0∞).toReal by positivity)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)] at hr
    have hC_rpow : ENNReal.ofReal (C ^ 2) ^ (1 / (2 : ℝ≥0∞).toReal) = ENNReal.ofReal C := by
      rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num, sq, ENNReal.ofReal_mul hC0, ← sq,
        ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    rw [hC_rpow] at hr
    exact hr
  by_cases hCzero : C = 0
  · obtain ⟨G, hG⟩ := hf
    have h0 := hjet_le G hG
    rw [hCzero, ENNReal.ofReal_zero, zero_mul] at h0
    exact h0.trans (zero_le _)
  · have hCpos : 0 < ENNReal.ofReal C := ENNReal.ofReal_pos.mpr (lt_of_le_of_ne hC0 (Ne.symm hCzero))
    have hCtop : ENNReal.ofReal C ≠ ⊤ := ENNReal.ofReal_ne_top
    have hpow_inf : (chartSobolevENorm U m 2 (fun y => a (y 1) * f y) / ENNReal.ofReal C) ^ (2 : ℝ) ≤
        chartSobolevNormPow U m 2 f := by
      unfold chartSobolevNormPow
      refine le_iInf₂ fun G hG => ?_
      have hG' : chartSobolevENorm U m 2 (fun y => a (y 1) * f y) / ENNReal.ofReal C ≤
          (chartJetNormPow U m 2 G) ^ (1 / (2 : ℝ≥0∞).toReal) :=
        ENNReal.div_le_of_le_mul' (hjet_le G hG)
      have hr := ENNReal.rpow_le_rpow hG' (show (0 : ℝ) ≤ 2 by norm_num)
      rw [← ENNReal.rpow_mul, show (2 : ℝ≥0∞).toReal = 2 by norm_num,
        one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one] at hr
      exact hr
    have hr := ENNReal.rpow_le_rpow hpow_inf (show (0 : ℝ) ≤ 1 / (2 : ℝ≥0∞).toReal by positivity)
    rw [← ENNReal.rpow_mul, show (2 : ℝ≥0∞).toReal = 2 by norm_num,
      mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one] at hr
    calc chartSobolevENorm U m 2 (fun y => a (y 1) * f y)
        = ENNReal.ofReal C * (chartSobolevENorm U m 2 (fun y => a (y 1) * f y) / ENNReal.ofReal C) := by
          rw [ENNReal.mul_div_cancel hCpos.ne' hCtop]
      _ ≤ ENNReal.ofReal C * chartSobolevENorm U m 2 f := by
          unfold chartSobolevENorm
          rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num]
          exact mul_le_mul_left' hr _

/-! ### Joint continuity of derivatives of `s ↦ exp (α * absSmooth s)` -/

private noncomputable def expAbsPoly : ℕ → ℝ × ℝ → ℝ
  | 0, _ => 1
  | j + 1, p =>
      p.1 * deriv absSmooth p.2 * expAbsPoly j p + fderiv ℝ (expAbsPoly j) p (0, 1)

private lemma contDiff_expAbsPoly (j : ℕ) : ContDiff ℝ ∞ (expAbsPoly j) := by
  induction j with
  | zero => exact contDiff_const
  | succ j ih =>
    have hda : ContDiff ℝ ∞ (deriv absSmooth) :=
      (contDiff_infty_iff_deriv.mp contDiff_absSmooth).2
    have h1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => p.1 * deriv absSmooth p.2 * expAbsPoly j p) :=
      (contDiff_fst.mul (hda.comp contDiff_snd)).mul ih
    have h2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => fderiv ℝ (expAbsPoly j) p (0, 1)) :=
      (ih.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)).clm_apply contDiff_const
    exact h1.add h2

private lemma deriv_expAbsPoly_snd (j : ℕ) (α s : ℝ) :
    deriv (fun t => expAbsPoly j (α, t)) s = fderiv ℝ (expAbsPoly j) (α, s) (0, 1) := by
  have h1 : HasFDerivAt (fun t : ℝ => (α, t))
      (ContinuousLinearMap.inr ℝ ℝ ℝ) s :=
    (hasFDerivAt_const α s).prod (hasFDerivAt_id s)
  have h2 : HasFDerivAt (expAbsPoly j) (fderiv ℝ (expAbsPoly j) (α, s)) (α, s) :=
    ((contDiff_expAbsPoly j).differentiable (by simp) (α, s)).hasFDerivAt
  have hc := (h2.comp s h1).hasDerivAt
  simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] using hc.deriv

private lemma iteratedDeriv_exp_absSmooth (j : ℕ) (α s : ℝ) :
    iteratedDeriv j (fun t => Real.exp (α * absSmooth t)) s =
      Real.exp (α * absSmooth s) * expAbsPoly j (α, s) := by
  induction j generalizing s with
  | zero => simp [expAbsPoly]
  | succ j ih =>
    rw [iteratedDeriv_succ]
    have hfn : iteratedDeriv j (fun t => Real.exp (α * absSmooth t)) =
        fun t => Real.exp (α * absSmooth t) * expAbsPoly j (α, t) := funext ih
    rw [hfn]
    have hd1 : HasDerivAt (fun t => Real.exp (α * absSmooth t))
        (Real.exp (α * absSmooth s) * (α * deriv absSmooth s)) s := by
      have ha : HasDerivAt absSmooth (deriv absSmooth s) s :=
        (contDiff_absSmooth.differentiable (by simp) s).hasDerivAt
      simpa [mul_comm] using (Real.hasDerivAt_exp (α * absSmooth s)).comp s (ha.const_mul α)
    have hd2 : HasDerivAt (fun t => expAbsPoly j (α, t))
        (fderiv ℝ (expAbsPoly j) (α, s) (0, 1)) s := by
      rw [← deriv_expAbsPoly_snd j α s]
      have hcd : ContDiff ℝ ∞ (fun t => expAbsPoly j (α, t)) :=
        (contDiff_expAbsPoly j).comp (contDiff_const.prod contDiff_id)
      exact (hcd.differentiable (by simp) s).hasDerivAt
    have hmul := (hd1.mul hd2).deriv
    rw [hmul, expAbsPoly]
    ring

private lemma eventually_iteratedDeriv_exp_absSmooth_small
    {K : Set PlaneCoord} (hK : IsCompact K) (m : ℕ) (α₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ α in 𝓝 α₀, ∀ j ≤ m, ∀ y ∈ K,
      |iteratedDeriv j (fun t => Real.exp (α * absSmooth t) - Real.exp (α₀ * absSmooth t)) (y 1)| ≤ ε := by
  have hsingle : ∀ j : ℕ, ∀ᶠ α in 𝓝 α₀, ∀ y ∈ K,
      |iteratedDeriv j (fun t => Real.exp (α * absSmooth t) - Real.exp (α₀ * absSmooth t)) (y 1)| ≤ ε := by
    intro j
    let F : ℝ × PlaneCoord → ℝ := fun p =>
      Real.exp (p.1 * absSmooth (p.2 1)) * expAbsPoly j (p.1, p.2 1) -
      Real.exp (α₀ * absSmooth (p.2 1)) * expAbsPoly j (α₀, p.2 1)
    have hF_cont : Continuous F := by
      have h1 : Continuous (fun p : ℝ × PlaneCoord => p.2 1) :=
        (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.comp continuous_snd
      have h2 : Continuous (fun p : ℝ × PlaneCoord => absSmooth (p.2 1)) :=
        contDiff_absSmooth.continuous.comp h1
      have h3 : Continuous (fun p : ℝ × PlaneCoord => expAbsPoly j (p.1, p.2 1)) :=
        (contDiff_expAbsPoly j).continuous.comp (continuous_fst.prod_mk h1)
      have h4 : Continuous (fun p : ℝ × PlaneCoord => expAbsPoly j (α₀, p.2 1)) :=
        (contDiff_expAbsPoly j).continuous.comp (continuous_const.prod_mk h1)
      exact ((Real.continuous_exp.comp (continuous_fst.mul h2)).mul h3).sub
        ((Real.continuous_exp.comp (continuous_const.mul h2)).mul h4)
    have hU : IsOpen {p : ℝ × PlaneCoord | |F p| < ε} :=
      isOpen_lt (continuous_abs.comp hF_cont) continuous_const
    have hsub : {α₀} ×ˢ K ⊆ {p : ℝ × PlaneCoord | |F p| < ε} := by
      rintro ⟨α, y⟩ ⟨hα, _⟩
      have hα' : α = α₀ := hα
      subst hα'
      simpa [F, sub_self, abs_zero] using hε
    obtain ⟨U, V, hUo, hVo, hαU, hKV, hUV⟩ :=
      generalized_tube_lemma isCompact_singleton hK hU hsub
    filter_upwards [hUo.mem_nhds (hαU rfl)] with α hα y hy
    have hlt : |F (α, y)| < ε := hUV ⟨hα, hKV hy⟩
    have hsub_d : iteratedDeriv j (fun t => Real.exp (α * absSmooth t) - Real.exp (α₀ * absSmooth t)) (y 1) =
        F (α, y) := by
      have hc1 : ContDiff ℝ ∞ (fun t => Real.exp (α * absSmooth t)) :=
        Real.contDiff_exp.comp (contDiff_const.mul contDiff_absSmooth)
      have hc2 : ContDiff ℝ ∞ (fun t => Real.exp (α₀ * absSmooth t)) :=
        Real.contDiff_exp.comp (contDiff_const.mul contDiff_absSmooth)
      have hsub_eq : iteratedDeriv j (fun t => Real.exp (α * absSmooth t) - Real.exp (α₀ * absSmooth t)) (y 1) =
          iteratedDeriv j (fun t => Real.exp (α * absSmooth t)) (y 1) -
          iteratedDeriv j (fun t => Real.exp (α₀ * absSmooth t)) (y 1) := by
        exact iteratedDeriv_sub (hc1.of_le (WithTop.coe_le_coe.mpr le_top))
          (hc2.of_le (WithTop.coe_le_coe.mpr le_top))
      rw [hsub_eq, iteratedDeriv_exp_absSmooth, iteratedDeriv_exp_absSmooth]
    rw [hsub_d]
    exact hlt.le
  have hall : ∀ᶠ α in 𝓝 α₀, ∀ j ∈ Finset.range (m + 1), ∀ y ∈ K,
      |iteratedDeriv j (fun t => Real.exp (α * absSmooth t) - Real.exp (α₀ * absSmooth t)) (y 1)| ≤ ε :=
    Filter.eventually_all_finset (Finset.range (m + 1)) |>.mpr fun j _ => hsingle j
  filter_upwards [hall] with α hα j hj y hy
  exact hα j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) y hy

private lemma tendsto_patchNorm_expWeight_sub {X : FloerCylinderInput} (P : FloerPatch X) (m : ℕ)
    {ξ : PlaneCoord → X.target.E} (hξ : X.IsLocalSobolev m ξ) (α₀ : ℝ) :
    Tendsto (fun α => chartSobolevNormVec P.region m 2
        (P.expr (fun y => (expWeight α y - expWeight α₀ y) • ξ y)))
      (𝓝 α₀) (𝓝 0) := by
  unfold chartSobolevNormVec
  have hsum0 : (0 : ℝ) = ∑ _i : Fin P.dim, (0 : ℝ) := by simp
  rw [hsum0]
  refine tendsto_finset_sum Finset.univ fun i _ => ?_
  have hf : IsChartSobolev P.region m 2 (fun y => P.expr ξ y i) := hξ P i
  have hfin : chartSobolevENorm P.region m 2 (fun y => P.expr ξ y i) ≠ ⊤ := by
    obtain ⟨G, hG⟩ := hf
    unfold chartSobolevENorm chartSobolevNormPow
    have hlt : chartJetNormPow P.region m 2 G < ⊤ := by
      unfold chartJetNormPow
      refine ENNReal.sum_lt_top.mpr fun ab hab => ?_
      have hlp := (hG ab hab).2
      rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num]
      exact MeasureTheory.lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (by norm_num) (by norm_num) hlp.2
    have hle : (⨅ G', ⨅ (_ : HasChartWeakJet P.region m 2 (fun y => P.expr ξ y i) G'),
        chartJetNormPow P.region m 2 G') ^ (1 / (2 : ℝ≥0∞).toReal) ≤
        (chartJetNormPow P.region m 2 G) ^ (1 / (2 : ℝ≥0∞).toReal) :=
      ENNReal.rpow_le_rpow (iInf₂_le G hG) (by positivity)
    exact ne_top_of_le_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) hlt.ne) hle
  set N0 : ℝ := (chartSobolevENorm P.region m 2 (fun y => P.expr ξ y i)).toReal
  have hN0 : 0 ≤ N0 := ENNReal.toReal_nonneg
  rw [Metric.tendsto_nhds]
  intro ε hε
  set C0 : ℝ := (m + 1 : ℝ) * (2 : ℝ) ^ m * (N0 + 1)
  have hC0 : 0 < C0 := by positivity
  have hM_pos : 0 < ε / (2 * C0) := div_pos hε (by positivity)
  filter_upwards [eventually_iteratedDeriv_exp_absSmooth_small P.isCompact_closure m α₀ hM_pos] with α hα
  unfold chartSobolevNorm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
  have ha : ContDiff ℝ ∞ (fun t => Real.exp (α * absSmooth t) - Real.exp (α₀ * absSmooth t)) :=
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_absSmooth)).sub
      (Real.contDiff_exp.comp (contDiff_const.mul contDiff_absSmooth))
  have hfn_eq : (fun y => P.expr (fun z => (expWeight α z - expWeight α₀ z) • ξ z) y i) =
      fun y => (Real.exp (α * absSmooth (y 1)) - Real.exp (α₀ * absSmooth (y 1))) * P.expr ξ y i := by
    funext y
    simp [FloerPatch.expr, expWeight, _root_.map_smul, Pi.smul_apply, smul_eq_mul]
  rw [hfn_eq]
  have hle := chartSobolevENorm_mul_axial_le P.isOpen_region ha hM_pos.le
    (fun j hj y hy => hα j hj y (subset_closure hy)) hf
  have htop : ENNReal.ofReal ((m + 1 : ℝ) * (2 : ℝ) ^ m * (ε / (2 * C0))) *
      chartSobolevENorm P.region m 2 (fun y => P.expr ξ y i) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  have htoR := ENNReal.toReal_mono htop hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at htoR
  calc (chartSobolevENorm P.region m 2
        (fun y => (Real.exp (α * absSmooth (y 1)) - Real.exp (α₀ * absSmooth (y 1))) * P.expr ξ y i)).toReal
      ≤ (m + 1 : ℝ) * (2 : ℝ) ^ m * (ε / (2 * C0)) * N0 := htoR
    _ ≤ (m + 1 : ℝ) * (2 : ℝ) ^ m * (ε / (2 * C0)) * (N0 + 1) := by
        refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = ε / 2 := by
        dsimp only [C0]; field_simp [hC0.ne']; ring
    _ < ε := half_lt_self hε

/-! ### Tail continuity under exponential weight perturbation -/

private lemma iteratedDeriv_exp_mul (α : ℝ) (r : ℕ) (s : ℝ) :
    iteratedDeriv r (fun t => Real.exp (α * t)) s = α ^ r * Real.exp (α * s) := by
  induction r generalizing s with
  | zero => simp
  | succ r ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv r (fun t => Real.exp (α * t)) =
      fun t => α ^ r * Real.exp (α * t) from funext ih]
    have hd : HasDerivAt (fun t => α ^ r * Real.exp (α * t))
        (α ^ r * (Real.exp (α * s) * α)) s := by
      have h1 : HasDerivAt (fun t => α * t) α s := by
        simpa using (hasDerivAt_id s).const_mul α
      exact ((Real.hasDerivAt_exp (α * s)).comp s h1).const_mul (α ^ r)
    rw [hd.deriv, pow_succ]; ring

private lemma volume_y1_eq_zero (N : ℝ) :
    (volume : Measure PlaneCoord) {y : PlaneCoord | y 1 = N} = 0 := by
  let V : Submodule ℝ PlaneCoord :=
    LinearMap.ker (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).toLinearMap
  have hpre : {y : PlaneCoord | y 1 = N} =
      (fun y : PlaneCoord => y + (-(N • planeDir 1))) ⁻¹' (V : Set PlaneCoord) := by
    ext y
    change y 1 = N ↔ (y + (-(N • planeDir 1))) 1 = 0
    simp [planeDir, EuclideanSpace.single_apply]
    constructor <;> intro h <;> linarith
  have hne : V ≠ ⊤ := by
    intro htop
    have hmem : (planeDir 1 : PlaneCoord) ∈ V := htop.symm ▸ Submodule.mem_top
    simp [V, planeDir, EuclideanSpace.single_apply] at hmem
  rw [hpre, MeasureTheory.measure_preimage_add_right]
  exact Measure.addHaar_submodule volume V hne

private lemma restrict_endPeriod_le_endStrip (N : ℝ) :
    (volume : Measure PlaneCoord).restrict (endPeriod N) ≤
      (volume : Measure PlaneCoord).restrict (endStrip N) := by
  let U : Set PlaneCoord := {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 < 1 ∧ N < y 1}
  have hsub : U ⊆ endStrip N := fun _ hy => hy.2.2
  have hae : (endPeriod N : Set PlaneCoord) =ᵐ[volume] U := by
    refine Filter.eventuallyEq_set.mpr ?_
    have hnull : (volume : Measure PlaneCoord) {y : PlaneCoord | y 1 = N} = 0 :=
      volume_y1_eq_zero N
    filter_upwards [compl_mem_ae_iff.mpr hnull] with y hy
    change (0 ≤ y 0 ∧ y 0 < 1 ∧ N ≤ y 1) ↔ (0 ≤ y 0 ∧ y 0 < 1 ∧ N < y 1)
    have hne : y 1 ≠ N := hy
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, lt_of_le_of_ne h3 hne.symm⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, h3.le⟩
  rw [Measure.restrict_congr_set hae]
  exact Measure.restrict_mono hsub le_rfl

private lemma tendsto_floerTailNorm_exp_sub {n m : ℕ} {δ δ' N : ℝ}
    (hN : 0 ≤ N) (hlt : δ' < δ)
    {f : PlaneCoord → Fin n → ℝ} (hf : IsFloerTail m δ N f)
    (α₀ : Set.Icc (0 : ℝ) (δ - δ')) :
    Tendsto (fun α : Set.Icc (0 : ℝ) (δ - δ') =>
        floerTailNorm m δ' N (fun y => (Real.exp ((α : ℝ) * y 1) - Real.exp ((α₀ : ℝ) * y 1)) • f y))
      (𝓝 α₀) (𝓝 0) := by
  obtain ⟨G, hG, hfin⟩ := hf
  let a : ℝ → ℝ → ℝ := fun α s => Real.exp (α * s) - Real.exp ((α₀ : ℝ) * s)
  have ha_smooth : ∀ α, ContDiff ℝ ∞ (a α) := fun α =>
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).sub
      (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have ha_deriv : ∀ α r s, iteratedDeriv r (a α) s =
      α ^ r * Real.exp (α * s) - (α₀ : ℝ) ^ r * Real.exp ((α₀ : ℝ) * s) := by
    intro α r s
    have h1 : ContDiff ℝ ∞ (fun t => Real.exp (α * t)) :=
      Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
    have h2 : ContDiff ℝ ∞ (fun t => Real.exp ((α₀ : ℝ) * t)) :=
      Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
    rw [show a α = (fun t => Real.exp (α * t)) - (fun t => Real.exp ((α₀ : ℝ) * t)) from rfl,
      iteratedDeriv_sub (h1.of_le (WithTop.coe_le_coe.mpr le_top))
        (h2.of_le (WithTop.coe_le_coe.mpr le_top)),
      iteratedDeriv_exp_mul, iteratedDeriv_exp_mul]
  let H : ℝ → Fin n → ℕ × ℕ → PlaneCoord → ℝ := fun α i ab y => axialJet (a α) (G i) ab y
  have hH_jet : ∀ α, FloerTailJet m N (fun y => (Real.exp (α * y 1) - Real.exp ((α₀ : ℝ) * y 1)) • f y) (H α) := by
    intro α i ab hab
    have hmem : ab.1 + ab.2 ≤ m := mem_multiIndices_iff'.1 hab
    refine ⟨axialJet_weak (Seminorm.isOpen_endStrip' N) (ha_smooth α)
      (fun cd hcd => (hG i cd hcd).1) hmem, ?_, ?_⟩
    · intro y
      dsimp only [H, axialJet]
      have hy1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir, EuclideanSpace.single_apply]
      rw [hy1]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjab : j ≤ ab.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [(hG i (ab.1, j) (mem_multiIndices_iff'.2 (by omega))).2.1 y]
    · dsimp only [H, axialJet]
      refine Finset.aestronglyMeasurable_sum _ fun j hj => ?_
      have hjab : j ≤ ab.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      exact (aestronglyMeasurable_const.mul
        (iteratedDeriv_axial_cont (a α) (ha_smooth α) (ab.2 - j)).continuous.aestronglyMeasurable).mul
        (hG i (ab.1, j) (mem_multiIndices_iff'.2 (by omega))).2.2
  have hδdiff : 0 ≤ δ - δ' := sub_nonneg.mpr hlt.le
  let K : ℕ × ℕ → ℝ := fun ab => ∑ j ∈ Finset.range (ab.2 + 1),
    ((Nat.choose ab.2 j : ℝ) * (2 * (δ - δ') ^ (ab.2 - j))) ^ 2
  have hK0 : ∀ ab, 0 ≤ K ab := fun ab => Finset.sum_nonneg fun _ _ => sq_nonneg _
  let bound : Fin n → ℕ × ℕ → PlaneCoord → ℝ≥0∞ := fun i ab y =>
    ENNReal.ofReal (K ab) * ∑ j ∈ Finset.range (ab.2 + 1),
      ENNReal.ofReal ((G i (ab.1, j) y) ^ 2 * Real.exp (2 * δ * y 1))
  have hbound_int : ∀ i (ab : ℕ × ℕ), ab ∈ chartMultiIndices m →
      ∫⁻ y in endPeriod N, bound i ab y ≠ ⊤ := by
    intro i ab hab
    have hmem : ab.1 + ab.2 ≤ m := mem_multiIndices_iff'.1 hab
    dsimp only [bound]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_finset_sum' _ (fun j _ => by
        have hj : j ≤ ab.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ‹_›)
        have hcd : (ab.1, j) ∈ chartMultiIndices m := mem_multiIndices_iff'.2 (by omega)
        have hmeas := (hG i _ hcd).2.2.mono_measure (restrict_endPeriod_le_endStrip N)
        exact ((hmeas.pow 2).mul (Real.continuous_exp.comp
          (continuous_const.mul (EuclideanSpace.proj (1 : Fin 2)).continuous)).aestronglyMeasurable).aemeasurable.ennreal_ofReal)]
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    refine (ENNReal.sum_lt_top.mpr fun j hj => ?_).ne
    have hjab : j ≤ ab.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hcd : (ab.1, j) ∈ chartMultiIndices m := mem_multiIndices_iff'.2 (by omega)
    unfold floerTailJetPow at hfin
    have h1 := lt_of_le_of_lt
      (Finset.single_le_sum
        (f := fun i' => ∑ ab' ∈ chartMultiIndices m,
          ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i' ab' y) ^ 2 * Real.exp (2 * δ * y 1)))
        (fun _ _ => zero_le _) (Finset.mem_univ i)) hfin
    exact lt_of_le_of_lt
      (Finset.single_le_sum
        (f := fun ab' => ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i ab' y) ^ 2 * Real.exp (2 * δ * y 1)))
        (fun _ _ => zero_le _) hcd) h1
  have hdom : ∀ i (ab : ℕ × ℕ), ab ∈ chartMultiIndices m →
      ∀ α : Set.Icc (0 : ℝ) (δ - δ'),
      ∀ᵐ y ∂volume.restrict (endPeriod N),
        ENNReal.ofReal ((H α i ab y) ^ 2 * Real.exp (2 * δ' * y 1)) ≤ bound i ab y := by
    intro i ab _ α
    refine (ae_restrict_mem (measurableSet_endPeriod' N)).mono fun y hy => ?_
    have hy1 : 0 ≤ y 1 := hN.trans hy.2.2
    dsimp only [bound]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le),
      ← ENNReal.ofReal_mul (hK0 ab)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcs : (H α i ab y) ^ 2 ≤
        (∑ j ∈ Finset.range (ab.2 + 1),
          ((Nat.choose ab.2 j : ℝ) * iteratedDeriv (ab.2 - j) (a α) (y 1)) ^ 2) *
        (∑ j ∈ Finset.range (ab.2 + 1), (G i (ab.1, j) y) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have hcoeff : ∀ j ∈ Finset.range (ab.2 + 1),
        ((Nat.choose ab.2 j : ℝ) * iteratedDeriv (ab.2 - j) (a α) (y 1)) ^ 2 ≤
          ((Nat.choose ab.2 j : ℝ) * (2 * (δ - δ') ^ (ab.2 - j))) ^ 2 *
            Real.exp (2 * (δ - δ') * y 1) := by
      intro j _
      rw [ha_deriv]
      have habs : |(α : ℝ) ^ (ab.2 - j) * Real.exp ((α : ℝ) * y 1) -
          (α₀ : ℝ) ^ (ab.2 - j) * Real.exp ((α₀ : ℝ) * y 1)| ≤
          2 * (δ - δ') ^ (ab.2 - j) * Real.exp ((δ - δ') * y 1) := by
        have h1 : |(α : ℝ) ^ (ab.2 - j) * Real.exp ((α : ℝ) * y 1)| ≤
            (δ - δ') ^ (ab.2 - j) * Real.exp ((δ - δ') * y 1) := by
          rw [abs_of_nonneg (mul_nonneg (pow_nonneg α.2.1 _) (Real.exp_pos _).le)]
          exact mul_le_mul (pow_le_pow_left₀ α.2.1 α.2.2 _)
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right α.2.2 hy1))
            (Real.exp_pos _).le (pow_nonneg hδdiff _)
        have h2 : |(α₀ : ℝ) ^ (ab.2 - j) * Real.exp ((α₀ : ℝ) * y 1)| ≤
            (δ - δ') ^ (ab.2 - j) * Real.exp ((δ - δ') * y 1) := by
          rw [abs_of_nonneg (mul_nonneg (pow_nonneg α₀.2.1 _) (Real.exp_pos _).le)]
          exact mul_le_mul (pow_le_pow_left₀ α₀.2.1 α₀.2.2 _)
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right α₀.2.2 hy1))
            (Real.exp_pos _).le (pow_nonneg hδdiff _)
        linarith [abs_sub ((α : ℝ) ^ (ab.2 - j) * Real.exp ((α : ℝ) * y 1))
          ((α₀ : ℝ) ^ (ab.2 - j) * Real.exp ((α₀ : ℝ) * y 1))]
      have hsq : ((α : ℝ) ^ (ab.2 - j) * Real.exp ((α : ℝ) * y 1) -
          (α₀ : ℝ) ^ (ab.2 - j) * Real.exp ((α₀ : ℝ) * y 1)) ^ 2 ≤
          (2 * (δ - δ') ^ (ab.2 - j)) ^ 2 * Real.exp (2 * (δ - δ') * y 1) := by
        have hexp2 : (Real.exp ((δ - δ') * y 1)) ^ 2 = Real.exp (2 * (δ - δ') * y 1) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        rw [← hexp2, ← mul_pow, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [mul_pow, mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
    have hsum_coeff :
        (∑ j ∈ Finset.range (ab.2 + 1),
          ((Nat.choose ab.2 j : ℝ) * iteratedDeriv (ab.2 - j) (a α) (y 1)) ^ 2) ≤
        K ab * Real.exp (2 * (δ - δ') * y 1) := by
      dsimp only [K]
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum hcoeff
    have hexp_sum : Real.exp (2 * (δ - δ') * y 1) * Real.exp (2 * δ' * y 1) =
        Real.exp (2 * δ * y 1) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (H α i ab y) ^ 2 * Real.exp (2 * δ' * y 1)
        ≤ (K ab * Real.exp (2 * (δ - δ') * y 1) *
            ∑ j ∈ Finset.range (ab.2 + 1), (G i (ab.1, j) y) ^ 2) * Real.exp (2 * δ' * y 1) :=
          mul_le_mul_of_nonneg_right
            (hcs.trans (mul_le_mul_of_nonneg_right hsum_coeff (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
            (Real.exp_pos _).le
      _ = K ab * ((∑ j ∈ Finset.range (ab.2 + 1), (G i (ab.1, j) y) ^ 2) *
            (Real.exp (2 * (δ - δ') * y 1) * Real.exp (2 * δ' * y 1))) := by ring
      _ = K ab * ∑ j ∈ Finset.range (ab.2 + 1), (G i (ab.1, j) y) ^ 2 * Real.exp (2 * δ * y 1) := by
          rw [hexp_sum, Finset.sum_mul (s := Finset.range (ab.2 + 1)) (f := fun j => (G i (ab.1, j) y) ^ 2)]
  -- Dominated convergence for each `(i, ab)` over `endPeriod N`
  have hterm_tendsto : ∀ i (ab : ℕ × ℕ), ab ∈ chartMultiIndices m →
      Tendsto (fun α : Set.Icc (0 : ℝ) (δ - δ') =>
        ∫⁻ y in endPeriod N, ENNReal.ofReal ((H α i ab y) ^ 2 * Real.exp (2 * δ' * y 1)))
        (𝓝 α₀) (𝓝 0) := by
    intro i ab hab
    have hmeas_F : ∀ α : Set.Icc (0 : ℝ) (δ - δ'),
        AEMeasurable (fun y => ENNReal.ofReal ((H α i ab y) ^ 2 * Real.exp (2 * δ' * y 1)))
          (volume.restrict (endPeriod N)) := by
      intro α
      have hm1 := (hH_jet α i ab hab).2.2.mono_measure (restrict_endPeriod_le_endStrip N)
      exact ((hm1.pow 2).mul (Real.continuous_exp.comp
        (continuous_const.mul (EuclideanSpace.proj (1 : Fin 2)).continuous)).aestronglyMeasurable).aemeasurable.ennreal_ofReal
    have hpt : ∀ᵐ y ∂volume.restrict (endPeriod N),
        Tendsto (fun α : Set.Icc (0 : ℝ) (δ - δ') =>
          ENNReal.ofReal ((H α i ab y) ^ 2 * Real.exp (2 * δ' * y 1))) (𝓝 α₀) (𝓝 0) := by
      refine Eventually.of_forall fun y => ?_
      have hcont : Continuous (fun α : Set.Icc (0 : ℝ) (δ - δ') =>
          ENNReal.ofReal ((H α i ab y) ^ 2 * Real.exp (2 * δ' * y 1))) := by
        have hH_cont : Continuous (fun α : Set.Icc (0 : ℝ) (δ - δ') => H α i ab y) := by
          have heq : (fun α : Set.Icc (0 : ℝ) (δ - δ') => H α i ab y) =
              fun (α : Set.Icc (0 : ℝ) (δ - δ')) => ∑ j ∈ Finset.range (ab.2 + 1),
                (Nat.choose ab.2 j : ℝ) *
                  ((α : ℝ) ^ (ab.2 - j) * Real.exp ((α : ℝ) * y 1) -
                    (α₀ : ℝ) ^ (ab.2 - j) * Real.exp ((α₀ : ℝ) * y 1)) * G i (ab.1, j) y := by
            funext α
            dsimp only [H, axialJet]
            exact Finset.sum_congr rfl fun j _ => by rw [ha_deriv]
          rw [heq]
          exact continuous_finset_sum _ fun j _ =>
            (continuous_const.mul (((continuous_subtype_val.pow _).mul
              (Real.continuous_exp.comp (continuous_subtype_val.mul continuous_const))).sub
              continuous_const)).mul continuous_const
        exact ENNReal.continuous_ofReal.comp ((hH_cont.pow 2).mul continuous_const)
      have hval0 : ENNReal.ofReal ((H α₀ i ab y) ^ 2 * Real.exp (2 * δ' * y 1)) = 0 := by
        have hH0 : H α₀ i ab y = 0 := by
          dsimp only [H, axialJet]
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [ha_deriv, sub_self, mul_zero, zero_mul]
        simp [hH0]
      simpa only [hval0] using hcont.tendsto α₀
    have hbasis : (𝓝 (α₀ : ℝ)).HasBasis (fun _ : ℕ => True)
        (fun n => Metric.ball (α₀ : ℝ) (1 / (n + 1 : ℝ))) := by
      rw [Filter.hasBasis_iff]
      intro s
      rw [Metric.mem_nhds_iff]
      constructor
      · rintro ⟨ε, hε, hsub⟩
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
        exact ⟨n, trivial, (Metric.ball_subset_ball hn.le).trans hsub⟩
      · rintro ⟨n, _, hsub⟩
        exact ⟨1 / (n + 1 : ℝ), by positivity, hsub⟩
    have hbasis' : (𝓝 α₀).HasBasis (fun _ : ℕ => True)
        (fun n => Subtype.val ⁻¹' Metric.ball (α₀ : ℝ) (1 / (n + 1 : ℝ))) := by
      rw [nhds_subtype_eq_comap]
      exact hbasis.comap Subtype.val
    haveI : (𝓝 α₀).IsCountablyGenerated := hbasis'.isCountablyGenerated
    rw [tendsto_iff_seq_tendsto]
    intro u hu
    have hae_all : ∀ᵐ y ∂volume.restrict (endPeriod N),
        ∀ n : ℕ, (hmeas_F (u n)).mk _ y =
          ENNReal.ofReal ((H (u n) i ab y) ^ 2 * Real.exp (2 * δ' * y 1)) :=
      ae_all_iff.mpr fun n => (hmeas_F (u n)).ae_eq_mk.symm
    have hlim := MeasureTheory.tendsto_lintegral_of_dominated_convergence
      (F := fun n => (hmeas_F (u n)).mk _)
      (bound i ab)
      (fun n => (hmeas_F (u n)).measurable_mk)
      (fun n => by
        filter_upwards [(hmeas_F (u n)).ae_eq_mk, hdom i ab hab (u n)] with y hy hle
        rw [← hy]; exact hle)
      (hbound_int i ab hab)
      (by
        filter_upwards [hae_all, hpt] with y hy hty
        exact (hty.comp hu).congr fun n => (hy n).symm)
    have hcongr : ∀ n, ∫⁻ y in endPeriod N, (hmeas_F (u n)).mk _ y =
        ∫⁻ y in endPeriod N, ENNReal.ofReal ((H (u n) i ab y) ^ 2 * Real.exp (2 * δ' * y 1)) :=
      fun n => MeasureTheory.lintegral_congr_ae (hmeas_F (u n)).ae_eq_mk.symm
    simpa only [lintegral_zero] using hlim.congr hcongr
  have hpow_tendsto : Tendsto (fun α : Set.Icc (0 : ℝ) (δ - δ') => floerTailJetPow m δ' N (H α))
      (𝓝 α₀) (𝓝 0) := by
    unfold floerTailJetPow
    simpa only [Finset.sum_const_zero] using
      tendsto_finset_sum Finset.univ fun i _ =>
        tendsto_finset_sum (chartMultiIndices m) fun ab hab => hterm_tendsto i ab hab
  have hrpow : Tendsto (fun α : Set.Icc (0 : ℝ) (δ - δ') =>
      ((floerTailJetPow m δ' N (H α)) ^ (1 / 2 : ℝ)).toReal) (𝓝 α₀) (𝓝 0) := by
    have h1 := ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0).comp hpow_tendsto
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h1
    simpa only [ENNReal.zero_toReal] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
  refine squeeze_zero (fun _ => ENNReal.toReal_nonneg) (fun α => ?_) hrpow
  unfold floerTailNorm
  have hle_inf : (⨅ G', ⨅ (_ : FloerTailJet m N
      (fun y => (Real.exp ((α : ℝ) * y 1) - Real.exp ((α₀ : ℝ) * y 1)) • f y) G'),
      floerTailJetPow m δ' N G') ≤ floerTailJetPow m δ' N (H α) :=
    iInf₂_le (H α) (hH_jet α)
  have hfin_H : floerTailJetPow m δ' N (H α) < ⊤ := by
    unfold floerTailJetPow
    refine ENNReal.sum_lt_top.mpr fun i _ => ENNReal.sum_lt_top.mpr fun ab hab => ?_
    exact lt_of_le_of_lt (lintegral_mono_ae (hdom i ab hab α))
      (lt_top_iff_ne_top.mpr (hbound_int i ab hab))
  exact ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg (by positivity) hfin_H.ne)
    (ENNReal.rpow_le_rpow hle_inf (by positivity))

/-! ### High-to-low model inclusions on `FloerModelledDatum` -/

/-- Source inclusion `m_hi.W →L[ℝ] m_lo.W` for two models at the same `(stage.path, stage.map)`
with `0 < δ' ≤ δ`. -/
def sourceIncl {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ δ' : ℝ}
    (hδ' : 0 < δ') (hle : δ' ≤ δ)
    (m_hi : FloerModelledDatum T p q k δ) (m_lo : FloerModelledDatum T p q k δ')
    (hp : m_lo.stage.path = m_hi.stage.path) (hm : m_lo.stage.map = m_hi.stage.map) :
    m_hi.W →L[ℝ] m_lo.W :=
  sourceInclModel (x := m_hi.stage.includeData.1) hδ' hle m_hi.src
    ((withWeightDatum_eq_includeData hδ' hle hp hm).symm ▸ m_lo.src)

theorem sourceIncl_rep {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ δ' : ℝ}
    (hδ' : 0 < δ') (hle : δ' ≤ δ)
    (m_hi : FloerModelledDatum T p q k δ) (m_lo : FloerModelledDatum T p q k δ')
    (hp : m_lo.stage.path = m_hi.stage.path) (hm : m_lo.stage.map = m_hi.stage.map)
    (w : m_hi.W) (ξ : PlaneCoord → T.E) (hξ : m_hi.src.rel w ξ) :
    m_lo.src.rel (sourceIncl hδ' hle m_hi m_lo hp hm w) ξ :=
  (src_rel_cast (withWeightDatum_eq_includeData hδ' hle hp hm).symm HEq.rfl).mp
    (sourceInclModel_rep hδ' hle m_hi.src _ w ξ hξ)

theorem sourceIncl_injective {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ δ' : ℝ}
    (hδ' : 0 < δ') (hle : δ' ≤ δ)
    (m_hi : FloerModelledDatum T p q k δ) (m_lo : FloerModelledDatum T p q k δ')
    (hp : m_lo.stage.path = m_hi.stage.path) (hm : m_lo.stage.map = m_hi.stage.map) :
    Function.Injective (sourceIncl hδ' hle m_hi m_lo hp hm) :=
  sourceInclModel_injective hδ' hle m_hi.src _

/-- Target inclusion `m_hi.Y →L[ℝ] m_lo.Y` for two models at the same `(stage.path, stage.map)`
with `0 < δ' ≤ δ`. -/
def targetIncl {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ δ' : ℝ}
    (hδ' : 0 < δ') (hle : δ' ≤ δ)
    (m_hi : FloerModelledDatum T p q k δ) (m_lo : FloerModelledDatum T p q k δ')
    (hp : m_lo.stage.path = m_hi.stage.path) (hm : m_lo.stage.map = m_hi.stage.map) :
    m_hi.Y →L[ℝ] m_lo.Y :=
  targetInclModel (x := m_hi.stage.includeData.1) hδ' hle m_hi.tgt
    ((withWeightDatum_eq_includeData hδ' hle hp hm).symm ▸ m_lo.tgt)

theorem targetIncl_rep {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ δ' : ℝ}
    (hδ' : 0 < δ') (hle : δ' ≤ δ)
    (m_hi : FloerModelledDatum T p q k δ) (m_lo : FloerModelledDatum T p q k δ')
    (hp : m_lo.stage.path = m_hi.stage.path) (hm : m_lo.stage.map = m_hi.stage.map)
    (v : m_hi.Y) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)) (hη : m_hi.tgt.rel v η) :
    m_lo.tgt.rel (targetIncl hδ' hle m_hi m_lo hp hm v) η :=
  (tgt_rel_cast (withWeightDatum_eq_includeData hδ' hle hp hm).symm HEq.rfl).mp
    (targetInclModel_rep hδ' hle m_hi.tgt _ v η hη)

theorem targetIncl_injective {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ δ' : ℝ}
    (hδ' : 0 < δ') (hle : δ' ≤ δ)
    (m_hi : FloerModelledDatum T p q k δ) (m_lo : FloerModelledDatum T p q k δ')
    (hp : m_lo.stage.path = m_hi.stage.path) (hm : m_lo.stage.map = m_hi.stage.map) :
    Function.Injective (targetIncl hδ' hle m_hi m_lo hp hm) :=
  targetInclModel_injective hδ' hle m_hi.tgt _

theorem targetIncl_denseRange {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ δ' : ℝ}
    (hδ' : 0 < δ') (hle : δ' ≤ δ)
    (m_hi : FloerModelledDatum T p q k δ) (m_lo : FloerModelledDatum T p q k δ')
    (hp : m_lo.stage.path = m_hi.stage.path) (hm : m_lo.stage.map = m_hi.stage.map) :
    DenseRange (targetIncl hδ' hle m_hi m_lo hp hm) :=
  targetInclModel_denseRange hδ' hle m_hi.tgt _

theorem op_sourceIncl {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ δ' : ℝ}
    (hδ' : 0 < δ') (hle : δ' ≤ δ)
    (m_hi : FloerModelledDatum T p q k δ) (m_lo : FloerModelledDatum T p q k δ')
    (hp : m_lo.stage.path = m_hi.stage.path) (hm : m_lo.stage.map = m_hi.stage.map)
    (w : m_hi.W) :
    m_lo.op (sourceIncl hδ' hle m_hi m_lo hp hm w) =
      targetIncl hδ' hle m_hi m_lo hp hm (m_hi.op w) :=
  op_sourceInclModel hδ' hle m_hi.src m_hi.tgt _ _ m_hi.op m_hi.models m_lo.op
    (isFloerLinearizationOn_cast (withWeightDatum_eq_includeData hδ' hle hp hm).symm m_lo.models) w

/-! ### Continuous weight-ray families and orientation compatibility -/

private lemma WeightRay.δs_pos {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ δ' : ℝ}
    {hδ' : 0 < δ'} {hlt : δ' < δ}
    {m_hi : FloerModelledDatum T p q k δ} {m_lo : FloerModelledDatum T p q k δ'}
    (_ray : WeightRay hδ' hlt m_hi m_lo) (s : unitInterval) :
    0 < δ' + (s : ℝ) * (δ - δ') := by
  nlinarith [s.2.1, s.2.2, hδ', hlt]

private lemma WeightRay.δs_le {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ δ' : ℝ}
    {hδ' : 0 < δ'} {hlt : δ' < δ}
    {m_hi : FloerModelledDatum T p q k δ} {m_lo : FloerModelledDatum T p q k δ'}
    (_ray : WeightRay hδ' hlt m_hi m_lo) (s : unitInterval) :
    δ' + (s : ℝ) * (δ - δ') ≤ δ := by
  nlinarith [s.2.1, s.2.2, hδ', hlt]

/-- Source multiplication map along a `WeightRay`: multiplies representatives by
`expWeight (τ * (δ - δ'))`. -/
def WeightRay.sourceMultExp {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ δ' : ℝ}
    {hδ' : 0 < δ'} {hlt : δ' < δ}
    {m_hi : FloerModelledDatum T p q k δ} {m_lo : FloerModelledDatum T p q k δ'}
    (ray : WeightRay hδ' hlt m_hi m_lo) (τ : unitInterval) :
    m_hi.W →L[ℝ] m_lo.W := by
  letI := ray.normedWs τ; letI := ray.spaceWs τ; letI := ray.completeWs τ
  exact (ray.Ms τ).toContinuousLinearMap.comp
    (sourceInclModel (ray.δs_pos τ) (ray.δs_le τ) m_hi.src (ray.src τ))

/-- Target multiplication map along a `WeightRay`: multiplies representatives by
`expWeight (τ * (δ - δ'))`. -/
def WeightRay.targetMultExp {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ δ' : ℝ}
    {hδ' : 0 < δ'} {hlt : δ' < δ}
    {m_hi : FloerModelledDatum T p q k δ} {m_lo : FloerModelledDatum T p q k δ'}
    (ray : WeightRay hδ' hlt m_hi m_lo) (τ : unitInterval) :
    m_hi.Y →L[ℝ] m_lo.Y := by
  letI := ray.normedYs τ; letI := ray.spaceYs τ; letI := ray.completeYs τ
  exact (ray.Ns τ).toContinuousLinearMap.comp
    (targetInclModel (ray.δs_pos τ) (ray.δs_le τ) m_hi.tgt (ray.tgt τ))

theorem WeightRay.sourceMultExp_rep {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ δ' : ℝ}
    {hδ' : 0 < δ'} {hlt : δ' < δ}
    {m_hi : FloerModelledDatum T p q k δ} {m_lo : FloerModelledDatum T p q k δ'}
    (ray : WeightRay hδ' hlt m_hi m_lo) (τ : unitInterval)
    (w : m_hi.W) (ξ : PlaneCoord → T.E) (hξ : m_hi.src.rel w ξ) :
    m_lo.src.rel (ray.sourceMultExp τ w) (mulAlong ((τ : ℝ) * (δ - δ')) ξ) := by
  have h1 := ray.Ms_rep τ _ ξ (sourceInclModel_rep (ray.δs_pos τ) (ray.δs_le τ) m_hi.src (ray.src τ) w ξ hξ)
  simpa [add_sub_cancel_left] using h1

theorem WeightRay.targetMultExp_rep {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ δ' : ℝ}
    {hδ' : 0 < δ'} {hlt : δ' < δ}
    {m_hi : FloerModelledDatum T p q k δ} {m_lo : FloerModelledDatum T p q k δ'}
    (ray : WeightRay hδ' hlt m_hi m_lo) (τ : unitInterval)
    (v : m_hi.Y) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)) (hη : m_hi.tgt.rel v η) :
    m_lo.tgt.rel (ray.targetMultExp τ v) (mulForms ((τ : ℝ) * (δ - δ')) η) := by
  have h1 := ray.Ns_rep τ _ η (targetInclModel_rep (ray.δs_pos τ) (ray.δs_le τ) m_hi.tgt (ray.tgt τ) v η hη)
  simpa [add_sub_cancel_left] using h1

theorem WeightRay.sourceMultExp_injective {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ δ' : ℝ}
    {hδ' : 0 < δ'} {hlt : δ' < δ}
    {m_hi : FloerModelledDatum T p q k δ} {m_lo : FloerModelledDatum T p q k δ'}
    (ray : WeightRay hδ' hlt m_hi m_lo) (τ : unitInterval) :
    Function.Injective (ray.sourceMultExp τ) :=
  (ray.Ms τ).injective.comp (sourceInclModel_injective (ray.δs_pos τ) (ray.δs_le τ) m_hi.src (ray.src τ))

theorem WeightRay.targetMultExp_denseRange {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ δ' : ℝ}
    {hδ' : 0 < δ'} {hlt : δ' < δ}
    {m_hi : FloerModelledDatum T p q k δ} {m_lo : FloerModelledDatum T p q k δ'}
    (ray : WeightRay hδ' hlt m_hi m_lo) (τ : unitInterval) :
    DenseRange (ray.targetMultExp τ) :=
  (ray.Ns τ).surjective.denseRange.comp
    (targetInclModel_denseRange (ray.δs_pos τ) (ray.δs_le τ) m_hi.tgt (ray.tgt τ))
    (ray.Ns τ).continuous

theorem WeightRay.op_sourceMultExp {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ δ' : ℝ}
    {hδ' : 0 < δ'} {hlt : δ' < δ}
    {m_hi : FloerModelledDatum T p q k δ} {m_lo : FloerModelledDatum T p q k δ'}
    (ray : WeightRay hδ' hlt m_hi m_lo) (τ : unitInterval) (w : m_hi.W) :
    (ray.path τ).1 (ray.sourceMultExp τ w) = ray.targetMultExp τ (m_hi.op w) := by
  have h1 : (ray.path τ).1 = conjugated (ray.op τ) (ray.Ms τ) (ray.Ns τ) :=
    (ray.affine τ).symm
  rw [h1]
  change (ray.Ns τ) ((ray.op τ) ((ray.Ms τ).symm ((ray.Ms τ)
    (sourceInclModel (ray.δs_pos τ) (ray.δs_le τ) m_hi.src (ray.src τ) w)))) = _
  rw [(ray.Ms τ).symm_apply_apply,
    op_sourceInclModel (ray.δs_pos τ) (ray.δs_le τ) m_hi.src m_hi.tgt (ray.src τ) (ray.tgt τ)
      m_hi.op m_hi.models (ray.op τ) (ray.models τ) w]
  rfl

theorem WeightRay.sourceMultExp_zero {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ δ' : ℝ}
    {hδ' : 0 < δ'} {hlt : δ' < δ}
    {m_hi : FloerModelledDatum T p q k δ} {m_lo : FloerModelledDatum T p q k δ'}
    (ray : WeightRay hδ' hlt m_hi m_lo)
    (hp : m_lo.stage.path = m_hi.stage.path) (hm : m_lo.stage.map = m_hi.stage.map) :
    ray.sourceMultExp 0 = sourceIncl hδ' hlt.le m_hi m_lo hp hm := by
  ext w
  obtain ⟨ξ, hξ⟩ := m_hi.src.isRealization.exists_rep w
  have h1 := ray.sourceMultExp_rep 0 w ξ hξ
  have h1' : m_lo.src.rel (ray.sourceMultExp 0 w) ξ := by
    convert h1 using 1
    funext y; simp [mulAlong, expWeight]
  have h2 := sourceIncl_rep hδ' hlt.le m_hi m_lo hp hm w ξ hξ
  exact m_lo.src.isRealization.unique _ _ _ h1' h2

theorem WeightRay.targetMultExp_zero {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ δ' : ℝ}
    {hδ' : 0 < δ'} {hlt : δ' < δ}
    {m_hi : FloerModelledDatum T p q k δ} {m_lo : FloerModelledDatum T p q k δ'}
    (ray : WeightRay hδ' hlt m_hi m_lo)
    (hp : m_lo.stage.path = m_hi.stage.path) (hm : m_lo.stage.map = m_hi.stage.map) :
    ray.targetMultExp 0 = targetIncl hδ' hlt.le m_hi m_lo hp hm := by
  ext v
  obtain ⟨η, hη⟩ := m_hi.tgt.isRealization.exists_rep v
  have h1 := ray.targetMultExp_rep 0 v η hη
  have h1' : m_lo.tgt.rel (ray.targetMultExp 0 v) η := by
    convert h1 using 1
    funext y; simp [mulForms, expWeight]
  have h2 := targetIncl_rep hδ' hlt.le m_hi m_lo hp hm v η hη
  exact m_lo.tgt.isRealization.unique _ _ _ h1' h2

theorem WeightRay.sourceMultExp_one {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ δ' : ℝ}
    {hδ' : 0 < δ'} {hlt : δ' < δ}
    {m_hi : FloerModelledDatum T p q k δ} {m_lo : FloerModelledDatum T p q k δ'}
    (ray : WeightRay hδ' hlt m_hi m_lo) :
    ray.sourceMultExp 1 = ray.M_hi.toContinuousLinearMap := by
  ext w
  obtain ⟨ξ, hξ⟩ := m_hi.src.isRealization.exists_rep w
  have h1 := ray.sourceMultExp_rep 1 w ξ hξ
  simp only [Set.Icc.coe_one, one_mul] at h1
  exact m_lo.src.isRealization.unique _ _ _ h1 (ray.M_hi_rep w ξ hξ)

theorem WeightRay.targetMultExp_one {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ δ' : ℝ}
    {hδ' : 0 < δ'} {hlt : δ' < δ}
    {m_hi : FloerModelledDatum T p q k δ} {m_lo : FloerModelledDatum T p q k δ'}
    (ray : WeightRay hδ' hlt m_hi m_lo) :
    ray.targetMultExp 1 = ray.N_hi.toContinuousLinearMap := by
  ext v
  obtain ⟨η, hη⟩ := m_hi.tgt.isRealization.exists_rep v
  have h1 := ray.targetMultExp_rep 1 v η hη
  simp only [Set.Icc.coe_one, one_mul] at h1
  exact m_lo.tgt.isRealization.unique _ _ _ h1 (ray.N_hi_rep v η hη)

theorem WeightRay.continuous_sourceMultExp_apply {T : FloerTarget} {p q : FloerEnd T} {k : ℕ}
    {δ δ' : ℝ} {hδ' : 0 < δ'} {hlt : δ' < δ}
    {m_hi : FloerModelledDatum T p q k δ} {m_lo : FloerModelledDatum T p q k δ'}
    (ray : WeightRay hδ' hlt m_hi m_lo)
    (hp : m_lo.stage.path = m_hi.stage.path) (hm : m_lo.stage.map = m_hi.stage.map)
    (w : m_hi.W) :
    Continuous (fun τ : unitInterval => ray.sourceMultExp τ w) := by
  rw [continuous_iff_continuousAt]
  intro τ₀
  obtain ⟨ξ, hξ⟩ := m_hi.src.isRealization.exists_rep w
  have hξ_mem := m_hi.src.isRealization.rep_mem w ξ hξ
  -- Pass to a norm choice `c'` on `m_hi` with `c'.cut ≥ 2`, and transport it to `m_lo`
  obtain ⟨c_hi, hc_hi⟩ := exists_largeCut_choice m_hi.src.choice 2
  have hc2 : 2 ≤ c_hi.cut := (le_max_right _ _).trans hc_hi
  have hsec : FloerSectionAnalysis := FloerLinearization.proved.2.2.2.2.1
  obtain ⟨W_hi', _, _, _, ms_hi', hms_hi'⟩ := hsec.2.1 m_hi.stage.includeData.1 c_hi
  obtain ⟨e_hi, he_hi, _⟩ := hsec.2.2.2.1 m_hi.stage.includeData.1 m_hi.W W_hi' m_hi.src ms_hi'
  have hξ_hi' : ξ ∈ c_hi.sourceCarrier := hms_hi' ▸ ms_hi'.isRealization.rep_mem _ _ (he_hi w ξ hξ)
  let c_lo : FloerNormChoice (withWeightDatum m_hi.stage.includeData.1 hδ' hlt.le).raw :=
    transportChoice (hδ' := hδ') (hle := hlt.le) c_hi
  obtain ⟨W_lo', _, _, _, ms_lo', hms_lo'⟩ := hsec.2.1 (withWeightDatum m_hi.stage.includeData.1 hδ' hlt.le) c_lo
  let ms_lo_cast : FloerSourceModel (withWeightDatum m_hi.stage.includeData.1 hδ' hlt.le) m_lo.W :=
    (withWeightDatum_eq_includeData hδ' hlt.le hp hm).symm ▸ m_lo.src
  obtain ⟨e_lo, he_lo, _⟩ := hsec.2.2.2.1 (withWeightDatum m_hi.stage.includeData.1 hδ' hlt.le)
    m_lo.W W_lo' ms_lo_cast ms_lo'
  -- Show `e_lo (ray.sourceMultExp τ w - ray.sourceMultExp τ₀ w) → 0`
  suffices h0 : Tendsto (fun τ : unitInterval =>
      c_lo.sourceNorm (fun y =>
        (expWeight ((τ : ℝ) * (δ - δ')) y - expWeight ((τ₀ : ℝ) * (δ - δ')) y) • ξ y))
      (𝓝 τ₀) (𝓝 0) by
    unfold ContinuousAt
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hbd : ∀ τ : unitInterval,
        ‖ray.sourceMultExp τ w - ray.sourceMultExp τ₀ w‖ ≤
          ‖e_lo.symm.toContinuousLinearMap‖ *
            c_lo.sourceNorm (fun y =>
              (expWeight ((τ : ℝ) * (δ - δ')) y - expWeight ((τ₀ : ℝ) * (δ - δ')) y) • ξ y) := by
      intro τ
      have hrel_diff : ms_lo_cast.rel (ray.sourceMultExp τ w - ray.sourceMultExp τ₀ w)
          (fun y => (expWeight ((τ : ℝ) * (δ - δ')) y - expWeight ((τ₀ : ℝ) * (δ - δ')) y) • ξ y) := by
        have hτ := (src_rel_cast (withWeightDatum_eq_includeData hδ' hlt.le hp hm).symm HEq.rfl).mpr
          (ray.sourceMultExp_rep τ w ξ hξ)
        have hτ0 := (src_rel_cast (withWeightDatum_eq_includeData hδ' hlt.le hp hm).symm HEq.rfl).mpr
          (ray.sourceMultExp_rep τ₀ w ξ hξ)
        have hsub := FloerOperatorBound.source_sub ms_lo_cast hτ hτ0
        convert hsub using 1
        funext y; simp [mulAlong, sub_smul]
      have hrel' := he_lo _ _ hrel_diff
      have hn' := ms_lo'.isRealization.norm_rep _ _ hrel'
      rw [hms_lo'] at hn'
      calc ‖ray.sourceMultExp τ w - ray.sourceMultExp τ₀ w‖
          = ‖e_lo.symm (e_lo (ray.sourceMultExp τ w - ray.sourceMultExp τ₀ w))‖ := by rw [e_lo.symm_apply_apply]
        _ ≤ ‖e_lo.symm.toContinuousLinearMap‖ * ‖e_lo (ray.sourceMultExp τ w - ray.sourceMultExp τ₀ w)‖ :=
            e_lo.symm.toContinuousLinearMap.le_opNorm _
        _ = ‖e_lo.symm.toContinuousLinearMap‖ * _ := by rw [hn']
    have hmul0 : Tendsto (fun τ : unitInterval =>
        ‖e_lo.symm.toContinuousLinearMap‖ *
          c_lo.sourceNorm (fun y =>
            (expWeight ((τ : ℝ) * (δ - δ')) y - expWeight ((τ₀ : ℝ) * (δ - δ')) y) • ξ y))
        (𝓝 τ₀) (𝓝 0) := by
      simpa only [mul_zero] using h0.const_mul ‖e_lo.symm.toContinuousLinearMap‖
    filter_upwards [hmul0.eventually (Iio_mem_nhds hε)] with τ hτ
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (hbd τ) hτ
  unfold FloerNormChoice.sourceNorm FloerNormChoice.alongNorm
  rw [← add_zero (0 : ℝ)]
  refine Tendsto.add ?_ ?_
  · have hcont_scale : Continuous (fun τ : unitInterval => (τ : ℝ) * (δ - δ')) :=
      continuous_subtype_val.mul continuous_const
    simpa only [Finset.sum_const_zero] using
      tendsto_finset_sum (Finset.univ : Finset (Fin c_lo.m)) fun j _ =>
        (tendsto_patchNorm_expWeight_sub (c_lo.patch j) _
          (isLocalSobolev_mono (hδ' := hδ') (hle := hlt.le) hξ_hi'.2.1)
          ((τ₀ : ℝ) * (δ - δ'))).comp (hcont_scale.tendsto τ₀)
  · rw [← Finset.sum_const_zero (s := (Finset.univ : Finset Bool))]
    refine tendsto_finset_sum Finset.univ fun b _ => ?_
    let αmap : unitInterval → Set.Icc (0 : ℝ) (δ - δ') := fun τ =>
      ⟨(τ : ℝ) * (δ - δ'), mul_nonneg τ.2.1 (sub_nonneg.mpr hlt.le),
        by nlinarith [τ.2.2, hlt]⟩
    have hα_cont : Continuous αmap :=
      (continuous_subtype_val.mul continuous_const).subtype_mk _
    have ht := (tendsto_floerTailNorm_exp_sub c_hi.zero_le_cut hlt (hξ_hi'.2.2 b) (αmap τ₀)).comp
      (hα_cont.tendsto τ₀)
    refine ht.congr fun τ => ?_
    -- On `endStrip c_hi.cut` (`y 1 > c_hi.cut ≥ 2`), `expWeight α (reflectAt b y) = Real.exp (α * y 1)`
    have hagree : ∀ (f₁ f₂ : PlaneCoord → Fin (c_hi.tube b).n → ℝ),
        (∀ y ∈ endStrip c_hi.cut, f₁ y = f₂ y) →
        floerTailNorm m_hi.stage.includeData.1.raw.k δ' c_hi.cut f₁ =
          floerTailNorm m_hi.stage.includeData.1.raw.k δ' c_hi.cut f₂ := by
      intro f₁ f₂ hfg
      have hj_iff : ∀ G, FloerTailJet m_hi.stage.includeData.1.raw.k c_hi.cut f₁ G ↔
          FloerTailJet m_hi.stage.includeData.1.raw.k c_hi.cut f₂ G := by
        intro G
        constructor <;> intro h i ab hab
        · refine ⟨Tube.word_congr_left ?_ _ _ (h i ab hab).1, (h i ab hab).2⟩
          exact (ae_restrict_mem (Seminorm.isOpen_endStrip' c_hi.cut).measurableSet).mono fun y hy => by
            simp [hfg y hy]
        · refine ⟨Tube.word_congr_left ?_ _ _ (h i ab hab).1, (h i ab hab).2⟩
          exact (ae_restrict_mem (Seminorm.isOpen_endStrip' c_hi.cut).measurableSet).mono fun y hy => by
            simp [hfg y hy]
      unfold floerTailNorm
      congr 2
      exact iInf_congr fun G => iInf_congr_Prop (hj_iff G) fun _ => rfl
    refine hagree _ _ fun y hy => ?_
    have hy2 : 2 ≤ y 1 := hc2.trans hy.le
    funext i
    simp only [FloerCylinderInput.tubeExpr, Pi.smul_apply, smul_eq_mul, _root_.map_smul,
      expWeight_reflectAt _ b hy2]
    rfl

theorem WeightRay.continuous_targetMultExp_apply {T : FloerTarget} {p q : FloerEnd T} {k : ℕ}
    {δ δ' : ℝ} {hδ' : 0 < δ'} {hlt : δ' < δ}
    {m_hi : FloerModelledDatum T p q k δ} {m_lo : FloerModelledDatum T p q k δ'}
    (ray : WeightRay hδ' hlt m_hi m_lo)
    (hp : m_lo.stage.path = m_hi.stage.path) (hm : m_lo.stage.map = m_hi.stage.map)
    (v : m_hi.Y) :
    Continuous (fun τ : unitInterval => ray.targetMultExp τ v) := by
  rw [continuous_iff_continuousAt]
  intro τ₀
  obtain ⟨η, hη⟩ := m_hi.tgt.isRealization.exists_rep v
  obtain ⟨c_hi, hc_hi⟩ := exists_largeCut_choice m_hi.tgt.choice 2
  have hc2 : 2 ≤ c_hi.cut := (le_max_right _ _).trans hc_hi
  have hsec : FloerSectionAnalysis := FloerLinearization.proved.2.2.2.2.1
  obtain ⟨Y_hi', _, _, _, mt_hi', hmt_hi'⟩ := hsec.2.2.1 m_hi.stage.includeData.1 c_hi
  obtain ⟨e_hi, he_hi, _⟩ := hsec.2.2.2.2.1 m_hi.stage.includeData.1 m_hi.Y Y_hi' m_hi.tgt mt_hi'
  have hη_hi' : η ∈ c_hi.targetCarrier := hmt_hi' ▸ mt_hi'.isRealization.rep_mem _ _ (he_hi v η hη)
  let c_lo : FloerNormChoice (withWeightDatum m_hi.stage.includeData.1 hδ' hlt.le).raw :=
    transportChoice (hδ' := hδ') (hle := hlt.le) c_hi
  obtain ⟨Y_lo', _, _, _, mt_lo', hmt_lo'⟩ := hsec.2.2.1 (withWeightDatum m_hi.stage.includeData.1 hδ' hlt.le) c_lo
  let mt_lo_cast : FloerTargetModel (withWeightDatum m_hi.stage.includeData.1 hδ' hlt.le) m_lo.Y :=
    (withWeightDatum_eq_includeData hδ' hlt.le hp hm).symm ▸ m_lo.tgt
  obtain ⟨e_lo, he_lo, _⟩ := hsec.2.2.2.2.1 (withWeightDatum m_hi.stage.includeData.1 hδ' hlt.le)
    m_lo.Y Y_lo' mt_lo_cast mt_lo'
  suffices h0 : Tendsto (fun τ : unitInterval =>
      c_lo.targetNorm (fun y =>
        (expWeight ((τ : ℝ) * (δ - δ')) y - expWeight ((τ₀ : ℝ) * (δ - δ')) y) • η y))
      (𝓝 τ₀) (𝓝 0) by
    unfold ContinuousAt
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hbd : ∀ τ : unitInterval,
        ‖ray.targetMultExp τ v - ray.targetMultExp τ₀ v‖ ≤
          ‖e_lo.symm.toContinuousLinearMap‖ *
            c_lo.targetNorm (fun y =>
              (expWeight ((τ : ℝ) * (δ - δ')) y - expWeight ((τ₀ : ℝ) * (δ - δ')) y) • η y) := by
      intro τ
      have hrel_diff : mt_lo_cast.rel (ray.targetMultExp τ v - ray.targetMultExp τ₀ v)
          (fun y => (expWeight ((τ : ℝ) * (δ - δ')) y - expWeight ((τ₀ : ℝ) * (δ - δ')) y) • η y) := by
        have hτ := (tgt_rel_cast (withWeightDatum_eq_includeData hδ' hlt.le hp hm).symm HEq.rfl).mpr
          (ray.targetMultExp_rep τ v η hη)
        have hτ0 := (tgt_rel_cast (withWeightDatum_eq_includeData hδ' hlt.le hp hm).symm HEq.rfl).mpr
          (ray.targetMultExp_rep τ₀ v η hη)
        have hsub := FloerOperatorBound.target_sub mt_lo_cast hτ hτ0
        convert hsub using 1
        funext y; simp [mulForms, sub_smul]
      have hrel' := he_lo _ _ hrel_diff
      have hn' := mt_lo'.isRealization.norm_rep _ _ hrel'
      rw [hmt_lo'] at hn'
      calc ‖ray.targetMultExp τ v - ray.targetMultExp τ₀ v‖
          = ‖e_lo.symm (e_lo (ray.targetMultExp τ v - ray.targetMultExp τ₀ v))‖ := by rw [e_lo.symm_apply_apply]
        _ ≤ ‖e_lo.symm.toContinuousLinearMap‖ * ‖e_lo (ray.targetMultExp τ v - ray.targetMultExp τ₀ v)‖ :=
            e_lo.symm.toContinuousLinearMap.le_opNorm _
        _ = ‖e_lo.symm.toContinuousLinearMap‖ * _ := by rw [hn']
    have hmul0 : Tendsto (fun τ : unitInterval =>
        ‖e_lo.symm.toContinuousLinearMap‖ *
          c_lo.targetNorm (fun y =>
            (expWeight ((τ : ℝ) * (δ - δ')) y - expWeight ((τ₀ : ℝ) * (δ - δ')) y) • η y))
        (𝓝 τ₀) (𝓝 0) := by
      simpa only [mul_zero] using h0.const_mul ‖e_lo.symm.toContinuousLinearMap‖
    filter_upwards [hmul0.eventually (Iio_mem_nhds hε)] with τ hτ
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (hbd τ) hτ
  unfold FloerNormChoice.targetNorm FloerNormChoice.alongNorm
  have h0_sum : ∀ {ι : Type} [Fintype ι] {f : ι → unitInterval → ℝ},
      (∀ i, Tendsto (f i) (𝓝 τ₀) (𝓝 0)) →
      Tendsto (fun τ => ∑ i : ι, f i τ) (𝓝 τ₀) (𝓝 0) := by
    intro ι _ f h
    simpa only [Finset.sum_const_zero] using
      tendsto_finset_sum (Finset.univ : Finset ι) fun i _ => h i
  refine h0_sum (ι := Fin 2) fun d => ?_
  rw [← add_zero (0 : ℝ)]
  refine Tendsto.add ?_ ?_
  · have hcont_scale : Continuous (fun τ : unitInterval => (τ : ℝ) * (δ - δ')) :=
      continuous_subtype_val.mul continuous_const
    simpa only [Finset.sum_const_zero] using
      tendsto_finset_sum (Finset.univ : Finset (Fin c_lo.m)) fun j _ =>
        (tendsto_patchNorm_expWeight_sub (c_lo.patch j) _
          (isLocalSobolev_mono (hδ' := hδ') (hle := hlt.le) (hη_hi'.2.2 d).1)
          ((τ₀ : ℝ) * (δ - δ'))).comp (hcont_scale.tendsto τ₀)
  · refine h0_sum (ι := Bool) fun b => ?_
    let αmap : unitInterval → Set.Icc (0 : ℝ) (δ - δ') := fun τ =>
      ⟨(τ : ℝ) * (δ - δ'), mul_nonneg τ.2.1 (sub_nonneg.mpr hlt.le),
        by nlinarith [τ.2.2, hlt]⟩
    have hα_cont : Continuous αmap :=
      (continuous_subtype_val.mul continuous_const).subtype_mk _
    have ht := (tendsto_floerTailNorm_exp_sub c_hi.zero_le_cut hlt ((hη_hi'.2.2 d).2 b) (αmap τ₀)).comp
      (hα_cont.tendsto τ₀)
    refine ht.congr fun τ => ?_
    have hagree : ∀ (f₁ f₂ : PlaneCoord → Fin (c_hi.tube b).n → ℝ),
        (∀ y ∈ endStrip c_hi.cut, f₁ y = f₂ y) →
        floerTailNorm (m_hi.stage.includeData.1.raw.k - 1) δ' c_hi.cut f₁ =
          floerTailNorm (m_hi.stage.includeData.1.raw.k - 1) δ' c_hi.cut f₂ := by
      intro f₁ f₂ hfg
      have hj_iff : ∀ G, FloerTailJet (m_hi.stage.includeData.1.raw.k - 1) c_hi.cut f₁ G ↔
          FloerTailJet (m_hi.stage.includeData.1.raw.k - 1) c_hi.cut f₂ G := by
        intro G
        constructor <;> intro h i ab hab
        · refine ⟨Tube.word_congr_left ?_ _ _ (h i ab hab).1, (h i ab hab).2⟩
          exact (ae_restrict_mem (Seminorm.isOpen_endStrip' c_hi.cut).measurableSet).mono fun y hy => by
            simp [hfg y hy]
        · refine ⟨Tube.word_congr_left ?_ _ _ (h i ab hab).1, (h i ab hab).2⟩
          exact (ae_restrict_mem (Seminorm.isOpen_endStrip' c_hi.cut).measurableSet).mono fun y hy => by
            simp [hfg y hy]
      unfold floerTailNorm
      congr 2
      exact iInf_congr fun G => iInf_congr_Prop (hj_iff G) fun _ => rfl
    refine hagree _ _ fun y hy => ?_
    have hy2 : 2 ≤ y 1 := hc2.trans hy.le
    funext i
    simp only [FloerCylinderInput.tubeExpr, ContinuousLinearMap.smul_apply, Pi.smul_apply,
      smul_eq_mul, _root_.map_smul, expWeight_reflectAt _ b hy2]
    rfl

/-! ### Surjectivity, kernel bijection, and `stabilizationScalar` compatibility along a `WeightRay` -/

private lemma normed_t2Space (V : Type) [NormedAddCommGroup V] : T2Space V :=
  ⟨fun x y hxy => by
    have hpos : 0 < dist x y := dist_pos.mpr hxy
    refine ⟨Metric.ball x (dist x y / 2), Metric.ball y (dist x y / 2),
      Metric.isOpen_ball, Metric.isOpen_ball,
      Metric.mem_ball_self (half_pos hpos), Metric.mem_ball_self (half_pos hpos),
      Set.disjoint_left.mpr fun z hzx hzy => ?_⟩
    have h1 : dist x y ≤ dist x z + dist z y := dist_triangle x z y
    rw [dist_comm x z] at h1
    linarith [Metric.mem_ball.mp hzx, Metric.mem_ball.mp hzy]⟩

private lemma quotient_t2Space {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : Submodule ℝ E) (hR : IsClosed (R : Set E)) : T2Space (E ⧸ R) :=
  ⟨fun q₁ q₂ hne => by
    obtain ⟨y₁, rfl⟩ := Submodule.Quotient.mk_surjective R q₁
    obtain ⟨y₂, rfl⟩ := Submodule.Quotient.mk_surjective R q₂
    have hnot : y₁ - y₂ ∉ (R : Set E) := fun hmem =>
      hne ((Submodule.Quotient.eq R).mpr hmem)
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hR.isOpen_compl (y₁ - y₂) hnot
    refine ⟨Submodule.Quotient.mk '' Metric.ball y₁ (r / 2),
      Submodule.Quotient.mk '' Metric.ball y₂ (r / 2),
      QuotientAddGroup.isOpenMap_coe _ Metric.isOpen_ball,
      QuotientAddGroup.isOpenMap_coe _ Metric.isOpen_ball,
      ⟨y₁, Metric.mem_ball_self (half_pos hr_pos), rfl⟩,
      ⟨y₂, Metric.mem_ball_self (half_pos hr_pos), rfl⟩,
      Set.disjoint_left.mpr ?_⟩
    rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, heq⟩
    have hmem : z₁ - z₂ ∈ (R : Set E) := (Submodule.Quotient.eq R).mp heq.symm
    have hdist : dist (z₁ - z₂) (y₁ - y₂) < r := by
      rw [dist_eq_norm, show z₁ - z₂ - (y₁ - y₂) = (z₁ - y₁) - (z₂ - y₂) by abel]
      have h1 : ‖z₁ - y₁‖ < r / 2 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz₁
      have h2 : ‖z₂ - y₂‖ < r / 2 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz₂
      calc ‖(z₁ - y₁) - (z₂ - y₂)‖ ≤ ‖z₁ - y₁‖ + ‖z₂ - y₂‖ := norm_sub_le _ _
        _ < r / 2 + r / 2 := add_lt_add h1 h2
        _ = r := add_halves r
    exact hr_sub hdist hmem⟩

private lemma continuous_clm_of_pointwise {X V E : Type} [TopologicalSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : X → (V →L[ℝ] E)) (hF : ∀ v : V, Continuous (fun x => F x v)) :
    Continuous F := by
  haveI : T2Space V := normed_t2Space V
  let b := Module.finBasis ℝ V
  have hrep : F = fun x => ∑ i, (b.coord i).toContinuousLinearMap.smulRight (F x (b i)) := by
    funext x
    ext v
    have hv := b.sum_repr v
    conv_lhs => rw [← hv]
    simp only [map_sum, _root_.map_smul, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smulRight_apply, LinearMap.coe_toContinuousLinearMap',
      Basis.coord_apply]
  rw [hrep]
  refine continuous_finset_sum Finset.univ fun i _ => ?_
  have hsmul : Continuous (fun e : E => (b.coord i).toContinuousLinearMap.smulRight e) :=
    (ContinuousLinearMap.smulRightL ℝ V E (b.coord i).toContinuousLinearMap).continuous
  exact hsmul.comp (hF (b i))

/-- Surjectivity of `stabilizedValue (ray.path τ).1 ((ray.targetMultExp τ) ∘ L_hi)` for every `τ`. -/
theorem WeightRay.surjective_stabilizedValue {T : FloerTarget} {p q : FloerEnd T} {k : ℕ}
    {δ δ' : ℝ} {hδ' : 0 < δ'} {hlt : δ' < δ}
    {m_hi : FloerModelledDatum T p q k δ} {m_lo : FloerModelledDatum T p q k δ'}
    (ray : WeightRay hδ' hlt m_hi m_lo) {n : ℕ} (L_hi : Aux n →ₗ[ℝ] m_hi.Y)
    (hs_hi : Function.Surjective (stabilizedValue m_hi.op L_hi)) (τ : unitInterval) :
    Function.Surjective
      (stabilizedValue (ray.path τ).1 ((ray.targetMultExp τ).toLinearMap.comp L_hi)) := by
  set D := (ray.path τ).1
  set L := (ray.targetMultExp τ).toLinearMap.comp L_hi
  set R : Submodule ℝ m_lo.Y := LinearMap.range D.toLinearMap
  have hR_closed : IsClosed (R : Set m_lo.Y) := by
    have h : (R : Set m_lo.Y) = Set.range D := LinearMap.range_coe _
    rw [h]; exact (ray.path τ).2.1
  haveI : IsClosed (R : Set m_lo.Y) := hR_closed
  haveI : FiniteDimensional ℝ (m_lo.Y ⧸ R) := (ray.path τ).2.2.2
  have hsub : Set.range (ray.targetMultExp τ) ⊆ ((LinearMap.range L).map R.mkQ).comap R.mkQ := by
    rintro _ ⟨v, rfl⟩
    obtain ⟨⟨a, w⟩, haw⟩ := hs_hi v
    have heq : L a + D (ray.sourceMultExp τ w) = ray.targetMultExp τ v := by
      change (ray.targetMultExp τ) (L_hi a) + (ray.path τ).1 (ray.sourceMultExp τ w) = _
      rw [ray.op_sourceMultExp τ w, ← map_add,
        show L_hi a + m_hi.op w = stabilizedValue m_hi.op L_hi (a, w) from rfl, haw]
    refine ⟨L a, LinearMap.mem_range_self L a, ?_⟩
    change Submodule.Quotient.mk (L a) = Submodule.Quotient.mk (ray.targetMultExp τ v)
    rw [Submodule.Quotient.eq]
    have hdiff : L a - ray.targetMultExp τ v = D (-ray.sourceMultExp τ w) := by
      rw [map_neg, ← heq]; abel
    exact ⟨-ray.sourceMultExp τ w, hdiff.symm⟩
  have hdense : Dense (((LinearMap.range L).map R.mkQ : Submodule ℝ (m_lo.Y ⧸ R)) : Set (m_lo.Y ⧸ R)) := by
    have h1 : Dense (R.mkQ '' Set.range (ray.targetMultExp τ)) :=
      (Function.Surjective.denseRange (Submodule.mkQ_surjective R)).dense_image
        continuous_quot_mk (ray.targetMultExp_denseRange τ)
    refine h1.mono ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hsub hy
  haveI : T2Space (m_lo.Y ⧸ R) := quotient_t2Space R hR_closed
  have hclosed_Q : IsClosed (((LinearMap.range L).map R.mkQ : Submodule ℝ (m_lo.Y ⧸ R)) : Set (m_lo.Y ⧸ R)) :=
    Submodule.closed_of_finiteDimensional _
  have htop : (LinearMap.range L).map R.mkQ = ⊤ := by
    refine SetLike.coe_injective ?_
    rw [Submodule.top_coe, ← hclosed_Q.closure_eq, hdense.closure_eq]
  intro y
  have hy : R.mkQ y ∈ (LinearMap.range L).map R.mkQ := htop.symm ▸ Submodule.mem_top
  rcases Submodule.mem_map.mp hy with ⟨z, ⟨a, rfl⟩, hza⟩
  have hmem : y - L a ∈ R := by
    have hq : (Submodule.Quotient.mk y : m_lo.Y ⧸ R) = Submodule.Quotient.mk (L a) := hza.symm
    exact (Submodule.Quotient.eq R).mp hq
  rcases hmem with ⟨w, hw⟩
  refine ⟨(a, w), ?_⟩
  change L a + D w = y
  rw [show D w = y - L a from hw]; abel

/-- Bijection `stabilizedKernel m_hi.op L_hi ≃ₗ[ℝ] stabilizedKernel (ray.path τ).1 ((ray.targetMultExp τ) ∘ L_hi)`
given by `(a, w) ↦ (a, ray.sourceMultExp τ w)`. -/
def WeightRay.stabilizedKernelEquiv {T : FloerTarget} {p q : FloerEnd T} {k : ℕ}
    {δ δ' : ℝ} {hδ' : 0 < δ'} {hlt : δ' < δ}
    {m_hi : FloerModelledDatum T p q k δ} {m_lo : FloerModelledDatum T p q k δ'}
    (ray : WeightRay hδ' hlt m_hi m_lo)
    (hp : m_lo.stage.path = m_hi.stage.path) (hm : m_lo.stage.map = m_hi.stage.map)
    {n : ℕ} (L_hi : Aux n →ₗ[ℝ] m_hi.Y)
    (hs_hi : Function.Surjective (stabilizedValue m_hi.op L_hi)) (τ : unitInterval) :
    stabilizedKernel m_hi.op L_hi ≃ₗ[ℝ]
      stabilizedKernel (ray.path τ).1 ((ray.targetMultExp τ).toLinearMap.comp L_hi) := by
  letI := stabilized_finite m_hi.op L_hi m_hi.fredholm
  haveI : T2Space (Aux n) := normed_t2Space _
  let M : unitInterval → (Aux n →L[ℝ] m_lo.Y) := fun s =>
    (ray.targetMultExp s).comp (LinearMap.toContinuousLinearMap L_hi)
  have hM_eq : ∀ s, (M s).toLinearMap = (ray.targetMultExp s).toLinearMap.comp L_hi :=
    fun _ => LinearMap.ext fun _ => by simp [M]
  have hM : Continuous M :=
    continuous_clm_of_pointwise M fun a => ray.continuous_targetMultExp_apply hp hm (L_hi a)
  have hsurj : ∀ s, Function.Surjective (stabilizedValue (ray.path s).1 (M s).toLinearMap) := fun s => by
    rw [hM_eq s]; exact ray.surjective_stabilizedValue L_hi hs_hi s
  have hmem : ∀ s (x : stabilizedKernel m_hi.op L_hi),
      (x.1.1, ray.sourceMultExp s x.1.2) ∈
        LinearMap.ker (stabilizedValue (ray.path s).1 ((ray.targetMultExp s).toLinearMap.comp L_hi)) := by
    intro s ⟨⟨a, w⟩, hx⟩
    change ray.targetMultExp s (L_hi a) + (ray.path s).1 (ray.sourceMultExp s w) = 0
    rw [ray.op_sourceMultExp s w, ← map_add]
    have h0 : L_hi a + m_hi.op w = 0 := hx
    rw [h0, map_zero]
  let f : stabilizedKernel m_hi.op L_hi →ₗ[ℝ]
      stabilizedKernel (ray.path τ).1 ((ray.targetMultExp τ).toLinearMap.comp L_hi) :=
    { toFun := fun x => ⟨(x.1.1, ray.sourceMultExp τ x.1.2), hmem τ x⟩
      map_add' := fun x y => Subtype.ext (Prod.ext rfl (map_add _ _ _))
      map_smul' := fun r x => Subtype.ext (Prod.ext rfl (_root_.map_smul _ _ _)) }
  have hinj : Function.Injective f := by
    rintro ⟨⟨a₁, w₁⟩, _⟩ ⟨⟨a₂, w₂⟩, _⟩ h
    have h' := congrArg Subtype.val h
    have ha : a₁ = a₂ := congrArg Prod.fst h'
    have hw : w₁ = w₂ := ray.sourceMultExp_injective τ (congrArg Prod.snd h')
    exact Subtype.ext (Prod.ext ha hw)
  -- `finrank` of `stabilizedKernel (ray.path s).1 (M s)` is locally constant on `unitInterval`,
  -- hence equal to its value at `s = 1`, which equals `finrank (stabilizedKernel m_hi.op L_hi)`.
  have hfin_loc : IsLocallyConstant (fun s : unitInterval =>
      Module.finrank ℝ (stabilizedKernel (ray.path s).1 (M s).toLinearMap)) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro s₀
    obtain ⟨Q₀, hQ₀⟩ := exists_right_inverse (ray.path s₀).1 (ray.path s₀).2 (M s₀).toLinearMap (hsurj s₀)
    have haug_cont : Continuous (fun s : unitInterval => augmented (ray.path s).1 (M s).toLinearMap) := by
      have h : (fun s : unitInterval => augmented (ray.path s).1 (M s).toLinearMap) =
          fun s => (M s).comp (ContinuousLinearMap.fst ℝ (Aux n) m_lo.W) +
            (ray.path s).1.comp (ContinuousLinearMap.snd ℝ (Aux n) m_lo.W) := by
        funext s; exact ContinuousLinearMap.ext fun _ => rfl
      rw [h]
      exact (hM.clm_comp continuous_const).add
        ((continuous_subtype_val.comp ray.path.continuous).clm_comp continuous_const)
    have hopen : IsOpen {s : unitInterval | CanCorrect (augmented (ray.path s).1 (M s).toLinearMap) Q₀} :=
      isOpen_canCorrect.preimage (haug_cont.prod_mk continuous_const)
    have hs₀_mem : CanCorrect (augmented (ray.path s₀).1 (M s₀).toLinearMap) Q₀ := hQ₀.canCorrect
    filter_upwards [hopen.mem_nhds hs₀_mem] with s hs
    have hker_eq := kernelChange hs hs₀_mem
    have heq_s : operatorKernel (augmented (ray.path s).1 (M s).toLinearMap) ≃ₗ[ℝ]
        stabilizedKernel (ray.path s).1 (M s).toLinearMap :=
      { toFun := fun x => ⟨x.val, x.property⟩
        invFun := fun x => ⟨x.val, x.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have heq_s₀ : operatorKernel (augmented (ray.path s₀).1 (M s₀).toLinearMap) ≃ₗ[ℝ]
        stabilizedKernel (ray.path s₀).1 (M s₀).toLinearMap :=
      { toFun := fun x => ⟨x.val, x.property⟩
        invFun := fun x => ⟨x.val, x.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact (heq_s.symm.trans (hker_eq.trans heq_s₀)).finrank_eq
  have hfin_1 : Module.finrank ℝ (stabilizedKernel m_hi.op L_hi) =
      Module.finrank ℝ (stabilizedKernel (ray.path 1).1 (M 1).toLinearMap) := by
    have hM1 : ∀ a, ray.N_hi (L_hi a) = (M 1).toLinearMap (LinearEquiv.refl ℝ (Aux n) a) := fun a => by
      change ray.N_hi (L_hi a) = ray.targetMultExp 1 (L_hi a)
      rw [ray.targetMultExp_one]; rfl
    have heq1 := stabilizedKernelConj m_hi.op ray.M_hi ray.N_hi L_hi (M 1).toLinearMap
      (LinearEquiv.refl ℝ (Aux n)) hM1
    have hp1 : (ray.path 1).1 = conjugated m_hi.op ray.M_hi ray.N_hi :=
      congrArg Subtype.val ray.path.target
    exact (heq1.trans (stabilizedKernelEq hp1.symm)).finrank_eq
  have hfin_eq : Module.finrank ℝ (stabilizedKernel m_hi.op L_hi) =
      Module.finrank ℝ (stabilizedKernel (ray.path τ).1 ((ray.targetMultExp τ).toLinearMap.comp L_hi)) := by
    rw [← hM_eq τ]
    exact hfin_1.trans (hfin_loc.apply_eq_of_isPreconnected isPreconnected_univ (Set.mem_univ 1) (Set.mem_univ τ))
  haveI := stabilized_finite (ray.path τ).1 ((ray.targetMultExp τ).toLinearMap.comp L_hi) (ray.path τ).2
  have hbij : Function.Bijective f :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hinj⟩
  exact LinearEquiv.ofBijective f hbij

private lemma stabilizationScalar_congr {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {D : W →L[ℝ] Y} (hD : fredholmCondition D) {n : ℕ}
    {L₁ L₂ : Aux n →ₗ[ℝ] Y} (hL : L₁ = L₂)
    (hs₁ : Function.Surjective (stabilizedValue D L₁))
    (hs₂ : Function.Surjective (stabilizedValue D L₂))
    {K : Type} [AddCommGroup K] [Module ℝ K] [FiniteDimensional ℝ K]
    (kV : DetFrame.Frame K) (f : DetFrame.Frame (Aux n))
    (e₁ : K ≃ₗ[ℝ] stabilizedKernel D L₁) (e₂ : K ≃ₗ[ℝ] stabilizedKernel D L₂)
    (he : ∀ x, (e₁ x : Aux n × W) = (e₂ x : Aux n × W)) :
    stabilizationScalar D hD L₁ hs₁ (DetFrame.push kV e₁) f =
      stabilizationScalar D hD L₂ hs₂ (DetFrame.push kV e₂) f := by
  subst hL
  have he' : e₁ = e₂ := LinearEquiv.ext fun x => Subtype.ext (he x)
  subst he'
  rfl

/-- `ray.orientUp h` intertwines `stabilizationScalar` between `(m_hi.op, L_hi)` and
`(m_lo.op, targetIncl ∘ L_hi)`. -/
theorem weightRay_stabilizationScalar_compat (h : PathLifting)
    {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ δ' : ℝ}
    {hδ' : 0 < δ'} {hlt : δ' < δ}
    {m_hi : FloerModelledDatum T p q k δ} {m_lo : FloerModelledDatum T p q k δ'}
    (ray : WeightRay hδ' hlt m_hi m_lo)
    (hp : m_lo.stage.path = m_hi.stage.path) (hm : m_lo.stage.map = m_hi.stage.map)
    {n : ℕ} (L_hi : Aux n →ₗ[ℝ] m_hi.Y)
    (hs_hi : Function.Surjective (stabilizedValue m_hi.op L_hi))
    (hs_lo : Function.Surjective (stabilizedValue m_lo.op ((targetIncl hδ' hlt.le m_hi m_lo hp hm).toLinearMap.comp L_hi)))
    (κ_incl : stabilizedKernel m_hi.op L_hi ≃ₗ[ℝ]
      stabilizedKernel m_lo.op ((targetIncl hδ' hlt.le m_hi m_lo hp hm).toLinearMap.comp L_hi))
    (hκ_incl : ∀ x, (κ_incl x : Aux n × m_lo.W) = (x.1.1, sourceIncl hδ' hlt.le m_hi m_lo hp hm x.1.2))
    (kV : DetFrame.Frame (stabilizedKernel m_hi.op L_hi))
    (f : DetFrame.Frame (Aux n))
    (φ : m_lo.orientation) :
    (ray.orientUp h φ).val ((stabilizationScalar m_hi.op m_hi.fredholm L_hi hs_hi kV f).symm 1) =
      φ.val ((stabilizationScalar m_lo.op m_lo.fredholm
        ((targetIncl hδ' hlt.le m_hi m_lo hp hm).toLinearMap.comp L_hi) hs_lo
        (DetFrame.push kV κ_incl) f).symm 1) := by
  letI := stabilized_finite m_hi.op L_hi m_hi.fredholm
  haveI : T2Space (Aux n) := normed_t2Space _
  haveI : T2Space (stabilizedKernel m_hi.op L_hi) := normed_t2Space _
  let M : unitInterval → (Aux n →L[ℝ] m_lo.Y) := fun τ =>
    (ray.targetMultExp τ).comp (LinearMap.toContinuousLinearMap L_hi)
  have hM_eq : ∀ τ, (M τ).toLinearMap = (ray.targetMultExp τ).toLinearMap.comp L_hi :=
    fun _ => LinearMap.ext fun _ => by simp [M]
  have hM : Continuous M :=
    continuous_clm_of_pointwise M fun a => ray.continuous_targetMultExp_apply hp hm (L_hi a)
  have hsurj : ∀ τ, Function.Surjective (stabilizedValue (ray.path τ).1 (M τ).toLinearMap) := fun τ => by
    rw [hM_eq τ]; exact ray.surjective_stabilizedValue L_hi hs_hi τ
  let Ψ : unitInterval → (stabilizedKernel m_hi.op L_hi →L[ℝ] Aux n × m_lo.W) := fun τ =>
    LinearMap.toContinuousLinearMap
      { toFun := fun x => (x.1.1, ray.sourceMultExp τ x.1.2)
        map_add' := fun _ _ => Prod.ext rfl (map_add _ _ _)
        map_smul' := fun _ _ => Prod.ext rfl (_root_.map_smul _ _ _) }
  have hΨ : Continuous Ψ :=
    continuous_clm_of_pointwise Ψ fun x =>
      continuous_const.prod_mk (ray.continuous_sourceMultExp_apply hp hm x.1.2)
  have hmem : ∀ τ x, Ψ τ x ∈ LinearMap.ker (stabilizedValue (ray.path τ).1 (M τ).toLinearMap) := by
    intro τ ⟨⟨a, w⟩, hx⟩
    change ray.targetMultExp τ (L_hi a) + (ray.path τ).1 (ray.sourceMultExp τ w) = 0
    rw [ray.op_sourceMultExp τ w, ← map_add]
    have h0 : L_hi a + m_hi.op w = 0 := hx
    rw [h0, map_zero]
  let κ_of : ∀ τ, stabilizedKernel m_hi.op L_hi ≃ₗ[ℝ]
      stabilizedKernel (ray.path τ).1 (M τ).toLinearMap := fun τ =>
    (ray.stabilizedKernelEquiv hp hm L_hi hs_hi τ).trans
      (LinearEquiv.ofEq _ _ (by rw [hM_eq τ]))
  have hbij : ∀ τ, Function.Bijective (fun x =>
      (⟨Ψ τ x, hmem τ x⟩ : stabilizedKernel (ray.path τ).1 (M τ).toLinearMap)) := fun τ =>
    (κ_of τ).bijective
  let κ₀ := κ_of 0
  let κ₁ := κ_of 1
  have hdet0 : 0 < LinearMap.det
      ((LinearEquiv.ofBijective ((Ψ 0).toLinearMap.codRestrict _ (hmem 0)) (hbij 0)).symm.toLinearMap ∘ₗ
        κ₀.toLinearMap) := by
    have hid : ((LinearEquiv.ofBijective ((Ψ 0).toLinearMap.codRestrict _ (hmem 0)) (hbij 0)).symm.toLinearMap ∘ₗ
        κ₀.toLinearMap) = LinearMap.id := by
      apply LinearMap.ext; intro x
      apply (LinearEquiv.ofBijective ((Ψ 0).toLinearMap.codRestrict _ (hmem 0)) (hbij 0)).injective
      rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, LinearMap.id_apply]
      rfl
    rw [hid, LinearMap.det_id]; exact zero_lt_one
  have hdet1 : 0 < LinearMap.det
      ((LinearEquiv.ofBijective ((Ψ 1).toLinearMap.codRestrict _ (hmem 1)) (hbij 1)).symm.toLinearMap ∘ₗ
        κ₁.toLinearMap) := by
    have hid : ((LinearEquiv.ofBijective ((Ψ 1).toLinearMap.codRestrict _ (hmem 1)) (hbij 1)).symm.toLinearMap ∘ₗ
        κ₁.toLinearMap) = LinearMap.id := by
      apply LinearMap.ext; intro x
      apply (LinearEquiv.ofBijective ((Ψ 1).toLinearMap.codRestrict _ (hmem 1)) (hbij 1)).injective
      rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, LinearMap.id_apply]
      rfl
    rw [hid, LinearMap.det_id]; exact zero_lt_one
  have hM0_eq : (M 0).toLinearMap = (targetIncl hδ' hlt.le m_hi m_lo hp hm).toLinearMap.comp L_hi := by
    apply LinearMap.ext; intro a
    change ray.targetMultExp 0 (L_hi a) = targetIncl hδ' hlt.le m_hi m_lo hp hm (L_hi a)
    rw [ray.targetMultExp_zero hp hm]
  have hs0 : Function.Surjective (stabilizedValue m_lo.op (M 0).toLinearMap) := hM0_eq ▸ hs_lo
  have hM1 : ∀ a, ray.N_hi (L_hi a) = (M 1).toLinearMap (LinearEquiv.refl ℝ (Aux n) a) := fun a => by
    change ray.N_hi (L_hi a) = ray.targetMultExp 1 (L_hi a)
    rw [ray.targetMultExp_one]; rfl
  have hs1 : Function.Surjective (stabilizedValue (conjugated m_hi.op ray.M_hi ray.N_hi) (M 1).toLinearMap) := by
    have hp1 : (ray.path 1).1 = conjugated m_hi.op ray.M_hi ray.N_hi := congrArg Subtype.val ray.path.target
    exact hp1 ▸ hsurj 1
  have htr := transport_along_stabilization h ray.path M hM hsurj Ψ hΨ hmem hbij kV f κ₀ κ₁
    hdet0 hdet1 hs0 hs1 φ
  have hconj := stabilizationScalar_conj m_hi.op m_hi.fredholm ray.M_hi ray.N_hi ray.conjHi
    L_hi (M 1).toLinearMap hs_hi hs1 (LinearEquiv.refl ℝ (Aux n)) hM1 kV f (ray.orientUp h φ)
  have hpush_f : DetFrame.push f (LinearEquiv.refl ℝ (Aux n)) = f := by
    refine Basis.eq_of_apply_eq fun i => ?_
    simp [DetFrame.push]
  have hκ1_eq : κ₁.trans (stabilizedKernelEq (congrArg Subtype.val ray.path.target)) =
      stabilizedKernelConj m_hi.op ray.M_hi ray.N_hi L_hi (M 1).toLinearMap
        (LinearEquiv.refl ℝ (Aux n)) hM1 := by
    ext x
    · rfl
    · change ray.sourceMultExp 1 x.1.2 = ray.M_hi x.1.2
      rw [ray.sourceMultExp_one]; rfl
  have horient : ray.conjHi.orientation m_hi.op ray.M_hi ray.N_hi m_hi.fredholm (ray.orientUp h φ) =
      pathTransport h ray.path φ := by
    unfold WeightRay.orientUp
    simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  rw [horient, hpush_f, ← hκ1_eq] at hconj
  rw [← hconj, htr]
  -- Now transport across `hM0_eq` and `hκ_incl` at `τ = 0`
  have hκ0_eq : ∀ x, ((κ₀.trans (stabilizedKernelEq (congrArg Subtype.val ray.path.source))) x : Aux n × m_lo.W) =
      (κ_incl x : Aux n × m_lo.W) := by
    intro x
    rw [hκ_incl x]
    change (x.1.1, ray.sourceMultExp 0 x.1.2) = _
    rw [ray.sourceMultExp_zero hp hm]
  exact congrArg φ.val (congrArg (fun e => e.symm 1)
    (stabilizationScalar_congr m_lo.fredholm hM0_eq hs0 hs_lo kV f _ κ_incl hκ0_eq))

def auxCast {n m : ℕ} (h : n = m) : Aux n ≃ₗ[ℝ] Aux m :=
  h ▸ LinearEquiv.refl ℝ (Aux n)

/-- Gluing compatibility along three `WeightRay`s: if `Φ_hi` satisfies `FloerGluingFormula d_hi S_hi κ_hi`
and `Φ_lo` satisfies `FloerGluingFormula d_lo S_lo κ_lo` where `S_lo.L_i = targetIncl_i ∘ S_hi.L_i` and
`κ_lo` intertwines `κ_hi` via `sourceIncl`, then `ray₃.orientUp h` intertwines `Φ_lo` and `Φ_hi`. -/
theorem weightRay_gluing_compat (h : PathLifting)
    {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ δ' : ℝ}
    {hδ' : 0 < δ'} {hlt : δ' < δ}
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {m₁_lo : FloerModelledDatum T p q k δ'} {m₂_lo : FloerModelledDatum T q r k δ'}
    (hp₁ : m₁_lo.stage.path = m₁.stage.path) (hm₁ : m₁_lo.stage.map = m₁.stage.map)
    (hp₂ : m₂_lo.stage.path = m₂.stage.path) (hm₂ : m₂_lo.stage.map = m₂.stage.map)
    (d : FloerGluingDiagram m₁ m₂) (d_lo : FloerGluingDiagram m₁_lo m₂_lo)
    (hp₃ : d_lo.glued.stage.path = d.glued.stage.path) (hm₃ : d_lo.glued.stage.map = d.glued.stage.map)
    (ray₁ : WeightRay hδ' hlt m₁ m₁_lo)
    (ray₂ : WeightRay hδ' hlt m₂ m₂_lo)
    (ray₃ : WeightRay hδ' hlt d.glued d_lo.glued)
    (S : FloerStabilization d) (S_lo : FloerStabilization d_lo)
    (hn₁ : S_lo.n₁ = S.n₁) (hn₂ : S_lo.n₂ = S.n₂)
    (hL₁ : ∀ a, S_lo.L₁ (auxCast hn₁.symm a) = targetIncl hδ' hlt.le m₁ m₁_lo hp₁ hm₁ (S.L₁ a))
    (hL₂ : ∀ a, S_lo.L₂ (auxCast hn₂.symm a) = targetIncl hδ' hlt.le m₂ m₂_lo hp₂ hm₂ (S.L₂ a))
    (hL₃ : ∀ a, S_lo.L₃ (auxCast (congrArg₂ (· + ·) hn₁.symm hn₂.symm) a) =
      targetIncl hδ' hlt.le d.glued d_lo.glued hp₃ hm₃ (S.L₃ a))
    (κ : (stabilizedKernel m₁.op S.L₁ × stabilizedKernel m₂.op S.L₂) ≃ₗ[ℝ]
      stabilizedKernel d.glued.op S.L₃)
    (κ_lo : (stabilizedKernel m₁_lo.op S_lo.L₁ × stabilizedKernel m₂_lo.op S_lo.L₂) ≃ₗ[ℝ]
      stabilizedKernel d_lo.glued.op S_lo.L₃)
    (ι₁ : stabilizedKernel m₁.op S.L₁ ≃ₗ[ℝ] stabilizedKernel m₁_lo.op S_lo.L₁)
    (ι₂ : stabilizedKernel m₂.op S.L₂ ≃ₗ[ℝ] stabilizedKernel m₂_lo.op S_lo.L₂)
    (ι₃ : stabilizedKernel d.glued.op S.L₃ ≃ₗ[ℝ] stabilizedKernel d_lo.glued.op S_lo.L₃)
    (hι₁ : ∀ x, (ι₁ x : Aux S_lo.n₁ × m₁_lo.W) =
      (auxCast hn₁.symm x.1.1, sourceIncl hδ' hlt.le m₁ m₁_lo hp₁ hm₁ x.1.2))
    (hι₂ : ∀ x, (ι₂ x : Aux S_lo.n₂ × m₂_lo.W) =
      (auxCast hn₂.symm x.1.1, sourceIncl hδ' hlt.le m₂ m₂_lo hp₂ hm₂ x.1.2))
    (hι₃ : ∀ x, (ι₃ x : Aux (S_lo.n₁ + S_lo.n₂) × d_lo.glued.W) =
      (auxCast (congrArg₂ (· + ·) hn₁.symm hn₂.symm) x.1.1,
        sourceIncl hδ' hlt.le d.glued d_lo.glued hp₃ hm₃ x.1.2))
    (hκ_comm : ∀ x₁ x₂, κ_lo (ι₁ x₁, ι₂ x₂) = ι₃ (κ (x₁, x₂)))
    (Φ : (m₁.orientation ⊗[ℤ] m₂.orientation) ≃ₗ[ℤ] d.glued.orientation)
    (Φ_lo : (m₁_lo.orientation ⊗[ℤ] m₂_lo.orientation) ≃ₗ[ℤ] d_lo.glued.orientation)
    (hΦ : FloerGluingFormula d S κ Φ) (hΦ_lo : FloerGluingFormula d_lo S_lo κ_lo Φ_lo)
    (y₁ : m₁_lo.orientation) (y₂ : m₂_lo.orientation) :
    ray₃.orientUp h (Φ_lo (y₁ ⊗ₜ[ℤ] y₂)) =
      Φ (ray₁.orientUp h y₁ ⊗ₜ[ℤ] ray₂.orientUp h y₂) := by
  -- Reduce to equality of `S_lo.n₁ = S.n₁` and `S_lo.n₂ = S.n₂`
  rcases S_lo with ⟨n₁', n₂', L₁', L₂', L₃', surj₁', surj₂', surj₃', away₁', away₂', away₃',
    e', e'_apply, Λ_glued', innerF', innerF'_symm, innerF'_nonneg, innerF'_pos,
    kernel_le', proj', proj'_mem, proj'_ortho⟩
  dsimp only at hn₁ hn₂
  subst hn₁; subst hn₂
  have hL₁' : L₁' = (targetIncl hδ' hlt.le m₁ m₁_lo hp₁ hm₁).toLinearMap.comp S.L₁ :=
    LinearMap.ext fun a => by simpa [auxCast] using hL₁ a
  have hL₂' : L₂' = (targetIncl hδ' hlt.le m₂ m₂_lo hp₂ hm₂).toLinearMap.comp S.L₂ :=
    LinearMap.ext fun a => by simpa [auxCast] using hL₂ a
  have hL₃' : L₃' = (targetIncl hδ' hlt.le d.glued d_lo.glued hp₃ hm₃).toLinearMap.comp S.L₃ :=
    LinearMap.ext fun a => by simpa [auxCast] using hL₃ a
  have he' : e' = S.e := by
    apply LinearEquiv.ext
    rintro ⟨a₁, a₂⟩
    ext i
    rw [show e' (a₁, a₂) i = e'.toLinearMap (a₁, a₂) i from rfl, e'_apply,
      show S.e (a₁, a₂) i = S.e.toLinearMap (a₁, a₂) i from rfl, S.e_apply]
  subst hL₁'; subst hL₂'; subst hL₃'; subst he'
  letI := stabilized_finite m₁.op S.L₁ m₁.fredholm
  letI := stabilized_finite m₂.op S.L₂ m₂.fredholm
  letI := stabilized_finite d.glued.op S.L₃ d.glued.fredholm
  haveI : Module.Free ℝ (stabilizedKernel m₁.op S.L₁) := Module.Free.of_divisionRing ℝ _
  haveI : Module.Free ℝ (stabilizedKernel m₂.op S.L₂) := Module.Free.of_divisionRing ℝ _
  let k₁ : DetFrame.Frame (stabilizedKernel m₁.op S.L₁) := Module.finBasis ℝ _
  let k₂ : DetFrame.Frame (stabilizedKernel m₂.op S.L₂) := Module.finBasis ℝ _
  let f₁ : DetFrame.Frame (Aux S.n₁) := Module.finBasis ℝ _
  let f₂ : DetFrame.Frame (Aux S.n₂) := Module.finBasis ℝ _
  have hjoin : joinedFrame κ_lo (DetFrame.push k₁ ι₁) (DetFrame.push k₂ ι₂) =
      DetFrame.push (joinedFrame κ k₁ k₂) ι₃ := by
    refine Basis.eq_of_apply_eq fun i => ?_
    have hidx : Module.finrank ℝ (stabilizedKernel m₁_lo.op _) =
        Module.finrank ℝ (stabilizedKernel m₁.op S.L₁) := ι₁.symm.finrank_eq
    have hidx2 : Module.finrank ℝ (stabilizedKernel m₂_lo.op _) =
        Module.finrank ℝ (stabilizedKernel m₂.op S.L₂) := ι₂.symm.finrank_eq
    have hidx3 : Module.finrank ℝ (stabilizedKernel d_lo.glued.op _) =
        Module.finrank ℝ (stabilizedKernel d.glued.op S.L₃) := ι₃.symm.finrank_eq
    -- Compare on the preimage of `i` under `finSumFinEquiv`
    let e_hi := finSumFinEquiv.trans (finCongr (by
      simpa using (Module.finrank_eq_card_basis ((k₁.prod k₂).map κ)).symm))
    let e_lo := finSumFinEquiv.trans (finCongr (by
      simpa using (Module.finrank_eq_card_basis (((DetFrame.push k₁ ι₁).prod (DetFrame.push k₂ ι₂)).map κ_lo)).symm))
    obtain ⟨s, hs⟩ := e_lo.surjective i
    subst hs
    -- Evaluate LHS
    have hlhs : joinedFrame κ_lo (DetFrame.push k₁ ι₁) (DetFrame.push k₂ ι₂) (e_lo s) =
        κ_lo (((DetFrame.push k₁ ι₁).prod (DetFrame.push k₂ ι₂)) s) := by
      dsimp only [joinedFrame, e_lo]
      simp only [Basis.reindex_apply, Equiv.symm_apply_apply, Basis.map_apply]
    rw [hlhs]
    -- Evaluate RHS
    have hfin_eq : e_lo s = finCongr hidx3.symm (e_hi (Sum.map (finCongr hidx) (finCongr hidx2) s)) := by
      apply Fin.ext
      rcases s with j | l <;> simp [e_lo, e_hi, hidx]
    rw [hfin_eq]
    conv_rhs => rw [DetFrame.push, Basis.reindex_apply, Equiv.symm_apply_apply, Basis.map_apply]
    have hrhs : joinedFrame κ k₁ k₂ (e_hi (Sum.map (finCongr hidx) (finCongr hidx2) s)) =
        κ ((k₁.prod k₂) (Sum.map (finCongr hidx) (finCongr hidx2) s)) := by
      dsimp only [joinedFrame, e_hi]
      simp only [Basis.reindex_apply, Equiv.symm_apply_apply, Basis.map_apply]
    rw [hrhs]
    rcases s with j | l
    · simp only [Sum.map_inl, Basis.prod_apply, LinearMap.coe_inl, Function.comp_apply,
        Sum.elim_inl, DetFrame.push, Basis.reindex_apply, Basis.map_apply, Equiv.symm_apply_apply,
        finCongr_symm]
      have h0 : ι₂ 0 = 0 := map_zero ι₂
      rw [← h0, hκ_comm]
    · simp only [Sum.map_inr, Basis.prod_apply, LinearMap.coe_inr, Function.comp_apply,
        Sum.elim_inr, DetFrame.push, Basis.reindex_apply, Basis.map_apply, Equiv.symm_apply_apply,
        finCongr_symm]
      have h0 : ι₁ 0 = 0 := map_zero ι₁
      rw [← h0, hκ_comm]
  -- Two elements of `d.glued.orientation` are equal iff they agree on a nonzero vector of `determinantModel d.glued.op`.
  let s₃ := stabilizationScalar d.glued.op d.glued.fredholm S.L₃ S.surj₃
    (joinedFrame κ k₁ k₂) (joinedFrame S.e f₁ f₂)
  have hv₃_ne : s₃.symm 1 ≠ 0 := symm_one_ne_zero s₃
  have heval_eq : (ray₃.orientUp h (Φ_lo (y₁ ⊗ₜ[ℤ] y₂))).val (s₃.symm 1) =
      (Φ (ray₁.orientUp h y₁ ⊗ₜ[ℤ] ray₂.orientUp h y₂)).val (s₃.symm 1) := by
    have hc₃ := weightRay_stabilizationScalar_compat h ray₃ hp₃ hm₃ S.L₃ S.surj₃ surj₃' ι₃
      (fun x => by simpa [auxCast] using hι₃ x) (joinedFrame κ k₁ k₂) (joinedFrame S.e f₁ f₂)
      (Φ_lo (y₁ ⊗ₜ[ℤ] y₂))
    have hc₁ := weightRay_stabilizationScalar_compat h ray₁ hp₁ hm₁ S.L₁ S.surj₁ surj₁' ι₁
      (fun x => by simpa [auxCast] using hι₁ x) k₁ f₁ y₁
    have hc₂ := weightRay_stabilizationScalar_compat h ray₂ hp₂ hm₂ S.L₂ S.surj₂ surj₂' ι₂
      (fun x => by simpa [auxCast] using hι₂ x) k₂ f₂ y₂
    have hF_hi := hΦ k₁ f₁ k₂ f₂ (ray₁.orientUp h y₁) (ray₂.orientUp h y₂)
    have hF_lo := hΦ_lo (DetFrame.push k₁ ι₁) f₁ (DetFrame.push k₂ ι₂) f₂ y₁ y₂
    have hfr : Module.finrank ℝ (stabilizedKernel m₁_lo.op _) =
        Module.finrank ℝ (stabilizedKernel m₁.op S.L₁) := ι₁.symm.finrank_eq
    have hR : ((ray₃.orientUp h (Φ_lo (y₁ ⊗ₜ[ℤ] y₂))).val (s₃.symm 1) : ℝ) =
        ((Φ (ray₁.orientUp h y₁ ⊗ₜ[ℤ] ray₂.orientUp h y₂)).val (s₃.symm 1) : ℝ) := by
      rw [hc₃, ← hjoin, hF_lo, hF_hi, hc₁, hc₂, hfr]
    exact_mod_cast hR
  have hfr₃ : Module.finrank ℝ (determinantModel d.glued.op) = 1 :=
    determinantModel_finrank d.glued.op d.glued.fredholm
  haveI : FiniteDimensional ℝ (determinantModel d.glued.op) :=
    FiniteDimensional.of_finrank_pos (by rw [hfr₃]; exact one_pos)
  exact (orientationEvalEquiv hfr₃ (s₃.symm 1) hv₃_ne).injective heval_eq

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers.Weight
end
