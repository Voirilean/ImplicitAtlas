import ImplicitAtlas.Specs.Full.EL.FloerGluingAssocEndpointLeftIterSplit
import ImplicitAtlas.Specs.Full.EL.FloerGluingLinearSplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue.Inner
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue.SobolevHelpers
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels.Transfer
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Models.Local
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Compact.Bounds
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage.PointEval
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Cokernel.Glue
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection.LeviCivita.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Bound.FarWeight

/-!
# Left endpoint of the iterated gluing comparison

Pardon, §C.13.5, (C.13.22)–(C.13.24). The fixed-model estimates and
Hilbert space calculations adapt the private proofs in RightCompare.
Here the first gluing is on pieces 1 and 2. The second cut is at zero,
whereas the simultaneous cut is at -L₁/2.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 1500000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.EndpointCompare.LeftIterated.Base

open MeasureTheory Set Filter Topology Metric
open scoped Manifold ContDiff unitInterval ENNReal
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.FamilyDet
open ImplicitAtlas.Full.EL.FloerGluingAssoc
open ImplicitAtlas.Full.AN (FloerTime AlmostComplexStructure)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection
  (gAt metricAt_eq fromCoords_toCoords)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
  (l2InnerVal l2InnerVal_eq l2Inner l2Inner_nonneg l2Inner_pos floerMetric_integrableOn)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
  (sourceModel_rel_ae_eq sourceModel_rel_of_ae)

attribute [-instance]
  TopologicalSpace.NoetherianSpace.compactSpace
  AlexandrovDiscrete.toLocallyCompactSpace
  Scott.topologicalSpace
  TripleGluingFamily.instW TripleGluingFamily.instSW
  TripleGluingFamily.instY TripleGluingFamily.instSY
  TripleGluingFamily.completeW TripleGluingFamily.completeY
  FloerTransport.instW FloerTransport.instSW
  FloerTransport.instY FloerTransport.instSY
  FloerTransport.completeW FloerTransport.completeY

private lemma floerMetric_nonneg' (F : FloerCylinderInput) (s : ℝ) (x : F.target.M) (v : F.target.E) :
    0 ≤ F.floerMetric s x v v := by
  by_cases hv : v = 0
  · subst hv; simp [FloerCylinderInput.floerMetric]
  · exact (F.floerMetric_pos s x v hv).le

private lemma floerMetric_add_left' (F : FloerCylinderInput) (s : ℝ) (x : F.target.M) (u v w : F.target.E) :
    F.floerMetric s x (u + v) w = F.floerMetric s x u w + F.floerMetric s x v w := by
  simp only [FloerCylinderInput.floerMetric, map_add, LinearMap.add_apply]

private lemma floerMetric_add_right' (F : FloerCylinderInput) (s : ℝ) (x : F.target.M) (u v w : F.target.E) :
    F.floerMetric s x u (v + w) = F.floerMetric s x u v + F.floerMetric s x u w := by
  simp only [FloerCylinderInput.floerMetric, map_add]

private lemma floerMetric_smul_left' (F : FloerCylinderInput) (s : ℝ) (x : F.target.M)
    (a : ℝ) (v w : F.target.E) :
    F.floerMetric s x (a • v) w = a * F.floerMetric s x v w := by
  simp only [FloerCylinderInput.floerMetric, _root_.map_smul, LinearMap.smul_apply, smul_eq_mul]

private lemma floerMetric_smul_right' (F : FloerCylinderInput) (s : ℝ) (x : F.target.M)
    (a : ℝ) (v w : F.target.E) :
    F.floerMetric s x v (a • w) = a * F.floerMetric s x v w := by
  simp only [FloerCylinderInput.floerMetric, _root_.map_smul, smul_eq_mul]

private lemma floerMetric_add_sq_le (F : FloerCylinderInput) (s : ℝ) (x : F.target.M)
    (u v : F.target.E) :
    F.floerMetric s x (u + v) (u + v) ≤
      2 * F.floerMetric s x u u + 2 * F.floerMetric s x v v := by
  have hdiff : 0 ≤ F.floerMetric s x (u + (-1 : ℝ) • v) (u + (-1 : ℝ) • v) :=
    floerMetric_nonneg' F s x _
  rw [floerMetric_add_left', floerMetric_add_right', floerMetric_add_right',
    floerMetric_smul_left', floerMetric_smul_right', floerMetric_smul_right',
    floerMetric_smul_left', F.floerMetric_symm s x v u] at hdiff
  rw [floerMetric_add_left', floerMetric_add_right', floerMetric_add_right',
    F.floerMetric_symm s x v u]
  linarith

/-! ### Section 1: Auxiliary & Hilbert / Orthogonal Projection Algebra -/

section Residuals

private def stripSet : Set PlaneCoord :=
  {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 < 1}

private lemma measurableSet_stripSet : MeasurableSet stripSet :=
  (measurableSet_le measurable_const (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable).inter
    (measurableSet_lt (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable measurable_const)

private lemma integrableOn_comp_add_strip {f : PlaneCoord → ℝ} (v : PlaneCoord) (hv0 : v 0 = 0)
    (hf : IntegrableOn f stripSet volume) :
    IntegrableOn (fun y : PlaneCoord => f (y + v)) stripSet volume ∧
    ∫ y in stripSet, f (y + v) = ∫ z in stripSet, f z := by
  have hmp : MeasurePreserving (fun y : PlaneCoord => y + v) volume volume :=
    measurePreserving_add_right volume v
  have hme : MeasurableEmbedding (fun y : PlaneCoord => y + v) :=
    (Homeomorph.addRight v).measurableEmbedding
  have hpre : (fun y : PlaneCoord => y + v) ⁻¹' stripSet = stripSet := by
    ext y
    change (0 ≤ (y + v) 0 ∧ (y + v) 0 < 1) ↔ (0 ≤ y 0 ∧ y 0 < 1)
    have h0 : (y + v) 0 = y 0 := by simp [hv0]
    rw [h0]
  have hres : MeasurePreserving (fun y : PlaneCoord => y + v)
      (volume.restrict stripSet) (volume.restrict stripSet) := by
    have h1 := hmp.restrict_preimage_emb hme stripSet
    rwa [hpre] at h1
  exact ⟨(hres.integrable_comp_emb hme).2 hf, hres.integral_comp hme f⟩

private lemma integrableOn_comp_sub_strip {f : PlaneCoord → ℝ} (v : PlaneCoord) (hv0 : v 0 = 0)
    (hf : IntegrableOn f stripSet volume) :
    IntegrableOn (fun y : PlaneCoord => f (y - v)) stripSet volume ∧
    ∫ y in stripSet, f (y - v) = ∫ z in stripSet, f z := by
  have hneg : (-v) 0 = 0 := by simp [hv0]
  have h := integrableOn_comp_add_strip (-v) hneg hf
  simpa only [sub_eq_add_neg] using h

private lemma innerF_eq_std {n m : ℕ} (h : n = m)
    (f : Aux n →ₗ[ℝ] Aux n →ₗ[ℝ] ℝ)
    (hf : HEq f (FloerGluingAssoc.stdAuxInnerProduct m).inner) (a b : Aux n) :
    f a b = ∑ i : Fin n, a i * b i := by
  subst h
  cases eq_of_heq hf
  rfl

private lemma stdAux_auxCast {n m : ℕ} (h : n = m) (a b : Aux n) :
    (∑ i : Fin m, auxCast h a i * auxCast h b i) = ∑ i : Fin n, a i * b i := by
  subst h
  rfl

private lemma stdAux_addCases {n₁ n₂ : ℕ} (a₁ b₁ : Aux n₁) (a₂ b₂ : Aux n₂) :
    (∑ i : Fin (n₁ + n₂), Fin.addCases a₁ a₂ i * Fin.addCases b₁ b₂ i) =
      (∑ i : Fin n₁, a₁ i * b₁ i) + (∑ j : Fin n₂, a₂ j * b₂ j) := by
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.addCases_left]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Fin.addCases_right]

/-- Combined `ℓ² ⊕ L²` inner product on `Aux N × W` from a continuous symmetric bilinear form. -/
private def prodInner {N : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (innerW : W →L[ℝ] W →L[ℝ] ℝ) (u v : Aux N × W) : ℝ :=
  (FloerGluingAssoc.stdAuxInnerProduct N).inner u.1 v.1 + innerW u.2 v.2

private lemma prodInner_self_eq {N : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (innerW : W →L[ℝ] W →L[ℝ] ℝ) (u : Aux N × W) :
    prodInner innerW u u = (∑ i : Fin N, (u.1 i) ^ 2) + innerW u.2 u.2 := by
  unfold prodInner FloerGluingAssoc.stdAuxInnerProduct
  simp only [LinearMap.coe_mk, AddHom.coe_mk, sq]

private lemma gluedL2Norm_eq_sqrt_prodInner {N : ℕ} {W : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (innerW : W →L[ℝ] W →L[ℝ] ℝ) (u : Aux N × W) :
    gluedL2Norm innerW u = Real.sqrt (prodInner innerW u u) := by
  rw [prodInner_self_eq]
  rfl

private lemma prodInner_symm {N : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (innerW : W →L[ℝ] W →L[ℝ] ℝ) (hsymm : ∀ x z, innerW x z = innerW z x)
    (u v : Aux N × W) : prodInner innerW u v = prodInner innerW v u := by
  unfold prodInner
  rw [(FloerGluingAssoc.stdAuxInnerProduct N).symm, hsymm]

private lemma prodInner_nonneg {N : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (innerW : W →L[ℝ] W →L[ℝ] ℝ) (hnn : ∀ x, 0 ≤ innerW x x)
    (u : Aux N × W) : 0 ≤ prodInner innerW u u :=
  add_nonneg ((FloerGluingAssoc.stdAuxInnerProduct N).nonneg u.1) (hnn u.2)

private lemma prodInner_add_left {N : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (innerW : W →L[ℝ] W →L[ℝ] ℝ) (u₁ u₂ v : Aux N × W) :
    prodInner innerW (u₁ + u₂) v = prodInner innerW u₁ v + prodInner innerW u₂ v := by
  unfold prodInner
  simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply,
    ContinuousLinearMap.add_apply]
  ring

private lemma prodInner_add_right {N : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (innerW : W →L[ℝ] W →L[ℝ] ℝ) (u v₁ v₂ : Aux N × W) :
    prodInner innerW u (v₁ + v₂) = prodInner innerW u v₁ + prodInner innerW u v₂ := by
  unfold prodInner
  simp only [Prod.fst_add, Prod.snd_add, map_add]
  ring

private lemma prodInner_sub_left {N : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (innerW : W →L[ℝ] W →L[ℝ] ℝ) (u₁ u₂ v : Aux N × W) :
    prodInner innerW (u₁ - u₂) v = prodInner innerW u₁ v - prodInner innerW u₂ v := by
  unfold prodInner
  simp only [Prod.fst_sub, Prod.snd_sub, map_sub, LinearMap.sub_apply,
    ContinuousLinearMap.sub_apply]
  ring

private lemma prodInner_sub_right {N : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (innerW : W →L[ℝ] W →L[ℝ] ℝ) (u v₁ v₂ : Aux N × W) :
    prodInner innerW u (v₁ - v₂) = prodInner innerW u v₁ - prodInner innerW u v₂ := by
  unfold prodInner
  simp only [Prod.fst_sub, Prod.snd_sub, map_sub]
  ring

private lemma prodInner_smul_left {N : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (innerW : W →L[ℝ] W →L[ℝ] ℝ) (c : ℝ) (u v : Aux N × W) :
    prodInner innerW (c • u) v = c * prodInner innerW u v := by
  unfold prodInner
  simp only [Prod.smul_fst, Prod.smul_snd, _root_.map_smul, LinearMap.smul_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

private lemma prodInner_smul_right {N : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (innerW : W →L[ℝ] W →L[ℝ] ℝ) (c : ℝ) (u v : Aux N × W) :
    prodInner innerW u (c • v) = c * prodInner innerW u v := by
  unfold prodInner
  simp only [Prod.smul_fst, Prod.smul_snd, _root_.map_smul, smul_eq_mul]
  ring

private lemma prodInner_cauchy_schwarz {N : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (innerW : W →L[ℝ] W →L[ℝ] ℝ) (hsymm : ∀ x z, innerW x z = innerW z x)
    (hnn : ∀ x, 0 ≤ innerW x x) (u v : Aux N × W) :
    prodInner innerW u v ≤
      Real.sqrt (prodInner innerW u u) * Real.sqrt (prodInner innerW v v) := by
  have hu : 0 ≤ prodInner innerW u u := prodInner_nonneg innerW hnn u
  have hv : 0 ≤ prodInner innerW v v := prodInner_nonneg innerW hnn v
  by_cases hv0 : prodInner innerW v v = 0
  · have huv0 : prodInner innerW u v = 0 := by
      by_contra hne
      set t : ℝ := -(prodInner innerW u u + 1) / (2 * prodInner innerW u v)
      have hq := prodInner_nonneg innerW hnn (u + t • v)
      rw [prodInner_add_left, prodInner_add_right, prodInner_add_right,
        prodInner_smul_left, prodInner_smul_right, prodInner_smul_right, prodInner_smul_left,
        prodInner_symm innerW hsymm v u, hv0] at hq
      have hcalc : prodInner innerW u u + t * prodInner innerW u v +
          (t * prodInner innerW u v + t * (t * 0)) = -1 := by
        dsimp [t]; field_simp [hne]; ring
      linarith
    rw [huv0]
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  · have hv_pos : 0 < prodInner innerW v v := lt_of_le_of_ne hv (Ne.symm hv0)
    set t : ℝ := -prodInner innerW u v / prodInner innerW v v
    have hq := prodInner_nonneg innerW hnn (u + t • v)
    rw [prodInner_add_left, prodInner_add_right, prodInner_add_right,
      prodInner_smul_left, prodInner_smul_right, prodInner_smul_right, prodInner_smul_left,
      prodInner_symm innerW hsymm v u] at hq
    have hsq : (prodInner innerW u v) ^ 2 ≤ prodInner innerW u u * prodInner innerW v v := by
      have h1 : prodInner innerW u u + t * prodInner innerW u v +
          (t * prodInner innerW u v + t * (t * prodInner innerW v v)) =
          prodInner innerW u u - (prodInner innerW u v) ^ 2 / prodInner innerW v v := by
        dsimp [t]; field_simp [hv_pos.ne']; ring
      have h2 : (prodInner innerW u v) ^ 2 / prodInner innerW v v ≤ prodInner innerW u u := by
        linarith
      exact (div_le_iff₀ hv_pos).1 h2
    rw [← Real.sqrt_mul hu]
    exact le_of_abs_le (abs_le_of_sq_le_sq
      (by rw [Real.sq_sqrt (mul_nonneg hu hv)]; exact hsq) (Real.sqrt_nonneg _))

private lemma gluedL2Norm_add_le {N : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (innerW : W →L[ℝ] W →L[ℝ] ℝ) (hsymm : ∀ x z, innerW x z = innerW z x)
    (hnn : ∀ x, 0 ≤ innerW x x) (u v : Aux N × W) :
    gluedL2Norm innerW (u + v) ≤ gluedL2Norm innerW u + gluedL2Norm innerW v := by
  rw [gluedL2Norm_eq_sqrt_prodInner, gluedL2Norm_eq_sqrt_prodInner, gluedL2Norm_eq_sqrt_prodInner]
  have hu := prodInner_nonneg innerW hnn u
  have hv := prodInner_nonneg innerW hnn v
  have hcs := prodInner_cauchy_schwarz innerW hsymm hnn u v
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  rw [prodInner_add_left, prodInner_add_right, prodInner_add_right,
    prodInner_symm innerW hsymm v u]
  have hsq : (Real.sqrt (prodInner innerW u u) + Real.sqrt (prodInner innerW v v)) ^ 2 =
      prodInner innerW u u + 2 * (Real.sqrt (prodInner innerW u u) * Real.sqrt (prodInner innerW v v)) +
        prodInner innerW v v := by
    nlinarith [Real.sq_sqrt hu, Real.sq_sqrt hv]
  linarith

/-- Pythagoras inequality: if `u - p` is orthogonal to `p`, then `‖p‖ ≤ ‖u‖`. -/
private lemma gluedL2Norm_le_of_ortho {N : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (innerW : W →L[ℝ] W →L[ℝ] ℝ) (hsymm : ∀ x z, innerW x z = innerW z x)
    (hnn : ∀ x, 0 ≤ innerW x x) {u p : Aux N × W}
    (hortho : prodInner innerW (u - p) p = 0) :
    gluedL2Norm innerW p ≤ gluedL2Norm innerW u := by
  rw [gluedL2Norm_eq_sqrt_prodInner, gluedL2Norm_eq_sqrt_prodInner]
  refine Real.sqrt_le_sqrt ?_
  have hdecomp : u = (u - p) + p := by abel
  conv_rhs => rw [hdecomp]
  rw [prodInner_add_left, prodInner_add_right, prodInner_add_right,
    prodInner_symm innerW hsymm p (u - p), hortho]
  linarith [prodInner_nonneg innerW hnn (u - p)]

/-- At `τ = 0`, `F.inner 0` pulled back via `F.entry` coincides with `gL.dL.inner`. -/
private lemma F_inner_zero_entry
    {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    {D : SmoothTripleData T p q r s k δ} {L₁ L₂ L'₂ L'₁ : ℝ}
    {gL : LeftIteratedGluing D L₁ L₂} {gR : RightIteratedGluing D L'₂ L'₁}
    (F : TripleGluingFamily D L₁ L₂ L'₂ L'₁ gL gR)
    (w₁ w₂ : gL.dL.glued.W) :
    F.inner 0 (F.entry w₁) (F.entry w₂) =
      gL.dL.inner ⟨w₁, gL.hl2L.symm ▸ Submodule.mem_top⟩
        ⟨w₂, gL.hl2L.symm ▸ Submodule.mem_top⟩ := by
  letI := F.instW; letI := F.instSW; letI := F.instY; letI := F.instSY
  obtain ⟨ξ₁, hξ₁⟩ := gL.dL.glued.src.isRealization.exists_rep w₁
  obtain ⟨ξ₂, hξ₂⟩ := gL.dL.glued.src.isRealization.exists_rep w₂
  have h1 := F.family.entry_rep w₁ ξ₁ hξ₁
  have h2 := F.family.entry_rep w₂ ξ₂ hξ₂
  have hl2_F := (F.inner_l2 0 (F.entry w₁) (F.entry w₂) ξ₁ ξ₂ h1 h2).2
  have hl2_d := (gL.dL.inner_l2 w₁ w₂ ξ₁ ξ₂ (gL.hl2L.symm ▸ Submodule.mem_top)
    (gL.hl2L.symm ▸ Submodule.mem_top) hξ₁ hξ₂).2
  rw [hl2_F, hl2_d]
  refine setIntegral_congr_fun measurableSet_stripSet fun y _ => ?_
  have hpath : (F.family.stage 0).path = gL.dL.glued.stage.path := F.family.path_zero
  have hmap : (F.family.stage 0).map = gL.dL.glued.stage.map := F.family.map_zero
  have hw1 : F.family.weight 0 = δ := F.family.weight_zero
  -- Transport `stage 0` across `weight 0 = δ`
  have hmet : (F.family.stage 0).includeData.1.raw.floerMetric (y 1)
      (floerPoint (F.family.stage 0).map y) (ξ₁ y) (ξ₂ y) =
      gL.dL.glued.stage.includeData.1.raw.floerMetric (y 1)
        (floerPoint gL.dL.glued.stage.map y) (ξ₁ y) (ξ₂ y) := by
    unfold FloerCylinderInput.floerMetric
    change T.σ.omega (floerPoint (F.family.stage 0).map y) (ξ₁ y)
        (((F.family.stage 0).path.J (y 1)).endo (floerPoint (F.family.stage 0).map y) (ξ₂ y)) =
      T.σ.omega (floerPoint gL.dL.glued.stage.map y) (ξ₁ y)
        ((gL.dL.glued.stage.path.J (y 1)).endo (floerPoint gL.dL.glued.stage.map y) (ξ₂ y))
    rw [hpath, hmap]
  exact hmet


private lemma join_assoc {a b c : ℕ} (x : Aux a) (y : Aux b) (z : Aux c) :
    auxCast (Nat.add_assoc a b c) (fun i => Fin.addCases (fun j => Fin.addCases x y j) z i) =
      tripleAuxJoin a b c (x, y, z) := by
  funext i
  change Fin.addCases (motive := fun _ => ℝ) (fun j => Fin.addCases x y j) z (Fin.cast (Nat.add_assoc a b c).symm i) =
    Fin.addCases (motive := fun _ => ℝ) x (fun j => Fin.addCases y z j) i
  refine Fin.addCases (fun j => ?_) (fun jk => ?_) i
  · have h : Fin.cast (Nat.add_assoc a b c).symm (Fin.castAdd (b+c) j) =
        Fin.castAdd c (Fin.castAdd b j) := Fin.ext rfl
    simp only [h, Fin.addCases_left]
  · refine Fin.addCases (fun j => ?_) (fun k => ?_) jk
    · have h : Fin.cast (Nat.add_assoc a b c).symm (Fin.natAdd a (Fin.castAdd c j)) =
          Fin.castAdd c (Fin.natAdd a j) := Fin.ext rfl
      simp only [h, Fin.addCases_left, Fin.addCases_right]
    · have h : Fin.cast (Nat.add_assoc a b c).symm (Fin.natAdd a (Fin.natAdd b k)) =
          Fin.natAdd (a+b) k := Fin.ext (Nat.add_assoc _ _ _).symm
      simp only [h, Fin.addCases_right]

private lemma left_aux_eq_tripleAuxJoin
    {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    {D : SmoothTripleData T p q r s k δ} {L₁ L₂ : ℝ}
    (gL : LeftIteratedGluing D L₁ L₂)
    (a₁ : Aux D.C₁.n) (a₂ : Aux D.C₂.n) (a₃ : Aux D.C₃.n) :
    gL.auxToStd
      (gL.SL.e.toLinearMap
        (auxCast gL.hmatchL.1.symm
            (gL.S₁₂.e.toLinearMap (auxCast gL.hmatch₁₂.1.symm a₁, auxCast gL.hmatch₁₂.2.1.symm a₂)),
          auxCast gL.hmatchL.2.1.symm a₃)) =
      tripleAuxJoin D.C₁.n D.C₂.n D.C₃.n (a₁, (a₂, a₃)) := by
  have h1 : gL.SL.n₁ = gL.S₁₂.n₁ + gL.S₁₂.n₂ := gL.hmatchL.1
  have h2 : gL.SL.n₂ = D.C₃.n := gL.hmatchL.2.1
  have h3 : gL.S₁₂.n₁ = D.C₁.n := gL.hmatch₁₂.1
  have h4 : gL.S₁₂.n₂ = D.C₂.n := gL.hmatch₁₂.2.1
  rcases gL with ⟨d₁₂, hpre₁₂, hl2₁₂, S₁₂, κ₁₂, hmatch₁₂, hglued₁₂,
    dL, hpreL, hl2L, SL, κL, hmatchL, hgluedL⟩
  rcases S₁₂ with ⟨n₁', n₂', L₁', L₂', L₃', s₁', s₂', s₃', aw₁', aw₂', aw₃', e₁₂, e₁₂_ap,
    Λ', iF', iFs', iFn', iFp', kl', pr', pm', po'⟩
  rcases SL with ⟨n₁₂', n₃', L₁R, L₂R, L₃R, s₁R, s₂R, s₃R, aw₁R, aw₂R, aw₃R, eR, eR_ap,
    ΛR, iFR, iFRs, iFRn, iFRp, klR, prR, pmR, poR⟩
  dsimp only at h1 h2 h3 h4
  subst h3
  subst h4
  subst h1
  subst h2

  change auxCast (Nat.add_assoc _ _ _) (eR.toLinearMap (e₁₂.toLinearMap (a₁, a₂), a₃)) = _
  rw [← join_assoc]
  congr 1
  funext i
  rw [eR_ap]
  refine Fin.addCases (fun j => ?_) (fun k => ?_) i
  · simp only [Fin.addCases_left]
    exact e₁₂_ap a₁ a₂ j
  · simp only [Fin.addCases_right]

private def leftIteratedCastPair
    {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    {D : SmoothTripleData T p q r s k δ} {L₁ L₂ : ℝ}
    (gL : LeftIteratedGluing D L₁ L₂) (x : D.K) :
    stabilizedKernel D.m₁.op gL.S₁₂.L₁ × stabilizedKernel D.m₂.op gL.S₁₂.L₂ :=
  (stabilizedKernelCast D.m₁.op D.C₁.L gL.S₁₂.L₁ gL.hmatch₁₂.1.symm gL.hmatch₁₂.2.2.1.symm x.1,
   stabilizedKernelCast D.m₂.op D.C₂.L gL.S₁₂.L₂ gL.hmatch₁₂.2.1.symm gL.hmatch₁₂.2.2.2.1.symm x.2.1)

private def leftIteratedStep1Proj
    {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    {D : SmoothTripleData T p q r s k δ} {L₁ L₂ : ℝ}
    (gL : LeftIteratedGluing D L₁ L₂) (x : D.K) :
    stabilizedKernel gL.d₁₂.glued.op gL.S₁₂.L₃ :=
  gL.κ₁₂ (leftIteratedCastPair gL x)

private def leftIteratedStep1Preglue
    {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    {D : SmoothTripleData T p q r s k δ} {L₁ L₂ : ℝ}
    (gL : LeftIteratedGluing D L₁ L₂) (x : D.K) :
    Aux (gL.S₁₂.n₁ + gL.S₁₂.n₂) × gL.d₁₂.glued.W :=
  gL.d₁₂.preglueKernel gL.S₁₂.e gL.S₁₂.L₁ gL.S₁₂.L₂ (leftIteratedCastPair gL x)

private def leftIteratedRawPreglue
    {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    {D : SmoothTripleData T p q r s k δ} {L₁ L₂ L'₂ L'₁ : ℝ}
    {gL : LeftIteratedGluing D L₁ L₂} {gR : RightIteratedGluing D L'₂ L'₁}
    (F : TripleGluingFamily D L₁ L₂ L'₂ L'₁ gL gR) (x : D.K) :
    Aux D.n × F.W :=
  let z12 := leftIteratedStep1Proj gL x
  let e3x3 := stabilizedKernelCast D.m₃.op D.C₃.L gL.SL.L₂ gL.hmatchL.2.1.symm gL.hmatchL.2.2.2.1.symm x.2.2
  let e12z := stabilizedKernelCast gL.d₁₂.glued.op gL.S₁₂.L₃ gL.SL.L₁
    gL.hmatchL.1.symm gL.hmatchL.2.2.1.symm z12
  let uL := gL.dL.preglueKernel gL.SL.e gL.SL.L₁ gL.SL.L₂ (e12z, e3x3)
  (gL.auxToStd uL.1, F.entry uL.2)

private def leftDoublePreglue
    {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    {D : SmoothTripleData T p q r s k δ} {L₁ L₂ L'₂ L'₁ : ℝ}
    {gL : LeftIteratedGluing D L₁ L₂} {gR : RightIteratedGluing D L'₂ L'₁}
    (F : TripleGluingFamily D L₁ L₂ L'₂ L'₁ gL gR) (x : D.K) :
    Aux D.n × F.W :=
  let u12 := leftIteratedStep1Preglue gL x
  let aL := gL.SL.e.toLinearMap (auxCast gL.hmatchL.1.symm u12.1, auxCast gL.hmatchL.2.1.symm x.2.2.1.1)
  let wL := gL.dL.preglue (u12.2, x.2.2.1.2)
  (gL.auxToStd aL, F.entry wL)

private lemma leftDoublePreglue_eq
    {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    {D : SmoothTripleData T p q r s k δ} {L₁ L₂ L'₂ L'₁ : ℝ}
    {gL : LeftIteratedGluing D L₁ L₂} {gR : RightIteratedGluing D L'₂ L'₁}
    (F : TripleGluingFamily D L₁ L₂ L'₂ L'₁ gL gR) (x : D.K) :
    leftDoublePreglue F x = ((F.G 0 x).1,
      F.entry (gL.dL.preglue (gL.d₁₂.preglue (x.1.1.2, x.2.1.1.2), x.2.2.1.2))) := by
  rw [F.G_aux]
  exact Prod.ext (left_aux_eq_tripleAuxJoin gL x.1.1.1 x.2.1.1.1 x.2.2.1.1) rfl

private lemma leftIterated_ortho
    {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    {D : SmoothTripleData T p q r s k δ} {L₁ L₂ L'₂ L'₁ : ℝ}
    {gL : LeftIteratedGluing D L₁ L₂} {gR : RightIteratedGluing D L'₂ L'₁}
    (F : TripleGluingFamily D L₁ L₂ L'₂ L'₁ gL gR) (x : D.K) :
    letI := F.instW; letI := F.instSW; letI := F.instY; letI := F.instSY
    ∀ wK : stabilizedKernel (F.path 0).val (F.M 0).toLinearMap,
    prodInner (F.inner 0) (leftIteratedRawPreglue F x - (F.leftIteratedEquiv x).1) wK.1 = 0 := by
  letI := F.instW; letI := F.instSW; letI := F.instY; letI := F.instSY
  intro wK
  set pL : stabilizedKernel (F.path 0).val (F.M 0).toLinearMap := F.leftIteratedEquiv x
  -- Pull back `wK` to `stabilizedKernel gL.dL.glued.op gL.SL.L₃`
  let conjEquiv : stabilizedKernel gL.dL.glued.op gL.SL.L₃ ≃ₗ[ℝ]
      stabilizedKernel (F.path 0).val (F.M 0).toLinearMap :=
    (stabilizedKernelConj gL.dL.glued.op F.entry F.exit gL.SL.L₃ (F.M 0).toLinearMap
      gL.auxToStd (fun a => (F.M_zero a).symm)).trans
      (stabilizedKernelEq (congrArg Subtype.val F.path.source).symm)
  let wL : stabilizedKernel gL.dL.glued.op gL.SL.L₃ := conjEquiv.symm wK
  have hwK_eq : wK.1 = (gL.auxToStd wL.1.1, F.entry wL.1.2) := by
    have h := congrArg Subtype.val (conjEquiv.apply_symm_apply wK)
    exact h.symm
  -- Express `pL.1` via `gL.hgluedL`
  let z12 := leftIteratedStep1Proj gL x
  let e3x3 := stabilizedKernelCast D.m₃.op D.C₃.L gL.SL.L₂ gL.hmatchL.2.1.symm gL.hmatchL.2.2.2.1.symm x.2.2
  let e12z := stabilizedKernelCast gL.d₁₂.glued.op gL.S₁₂.L₃ gL.SL.L₁
    gL.hmatchL.1.symm gL.hmatchL.2.2.1.symm z12
  let uL := gL.dL.preglueKernel gL.SL.e gL.SL.L₁ gL.SL.L₂ (e12z, e3x3)
  have hpL_eq : pL.1 = (gL.auxToStd (gL.SL.proj uL).1, F.entry (gL.SL.proj uL).2) := by
    have hκ : (gL.κL (e12z, e3x3) : Aux (gL.SL.n₁ + gL.SL.n₂) × gL.dL.glued.W) = gL.SL.proj uL :=
      gL.hgluedL (e12z, e3x3)
    change (gL.auxToStd (gL.κL (e12z, e3x3)).1.1, F.entry (gL.κL (e12z, e3x3)).1.2) = _
    rw [hκ]
  have hortho_L : prodInner (F.inner 0) (leftIteratedRawPreglue F x - pL.1) wK.1 = 0 := by
    have hdiff : leftIteratedRawPreglue F x - pL.1 =
        (gL.auxToStd (uL.1 - (gL.SL.proj uL).1), F.entry (uL.2 - (gL.SL.proj uL).2)) := by
      rw [hpL_eq]
      exact Prod.ext (map_sub gL.auxToStd _ _).symm (map_sub F.entry _ _).symm
    rw [hdiff, hwK_eq]
    unfold prodInner
    have haux : (FloerGluingAssoc.stdAuxInnerProduct D.n).inner
        (gL.auxToStd (uL.1 - (gL.SL.proj uL).1)) (gL.auxToStd wL.1.1) =
        gL.SL.innerF (uL.1 - (gL.SL.proj uL).1) wL.1.1 := by
      have hstd : (FloerGluingAssoc.stdAuxInnerProduct D.n).inner
          (gL.auxToStd (uL.1 - (gL.SL.proj uL).1)) (gL.auxToStd wL.1.1) =
          ∑ i : Fin (gL.SL.n₁ + gL.SL.n₂), (uL.1 - (gL.SL.proj uL).1) i * wL.1.1 i :=
        stdAux_auxCast gL.dimEq _ _
      rw [hstd]
      have hdimL : gL.SL.n₁ + gL.SL.n₂ = (gL.S₁₂.n₁ + gL.S₁₂.n₂) + D.C₃.n := by
        rw [gL.hmatchL.1, gL.hmatchL.2.1]
      exact (innerF_eq_std hdimL gL.SL.innerF gL.hmatchL.2.2.2.2 _ _).symm
    rw [haux, F_inner_zero_entry F]
    have hpo := gL.SL.proj_ortho (e12z, e3x3) wL
    exact hpo
  exact hortho_L

private lemma leftDoublePreglue_sub_rawPreglue_le
    {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    {D : SmoothTripleData T p q r s k δ} {L₁ L₂ L'₂ L'₁ : ℝ}
    {gL : LeftIteratedGluing D L₁ L₂} {gR : RightIteratedGluing D L'₂ L'₁}
    (F : TripleGluingFamily D L₁ L₂ L'₂ L'₁ gL gR)
    (x : D.K) :
    letI := F.instW; letI := F.instSW; letI := F.instY; letI := F.instSY
    gluedL2Norm (F.inner 0) (leftDoublePreglue F x - leftIteratedRawPreglue F x) ≤
      let r := leftIteratedStep1Preglue gL x - (leftIteratedStep1Proj gL x).1
      Real.sqrt ((∑ i, (r.1 i) ^ 2) + gL.d₁₂.inner ⟨r.2, gL.hl2₁₂.symm ▸ Submodule.mem_top⟩
        ⟨r.2, gL.hl2₁₂.symm ▸ Submodule.mem_top⟩) := by
  letI := F.instW; letI := F.instSW; letI := F.instY; letI := F.instSY
  set z12 := leftIteratedStep1Proj gL x
  set u12 := leftIteratedStep1Preglue gL x
  set da : Aux (gL.S₁₂.n₁ + gL.S₁₂.n₂) := u12.1 - z12.1.1
  set dw : gL.d₁₂.glued.W := u12.2 - z12.1.2
  dsimp only
  rw [gluedL2Norm_eq_sqrt_prodInner]
  refine Real.sqrt_le_sqrt ?_
  -- Express the difference in `Aux D.n × F.W`
  have hfst : (leftDoublePreglue F x - leftIteratedRawPreglue F x).1 =
      gL.auxToStd (gL.SL.e.toLinearMap (auxCast gL.hmatchL.1.symm da, 0)) := by
    change gL.auxToStd (gL.SL.e.toLinearMap
        (auxCast gL.hmatchL.1.symm u12.1, auxCast gL.hmatchL.2.1.symm x.2.2.1.1)) -
      gL.auxToStd (gL.SL.e.toLinearMap
        (auxCast gL.hmatchL.1.symm z12.1.1, auxCast gL.hmatchL.2.1.symm x.2.2.1.1)) = _
    rw [← map_sub, ← map_sub]
    congr 1
    rw [Prod.mk_sub_mk, sub_self, ← map_sub]
  have hsnd : (leftDoublePreglue F x - leftIteratedRawPreglue F x).2 =
      F.entry (gL.dL.preglue (dw, 0)) := by
    change F.entry (gL.dL.preglue (u12.2, x.2.2.1.2)) -
      F.entry (gL.dL.preglue (z12.1.2, x.2.2.1.2)) = _
    rw [← map_sub, ← map_sub]
    congr 1
    rw [Prod.mk_sub_mk, sub_self]
  rw [prodInner_self_eq, hfst, hsnd]
  -- 1. Auxiliary part: exact equality
  have haux : (∑ i : Fin D.n,
      (gL.auxToStd (gL.SL.e.toLinearMap (auxCast gL.hmatchL.1.symm da, 0)) i) ^ 2) =
      (FloerGluingAssoc.stdAuxInnerProduct (gL.S₁₂.n₁ + gL.S₁₂.n₂)).inner da da := by
    have h1 : (∑ i : Fin D.n,
        (gL.auxToStd (gL.SL.e.toLinearMap (auxCast gL.hmatchL.1.symm da, 0)) i) ^ 2) =
        ∑ i : Fin (gL.SL.n₁ + gL.SL.n₂),
          gL.SL.e.toLinearMap (auxCast gL.hmatchL.1.symm da, 0) i *
            gL.SL.e.toLinearMap (auxCast gL.hmatchL.1.symm da, 0) i := by
      simp_rw [sq]
      exact stdAux_auxCast gL.dimEq _ _
    rw [h1]
    have h2 : ∀ i, gL.SL.e.toLinearMap (auxCast gL.hmatchL.1.symm da, 0) i =
        Fin.addCases (auxCast gL.hmatchL.1.symm da) (0 : Aux gL.SL.n₂) i :=
      gL.SL.e_apply _ _
    simp_rw [h2]
    rw [stdAux_addCases]
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
    exact stdAux_auxCast gL.hmatchL.1.symm da da
  -- 2. Section part: `≤ gL.d₁₂.inner dw dw` via cutoff `|floerCut(s)| ≤ 1` and shift invariance
  have hsec : F.inner 0 (F.entry (gL.dL.preglue (dw, 0))) (F.entry (gL.dL.preglue (dw, 0))) ≤
      gL.d₁₂.inner ⟨dw, gL.hl2₁₂.symm ▸ Submodule.mem_top⟩
        ⟨dw, gL.hl2₁₂.symm ▸ Submodule.mem_top⟩ := by
    rw [F_inner_zero_entry F]
    obtain ⟨ζ, hζ⟩ := gL.d₁₂.glued.src.isRealization.exists_rep dw
    have h0 : D.m₃.src.rel 0 0 := by
      obtain ⟨ξ₀, hξ₀⟩ := D.m₃.src.isRealization.exists_rep 0
      simpa only [zero_smul] using D.m₃.src.isRealization.rel_smul 0 0 ξ₀ hξ₀
    obtain ⟨ξL, hξL, hξL_ae⟩ := gL.dL.preglue_rep dw 0 ζ 0 hζ h0
    have hl2_L := gL.dL.inner_l2 _ _ ξL ξL (gL.hl2L.symm ▸ Submodule.mem_top)
      (gL.hl2L.symm ▸ Submodule.mem_top) hξL hξL
    have hl2_12 := gL.d₁₂.inner_l2 dw dw ζ ζ (gL.hl2₁₂.symm ▸ Submodule.mem_top)
      (gL.hl2₁₂.symm ▸ Submodule.mem_top) hζ hζ
    rw [hl2_L.2, hl2_12.2]
    set v : PlaneCoord := !₂[0, -L₂]
    have hv_eq : gL.dL.shift = v := gL.hpreL.1
    let f12 : PlaneCoord → ℝ := fun z =>
      gL.d₁₂.glued.stage.includeData.1.raw.floerMetric (z 1)
        (floerPoint gL.d₁₂.glued.stage.map z) (ζ z) (ζ z)
    have hshift := integrableOn_comp_add_strip (f := f12) v (by simp [v]) hl2_12.1
    have hint_shift : IntegrableOn (fun y => f12 (y + v)) stripSet volume := hshift.1
    have hchg : ∫ y in stripSet, f12 (y + v) = ∫ z in stripSet, f12 z := hshift.2
    change ∫ y in stripSet, _ ≤ ∫ z in stripSet, f12 z
    rw [← hchg]
    have hl2_L_int : IntegrableOn (fun y : PlaneCoord =>
        gL.dL.glued.stage.includeData.1.raw.floerMetric (y 1)
          (floerPoint gL.dL.glued.stage.map y) (ξL y) (ξL y)) stripSet volume := hl2_L.1
    refine integral_mono_ae hl2_L_int hint_shift ?_
    filter_upwards [ae_restrict_of_ae hξL_ae] with y hy
    rw [hy, hv_eq]
    simp only [Pi.zero_apply, smul_zero, add_zero]
    by_cases hy1 : 1 ≤ y 1
    · have hc_nonneg : 0 ≤ floerCut (y 1) := Real.smoothTransition.nonneg _
      have hc_le_one : floerCut (y 1) ≤ 1 := Real.smoothTransition.le_one _
      have hsq_le : (floerCut (y 1)) ^ 2 ≤ 1 := by nlinarith
      have hy0 : (y + v) 0 = y 0 := by simp [v]
      have hy1' : (y + v) 1 = y 1 - L₂ := by simp [v, sub_eq_add_neg]
      have hJ : gL.dL.glued.stage.path.J (y 1) = gL.d₁₂.glued.stage.path.J ((y + v) 1) := by
        rw [hy1']
        exact (gL.hpreL.2.2.2.1 (y 1) (by linarith)).2
      have hpt : floerPoint gL.dL.glued.stage.map y = floerPoint gL.d₁₂.glued.stage.map (y + v) := by
        change gL.dL.glued.stage.map.u ((y 0 : FloerTime), y 1) =
          gL.d₁₂.glued.stage.map.u (((y + v) 0 : FloerTime), (y + v) 1)
        rw [hy0, hy1']
        exact gL.hpreL.2.2.2.2.2.1 (y 0 : FloerTime) (y 1) hy1
      rw [floerMetric_smul_left', floerMetric_smul_right']
      have hmet_eq : gL.dL.glued.stage.includeData.1.raw.floerMetric (y 1)
          (floerPoint gL.dL.glued.stage.map y) (ζ (y + v)) (ζ (y + v)) = f12 (y + v) := by
        unfold f12 FloerCylinderInput.floerMetric
        change T.σ.omega (floerPoint gL.dL.glued.stage.map y) (ζ (y + v))
            ((gL.dL.glued.stage.path.J (y 1)).endo (floerPoint gL.dL.glued.stage.map y) (ζ (y + v))) =
          T.σ.omega (floerPoint gL.d₁₂.glued.stage.map (y + v)) (ζ (y + v))
            ((gL.d₁₂.glued.stage.path.J ((y + v) 1)).endo
              (floerPoint gL.d₁₂.glued.stage.map (y + v)) (ζ (y + v)))
        rw [hJ, hpt]
      rw [hmet_eq]
      have hf12_nn : 0 ≤ f12 (y + v) := floerMetric_nonneg' _ _ _ _
      nlinarith
    · have hc0 : floerCut (y 1) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith)
      rw [hc0, zero_smul]
      simp only [FloerCylinderInput.floerMetric, map_zero, LinearMap.zero_apply]
      exact floerMetric_nonneg' _ _ _ _
  rw [haux]
  refine add_le_add ?_ hsec
  change (∑ i, da i * da i) ≤ ∑ i, da i ^ 2
  simp only [sq, le_refl]

end Residuals

section Uniformity

private lemma floerCut_eq_zero_of_le_one {x : ℝ} (hx : x ≤ 1) : floerCut x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private lemma floerCut_eq_one_of_two_le {x : ℝ} (hx : 2 ≤ x) : floerCut x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- `tripleL2Norm D x` vanishes only at `x = 0`. -/
private lemma tripleL2Norm_pos_of_ne_zero
    {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    (D : SmoothTripleData T p q r s k δ) {x : D.K} (hx : x ≠ 0) :
    0 < tripleL2Norm D x := by
  unfold tripleL2Norm
  refine Real.sqrt_pos.mpr ?_
  have hnn1 : 0 ≤ stabilizedL2NormSq D.m₁ D.C₁.n x.1.1 :=
    add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (l2Inner_nonneg D.m₁ ⟨x.1.1.2, Submodule.mem_top⟩)
  have hnn2 : 0 ≤ stabilizedL2NormSq D.m₂ D.C₂.n x.2.1.1 :=
    add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (l2Inner_nonneg D.m₂ ⟨x.2.1.1.2, Submodule.mem_top⟩)
  have hnn3 : 0 ≤ stabilizedL2NormSq D.m₃ D.C₃.n x.2.2.1 :=
    add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (l2Inner_nonneg D.m₃ ⟨x.2.2.1.2, Submodule.mem_top⟩)
  have hpos_single : ∀ {p' q' : FloerEnd T} (m : FloerModelledDatum T p' q' k δ)
      (C : FloerCompactStabilization m) (v : stabilizedKernel m.op C.L),
      v ≠ 0 → 0 < stabilizedL2NormSq m C.n v.1 := by
    intro p' q' m C v hv
    have h1 : 0 ≤ ∑ i : Fin C.n, (v.1.1 i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h2 : 0 ≤ l2Inner m ⟨v.1.2, Submodule.mem_top⟩ ⟨v.1.2, Submodule.mem_top⟩ :=
      l2Inner_nonneg m _
    change 0 < (∑ i : Fin C.n, (v.1.1 i) ^ 2) +
      l2Inner m ⟨v.1.2, Submodule.mem_top⟩ ⟨v.1.2, Submodule.mem_top⟩
    by_contra hle
    have hsum0 : (∑ i : Fin C.n, (v.1.1 i) ^ 2) = 0 := by linarith
    have hl20 : l2Inner m ⟨v.1.2, Submodule.mem_top⟩ ⟨v.1.2, Submodule.mem_top⟩ = 0 := by linarith
    have hv1 : v.1.1 = 0 := by
      funext i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsum0 i (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp hi
    have hv2 : v.1.2 = 0 := congrArg Subtype.val ((l2Inner_pos m ⟨v.1.2, Submodule.mem_top⟩).mp hl20)
    exact hv (Subtype.ext (Prod.ext hv1 hv2))
  by_cases h1 : x.1 ≠ 0
  · linarith [hpos_single D.m₁ D.C₁ x.1 h1]
  · push_neg at h1
    by_cases h2 : x.2.1 ≠ 0
    · linarith [hpos_single D.m₂ D.C₂ x.2.1 h2]
    · push_neg at h2
      have h3 : x.2.2 ≠ 0 := by
        intro h3'
        exact hx (Prod.ext h1 (Prod.ext h2 h3'))
      linarith [hpos_single D.m₃ D.C₃ x.2.2 h3]

section PureFinDim

attribute [-instance]
  FloerModelledDatum.instW FloerModelledDatum.instSW
  FloerModelledDatum.instY FloerModelledDatum.instSY
  FloerModelledDatum.completeW FloerModelledDatum.completeY
  FloerTarget.group FloerTarget.space FloerTarget.topB
  FloerTarget.top FloerTarget.hausdorff FloerTarget.compact FloerTarget.charts

private lemma exists_quad_lower_bound_pure {K : Type}
    [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    (B : K →ₗ[ℝ] K →ₗ[ℝ] ℝ)
    (hpos : ∀ x : K, x ≠ 0 → 0 < Real.sqrt (B x x)) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : K, c * ‖x‖ ≤ Real.sqrt (B x x) := by
  haveI : ProperSpace K := FiniteDimensional.proper ℝ K
  have hcont : Continuous (fun x : K => Real.sqrt (B x x)) := by
    refine Real.continuous_sqrt.comp ?_
    let b := Module.finBasis ℝ K
    have hform : (fun x : K => B x x) = fun x =>
        ∑ i, ∑ j, ((b.repr x i) * (b.repr x j)) * B (b i) (b j) := by
      ext x
      conv_lhs => rw [← b.sum_repr x]
      rw [map_sum B, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [_root_.map_smul B, LinearMap.smul_apply, _root_.map_smul, smul_eq_mul, smul_eq_mul]
      ring
    rw [hform]
    refine continuous_finset_sum Finset.univ fun i _ =>
      continuous_finset_sum Finset.univ fun j _ => ?_
    exact ((((Finsupp.lapply i).comp b.repr.toLinearMap).continuous_of_finiteDimensional).mul
      (((Finsupp.lapply j).comp b.repr.toLinearMap).continuous_of_finiteDimensional)).mul continuous_const
  by_cases hS : (Metric.sphere (0 : K) 1).Nonempty
  · obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_sphere (0 : K) 1).exists_isMinOn hS hcont.continuousOn
    have hx₀_ne : x₀ ≠ 0 := by
      intro h0
      rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hx₀
      norm_num at hx₀
    have hc_pos : 0 < Real.sqrt (B x₀ x₀) := hpos x₀ hx₀_ne
    refine ⟨Real.sqrt (B x₀ x₀), hc_pos, fun x => ?_⟩
    by_cases hx : x = 0
    · subst hx
      simp [Real.sqrt_nonneg]
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
      set u : K := (‖x‖⁻¹) • x
      have hu : u ∈ Metric.sphere (0 : K) 1 := by
        dsimp only [u]
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hnx,
          inv_mul_cancel₀ hnx.ne']
      have hle : Real.sqrt (B x₀ x₀) ≤ Real.sqrt (B u u) := hmin hu
      have hscale : Real.sqrt (B u u) = ‖x‖⁻¹ * Real.sqrt (B x x) := by
        have hBu : B u u = (‖x‖⁻¹) ^ 2 * B x x := by
          dsimp only [u]
          rw [_root_.map_smul B, LinearMap.smul_apply, _root_.map_smul, smul_eq_mul, smul_eq_mul]
          ring
        rw [hBu, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hnx.le)]
      rw [hscale] at hle
      exact (le_inv_mul_iff₀ hnx).mp hle |> fun h => by rwa [mul_comm]
  · refine ⟨1, zero_lt_one, fun x => ?_⟩
    by_cases hx : x = 0
    · subst hx
      simp [Real.sqrt_nonneg]
    · exfalso
      have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
      exact hS ⟨(‖x‖⁻¹) • x, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hnx,
          inv_mul_cancel₀ hnx.ne']⟩

private lemma exists_basis_coord_bound_pure {K : Type}
    [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] :
    ∃ (rdim : ℕ) (b : Basis (Fin rdim) ℝ K) (Ccoord : Fin rdim → ℝ),
      (∀ j : Fin rdim, 0 < Ccoord j) ∧
      ∀ (j : Fin rdim) (x : K), |b.repr x j| ≤ Ccoord j * ‖x‖ := by
  let rdim := Module.finrank ℝ K
  let b : Basis (Fin rdim) ℝ K := Module.finBasis ℝ K
  have hcoord_bd : ∀ j : Fin rdim, ∃ Cj : ℝ, 0 < Cj ∧ ∀ x : K, |b.repr x j| ≤ Cj * ‖x‖ := by
    intro j
    let L0 : K →ₗ[ℝ] ℝ := (Finsupp.lapply j).comp b.repr.toLinearMap
    let L : K →L[ℝ] ℝ := ⟨L0, L0.continuous_of_finiteDimensional⟩
    refine ⟨‖L‖ + 1, by positivity, fun x => ?_⟩
    have h1 := L.le_opNorm x
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (by nlinarith [norm_nonneg x])
  choose Ccoord hCcoord_pos hCcoord using hcoord_bd
  exact ⟨rdim, b, Ccoord, hCcoord_pos, hCcoord⟩

end PureFinDim

/-- Continuity of `tripleL2Norm D` on the finite-dimensional space `D.K`. -/
private lemma exists_tripleL2Norm_lower_bound
    {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    (D : SmoothTripleData T p q r s k δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : D.K, c * ‖x‖ ≤ tripleL2Norm D x := by
  haveI : FiniteDimensional ℝ (stabilizedKernel D.m₁.op D.C₁.L) :=
    stabilized_finite D.m₁.op D.C₁.L D.m₁.fredholm
  haveI : FiniteDimensional ℝ (stabilizedKernel D.m₂.op D.C₂.L) :=
    stabilized_finite D.m₂.op D.C₂.L D.m₂.fredholm
  haveI : FiniteDimensional ℝ (stabilizedKernel D.m₃.op D.C₃.L) :=
    stabilized_finite D.m₃.op D.C₃.L D.m₃.fredholm
  haveI : FiniteDimensional ℝ D.K := inferInstance
  -- Build the symmetric positive-definite bilinear form `B` with `B x x = (tripleL2Norm D x)^2`
  let B : D.K →ₗ[ℝ] D.K →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ
      (fun x y =>
        ((FloerGluingAssoc.stdAuxInnerProduct D.C₁.n).inner x.1.1.1 y.1.1.1 +
          l2Inner D.m₁ ⟨x.1.1.2, Submodule.mem_top⟩ ⟨y.1.1.2, Submodule.mem_top⟩) +
        ((FloerGluingAssoc.stdAuxInnerProduct D.C₂.n).inner x.2.1.1.1 y.2.1.1.1 +
          l2Inner D.m₂ ⟨x.2.1.1.2, Submodule.mem_top⟩ ⟨y.2.1.1.2, Submodule.mem_top⟩) +
        ((FloerGluingAssoc.stdAuxInnerProduct D.C₃.n).inner x.2.2.1.1 y.2.2.1.1 +
          l2Inner D.m₃ ⟨x.2.2.1.2, Submodule.mem_top⟩ ⟨y.2.2.1.2, Submodule.mem_top⟩))
      (fun x₁ x₂ y => by
        dsimp only
        have h1 : (⟨(x₁ + x₂).1.1.2, Submodule.mem_top⟩ : (⊤ : Submodule ℝ D.m₁.W)) =
            ⟨x₁.1.1.2, Submodule.mem_top⟩ + ⟨x₂.1.1.2, Submodule.mem_top⟩ := rfl
        have h2 : (⟨(x₁ + x₂).2.1.1.2, Submodule.mem_top⟩ : (⊤ : Submodule ℝ D.m₂.W)) =
            ⟨x₁.2.1.1.2, Submodule.mem_top⟩ + ⟨x₂.2.1.1.2, Submodule.mem_top⟩ := rfl
        have h3 : (⟨(x₁ + x₂).2.2.1.2, Submodule.mem_top⟩ : (⊤ : Submodule ℝ D.m₃.W)) =
            ⟨x₁.2.2.1.2, Submodule.mem_top⟩ + ⟨x₂.2.2.1.2, Submodule.mem_top⟩ := rfl
        have ha1 : (x₁ + x₂).1.1.1 = x₁.1.1.1 + x₂.1.1.1 := rfl
        have ha2 : (x₁ + x₂).2.1.1.1 = x₁.2.1.1.1 + x₂.2.1.1.1 := rfl
        have ha3 : (x₁ + x₂).2.2.1.1 = x₁.2.2.1.1 + x₂.2.2.1.1 := rfl
        rw [h1, h2, h3, ha1, ha2, ha3]
        simp only [map_add, LinearMap.add_apply]
        ring)
      (fun r x y => by
        dsimp only
        have h1 : (⟨(r • x).1.1.2, Submodule.mem_top⟩ : (⊤ : Submodule ℝ D.m₁.W)) =
            r • ⟨x.1.1.2, Submodule.mem_top⟩ := rfl
        have h2 : (⟨(r • x).2.1.1.2, Submodule.mem_top⟩ : (⊤ : Submodule ℝ D.m₂.W)) =
            r • ⟨x.2.1.1.2, Submodule.mem_top⟩ := rfl
        have h3 : (⟨(r • x).2.2.1.2, Submodule.mem_top⟩ : (⊤ : Submodule ℝ D.m₃.W)) =
            r • ⟨x.2.2.1.2, Submodule.mem_top⟩ := rfl
        have ha1 : (r • x).1.1.1 = r • x.1.1.1 := rfl
        have ha2 : (r • x).2.1.1.1 = r • x.2.1.1.1 := rfl
        have ha3 : (r • x).2.2.1.1 = r • x.2.2.1.1 := rfl
        rw [h1, h2, h3, ha1, ha2, ha3]
        simp only [_root_.map_smul, LinearMap.smul_apply, smul_eq_mul]
        ring)
      (fun x y₁ y₂ => by
        dsimp only
        have h1 : (⟨(y₁ + y₂).1.1.2, Submodule.mem_top⟩ : (⊤ : Submodule ℝ D.m₁.W)) =
            ⟨y₁.1.1.2, Submodule.mem_top⟩ + ⟨y₂.1.1.2, Submodule.mem_top⟩ := rfl
        have h2 : (⟨(y₁ + y₂).2.1.1.2, Submodule.mem_top⟩ : (⊤ : Submodule ℝ D.m₂.W)) =
            ⟨y₁.2.1.1.2, Submodule.mem_top⟩ + ⟨y₂.2.1.1.2, Submodule.mem_top⟩ := rfl
        have h3 : (⟨(y₁ + y₂).2.2.1.2, Submodule.mem_top⟩ : (⊤ : Submodule ℝ D.m₃.W)) =
            ⟨y₁.2.2.1.2, Submodule.mem_top⟩ + ⟨y₂.2.2.1.2, Submodule.mem_top⟩ := rfl
        have ha1 : (y₁ + y₂).1.1.1 = y₁.1.1.1 + y₂.1.1.1 := rfl
        have ha2 : (y₁ + y₂).2.1.1.1 = y₁.2.1.1.1 + y₂.2.1.1.1 := rfl
        have ha3 : (y₁ + y₂).2.2.1.1 = y₁.2.2.1.1 + y₂.2.2.1.1 := rfl
        rw [h1, h2, h3, ha1, ha2, ha3]
        simp only [map_add]
        ring)
      (fun r x y => by
        dsimp only
        have h1 : (⟨(r • y).1.1.2, Submodule.mem_top⟩ : (⊤ : Submodule ℝ D.m₁.W)) =
            r • ⟨y.1.1.2, Submodule.mem_top⟩ := rfl
        have h2 : (⟨(r • y).2.1.1.2, Submodule.mem_top⟩ : (⊤ : Submodule ℝ D.m₂.W)) =
            r • ⟨y.2.1.1.2, Submodule.mem_top⟩ := rfl
        have h3 : (⟨(r • y).2.2.1.2, Submodule.mem_top⟩ : (⊤ : Submodule ℝ D.m₃.W)) =
            r • ⟨y.2.2.1.2, Submodule.mem_top⟩ := rfl
        have ha1 : (r • y).1.1.1 = r • y.1.1.1 := rfl
        have ha2 : (r • y).2.1.1.1 = r • y.2.1.1.1 := rfl
        have ha3 : (r • y).2.2.1.1 = r • y.2.2.1.1 := rfl
        rw [h1, h2, h3, ha1, ha2, ha3]
        simp only [_root_.map_smul, smul_eq_mul]
        ring)
  have hB_diag : ∀ x : D.K, tripleL2Norm D x = Real.sqrt (B x x) := by
    intro x
    unfold tripleL2Norm stabilizedL2NormSq
    congr 1
    change ((∑ i : Fin D.C₁.n, (x.1.1.1 i) ^ 2) + l2InnerVal D.m₁ x.1.1.2 x.1.1.2) +
        ((∑ i : Fin D.C₂.n, (x.2.1.1.1 i) ^ 2) + l2InnerVal D.m₂ x.2.1.1.2 x.2.1.1.2) +
        ((∑ i : Fin D.C₃.n, (x.2.2.1.1 i) ^ 2) + l2InnerVal D.m₃ x.2.2.1.2 x.2.2.1.2) = _
    simp only [B, LinearMap.mk₂_apply, FloerGluingAssoc.stdAuxInnerProduct,
      LinearMap.coe_mk, AddHom.coe_mk, sq]
    rfl
  obtain ⟨c, hc_pos, hc⟩ := exists_quad_lower_bound_pure B fun x hx => by
    rw [← hB_diag x]; exact tripleL2Norm_pos_of_ne_zero D hx
  exact ⟨c, hc_pos, fun x => by rw [hB_diag x]; exact hc x⟩

/-- Tail of an integrable nonneg function on `stripSet` tends to `0` as `M → ∞`. -/
private lemma strip_tail_neg_tendsto_zero {f : PlaneCoord → ℝ}
    (hf_int : IntegrableOn f stripSet volume) (hf_nn : ∀ y, 0 ≤ f y)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∫ y in stripSet ∩ {y : PlaneCoord | y 1 ≤ -M}, f y ≤ ε := by
  have hmeas : ∀ n : ℕ, MeasurableSet (stripSet ∩ {y : PlaneCoord | y 1 ≤ -(n : ℝ)}) := fun n =>
    measurableSet_stripSet.inter
      (measurableSet_le (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable measurable_const)
  have htend : Tendsto (fun n : ℕ => ∫ y in stripSet,
      (stripSet ∩ {y : PlaneCoord | y 1 ≤ -(n : ℝ)}).indicator f y) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _y in stripSet, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence f ?_ hf_int ?_ ?_
    · intro n
      exact hf_int.aestronglyMeasurable.indicator (hmeas n)
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_stripSet] with y _
      by_cases hy : y ∈ stripSet ∩ {y : PlaneCoord | y 1 ≤ -(n : ℝ)}
      · rw [Set.indicator_of_mem hy, Real.norm_eq_abs, abs_of_nonneg (hf_nn y)]
      · rw [Set.indicator_of_not_mem hy, norm_zero]
        exact hf_nn y
    · filter_upwards [ae_restrict_mem measurableSet_stripSet] with y _
      obtain ⟨N, hN⟩ := exists_nat_gt (-y 1)
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
      have hnot : y ∉ stripSet ∩ {y : PlaneCoord | y 1 ≤ -(n : ℝ)} := by
        intro hy
        have h1 : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        have hy2 : y 1 ≤ -(n : ℝ) := hy.2
        linarith
      exact Set.indicator_of_not_mem hnot f
  obtain ⟨N, hN⟩ := (tendsto_atTop.mp htend ε hε)
  refine ⟨(N : ℝ), Nat.cast_nonneg N, ?_⟩
  have hle := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun y =>
    Set.indicator_nonneg (fun z _ => hf_nn z) y)] at hle
  rw [integral_indicator (hmeas N)] at hle
  have hsub : (stripSet ∩ {y : PlaneCoord | y 1 ≤ -(N : ℝ)}) ⊆ stripSet := inter_subset_left
  rw [Measure.restrict_restrict (hmeas N), Set.inter_eq_self_of_subset_left hsub] at hle
  exact hle.le

private lemma strip_tail_pos_tendsto_zero {f : PlaneCoord → ℝ}
    (hf_int : IntegrableOn f stripSet volume) (hf_nn : ∀ y, 0 ≤ f y)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∫ y in stripSet ∩ {y : PlaneCoord | M ≤ y 1}, f y ≤ ε := by
  have hmeas : ∀ n : ℕ, MeasurableSet (stripSet ∩ {y : PlaneCoord | (n : ℝ) ≤ y 1}) := fun n =>
    measurableSet_stripSet.inter
      (measurableSet_le measurable_const (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable)
  have htend : Tendsto (fun n : ℕ => ∫ y in stripSet,
      (stripSet ∩ {y : PlaneCoord | (n : ℝ) ≤ y 1}).indicator f y) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _y in stripSet, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence f ?_ hf_int ?_ ?_
    · intro n
      exact hf_int.aestronglyMeasurable.indicator (hmeas n)
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_stripSet] with y _
      by_cases hy : y ∈ stripSet ∩ {y : PlaneCoord | (n : ℝ) ≤ y 1}
      · rw [Set.indicator_of_mem hy, Real.norm_eq_abs, abs_of_nonneg (hf_nn y)]
      · rw [Set.indicator_of_not_mem hy, norm_zero]
        exact hf_nn y
    · filter_upwards [ae_restrict_mem measurableSet_stripSet] with y _
      obtain ⟨N, hN⟩ := exists_nat_gt (y 1)
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
      have hnot : y ∉ stripSet ∩ {y : PlaneCoord | (n : ℝ) ≤ y 1} := by
        intro hy
        have h1 : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        have hy2 : (n : ℝ) ≤ y 1 := hy.2
        linarith
      exact Set.indicator_of_not_mem hnot f
  obtain ⟨N, hN⟩ := (tendsto_atTop.mp htend ε hε)
  refine ⟨(N : ℝ), Nat.cast_nonneg N, ?_⟩
  have hle := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun y =>
    Set.indicator_nonneg (fun z _ => hf_nn z) y)] at hle
  rw [integral_indicator (hmeas N)] at hle
  have hsub : (stripSet ∩ {y : PlaneCoord | (N : ℝ) ≤ y 1}) ⊆ stripSet := inter_subset_left
  rw [Measure.restrict_restrict (hmeas N), Set.inter_eq_self_of_subset_left hsub] at hle
  exact hle.le

end Uniformity

/-- A single cutoff works for every choice of the two gluing diagrams and family. -/
private lemma exists_cutoff_compare_bound
    {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    (D : SmoothTripleData T p q r s k δ) (ε : ℝ) (hε : 0 < ε) :
    ∃ M_cut : ℝ, (D.R₀ : ℝ) + 4 ≤ M_cut ∧
      ∀ (L₁ L₂ L'₂ L'₁ : ℝ)
        (gL : LeftIteratedGluing D L₁ L₂) (gR : RightIteratedGluing D L'₂ L'₁)
        (F : TripleGluingFamily D L₁ L₂ L'₂ L'₁ gL gR),
        M_cut ≤ L₁ → M_cut + L₁ ≤ L₂ →
        ∀ x : D.K,
          letI := F.instW; letI := F.instSW; letI := F.instY; letI := F.instSY
          gluedL2Norm (F.inner 0) (leftDoublePreglue F x - F.G 0 x) ≤
            ε * tripleL2Norm D x := by
  haveI : FiniteDimensional ℝ (stabilizedKernel D.m₁.op D.C₁.L) :=
    stabilized_finite D.m₁.op D.C₁.L D.m₁.fredholm
  haveI : FiniteDimensional ℝ (stabilizedKernel D.m₂.op D.C₂.L) :=
    stabilized_finite D.m₂.op D.C₂.L D.m₂.fredholm
  haveI : FiniteDimensional ℝ (stabilizedKernel D.m₃.op D.C₃.L) :=
    stabilized_finite D.m₃.op D.C₃.L D.m₃.fredholm
  haveI : FiniteDimensional ℝ D.K := inferInstance
  obtain ⟨cK, hcK_pos, hcK⟩ := exists_tripleL2Norm_lower_bound D
  obtain ⟨rdim, b, Ccoord, hCcoord_pos, hCcoord⟩ := exists_basis_coord_bound_pure (K := D.K)
  set C_max : ℝ := (∑ j : Fin rdim, Ccoord j) + 1
  have hCmax_pos : 0 < C_max := by
    have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => (hCcoord_pos j).le
    dsimp [C_max]; linarith
  -- Choose fixed representatives for the basis elements in `D.m₁`, `D.m₂`, `D.m₃`
  choose ξ₁b hξ₁b using fun j : Fin rdim => D.m₁.src.isRealization.exists_rep (b j).1.1.2
  choose ξ₂b hξ₂b using fun j : Fin rdim => D.m₂.src.isRealization.exists_rep (b j).2.1.1.2
  choose ξ₃b hξ₃b using fun j : Fin rdim => D.m₃.src.isRealization.exists_rep (b j).2.2.1.2
  -- Choose tail cutoffs for each basis element
  set ε_base : ℝ := ε ^ 2 * cK ^ 2 / (4 * ((rdim : ℝ) + 1) ^ 2 * C_max ^ 2)
  have hε_pos : 0 < ε_base := by positivity
  have hM1b : ∀ j : Fin rdim, ∃ M : ℝ, 0 ≤ M ∧
      ∫ y in stripSet ∩ {y : PlaneCoord | y 1 ≤ -M},
        D.m₂.stage.includeData.1.raw.floerMetric (y 1) (floerPoint D.m₂.stage.map y)
          (ξ₂b j y) (ξ₂b j y) ≤ ε_base := fun j =>
    strip_tail_neg_tendsto_zero (floerMetric_integrableOn D.m₂ _ _ _ _ (hξ₂b j) (hξ₂b j))
      (fun y => floerMetric_nonneg' _ _ _ _) hε_pos
  have hM2b : ∀ j : Fin rdim, ∃ M : ℝ, 0 ≤ M ∧
      ∫ y in stripSet ∩ {y : PlaneCoord | M ≤ y 1},
        D.m₃.stage.includeData.1.raw.floerMetric (y 1) (floerPoint D.m₃.stage.map y)
          (ξ₃b j y) (ξ₃b j y) ≤ ε_base := fun j =>
    strip_tail_pos_tendsto_zero (floerMetric_integrableOn D.m₃ _ _ _ _ (hξ₃b j) (hξ₃b j))
      (fun y => floerMetric_nonneg' _ _ _ _) hε_pos
  choose M1b hM1b_nn hM1b_int using hM1b
  choose M2b hM2b_nn hM2b_int using hM2b
  set M_tail : ℝ := (∑ j : Fin rdim, M1b j) + (∑ j : Fin rdim, M2b j)
  have hM1b_le : ∀ j : Fin rdim, M1b j ≤ M_tail := fun j => by
    have h1 := Finset.single_le_sum (f := M1b) (fun i _ => hM1b_nn i) (Finset.mem_univ j)
    have h2 : 0 ≤ ∑ i : Fin rdim, M2b i := Finset.sum_nonneg fun i _ => hM2b_nn i
    dsimp [M_tail]; linarith
  have hM2b_le : ∀ j : Fin rdim, M2b j ≤ M_tail := fun j => by
    have h1 := Finset.single_le_sum (f := M2b) (fun i _ => hM2b_nn i) (Finset.mem_univ j)
    have h2 : 0 ≤ ∑ i : Fin rdim, M1b i := Finset.sum_nonneg fun i _ => hM1b_nn i
    dsimp [M_tail]; linarith
  set M_cut : ℝ := max ((D.R₀ : ℝ) + 4) (M_tail + 2)
  refine ⟨M_cut, le_max_left _ _, fun L₁ L₂ L'₂ L'₁ gL gR F hL₁ hL₂ x => ?_⟩
  letI := F.instW; letI := F.instSW; letI := F.instY; letI := F.instSY
  have hMcut_R0 : (D.R₀ : ℝ) + 4 ≤ M_cut := le_max_left _ _
  have hMcut_tail : M_tail + 2 ≤ M_cut := le_max_right _ _
  have hL₁4 : 4 ≤ L₁ := by linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
  have hL₂4 : 4 ≤ L₂ := by linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
  have haux_zero : (leftDoublePreglue F x - F.G 0 x).1 = 0 := by
    rw [leftDoublePreglue_eq, Prod.fst_sub]
    exact sub_self _
  -- Section representatives for `x` via the basis expansion
  let rep₁ : PlaneCoord → T.E := fun y => ∑ j : Fin rdim, (b.repr x j) • ξ₁b j y
  let rep₂ : PlaneCoord → T.E := fun y => ∑ j : Fin rdim, (b.repr x j) • ξ₂b j y
  let rep₃ : PlaneCoord → T.E := fun y => ∑ j : Fin rdim, (b.repr x j) • ξ₃b j y
  have hrel_sum : ∀ {p' q' : FloerEnd T} (m : FloerModelledDatum T p' q' k δ)
      (s : Finset (Fin rdim)) (w : Fin rdim → m.W) (ξ : Fin rdim → PlaneCoord → T.E),
      (∀ j ∈ s, m.src.rel (w j) (ξ j)) →
      m.src.rel (∑ j ∈ s, w j) (fun y => ∑ j ∈ s, ξ j y) := by
    classical
    intro p' q' m s w ξ h
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨ζ, hζ⟩ := m.src.isRealization.exists_rep 0
      simpa only [Finset.sum_empty, zero_smul] using m.src.isRealization.rel_smul 0 0 ζ hζ
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have heq : (fun y => ∑ j ∈ insert a s, ξ j y) = ξ a + fun y => ∑ j ∈ s, ξ j y := by
        funext y; simp [Finset.sum_insert ha]
      rw [heq]
      exact m.src.isRealization.rel_add _ _ _ _ (h a (Finset.mem_insert_self a s))
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
  have hrep₁ : D.m₁.src.rel x.1.1.2 rep₁ := by
    have hw : x.1.1.2 = ∑ j : Fin rdim, (b.repr x j) • (b j).1.1.2 := by
      let p1 : D.K →ₗ[ℝ] D.m₁.W :=
        (LinearMap.snd ℝ (Aux D.C₁.n) D.m₁.W).comp
          ((LinearMap.ker (stabilizedValue D.m₁.op D.C₁.L)).subtype.comp (LinearMap.fst ℝ _ _))
      change p1 x = _
      conv_lhs => rw [← b.sum_repr x]
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => _root_.map_smul p1 _ _
    rw [hw]
    exact hrel_sum D.m₁ Finset.univ _ _ fun j _ =>
      D.m₁.src.isRealization.rel_smul (b.repr x j) _ _ (hξ₁b j)
  have hrep₂ : D.m₂.src.rel x.2.1.1.2 rep₂ := by
    have hw : x.2.1.1.2 = ∑ j : Fin rdim, (b.repr x j) • (b j).2.1.1.2 := by
      let p2 : D.K →ₗ[ℝ] D.m₂.W :=
        (LinearMap.snd ℝ (Aux D.C₂.n) D.m₂.W).comp
          ((LinearMap.ker (stabilizedValue D.m₂.op D.C₂.L)).subtype.comp
            ((LinearMap.fst ℝ _ _).comp (LinearMap.snd ℝ _ _)))
      change p2 x = _
      conv_lhs => rw [← b.sum_repr x]
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => _root_.map_smul p2 _ _
    rw [hw]
    exact hrel_sum D.m₂ Finset.univ _ _ fun j _ =>
      D.m₂.src.isRealization.rel_smul (b.repr x j) _ _ (hξ₂b j)
  have hrep₃ : D.m₃.src.rel x.2.2.1.2 rep₃ := by
    have hw : x.2.2.1.2 = ∑ j : Fin rdim, (b.repr x j) • (b j).2.2.1.2 := by
      let p3 : D.K →ₗ[ℝ] D.m₃.W :=
        (LinearMap.snd ℝ (Aux D.C₃.n) D.m₃.W).comp
          ((LinearMap.ker (stabilizedValue D.m₃.op D.C₃.L)).subtype.comp
            ((LinearMap.snd ℝ _ _).comp (LinearMap.snd ℝ _ _)))
      change p3 x = _
      conv_lhs => rw [← b.sum_repr x]
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => _root_.map_smul p3 _ _
    rw [hw]
    exact hrel_sum D.m₃ Finset.univ _ _ fun j _ =>
      D.m₃.src.isRealization.rel_smul (b.repr x j) _ _ (hξ₃b j)
  obtain ⟨ξ12, hξ12, hξ12_ae⟩ := gL.d₁₂.preglue_rep x.1.1.2 x.2.1.1.2 rep₁ rep₂ hrep₁ hrep₂
  obtain ⟨ξL, hξL, hξL_ae⟩ := gL.dL.preglue_rep _ x.2.2.1.2 ξ12 rep₃ hξ12 hrep₃
  have hξL_F := F.family.entry_rep _ ξL hξL
  obtain ⟨ξG, hξG, hξG_ae⟩ := F.G_rep 0 x rep₁ rep₂ rep₃ hrep₁ hrep₂ hrep₃
  letI := F.family.normedWs 0
  letI := F.family.spaceWs 0
  have hdiff_rel : (F.family.src 0).rel (F.family.Φ 0 ((leftDoublePreglue F x - F.G 0 x).2)) (ξL - ξG) := by
    have hsubΦ : F.family.Φ 0 ((leftDoublePreglue F x - F.G 0 x).2) =
        F.family.Φ 0 (leftDoublePreglue F x).2 + (-1 : ℝ) • F.family.Φ 0 (F.G 0 x).2 := by
      rw [Prod.snd_sub, map_sub, neg_one_smul, sub_eq_add_neg]
    have hsubξ : ξL - ξG = ξL + (-1 : ℝ) • ξG := by ext y; simp [sub_eq_add_neg]
    rw [hsubΦ, hsubξ]
    exact (F.family.src 0).isRealization.rel_add _ _ _ _ hξL_F
      ((F.family.src 0).isRealization.rel_smul (-1) _ _ hξG)
  have hl2_diff := F.inner_l2 0 _ _ (ξL - ξG) (ξL - ξG) hdiff_rel hdiff_rel
  -- Bound the integral of `floerMetric` of `(ξL - ξG)` on `stripSet`
  rw [gluedL2Norm_eq_sqrt_prodInner, prodInner_self_eq, haux_zero]
  simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, zero_add]
  rw [hl2_diff.2]
  have htarget_nn : 0 ≤ ε * tripleL2Norm D x :=
    mul_nonneg hε.le (Real.sqrt_nonneg _)
  refine Real.sqrt_le_iff.mpr ⟨htarget_nn, ?_⟩

  set v₁ : PlaneCoord := !₂[0, L₂ + L₁]
  set v₂ : PlaneCoord := !₂[0, L₂ - L₁]
  set v₃ : PlaneCoord := !₂[0, -L₂]
  have hshift12 : gL.d₁₂.shift = !₂[0, -L₁] := gL.hpre₁₂.1
  have hshiftL : gL.dL.shift = v₃ := gL.hpreL.1
  have hξ12_shifted : ∀ᵐ y : PlaneCoord,
      ξ12 (y + gL.dL.shift) =
        floerCut (y 1 - L₂) • rep₁ (y - v₁) + floerCut (L₂ - y 1) • rep₂ (y - v₂) := by
    have hmp := (measurePreserving_add_right volume v₃).quasiMeasurePreserving.ae hξ12_ae
    filter_upwards [hmp] with y hy
    have hy1' : (y + v₃) 1 = y 1 - L₂ := by simp [v₃, sub_eq_add_neg]
    have harg1 : y + v₃ + gL.d₁₂.shift = y - v₁ := by
      rw [hshift12]; ext i; fin_cases i <;> simp [v₁, v₃]; ring
    have harg2 : y + v₃ - gL.d₁₂.shift = y - v₂ := by
      rw [hshift12]; ext i; fin_cases i <;> simp [v₂, v₃]; ring
    rw [hshiftL, hy, hy1', harg1, harg2, neg_sub]
  have hc0 : F.c 0 = (L₂ + L₁, L₂ - L₁, -L₂) := F.c_zero
  have hmid12 : ((F.c 0).1 + (F.c 0).2.1) / 2 = L₂ := by rw [hc0]; ring
  have hmid23 : ((F.c 0).2.1 + (F.c 0).2.2) / 2 = -L₁ / 2 := by rw [hc0]; ring
  have hdiff_ae : ∀ᵐ y : PlaneCoord,
      (ξL - ξG) y =
        ((floerCut (y 1) - floerCut (y 1 - -L₁ / 2)) * floerCut (L₂ - y 1)) • rep₂ (y - v₂) +
        (floerCut (-(y 1)) - floerCut (-L₁ / 2 - y 1)) • rep₃ (y - v₃) := by
    filter_upwards [hξL_ae, hξG_ae, hξ12_shifted] with y hyL hyG hy12
    have hG_exp : ξG y =
        floerCut (y 1 - L₂) • rep₁ (y - v₁) +
        (floerCut (L₂ - y 1) * floerCut (y 1 - -L₁ / 2)) • rep₂ (y - v₂) +
        floerCut (-L₁ / 2 - y 1) • rep₃ (y - v₃) := by
      rw [hyG]
      unfold triplePreglueRep
      rw [hmid12, hmid23, hc0]
    have hterm1 : floerCut (y 1) * floerCut (y 1 - L₂) = floerCut (y 1 - L₂) := by
      by_cases hy_small : y 1 - L₂ ≤ 1
      · rw [floerCut_eq_zero_of_le_one hy_small, mul_zero]
      · rw [floerCut_eq_one_of_two_le (show 2 ≤ y 1 by linarith), one_mul]
    show ξL y - ξG y = _
    rw [hyL, hy12, hshiftL, hG_exp, smul_add, smul_smul, smul_smul, hterm1,
      mul_comm (floerCut (L₂ - y 1)), sub_mul, sub_smul, sub_smul]
    abel
  -- Define the two dominating integrable tail functions on `stripSet`
  set A₁ : Set PlaneCoord := stripSet ∩ {y : PlaneCoord | y 1 ≤ -M_tail}
  set A₂ : Set PlaneCoord := stripSet ∩ {y : PlaneCoord | M_tail ≤ y 1}
  set g1_dom : PlaneCoord → ℝ := fun y =>
    2 * (rdim : ℝ) * ∑ j : Fin rdim, (b.repr x j) ^ 2 *
      A₁.indicator (fun z => D.m₂.stage.includeData.1.raw.floerMetric (z 1)
        (floerPoint D.m₂.stage.map z) (ξ₂b j z) (ξ₂b j z)) (y - v₂)
  set g2_dom : PlaneCoord → ℝ := fun y =>
    2 * (rdim : ℝ) * ∑ j : Fin rdim, (b.repr x j) ^ 2 *
      A₂.indicator (fun z => D.m₃.stage.includeData.1.raw.floerMetric (z 1)
        (floerPoint D.m₃.stage.map z) (ξ₃b j z) (ξ₃b j z)) (y - v₃)
  have hmeasA₁ : MeasurableSet A₁ :=
    measurableSet_stripSet.inter
      (measurableSet_le (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable measurable_const)
  have hmeasA₂ : MeasurableSet A₂ :=
    measurableSet_stripSet.inter
      (measurableSet_le measurable_const (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable)
  -- Measure-preserving shifts `y ↦ y - v₂` and `y ↦ y - v₃` on `stripSet`
  have hv₂0 : v₂ 0 = 0 := by simp [v₂]
  have hv₃0 : v₃ 0 = 0 := by simp [v₃]
  have hint_g1_term : ∀ j : Fin rdim,
      IntegrableOn (fun y => A₁.indicator (fun z =>
        D.m₂.stage.includeData.1.raw.floerMetric (z 1) (floerPoint D.m₂.stage.map z)
          (ξ₂b j z) (ξ₂b j z)) (y - v₂)) stripSet volume ∧
      ∫ y in stripSet, A₁.indicator (fun z =>
        D.m₂.stage.includeData.1.raw.floerMetric (z 1) (floerPoint D.m₂.stage.map z)
          (ξ₂b j z) (ξ₂b j z)) (y - v₂) =
      ∫ z in A₁, D.m₂.stage.includeData.1.raw.floerMetric (z 1) (floerPoint D.m₂.stage.map z)
        (ξ₂b j z) (ξ₂b j z) := fun j => by
    have hbase : IntegrableOn (A₁.indicator fun z =>
        D.m₂.stage.includeData.1.raw.floerMetric (z 1) (floerPoint D.m₂.stage.map z)
          (ξ₂b j z) (ξ₂b j z)) stripSet volume :=
      (floerMetric_integrableOn D.m₂ _ _ _ _ (hξ₂b j) (hξ₂b j)).indicator hmeasA₁
    have hs := integrableOn_comp_sub_strip v₂ hv₂0 hbase
    refine ⟨hs.1, hs.2.trans ?_⟩
    rw [integral_indicator hmeasA₁, Measure.restrict_restrict hmeasA₁,
      Set.inter_eq_self_of_subset_left inter_subset_left]
  have hint_g2_term : ∀ j : Fin rdim,
      IntegrableOn (fun y => A₂.indicator (fun z =>
        D.m₃.stage.includeData.1.raw.floerMetric (z 1) (floerPoint D.m₃.stage.map z)
          (ξ₃b j z) (ξ₃b j z)) (y - v₃)) stripSet volume ∧
      ∫ y in stripSet, A₂.indicator (fun z =>
        D.m₃.stage.includeData.1.raw.floerMetric (z 1) (floerPoint D.m₃.stage.map z)
          (ξ₃b j z) (ξ₃b j z)) (y - v₃) =
      ∫ z in A₂, D.m₃.stage.includeData.1.raw.floerMetric (z 1) (floerPoint D.m₃.stage.map z)
        (ξ₃b j z) (ξ₃b j z) := fun j => by
    have hbase : IntegrableOn (A₂.indicator fun z =>
        D.m₃.stage.includeData.1.raw.floerMetric (z 1) (floerPoint D.m₃.stage.map z)
          (ξ₃b j z) (ξ₃b j z)) stripSet volume :=
      (floerMetric_integrableOn D.m₃ _ _ _ _ (hξ₃b j) (hξ₃b j)).indicator hmeasA₂
    have hs := integrableOn_comp_sub_strip v₃ hv₃0 hbase
    refine ⟨hs.1, hs.2.trans ?_⟩
    rw [integral_indicator hmeasA₂, Measure.restrict_restrict hmeasA₂,
      Set.inter_eq_self_of_subset_left inter_subset_left]
  have hint_g1 : IntegrableOn g1_dom stripSet volume :=
    Integrable.const_mul (integrable_finset_sum Finset.univ fun j _ =>
      Integrable.const_mul (hint_g1_term j).1 _) _
  have hint_g2 : IntegrableOn g2_dom stripSet volume :=
    Integrable.const_mul (integrable_finset_sum Finset.univ fun j _ =>
      Integrable.const_mul (hint_g2_term j).1 _) _
  -- Finite-sum quadratic inequality for `floerMetric`
  have hmetric_finset_sum : ∀ {F' : FloerCylinderInput} (s : ℝ) (pt : F'.target.M)
      (vs : Fin rdim → F'.target.E),
      F'.floerMetric s pt (∑ j : Fin rdim, vs j) (∑ j : Fin rdim, vs j) ≤
        (rdim : ℝ) * ∑ j : Fin rdim, F'.floerMetric s pt (vs j) (vs j) := by
    intro F' s pt vs
    have hbil : F'.floerMetric s pt (∑ j : Fin rdim, vs j) (∑ j : Fin rdim, vs j) =
        ∑ i : Fin rdim, ∑ j : Fin rdim, F'.floerMetric s pt (vs i) (vs j) := by
      unfold FloerCylinderInput.floerMetric
      rw [map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum, map_sum]
    rw [hbil]
    have hpair : ∀ i j : Fin rdim,
        2 * F'.floerMetric s pt (vs i) (vs j) ≤
          F'.floerMetric s pt (vs i) (vs i) + F'.floerMetric s pt (vs j) (vs j) := by
      intro i j
      have hnn := floerMetric_nonneg' F' s pt (vs i + (-1 : ℝ) • vs j)
      rw [floerMetric_add_left', floerMetric_add_right', floerMetric_add_right',
        floerMetric_smul_left', floerMetric_smul_right', floerMetric_smul_right',
        floerMetric_smul_left', F'.floerMetric_symm s pt (vs j) (vs i)] at hnn
      linarith
    have hsum2 : 2 * (∑ i : Fin rdim, ∑ j : Fin rdim, F'.floerMetric s pt (vs i) (vs j)) ≤
        ∑ i : Fin rdim, ∑ j : Fin rdim,
          (F'.floerMetric s pt (vs i) (vs i) + F'.floerMetric s pt (vs j) (vs j)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => hpair i j
    have hrhs : (∑ i : Fin rdim, ∑ j : Fin rdim,
        (F'.floerMetric s pt (vs i) (vs i) + F'.floerMetric s pt (vs j) (vs j))) =
        2 * ((rdim : ℝ) * ∑ j : Fin rdim, F'.floerMetric s pt (vs j) (vs j)) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      rw [← Finset.mul_sum]
      ring
    linarith
  -- Pointwise domination on `stripSet`
  have hdom : ∫ y in stripSet,
      (F.family.stage 0).includeData.1.raw.floerMetric (y 1)
        (floerPoint (F.family.stage 0).map y) ((ξL - ξG) y) ((ξL - ξG) y) ≤
      ∫ y in stripSet, (g1_dom y + g2_dom y) := by
    refine integral_mono_ae hl2_diff.1 (hint_g1.add hint_g2) ?_
    filter_upwards [ae_restrict_of_ae hdiff_ae, ae_restrict_mem measurableSet_stripSet] with y hy hy_strip
    rw [hy]
    refine (floerMetric_add_sq_le _ _ _ _ _).trans (add_le_add ?_ ?_)
    · -- The middle summand lies in the negative tail of piece 2.
      set c₁ : ℝ := (floerCut (y 1) - floerCut (y 1 - -L₁ / 2)) * floerCut (L₂ - y 1)
      by_cases hc₁ : c₁ = 0
      · rw [hc₁, zero_smul]
        simp only [FloerCylinderInput.floerMetric, map_zero, LinearMap.zero_apply, mul_zero]
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ =>
          mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ => floerMetric_nonneg' _ _ _ _) _))
      · have hdiff_ne : floerCut (y 1) - floerCut (y 1 - -L₁ / 2) ≠ 0 := left_ne_zero_of_mul hc₁
        have hy1_gt : -L₁ / 2 + 1 < y 1 := by
          by_contra! hle
          have h1 : floerCut (y 1) = 0 := floerCut_eq_zero_of_le_one (by linarith)
          have h2 : floerCut (y 1 - -L₁ / 2) = 0 := floerCut_eq_zero_of_le_one (by linarith)
          exact hdiff_ne (by rw [h1, h2, sub_self])
        have hy1_lt : y 1 < 2 := by
          by_contra! hge
          have h1 : floerCut (y 1) = 1 := floerCut_eq_one_of_two_le hge
          have h2 : floerCut (y 1 - -L₁ / 2) = 1 := floerCut_eq_one_of_two_le (by linarith)
          exact hdiff_ne (by rw [h1, h2, sub_self])
        have hc₁_sq : c₁ ^ 2 ≤ 1 := by
          have ha0 : 0 ≤ floerCut (y 1) := Real.smoothTransition.nonneg _
          have ha1 : floerCut (y 1) ≤ 1 := Real.smoothTransition.le_one _
          have hb0 : 0 ≤ floerCut (y 1 - -L₁ / 2) := Real.smoothTransition.nonneg _
          have hb1 : floerCut (y 1 - -L₁ / 2) ≤ 1 := Real.smoothTransition.le_one _
          have hd0 : 0 ≤ floerCut (L₂ - y 1) := Real.smoothTransition.nonneg _
          have hd1 : floerCut (L₂ - y 1) ≤ 1 := Real.smoothTransition.le_one _
          have h1 : |floerCut (y 1) - floerCut (y 1 - -L₁ / 2)| ≤ 1 :=
            abs_le.mpr ⟨by linarith, by linarith⟩
          have h2 : |floerCut (L₂ - y 1)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
          have habs : |c₁| ≤ 1 := by
            dsimp [c₁]; rw [abs_mul]; nlinarith [abs_nonneg (floerCut (y 1) - floerCut (y 1 - -L₁ / 2)),
              abs_nonneg (floerCut (L₂ - y 1))]
          nlinarith [sq_abs c₁, abs_nonneg c₁]
        have hy_mem : y - v₂ ∈ A₁ := by
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · have h0 : (y - v₂) 0 = y 0 := by simp [v₂]
            rw [h0]; exact hy_strip.1
          · have h0 : (y - v₂) 0 = y 0 := by simp [v₂]
            rw [h0]; exact hy_strip.2
          · change (y - v₂) 1 ≤ -M_tail
            have h1 : (y - v₂) 1 = y 1 - (L₂ - L₁) := by simp [v₂]
            rw [h1]
            linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
        have hmet_eq : ∀ u w : T.E,
            (F.family.stage 0).includeData.1.raw.floerMetric (y 1)
              (floerPoint (F.family.stage 0).map y) u w =
            D.m₂.stage.includeData.1.raw.floerMetric ((y - v₂) 1)
              (floerPoint D.m₂.stage.map (y - v₂)) u w := by
          intro u w
          have hst := F.stage_triple 0
          have h0 : (y - v₂) 0 = y 0 := by simp [v₂]
          have h1 : (y - v₂) 1 = y 1 - (F.c 0).2.1 := by rw [hc0]; simp [v₂]
          have hJ : (F.family.stage 0).path.J (y 1) = D.m₂.stage.path.J ((y - v₂) 1) := by
            rw [h1]
            exact (hst.2.1 (y 1) (by linarith) (by linarith)).2
          have hpt : floerPoint (F.family.stage 0).map y = floerPoint D.m₂.stage.map (y - v₂) := by
            change (F.family.stage 0).map.u ((y 0 : FloerTime), y 1) =
              D.m₂.stage.map.u (((y - v₂) 0 : FloerTime), (y - v₂) 1)
            rw [h0, h1]
            exact hst.2.2.2.2.1 (y 0 : FloerTime) (y 1) (by linarith) (by linarith)
          unfold FloerCylinderInput.floerMetric
          change T.σ.omega (floerPoint (F.family.stage 0).map y) u
              (((F.family.stage 0).path.J (y 1)).endo (floerPoint (F.family.stage 0).map y) w) =
            T.σ.omega (floerPoint D.m₂.stage.map (y - v₂)) u
              ((D.m₂.stage.path.J ((y - v₂) 1)).endo (floerPoint D.m₂.stage.map (y - v₂)) w)
          rw [hJ, hpt]
        rw [floerMetric_smul_left', floerMetric_smul_right', hmet_eq]
        have hstep1 : 2 * (c₁ * (c₁ * D.m₂.stage.includeData.1.raw.floerMetric ((y - v₂) 1)
            (floerPoint D.m₂.stage.map (y - v₂)) (rep₂ (y - v₂)) (rep₂ (y - v₂)))) ≤
            2 * D.m₂.stage.includeData.1.raw.floerMetric ((y - v₂) 1)
              (floerPoint D.m₂.stage.map (y - v₂)) (rep₂ (y - v₂)) (rep₂ (y - v₂)) := by
          have hnn := floerMetric_nonneg' D.m₂.stage.includeData.1.raw ((y - v₂) 1)
            (floerPoint D.m₂.stage.map (y - v₂)) (rep₂ (y - v₂))
          nlinarith
        refine hstep1.trans ?_
        have hsum := hmetric_finset_sum (F' := D.m₂.stage.includeData.1.raw) ((y - v₂) 1)
          (floerPoint D.m₂.stage.map (y - v₂)) (fun j => (b.repr x j) • ξ₂b j (y - v₂))
        have hterm : ∀ j : Fin rdim,
            D.m₂.stage.includeData.1.raw.floerMetric ((y - v₂) 1)
              (floerPoint D.m₂.stage.map (y - v₂))
              ((b.repr x j) • ξ₂b j (y - v₂)) ((b.repr x j) • ξ₂b j (y - v₂)) =
            (b.repr x j) ^ 2 * A₁.indicator (fun z =>
              D.m₂.stage.includeData.1.raw.floerMetric (z 1)
                (floerPoint D.m₂.stage.map z) (ξ₂b j z) (ξ₂b j z)) (y - v₂) := by
          intro j
          rw [Set.indicator_of_mem hy_mem, floerMetric_smul_left', floerMetric_smul_right', sq]
          ring
        have hsum_eq : ∑ j : Fin rdim, D.m₂.stage.includeData.1.raw.floerMetric ((y - v₂) 1)
              (floerPoint D.m₂.stage.map (y - v₂))
              ((b.repr x j) • ξ₂b j (y - v₂)) ((b.repr x j) • ξ₂b j (y - v₂)) =
            ∑ j : Fin rdim, (b.repr x j) ^ 2 * A₁.indicator (fun z =>
              D.m₂.stage.includeData.1.raw.floerMetric (z 1)
                (floerPoint D.m₂.stage.map z) (ξ₂b j z) (ξ₂b j z)) (y - v₂) :=
          Finset.sum_congr rfl fun j _ => hterm j
        rw [hsum_eq] at hsum
        dsimp only [g1_dom, rep₂] at hsum ⊢
        linarith
    · -- At the third summand use the endpoint pregluing, which agrees with
      -- the third piece all the way up to -1.
      set c₂ : ℝ := floerCut (-(y 1)) - floerCut (-L₁ / 2 - y 1)
      by_cases hc₂ : c₂ = 0
      · rw [hc₂, zero_smul]
        simp only [FloerCylinderInput.floerMetric, map_zero, LinearMap.zero_apply, mul_zero]
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ =>
          mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ => floerMetric_nonneg' _ _ _ _) _))
      · have hy1_gt : -L₁ / 2 - 2 < y 1 := by
          by_contra! hle
          have h1 : floerCut (-(y 1)) = 1 := floerCut_eq_one_of_two_le (by linarith)
          have h2 : floerCut (-L₁ / 2 - y 1) = 1 := floerCut_eq_one_of_two_le (by linarith)
          exact hc₂ (by dsimp [c₂]; rw [h1, h2, sub_self])
        have hy1_lt : y 1 < -1 := by
          by_contra! hge
          have h1 : floerCut (-(y 1)) = 0 := floerCut_eq_zero_of_le_one (by linarith)
          have h2 : floerCut (-L₁ / 2 - y 1) = 0 := floerCut_eq_zero_of_le_one (by linarith)
          exact hc₂ (by dsimp [c₂]; rw [h1, h2, sub_self])
        have hc₂_sq : c₂ ^ 2 ≤ 1 := by
          have ha0 : 0 ≤ floerCut (-(y 1)) := Real.smoothTransition.nonneg _
          have ha1 : floerCut (-(y 1)) ≤ 1 := Real.smoothTransition.le_one _
          have hb0 : 0 ≤ floerCut (-L₁ / 2 - y 1) := Real.smoothTransition.nonneg _
          have hb1 : floerCut (-L₁ / 2 - y 1) ≤ 1 := Real.smoothTransition.le_one _
          have habs : |c₂| ≤ 1 := abs_le.mpr ⟨by dsimp [c₂]; linarith, by dsimp [c₂]; linarith⟩
          nlinarith [sq_abs c₂, abs_nonneg c₂]
        have hy_mem : y - v₃ ∈ A₂ := by
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · have h0 : (y - v₃) 0 = y 0 := by simp [v₃]
            rw [h0]; exact hy_strip.1
          · have h0 : (y - v₃) 0 = y 0 := by simp [v₃]
            rw [h0]; exact hy_strip.2
          · change M_tail ≤ (y - v₃) 1
            have h1 : (y - v₃) 1 = y 1 + L₂ := by simp [v₃]
            rw [h1]
            linarith
        have hmet_eq : ∀ u w : T.E,
            (F.family.stage 0).includeData.1.raw.floerMetric (y 1)
              (floerPoint (F.family.stage 0).map y) u w =
            D.m₃.stage.includeData.1.raw.floerMetric ((y - v₃) 1)
              (floerPoint D.m₃.stage.map (y - v₃)) u w := by
          intro u w
          unfold FloerCylinderInput.floerMetric
          have h0 : (y - v₃) 0 = y 0 := by simp [v₃]
          have h1 : (y - v₃) 1 = y 1 + L₂ := by simp [v₃]
          have hJ : (F.family.stage 0).path.J (y 1) = D.m₃.stage.path.J ((y - v₃) 1) := by
            rw [F.family.path_zero, h1]
            exact (gL.hpreL.2.2.2.2.1 (y 1) (by linarith)).2
          have hpt : floerPoint (F.family.stage 0).map y = floerPoint D.m₃.stage.map (y - v₃) := by
            change (F.family.stage 0).map.u ((y 0 : FloerTime), y 1) =
              D.m₃.stage.map.u (((y - v₃) 0 : FloerTime), (y - v₃) 1)
            rw [F.family.map_zero, h0, h1]
            exact gL.hpreL.2.2.2.2.2.2.1 (y 0 : FloerTime) (y 1) hy1_lt.le
          change T.σ.omega (floerPoint (F.family.stage 0).map y) u
              (((F.family.stage 0).path.J (y 1)).endo (floerPoint (F.family.stage 0).map y) w) =
            T.σ.omega (floerPoint D.m₃.stage.map (y - v₃)) u
              ((D.m₃.stage.path.J ((y - v₃) 1)).endo (floerPoint D.m₃.stage.map (y - v₃)) w)
          rw [hJ, hpt]
        rw [floerMetric_smul_left', floerMetric_smul_right', hmet_eq]
        have hstep1 : 2 * (c₂ * (c₂ * D.m₃.stage.includeData.1.raw.floerMetric ((y - v₃) 1)
            (floerPoint D.m₃.stage.map (y - v₃)) (rep₃ (y - v₃)) (rep₃ (y - v₃)))) ≤
            2 * D.m₃.stage.includeData.1.raw.floerMetric ((y - v₃) 1)
              (floerPoint D.m₃.stage.map (y - v₃)) (rep₃ (y - v₃)) (rep₃ (y - v₃)) := by
          have hnn := floerMetric_nonneg' D.m₃.stage.includeData.1.raw ((y - v₃) 1)
            (floerPoint D.m₃.stage.map (y - v₃)) (rep₃ (y - v₃))
          nlinarith
        refine hstep1.trans ?_
        have hsum := hmetric_finset_sum (F' := D.m₃.stage.includeData.1.raw) ((y - v₃) 1)
          (floerPoint D.m₃.stage.map (y - v₃)) (fun j => (b.repr x j) • ξ₃b j (y - v₃))
        have hterm : ∀ j : Fin rdim,
            D.m₃.stage.includeData.1.raw.floerMetric ((y - v₃) 1)
              (floerPoint D.m₃.stage.map (y - v₃))
              ((b.repr x j) • ξ₃b j (y - v₃)) ((b.repr x j) • ξ₃b j (y - v₃)) =
            (b.repr x j) ^ 2 * A₂.indicator (fun z =>
              D.m₃.stage.includeData.1.raw.floerMetric (z 1)
                (floerPoint D.m₃.stage.map z) (ξ₃b j z) (ξ₃b j z)) (y - v₃) := by
          intro j
          rw [Set.indicator_of_mem hy_mem, floerMetric_smul_left', floerMetric_smul_right', sq]
          ring
        have hsum_eq : ∑ j : Fin rdim, D.m₃.stage.includeData.1.raw.floerMetric ((y - v₃) 1)
              (floerPoint D.m₃.stage.map (y - v₃))
              ((b.repr x j) • ξ₃b j (y - v₃)) ((b.repr x j) • ξ₃b j (y - v₃)) =
            ∑ j : Fin rdim, (b.repr x j) ^ 2 * A₂.indicator (fun z =>
              D.m₃.stage.includeData.1.raw.floerMetric (z 1)
                (floerPoint D.m₃.stage.map z) (ξ₃b j z) (ξ₃b j z)) (y - v₃) :=
          Finset.sum_congr rfl fun j _ => hterm j
        rw [hsum_eq] at hsum
        dsimp only [g2_dom, rep₃] at hsum ⊢
        linarith
  -- Evaluate the integrals of `g1_dom` and `g2_dom`
  have hint_g1_le : ∫ y in stripSet, g1_dom y ≤
      2 * (rdim : ℝ) * (rdim : ℝ) * (C_max * ‖x‖) ^ 2 * ε_base := by
    have heq : ∫ y in stripSet, g1_dom y =
        2 * (rdim : ℝ) * ∑ j : Fin rdim, (b.repr x j) ^ 2 *
          ∫ z in A₁, D.m₂.stage.includeData.1.raw.floerMetric (z 1)
            (floerPoint D.m₂.stage.map z) (ξ₂b j z) (ξ₂b j z) := by
      dsimp only [g1_dom]
      rw [integral_mul_left, integral_finset_sum Finset.univ]
      · congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_mul_left, (hint_g1_term j).2]
      · intro j _
        exact Integrable.const_mul (hint_g1_term j).1 _
    rw [heq]
    have hterm_le : ∀ j : Fin rdim,
        (b.repr x j) ^ 2 * ∫ z in A₁, D.m₂.stage.includeData.1.raw.floerMetric (z 1)
          (floerPoint D.m₂.stage.map z) (ξ₂b j z) (ξ₂b j z) ≤
        (C_max * ‖x‖) ^ 2 * ε_base := by
      intro j
      have hc1 : |b.repr x j| ≤ C_max * ‖x‖ := by
        have h1 := hCcoord j x
        have h2 : Ccoord j ≤ C_max := by
          have := Finset.single_le_sum (f := Ccoord) (fun i _ => (hCcoord_pos i).le) (Finset.mem_univ j)
          dsimp [C_max]; linarith
        exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg x))
      have hsq : (b.repr x j) ^ 2 ≤ (C_max * ‖x‖) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hc1 2
      have hsub : A₁ ⊆ stripSet ∩ {y : PlaneCoord | y 1 ≤ -M1b j} := fun z hz =>
        ⟨hz.1, show z 1 ≤ -M1b j by have hz2 : z 1 ≤ -M_tail := hz.2; linarith [hM1b_le j]⟩
      have hint_j : ∫ z in A₁, D.m₂.stage.includeData.1.raw.floerMetric (z 1)
            (floerPoint D.m₂.stage.map z) (ξ₂b j z) (ξ₂b j z) ≤ ε_base :=
        (setIntegral_mono_set
          ((floerMetric_integrableOn D.m₂ _ _ _ _ (hξ₂b j) (hξ₂b j)).mono_set inter_subset_left)
          (Eventually.of_forall fun z => floerMetric_nonneg' _ _ _ _)
          (Eventually.of_forall hsub)).trans (hM1b_int j)
      have hint_nn : 0 ≤ ∫ z in A₁, D.m₂.stage.includeData.1.raw.floerMetric (z 1)
          (floerPoint D.m₂.stage.map z) (ξ₂b j z) (ξ₂b j z) :=
        integral_nonneg fun z => floerMetric_nonneg' _ _ _ _
      exact mul_le_mul hsq hint_j hint_nn (sq_nonneg _)
    have hsum_le : ∑ j : Fin rdim, (b.repr x j) ^ 2 *
        ∫ z in A₁, D.m₂.stage.includeData.1.raw.floerMetric (z 1)
          (floerPoint D.m₂.stage.map z) (ξ₂b j z) (ξ₂b j z) ≤
        (rdim : ℝ) * ((C_max * ‖x‖) ^ 2 * ε_base) := by
      calc _ ≤ ∑ _j : Fin rdim, ((C_max * ‖x‖) ^ 2 * ε_base) :=
            Finset.sum_le_sum fun j _ => hterm_le j
        _ = (rdim : ℝ) * ((C_max * ‖x‖) ^ 2 * ε_base) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    nlinarith [Nat.cast_nonneg (α := ℝ) rdim]
  have hint_g2_le : ∫ y in stripSet, g2_dom y ≤
      2 * (rdim : ℝ) * (rdim : ℝ) * (C_max * ‖x‖) ^ 2 * ε_base := by
    have heq : ∫ y in stripSet, g2_dom y =
        2 * (rdim : ℝ) * ∑ j : Fin rdim, (b.repr x j) ^ 2 *
          ∫ z in A₂, D.m₃.stage.includeData.1.raw.floerMetric (z 1)
            (floerPoint D.m₃.stage.map z) (ξ₃b j z) (ξ₃b j z) := by
      dsimp only [g2_dom]
      rw [integral_mul_left, integral_finset_sum Finset.univ]
      · congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_mul_left, (hint_g2_term j).2]
      · intro j _
        exact Integrable.const_mul (hint_g2_term j).1 _
    rw [heq]
    have hterm_le : ∀ j : Fin rdim,
        (b.repr x j) ^ 2 * ∫ z in A₂, D.m₃.stage.includeData.1.raw.floerMetric (z 1)
          (floerPoint D.m₃.stage.map z) (ξ₃b j z) (ξ₃b j z) ≤
        (C_max * ‖x‖) ^ 2 * ε_base := by
      intro j
      have hc1 : |b.repr x j| ≤ C_max * ‖x‖ := by
        have h1 := hCcoord j x
        have h2 : Ccoord j ≤ C_max := by
          have := Finset.single_le_sum (f := Ccoord) (fun i _ => (hCcoord_pos i).le) (Finset.mem_univ j)
          dsimp [C_max]; linarith
        exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg x))
      have hsq : (b.repr x j) ^ 2 ≤ (C_max * ‖x‖) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hc1 2
      have hsub : A₂ ⊆ stripSet ∩ {y : PlaneCoord | M2b j ≤ y 1} := fun z hz =>
        ⟨hz.1, show M2b j ≤ z 1 by have hz2 : M_tail ≤ z 1 := hz.2; linarith [hM2b_le j]⟩
      have hint_j : ∫ z in A₂, D.m₃.stage.includeData.1.raw.floerMetric (z 1)
            (floerPoint D.m₃.stage.map z) (ξ₃b j z) (ξ₃b j z) ≤ ε_base :=
        (setIntegral_mono_set
          ((floerMetric_integrableOn D.m₃ _ _ _ _ (hξ₃b j) (hξ₃b j)).mono_set inter_subset_left)
          (Eventually.of_forall fun z => floerMetric_nonneg' _ _ _ _)
          (Eventually.of_forall hsub)).trans (hM2b_int j)
      have hint_nn : 0 ≤ ∫ z in A₂, D.m₃.stage.includeData.1.raw.floerMetric (z 1)
          (floerPoint D.m₃.stage.map z) (ξ₃b j z) (ξ₃b j z) :=
        integral_nonneg fun z => floerMetric_nonneg' _ _ _ _
      exact mul_le_mul hsq hint_j hint_nn (sq_nonneg _)
    have hsum_le : ∑ j : Fin rdim, (b.repr x j) ^ 2 *
        ∫ z in A₂, D.m₃.stage.includeData.1.raw.floerMetric (z 1)
          (floerPoint D.m₃.stage.map z) (ξ₃b j z) (ξ₃b j z) ≤
        (rdim : ℝ) * ((C_max * ‖x‖) ^ 2 * ε_base) := by
      calc _ ≤ ∑ _j : Fin rdim, ((C_max * ‖x‖) ^ 2 * ε_base) :=
            Finset.sum_le_sum fun j _ => hterm_le j
        _ = (rdim : ℝ) * ((C_max * ‖x‖) ^ 2 * ε_base) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    nlinarith [Nat.cast_nonneg (α := ℝ) rdim]
  rw [integral_add hint_g1 hint_g2] at hdom
  have hbound : 2 * (rdim : ℝ) * (rdim : ℝ) * (C_max * ‖x‖) ^ 2 * ε_base +
      2 * (rdim : ℝ) * (rdim : ℝ) * (C_max * ‖x‖) ^ 2 * ε_base ≤
      (ε * tripleL2Norm D x) ^ 2 := by
    have hnorm_le : (cK * ‖x‖) ^ 2 ≤ (tripleL2Norm D x) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hcK_pos.le (norm_nonneg x)) (hcK x) 2
    have hden_pos : (0 : ℝ) < ((rdim : ℝ) + 1) ^ 2 * C_max ^ 2 := by positivity
    have hr_le : (rdim : ℝ) ^ 2 ≤ ((rdim : ℝ) + 1) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) rdim]
    have h1 : 4 * (rdim : ℝ) ^ 2 * C_max ^ 2 * ε_base ≤ ε ^ 2 * cK ^ 2 := by
      dsimp only [ε_base]
      have hmul : 4 * (rdim : ℝ) ^ 2 * C_max ^ 2 *
          (ε ^ 2 * cK ^ 2 / (4 * ((rdim : ℝ) + 1) ^ 2 * C_max ^ 2)) =
          ε ^ 2 * cK ^ 2 * ((rdim : ℝ) ^ 2 / ((rdim : ℝ) + 1) ^ 2) := by
        field_simp [hCmax_pos.ne']
        ring
      rw [hmul]
      have hfrac : (rdim : ℝ) ^ 2 / ((rdim : ℝ) + 1) ^ 2 ≤ 1 :=
        (div_le_one (by positivity)).mpr hr_le
      exact mul_le_of_le_one_right (by positivity) hfrac
    linarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖x‖), mul_le_mul_of_nonneg_left hnorm_le (sq_nonneg ε)]
  exact hdom.trans ((add_le_add hint_g1_le hint_g2_le).trans hbound)

section PureBanach

attribute [-instance]
  FloerModelledDatum.instW FloerModelledDatum.instSW
  FloerModelledDatum.instY FloerModelledDatum.instSY
  FloerModelledDatum.completeW FloerModelledDatum.completeY
  FloerTarget.group FloerTarget.space FloerTarget.topB
  FloerTarget.top FloerTarget.hausdorff FloerTarget.compact FloerTarget.charts

/-- Every surjective continuous linear map between Banach spaces with finite-dimensional kernel
admits a bounded linear right inverse. -/
private lemma exists_bounded_rightInverse
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (T : E →L[ℝ] F) (hsurj : Function.Surjective T)
    (hfin : FiniteDimensional ℝ (LinearMap.ker T.toLinearMap)) :
    ∃ Q : F →L[ℝ] E, ∀ y : F, T (Q y) = y := by
  let K : Submodule ℝ E := LinearMap.ker T.toLinearMap
  haveI : FiniteDimensional ℝ K := hfin
  let rdim := Module.finrank ℝ K
  let b : Basis (Fin rdim) ℝ K := Module.finBasis ℝ K
  have hext : ∀ i : Fin rdim, ∃ ψ : E →L[ℝ] ℝ, ∀ k : K, ψ k.1 = b.repr k i := by
    intro i
    let φ0 : K →ₗ[ℝ] ℝ := (Finsupp.lapply i).comp b.repr.toLinearMap
    let φ : K →L[ℝ] ℝ := ⟨φ0, φ0.continuous_of_finiteDimensional⟩
    obtain ⟨ψ, hψ, -⟩ := exists_extension_norm_eq K φ
    exact ⟨ψ, fun k => hψ k⟩
  choose ψ hψ using hext
  let P : E →L[ℝ] E := ∑ i : Fin rdim, (ψ i).smulRight (b i).1
  have hP_apply : ∀ v : E, P v = ∑ i : Fin rdim, (ψ i v) • (b i).1 := fun v => by
    simp only [P, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply]
  have hP_mem : ∀ v : E, P v ∈ K := by
    intro v
    rw [hP_apply]
    exact Submodule.sum_mem K fun i _ => K.smul_mem _ (b i).2
  have hP_id : ∀ k : K, P k.1 = k.1 := by
    intro k
    rw [hP_apply]
    simp_rw [hψ]
    have hsum : (∑ i : Fin rdim, (b.repr k i) • (b i)) = k := b.sum_repr k
    have hcoe := congrArg Subtype.val hsum
    simpa only [AddSubmonoidClass.coe_finset_sum, SetLike.val_smul] using hcoe
  let H : Submodule ℝ E := LinearMap.ker P.toLinearMap
  have hH_closed : IsClosed (H : Set E) := isClosed_eq P.continuous continuous_const
  haveI : CompleteSpace H := hH_closed.completeSpace_coe
  let TH : H →L[ℝ] F := T.comp H.subtypeL
  have hTH_inj : Function.Injective TH := by
    intro x y hxy
    have hsub : T (x.1 - y.1) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact hxy
    have hmemK : x.1 - y.1 ∈ K := hsub
    have hmemH : P (x.1 - y.1) = 0 := by
      rw [map_sub]
      have hx : P x.1 = 0 := x.2
      have hy : P y.1 = 0 := y.2
      rw [hx, hy, sub_zero]
    have h0 : x.1 - y.1 = 0 := by
      have hid := hP_id ⟨x.1 - y.1, hmemK⟩
      dsimp only at hid
      rw [← hid, hmemH]
    exact Subtype.ext (sub_eq_zero.mp h0)
  have hTH_surj : Function.Surjective TH := by
    intro y
    obtain ⟨x, rfl⟩ := hsurj y
    have hmemH : x - P x ∈ H := by
      change P (x - P x) = 0
      rw [map_sub, hP_id ⟨P x, hP_mem x⟩, sub_self]
    refine ⟨⟨x - P x, hmemH⟩, ?_⟩
    change T (x - P x) = T x
    rw [map_sub]
    have hTP : T (P x) = 0 := hP_mem x
    rw [hTP, sub_zero]
  let e : H ≃L[ℝ] F := ContinuousLinearEquiv.ofBijective TH
    (LinearMap.ker_eq_bot.mpr hTH_inj) (LinearMap.range_eq_top.mpr hTH_surj)
  refine ⟨H.subtypeL.comp e.symm.toContinuousLinearMap, fun y => ?_⟩
  change e (e.symm y) = y
  exact e.apply_symm_apply y

end PureBanach

section FixedModel

private lemma volume_line_eq_zero (c : ℝ) : volume ({y : PlaneCoord | y 1 = c} : Set PlaneCoord) = 0 := by
  have htr : ({y : PlaneCoord | y 1 = c} : Set PlaneCoord) =
      (fun y : PlaneCoord => y + (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, -c]) ⁻¹'
        (LinearMap.ker (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).toLinearMap : Set PlaneCoord) := by
    ext y; simp [add_neg_eq_zero]
  rw [htr, measure_preimage_add_right]
  refine Measure.addHaar_submodule volume _ fun htop => ?_
  have hmem1 : planeDir 1 ∈
      LinearMap.ker (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).toLinearMap := by
    rw [htop]; trivial
  simp [planeDir] at hmem1

private lemma isOpen_endStrip' (N : ℝ) : IsOpen (endStrip N) :=
  isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous

private lemma measurableSet_endPeriod' (N : ℝ) : MeasurableSet (endPeriod N) :=
  (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet.inter
    ((isOpen_lt (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous continuous_const).measurableSet.inter
      (isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet)

private lemma endPeriod_ae_le_endStrip (N : ℝ) :
    volume.restrict (endPeriod N) ≤ volume.restrict (endStrip N) := by
  refine Measure.restrict_mono_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (volume_line_eq_zero N)] with y hy hyP
  exact lt_of_le_of_ne hyP.2.2 (Ne.symm hy)

private lemma floerTailJet_unique {n k : ℕ} {δ N : ℝ} {f : PlaneCoord → Fin n → ℝ}
    {G G' : Fin n → ℕ × ℕ → PlaneCoord → ℝ}
    (hG : FloerTailJet k N f G) (hG' : FloerTailJet k N f G') :
    floerTailJetPow k δ N G = floerTailJetPow k δ N G' := by
  unfold floerTailJetPow
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun ab hab => ?_
  have hae_s : G i ab =ᵐ[volume.restrict (endStrip N)] G' i ab :=
    ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap.word_unique
      (isOpen_endStrip' N) (chartDirectionWord ab) _ _ _ (hG i ab hab).1 (hG' i ab hab).1
  have hae_p : G i ab =ᵐ[volume.restrict (endPeriod N)] G' i ab :=
    ae_mono (endPeriod_ae_le_endStrip N) hae_s
  refine lintegral_congr_ae ?_
  filter_upwards [hae_p] with y hy
  rw [hy]

private lemma floerTailNorm_eq_jet {n k : ℕ} {δ N : ℝ} {f : PlaneCoord → Fin n → ℝ}
    {G : Fin n → ℕ × ℕ → PlaneCoord → ℝ} (hG : FloerTailJet k N f G) :
    floerTailNorm k δ N f = ((floerTailJetPow k δ N G) ^ (1 / 2 : ℝ)).toReal := by
  unfold floerTailNorm
  have hinf : (⨅ (G' : Fin n → ℕ × ℕ → PlaneCoord → ℝ) (_ : FloerTailJet k N f G'),
      floerTailJetPow k δ N G') = floerTailJetPow k δ N G := by
    refine le_antisymm (iInf₂_le G hG) ?_
    refine le_iInf₂ fun G' hG' => (floerTailJet_unique hG hG').le
  rw [hinf]

private lemma floerTailNorm_nonneg {n k : ℕ} {δ N : ℝ} {f : PlaneCoord → Fin n → ℝ} :
    0 ≤ floerTailNorm k δ N f :=
  ENNReal.toReal_nonneg

private lemma setIntegral_sq_le_chartSobolevNorm_sq {U : Set PlaneCoord} {k : ℕ}
    {f : PlaneCoord → ℝ} (hf : IsChartSobolev U k 2 f) :
    ∫ y in U, (f y) ^ 2 ≤ (chartSobolevNorm U k 2 f) ^ 2 := by
  obtain ⟨G₀, hG₀⟩ := hf
  have h00 : (0, 0) ∈ chartMultiIndices k := by simp [chartMultiIndices]
  have hfin0 : chartJetNormPow U k 2 G₀ < ⊤ := by
    unfold chartJetNormPow
    refine ENNReal.sum_lt_top.2 fun ab hab => ?_
    have hlp := (hG₀ ab hab).2.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) ENNReal.ofNat_ne_top] at hlp
    have hpow := ENNReal.rpow_lt_top_of_nonneg (y := (2 : ℝ)) (by norm_num) hlp.ne
    rw [← ENNReal.rpow_mul, ENNReal.toReal_ofNat,
      one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one] at hpow
    simpa [ENNReal.toReal_ofNat] using hpow
  have hpow_lt : chartSobolevNormPow U k 2 f < ⊤ :=
    lt_of_le_of_lt (iInf₂_le G₀ hG₀) hfin0
  have hle_lint : (∫⁻ y in U, ENNReal.ofReal ((f y) ^ 2)) ≤ chartSobolevNormPow U k 2 f := by
    refine le_iInf₂ fun G hG => ?_
    have hae : f =ᵐ[volume.restrict U] G (0, 0) := (hG (0, 0) h00).1
    have hcongr : (∫⁻ y in U, ENNReal.ofReal ((f y) ^ 2)) =
        ∫⁻ y in U, (‖G (0, 0) y‖₊ : ℝ≥0∞) ^ (2 : ℝ≥0∞).toReal := by
      refine lintegral_congr_ae (hae.mono fun y hy => ?_)
      dsimp only at hy ⊢
      rw [hy, ENNReal.toReal_ofNat, ENNReal.rpow_two,
        ENNReal.ofReal_eq_coe_nnreal (sq_nonneg _), ← ENNReal.coe_pow]
      congr 1
      ext; simp [Real.norm_eq_abs, sq_abs]
    rw [hcongr]
    unfold chartJetNormPow
    exact Finset.single_le_sum
      (f := fun ab => ∫⁻ x in U, (‖G ab x‖₊ : ℝ≥0∞) ^ (2 : ℝ≥0∞).toReal)
      (fun _ _ => zero_le _) h00
  have hm_f : AEStronglyMeasurable (fun y => (f y) ^ 2) (volume.restrict U) :=
    ((hG₀ (0, 0) h00).2.aestronglyMeasurable.congr (hG₀ (0, 0) h00).1.symm).pow 2
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _) hm_f]
  have hsq_eq : (chartSobolevNorm U k 2 f) ^ 2 = (chartSobolevNormPow U k 2 f).toReal := by
    unfold chartSobolevNorm chartSobolevENorm
    rw [← ENNReal.toReal_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ENNReal.toReal_ofNat]
    norm_num
  rw [hsq_eq]
  exact ENNReal.toReal_mono hpow_lt.ne hle_lint

private lemma setIntegral_sq_le_floerTailNorm_sq {n k : ℕ} {δ N M : ℝ}
    (hδ : 0 ≤ δ) (hN : 0 ≤ N) (hNM : N ≤ M)
    {f : PlaneCoord → Fin n → ℝ} (hf : IsFloerTail k δ N f) (i : Fin n) :
    ∫ y in endPeriod M, (f y i) ^ 2 ≤ (floerTailNorm k δ N f) ^ 2 := by
  obtain ⟨G, hG, hfin⟩ := hf
  have h00 : (0, 0) ∈ chartMultiIndices k := by simp [chartMultiIndices]
  have hsubP : endPeriod M ⊆ endPeriod N := fun y hy => ⟨hy.1, hy.2.1, hNM.trans hy.2.2⟩
  have hae : (fun y => f y i) =ᵐ[volume.restrict (endPeriod M)] G i (0, 0) :=
    ae_mono ((Measure.restrict_mono hsubP le_rfl).trans (endPeriod_ae_le_endStrip N))
      (hG i (0, 0) h00).1
  have hm_f : AEStronglyMeasurable (fun y => (f y i) ^ 2) (volume.restrict (endPeriod M)) :=
    (((hG i (0, 0) h00).2.2.mono_measure
      ((Measure.restrict_mono hsubP le_rfl).trans (endPeriod_ae_le_endStrip N))).congr hae.symm).pow 2
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _) hm_f]
  have hle : (∫⁻ y in endPeriod M, ENNReal.ofReal ((f y i) ^ 2)) ≤ floerTailJetPow k δ N G := by
    calc (∫⁻ y in endPeriod M, ENNReal.ofReal ((f y i) ^ 2))
        = ∫⁻ y in endPeriod M, ENNReal.ofReal ((G i (0, 0) y) ^ 2) :=
          lintegral_congr_ae (hae.mono fun y hy => by dsimp only at hy ⊢; rw [hy])
      _ ≤ ∫⁻ y in endPeriod M, ENNReal.ofReal ((G i (0, 0) y) ^ 2 * Real.exp (2 * δ * y 1)) := by
          refine setLIntegral_mono' (measurableSet_endPeriod' M) fun y hy => ?_
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : 1 ≤ Real.exp (2 * δ * y 1) := Real.one_le_exp (by nlinarith [hN.trans (hNM.trans hy.2.2)])
          nlinarith [sq_nonneg (G i (0, 0) y)]
      _ ≤ ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i (0, 0) y) ^ 2 * Real.exp (2 * δ * y 1)) :=
          lintegral_mono_set hsubP
      _ ≤ floerTailJetPow k δ N G := by
          have h1 := Finset.single_le_sum
            (f := fun ab => ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1)))
            (fun _ _ => zero_le _) h00
          have h2 := Finset.single_le_sum
            (f := fun i' => ∑ ab ∈ chartMultiIndices k,
              ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i' ab y) ^ 2 * Real.exp (2 * δ * y 1)))
            (fun _ _ => zero_le _) (Finset.mem_univ i)
          exact h1.trans h2
  have hsq : (floerTailNorm k δ N f) ^ 2 = (floerTailJetPow k δ N G).toReal := by
    rw [floerTailNorm_eq_jet hG, ← ENNReal.toReal_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [hsq]
  exact ENNReal.toReal_mono hfin.ne hle

/-- On any fixed `FloerModelledDatum`, the canonical squared `L²` norm is bounded by a constant
multiple of the squared Banach norm `‖w‖ ^ 2`. -/
private lemma exists_floerL2NormSq_bound
    {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m : FloerModelledDatum T p q k δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : m.W, floerL2NormSq m w ≤ C * ‖w‖ ^ 2 := by
  letI := T.σ.manifold
  letI := T.σ.finite
  letI : T.I.Boundaryless := ⟨T.boundaryless⟩
  let F := m.stage.includeData.1.raw
  obtain ⟨ρt, hρt_pos, hρt⟩ :=
    ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue.exists_tube_ball
      (m.src.choice.tube true)
  obtain ⟨ρf, hρf_pos, hρf⟩ :=
    ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue.exists_tube_ball
      (m.src.choice.tube false)
  obtain ⟨Nt, -, hNt⟩ :=
    ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue.exists_end_log_small
      m.stage.map true (m.src.choice.tube true) hρt_pos
  obtain ⟨Nf, -, hNf⟩ :=
    ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue.exists_end_log_small
      m.stage.map false (m.src.choice.tube false) hρf_pos
  let M₀ : ℝ := max (max m.src.choice.cut (m.R : ℝ)) (max Nt Nf)
  obtain ⟨c', hc'⟩ :=
    ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage.exists_largeCut_choice
      m.src.choice M₀
  let M : ℝ := c'.cut
  have hM_cut : m.src.choice.cut ≤ M :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hc')
  have hM_R : (m.R : ℝ) ≤ M :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hc')
  have hM_Nt : Nt ≤ M :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hc')
  have hM_Nf : Nf ≤ M :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hc')
  -- Equivalent Banach model for `c'`
  obtain ⟨W', _, _, _, m', hm'_choice⟩ :=
    ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels.proved.1
      m.stage.includeData.1 c'
  obtain ⟨e, he_comp, _⟩ :=
    ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels.proved.2.2.1
      m.stage.includeData.1 m.W W' m.src m'
  -- Uniform patch bounds on `c'.patch j`
  have hpatch_bd : ∀ j : Fin c'.m, ∃ Cp : ℝ, 0 ≤ Cp ∧
      ∀ (w : m.W) (ξ : FloerAlong F), m.src.rel w ξ →
        ∫⁻ y in (c'.patch j).region,
          ENNReal.ofReal (F.floerMetric (y 1) (floerPoint m.stage.map y) (ξ y) (ξ y)) ≤
        ENNReal.ofReal (Cp * (c'.sourceNorm ξ) ^ 2) := by
    intro j
    let P := c'.patch j
    let u_coord : PlaneCoord → T.E := fun y => F.localChart P.base (F.liftMap y)
    have hu_cont : ContinuousOn u_coord (closure P.region) := by
      have hl : Continuous F.liftMap := Tube.outward_cont F.map true
      exact (continuousOn_extChartAt P.base).comp hl.continuousOn (fun y hy => by
        simpa [extChartAt_source] using P.inPatch hy)
    let Gmat : Fin P.dim → Fin P.dim → PlaneCoord → ℝ := fun a b y =>
      gAt F (y 1) P.base (u_coord y)
        (P.frame.symm (Pi.single a 1)) (P.frame.symm (Pi.single b 1))
    have hG_bd : ∀ a b : Fin P.dim, ∃ Cab : ℝ, 0 ≤ Cab ∧ ∀ y ∈ P.region, |Gmat a b y| ≤ Cab := by
      intro a b
      have hcont : ContinuousOn (Gmat a b) (closure P.region) :=
        ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue.continuousOn_gAt_scalar
          F P.base (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.continuousOn
          hu_cont continuousOn_const continuousOn_const
          fun y hy => (F.localChart P.base).map_source (P.inPatch hy)
      obtain ⟨B, hB⟩ := P.isCompact_closure.exists_bound_of_continuousOn hcont
      refine ⟨max B 0, le_max_right _ _, fun y hy => ?_⟩
      have h1 : |Gmat a b y| ≤ B := by simpa only [Real.norm_eq_abs] using hB y (subset_closure hy)
      exact h1.trans (le_max_left _ _)
    choose Cab hCab_nn hCab using hG_bd
    set Cmax : ℝ := ∑ a : Fin P.dim, ∑ b : Fin P.dim, Cab a b
    have hCmax_nn : 0 ≤ Cmax :=
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hCab_nn a b
    refine ⟨2 * Cmax, by positivity, fun w ξ hξ => ?_⟩
    have hξc' : ξ ∈ c'.sourceCarrier := by
      have h1 := m'.isRealization.rep_mem (e w) ξ (he_comp w ξ hξ)
      rwa [hm'_choice] at h1
    have hsob : IsChartSobolevVec P.region k 2 (P.expr ξ) := hξc'.2.1 P
    have hpw : ∀ y ∈ P.region,
        F.floerMetric (y 1) (floerPoint m.stage.map y) (ξ y) (ξ y) ≤
          ∑ a : Fin P.dim, ∑ b : Fin P.dim,
            Cab a b * ((P.expr ξ y a) ^ 2 + (P.expr ξ y b) ^ 2) := by
      intro y hy
      have hsrc : F.liftMap y ∈ (F.localChart P.base).source := P.inPatch (subset_closure hy)
      have htar : u_coord y ∈ (F.localChart P.base).target := (F.localChart P.base).map_source hsrc
      have hleft : (F.localChart P.base).symm (u_coord y) = F.liftMap y :=
        (F.localChart P.base).left_inv hsrc
      have hfrom : F.fromCoords P.base (u_coord y) (P.frame.symm (P.expr ξ y)) = ξ y := by
        simp only [FloerPatch.expr, ContinuousLinearEquiv.symm_apply_apply]
        exact fromCoords_toCoords F P.base
          (by simpa [extChartAt_source] using hsrc) (ξ y)
      have hv_exp : P.frame.symm (P.expr ξ y) =
          ∑ a : Fin P.dim, P.expr ξ y a • P.frame.symm (Pi.single a 1) := by
        have h1 : P.expr ξ y = ∑ a : Fin P.dim, P.expr ξ y a • (Pi.single a (1 : ℝ) : Fin P.dim → ℝ) := by
          ext i; simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [h1]
        simp only [map_sum, _root_.map_smul]
      have heq : F.floerMetric (y 1) (floerPoint m.stage.map y) (ξ y) (ξ y) =
          ∑ a : Fin P.dim, ∑ b : Fin P.dim, Gmat a b y * P.expr ξ y a * P.expr ξ y b := by
        have h1 : F.floerMetric (y 1) (F.liftMap y) (ξ y) (ξ y) =
            gAt F (y 1) P.base (u_coord y)
              (P.frame.symm (P.expr ξ y)) (P.frame.symm (P.expr ξ y)) := by
          rw [← metricAt_eq F (y 1) P.base htar,
            FloerCylinderInput.metricAt, hfrom, hleft]
        change F.floerMetric (y 1) (F.liftMap y) (ξ y) (ξ y) = _
        rw [h1, hv_exp]
        simp only [map_sum, _root_.map_smul, ContinuousLinearMap.sum_apply,
          ContinuousLinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        dsimp only [Gmat]; ring
      rw [heq]
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
      have h1 : Gmat a b y * P.expr ξ y a * P.expr ξ y b ≤
          |Gmat a b y| * (|P.expr ξ y a| * |P.expr ξ y b|) := by
        calc Gmat a b y * P.expr ξ y a * P.expr ξ y b
            ≤ |Gmat a b y * P.expr ξ y a * P.expr ξ y b| := le_abs_self _
          _ = |Gmat a b y| * (|P.expr ξ y a| * |P.expr ξ y b|) := by simp [abs_mul, mul_assoc]
      have h2 : |P.expr ξ y a| * |P.expr ξ y b| ≤ (P.expr ξ y a) ^ 2 + (P.expr ξ y b) ^ 2 := by
        nlinarith [sq_nonneg (|P.expr ξ y a| - |P.expr ξ y b|), sq_abs (P.expr ξ y a),
          sq_abs (P.expr ξ y b)]
      exact h1.trans (mul_le_mul (hCab a b y hy) h2 (by positivity) (hCab_nn a b))
    have hcomp_sq : ∀ a : Fin P.dim,
        (∫⁻ y in P.region, ENNReal.ofReal ((P.expr ξ y a) ^ 2)) ≤
          ENNReal.ofReal ((c'.sourceNorm ξ) ^ 2) := by
      intro a
      have h1 := setIntegral_sq_le_chartSobolevNorm_sq (hsob a)
      have hnorm_le : chartSobolevNorm P.region k 2 (fun y => P.expr ξ y a) ≤ c'.sourceNorm ξ := by
        have hstep1 : chartSobolevNorm P.region k 2 (fun y => P.expr ξ y a) ≤
            chartSobolevNormVec P.region k 2 (P.expr ξ) :=
          Finset.single_le_sum (f := fun i : Fin P.dim => chartSobolevNorm P.region k 2 (fun y => P.expr ξ y i))
            (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ a)
        have hstep2 : chartSobolevNormVec P.region k 2 (P.expr ξ) ≤
            ∑ j' : Fin c'.m, chartSobolevNormVec (c'.patch j').region k 2 ((c'.patch j').expr ξ) :=
          Finset.single_le_sum (f := fun j' : Fin c'.m => chartSobolevNormVec (c'.patch j').region k 2 ((c'.patch j').expr ξ))
            (fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
            (Finset.mem_univ j)
        have hstep3 : 0 ≤ ∑ b : Bool, floerTailNorm k δ c'.cut (F.tubeExpr b (c'.tube b) ξ) :=
          Finset.sum_nonneg fun _ _ => floerTailNorm_nonneg
        change _ ≤ (∑ j' : Fin c'.m, chartSobolevNormVec (c'.patch j').region k 2 ((c'.patch j').expr ξ)) +
          ∑ b : Bool, floerTailNorm k δ c'.cut (F.tubeExpr b (c'.tube b) ξ)
        linarith
      have hsq_le : (∫ y in P.region, (P.expr ξ y a) ^ 2) ≤ (c'.sourceNorm ξ) ^ 2 :=
        h1.trans (pow_le_pow_left₀ ENNReal.toReal_nonneg hnorm_le 2)
      obtain ⟨Ga, hGa⟩ := hsob a
      have h00 : (0, 0) ∈ chartMultiIndices k := by simp [chartMultiIndices]
      have hma : AEStronglyMeasurable (fun y => (P.expr ξ y a) ^ 2) (volume.restrict P.region) :=
        ((hGa (0, 0) h00).2.aestronglyMeasurable.congr (hGa (0, 0) h00).1.symm).pow 2
      have hlt : (∫⁻ y in P.region, ENNReal.ofReal ((P.expr ξ y a) ^ 2)) < ⊤ := by
        have hlp := (hGa (0, 0) h00).2.eLpNorm_lt_top
        rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) ENNReal.ofNat_ne_top] at hlp
        have hpow := ENNReal.rpow_lt_top_of_nonneg (y := (2 : ℝ)) (by norm_num) hlp.ne
        rw [← ENNReal.rpow_mul, ENNReal.toReal_ofNat,
          one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one] at hpow
        refine lt_of_le_of_lt ?_ hpow
        refine lintegral_mono_ae ((hGa (0, 0) h00).1.mono fun y hy => ?_)
        dsimp only at hy ⊢
        rw [hy, ENNReal.rpow_two, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _) hma] at hsq_le
      rw [← ENNReal.ofReal_toReal hlt.ne]
      exact ENNReal.ofReal_le_ofReal hsq_le
    calc ∫⁻ y in P.region,
            ENNReal.ofReal (F.floerMetric (y 1) (floerPoint m.stage.map y) (ξ y) (ξ y))
        ≤ ∫⁻ y in P.region, ∑ a : Fin P.dim, ∑ b : Fin P.dim,
            ENNReal.ofReal (Cab a b) *
              (ENNReal.ofReal ((P.expr ξ y a) ^ 2) + ENNReal.ofReal ((P.expr ξ y b) ^ 2)) := by
          refine setLIntegral_mono' P.isOpen_region.measurableSet fun y hy => ?_
          calc ENNReal.ofReal (F.floerMetric (y 1) (floerPoint m.stage.map y) (ξ y) (ξ y))
              ≤ ENNReal.ofReal (∑ a : Fin P.dim, ∑ b : Fin P.dim,
                  Cab a b * ((P.expr ξ y a) ^ 2 + (P.expr ξ y b) ^ 2)) :=
                ENNReal.ofReal_le_ofReal (hpw y hy)
            _ = ∑ a : Fin P.dim, ∑ b : Fin P.dim,
                  ENNReal.ofReal (Cab a b) *
                    (ENNReal.ofReal ((P.expr ξ y a) ^ 2) + ENNReal.ofReal ((P.expr ξ y b) ^ 2)) := by
                rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ =>
                  mul_nonneg (hCab_nn _ _) (by positivity))]
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ =>
                  mul_nonneg (hCab_nn _ _) (by positivity))]
                refine Finset.sum_congr rfl fun b _ => ?_
                rw [ENNReal.ofReal_mul (hCab_nn a b), ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
      _ ≤ ∑ a : Fin P.dim, ∑ b : Fin P.dim,
            ENNReal.ofReal (Cab a b) *
              (ENNReal.ofReal ((c'.sourceNorm ξ) ^ 2) + ENNReal.ofReal ((c'.sourceNorm ξ) ^ 2)) := by
          have hm_comp : ∀ a : Fin P.dim,
              AEMeasurable (fun y => ENNReal.ofReal ((P.expr ξ y a) ^ 2)) (volume.restrict P.region) := by
            intro a
            obtain ⟨Ga, hGa⟩ := hsob a
            have h00 : (0, 0) ∈ chartMultiIndices k := by simp [chartMultiIndices]
            exact (((hGa (0, 0) h00).2.aestronglyMeasurable.congr (hGa (0, 0) h00).1.symm).pow 2).aemeasurable.ennreal_ofReal
          rw [lintegral_finset_sum' _ (fun a _ => Finset.aemeasurable_sum _ fun b _ =>
            ((hm_comp a).add (hm_comp b)).const_mul _)]
          refine Finset.sum_le_sum fun a _ => ?_
          rw [lintegral_finset_sum' _ (fun b _ => ((hm_comp a).add (hm_comp b)).const_mul _)]
          refine Finset.sum_le_sum fun b _ => ?_
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_add_left' (hm_comp a)]
          exact mul_le_mul_left' (add_le_add (hcomp_sq a) (hcomp_sq b)) _
      _ = ENNReal.ofReal (2 * Cmax * (c'.sourceNorm ξ) ^ 2) := by
          have h1 : ENNReal.ofReal ((c'.sourceNorm ξ) ^ 2) + ENNReal.ofReal ((c'.sourceNorm ξ) ^ 2) =
              ENNReal.ofReal (2 * (c'.sourceNorm ξ) ^ 2) := by
            rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]; congr 1; ring
          simp_rw [h1, ← Finset.sum_mul]
          have h2 : (∑ a : Fin P.dim, ∑ b : Fin P.dim, ENNReal.ofReal (Cab a b)) =
              ENNReal.ofReal Cmax := by
            dsimp only [Cmax]
            rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => hCab_nn _ _)]
            exact Finset.sum_congr rfl fun a _ =>
              (ENNReal.ofReal_sum_of_nonneg fun _ _ => hCab_nn _ _).symm
          rw [h2, ← ENNReal.ofReal_mul hCmax_nn]
          congr 1; ring
  choose Cp hCp_nn hCp using hpatch_bd
  -- Uniform end bounds for `b = true` and `b = false`
  have hend_bd : ∀ b : Bool, ∃ Ce : ℝ, 0 ≤ Ce ∧
      ∀ (w : m.W) (ξ : FloerAlong F), m.src.rel w ξ →
        ∫⁻ y in (if b then endPeriod M else {y ∈ stripSet | y 1 ≤ -M}),
          ENNReal.ofReal (F.floerMetric (y 1) (floerPoint m.stage.map y) (ξ y) (ξ y)) ≤
        ENNReal.ofReal (Ce * ‖w‖ ^ 2) := by
    intro b
    let A := m.src.choice.tube b
    let s₀ : ℝ := if b then (m.R : ℝ) else -(m.R : ℝ)
    let ρ : ℝ := if b then ρt else ρf
    have hρ : ∀ t v, ‖v‖ ≤ ρ → v ∈ A.dom t := by
      cases b with
      | true => exact hρt
      | false => exact hρf
    have hsmall : ∀ (t : FloerTime) (r : ℝ), M ≤ r →
        m.stage.map.u (t, if b then r else -r) ∈ A.image t ∧
        ‖A.log t (m.stage.map.u (t, if b then r else -r))‖ ≤ ρ / 2 := by
      intro t r hr
      cases b with
      | true => exact hNt t r (hM_Nt.trans hr)
      | false => exact hNf t r (hM_Nf.trans hr)
    let Kset : Set (ℝ × (Fin A.n → ℝ)) := Set.Icc 0 1 ×ˢ closedBall 0 ρ
    have hK_comp : IsCompact Kset := isCompact_Icc.prod (isCompact_closedBall 0 ρ)
    have hK_sub : Kset ⊆ {z : ℝ × (Fin A.n → ℝ) | z.2 ∈ A.dom (z.1 : FloerTime)} := by
      rintro ⟨t, v⟩ ⟨_, hv⟩; exact hρ _ v (by simpa [mem_closedBall_zero_iff] using hv)
    have hE_bd : ∀ i j : Fin A.n, ∃ Cij : ℝ, 0 ≤ Cij ∧
        ∀ z ∈ Kset, |ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue.tubeMetricEntry F A s₀ i j z| ≤ Cij := by
      intro i j
      obtain ⟨B, hB⟩ := hK_comp.exists_bound_of_continuousOn
        ((ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue.continuousOn_tubeMetricEntry
          F A s₀ i j).mono hK_sub)
      refine ⟨max B 0, le_max_right _ _, fun z hz => ?_⟩
      have h1 : |ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue.tubeMetricEntry F A s₀ i j z| ≤ B := by
        simpa only [Real.norm_eq_abs] using hB z hz
      exact h1.trans (le_max_left _ _)
    choose Cij hCij_nn hCij using hE_bd
    set Cmax : ℝ := ∑ i : Fin A.n, ∑ j : Fin A.n, Cij i j
    have hCmax_nn : 0 ≤ Cmax :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hCij_nn i j
    refine ⟨2 * Cmax, by positivity, fun w ξ hξ => ?_⟩
    have hξc : ξ ∈ m.src.choice.sourceCarrier := m.src.isRealization.rep_mem w ξ hξ
    have hδ0 : 0 ≤ δ := m.stage.small.2.1.le
    have htail_sq : ∀ i : Fin A.n,
        (∫⁻ y in endPeriod M, ENNReal.ofReal ((F.tubeExpr b A ξ y i) ^ 2)) ≤
          ENNReal.ofReal (‖w‖ ^ 2) := by
      intro i
      have h1 := setIntegral_sq_le_floerTailNorm_sq hδ0 m.src.choice.zero_le_cut hM_cut (hξc.2.2 b) i
      have hnorm_le : floerTailNorm k δ m.src.choice.cut (F.tubeExpr b A ξ) ≤ ‖w‖ := by
        rw [m.src.isRealization.norm_rep w ξ hξ]
        change _ ≤ (∑ j : Fin m.src.choice.m,
            chartSobolevNormVec (m.src.choice.patch j).region k 2 ((m.src.choice.patch j).expr ξ)) +
          ∑ b' : Bool, floerTailNorm k δ m.src.choice.cut (F.tubeExpr b' (m.src.choice.tube b') ξ)
        have h1' : 0 ≤ ∑ j : Fin m.src.choice.m,
            chartSobolevNormVec (m.src.choice.patch j).region k 2 ((m.src.choice.patch j).expr ξ) :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
        have h2' : floerTailNorm k δ m.src.choice.cut (F.tubeExpr b A ξ) ≤
            ∑ b' : Bool, floerTailNorm k δ m.src.choice.cut (F.tubeExpr b' (m.src.choice.tube b') ξ) :=
          Finset.single_le_sum (f := fun b' : Bool =>
            floerTailNorm k δ m.src.choice.cut (F.tubeExpr b' (m.src.choice.tube b') ξ))
            (fun _ _ => floerTailNorm_nonneg) (Finset.mem_univ b)
        linarith
      have hsq_le : (∫ y in endPeriod M, (F.tubeExpr b A ξ y i) ^ 2) ≤ ‖w‖ ^ 2 :=
        h1.trans (pow_le_pow_left₀ floerTailNorm_nonneg hnorm_le 2)
      obtain ⟨G, hG, hfin⟩ := hξc.2.2 b
      have h00 : (0, 0) ∈ chartMultiIndices k := by simp [chartMultiIndices]
      have hsubP : endPeriod M ⊆ endPeriod m.src.choice.cut := fun y hy => ⟨hy.1, hy.2.1, hM_cut.trans hy.2.2⟩
      have hae : (fun y => F.tubeExpr b A ξ y i) =ᵐ[volume.restrict (endPeriod M)] G i (0, 0) :=
        ae_mono ((Measure.restrict_mono hsubP le_rfl).trans (endPeriod_ae_le_endStrip _))
          (hG i (0, 0) h00).1
      have hmi : AEStronglyMeasurable (fun y => (F.tubeExpr b A ξ y i) ^ 2) (volume.restrict (endPeriod M)) :=
        (((hG i (0, 0) h00).2.2.mono_measure
          ((Measure.restrict_mono hsubP le_rfl).trans (endPeriod_ae_le_endStrip _))).congr hae.symm).pow 2
      have hlt : (∫⁻ y in endPeriod M, ENNReal.ofReal ((F.tubeExpr b A ξ y i) ^ 2)) < ⊤ := by
        calc ∫⁻ y in endPeriod M, ENNReal.ofReal ((F.tubeExpr b A ξ y i) ^ 2)
            = ∫⁻ y in endPeriod M, ENNReal.ofReal ((G i (0, 0) y) ^ 2) :=
              lintegral_congr_ae (hae.mono fun y hy => by dsimp only at hy ⊢; rw [hy])
          _ ≤ ∫⁻ y in endPeriod M, ENNReal.ofReal ((G i (0, 0) y) ^ 2 * Real.exp (2 * δ * y 1)) := by
              refine setLIntegral_mono' (measurableSet_endPeriod' M) fun y hy =>
                ENNReal.ofReal_le_ofReal ?_
              have h1' : 1 ≤ Real.exp (2 * δ * y 1) :=
                Real.one_le_exp (by nlinarith [m.src.choice.zero_le_cut.trans (hM_cut.trans hy.2.2)])
              nlinarith [sq_nonneg (G i (0, 0) y)]
          _ ≤ ∫⁻ y in endPeriod m.src.choice.cut,
                ENNReal.ofReal ((G i (0, 0) y) ^ 2 * Real.exp (2 * δ * y 1)) :=
              lintegral_mono_set hsubP
          _ < ⊤ := by
              have h1' := Finset.single_le_sum
                (f := fun ab => ∫⁻ y in endPeriod m.src.choice.cut,
                  ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1)))
                (fun _ _ => zero_le _) h00
              have h2' := Finset.single_le_sum
                (f := fun i' => ∑ ab ∈ chartMultiIndices k,
                  ∫⁻ y in endPeriod m.src.choice.cut,
                    ENNReal.ofReal ((G i' ab y) ^ 2 * Real.exp (2 * δ * y 1)))
                (fun _ _ => zero_le _) (Finset.mem_univ i)
              exact lt_of_le_of_lt (h1'.trans h2') hfin
      rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _) hmi] at hsq_le
      rw [← ENNReal.ofReal_toReal hlt.ne]
      exact ENNReal.ofReal_le_ofReal hsq_le
    -- Change of variables on `b = false` reduces both ends to `endPeriod M`
    have hlhs_eq : (∫⁻ y in (if b then endPeriod M else {y ∈ stripSet | y 1 ≤ -M}),
          ENNReal.ofReal (F.floerMetric (y 1) (floerPoint m.stage.map y) (ξ y) (ξ y))) =
        ∫⁻ y in endPeriod M,
          ENNReal.ofReal (F.floerMetric ((reflectAt b y) 1)
            (floerPoint m.stage.map (reflectAt b y)) (ξ (reflectAt b y)) (ξ (reflectAt b y))) := by
      cases b with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        let refIso := ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.reflIso false
        have href_eq : ∀ y : PlaneCoord, refIso y = reflectAt false y := fun y => by
          ext i; fin_cases i <;>
            simp [refIso, ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.reflIso,
              Tube.refl1, reflectAt, planeDir]; ring
        have hpre : refIso ⁻¹' {y ∈ stripSet | y 1 ≤ -M} = endPeriod M := by
          ext y
          have h0 : (refIso y) 0 = y 0 := by rw [href_eq]; simp [reflectAt, planeDir]
          have h1 : (refIso y) 1 = -(y 1) := by rw [href_eq]; simp [reflectAt, planeDir]; ring
          simp only [Set.mem_preimage, endPeriod, stripSet, Set.mem_setOf_eq, h0, h1]
          exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, by linarith⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, by linarith⟩⟩
        have hres := refIso.measurePreserving.restrict_preimage_emb
          refIso.toHomeomorph.measurableEmbedding {y ∈ stripSet | y 1 ≤ -M}
        rw [hpre] at hres
        rw [← hres.lintegral_comp_emb refIso.toHomeomorph.measurableEmbedding]
        exact lintegral_congr fun y => congrArg ENNReal.ofReal
          (congrArg (fun z : PlaneCoord =>
            F.floerMetric (z 1) (floerPoint m.stage.map z) (ξ z) (ξ z)) (href_eq y))
    rw [hlhs_eq]
    have hpw : ∀ y ∈ endPeriod M,
        F.floerMetric ((reflectAt b y) 1) (floerPoint m.stage.map (reflectAt b y))
          (ξ (reflectAt b y)) (ξ (reflectAt b y)) ≤
        ∑ i : Fin A.n, ∑ j : Fin A.n,
          Cij i j * ((F.tubeExpr b A ξ y i) ^ 2 + (F.tubeExpr b A ξ y j) ^ 2) := by
      intro y hy
      have him : F.map.outward b y ∈ A.image (y 0 : FloerTime) := (hsmall _ _ hy.2.2).1
      have hlogK : (y 0, F.map.logAt b A y) ∈ Kset := by
        refine ⟨⟨hy.1, hy.2.1.le⟩, ?_⟩
        rw [mem_closedBall_zero_iff]
        have hsm := (hsmall (y 0 : FloerTime) (y 1) hy.2.2).2
        have hρ0 : 0 ≤ ρ := by cases b <;> [exact hρf_pos.le; exact hρt_pos.le]
        exact hsm.trans (by linarith)
      have hJ_const : F.path.J ((reflectAt b y) 1) = F.path.J s₀ := by
        cases b with
        | true =>
          change m.stage.path.J (y 1) = m.stage.path.J (m.R : ℝ)
          rw [(m.stage.right (y 1) (hM_R.trans hy.2.2)).2, (m.stage.right (m.R : ℝ) le_rfl).2]
        | false =>
          have hr : (reflectAt false y) 1 = -(y 1) := by simp [reflectAt, planeDir]; ring
          change m.stage.path.J ((reflectAt false y) 1) = m.stage.path.J (-(m.R : ℝ))
          rw [hr, (m.stage.left (-(y 1)) (neg_le_neg (hM_R.trans hy.2.2))).2,
            (m.stage.left (-(m.R : ℝ)) le_rfl).2]
      have hout_eq : floerPoint m.stage.map (reflectAt b y) = F.map.outward b y := by
        cases b with
        | true => rfl
        | false =>
          simp only [floerPoint, FloerCylinderMap.outward, reflectAt, planeDir,
            Bool.false_eq_true, ↓reduceIte, PiLp.sub_apply, PiLp.smul_apply,
            EuclideanSpace.single_apply, Fin.reduceEq, smul_eq_mul, mul_zero, sub_zero, mul_one]
          congr 2; ring
      have heq : F.floerMetric ((reflectAt b y) 1) (floerPoint m.stage.map (reflectAt b y))
            (ξ (reflectAt b y)) (ξ (reflectAt b y)) =
          ∑ i : Fin A.n, ∑ j : Fin A.n,
            ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue.tubeMetricEntry
              F A s₀ i j (y 0, F.map.logAt b A y) * F.tubeExpr b A ξ y i * F.tubeExpr b A ξ y j := by
        rw [← ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue.floerMetric_tube_expand
          F A s₀ (y 0, F.map.logAt b A y) (F.tubeExpr b A ξ y) (F.tubeExpr b A ξ y)]
        have hexp : A.exp (y 0 : FloerTime) (F.map.logAt b A y) = F.map.outward b y :=
          (A.exp_log _ _ him).2
        have hxi : mfderiv 𝓘(ℝ, Fin A.n → ℝ) F.target.I (A.exp (y 0 : FloerTime)) (F.map.logAt b A y)
            (F.tubeExpr b A ξ y) = ξ (reflectAt b y) := by
          simpa only [FloerCylinderMap.logAt, FloerCylinderInput.tubeExpr] using
            ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue.mfderiv_exp_comp_log
              A (y 0 : FloerTime) him (ξ (reflectAt b y))
        rw [hxi, hexp, ← hout_eq]
        unfold FloerCylinderInput.floerMetric
        rw [hJ_const]
      rw [heq]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      have h1 : ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue.tubeMetricEntry
            F A s₀ i j (y 0, F.map.logAt b A y) * F.tubeExpr b A ξ y i * F.tubeExpr b A ξ y j ≤
          |ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue.tubeMetricEntry
            F A s₀ i j (y 0, F.map.logAt b A y)| * (|F.tubeExpr b A ξ y i| * |F.tubeExpr b A ξ y j|) := by
        calc _ ≤ |ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue.tubeMetricEntry
                F A s₀ i j (y 0, F.map.logAt b A y) * F.tubeExpr b A ξ y i * F.tubeExpr b A ξ y j| :=
              le_abs_self _
          _ = _ := by simp [abs_mul, mul_assoc]
      have h2 : |F.tubeExpr b A ξ y i| * |F.tubeExpr b A ξ y j| ≤
          (F.tubeExpr b A ξ y i) ^ 2 + (F.tubeExpr b A ξ y j) ^ 2 := by
        nlinarith [sq_nonneg (|F.tubeExpr b A ξ y i| - |F.tubeExpr b A ξ y j|),
          sq_abs (F.tubeExpr b A ξ y i), sq_abs (F.tubeExpr b A ξ y j)]
      exact h1.trans (mul_le_mul (hCij i j _ hlogK) h2 (by positivity) (hCij_nn i j))
    have hm_t : ∀ i : Fin A.n,
        AEMeasurable (fun y => ENNReal.ofReal ((F.tubeExpr b A ξ y i) ^ 2))
          (volume.restrict (endPeriod M)) := by
      intro i
      obtain ⟨G, hG, _⟩ := hξc.2.2 b
      have h00 : (0, 0) ∈ chartMultiIndices k := by simp [chartMultiIndices]
      have hsubP : endPeriod M ⊆ endPeriod m.src.choice.cut := fun y hy => ⟨hy.1, hy.2.1, hM_cut.trans hy.2.2⟩
      have hae : (fun y => F.tubeExpr b A ξ y i) =ᵐ[volume.restrict (endPeriod M)] G i (0, 0) :=
        ae_mono ((Measure.restrict_mono hsubP le_rfl).trans (endPeriod_ae_le_endStrip _))
          (hG i (0, 0) h00).1
      exact (((hG i (0, 0) h00).2.2.mono_measure
        ((Measure.restrict_mono hsubP le_rfl).trans (endPeriod_ae_le_endStrip _))).congr hae.symm).pow 2
        |>.aemeasurable.ennreal_ofReal
    calc ∫⁻ y in endPeriod M,
            ENNReal.ofReal (F.floerMetric ((reflectAt b y) 1)
              (floerPoint m.stage.map (reflectAt b y)) (ξ (reflectAt b y)) (ξ (reflectAt b y)))
        ≤ ∫⁻ y in endPeriod M, ∑ i : Fin A.n, ∑ j : Fin A.n,
            ENNReal.ofReal (Cij i j) *
              (ENNReal.ofReal ((F.tubeExpr b A ξ y i) ^ 2) +
                ENNReal.ofReal ((F.tubeExpr b A ξ y j) ^ 2)) := by
          refine setLIntegral_mono' (measurableSet_endPeriod' M) fun y hy => ?_
          calc _ ≤ ENNReal.ofReal (∑ i : Fin A.n, ∑ j : Fin A.n,
                Cij i j * ((F.tubeExpr b A ξ y i) ^ 2 + (F.tubeExpr b A ξ y j) ^ 2)) :=
                ENNReal.ofReal_le_ofReal (hpw y hy)
            _ = _ := by
                rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ =>
                  mul_nonneg (hCij_nn _ _) (by positivity))]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ =>
                  mul_nonneg (hCij_nn _ _) (by positivity))]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [ENNReal.ofReal_mul (hCij_nn i j), ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
      _ ≤ ∑ i : Fin A.n, ∑ j : Fin A.n,
            ENNReal.ofReal (Cij i j) * (ENNReal.ofReal (‖w‖ ^ 2) + ENNReal.ofReal (‖w‖ ^ 2)) := by
          rw [lintegral_finset_sum' _ (fun i _ => Finset.aemeasurable_sum _ fun j _ =>
            ((hm_t i).add (hm_t j)).const_mul _)]
          refine Finset.sum_le_sum fun i _ => ?_
          rw [lintegral_finset_sum' _ (fun j _ => ((hm_t i).add (hm_t j)).const_mul _)]
          refine Finset.sum_le_sum fun j _ => ?_
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left' (hm_t i)]
          exact mul_le_mul_left' (add_le_add (htail_sq i) (htail_sq j)) _
      _ = ENNReal.ofReal (2 * Cmax * ‖w‖ ^ 2) := by
          have h1 : ENNReal.ofReal (‖w‖ ^ 2) + ENNReal.ofReal (‖w‖ ^ 2) =
              ENNReal.ofReal (2 * ‖w‖ ^ 2) := by
            rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]; congr 1; ring
          simp_rw [h1, ← Finset.sum_mul]
          have h2 : (∑ i : Fin A.n, ∑ j : Fin A.n, ENNReal.ofReal (Cij i j)) =
              ENNReal.ofReal Cmax := by
            dsimp only [Cmax]
            rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => hCij_nn _ _)]
            exact Finset.sum_congr rfl fun i _ =>
              (ENNReal.ofReal_sum_of_nonneg fun _ _ => hCij_nn _ _).symm
          rw [h2, ← ENNReal.ofReal_mul hCmax_nn]
          congr 1; ring
  choose Ce hCe_nn hCe using hend_bd
  -- Combine patches and both ends via subadditivity of `lintegral`
  set C_tot : ℝ := (∑ j : Fin c'.m, Cp j) * ‖e.toContinuousLinearMap‖ ^ 2 + Ce true + Ce false
  have hCtot_nn : 0 ≤ C_tot := by
    have hp : 0 ≤ ∑ j : Fin c'.m, Cp j := Finset.sum_nonneg fun j _ => hCp_nn j
    have h1 := hCe_nn true; have h2 := hCe_nn false
    dsimp only [C_tot]; positivity
  refine ⟨C_tot, hCtot_nn, fun w => ?_⟩
  let ξ := Classical.choose (m.src.isRealization.exists_rep w)
  have hξ : m.src.rel w ξ := Classical.choose_spec (m.src.isRealization.exists_rep w)
  have hnorm_c' : c'.sourceNorm ξ ≤ ‖e.toContinuousLinearMap‖ * ‖w‖ := by
    have h1 := m'.isRealization.norm_rep (e w) ξ (he_comp w ξ hξ)
    rw [hm'_choice] at h1
    rw [← h1]
    exact e.toContinuousLinearMap.le_opNorm w
  have hint := floerMetric_integrableOn m w w ξ ξ hξ hξ
  have hsub : stripSet ⊆
      (⋃ j : Fin c'.m, (c'.patch j).region) ∪ endPeriod M ∪ {y ∈ stripSet | y 1 ≤ -M} := by
    intro y hy
    by_cases h1 : M ≤ y 1
    · exact Or.inl (Or.inr ⟨hy.1, hy.2, h1⟩)
    · by_cases h2 : y 1 ≤ -M
      · exact Or.inr ⟨hy, h2⟩
      · exact Or.inl (Or.inl (c'.covers ⟨hy.1, hy.2.le, abs_le.2 ⟨by linarith, by linarith⟩⟩))
  have hlint_le :
      (∫⁻ y in stripSet,
        ENNReal.ofReal (F.floerMetric (y 1) (floerPoint m.stage.map y) (ξ y) (ξ y))) ≤
      ENNReal.ofReal (C_tot * ‖w‖ ^ 2) := by
    let g : PlaneCoord → ℝ≥0∞ :=
      fun y => ENNReal.ofReal (F.floerMetric (y 1) (floerPoint m.stage.map y) (ξ y) (ξ y))
    have h1 : (∫⁻ y in stripSet, g y) ≤
        (∫⁻ y in ⋃ j : Fin c'.m, (c'.patch j).region, g y) +
        (∫⁻ y in endPeriod M, g y) +
        (∫⁻ y in {y ∈ stripSet | y 1 ≤ -M}, g y) := by
      calc (∫⁻ y in stripSet, g y)
          ≤ ∫⁻ y in (⋃ j : Fin c'.m, (c'.patch j).region) ∪ endPeriod M ∪ {y ∈ stripSet | y 1 ≤ -M}, g y :=
            lintegral_mono_set hsub
        _ ≤ (∫⁻ y in (⋃ j : Fin c'.m, (c'.patch j).region) ∪ endPeriod M, g y) +
              (∫⁻ y in {y ∈ stripSet | y 1 ≤ -M}, g y) := lintegral_union_le _ _ _
        _ ≤ (∫⁻ y in ⋃ j : Fin c'.m, (c'.patch j).region, g y) +
              (∫⁻ y in endPeriod M, g y) +
              (∫⁻ y in {y ∈ stripSet | y 1 ≤ -M}, g y) :=
            add_le_add_right (lintegral_union_le _ _ _) _
    have hpatch_sum : (∫⁻ y in ⋃ j : Fin c'.m, (c'.patch j).region, g y) ≤
        ∑ j : Fin c'.m, ∫⁻ y in (c'.patch j).region, g y := by
      have hU : (⋃ j : Fin c'.m, (c'.patch j).region) =
          ⋃ j ∈ (Finset.univ : Finset (Fin c'.m)), (c'.patch j).region := by ext y; simp
      rw [hU]
      have hind : ∀ s : Finset (Fin c'.m),
          (∫⁻ y in ⋃ j ∈ s, (c'.patch j).region, g y) ≤
            ∑ j ∈ s, ∫⁻ y in (c'.patch j).region, g y := by
        intro s
        induction s using Finset.induction with
        | empty => simp
        | @insert j s hj ih =>
          rw [Finset.set_biUnion_insert, Finset.sum_insert hj]
          exact (lintegral_union_le _ _ _).trans (add_le_add_left ih _)
      exact hind Finset.univ
    have hpatches_le : (∑ j : Fin c'.m, ∫⁻ y in (c'.patch j).region, g y) ≤
        ENNReal.ofReal (((∑ j : Fin c'.m, Cp j) * ‖e.toContinuousLinearMap‖ ^ 2) * ‖w‖ ^ 2) := by
      calc ∑ j : Fin c'.m, ∫⁻ y in (c'.patch j).region, g y
          ≤ ∑ j : Fin c'.m, ENNReal.ofReal (Cp j * (c'.sourceNorm ξ) ^ 2) :=
            Finset.sum_le_sum fun j _ => hCp j w ξ hξ
        _ = ENNReal.ofReal (∑ j : Fin c'.m, Cp j * (c'.sourceNorm ξ) ^ 2) :=
            (ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (hCp_nn j) (sq_nonneg _)).symm
        _ ≤ ENNReal.ofReal (((∑ j : Fin c'.m, Cp j) * ‖e.toContinuousLinearMap‖ ^ 2) * ‖w‖ ^ 2) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [← Finset.sum_mul]
            have hsq : (c'.sourceNorm ξ) ^ 2 ≤ (‖e.toContinuousLinearMap‖ * ‖w‖) ^ 2 := by
              have hnn : 0 ≤ c'.sourceNorm ξ := by
                have h1' := m'.isRealization.norm_rep (e w) ξ (he_comp w ξ hξ)
                rw [hm'_choice] at h1'; rw [← h1']; exact norm_nonneg _
              exact pow_le_pow_left₀ hnn hnorm_c' 2
            have hp : 0 ≤ ∑ j : Fin c'.m, Cp j := Finset.sum_nonneg fun j _ => hCp_nn j
            calc (∑ j : Fin c'.m, Cp j) * (c'.sourceNorm ξ) ^ 2
                ≤ (∑ j : Fin c'.m, Cp j) * (‖e.toContinuousLinearMap‖ * ‖w‖) ^ 2 :=
                  mul_le_mul_of_nonneg_left hsq hp
              _ = ((∑ j : Fin c'.m, Cp j) * ‖e.toContinuousLinearMap‖ ^ 2) * ‖w‖ ^ 2 := by ring
    calc (∫⁻ y in stripSet, g y)
        ≤ ENNReal.ofReal (((∑ j : Fin c'.m, Cp j) * ‖e.toContinuousLinearMap‖ ^ 2) * ‖w‖ ^ 2) +
            ENNReal.ofReal (Ce true * ‖w‖ ^ 2) + ENNReal.ofReal (Ce false * ‖w‖ ^ 2) :=
          h1.trans (add_le_add (add_le_add (hpatch_sum.trans hpatches_le) (hCe true w ξ hξ))
            (hCe false w ξ hξ))
      _ = ENNReal.ofReal (C_tot * ‖w‖ ^ 2) := by
          have hp : 0 ≤ ((∑ j : Fin c'.m, Cp j) * ‖e.toContinuousLinearMap‖ ^ 2) * ‖w‖ ^ 2 := by
            have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hCp_nn j; positivity
          have hp1 : 0 ≤ ((∑ j : Fin c'.m, Cp j) * ‖e.toContinuousLinearMap‖ ^ 2) * ‖w‖ ^ 2 +
              Ce true * ‖w‖ ^ 2 :=
            add_nonneg hp (mul_nonneg (hCe_nn true) (sq_nonneg _))
          rw [← ENNReal.ofReal_add hp (mul_nonneg (hCe_nn true) (sq_nonneg _)),
            ← ENNReal.ofReal_add hp1 (mul_nonneg (hCe_nn false) (sq_nonneg _))]
          congr 1; dsimp only [C_tot]; ring
  change ∫ y in ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue.fundStrip,
      F.floerMetric (y 1) (floerPoint m.stage.map y) (ξ y) (ξ y) ≤ C_tot * ‖w‖ ^ 2
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ => floerMetric_nonneg' _ _ _ _) hint.aestronglyMeasurable]
  calc (∫⁻ y in stripSet, ENNReal.ofReal (F.floerMetric (y 1) (floerPoint m.stage.map y) (ξ y) (ξ y))).toReal
      ≤ (ENNReal.ofReal (C_tot * ‖w‖ ^ 2)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_le
    _ = C_tot * ‖w‖ ^ 2 := ENNReal.toReal_ofReal (mul_nonneg hCtot_nn (sq_nonneg _))

end FixedModel


private lemma glued_norm_sub_comm {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {n : ℕ} (B : W →L[ℝ] W →L[ℝ] ℝ) (x y : Aux n × W) :
    gluedL2Norm B (x - y) = gluedL2Norm B (y - x) := by
  rw [← neg_sub y x]
  simp only [gluedL2Norm, Prod.fst_neg, Prod.snd_neg, Pi.neg_apply, neg_sq, map_neg,
    ContinuousLinearMap.neg_apply, neg_neg]

private lemma two_residuals {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {n : ℕ} (B : W →L[ℝ] W →L[ℝ] ℝ)
    (hs : ∀ x y, B x y = B y x) (hn : ∀ x, 0 ≤ B x x)
    (g d r p z : Aux n × W) (horth : prodInner B (r - p) (p - z) = 0) :
    gluedL2Norm B (g - p) ≤ 2 * gluedL2Norm B (g - d) +
        2 * gluedL2Norm B (d - r) + gluedL2Norm B (g - z) := by
  have htri : ∀ u v w : Aux n × W,
      gluedL2Norm B (u - w) ≤ gluedL2Norm B (u - v) + gluedL2Norm B (v - w) := by
    intro u v w
    simpa only [sub_add_sub_cancel] using gluedL2Norm_add_le B hs hn (u - v) (v - w)
  have hmin : gluedL2Norm B (r - p) ≤ gluedL2Norm B (r - z) := by
    apply gluedL2Norm_le_of_ortho B hs hn
    rw [show r - z - (r - p) = p - z by abel, prodInner_symm B hs, horth]
  have h := htri r g z
  rw [glued_norm_sub_comm B r g] at h
  linarith only [h, hmin, htri g r p, htri g d r]

/-- The four base estimates for the left-associated endpoint comparison. -/
theorem proved : EndpointLeftIterBaseBundle where
  cutoff_tail_bound := by
    intro T p q r s k δ D ε hε
    obtain ⟨M, hm, h⟩ := exists_cutoff_compare_bound D ε hε
    refine ⟨M, hm, ?_⟩
    intro L₁ L₂ L'₂ L'₁ gL gR F h₁ h₂ x
    letI := F.instW; letI := F.instSW; letI := F.instY; letI := F.instSY
    have ha := h L₁ L₂ L'₂ L'₁ gL gR F h₁ h₂ x
    rw [← leftDoublePreglue_eq F x, glued_norm_sub_comm]
    exact ha
  iterated_two_residuals_le := by
    intro T p q r s k δ D L₁ L₂ L'₂ L'₁ gL gR F x z
    letI := F.instW; letI := F.instSW; letI := F.instY; letI := F.instSY
    have h := two_residuals (F.inner 0) (F.inner_symm 0) (F.inner_nonneg 0)
      (F.G 0 x) (leftDoublePreglue F x) (leftIteratedRawPreglue F x) (F.leftIteratedEquiv x).1 z.1
      (leftIterated_ortho F x (F.leftIteratedEquiv x - z))
    have ha := leftDoublePreglue_sub_rawPreglue_le F x
    refine h.trans (add_le_add (add_le_add ?_ (mul_le_mul_of_nonneg_left ha (by norm_num))) le_rfl)
    rw [leftDoublePreglue_eq]
  stabilized_right_inverse := by
    intro T p q k δ m n L h
    exact exists_bounded_rightInverse (augmented m.op L) h
      (stabilized_finite m.op L m.fredholm)
  floerL2NormSq_le_const := exists_floerL2NormSq_bound

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.EndpointCompare.LeftIterated.Base

end

