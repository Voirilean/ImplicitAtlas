import ImplicitAtlas.Specs.Full.EL.FloerGluingAssocEndpointSplit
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
# C.13.5: Right-endpoint closeness estimate between iterated 2-fold and simultaneous 3-fold gluing

Proves `ImplicitAtlas.Full.EL.FloerGluingAssoc.TripleEndpointClosenessRightStep`
(`XT3_FA2_HOFER_GLUE_ASSOC_COMP_R`; Pardon arXiv:1309.2370v6 §C.13.5, pp. 197–199,
comparison criteria (C.13.22)–(C.13.24); Floer–Hofer [FH93], Prop. 9 & Thm. 10).
-/

noncomputable section

set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 1500000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.EndpointCompare.RightCompare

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

section Section1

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

private lemma floerMetric_eq_of_stage_eq
    {T : FloerTarget} {p r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {R₁ R₂ : ℕ} {s₁ : FloerStage T p r k δ R₁} {s₂ : FloerStage T p r k δ R₂}
    (hpath : s₁.path = s₂.path) (hmap : s₁.map = s₂.map)
    (s : ℝ) (x : T.M) (v w : T.E) :
    s₁.includeData.1.raw.floerMetric s x v w =
      s₂.includeData.1.raw.floerMetric s x v w := by
  cases s₁
  cases s₂
  dsimp only at hpath hmap
  subst hpath
  subst hmap
  rfl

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

/-- At `τ = 1`, `F.inner 1` pulled back via `F.entry'` coincides with `gR.dR.inner`. -/
private lemma F_inner_one_entry'
    {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    {D : SmoothTripleData T p q r s k δ} {L₁ L₂ L'₂ L'₁ : ℝ}
    {gL : LeftIteratedGluing D L₁ L₂} {gR : RightIteratedGluing D L'₂ L'₁}
    (F : TripleGluingFamily D L₁ L₂ L'₂ L'₁ gL gR)
    (w₁ w₂ : gR.dR.glued.W) :
    F.inner 1 (F.entry' w₁) (F.entry' w₂) =
      gR.dR.inner ⟨w₁, gR.hl2R.symm ▸ Submodule.mem_top⟩
        ⟨w₂, gR.hl2R.symm ▸ Submodule.mem_top⟩ := by
  letI := F.instW; letI := F.instSW; letI := F.instY; letI := F.instSY
  obtain ⟨ξ₁, hξ₁⟩ := gR.dR.glued.src.isRealization.exists_rep w₁
  obtain ⟨ξ₂, hξ₂⟩ := gR.dR.glued.src.isRealization.exists_rep w₂
  have h1 := F.family.entry_rep' w₁ ξ₁ hξ₁
  have h2 := F.family.entry_rep' w₂ ξ₂ hξ₂
  have hl2_F := (F.inner_l2 1 (F.entry' w₁) (F.entry' w₂) ξ₁ ξ₂ h1 h2).2
  have hl2_d := (gR.dR.inner_l2 w₁ w₂ ξ₁ ξ₂ (gR.hl2R.symm ▸ Submodule.mem_top)
    (gR.hl2R.symm ▸ Submodule.mem_top) hξ₁ hξ₂).2
  rw [hl2_F, hl2_d]
  refine setIntegral_congr_fun measurableSet_stripSet fun y _ => ?_
  have hpath : (F.family.stage 1).path = gR.dR.glued.stage.path := F.family.path_one
  have hmap : (F.family.stage 1).map = gR.dR.glued.stage.map := F.family.map_one
  have hw1 : F.family.weight 1 = δ := F.family.weight_one
  -- Transport `stage 1` across `weight 1 = δ`
  have hmet : (F.family.stage 1).includeData.1.raw.floerMetric (y 1)
      (floerPoint (F.family.stage 1).map y) (ξ₁ y) (ξ₂ y) =
      gR.dR.glued.stage.includeData.1.raw.floerMetric (y 1)
        (floerPoint gR.dR.glued.stage.map y) (ξ₁ y) (ξ₂ y) := by
    unfold FloerCylinderInput.floerMetric
    change T.σ.omega (floerPoint (F.family.stage 1).map y) (ξ₁ y)
        (((F.family.stage 1).path.J (y 1)).endo (floerPoint (F.family.stage 1).map y) (ξ₂ y)) =
      T.σ.omega (floerPoint gR.dR.glued.stage.map y) (ξ₁ y)
        ((gR.dR.glued.stage.path.J (y 1)).endo (floerPoint gR.dR.glued.stage.map y) (ξ₂ y))
    rw [hpath, hmap]
  exact hmet

/-- Auxiliary identification between right-iterated `gR.auxToStd ∘ SR.e ∘ (id, S₂₃.e)` and `tripleAuxJoin`. -/
private lemma right_aux_eq_tripleAuxJoin
    {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    {D : SmoothTripleData T p q r s k δ} {L'₂ L'₁ : ℝ}
    (gR : RightIteratedGluing D L'₂ L'₁)
    (a₁ : Aux D.C₁.n) (a₂ : Aux D.C₂.n) (a₃ : Aux D.C₃.n) :
    gR.auxToStd
      (gR.SR.e.toLinearMap
        (auxCast gR.hmatchR.1.symm a₁,
          auxCast gR.hmatchR.2.1.symm
            (gR.S₂₃.e.toLinearMap (auxCast gR.hmatch₂₃.1.symm a₂, auxCast gR.hmatch₂₃.2.1.symm a₃)))) =
      tripleAuxJoin D.C₁.n D.C₂.n D.C₃.n (a₁, (a₂, a₃)) := by
  have h1 : gR.SR.n₁ = D.C₁.n := gR.hmatchR.1
  have h2 : gR.SR.n₂ = gR.S₂₃.n₁ + gR.S₂₃.n₂ := gR.hmatchR.2.1
  have h3 : gR.S₂₃.n₁ = D.C₂.n := gR.hmatch₂₃.1
  have h4 : gR.S₂₃.n₂ = D.C₃.n := gR.hmatch₂₃.2.1
  rcases gR with ⟨d₂₃, hpre₂₃, hl2₂₃, S₂₃, κ₂₃, hmatch₂₃, hglued₂₃,
    dR, hpreR, hl2R, SR, κR, hmatchR, hgluedR⟩
  rcases S₂₃ with ⟨n₂', n₃', L₁', L₂', L₃', s₁', s₂', s₃', aw₁', aw₂', aw₃', e₂₃, e₂₃_ap,
    Λ', iF', iFs', iFn', iFp', kl', pr', pm', po'⟩
  rcases SR with ⟨n₁', n₂₃', L₁R, L₂R, L₃R, s₁R, s₂R, s₃R, aw₁R, aw₂R, aw₃R, eR, eR_ap,
    ΛR, iFR, iFRs, iFRn, iFRp, klR, prR, pmR, poR⟩
  dsimp only at h1 h2 h3 h4
  subst h3
  subst h4
  subst h1
  subst h2
  funext i
  change eR.toLinearMap (a₁, e₂₃.toLinearMap (a₂, a₃)) i =
    Fin.addCases a₁ (fun j => Fin.addCases a₂ a₃ j) i
  rw [eR_ap]
  refine Fin.addCases (fun j => ?_) (fun jk => ?_) i
  · simp only [Fin.addCases_left]
  · simp only [Fin.addCases_right]
    exact e₂₃_ap a₂ a₃ jk

/-- Helper: right-iterated pregluing `uR_iter` and double-pregluing `uR_pre` in `Aux D.n × F.W`. -/
private def rightIteratedCastPair
    {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    {D : SmoothTripleData T p q r s k δ} {L'₂ L'₁ : ℝ}
    (gR : RightIteratedGluing D L'₂ L'₁) (x : D.K) :
    stabilizedKernel D.m₂.op gR.S₂₃.L₁ × stabilizedKernel D.m₃.op gR.S₂₃.L₂ :=
  (stabilizedKernelCast D.m₂.op D.C₂.L gR.S₂₃.L₁ gR.hmatch₂₃.1.symm gR.hmatch₂₃.2.2.1.symm x.2.1,
   stabilizedKernelCast D.m₃.op D.C₃.L gR.S₂₃.L₂ gR.hmatch₂₃.2.1.symm gR.hmatch₂₃.2.2.2.1.symm x.2.2)

private def rightIteratedStep1Proj
    {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    {D : SmoothTripleData T p q r s k δ} {L'₂ L'₁ : ℝ}
    (gR : RightIteratedGluing D L'₂ L'₁) (x : D.K) :
    stabilizedKernel gR.d₂₃.glued.op gR.S₂₃.L₃ :=
  gR.κ₂₃ (rightIteratedCastPair gR x)

private def rightIteratedStep1Preglue
    {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    {D : SmoothTripleData T p q r s k δ} {L'₂ L'₁ : ℝ}
    (gR : RightIteratedGluing D L'₂ L'₁) (x : D.K) :
    Aux (gR.S₂₃.n₁ + gR.S₂₃.n₂) × gR.d₂₃.glued.W :=
  gR.d₂₃.preglueKernel gR.S₂₃.e gR.S₂₃.L₁ gR.S₂₃.L₂ (rightIteratedCastPair gR x)

private def rightIteratedRawPreglue
    {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    {D : SmoothTripleData T p q r s k δ} {L₁ L₂ L'₂ L'₁ : ℝ}
    {gL : LeftIteratedGluing D L₁ L₂} {gR : RightIteratedGluing D L'₂ L'₁}
    (F : TripleGluingFamily D L₁ L₂ L'₂ L'₁ gL gR) (x : D.K) :
    Aux D.n × F.W :=
  let z23 := rightIteratedStep1Proj gR x
  let e1x1 := stabilizedKernelCast D.m₁.op D.C₁.L gR.SR.L₁ gR.hmatchR.1.symm gR.hmatchR.2.2.1.symm x.1
  let e23z := stabilizedKernelCast gR.d₂₃.glued.op gR.S₂₃.L₃ gR.SR.L₂
    gR.hmatchR.2.1.symm gR.hmatchR.2.2.2.1.symm z23
  let uR := gR.dR.preglueKernel gR.SR.e gR.SR.L₁ gR.SR.L₂ (e1x1, e23z)
  (gR.auxToStd uR.1, F.entry' uR.2)

private def rightDoublePreglue
    {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    {D : SmoothTripleData T p q r s k δ} {L₁ L₂ L'₂ L'₁ : ℝ}
    {gL : LeftIteratedGluing D L₁ L₂} {gR : RightIteratedGluing D L'₂ L'₁}
    (F : TripleGluingFamily D L₁ L₂ L'₂ L'₁ gL gR) (x : D.K) :
    Aux D.n × F.W :=
  let u23 := rightIteratedStep1Preglue gR x
  let aR := gR.SR.e.toLinearMap (auxCast gR.hmatchR.1.symm x.1.1.1, auxCast gR.hmatchR.2.1.symm u23.1)
  let wR := gR.dR.preglue (x.1.1.2, u23.2)
  (gR.auxToStd aR, F.entry' wR)

/-- The difference between `rightIteratedEquiv x` and `Ψ₁ x` is bounded by the `L² ⊕ ℓ²` distance
between `rightIteratedRawPreglue F x` and `F.G 1 x`. -/
private lemma rightIteratedEquiv_sub_Psi_le
    {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    {D : SmoothTripleData T p q r s k δ} {L₁ L₂ L'₂ L'₁ : ℝ}
    {gL : LeftIteratedGluing D L₁ L₂} {gR : RightIteratedGluing D L'₂ L'₁}
    (F : TripleGluingFamily D L₁ L₂ L'₂ L'₁ gL gR) :
    letI := F.instW; letI := F.instSW; letI := F.instY; letI := F.instSY
    ∀ (Ψ₁ : D.K →L[ℝ] Aux D.n × F.W), TripleOrthogonalProj F 1 Ψ₁ → ∀ (x : D.K),
      gluedL2Norm (F.inner 1)
          (((F.rightIteratedEquiv x :
              stabilizedKernel (F.path 1).val (F.M 1).toLinearMap) : Aux D.n × F.W) - Ψ₁ x) ≤
        gluedL2Norm (F.inner 1) (rightIteratedRawPreglue F x - F.G 1 x) := by
  letI := F.instW; letI := F.instSW; letI := F.instY; letI := F.instSY
  intro Ψ₁ hP1 x
  set pR : stabilizedKernel (F.path 1).val (F.M 1).toLinearMap := F.rightIteratedEquiv x
  set pG : stabilizedKernel (F.path 1).val (F.M 1).toLinearMap := ⟨Ψ₁ x, hP1.mem x⟩
  set wK : stabilizedKernel (F.path 1).val (F.M 1).toLinearMap := pR - pG
  have hortho_G : prodInner (F.inner 1) (F.G 1 x - pG.1) wK.1 = 0 :=
    hP1.ortho x wK
  -- Pull back `wK` to `stabilizedKernel gR.dR.glued.op gR.SR.L₃`
  let conjEquiv : stabilizedKernel gR.dR.glued.op gR.SR.L₃ ≃ₗ[ℝ]
      stabilizedKernel (F.path 1).val (F.M 1).toLinearMap :=
    (stabilizedKernelConj gR.dR.glued.op F.entry' F.exit' gR.SR.L₃ (F.M 1).toLinearMap
      gR.auxToStd (fun a => (F.M_one a).symm)).trans
      (stabilizedKernelEq (congrArg Subtype.val F.path.target).symm)
  let wR : stabilizedKernel gR.dR.glued.op gR.SR.L₃ := conjEquiv.symm wK
  have hwK_eq : wK.1 = (gR.auxToStd wR.1.1, F.entry' wR.1.2) := by
    have h := congrArg Subtype.val (conjEquiv.apply_symm_apply wK)
    exact h.symm
  -- Express `pR.1` via `gR.hgluedR`
  let z23 := rightIteratedStep1Proj gR x
  let e1x1 := stabilizedKernelCast D.m₁.op D.C₁.L gR.SR.L₁ gR.hmatchR.1.symm gR.hmatchR.2.2.1.symm x.1
  let e23z := stabilizedKernelCast gR.d₂₃.glued.op gR.S₂₃.L₃ gR.SR.L₂
    gR.hmatchR.2.1.symm gR.hmatchR.2.2.2.1.symm z23
  let uR := gR.dR.preglueKernel gR.SR.e gR.SR.L₁ gR.SR.L₂ (e1x1, e23z)
  have hpR_eq : pR.1 = (gR.auxToStd (gR.SR.proj uR).1, F.entry' (gR.SR.proj uR).2) := by
    have hκ : (gR.κR (e1x1, e23z) : Aux (gR.SR.n₁ + gR.SR.n₂) × gR.dR.glued.W) = gR.SR.proj uR :=
      gR.hgluedR (e1x1, e23z)
    change (gR.auxToStd (gR.κR (e1x1, e23z)).1.1, F.entry' (gR.κR (e1x1, e23z)).1.2) = _
    rw [hκ]
  have hortho_R : prodInner (F.inner 1) (rightIteratedRawPreglue F x - pR.1) wK.1 = 0 := by
    have hdiff : rightIteratedRawPreglue F x - pR.1 =
        (gR.auxToStd (uR.1 - (gR.SR.proj uR).1), F.entry' (uR.2 - (gR.SR.proj uR).2)) := by
      rw [hpR_eq]
      exact Prod.ext (map_sub gR.auxToStd _ _).symm (map_sub F.entry' _ _).symm
    rw [hdiff, hwK_eq]
    unfold prodInner
    have haux : (FloerGluingAssoc.stdAuxInnerProduct D.n).inner
        (gR.auxToStd (uR.1 - (gR.SR.proj uR).1)) (gR.auxToStd wR.1.1) =
        gR.SR.innerF (uR.1 - (gR.SR.proj uR).1) wR.1.1 := by
      have hstd : (FloerGluingAssoc.stdAuxInnerProduct D.n).inner
          (gR.auxToStd (uR.1 - (gR.SR.proj uR).1)) (gR.auxToStd wR.1.1) =
          ∑ i : Fin (gR.SR.n₁ + gR.SR.n₂), (uR.1 - (gR.SR.proj uR).1) i * wR.1.1 i :=
        stdAux_auxCast gR.dimEq _ _
      rw [hstd]
      have hdimR : gR.SR.n₁ + gR.SR.n₂ = D.C₁.n + (gR.S₂₃.n₁ + gR.S₂₃.n₂) := by
        rw [gR.hmatchR.1, gR.hmatchR.2.1]
      exact (innerF_eq_std hdimR gR.SR.innerF gR.hmatchR.2.2.2.2 _ _).symm
    rw [haux, F_inner_one_entry' F]
    have hpo := gR.SR.proj_ortho (e1x1, e23z) wR
    exact hpo
  have hortho_diff : prodInner (F.inner 1)
      ((rightIteratedRawPreglue F x - F.G 1 x) - wK.1) wK.1 = 0 := by
    have heq : (rightIteratedRawPreglue F x - F.G 1 x) - wK.1 =
        (rightIteratedRawPreglue F x - pR.1) - (F.G 1 x - pG.1) := by
      change (rightIteratedRawPreglue F x - F.G 1 x) - (pR.1 - pG.1) = _
      abel
    rw [heq, prodInner_sub_left, hortho_R, hortho_G, sub_zero]
  exact gluedL2Norm_le_of_ortho (F.inner 1) (F.inner_symm 1) (F.inner_nonneg 1) hortho_diff

/-- Bounding the step-1 projection difference `rightIteratedRawPreglue F x - rightDoublePreglue F x`
by the 2-fold `L² ⊕ ℓ²` projection error on `gR.d₂₃`. -/
private lemma rightIteratedRawPreglue_sub_doublePreglue_le
    {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    {D : SmoothTripleData T p q r s k δ} {L₁ L₂ L'₂ L'₁ : ℝ}
    {gL : LeftIteratedGluing D L₁ L₂} {gR : RightIteratedGluing D L'₂ L'₁}
    (F : TripleGluingFamily D L₁ L₂ L'₂ L'₁ gL gR)
    (x : D.K) :
    letI := F.instW; letI := F.instSW; letI := F.instY; letI := F.instSY
    gluedL2Norm (F.inner 1) (rightIteratedRawPreglue F x - rightDoublePreglue F x) ≤
      Real.sqrt (gluedL2NormSq gR.d₂₃ gR.hl2₂₃
        (FloerGluingAssoc.stdAuxInnerProduct (gR.S₂₃.n₁ + gR.S₂₃.n₂))
        ((rightIteratedStep1Proj gR x : Aux (gR.S₂₃.n₁ + gR.S₂₃.n₂) × gR.d₂₃.glued.W) -
          rightIteratedStep1Preglue gR x)) := by
  letI := F.instW; letI := F.instSW; letI := F.instY; letI := F.instSY
  set z23 := rightIteratedStep1Proj gR x
  set u23 := rightIteratedStep1Preglue gR x
  set da : Aux (gR.S₂₃.n₁ + gR.S₂₃.n₂) := z23.1.1 - u23.1
  set dw : gR.d₂₃.glued.W := z23.1.2 - u23.2
  rw [gluedL2Norm_eq_sqrt_prodInner]
  refine Real.sqrt_le_sqrt ?_
  -- Express the difference in `Aux D.n × F.W`
  have hfst : (rightIteratedRawPreglue F x - rightDoublePreglue F x).1 =
      gR.auxToStd (gR.SR.e.toLinearMap (0, auxCast gR.hmatchR.2.1.symm da)) := by
    change gR.auxToStd (gR.SR.e.toLinearMap
        (auxCast gR.hmatchR.1.symm x.1.1.1, auxCast gR.hmatchR.2.1.symm z23.1.1)) -
      gR.auxToStd (gR.SR.e.toLinearMap
        (auxCast gR.hmatchR.1.symm x.1.1.1, auxCast gR.hmatchR.2.1.symm u23.1)) = _
    rw [← map_sub, ← map_sub]
    congr 1
    rw [Prod.mk_sub_mk, sub_self, ← map_sub]
  have hsnd : (rightIteratedRawPreglue F x - rightDoublePreglue F x).2 =
      F.entry' (gR.dR.preglue (0, dw)) := by
    change F.entry' (gR.dR.preglue (x.1.1.2, z23.1.2)) -
      F.entry' (gR.dR.preglue (x.1.1.2, u23.2)) = _
    rw [← map_sub, ← map_sub]
    congr 1
    rw [Prod.mk_sub_mk, sub_self]
  rw [prodInner_self_eq, hfst, hsnd]
  -- 1. Auxiliary part: exact equality
  have haux : (∑ i : Fin D.n,
      (gR.auxToStd (gR.SR.e.toLinearMap (0, auxCast gR.hmatchR.2.1.symm da)) i) ^ 2) =
      (FloerGluingAssoc.stdAuxInnerProduct (gR.S₂₃.n₁ + gR.S₂₃.n₂)).inner da da := by
    have h1 : (∑ i : Fin D.n,
        (gR.auxToStd (gR.SR.e.toLinearMap (0, auxCast gR.hmatchR.2.1.symm da)) i) ^ 2) =
        ∑ i : Fin (gR.SR.n₁ + gR.SR.n₂),
          gR.SR.e.toLinearMap (0, auxCast gR.hmatchR.2.1.symm da) i *
            gR.SR.e.toLinearMap (0, auxCast gR.hmatchR.2.1.symm da) i := by
      simp_rw [sq]
      exact stdAux_auxCast gR.dimEq _ _
    rw [h1]
    have h2 : ∀ i, gR.SR.e.toLinearMap (0, auxCast gR.hmatchR.2.1.symm da) i =
        Fin.addCases (0 : Aux gR.SR.n₁) (auxCast gR.hmatchR.2.1.symm da) i :=
      gR.SR.e_apply _ _
    simp_rw [h2]
    rw [stdAux_addCases]
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
    exact stdAux_auxCast gR.hmatchR.2.1.symm da da
  -- 2. Section part: `≤ gR.d₂₃.inner dw dw` via cutoff `|floerCut(-s)| ≤ 1` and shift invariance
  have hsec : F.inner 1 (F.entry' (gR.dR.preglue (0, dw))) (F.entry' (gR.dR.preglue (0, dw))) ≤
      gR.d₂₃.inner ⟨dw, gR.hl2₂₃.symm ▸ Submodule.mem_top⟩
        ⟨dw, gR.hl2₂₃.symm ▸ Submodule.mem_top⟩ := by
    rw [F_inner_one_entry' F]
    obtain ⟨ζ, hζ⟩ := gR.d₂₃.glued.src.isRealization.exists_rep dw
    have h0 : D.m₁.src.rel 0 0 := by
      obtain ⟨ξ₀, hξ₀⟩ := D.m₁.src.isRealization.exists_rep 0
      simpa only [zero_smul] using D.m₁.src.isRealization.rel_smul 0 0 ξ₀ hξ₀
    obtain ⟨ξR, hξR, hξR_ae⟩ := gR.dR.preglue_rep 0 dw 0 ζ h0 hζ
    have hl2_R := gR.dR.inner_l2 _ _ ξR ξR (gR.hl2R.symm ▸ Submodule.mem_top)
      (gR.hl2R.symm ▸ Submodule.mem_top) hξR hξR
    have hl2_23 := gR.d₂₃.inner_l2 dw dw ζ ζ (gR.hl2₂₃.symm ▸ Submodule.mem_top)
      (gR.hl2₂₃.symm ▸ Submodule.mem_top) hζ hζ
    rw [hl2_R.2, hl2_23.2]
    set v : PlaneCoord := !₂[0, L'₁]
    have hv_eq : -gR.dR.shift = v := by
      rw [gR.hpreR.1]
      ext i; fin_cases i <;> simp [v]
    let f23 : PlaneCoord → ℝ := fun z =>
      gR.d₂₃.glued.stage.includeData.1.raw.floerMetric (z 1)
        (floerPoint gR.d₂₃.glued.stage.map z) (ζ z) (ζ z)
    have hshift := integrableOn_comp_add_strip (f := f23) v (by simp [v]) hl2_23.1
    have hint_shift : IntegrableOn (fun y => f23 (y + v)) stripSet volume := hshift.1
    have hchg : ∫ y in stripSet, f23 (y + v) = ∫ z in stripSet, f23 z := hshift.2
    change ∫ y in stripSet, _ ≤ ∫ z in stripSet, f23 z
    rw [← hchg]
    have hl2_R_int : IntegrableOn (fun y : PlaneCoord =>
        gR.dR.glued.stage.includeData.1.raw.floerMetric (y 1)
          (floerPoint gR.dR.glued.stage.map y) (ξR y) (ξR y)) stripSet volume := hl2_R.1
    refine integral_mono_ae hl2_R_int hint_shift ?_
    filter_upwards [ae_restrict_of_ae hξR_ae] with y hy
    have hsub : y - gR.dR.shift = y + v := by rw [sub_eq_add_neg, hv_eq]
    rw [hy, hsub]
    simp only [Pi.zero_apply, smul_zero, zero_add]
    by_cases hy1 : y 1 ≤ -1
    · have hc_nonneg : 0 ≤ floerCut (-(y 1)) := Real.smoothTransition.nonneg _
      have hc_le_one : floerCut (-(y 1)) ≤ 1 := Real.smoothTransition.le_one _
      have hsq_le : (floerCut (-(y 1))) ^ 2 ≤ 1 := by nlinarith
      have hy0 : (y + v) 0 = y 0 := by simp [v]
      have hy1' : (y + v) 1 = y 1 + L'₁ := by simp [v]
      have hJ : gR.dR.glued.stage.path.J (y 1) = gR.d₂₃.glued.stage.path.J ((y + v) 1) := by
        rw [hy1']
        exact (gR.hpreR.2.2.2.2.1 (y 1) (by linarith)).2
      have hpt : floerPoint gR.dR.glued.stage.map y = floerPoint gR.d₂₃.glued.stage.map (y + v) := by
        change gR.dR.glued.stage.map.u ((y 0 : FloerTime), y 1) =
          gR.d₂₃.glued.stage.map.u (((y + v) 0 : FloerTime), (y + v) 1)
        rw [hy0, hy1']
        exact gR.hpreR.2.2.2.2.2.2.1 (y 0 : FloerTime) (y 1) hy1
      rw [floerMetric_smul_left', floerMetric_smul_right']
      have hmet_eq : gR.dR.glued.stage.includeData.1.raw.floerMetric (y 1)
          (floerPoint gR.dR.glued.stage.map y) (ζ (y + v)) (ζ (y + v)) = f23 (y + v) := by
        unfold f23 FloerCylinderInput.floerMetric
        change T.σ.omega (floerPoint gR.dR.glued.stage.map y) (ζ (y + v))
            ((gR.dR.glued.stage.path.J (y 1)).endo (floerPoint gR.dR.glued.stage.map y) (ζ (y + v))) =
          T.σ.omega (floerPoint gR.d₂₃.glued.stage.map (y + v)) (ζ (y + v))
            ((gR.d₂₃.glued.stage.path.J ((y + v) 1)).endo
              (floerPoint gR.d₂₃.glued.stage.map (y + v)) (ζ (y + v)))
        rw [hJ, hpt]
      rw [hmet_eq]
      have hf23_nn : 0 ≤ f23 (y + v) := floerMetric_nonneg' _ _ _ _
      nlinarith
    · have hc0 : floerCut (-(y 1)) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith)
      rw [hc0, zero_smul]
      simp only [FloerCylinderInput.floerMetric, map_zero, LinearMap.zero_apply]
      exact floerMetric_nonneg' _ _ _ _
  change (∑ i : Fin D.n, _) + _ ≤
    (FloerGluingAssoc.stdAuxInnerProduct (gR.S₂₃.n₁ + gR.S₂₃.n₂)).inner da da +
      gR.d₂₃.inner ⟨dw, gR.hl2₂₃.symm ▸ Submodule.mem_top⟩
        ⟨dw, gR.hl2₂₃.symm ▸ Submodule.mem_top⟩
  linarith

end Section1

/-! ### Section 2: Cutoff Comparison Bound (`rightDoublePreglue F x - F.G 1 x`) -/

section Section2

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

/-- Cutoff comparison bound: there exists `M_cut ≥ D.R₀ + 4` depending only on `D` such that
`gluedL2Norm (F.inner 1) (rightDoublePreglue F x - F.G 1 x) ≤ (1 / 8) * tripleL2Norm D x`. -/
private lemma exists_cutoff_compare_bound
    {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    (D : SmoothTripleData T p q r s k δ) :
    ∃ M_cut : ℝ, (D.R₀ : ℝ) + 4 ≤ M_cut ∧
      ∀ (L₁ L₂ L'₂ L'₁ : ℝ)
        (gL : LeftIteratedGluing D L₁ L₂) (gR : RightIteratedGluing D L'₂ L'₁)
        (F : TripleGluingFamily D L₁ L₂ L'₂ L'₁ gL gR),
        M_cut ≤ L'₂ → M_cut + L'₂ ≤ L'₁ →
        ∀ x : D.K,
          letI := F.instW; letI := F.instSW; letI := F.instY; letI := F.instSY
          gluedL2Norm (F.inner 1) (rightDoublePreglue F x - F.G 1 x) ≤
            (1 / 8 : ℝ) * tripleL2Norm D x := by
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
  set ε_base : ℝ := cK ^ 2 / (256 * ((rdim : ℝ) + 1) ^ 2 * C_max ^ 2)
  have hε_pos : 0 < ε_base := by positivity
  have hM1b : ∀ j : Fin rdim, ∃ M : ℝ, 0 ≤ M ∧
      ∫ y in stripSet ∩ {y : PlaneCoord | y 1 ≤ -M},
        D.m₁.stage.includeData.1.raw.floerMetric (y 1) (floerPoint D.m₁.stage.map y)
          (ξ₁b j y) (ξ₁b j y) ≤ ε_base := fun j =>
    strip_tail_neg_tendsto_zero (floerMetric_integrableOn D.m₁ _ _ _ _ (hξ₁b j) (hξ₁b j))
      (fun y => floerMetric_nonneg' _ _ _ _) hε_pos
  have hM2b : ∀ j : Fin rdim, ∃ M : ℝ, 0 ≤ M ∧
      ∫ y in stripSet ∩ {y : PlaneCoord | M ≤ y 1},
        D.m₂.stage.includeData.1.raw.floerMetric (y 1) (floerPoint D.m₂.stage.map y)
          (ξ₂b j y) (ξ₂b j y) ≤ ε_base := fun j =>
    strip_tail_pos_tendsto_zero (floerMetric_integrableOn D.m₂ _ _ _ _ (hξ₂b j) (hξ₂b j))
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
  refine ⟨M_cut, le_max_left _ _, fun L₁ L₂ L'₂ L'₁ gL gR F hL'₂ hL'₁ x => ?_⟩
  letI := F.instW; letI := F.instSW; letI := F.instY; letI := F.instSY
  have hMcut_R0 : (D.R₀ : ℝ) + 4 ≤ M_cut := le_max_left _ _
  have hMcut_tail : M_tail + 2 ≤ M_cut := le_max_right _ _
  -- 1. Auxiliary components match identically
  have haux_zero : (rightDoublePreglue F x - F.G 1 x).1 = 0 := by
    rw [Prod.fst_sub, F.G_aux 1 x]
    have h1 : (rightDoublePreglue F x).1 =
        tripleAuxJoin D.C₁.n D.C₂.n D.C₃.n (x.1.1.1, (x.2.1.1.1, x.2.2.1.1)) := by
      exact right_aux_eq_tripleAuxJoin gR x.1.1.1 x.2.1.1.1 x.2.2.1.1
    rw [h1, sub_self]
  -- 2. Section representatives for `x` via the basis expansion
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
  -- Obtain representatives for `rightDoublePreglue F x` and `F.G 1 x`
  obtain ⟨ξ23, hξ23, hξ23_ae⟩ := gR.d₂₃.preglue_rep x.2.1.1.2 x.2.2.1.2 rep₂ rep₃ hrep₂ hrep₃
  obtain ⟨ξR, hξR, hξR_ae⟩ := gR.dR.preglue_rep x.1.1.2 _ rep₁ ξ23 hrep₁ hξ23
  have hξR_F := F.family.entry_rep' _ ξR hξR
  obtain ⟨ξG, hξG, hξG_ae⟩ := F.G_rep 1 x rep₁ rep₂ rep₃ hrep₁ hrep₂ hrep₃
  letI := F.family.normedWs 1
  letI := F.family.spaceWs 1
  have hdiff_rel : (F.family.src 1).rel (F.family.Φ 1 ((rightDoublePreglue F x - F.G 1 x).2)) (ξR - ξG) := by
    have hsubΦ : F.family.Φ 1 ((rightDoublePreglue F x - F.G 1 x).2) =
        F.family.Φ 1 (rightDoublePreglue F x).2 + (-1 : ℝ) • F.family.Φ 1 (F.G 1 x).2 := by
      rw [Prod.snd_sub, map_sub, neg_one_smul, sub_eq_add_neg]
    have hsubξ : ξR - ξG = ξR + (-1 : ℝ) • ξG := by ext y; simp [sub_eq_add_neg]
    rw [hsubΦ, hsubξ]
    exact (F.family.src 1).isRealization.rel_add _ _ _ _ hξR_F
      ((F.family.src 1).isRealization.rel_smul (-1) _ _ hξG)
  have hl2_diff := F.inner_l2 1 _ _ (ξR - ξG) (ξR - ξG) hdiff_rel hdiff_rel
  -- Bound the integral of `floerMetric` of `(ξR - ξG)` on `stripSet`
  rw [gluedL2Norm_eq_sqrt_prodInner, prodInner_self_eq, haux_zero]
  simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, zero_add]
  rw [hl2_diff.2]
  have htarget_nn : 0 ≤ (1 / 8 : ℝ) * tripleL2Norm D x :=
    mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  refine Real.sqrt_le_iff.mpr ⟨htarget_nn, ?_⟩
  -- Pointwise formula for `ξR - ξG` a.e.
  set v₁ : PlaneCoord := !₂[0, L'₁]
  set v₂ : PlaneCoord := !₂[0, -L'₁ + L'₂]
  set v₃ : PlaneCoord := !₂[0, -L'₁ - L'₂]
  have hshift23 : gR.d₂₃.shift = !₂[0, -L'₂] := gR.hpre₂₃.1
  have hshiftR : gR.dR.shift = !₂[0, -L'₁] := gR.hpreR.1
  have hξ23_shifted : ∀ᵐ y : PlaneCoord,
      ξ23 (y - gR.dR.shift) =
        floerCut (y 1 + L'₁) • rep₂ (y - v₂) + floerCut (-(y 1 + L'₁)) • rep₃ (y - v₃) := by
    have hmp := (measurePreserving_add_right volume v₁).quasiMeasurePreserving.ae hξ23_ae
    filter_upwards [hmp] with y hy
    have hsubR : y - gR.dR.shift = y + v₁ := by
      rw [hshiftR]; ext i; fin_cases i <;> simp [v₁, sub_eq_add_neg]
    have hy1' : (y + v₁) 1 = y 1 + L'₁ := by simp [v₁]
    have harg2 : y + v₁ + gR.d₂₃.shift = y - v₂ := by
      rw [hshift23]; ext i; fin_cases i <;> simp [v₁, v₂]; ring
    have harg3 : y + v₁ - gR.d₂₃.shift = y - v₃ := by
      rw [hshift23]; ext i; fin_cases i <;> simp [v₁, v₃]; ring
    rw [hsubR, hy, hy1', harg2, harg3]
  have hdiff_ae : ∀ᵐ y : PlaneCoord,
      (ξR - ξG) y =
        (floerCut (y 1) - floerCut (y 1 - L'₂ / 2)) • rep₁ (y - v₁) +
        ((floerCut (-(y 1)) - floerCut (L'₂ / 2 - y 1)) * floerCut (y 1 + L'₁)) • rep₂ (y - v₂) := by
    filter_upwards [hξR_ae, hξG_ae, hξ23_shifted] with y hyR hyG hy23
    have harg1 : y + gR.dR.shift = y - v₁ := by
      rw [hshiftR]; ext i; fin_cases i <;> simp [v₁, sub_eq_add_neg]
    have hc1 : F.c 1 = (L'₁, -L'₁ + L'₂, -L'₁ - L'₂) := F.c_one
    have hmid12 : ((F.c 1).1 + (F.c 1).2.1) / 2 = L'₂ / 2 := by rw [hc1]; ring
    have hmid23 : ((F.c 1).2.1 + (F.c 1).2.2) / 2 = -L'₁ := by rw [hc1]; ring
    have hG_exp : ξG y =
        floerCut (y 1 - L'₂ / 2) • rep₁ (y - v₁) +
        (floerCut (L'₂ / 2 - y 1) * floerCut (y 1 + L'₁)) • rep₂ (y - v₂) +
        floerCut (-L'₁ - y 1) • rep₃ (y - v₃) := by
      rw [hyG]
      unfold triplePreglueRep
      rw [hmid12, hmid23, hc1]
      dsimp only
      have h1 : y 1 - -L'₁ = y 1 + L'₁ := by ring
      rw [h1]
    -- Third term vanishes since `L'₁ ≥ 4 > 1`:
    have hterm3 : floerCut (-(y 1)) * floerCut (-(y 1 + L'₁)) = floerCut (-L'₁ - y 1) := by
      have heq_arg : -(y 1 + L'₁) = -L'₁ - y 1 := by ring
      rw [heq_arg]
      by_cases hy_small : -L'₁ - y 1 ≤ 1
      · rw [floerCut_eq_zero_of_le_one hy_small, mul_zero]
      · have hy_neg : 2 ≤ -(y 1) := by linarith
        rw [floerCut_eq_one_of_two_le hy_neg, one_mul]
    show ξR y - ξG y = _
    rw [hyR, harg1, hy23, hG_exp, smul_add, smul_smul, smul_smul, hterm3, sub_smul, sub_mul, sub_smul]
    abel
  -- Define the two dominating integrable tail functions on `stripSet`
  set A₁ : Set PlaneCoord := stripSet ∩ {y : PlaneCoord | y 1 ≤ -M_tail}
  set A₂ : Set PlaneCoord := stripSet ∩ {y : PlaneCoord | M_tail ≤ y 1}
  set g1_dom : PlaneCoord → ℝ := fun y =>
    2 * (rdim : ℝ) * ∑ j : Fin rdim, (b.repr x j) ^ 2 *
      A₁.indicator (fun z => D.m₁.stage.includeData.1.raw.floerMetric (z 1)
        (floerPoint D.m₁.stage.map z) (ξ₁b j z) (ξ₁b j z)) (y - v₁)
  set g2_dom : PlaneCoord → ℝ := fun y =>
    2 * (rdim : ℝ) * ∑ j : Fin rdim, (b.repr x j) ^ 2 *
      A₂.indicator (fun z => D.m₂.stage.includeData.1.raw.floerMetric (z 1)
        (floerPoint D.m₂.stage.map z) (ξ₂b j z) (ξ₂b j z)) (y - v₂)
  have hmeasA₁ : MeasurableSet A₁ :=
    measurableSet_stripSet.inter
      (measurableSet_le (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable measurable_const)
  have hmeasA₂ : MeasurableSet A₂ :=
    measurableSet_stripSet.inter
      (measurableSet_le measurable_const (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable)
  -- Measure-preserving shifts `y ↦ y - v₁` and `y ↦ y - v₂` on `stripSet`
  have hv₁0 : v₁ 0 = 0 := by simp [v₁]
  have hv₂0 : v₂ 0 = 0 := by simp [v₂]
  have hint_g1_term : ∀ j : Fin rdim,
      IntegrableOn (fun y => A₁.indicator (fun z =>
        D.m₁.stage.includeData.1.raw.floerMetric (z 1) (floerPoint D.m₁.stage.map z)
          (ξ₁b j z) (ξ₁b j z)) (y - v₁)) stripSet volume ∧
      ∫ y in stripSet, A₁.indicator (fun z =>
        D.m₁.stage.includeData.1.raw.floerMetric (z 1) (floerPoint D.m₁.stage.map z)
          (ξ₁b j z) (ξ₁b j z)) (y - v₁) =
      ∫ z in A₁, D.m₁.stage.includeData.1.raw.floerMetric (z 1) (floerPoint D.m₁.stage.map z)
        (ξ₁b j z) (ξ₁b j z) := fun j => by
    have hbase : IntegrableOn (A₁.indicator fun z =>
        D.m₁.stage.includeData.1.raw.floerMetric (z 1) (floerPoint D.m₁.stage.map z)
          (ξ₁b j z) (ξ₁b j z)) stripSet volume :=
      (floerMetric_integrableOn D.m₁ _ _ _ _ (hξ₁b j) (hξ₁b j)).indicator hmeasA₁
    have hs := integrableOn_comp_sub_strip v₁ hv₁0 hbase
    refine ⟨hs.1, hs.2.trans ?_⟩
    rw [integral_indicator hmeasA₁, Measure.restrict_restrict hmeasA₁,
      Set.inter_eq_self_of_subset_left inter_subset_left]
  have hint_g2_term : ∀ j : Fin rdim,
      IntegrableOn (fun y => A₂.indicator (fun z =>
        D.m₂.stage.includeData.1.raw.floerMetric (z 1) (floerPoint D.m₂.stage.map z)
          (ξ₂b j z) (ξ₂b j z)) (y - v₂)) stripSet volume ∧
      ∫ y in stripSet, A₂.indicator (fun z =>
        D.m₂.stage.includeData.1.raw.floerMetric (z 1) (floerPoint D.m₂.stage.map z)
          (ξ₂b j z) (ξ₂b j z)) (y - v₂) =
      ∫ z in A₂, D.m₂.stage.includeData.1.raw.floerMetric (z 1) (floerPoint D.m₂.stage.map z)
        (ξ₂b j z) (ξ₂b j z) := fun j => by
    have hbase : IntegrableOn (A₂.indicator fun z =>
        D.m₂.stage.includeData.1.raw.floerMetric (z 1) (floerPoint D.m₂.stage.map z)
          (ξ₂b j z) (ξ₂b j z)) stripSet volume :=
      (floerMetric_integrableOn D.m₂ _ _ _ _ (hξ₂b j) (hξ₂b j)).indicator hmeasA₂
    have hs := integrableOn_comp_sub_strip v₂ hv₂0 hbase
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
      (F.family.stage 1).includeData.1.raw.floerMetric (y 1)
        (floerPoint (F.family.stage 1).map y) ((ξR - ξG) y) ((ξR - ξG) y) ≤
      ∫ y in stripSet, (g1_dom y + g2_dom y) := by
    refine integral_mono_ae hl2_diff.1 (hint_g1.add hint_g2) ?_
    filter_upwards [ae_restrict_of_ae hdiff_ae, ae_restrict_mem measurableSet_stripSet] with y hy hy_strip
    rw [hy]
    refine (floerMetric_add_sq_le _ _ _ _ _).trans (add_le_add ?_ ?_)
    · -- First term: supported on `1 < y 1 < L'₂ / 2 + 2`
      set c₁ : ℝ := floerCut (y 1) - floerCut (y 1 - L'₂ / 2)
      by_cases hc₁ : c₁ = 0
      · rw [hc₁, zero_smul]
        simp only [FloerCylinderInput.floerMetric, map_zero, LinearMap.zero_apply, mul_zero]
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ =>
          mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ => floerMetric_nonneg' _ _ _ _) _))
      · have hy1_gt : 1 < y 1 := by
          by_contra hle
          push_neg at hle
          have h1 : floerCut (y 1) = 0 := floerCut_eq_zero_of_le_one hle
          have h2 : floerCut (y 1 - L'₂ / 2) = 0 := floerCut_eq_zero_of_le_one (by linarith)
          exact hc₁ (by dsimp [c₁]; rw [h1, h2, sub_self])
        have hy1_lt : y 1 < L'₂ / 2 + 2 := by
          by_contra hge
          push_neg at hge
          have h1 : floerCut (y 1) = 1 := floerCut_eq_one_of_two_le (by linarith)
          have h2 : floerCut (y 1 - L'₂ / 2) = 1 := floerCut_eq_one_of_two_le (by linarith)
          exact hc₁ (by dsimp [c₁]; rw [h1, h2, sub_self])
        have hc₁_sq : c₁ ^ 2 ≤ 1 := by
          have ha0 : 0 ≤ floerCut (y 1) := Real.smoothTransition.nonneg _
          have ha1 : floerCut (y 1) ≤ 1 := Real.smoothTransition.le_one _
          have hb0 : 0 ≤ floerCut (y 1 - L'₂ / 2) := Real.smoothTransition.nonneg _
          have hb1 : floerCut (y 1 - L'₂ / 2) ≤ 1 := Real.smoothTransition.le_one _
          have habs : |c₁| ≤ 1 := abs_le.mpr ⟨by dsimp [c₁]; linarith, by dsimp [c₁]; linarith⟩
          nlinarith [sq_abs c₁, abs_nonneg c₁]
        have hy_mem : y - v₁ ∈ A₁ := by
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · have h0 : (y - v₁) 0 = y 0 := by simp [v₁]
            rw [h0]; exact hy_strip.1
          · have h0 : (y - v₁) 0 = y 0 := by simp [v₁]
            rw [h0]; exact hy_strip.2
          · change (y - v₁) 1 ≤ -M_tail
            have h1 : (y - v₁) 1 = y 1 - L'₁ := by simp [v₁]
            rw [h1]
            linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
        -- Metric at `y` equals `D.m₁`'s metric at `y - v₁` (via `F.family.path_one/map_one` and `gR.hpreR`)
        have hmet_eq : ∀ u w : T.E,
            (F.family.stage 1).includeData.1.raw.floerMetric (y 1)
              (floerPoint (F.family.stage 1).map y) u w =
            D.m₁.stage.includeData.1.raw.floerMetric ((y - v₁) 1)
              (floerPoint D.m₁.stage.map (y - v₁)) u w := by
          intro u w
          unfold FloerCylinderInput.floerMetric
          have h0 : (y - v₁) 0 = y 0 := by simp [v₁]
          have h1 : (y - v₁) 1 = y 1 - L'₁ := by simp [v₁]
          have hJ : (F.family.stage 1).path.J (y 1) = D.m₁.stage.path.J ((y - v₁) 1) := by
            rw [F.family.path_one, h1]
            exact (gR.hpreR.2.2.2.1 (y 1) (by linarith)).2
          have hpt : floerPoint (F.family.stage 1).map y = floerPoint D.m₁.stage.map (y - v₁) := by
            change (F.family.stage 1).map.u ((y 0 : FloerTime), y 1) =
              D.m₁.stage.map.u (((y - v₁) 0 : FloerTime), (y - v₁) 1)
            rw [F.family.map_one, h0, h1]
            exact gR.hpreR.2.2.2.2.2.1 (y 0 : FloerTime) (y 1) hy1_gt.le
          change T.σ.omega (floerPoint (F.family.stage 1).map y) u
              (((F.family.stage 1).path.J (y 1)).endo (floerPoint (F.family.stage 1).map y) w) =
            T.σ.omega (floerPoint D.m₁.stage.map (y - v₁)) u
              ((D.m₁.stage.path.J ((y - v₁) 1)).endo (floerPoint D.m₁.stage.map (y - v₁)) w)
          rw [hJ, hpt]
        rw [floerMetric_smul_left', floerMetric_smul_right', hmet_eq]
        have hstep1 : 2 * (c₁ * (c₁ * D.m₁.stage.includeData.1.raw.floerMetric ((y - v₁) 1)
            (floerPoint D.m₁.stage.map (y - v₁)) (rep₁ (y - v₁)) (rep₁ (y - v₁)))) ≤
            2 * D.m₁.stage.includeData.1.raw.floerMetric ((y - v₁) 1)
              (floerPoint D.m₁.stage.map (y - v₁)) (rep₁ (y - v₁)) (rep₁ (y - v₁)) := by
          have hnn := floerMetric_nonneg' D.m₁.stage.includeData.1.raw ((y - v₁) 1)
            (floerPoint D.m₁.stage.map (y - v₁)) (rep₁ (y - v₁))
          nlinarith
        refine hstep1.trans ?_
        have hsum := hmetric_finset_sum (F' := D.m₁.stage.includeData.1.raw) ((y - v₁) 1)
          (floerPoint D.m₁.stage.map (y - v₁)) (fun j => (b.repr x j) • ξ₁b j (y - v₁))
        have hterm : ∀ j : Fin rdim,
            D.m₁.stage.includeData.1.raw.floerMetric ((y - v₁) 1)
              (floerPoint D.m₁.stage.map (y - v₁))
              ((b.repr x j) • ξ₁b j (y - v₁)) ((b.repr x j) • ξ₁b j (y - v₁)) =
            (b.repr x j) ^ 2 * A₁.indicator (fun z =>
              D.m₁.stage.includeData.1.raw.floerMetric (z 1)
                (floerPoint D.m₁.stage.map z) (ξ₁b j z) (ξ₁b j z)) (y - v₁) := by
          intro j
          rw [Set.indicator_of_mem hy_mem, floerMetric_smul_left', floerMetric_smul_right', sq]
          ring
        have hsum_eq : ∑ j : Fin rdim, D.m₁.stage.includeData.1.raw.floerMetric ((y - v₁) 1)
              (floerPoint D.m₁.stage.map (y - v₁))
              ((b.repr x j) • ξ₁b j (y - v₁)) ((b.repr x j) • ξ₁b j (y - v₁)) =
            ∑ j : Fin rdim, (b.repr x j) ^ 2 * A₁.indicator (fun z =>
              D.m₁.stage.includeData.1.raw.floerMetric (z 1)
                (floerPoint D.m₁.stage.map z) (ξ₁b j z) (ξ₁b j z)) (y - v₁) :=
          Finset.sum_congr rfl fun j _ => hterm j
        rw [hsum_eq] at hsum
        dsimp only [g1_dom, rep₁] at hsum ⊢
        linarith
    · -- Second term: supported on `-2 < y 1 < L'₂ / 2 - 1`
      set c₂ : ℝ := (floerCut (-(y 1)) - floerCut (L'₂ / 2 - y 1)) * floerCut (y 1 + L'₁)
      by_cases hc₂ : c₂ = 0
      · rw [hc₂, zero_smul]
        simp only [FloerCylinderInput.floerMetric, map_zero, LinearMap.zero_apply, mul_zero]
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ =>
          mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ => floerMetric_nonneg' _ _ _ _) _))
      · have hdiff_ne : floerCut (-(y 1)) - floerCut (L'₂ / 2 - y 1) ≠ 0 :=
          left_ne_zero_of_mul hc₂
        have hy1_gt : -2 < y 1 := by
          by_contra hle
          push_neg at hle
          have h1 : floerCut (-(y 1)) = 1 := floerCut_eq_one_of_two_le (by linarith)
          have h2 : floerCut (L'₂ / 2 - y 1) = 1 := floerCut_eq_one_of_two_le (by linarith)
          exact hdiff_ne (by rw [h1, h2, sub_self])
        have hy1_lt : y 1 < L'₂ / 2 - 1 := by
          by_contra hge
          push_neg at hge
          have h1 : floerCut (-(y 1)) = 0 := floerCut_eq_zero_of_le_one (by linarith)
          have h2 : floerCut (L'₂ / 2 - y 1) = 0 := floerCut_eq_zero_of_le_one (by linarith)
          exact hdiff_ne (by rw [h1, h2, sub_self])
        have hc₂_sq : c₂ ^ 2 ≤ 1 := by
          have ha0 : 0 ≤ floerCut (-(y 1)) := Real.smoothTransition.nonneg _
          have ha1 : floerCut (-(y 1)) ≤ 1 := Real.smoothTransition.le_one _
          have hb0 : 0 ≤ floerCut (L'₂ / 2 - y 1) := Real.smoothTransition.nonneg _
          have hb1 : floerCut (L'₂ / 2 - y 1) ≤ 1 := Real.smoothTransition.le_one _
          have hd0 : 0 ≤ floerCut (y 1 + L'₁) := Real.smoothTransition.nonneg _
          have hd1 : floerCut (y 1 + L'₁) ≤ 1 := Real.smoothTransition.le_one _
          have h1 : |floerCut (-(y 1)) - floerCut (L'₂ / 2 - y 1)| ≤ 1 :=
            abs_le.mpr ⟨by linarith, by linarith⟩
          have h2 : |floerCut (y 1 + L'₁)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
          have habs : |c₂| ≤ 1 := by
            dsimp [c₂]; rw [abs_mul]; nlinarith [abs_nonneg (floerCut (-(y 1)) - floerCut (L'₂ / 2 - y 1)),
              abs_nonneg (floerCut (y 1 + L'₁))]
          nlinarith [sq_abs c₂, abs_nonneg c₂]
        have hy_mem : y - v₂ ∈ A₂ := by
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · have h0 : (y - v₂) 0 = y 0 := by simp [v₂]
            rw [h0]; exact hy_strip.1
          · have h0 : (y - v₂) 0 = y 0 := by simp [v₂]
            rw [h0]; exact hy_strip.2
          · change M_tail ≤ (y - v₂) 1
            have h1 : (y - v₂) 1 = y 1 + L'₁ - L'₂ := by simp [v₂]; ring
            rw [h1]
            linarith [hy1_gt, hL'₁, hMcut_tail]
        -- Metric at `y` equals `D.m₂`'s metric at `y - v₂` directly from `F.stage_triple 1`!
        have hmet_eq : ∀ u w : T.E,
            (F.family.stage 1).includeData.1.raw.floerMetric (y 1)
              (floerPoint (F.family.stage 1).map y) u w =
            D.m₂.stage.includeData.1.raw.floerMetric ((y - v₂) 1)
              (floerPoint D.m₂.stage.map (y - v₂)) u w := by
          intro u w
          have hst := F.stage_triple 1
          have hc1 : F.c 1 = (L'₁, -L'₁ + L'₂, -L'₁ - L'₂) := F.c_one
          have hmid12 : ((F.c 1).1 + (F.c 1).2.1) / 2 = L'₂ / 2 := by rw [hc1]; ring
          have hmid23 : ((F.c 1).2.1 + (F.c 1).2.2) / 2 = -L'₁ := by rw [hc1]; ring
          have h0 : (y - v₂) 0 = y 0 := by simp [v₂]
          have h1 : (y - v₂) 1 = y 1 - (F.c 1).2.1 := by rw [hc1]; simp [v₂]
          have hJ : (F.family.stage 1).path.J (y 1) = D.m₂.stage.path.J ((y - v₂) 1) := by
            rw [h1]
            exact (hst.2.1 (y 1) (by linarith) (by linarith)).2
          have hpt : floerPoint (F.family.stage 1).map y = floerPoint D.m₂.stage.map (y - v₂) := by
            change (F.family.stage 1).map.u ((y 0 : FloerTime), y 1) =
              D.m₂.stage.map.u (((y - v₂) 0 : FloerTime), (y - v₂) 1)
            rw [h0, h1]
            exact hst.2.2.2.2.1 (y 0 : FloerTime) (y 1) (by linarith) (by linarith)
          unfold FloerCylinderInput.floerMetric
          change T.σ.omega (floerPoint (F.family.stage 1).map y) u
              (((F.family.stage 1).path.J (y 1)).endo (floerPoint (F.family.stage 1).map y) w) =
            T.σ.omega (floerPoint D.m₂.stage.map (y - v₂)) u
              ((D.m₂.stage.path.J ((y - v₂) 1)).endo (floerPoint D.m₂.stage.map (y - v₂)) w)
          rw [hJ, hpt]
        rw [floerMetric_smul_left', floerMetric_smul_right', hmet_eq]
        have hstep1 : 2 * (c₂ * (c₂ * D.m₂.stage.includeData.1.raw.floerMetric ((y - v₂) 1)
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
            (b.repr x j) ^ 2 * A₂.indicator (fun z =>
              D.m₂.stage.includeData.1.raw.floerMetric (z 1)
                (floerPoint D.m₂.stage.map z) (ξ₂b j z) (ξ₂b j z)) (y - v₂) := by
          intro j
          rw [Set.indicator_of_mem hy_mem, floerMetric_smul_left', floerMetric_smul_right', sq]
          ring
        have hsum_eq : ∑ j : Fin rdim, D.m₂.stage.includeData.1.raw.floerMetric ((y - v₂) 1)
              (floerPoint D.m₂.stage.map (y - v₂))
              ((b.repr x j) • ξ₂b j (y - v₂)) ((b.repr x j) • ξ₂b j (y - v₂)) =
            ∑ j : Fin rdim, (b.repr x j) ^ 2 * A₂.indicator (fun z =>
              D.m₂.stage.includeData.1.raw.floerMetric (z 1)
                (floerPoint D.m₂.stage.map z) (ξ₂b j z) (ξ₂b j z)) (y - v₂) :=
          Finset.sum_congr rfl fun j _ => hterm j
        rw [hsum_eq] at hsum
        dsimp only [g2_dom, rep₂] at hsum ⊢
        linarith
  -- Evaluate the integrals of `g1_dom` and `g2_dom`
  have hint_g1_le : ∫ y in stripSet, g1_dom y ≤
      2 * (rdim : ℝ) * (rdim : ℝ) * (C_max * ‖x‖) ^ 2 * ε_base := by
    have heq : ∫ y in stripSet, g1_dom y =
        2 * (rdim : ℝ) * ∑ j : Fin rdim, (b.repr x j) ^ 2 *
          ∫ z in A₁, D.m₁.stage.includeData.1.raw.floerMetric (z 1)
            (floerPoint D.m₁.stage.map z) (ξ₁b j z) (ξ₁b j z) := by
      dsimp only [g1_dom]
      rw [integral_mul_left, integral_finset_sum Finset.univ]
      · congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_mul_left, (hint_g1_term j).2]
      · intro j _
        exact Integrable.const_mul (hint_g1_term j).1 _
    rw [heq]
    have hterm_le : ∀ j : Fin rdim,
        (b.repr x j) ^ 2 * ∫ z in A₁, D.m₁.stage.includeData.1.raw.floerMetric (z 1)
          (floerPoint D.m₁.stage.map z) (ξ₁b j z) (ξ₁b j z) ≤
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
      have hint_j : ∫ z in A₁, D.m₁.stage.includeData.1.raw.floerMetric (z 1)
            (floerPoint D.m₁.stage.map z) (ξ₁b j z) (ξ₁b j z) ≤ ε_base :=
        (setIntegral_mono_set
          ((floerMetric_integrableOn D.m₁ _ _ _ _ (hξ₁b j) (hξ₁b j)).mono_set inter_subset_left)
          (Eventually.of_forall fun z => floerMetric_nonneg' _ _ _ _)
          (Eventually.of_forall hsub)).trans (hM1b_int j)
      have hint_nn : 0 ≤ ∫ z in A₁, D.m₁.stage.includeData.1.raw.floerMetric (z 1)
          (floerPoint D.m₁.stage.map z) (ξ₁b j z) (ξ₁b j z) :=
        integral_nonneg fun z => floerMetric_nonneg' _ _ _ _
      exact mul_le_mul hsq hint_j hint_nn (sq_nonneg _)
    have hsum_le : ∑ j : Fin rdim, (b.repr x j) ^ 2 *
        ∫ z in A₁, D.m₁.stage.includeData.1.raw.floerMetric (z 1)
          (floerPoint D.m₁.stage.map z) (ξ₁b j z) (ξ₁b j z) ≤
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
          ∫ z in A₂, D.m₂.stage.includeData.1.raw.floerMetric (z 1)
            (floerPoint D.m₂.stage.map z) (ξ₂b j z) (ξ₂b j z) := by
      dsimp only [g2_dom]
      rw [integral_mul_left, integral_finset_sum Finset.univ]
      · congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_mul_left, (hint_g2_term j).2]
      · intro j _
        exact Integrable.const_mul (hint_g2_term j).1 _
    rw [heq]
    have hterm_le : ∀ j : Fin rdim,
        (b.repr x j) ^ 2 * ∫ z in A₂, D.m₂.stage.includeData.1.raw.floerMetric (z 1)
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
      have hsub : A₂ ⊆ stripSet ∩ {y : PlaneCoord | M2b j ≤ y 1} := fun z hz =>
        ⟨hz.1, show M2b j ≤ z 1 by have hz2 : M_tail ≤ z 1 := hz.2; linarith [hM2b_le j]⟩
      have hint_j : ∫ z in A₂, D.m₂.stage.includeData.1.raw.floerMetric (z 1)
            (floerPoint D.m₂.stage.map z) (ξ₂b j z) (ξ₂b j z) ≤ ε_base :=
        (setIntegral_mono_set
          ((floerMetric_integrableOn D.m₂ _ _ _ _ (hξ₂b j) (hξ₂b j)).mono_set inter_subset_left)
          (Eventually.of_forall fun z => floerMetric_nonneg' _ _ _ _)
          (Eventually.of_forall hsub)).trans (hM2b_int j)
      have hint_nn : 0 ≤ ∫ z in A₂, D.m₂.stage.includeData.1.raw.floerMetric (z 1)
          (floerPoint D.m₂.stage.map z) (ξ₂b j z) (ξ₂b j z) :=
        integral_nonneg fun z => floerMetric_nonneg' _ _ _ _
      exact mul_le_mul hsq hint_j hint_nn (sq_nonneg _)
    have hsum_le : ∑ j : Fin rdim, (b.repr x j) ^ 2 *
        ∫ z in A₂, D.m₂.stage.includeData.1.raw.floerMetric (z 1)
          (floerPoint D.m₂.stage.map z) (ξ₂b j z) (ξ₂b j z) ≤
        (rdim : ℝ) * ((C_max * ‖x‖) ^ 2 * ε_base) := by
      calc _ ≤ ∑ _j : Fin rdim, ((C_max * ‖x‖) ^ 2 * ε_base) :=
            Finset.sum_le_sum fun j _ => hterm_le j
        _ = (rdim : ℝ) * ((C_max * ‖x‖) ^ 2 * ε_base) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    nlinarith [Nat.cast_nonneg (α := ℝ) rdim]
  rw [integral_add hint_g1 hint_g2] at hdom
  have hbound : 2 * (rdim : ℝ) * (rdim : ℝ) * (C_max * ‖x‖) ^ 2 * ε_base +
      2 * (rdim : ℝ) * (rdim : ℝ) * (C_max * ‖x‖) ^ 2 * ε_base ≤
      ((1 / 8 : ℝ) * tripleL2Norm D x) ^ 2 := by
    have hnorm_le : (cK * ‖x‖) ^ 2 ≤ (tripleL2Norm D x) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hcK_pos.le (norm_nonneg x)) (hcK x) 2
    have hden_pos : (0 : ℝ) < ((rdim : ℝ) + 1) ^ 2 * C_max ^ 2 := by positivity
    have hr_le : (rdim : ℝ) ^ 2 ≤ ((rdim : ℝ) + 1) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) rdim]
    have h1 : 4 * (rdim : ℝ) ^ 2 * C_max ^ 2 * ε_base ≤ (1 / 64 : ℝ) * cK ^ 2 := by
      dsimp only [ε_base]
      have hmul : 4 * (rdim : ℝ) ^ 2 * C_max ^ 2 *
          (cK ^ 2 / (256 * ((rdim : ℝ) + 1) ^ 2 * C_max ^ 2)) =
          (1 / 64 : ℝ) * cK ^ 2 * ((rdim : ℝ) ^ 2 / ((rdim : ℝ) + 1) ^ 2) := by
        field_simp [hCmax_pos.ne']
        ring
      rw [hmul]
      have hfrac : (rdim : ℝ) ^ 2 / ((rdim : ℝ) + 1) ^ 2 ≤ 1 :=
        (div_le_one (by positivity)).mpr hr_le
      nlinarith [sq_nonneg cK]
    nlinarith [sq_nonneg ‖x‖]
  exact hdom.trans ((add_le_add hint_g1_le hint_g2_le).trans hbound)

end Section2

/-! ### Section 3: Smooth End-Constant Glued Geometry of `gR.d₂₃.glued` -/

section Section3

/-- On `|s| ≤ L'₂ - D.R₀ - 1`, `gR.d₂₃.glued` equals the constant asymptotic orbit `r`
(both `path` and `map`). -/
private lemma d23_const_on_neck
    {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    {D : SmoothTripleData T p q r s k δ} {L'₂ L'₁ : ℝ}
    (gR : RightIteratedGluing D L'₂ L'₁)
    (hL'₂ : (D.R₀ : ℝ) + 4 ≤ L'₂) :
    (∀ s₀ : ℝ, |s₀| ≤ L'₂ - (D.R₀ : ℝ) - 1 →
      gR.d₂₃.glued.stage.path.H s₀ = r.H ∧
      gR.d₂₃.glued.stage.path.J s₀ = D.m₂.stage.path.minus) ∧
    (∀ (t : FloerTime) (s₀ : ℝ), |s₀| ≤ L'₂ - (D.R₀ : ℝ) - 1 →
      gR.d₂₃.glued.stage.map.u (t, s₀) = r.loop t) := by
  have hm2_path : ∀ s' : ℝ, s' ≤ -(D.R₀ : ℝ) →
      D.m₂.stage.path.H s' = r.H ∧ D.m₂.stage.path.J s' = D.m₂.stage.path.minus := fun s' hs' =>
    D.m₂.stage.left s' (by linarith [Nat.cast_le (α := ℝ).mpr D.hR₂])
  have hm3_path : ∀ s' : ℝ, (D.R₀ : ℝ) ≤ s' →
      D.m₃.stage.path.H s' = r.H ∧ D.m₃.stage.path.J s' = D.m₂.stage.path.minus := fun s' hs' => by
    have h := D.m₃.stage.right s' (by linarith [Nat.cast_le (α := ℝ).mpr D.hR₃])
    exact ⟨h.1, h.2.trans D.h₂₃.symm⟩
  have hm2_map : ∀ (t : FloerTime) (s' : ℝ), s' ≤ -(D.R₀ : ℝ) - 1 →
      D.m₂.stage.map.u (t, s') = r.loop t := fun t s' hs' => by
    obtain ⟨t₀, rfl⟩ := Quotient.exists_rep t
    have h1 : (!₂[t₀, s'] : PlaneCoord) 1 = s' := rfl
    have h0 : (!₂[t₀, s'] : PlaneCoord) 0 = t₀ := rfl
    have hneg : s' < 0 := by linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
    have h := D.hSmooth₂.2 !₂[t₀, s'] (by rw [h1, abs_of_neg hneg]; linarith)
    change D.m₂.stage.map.u (((!₂[t₀, s'] : PlaneCoord) 0 : FloerTime), (!₂[t₀, s'] : PlaneCoord) 1) = _ at h
    rw [h0, h1, if_neg (not_le.mpr hneg)] at h
    exact h
  have hm3_map : ∀ (t : FloerTime) (s' : ℝ), (D.R₀ : ℝ) + 1 ≤ s' →
      D.m₃.stage.map.u (t, s') = r.loop t := fun t s' hs' => by
    obtain ⟨t₀, rfl⟩ := Quotient.exists_rep t
    have h1 : (!₂[t₀, s'] : PlaneCoord) 1 = s' := rfl
    have h0 : (!₂[t₀, s'] : PlaneCoord) 0 = t₀ := rfl
    have hpos : 0 ≤ s' := by linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
    have h := D.hSmooth₃.2 !₂[t₀, s'] (by rw [h1, abs_of_nonneg hpos]; linarith)
    change D.m₃.stage.map.u (((!₂[t₀, s'] : PlaneCoord) 0 : FloerTime), (!₂[t₀, s'] : PlaneCoord) 1) = _ at h
    rw [h0, h1, if_pos hpos] at h
    exact h
  refine ⟨fun s₀ hs₀ => ?_, fun t s₀ hs₀ => ?_⟩
  · rcases le_or_lt 0 s₀ with h0 | h0
    · have hp := gR.hpre₂₃.2.2.2.1 s₀ h0
      rw [hp.1, hp.2]
      exact hm2_path (s₀ - L'₂) (by linarith [(abs_le.mp hs₀).2])
    · have hp := gR.hpre₂₃.2.2.2.2.1 s₀ h0.le
      rw [hp.1, hp.2]
      exact hm3_path (s₀ + L'₂) (by linarith [(abs_le.mp hs₀).1])
  · by_cases h1 : 1 ≤ s₀
    · rw [gR.hpre₂₃.2.2.2.2.2.1 t s₀ h1]
      exact hm2_map t (s₀ - L'₂) (by linarith [(abs_le.mp hs₀).2])
    · by_cases h2 : s₀ ≤ -1
      · rw [gR.hpre₂₃.2.2.2.2.2.2.1 t s₀ h2]
        exact hm3_map t (s₀ + L'₂) (by linarith [(abs_le.mp hs₀).1])
      · have habs : |s₀| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        have hmid := gR.hpre₂₃.2.2.2.2.2.2.2 t s₀ habs
        rw [hmid.2.2, hm2_map t (s₀ - L'₂) (by linarith), hm3_map t (s₀ + L'₂) (by linarith),
          D.A_r.log_center, smul_zero, smul_zero, add_zero, D.A_r.center]

/-- On `s ≥ -(L'₂ - D.R₀ - 1)`, `gR.d₂₃.glued` agrees with `D.m₂` shifted by `L'₂`;
on `s ≤ L'₂ - D.R₀ - 1`, `gR.d₂₃.glued` agrees with `D.m₃` shifted by `-L'₂`. -/
private lemma d23_agrees_with_shifted_pieces
    {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    {D : SmoothTripleData T p q r s k δ} {L'₂ L'₁ : ℝ}
    (gR : RightIteratedGluing D L'₂ L'₁)
    (hL'₂ : (D.R₀ : ℝ) + 4 ≤ L'₂) :
    (∀ s₀ : ℝ, -(L'₂ - (D.R₀ : ℝ) - 1) ≤ s₀ →
      gR.d₂₃.glued.stage.path.H s₀ = D.m₂.stage.path.H (s₀ - L'₂) ∧
      gR.d₂₃.glued.stage.path.J s₀ = D.m₂.stage.path.J (s₀ - L'₂)) ∧
    (∀ (t : FloerTime) (s₀ : ℝ), -(L'₂ - (D.R₀ : ℝ) - 1) ≤ s₀ →
      gR.d₂₃.glued.stage.map.u (t, s₀) = D.m₂.stage.map.u (t, s₀ - L'₂)) ∧
    (∀ s₀ : ℝ, s₀ ≤ L'₂ - (D.R₀ : ℝ) - 1 →
      gR.d₂₃.glued.stage.path.H s₀ = D.m₃.stage.path.H (s₀ + L'₂) ∧
      gR.d₂₃.glued.stage.path.J s₀ = D.m₃.stage.path.J (s₀ + L'₂)) ∧
    (∀ (t : FloerTime) (s₀ : ℝ), s₀ ≤ L'₂ - (D.R₀ : ℝ) - 1 →
      gR.d₂₃.glued.stage.map.u (t, s₀) = D.m₃.stage.map.u (t, s₀ + L'₂)) := by
  have hneck := d23_const_on_neck gR hL'₂
  have hm2_path : ∀ s' : ℝ, s' ≤ -(D.R₀ : ℝ) →
      D.m₂.stage.path.H s' = r.H ∧ D.m₂.stage.path.J s' = D.m₂.stage.path.minus := fun s' hs' =>
    D.m₂.stage.left s' (by linarith [Nat.cast_le (α := ℝ).mpr D.hR₂])
  have hm3_path : ∀ s' : ℝ, (D.R₀ : ℝ) ≤ s' →
      D.m₃.stage.path.H s' = r.H ∧ D.m₃.stage.path.J s' = D.m₂.stage.path.minus := fun s' hs' => by
    have h := D.m₃.stage.right s' (by linarith [Nat.cast_le (α := ℝ).mpr D.hR₃])
    exact ⟨h.1, h.2.trans D.h₂₃.symm⟩
  have hm2_map : ∀ (t : FloerTime) (s' : ℝ), s' ≤ -(D.R₀ : ℝ) - 1 →
      D.m₂.stage.map.u (t, s') = r.loop t := fun t s' hs' => by
    obtain ⟨t₀, rfl⟩ := Quotient.exists_rep t
    have h1 : (!₂[t₀, s'] : PlaneCoord) 1 = s' := rfl
    have h0 : (!₂[t₀, s'] : PlaneCoord) 0 = t₀ := rfl
    have hneg : s' < 0 := by linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
    have h := D.hSmooth₂.2 !₂[t₀, s'] (by rw [h1, abs_of_neg hneg]; linarith)
    change D.m₂.stage.map.u (((!₂[t₀, s'] : PlaneCoord) 0 : FloerTime), (!₂[t₀, s'] : PlaneCoord) 1) = _ at h
    rw [h0, h1, if_neg (not_le.mpr hneg)] at h
    exact h
  have hm3_map : ∀ (t : FloerTime) (s' : ℝ), (D.R₀ : ℝ) + 1 ≤ s' →
      D.m₃.stage.map.u (t, s') = r.loop t := fun t s' hs' => by
    obtain ⟨t₀, rfl⟩ := Quotient.exists_rep t
    have h1 : (!₂[t₀, s'] : PlaneCoord) 1 = s' := rfl
    have h0 : (!₂[t₀, s'] : PlaneCoord) 0 = t₀ := rfl
    have hpos : 0 ≤ s' := by linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
    have h := D.hSmooth₃.2 !₂[t₀, s'] (by rw [h1, abs_of_nonneg hpos]; linarith)
    change D.m₃.stage.map.u (((!₂[t₀, s'] : PlaneCoord) 0 : FloerTime), (!₂[t₀, s'] : PlaneCoord) 1) = _ at h
    rw [h0, h1, if_pos hpos] at h
    exact h
  refine ⟨fun s₀ hs₀ => ?_, fun t s₀ hs₀ => ?_, fun s₀ hs₀ => ?_, fun t s₀ hs₀ => ?_⟩
  · rcases le_or_lt 0 s₀ with h0 | h0
    · exact gR.hpre₂₃.2.2.2.1 s₀ h0
    · have habs : |s₀| ≤ L'₂ - (D.R₀ : ℝ) - 1 := abs_le.mpr ⟨hs₀, by linarith⟩
      have hc := hneck.1 s₀ habs
      have h2 := hm2_path (s₀ - L'₂) (by linarith)
      exact ⟨hc.1.trans h2.1.symm, hc.2.trans h2.2.symm⟩
  · by_cases h1 : 1 ≤ s₀
    · exact gR.hpre₂₃.2.2.2.2.2.1 t s₀ h1
    · have habs : |s₀| ≤ L'₂ - (D.R₀ : ℝ) - 1 := abs_le.mpr ⟨hs₀, by linarith⟩
      exact (hneck.2 t s₀ habs).trans (hm2_map t (s₀ - L'₂) (by linarith)).symm
  · rcases le_or_lt s₀ 0 with h0 | h0
    · exact gR.hpre₂₃.2.2.2.2.1 s₀ h0
    · have habs : |s₀| ≤ L'₂ - (D.R₀ : ℝ) - 1 := abs_le.mpr ⟨by linarith, hs₀⟩
      have hc := hneck.1 s₀ habs
      have h3 := hm3_path (s₀ + L'₂) (by linarith)
      exact ⟨hc.1.trans h3.1.symm, hc.2.trans h3.2.symm⟩
  · by_cases h1 : s₀ ≤ -1
    · exact gR.hpre₂₃.2.2.2.2.2.2.1 t s₀ h1
    · have habs : |s₀| ≤ L'₂ - (D.R₀ : ℝ) - 1 := abs_le.mpr ⟨by linarith, hs₀⟩
      exact (hneck.2 t s₀ habs).trans (hm3_map t (s₀ + L'₂) (by linarith)).symm

end Section3

/-! ### Section 4: Bounded Right Inverses & Smooth Cutoff-Shift Operators -/

section Section4

open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
  (alongSet alongSet_change alongSet_congr alongNorm_eq_zero mem_targetCarrier_iff
   targetNorm_component component componentSpace sourceSpace four_le_order four_le_pred_order
   inward tube_local tail_glue)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
  (chartWeakDeriv_comp_add_right isChartSobolevVec_smul_smooth)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Models
  (isChartSobolev_of_compact_local)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage
  (canonicalPatch)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube

private lemma tail_congr' {n m : ℕ} {δ N : ℝ} {f g : PlaneCoord → Fin n → ℝ}
    (hfg : f =ᵐ[volume.restrict (endStrip N)] g) (hf : IsFloerTail m δ N f) :
    IsFloerTail m δ N g := by
  obtain ⟨G, hG, hfin⟩ := hf
  refine ⟨G, fun i ab hab => ⟨?_, (hG i ab hab).2.1, (hG i ab hab).2.2⟩, hfin⟩
  exact word_congr_left (hfg.mono fun y hy => congrFun hy i) _ _ (hG i ab hab).1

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

/-! #### 4.1 General translation & smooth cutoff helpers on Sobolev spaces and tails -/

private lemma chartWeakDerivWord_comp_add_right {U : Set PlaneCoord} (v : PlaneCoord) :
    ∀ (w : List PlaneCoord) {f g : PlaneCoord → ℝ},
      chartWeakDerivWord ((fun y => y + v) '' U) w f g →
      chartWeakDerivWord U w (fun y => f (y + v)) (fun y => g (y + v))
  | [], _, _, h => by
    have hmp : MeasurePreserving (fun y : PlaneCoord => y + v) volume volume :=
      measurePreserving_add_right volume v
    have hme : MeasurableEmbedding (fun y : PlaneCoord => y + v) :=
      (Homeomorph.addRight v).measurableEmbedding
    have hpre : (fun y : PlaneCoord => y + v) ⁻¹' ((fun y : PlaneCoord => y + v) '' U) = U :=
      Set.preimage_image_eq U (add_left_injective v)
    have hres : MeasurePreserving (fun y : PlaneCoord => y + v) (volume.restrict U)
        (volume.restrict ((fun y : PlaneCoord => y + v) '' U)) := by
      have h1 := hmp.restrict_preimage_emb hme ((fun y : PlaneCoord => y + v) '' U)
      rwa [hpre] at h1
    exact hres.quasiMeasurePreserving.ae h
  | d :: w, f, g, ⟨hmid, hw, hd⟩ =>
    ⟨fun y => hmid (y + v), chartWeakDerivWord_comp_add_right v w hw,
      chartWeakDeriv_comp_add_right hd⟩

private lemma isChartSobolev_comp_add_right {U : Set PlaneCoord} (v : PlaneCoord) {m : ℕ}
    {f : PlaneCoord → ℝ} (hf : IsChartSobolev ((fun y => y + v) '' U) m 2 f) :
    IsChartSobolev U m 2 (fun y => f (y + v)) := by
  obtain ⟨G, hG⟩ := hf
  have hmp : MeasurePreserving (fun y : PlaneCoord => y + v) volume volume :=
    measurePreserving_add_right volume v
  have hme : MeasurableEmbedding (fun y : PlaneCoord => y + v) :=
    (Homeomorph.addRight v).measurableEmbedding
  have hpre : (fun y : PlaneCoord => y + v) ⁻¹' ((fun y : PlaneCoord => y + v) '' U) = U :=
    Set.preimage_image_eq U (add_left_injective v)
  have hres : MeasurePreserving (fun y : PlaneCoord => y + v) (volume.restrict U)
      (volume.restrict ((fun y : PlaneCoord => y + v) '' U)) := by
    have h1 := hmp.restrict_preimage_emb hme ((fun y : PlaneCoord => y + v) '' U)
    rwa [hpre] at h1
  refine ⟨fun ab y => G ab (y + v), fun ab hab => ?_⟩
  exact ⟨chartWeakDerivWord_comp_add_right v (chartDirectionWord ab) (hG ab hab).1,
    (hG ab hab).2.comp_measurePreserving hres⟩

private lemma isChartSobolev_zero_fn (U : Set PlaneCoord) (m : ℕ) :
    IsChartSobolev U m 2 (fun _ : PlaneCoord => (0 : ℝ)) := by
  have h0 : ∀ w : List PlaneCoord, chartWeakDerivWord U w (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ)) := by
    intro w
    induction w with
    | nil => exact EventuallyEq.rfl
    | cons d w ih =>
      refine ⟨fun _ => 0, ih, locallyIntegrableOn_const 0, locallyIntegrableOn_const 0, fun φ _ => ?_⟩
      simp
  exact ⟨fun _ _ => 0, fun ab _ => ⟨h0 _, Memℒp.zero⟩⟩

private lemma isFloerTail_shift_real {n m : ℕ} {δ N M c : ℝ}
    (hNM : N ≤ M + c) {f : PlaneCoord → Fin n → ℝ}
    (hf : IsFloerTail m δ N f) :
    IsFloerTail m δ M (fun y => f (y + !₂[0, c])) := by
  obtain ⟨G, hG, hlt⟩ := hf
  set v : PlaneCoord := !₂[0, c]
  have hmp : MeasurePreserving (fun y : PlaneCoord => y + v) volume volume :=
    measurePreserving_add_right volume v
  have hme : MeasurableEmbedding (fun y : PlaneCoord => y + v) :=
    (Homeomorph.addRight v).measurableEmbedding
  have himg_strip : (fun y : PlaneCoord => y + v) '' endStrip M = endStrip (M + c) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      change M + c < (y + v) 1
      have hv1 : (y + v) 1 = y 1 + c := by simp [v]
      rw [hv1]; linarith [show M < y 1 from hy]
    · intro hx
      refine ⟨x - v, ?_, sub_add_cancel x v⟩
      change M < (x - v) 1
      have hv1 : (x - v) 1 = x 1 - c := by simp [v]
      rw [hv1]; linarith [show M + c < x 1 from hx]
  have hsub_strip : endStrip (M + c) ⊆ endStrip N := fun x hx =>
    lt_of_le_of_lt hNM hx
  have hres_strip : MeasurePreserving (fun y : PlaneCoord => y + v)
      (volume.restrict (endStrip M)) (volume.restrict (endStrip (M + c))) := by
    have hpre : (fun y : PlaneCoord => y + v) ⁻¹' endStrip (M + c) = endStrip M := by
      rw [← himg_strip]; exact Set.preimage_image_eq _ (add_left_injective v)
    have h1 := hmp.restrict_preimage_emb hme (endStrip (M + c))
    rwa [hpre] at h1
  have hpre_per : (fun y : PlaneCoord => y + v) ⁻¹' endPeriod (M + c) = endPeriod M := by
    ext y
    change (0 ≤ (y + v) 0 ∧ (y + v) 0 < 1 ∧ M + c ≤ (y + v) 1) ↔
      (0 ≤ y 0 ∧ y 0 < 1 ∧ M ≤ y 1)
    have h0 : (y + v) 0 = y 0 := by simp [v]
    have h1 : (y + v) 1 = y 1 + c := by simp [v]
    rw [h0, h1]
    constructor
    · rintro ⟨a, b, d⟩; exact ⟨a, b, by linarith⟩
    · rintro ⟨a, b, d⟩; exact ⟨a, b, by linarith⟩
  have hres_per : MeasurePreserving (fun y : PlaneCoord => y + v)
      (volume.restrict (endPeriod M)) (volume.restrict (endPeriod (M + c))) := by
    have h1 := hmp.restrict_preimage_emb hme (endPeriod (M + c))
    rwa [hpre_per] at h1
  have hsub_per : endPeriod (M + c) ⊆ endPeriod N := fun x hx =>
    ⟨hx.1, hx.2.1, hNM.trans hx.2.2⟩
  refine ⟨fun i ab y => G i ab (y + v), fun i ab hab => ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · change chartWeakDerivWord (endStrip M) (chartDirectionWord ab)
        (fun y => f (y + v) i) (fun y => G i ab (y + v))
      refine chartWeakDerivWord_comp_add_right v (chartDirectionWord ab)
        (f := fun y => f y i) (g := G i ab) ?_
      rw [himg_strip]
      exact word_restrict (isOpen_endStrip (M + c)) (isOpen_endStrip N) hsub_strip _ _ _ (hG i ab hab).1
    · intro y
      dsimp only
      have hcomm : y + planeDir 0 + v = y + v + planeDir 0 := by abel
      rw [hcomm]
      exact (hG i ab hab).2.1 (y + v)
    · exact ((hG i ab hab).2.2.mono_set hsub_strip).comp_measurePreserving hres_strip
  · unfold floerTailJetPow
    refine ENNReal.sum_lt_top.2 fun i _ => ENNReal.sum_lt_top.2 fun ab hab => ?_
    have hexp : ∀ y : PlaneCoord,
        ENNReal.ofReal ((G i ab (y + v)) ^ 2 * Real.exp (2 * δ * y 1)) =
          ENNReal.ofReal (Real.exp (-2 * δ * c)) *
            ENNReal.ofReal ((G i ab (y + v)) ^ 2 * Real.exp (2 * δ * (y + v) 1)) := by
      intro y
      have h1 : (y + v) 1 = y 1 + c := by simp [v]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 1
      rw [h1]
      have ha : -2 * δ * c + 2 * δ * (y 1 + c) = 2 * δ * y 1 := by ring
      calc (G i ab (y + v)) ^ 2 * Real.exp (2 * δ * y 1)
          = (G i ab (y + v)) ^ 2 * (Real.exp (-2 * δ * c) * Real.exp (2 * δ * (y 1 + c))) := by
            rw [← Real.exp_add, ha]
        _ = Real.exp (-2 * δ * c) * ((G i ab (y + v)) ^ 2 * Real.exp (2 * δ * (y 1 + c))) := by ring
    simp_rw [hexp]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      hres_per.lintegral_comp_emb hme (fun x => ENNReal.ofReal ((G i ab x) ^ 2 * Real.exp (2 * δ * x 1)))]
    have hfin_each : (∫⁻ x in endPeriod N, ENNReal.ofReal ((G i ab x) ^ 2 * Real.exp (2 * δ * x 1))) < ⊤ := by
      have h1 := Finset.single_le_sum
        (f := fun ab' => ∫⁻ x in endPeriod N, ENNReal.ofReal ((G i ab' x) ^ 2 * Real.exp (2 * δ * x 1)))
        (fun _ _ => zero_le _) hab
      have h2 := Finset.single_le_sum
        (f := fun i' => ∑ ab' ∈ chartMultiIndices m,
          ∫⁻ x in endPeriod N, ENNReal.ofReal ((G i' ab' x) ^ 2 * Real.exp (2 * δ * x 1)))
        (fun _ _ => zero_le _) (Finset.mem_univ i)
      exact lt_of_le_of_lt (h1.trans h2) hlt
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (lt_of_le_of_lt (lintegral_mono_set hsub_per) hfin_each)

private lemma isFloerTail_of_eq_zero_on' {n m : ℕ} {δ R : ℝ} {q : PlaneCoord → Fin n → ℝ}
    (hq : ∀ y ∈ endStrip R, q y = 0) :
    IsFloerTail m δ R q := by
  have h0 : ∀ i, ∀ w : List PlaneCoord,
      chartWeakDerivWord (endStrip R) w (fun y => q y i) (fun _ => (0 : ℝ)) := by
    intro i w
    have hzero : (fun y => q y i) =ᵐ[volume.restrict (endStrip R)] fun _ => (0 : ℝ) := by
      filter_upwards [ae_restrict_mem (isOpen_endStrip R).measurableSet] with y hy
      simp [hq y hy]
    induction w with
    | nil => exact hzero
    | cons d w ih =>
      refine ⟨fun _ => 0, ih, locallyIntegrableOn_const 0, locallyIntegrableOn_const 0, fun φ _ => ?_⟩
      simp
  refine ⟨fun _ _ _ => 0, fun i ab _ => ⟨h0 i _, fun _ => rfl, aestronglyMeasurable_const⟩, ?_⟩
  simp [floerTailJetPow]

end PureBanach

private lemma isLocalSobolev_congr' {X : FloerCylinderInput} {m : ℕ} {f g : FloerAlong X}
    (hfg : AEEqOnPlane f g) (hf : X.IsLocalSobolev m f) : X.IsLocalSobolev m g := by
  intro P i
  refine (ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.aeInvariant P.region P.isOpen_region
    m 2 ⟨by norm_num, by norm_num⟩ (fun y => P.expr f y i) (fun y => P.expr g y i) ?_ (hf P i)).1
  filter_upwards [ae_restrict_of_ae hfg] with y hy
  simp only [FloerPatch.expr, hy]

private lemma isFloerTail_of_eq_zero_far {x : FloerOperatorDatum}
    (c : FloerNormChoice x.raw) {m : ℕ} (hm : 4 ≤ m) (hmk : m ≤ x.raw.k)
    (b : Bool) (f : FloerAlong x.raw) (hper : IsPeriodicAE f) (hloc : x.raw.IsLocalSobolev m f)
    (R : ℝ) (hzero : ∀ y ∈ endStrip R, f (reflectAt b y) = 0) :
    IsFloerTail m x.raw.δ c.cut (x.raw.tubeExpr b (c.tube b) f) := by
  set g : FloerAlong x.raw := fun y => f (y + (-⌊y 0⌋ : ℤ) • planeDir 0)
  have hgf : ∀ᵐ y : PlaneCoord, g y = f y := by
    have h : ∀ᵐ y : PlaneCoord, ∀ n : ℤ, f (y + n • planeDir 0) = f y :=
      ae_all_iff.2 fun n => Bound.Compact.Core.Shift.periodicAE_zsmul hper n
    filter_upwards [h] with y hy
    exact hy _
  have hgp : Function.Periodic g (planeDir 0) := by
    intro y
    have e0 : (y + planeDir 0) 0 = y 0 + 1 := by simp [planeDir]
    show f (y + planeDir 0 + (-⌊(y + planeDir 0) 0⌋ : ℤ) • planeDir 0) =
      f (y + (-⌊y 0⌋ : ℤ) • planeDir 0)
    rw [e0, Int.floor_add_one]
    congr 1
    rw [neg_add, add_zsmul, neg_one_zsmul]
    abel
  have hg_loc : x.raw.IsLocalSobolev m g :=
    isLocalSobolev_congr' (hgf.mono fun _ h => h.symm) hloc
  have hg_zero : ∀ y ∈ endStrip R, g (reflectAt b y) = 0 := by
    intro y hy
    set k0 : ℤ := -⌊(reflectAt b y) 0⌋
    have hshift_ref : reflectAt b y + k0 • planeDir 0 = reflectAt b (y + k0 • planeDir 0) := by
      cases b with
      | true => rfl
      | false =>
        have e1 : (y + k0 • planeDir 0) 1 = y 1 := by
          rw [← Int.cast_smul_eq_zsmul ℝ]; simp [planeDir]
        simp only [reflectAt, Bool.false_eq_true, if_false, e1]
        abel
    change f (reflectAt b y + k0 • planeDir 0) = 0
    rw [hshift_ref]
    refine hzero (y + k0 • planeDir 0) ?_
    change R < (y + k0 • planeDir 0) 1
    have e1 : (y + k0 • planeDir 0) 1 = y 1 := by
      rw [← Int.cast_smul_eq_zsmul ℝ]; simp [planeDir]
    rw [e1]; exact hy
  have hRfar : IsFloerTail m x.raw.δ (max c.cut (max R 0 + 1))
      (x.raw.tubeExpr b (c.tube b) g) := by
    refine isFloerTail_of_eq_zero_on' fun y hy => ?_
    have hy1 : max c.cut (max R 0 + 1) < y 1 := hy
    have hyR : y ∈ endStrip R := show R < y 1 by
      linarith [le_max_left R 0, le_max_right c.cut (max R 0 + 1)]
    simp only [FloerCylinderInput.tubeExpr, hg_zero y hyR, map_zero]
  obtain ⟨M', hM', hin⟩ := inward c b
  have hper_tube : Function.Periodic (x.raw.tubeExpr b (c.tube b) g) (planeDir 0) := by
    haveI := x.raw.target.σ.manifold
    intro y
    have key : ∀ (t t' : FloerTime) (q q' : x.raw.target.M) (v v' : x.raw.target.E),
        t = t' → q = q' → v = v' →
        (mfderiv x.raw.target.I 𝓘(ℝ, Fin (c.tube b).n → ℝ) ((c.tube b).log t) q v : Fin (c.tube b).n → ℝ) =
          mfderiv x.raw.target.I 𝓘(ℝ, Fin (c.tube b).n → ℝ) ((c.tube b).log t') q' v' := by
      rintro t _ q _ v _ rfl rfl rfl; rfl
    have e0 : (y + planeDir 0) 0 = y 0 + 1 := by simp [planeDir]
    have ec : (((y + planeDir 0) 0 : ℝ) : FloerTime) = ((y 0 : ℝ) : FloerTime) := by
      rw [e0]; exact AddCircle.coe_add_period 1 (y 0)
    have href : reflectAt b (y + planeDir 0) = reflectAt b y + planeDir 0 := by
      cases b with
      | true => rfl
      | false =>
        have e1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir]
        simp only [reflectAt, Bool.false_eq_true, if_false, e1]; abel
    exact key _ _ _ _ _ _ ec (outward_periodic x.raw.map b y) (by rw [href]; exact hgp _)
  have hg_tail := tail_glue x.raw.small.2.1.le hM' _ hper_tube
    (fun z hz => tube_local hm hmk b (c.tube b) M' hin g hg_loc z hz)
    hRfar (le_max_left _ _)
  refine tail_congr' ?_ hg_tail
  have hgf_ref : ∀ᵐ y : PlaneCoord, g (reflectAt b y) = f (reflectAt b y) := by
    cases b with
    | true => exact hgf
    | false =>
      have href : ∀ y : PlaneCoord, reflectAt false y = refl1 y := fun y => by
        ext i; fin_cases i <;> simp [reflectAt, planeDir, refl1_zero, refl1_one]; ring
      simpa only [href] using refl1.measurePreserving.quasiMeasurePreserving.ae hgf
  filter_upwards [ae_restrict_of_ae hgf_ref] with y hy
  simp only [FloerCylinderInput.tubeExpr, hy]

/-- Build an alternate `FloerNormChoice` for `x` replacing the tube on end `b₀` by `A` with cut `≥ M`. -/
private def mkAltNormChoice
    (x : FloerOperatorDatum) (c₀ : FloerNormChoice x.raw) (b₀ : Bool)
    (A : FloerTube (floerOrbitAt x.raw.p x.raw.q b₀)) (M : ℝ)
    (hM0 : 0 ≤ M) (hcM : c₀.cut ≤ M) (hA : x.raw.map.inTube b₀ A M) :
    { c' : FloerNormChoice x.raw // c'.cut = M ∧ c'.tube b₀ = A } := by
  let K : Set PlaneCoord := {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 ≤ 1 ∧ |y 1| ≤ M}
  have hKc : IsCompact K := by
    let e : PlaneCoord ≃L[ℝ] (ℝ × ℝ) :=
      { toFun := fun y => (y 0, y 1)
        invFun := fun z => z.1 • planeDir 0 + z.2 • planeDir 1
        left_inv := fun y => by ext i; fin_cases i <;> simp [planeDir]
        right_inv := fun z => by ext <;> simp [planeDir]
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        continuous_toFun :=
          (EuclideanSpace.proj (0 : Fin 2)).continuous.prod_mk
            (EuclideanSpace.proj (1 : Fin 2)).continuous
        continuous_invFun :=
          (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const) }
    have hKeq : K = e.symm '' (Icc (0 : ℝ) 1 ×ˢ Icc (-M) M) := by
      ext y
      constructor
      · intro hy
        refine ⟨(y 0, y 1), ⟨⟨hy.1, hy.2.1⟩, abs_le.1 hy.2.2⟩, ?_⟩
        exact e.symm_apply_apply y
      · rintro ⟨z, hz, rfl⟩
        have h0 : (e.symm z) 0 = z.1 := by
          change (z.1 • planeDir 0 + z.2 • planeDir 1) 0 = z.1; simp [planeDir]
        have h1 : (e.symm z) 1 = z.2 := by
          change (z.1 • planeDir 0 + z.2 • planeDir 1) 1 = z.2; simp [planeDir]
        exact ⟨by rw [h0]; exact hz.1.1, by rw [h0]; exact hz.1.2,
          by rw [h1]; exact abs_le.2 hz.2⟩
    rw [hKeq]
    exact (isCompact_Icc.prod isCompact_Icc).image e.symm.continuous
  have hcov_ex := hKc.elim_finite_subcover
    (fun z : PlaneCoord => (canonicalPatch x z).1.region)
    (fun z => (canonicalPatch x z).1.isOpen_region)
    (fun z _ => Set.mem_iUnion.mpr ⟨z, (canonicalPatch x z).2⟩)
  let t : Finset PlaneCoord := Classical.choose hcov_ex
  have ht : K ⊆ ⋃ i ∈ t, (canonicalPatch x i).1.region := Classical.choose_spec hcov_ex
  classical
  let eqv : t ≃ Fin t.card := t.equivFin
  let tubeFn : ∀ b : Bool, FloerTube (floerOrbitAt x.raw.p x.raw.q b) := fun b =>
    if h : b = b₀ then h ▸ A else c₀.tube b
  let c' : FloerNormChoice x.raw :=
    { cut := M
      zero_le_cut := hM0
      tube := tubeFn
      inTube := fun b y hy => by
        dsimp only [tubeFn]
        split_ifs with hb
        · subst hb; exact hA y hy
        · exact c₀.inTube b y (hcM.trans hy)
      m := t.card
      patch := fun j => (canonicalPatch x (eqv.symm j).val).1
      covers := fun y hy => by
        obtain ⟨z, hz, hyz⟩ := Set.mem_iUnion₂.mp (ht hy)
        refine Set.mem_iUnion.mpr ⟨eqv ⟨z, hz⟩, ?_⟩
        have hsub : (eqv.symm (eqv ⟨z, hz⟩)).val = z :=
          congrArg Subtype.val (eqv.symm_apply_apply ⟨z, hz⟩)
        change y ∈ (canonicalPatch x (eqv.symm (eqv ⟨z, hz⟩)).val).1.region
        rw [hsub]
        exact hyz }
  exact ⟨c', rfl, by simp [c', tubeFn]⟩

/-- Right-supported smooth cutoff + shift preserves `alongSet`. -/
private lemma cutShift_mem_alongSet_right
    {T : FloerTarget} {p q₁ q₂ : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m_src : FloerModelledDatum T p q₁ k δ) (m_dst : FloerModelledDatum T p q₂ k δ)
    (c_src : FloerNormChoice m_src.stage.includeData.1.raw)
    (c_dst : FloerNormChoice m_dst.stage.includeData.1.raw)
    {m : ℕ} (hm : 4 ≤ m) (hmk : m ≤ k)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (a₀ a₁ c : ℝ)
    (hφ0 : ∀ s ≤ a₀, φ s = 0) (hφ1 : ∀ s, a₁ ≤ s → φ s = 1)
    (hmap : ∀ (t : FloerTime) (s : ℝ), a₀ - 1 ≤ s →
      m_dst.stage.map.u (t, s) = m_src.stage.map.u (t, s + c))
    {f : FloerAlong m_src.stage.includeData.1.raw}
    (hf : f ∈ alongSet m_src.stage.includeData.1 c_src m) :
    (fun y : PlaneCoord => φ (y 1) • f (y + !₂[0, c])) ∈
      alongSet m_dst.stage.includeData.1 c_dst m := by
  set v : PlaneCoord := !₂[0, c]
  set g : FloerAlong m_dst.stage.includeData.1.raw := fun y => φ (y 1) • f (y + v)
  have hper : IsPeriodicAE g := by
    filter_upwards [Seminorm.ae_shift v hf.1] with y hy
    have h1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir]
    have hc : y + planeDir 0 + v = y + v + planeDir 0 := by abel
    simp only [g, h1, hc, hy]
  have hloc : m_dst.stage.includeData.1.raw.IsLocalSobolev m g := by
    intro P i
    refine isChartSobolev_of_compact_local P.isOpen_region P.isCompact_closure fun z hz => ?_
    by_cases hz0 : z 1 < a₀
    · let O : Set PlaneCoord := {y : PlaneCoord | y 1 < a₀}
      have hOo : IsOpen O := isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const
      refine ⟨O, hOo, hz0, ?_⟩
      refine (ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.aeInvariant O hOo m 2
        ⟨by norm_num, by norm_num⟩ (fun _ => (0 : ℝ)) (fun y => P.expr g y i) ?_
        (isChartSobolev_zero_fn O m)).1
      filter_upwards [ae_restrict_mem hOo.measurableSet] with y hy
      have h0 : φ (y 1) = 0 := hφ0 (y 1) (le_of_lt hy)
      simp only [FloerPatch.expr, g, h0, zero_smul, map_zero, Pi.zero_apply]
    · push_neg at hz0
      have huc := outward_cont m_dst.stage.map true
      let O : Set PlaneCoord := {y : PlaneCoord | a₀ - 1 < y 1}
      have hOo : IsOpen O := isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous
      let b0 : T.M := P.base
      have hS : IsOpen ({y : PlaneCoord | m_dst.stage.map.outward true y ∈
          (extChartAt T.I b0).source} ∩ O) :=
        ((isOpen_extChartAt_source b0 : IsOpen (extChartAt T.I b0).source).preimage huc).inter hOo
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hS z ⟨P.inPatch hz, by change a₀ - 1 < z 1; linarith⟩
      have hclos : closedBall z (r / 2) ⊆
          {y : PlaneCoord | m_dst.stage.map.outward true y ∈
            (extChartAt T.I b0).source} ∩ O :=
        (closedBall_subset_ball (by linarith)).trans hsub
      let P' : FloerPatch m_src.stage.includeData.1.raw :=
        { base := P.base
          dim := P.dim
          frame := P.frame
          region := ball (z + v) (r / 2)
          isOpen_region := isOpen_ball
          isCompact_closure :=
            (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
          inPatch := fun w hw => by
            have hw1 : w ∈ closedBall (z + v) (r / 2) := closure_ball_subset_closedBall hw
            have hwc : w - v ∈ closedBall z (r / 2) := by
              rw [mem_closedBall, dist_eq_norm] at hw1 ⊢
              have heq : w - v - z = w - (z + v) := by abel
              rwa [heq]
            have hmem := hclos hwc
            have hu : m_dst.stage.map.outward true (w - v) = m_src.stage.map.outward true w := by
              change m_dst.stage.map.u (((w - v) 0 : FloerTime), (w - v) 1) =
                m_src.stage.map.u ((w 0 : FloerTime), w 1)
              have h0 : (w - v) 0 = w 0 := by simp [v]
              have h1 : (w - v) 1 = w 1 - c := by simp [v]
              have hmem2 : a₀ - 1 ≤ w 1 - c := by rw [← h1]; exact le_of_lt hmem.2
              rw [h0, h1, hmap (w 0 : FloerTime) (w 1 - c) hmem2]
              congr 2; ring
            change m_src.stage.map.outward true w ∈ (extChartAt T.I b0).source
            rw [← hu]; exact hmem.1 }
      have himg : (fun y : PlaneCoord => y + v) '' ball z (r / 2) = ball (z + v) (r / 2) := by
        ext w; constructor
        · rintro ⟨y, hy, rfl⟩
          rw [mem_ball, dist_eq_norm] at hy ⊢
          have heq : y + v - (z + v) = y - z := by abel
          rwa [heq]
        · intro hw
          refine ⟨w - v, ?_, sub_add_cancel w v⟩
          rw [mem_ball, dist_eq_norm] at hw ⊢
          have heq : w - v - z = w - (z + v) := by abel
          rwa [heq]
      have htr : IsChartSobolevVec (ball z (r / 2)) m 2 (fun y => P'.expr f (y + v)) := fun j => by
        have hfP' : IsChartSobolev (ball (z + v) (r / 2)) m 2 (fun x => P'.expr f x j) := hf.2.1 P' j
        rw [← himg] at hfP'
        exact isChartSobolev_comp_add_right v hfP'
      have hsm : IsChartSobolevVec (ball z (r / 2)) m 2
          (fun y => φ (y 1) • P'.expr f (y + v)) :=
        isChartSobolevVec_smul_smooth isOpen_ball
          ((isCompact_closedBall _ _).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall)
          (hφ.comp (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff) htr
      refine ⟨ball z (r / 2), isOpen_ball, mem_ball_self (by linarith), ?_⟩
      refine (ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.aeInvariant (ball z (r / 2))
        isOpen_ball m 2 ⟨by norm_num, by norm_num⟩
        (fun y => (φ (y 1) • P'.expr f (y + v)) i) (fun y => P.expr g y i) ?_ (hsm i)).1
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
      have hyO : a₀ - 1 < y 1 := (hclos (ball_subset_closedBall hy)).2
      have hpt : m_dst.stage.map.outward true y = m_src.stage.map.outward true (y + v) := by
        change m_dst.stage.map.u ((y 0 : FloerTime), y 1) =
          m_src.stage.map.u (((y + v) 0 : FloerTime), (y + v) 1)
        have h0 : (y + v) 0 = y 0 := by simp [v]
        have h1 : (y + v) 1 = y 1 + c := by simp [v]
        rw [h0, h1, hmap _ _ hyO.le]
      have hmf : ∀ (x₁ x₂ : T.M), x₁ = x₂ →
          (mfderiv T.I 𝓘(ℝ, T.E) (extChartAt T.I b0) x₁ (f (y + v)) : T.E) =
            mfderiv T.I 𝓘(ℝ, T.E) (extChartAt T.I b0) x₂ (f (y + v)) := by
        rintro _ _ rfl; rfl
      show φ (y 1) • P.frame (mfderiv T.I 𝓘(ℝ, T.E) (extChartAt T.I b0)
            (m_src.stage.map.outward true (y + v)) (f (y + v))) i =
          P.frame (mfderiv T.I 𝓘(ℝ, T.E) (extChartAt T.I b0)
            (m_dst.stage.map.outward true y) (φ (y 1) • f (y + v))) i
      rw [_root_.map_smul, _root_.map_smul, Pi.smul_apply, hmf _ _ hpt.symm]
  -- Build alternate norm choice for `m_dst` with `tube true = c_src.tube true`
  set M : ℝ := max (max c_dst.cut 0) (max (max a₀ a₁) (c_src.cut - c) + 2)
  have hM0 : 0 ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hcM : c_dst.cut ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hA : m_dst.stage.map.inTube true (c_src.tube true) M := fun y hy => by
    have hya : a₀ - 1 ≤ y 1 := by
      have h1 : a₀ ≤ max a₀ a₁ := le_max_left _ _
      have h2 : max a₀ a₁ + 2 ≤ M := by
        have := le_max_left (max a₀ a₁) (c_src.cut - c)
        have := le_max_right (max c_dst.cut 0) (max (max a₀ a₁) (c_src.cut - c) + 2)
        linarith
      linarith
    have hpt : m_dst.stage.map.outward true y = m_src.stage.map.outward true (y + v) := by
      change m_dst.stage.map.u ((y 0 : FloerTime), y 1) =
        m_src.stage.map.u (((y + v) 0 : FloerTime), (y + v) 1)
      have h0 : (y + v) 0 = y 0 := by simp [v]
      have h1 : (y + v) 1 = y 1 + c := by simp [v]
      rw [h0, h1, hmap _ _ hya]
    have h0 : (y + v) 0 = y 0 := by simp [v]
    have h1 : c_src.cut ≤ (y + v) 1 := by
      have hv1 : (y + v) 1 = y 1 + c := by simp [v]
      have hle : c_src.cut - c + 2 ≤ M := by
        have := le_max_right (max a₀ a₁) (c_src.cut - c)
        have := le_max_right (max c_dst.cut 0) (max (max a₀ a₁) (c_src.cut - c) + 2)
        linarith
      linarith
    change m_dst.stage.map.outward true y ∈ (c_src.tube true).image (y 0 : FloerTime)
    rw [hpt, ← h0]
    exact c_src.inTube true (y + v) h1
  let cAltPack := mkAltNormChoice
    m_dst.stage.includeData.1 c_dst true (c_src.tube true) M hM0 hcM hA
  let cAlt := cAltPack.1
  have hmem_alt : g ∈ alongSet m_dst.stage.includeData.1 cAlt m := by
    refine ⟨hper, hloc, fun b => ?_⟩
    cases b with
    | false =>
      refine isFloerTail_of_eq_zero_far cAlt hm hmk false g hper hloc (max (-a₀) 0 + 1) fun y hy => ?_
      have hr1 : (reflectAt false y) 1 = -(y 1) := by simp [reflectAt, planeDir]; ring
      have hle : (reflectAt false y) 1 ≤ a₀ := by
        rw [hr1]
        have h1 : max (-a₀) 0 + 1 < y 1 := hy
        linarith [le_max_left (-a₀) 0]
      simp only [g, hφ0 _ hle, zero_smul]
    | true =>
      have hNM : c_src.cut ≤ M + c := by
        have := le_max_right (max a₀ a₁) (c_src.cut - c)
        have := le_max_right (max c_dst.cut 0) (max (max a₀ a₁) (c_src.cut - c) + 2)
        linarith
      have hsh := isFloerTail_shift_real (δ := δ) hNM (hf.2.2 true)
      have hcAlt_cut : cAlt.cut = M := cAltPack.2.1
      have hcAlt_tube : cAlt.tube true = c_src.tube true := cAltPack.2.2
      rw [hcAlt_cut, hcAlt_tube]
      refine tail_congr' ?_ hsh
      filter_upwards [ae_restrict_mem (isOpen_endStrip M).measurableSet] with y hy
      have hya1 : a₁ ≤ y 1 := by
        have h1 : a₁ ≤ max a₀ a₁ := le_max_right _ _
        have h2 : max a₀ a₁ + 2 ≤ M := by
          have := le_max_left (max a₀ a₁) (c_src.cut - c)
          have := le_max_right (max c_dst.cut 0) (max (max a₀ a₁) (c_src.cut - c) + 2)
          linarith
        linarith [show M < y 1 from hy]
      have hya0 : a₀ - 1 ≤ y 1 := by
        have h1 : a₀ ≤ max a₀ a₁ := le_max_left _ _
        have h2 : max a₀ a₁ + 2 ≤ M := by
          have := le_max_left (max a₀ a₁) (c_src.cut - c)
          have := le_max_right (max c_dst.cut 0) (max (max a₀ a₁) (c_src.cut - c) + 2)
          linarith
        linarith [show M < y 1 from hy]
      have h0 : (y + v) 0 = y 0 := by simp [v]
      have hpt : m_dst.stage.map.outward true y = m_src.stage.map.outward true (y + v) := by
        change m_dst.stage.map.u ((y 0 : FloerTime), y 1) =
          m_src.stage.map.u (((y + v) 0 : FloerTime), (y + v) 1)
        have h1 : (y + v) 1 = y 1 + c := by simp [v]
        rw [h0, h1, hmap _ _ hya0]
      let A : FloerTube p := c_src.tube true
      show mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (((y + v) 0 : ℝ) : FloerTime))
            (m_src.stage.map.outward true (y + v)) (f (y + v)) =
          mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log ((y 0 : ℝ) : FloerTime))
            (m_dst.stage.map.outward true y) (φ (y 1) • f (y + v))
      rw [hφ1 _ hya1, one_smul]
      have key : ∀ (t₁ t₂ : FloerTime) (x₁ x₂ : T.M) (u : T.E),
          t₁ = t₂ → x₁ = x₂ →
          (mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log t₁) x₁ u : Fin A.n → ℝ) =
            mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log t₂) x₂ u := by
        rintro _ _ _ _ _ rfl rfl; rfl
      exact key _ _ _ _ _ (congrArg (fun r : ℝ => (r : FloerTime)) h0) hpt.symm
  exact alongSet_change cAlt c_dst m hm hmk hmem_alt

/-- Left-supported smooth cutoff + shift preserves `alongSet`. -/
private lemma cutShift_mem_alongSet_left
    {T : FloerTarget} {p₁ p₂ q : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m_src : FloerModelledDatum T p₁ q k δ) (m_dst : FloerModelledDatum T p₂ q k δ)
    (c_src : FloerNormChoice m_src.stage.includeData.1.raw)
    (c_dst : FloerNormChoice m_dst.stage.includeData.1.raw)
    {m : ℕ} (hm : 4 ≤ m) (hmk : m ≤ k)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (b₀ b₁ c : ℝ)
    (hφ0 : ∀ s, b₀ ≤ s → φ s = 0) (hφ1 : ∀ s ≤ b₁, φ s = 1)
    (hmap : ∀ (t : FloerTime) (s : ℝ), s ≤ b₀ + 1 →
      m_dst.stage.map.u (t, s) = m_src.stage.map.u (t, s + c))
    {f : FloerAlong m_src.stage.includeData.1.raw}
    (hf : f ∈ alongSet m_src.stage.includeData.1 c_src m) :
    (fun y : PlaneCoord => φ (y 1) • f (y + !₂[0, c])) ∈
      alongSet m_dst.stage.includeData.1 c_dst m := by
  set v : PlaneCoord := !₂[0, c]
  set g : FloerAlong m_dst.stage.includeData.1.raw := fun y => φ (y 1) • f (y + v)
  have hper : IsPeriodicAE g := by
    filter_upwards [Seminorm.ae_shift v hf.1] with y hy
    have h1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir]
    have hc : y + planeDir 0 + v = y + v + planeDir 0 := by abel
    simp only [g, h1, hc, hy]
  have hloc : m_dst.stage.includeData.1.raw.IsLocalSobolev m g := by
    intro P i
    refine isChartSobolev_of_compact_local P.isOpen_region P.isCompact_closure fun z hz => ?_
    by_cases hz0 : b₀ < z 1
    · let O : Set PlaneCoord := {y : PlaneCoord | b₀ < y 1}
      have hOo : IsOpen O := isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous
      refine ⟨O, hOo, hz0, ?_⟩
      refine (ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.aeInvariant O hOo m 2
        ⟨by norm_num, by norm_num⟩ (fun _ => (0 : ℝ)) (fun y => P.expr g y i) ?_
        (isChartSobolev_zero_fn O m)).1
      filter_upwards [ae_restrict_mem hOo.measurableSet] with y hy
      have h0 : φ (y 1) = 0 := hφ0 (y 1) (le_of_lt hy)
      simp only [FloerPatch.expr, g, h0, zero_smul, map_zero, Pi.zero_apply]
    · push_neg at hz0
      have huc := outward_cont m_dst.stage.map true
      let O : Set PlaneCoord := {y : PlaneCoord | y 1 < b₀ + 1}
      have hOo : IsOpen O := isOpen_lt (EuclideanSpace.proj (1 : Fin 2)).continuous continuous_const
      let b0 : T.M := P.base
      have hS : IsOpen ({y : PlaneCoord | m_dst.stage.map.outward true y ∈
          (extChartAt T.I b0).source} ∩ O) :=
        ((isOpen_extChartAt_source b0 : IsOpen (extChartAt T.I b0).source).preimage huc).inter hOo
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hS z ⟨P.inPatch hz, by change z 1 < b₀ + 1; linarith⟩
      have hclos : closedBall z (r / 2) ⊆
          {y : PlaneCoord | m_dst.stage.map.outward true y ∈
            (extChartAt T.I b0).source} ∩ O :=
        (closedBall_subset_ball (by linarith)).trans hsub
      let P' : FloerPatch m_src.stage.includeData.1.raw :=
        { base := P.base
          dim := P.dim
          frame := P.frame
          region := ball (z + v) (r / 2)
          isOpen_region := isOpen_ball
          isCompact_closure :=
            (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
          inPatch := fun w hw => by
            have hw1 : w ∈ closedBall (z + v) (r / 2) := closure_ball_subset_closedBall hw
            have hwc : w - v ∈ closedBall z (r / 2) := by
              rw [mem_closedBall, dist_eq_norm] at hw1 ⊢
              have heq : w - v - z = w - (z + v) := by abel
              rwa [heq]
            have hmem := hclos hwc
            have hu : m_dst.stage.map.outward true (w - v) = m_src.stage.map.outward true w := by
              change m_dst.stage.map.u (((w - v) 0 : FloerTime), (w - v) 1) =
                m_src.stage.map.u ((w 0 : FloerTime), w 1)
              have h0 : (w - v) 0 = w 0 := by simp [v]
              have h1 : (w - v) 1 = w 1 - c := by simp [v]
              have hmem2 : w 1 - c ≤ b₀ + 1 := by rw [← h1]; exact le_of_lt hmem.2
              rw [h0, h1, hmap (w 0 : FloerTime) (w 1 - c) hmem2]
              congr 2; ring
            change m_src.stage.map.outward true w ∈ (extChartAt T.I b0).source
            rw [← hu]; exact hmem.1 }
      have himg : (fun y : PlaneCoord => y + v) '' ball z (r / 2) = ball (z + v) (r / 2) := by
        ext w; constructor
        · rintro ⟨y, hy, rfl⟩
          rw [mem_ball, dist_eq_norm] at hy ⊢
          have heq : y + v - (z + v) = y - z := by abel
          rwa [heq]
        · intro hw
          refine ⟨w - v, ?_, sub_add_cancel w v⟩
          rw [mem_ball, dist_eq_norm] at hw ⊢
          have heq : w - v - z = w - (z + v) := by abel
          rwa [heq]
      have htr : IsChartSobolevVec (ball z (r / 2)) m 2 (fun y => P'.expr f (y + v)) := fun j => by
        have hfP' : IsChartSobolev (ball (z + v) (r / 2)) m 2 (fun x => P'.expr f x j) := hf.2.1 P' j
        rw [← himg] at hfP'
        exact isChartSobolev_comp_add_right v hfP'
      have hsm : IsChartSobolevVec (ball z (r / 2)) m 2
          (fun y => φ (y 1) • P'.expr f (y + v)) :=
        isChartSobolevVec_smul_smooth isOpen_ball
          ((isCompact_closedBall _ _).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall)
          (hφ.comp (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff) htr
      refine ⟨ball z (r / 2), isOpen_ball, mem_ball_self (by linarith), ?_⟩
      refine (ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.aeInvariant (ball z (r / 2))
        isOpen_ball m 2 ⟨by norm_num, by norm_num⟩
        (fun y => (φ (y 1) • P'.expr f (y + v)) i) (fun y => P.expr g y i) ?_ (hsm i)).1
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
      have hyO : y 1 < b₀ + 1 := (hclos (ball_subset_closedBall hy)).2
      have hpt : m_dst.stage.map.outward true y = m_src.stage.map.outward true (y + v) := by
        change m_dst.stage.map.u ((y 0 : FloerTime), y 1) =
          m_src.stage.map.u (((y + v) 0 : FloerTime), (y + v) 1)
        have h0 : (y + v) 0 = y 0 := by simp [v]
        have h1 : (y + v) 1 = y 1 + c := by simp [v]
        rw [h0, h1, hmap _ _ hyO.le]
      have hmf : ∀ (x₁ x₂ : T.M), x₁ = x₂ →
          (mfderiv T.I 𝓘(ℝ, T.E) (extChartAt T.I b0) x₁ (f (y + v)) : T.E) =
            mfderiv T.I 𝓘(ℝ, T.E) (extChartAt T.I b0) x₂ (f (y + v)) := by
        rintro _ _ rfl; rfl
      show φ (y 1) • P.frame (mfderiv T.I 𝓘(ℝ, T.E) (extChartAt T.I b0)
            (m_src.stage.map.outward true (y + v)) (f (y + v))) i =
          P.frame (mfderiv T.I 𝓘(ℝ, T.E) (extChartAt T.I b0)
            (m_dst.stage.map.outward true y) (φ (y 1) • f (y + v))) i
      rw [_root_.map_smul, _root_.map_smul, Pi.smul_apply, hmf _ _ hpt.symm]
  -- Build alternate norm choice for `m_dst` with `tube false = c_src.tube false`
  set M : ℝ := max (max c_dst.cut 0) (max (max (-b₀) (-b₁)) (c_src.cut + c) + 2)
  have hM0 : 0 ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hcM : c_dst.cut ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hA : m_dst.stage.map.inTube false (c_src.tube false) M := fun y hy => by
    have hyb : -(y 1) ≤ b₀ + 1 := by
      have h1 : -b₀ ≤ max (-b₀) (-b₁) := le_max_left _ _
      have h2 : max (-b₀) (-b₁) + 2 ≤ M := by
        have := le_max_left (max (-b₀) (-b₁)) (c_src.cut + c)
        have := le_max_right (max c_dst.cut 0) (max (max (-b₀) (-b₁)) (c_src.cut + c) + 2)
        linarith
      linarith
    have hpt : m_dst.stage.map.outward false y = m_src.stage.map.outward false (y + !₂[0, -c]) := by
      change m_dst.stage.map.u ((y 0 : FloerTime), -(y 1)) =
        m_src.stage.map.u (((y + !₂[0, -c]) 0 : FloerTime), -((y + !₂[0, -c]) 1))
      have h0 : (y + !₂[0, -c]) 0 = y 0 := by simp
      have h1 : (y + !₂[0, -c]) 1 = y 1 - c := by simp [sub_eq_add_neg]
      rw [h0, h1, hmap _ _ hyb]
      congr 2; ring
    have h0 : (y + !₂[0, -c]) 0 = y 0 := by simp
    have h1 : c_src.cut ≤ (y + !₂[0, -c]) 1 := by
      have hv1 : (y + !₂[0, -c]) 1 = y 1 - c := by simp [sub_eq_add_neg]
      have hle : c_src.cut + c + 2 ≤ M := by
        have := le_max_right (max (-b₀) (-b₁)) (c_src.cut + c)
        have := le_max_right (max c_dst.cut 0) (max (max (-b₀) (-b₁)) (c_src.cut + c) + 2)
        linarith
      linarith
    change m_dst.stage.map.outward false y ∈ (c_src.tube false).image (y 0 : FloerTime)
    rw [hpt, ← h0]
    exact c_src.inTube false (y + !₂[0, -c]) h1
  let cAltPack := mkAltNormChoice
    m_dst.stage.includeData.1 c_dst false (c_src.tube false) M hM0 hcM hA
  let cAlt := cAltPack.1
  have hmem_alt : g ∈ alongSet m_dst.stage.includeData.1 cAlt m := by
    refine ⟨hper, hloc, fun b => ?_⟩
    cases b with
    | true =>
      refine isFloerTail_of_eq_zero_far cAlt hm hmk true g hper hloc (max b₀ 0 + 1) fun y hy => ?_
      have hge : b₀ ≤ y 1 := by
        have h1 : max b₀ 0 + 1 < y 1 := hy
        linarith [le_max_left b₀ 0]
      simp only [g, reflectAt, ↓reduceIte, hφ0 _ hge, zero_smul]
    | false =>
      have hNM : c_src.cut ≤ M + (-c) := by
        have := le_max_right (max (-b₀) (-b₁)) (c_src.cut + c)
        have := le_max_right (max c_dst.cut 0) (max (max (-b₀) (-b₁)) (c_src.cut + c) + 2)
        linarith
      have hsh := isFloerTail_shift_real (δ := δ) hNM (hf.2.2 false)
      have hcAlt_cut : cAlt.cut = M := cAltPack.2.1
      have hcAlt_tube : cAlt.tube false = c_src.tube false := cAltPack.2.2
      rw [hcAlt_cut, hcAlt_tube]
      refine tail_congr' ?_ hsh
      filter_upwards [ae_restrict_mem (isOpen_endStrip M).measurableSet] with y hy
      have hr1 : (reflectAt false y) 1 = -(y 1) := by simp [reflectAt, planeDir]; ring
      have hyb1 : -(y 1) ≤ b₁ := by
        have h1 : -b₁ ≤ max (-b₀) (-b₁) := le_max_right _ _
        have h2 : max (-b₀) (-b₁) + 2 ≤ M := by
          have := le_max_left (max (-b₀) (-b₁)) (c_src.cut + c)
          have := le_max_right (max c_dst.cut 0) (max (max (-b₀) (-b₁)) (c_src.cut + c) + 2)
          linarith
        linarith [show M < y 1 from hy]
      have hyb0 : -(y 1) ≤ b₀ + 1 := by
        have h1 : -b₀ ≤ max (-b₀) (-b₁) := le_max_left _ _
        have h2 : max (-b₀) (-b₁) + 2 ≤ M := by
          have := le_max_left (max (-b₀) (-b₁)) (c_src.cut + c)
          have := le_max_right (max c_dst.cut 0) (max (max (-b₀) (-b₁)) (c_src.cut + c) + 2)
          linarith
        linarith [show M < y 1 from hy]
      have h0 : (y + !₂[0, -c]) 0 = y 0 := by simp
      have hpt : m_dst.stage.map.outward false y = m_src.stage.map.outward false (y + !₂[0, -c]) := by
        change m_dst.stage.map.u ((y 0 : FloerTime), -(y 1)) =
          m_src.stage.map.u (((y + !₂[0, -c]) 0 : FloerTime), -((y + !₂[0, -c]) 1))
        have h1 : (y + !₂[0, -c]) 1 = y 1 - c := by simp [sub_eq_add_neg]
        rw [h0, h1, hmap _ _ hyb0]
        congr 2; ring
      have href_shift : reflectAt false (y + !₂[0, -c]) = reflectAt false y + v := by
        ext i; fin_cases i <;> simp [reflectAt, planeDir, v]; ring
      let A : FloerTube q := c_src.tube false
      show mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (((y + !₂[0, -c]) 0 : ℝ) : FloerTime))
            (m_src.stage.map.outward false (y + !₂[0, -c])) (f (reflectAt false (y + !₂[0, -c]))) =
          mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log ((y 0 : ℝ) : FloerTime))
            (m_dst.stage.map.outward false y) (φ ((reflectAt false y) 1) • f (reflectAt false y + v))
      rw [hr1, hφ1 _ hyb1, one_smul, href_shift]
      have key : ∀ (t₁ t₂ : FloerTime) (x₁ x₂ : T.M) (u : T.E),
          t₁ = t₂ → x₁ = x₂ →
          (mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log t₁) x₁ u : Fin A.n → ℝ) =
            mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log t₂) x₂ u := by
        rintro _ _ _ _ _ rfl rfl; rfl
      exact key _ _ _ _ _ (congrArg (fun r : ℝ => (r : FloerTime)) h0) hpt.symm
  exact alongSet_change cAlt c_dst m hm hmk hmem_alt

/-- Closed-graph constructor for continuous linear cutoff-shift maps on `FloerSourceModel`. -/
private lemma mkCutShiftSource
    {T : FloerTarget} {p₁ q₁ p₂ q₂ : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m_src : FloerModelledDatum T p₁ q₁ k δ) (m_dst : FloerModelledDatum T p₂ q₂ k δ)
    (φ : ℝ → ℝ) (c : ℝ)
    (hmem : ∀ ξ ∈ m_src.src.choice.sourceCarrier,
      (fun y : PlaneCoord => φ (y 1) • ξ (y + !₂[0, c])) ∈ m_dst.src.choice.sourceCarrier) :
    ∃ L : m_src.W →L[ℝ] m_dst.W,
      ∀ (w : m_src.W) (ξ : PlaneCoord → T.E),
        m_src.src.rel w ξ → m_dst.src.rel (L w) (fun y => φ (y 1) • ξ (y + !₂[0, c])) := by
  set v : PlaneCoord := !₂[0, c]
  have hex : ∀ w : m_src.W, ∃ u : m_dst.W, ∀ ξ,
      m_src.src.rel w ξ → m_dst.src.rel u (fun y => φ (y 1) • ξ (y + v)) := by
    intro w
    obtain ⟨ξ₀, hξ₀⟩ := m_src.src.isRealization.exists_rep w
    have hm0 := hmem ξ₀ (m_src.src.isRealization.rep_mem w ξ₀ hξ₀)
    obtain ⟨u, hu⟩ := m_dst.src.isRealization.surj _ hm0
    refine ⟨u, fun ξ hξ => ?_⟩
    have hae := sourceModel_rel_ae_eq m_src.src hξ₀ hξ
    have hae' : AEEqOnPlane (fun y => φ (y 1) • ξ₀ (y + v)) (fun y => φ (y 1) • ξ (y + v)) := by
      filter_upwards [(measurePreserving_add_right volume v).quasiMeasurePreserving.ae hae] with y hy
      rw [hy]
    exact m_dst.src.ae_rep u _ _ hu hae' (hmem ξ (m_src.src.isRealization.rep_mem w ξ hξ))
  choose fn hfn using hex
  let L0 : m_src.W →ₗ[ℝ] m_dst.W :=
    { toFun := fn
      map_add' := fun w₁ w₂ => by
        obtain ⟨ξ₁, hξ₁⟩ := m_src.src.isRealization.exists_rep w₁
        obtain ⟨ξ₂, hξ₂⟩ := m_src.src.isRealization.exists_rep w₂
        have h12 := hfn (w₁ + w₂) (ξ₁ + ξ₂) (m_src.src.isRealization.rel_add _ _ _ _ hξ₁ hξ₂)
        have hsum : (fun y : PlaneCoord => φ (y 1) • (ξ₁ + ξ₂) (y + v)) =
            (fun y => φ (y 1) • ξ₁ (y + v)) + (fun y => φ (y 1) • ξ₂ (y + v)) := by
          ext y; simp [smul_add]
        rw [hsum] at h12
        exact m_dst.src.rel_injective h12
          (m_dst.src.isRealization.rel_add _ _ _ _ (hfn w₁ ξ₁ hξ₁) (hfn w₂ ξ₂ hξ₂))
      map_smul' := fun r w => by
        obtain ⟨ξ, hξ⟩ := m_src.src.isRealization.exists_rep w
        have hr := hfn (r • w) (r • ξ) (m_src.src.isRealization.rel_smul r _ _ hξ)
        have hsm : (fun y : PlaneCoord => φ (y 1) • (r • ξ) (y + v)) =
            r • (fun y => φ (y 1) • ξ (y + v)) := by
          ext y; rw [Pi.smul_apply, Pi.smul_apply, smul_comm]
        rw [hsm] at hr
        exact m_dst.src.rel_injective hr
          (m_dst.src.isRealization.rel_smul r _ _ (hfn w ξ hξ)) }
  have hcont : Continuous L0 := by
    refine L0.continuous_of_seq_closed_graph fun u w y hu hy => ?_
    have hv : Tendsto (fun n => u n - w) atTop (𝓝 0) := by simpa using hu.sub_const w
    set z : m_dst.W := y - L0 w
    have hLv : Tendsto (fun n => L0 (u n - w)) atTop (𝓝 z) := by
      simp only [map_sub]; exact hy.sub_const (L0 w)
    have hev : ∀ n : ℕ, ∀ᶠ j in atTop,
        ‖u j - w‖ ≤ (1 / 2 : ℝ) ^ n ∧ ‖L0 (u j - w) - z‖ ≤ (1 / 2 : ℝ) ^ n := fun n =>
      ((tendsto_zero_iff_norm_tendsto_zero.1 hv).eventually_le_const (by positivity)).and
        ((tendsto_iff_norm_sub_tendsto_zero.1 hLv).eventually_le_const (by positivity))
    obtain ⟨ψ, -, hψ⟩ := extraction_forall_of_eventually hev
    choose a ha using fun n => m_src.src.isRealization.exists_rep (u (ψ n) - w)
    obtain ⟨ζ, hζ⟩ := m_dst.src.isRealization.exists_rep z
    have ha_conv : ∀ᵐ x : PlaneCoord, Tendsto (fun n => a n x) atTop (𝓝 0) :=
      (Seminorm.alongSeminorm m_src.stage.includeData.1 m_src.src.choice k).2.2.2 a
        (fun n => m_src.src.isRealization.rep_mem _ _ (ha n))
        (fun n => by
          change m_src.src.choice.sourceNorm (a n) ≤ (1 / 2 : ℝ) ^ n
          rw [← m_src.src.isRealization.norm_rep _ _ (ha n)]
          exact (hψ n).1)
    let a' : ℕ → PlaneCoord → T.E := a
    let ζ' : PlaneCoord → T.E := ζ
    let diffRep : ℕ → PlaneCoord → T.E := fun n x =>
      φ (x 1) • a' n (x + v) - ζ' x
    have hdiff_rel : ∀ n, m_dst.src.rel (L0 (u (ψ n) - w) - z) (diffRep n) := fun n => by
      have h1 := hfn (u (ψ n) - w) (a n) (ha n)
      have h2 := m_dst.src.isRealization.rel_smul (-1) z ζ hζ
      have h3 := m_dst.src.isRealization.rel_add _ _ _ _ h1 h2
      have hsub_fn : (fun x : PlaneCoord => φ (x 1) • a' n (x + v)) +
          (-1 : ℝ) • ζ' = diffRep n := by
        ext x; simp [diffRep, sub_eq_add_neg]
      rw [hsub_fn, neg_one_smul, ← sub_eq_add_neg] at h3
      exact h3
    have hd_conv : ∀ᵐ x : PlaneCoord,
        Tendsto (fun n => diffRep n x) atTop (𝓝 0) :=
      (Seminorm.alongSeminorm m_dst.stage.includeData.1 m_dst.src.choice k).2.2.2
        diffRep
        (fun n => m_dst.src.isRealization.rep_mem _ _ (hdiff_rel n))
        (fun n => by
          change m_dst.src.choice.sourceNorm (diffRep n) ≤ (1 / 2 : ℝ) ^ n
          rw [← m_dst.src.isRealization.norm_rep _ _ (hdiff_rel n)]
          exact (hψ n).2)
    have hζ0 : ∀ᵐ x : PlaneCoord, ζ x = 0 := by
      filter_upwards [(measurePreserving_add_right volume v).quasiMeasurePreserving.ae ha_conv,
        hd_conv] with x hax hdx
      have hsm : Tendsto (fun n => φ (x 1) • a' n (x + v)) atTop (𝓝 0) := by
        simpa only [smul_zero] using hax.const_smul (φ (x 1))
      have hsub := hsm.sub hdx
      simp only [diffRep, sub_sub_cancel, sub_zero] at hsub
      exact tendsto_nhds_unique tendsto_const_nhds hsub
    have hz0 : z = 0 := by
      rw [← norm_eq_zero, m_dst.src.isRealization.norm_rep z ζ hζ]
      exact alongNorm_eq_zero hζ0
    exact sub_eq_zero.1 hz0
  exact ⟨⟨L0, hcont⟩, hfn⟩

/-- Closed-graph constructor for continuous linear cutoff-shift maps on `FloerTargetModel`. -/
private lemma mkCutShiftTarget
    {T : FloerTarget} {p₁ q₁ p₂ q₂ : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m_src : FloerModelledDatum T p₁ q₁ k δ) (m_dst : FloerModelledDatum T p₂ q₂ k δ)
    (φ : ℝ → ℝ) (c : ℝ)
    (hmem : ∀ η ∈ m_src.tgt.choice.targetCarrier,
      (fun y : PlaneCoord => φ (y 1) • η (y + !₂[0, c])) ∈ m_dst.tgt.choice.targetCarrier) :
    ∃ L : m_src.Y →L[ℝ] m_dst.Y,
      ∀ (w : m_src.Y) (η : FloerForms m_src.stage.includeData.1.raw),
        m_src.tgt.rel w η → m_dst.tgt.rel (L w) (fun y => φ (y 1) • η (y + !₂[0, c])) := by
  set v : PlaneCoord := !₂[0, c]
  have hrel_ae : ∀ {w : m_src.Y} {η₁ η₂ : FloerForms m_src.stage.includeData.1.raw},
      m_src.tgt.rel w η₁ → m_src.tgt.rel w η₂ → AEEqOnPlane η₁ η₂ := by
    intro w η₁ η₂ h1 h2
    have hsub : m_src.tgt.rel 0 (η₁ - η₂) := by
      have h := m_src.tgt.isRealization.rel_add w ((-1 : ℝ) • w) η₁ ((-1 : ℝ) • η₂) h1
        (m_src.tgt.isRealization.rel_smul (-1) w η₂ h2)
      simpa only [neg_one_smul, add_neg_cancel, ← sub_eq_add_neg] using h
    have hnorm0 : m_src.tgt.choice.targetNorm (η₁ - η₂) = 0 := by
      rw [← m_src.tgt.isRealization.norm_rep 0 (η₁ - η₂) hsub, norm_zero]
    have hcomp0 : ∀ d : Fin 2, ∀ᵐ y : PlaneCoord, (η₁ - η₂) y (planeDir d) = 0 := fun d => by
      have hcd : (componentSpace m_src.tgt.choice).nrm
          (component m_src.stage.includeData.1 d (η₁ - η₂)) = 0 := by
        have hle := targetNorm_component m_src.tgt.choice (η₁ - η₂) d
        have hnn : 0 ≤ (componentSpace m_src.tgt.choice).nrm
            (component m_src.stage.includeData.1 d (η₁ - η₂)) := by
          unfold componentSpace FloerModels.alongCarrier FloerNormChoice.alongNorm
          exact add_nonneg
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
            (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
        linarith
      have hc := (Seminorm.alongSeminorm m_src.stage.includeData.1 m_src.tgt.choice (k - 1)).2.2.2
        (fun _ => component m_src.stage.includeData.1 d (η₁ - η₂))
        (fun _ => (mem_targetCarrier_iff.1 (m_src.tgt.isRealization.rep_mem 0 _ hsub)).2.2 d)
        (fun _ => by
          change (componentSpace m_src.tgt.choice).nrm
              (component m_src.stage.includeData.1 d (η₁ - η₂)) ≤ _
          rw [hcd]; positivity)
      filter_upwards [hc] with y hy
      exact tendsto_nhds_unique tendsto_const_nhds hy
    filter_upwards [hcomp0 0, hcomp0 1] with y h0 h1
    refine sub_eq_zero.mp (ContinuousLinearMap.ext fun u => ?_)
    have hu : u = u 0 • planeDir 0 + u 1 • planeDir 1 := by
      ext i; fin_cases i <;> simp [planeDir]
    conv_lhs => rw [hu]
    rw [map_add, _root_.map_smul, _root_.map_smul]
    change u 0 • (η₁ - η₂) y (planeDir 0) + u 1 • (η₁ - η₂) y (planeDir 1) = 0
    rw [h0, h1, smul_zero, smul_zero, add_zero]
  have hex : ∀ w : m_src.Y, ∃ u : m_dst.Y, ∀ η,
      m_src.tgt.rel w η → m_dst.tgt.rel u (fun y => φ (y 1) • η (y + v)) := by
    intro w
    obtain ⟨η₀, hη₀⟩ := m_src.tgt.isRealization.exists_rep w
    have hm0 := hmem η₀ (m_src.tgt.isRealization.rep_mem w η₀ hη₀)
    obtain ⟨u, hu⟩ := m_dst.tgt.isRealization.surj _ hm0
    refine ⟨u, fun η hη => ?_⟩
    have hae := hrel_ae hη₀ hη
    have hae' : AEEqOnPlane (fun y => φ (y 1) • η₀ (y + v)) (fun y => φ (y 1) • η (y + v)) := by
      filter_upwards [(measurePreserving_add_right volume v).quasiMeasurePreserving.ae hae] with y hy
      rw [hy]
    exact m_dst.tgt.ae_rep u _ _ hu hae' (hmem η (m_src.tgt.isRealization.rep_mem w η hη))
  choose fn hfn using hex
  let L0 : m_src.Y →ₗ[ℝ] m_dst.Y :=
    { toFun := fn
      map_add' := fun w₁ w₂ => by
        obtain ⟨η₁, hη₁⟩ := m_src.tgt.isRealization.exists_rep w₁
        obtain ⟨η₂, hη₂⟩ := m_src.tgt.isRealization.exists_rep w₂
        have h12 := hfn (w₁ + w₂) (η₁ + η₂) (m_src.tgt.isRealization.rel_add _ _ _ _ hη₁ hη₂)
        have hsum : (fun y : PlaneCoord => φ (y 1) • (η₁ + η₂) (y + v)) =
            (fun y => φ (y 1) • η₁ (y + v)) + (fun y => φ (y 1) • η₂ (y + v)) := by
          ext y u; simp [smul_add]
        rw [hsum] at h12
        exact m_dst.tgt.rel_injective h12
          (m_dst.tgt.isRealization.rel_add _ _ _ _ (hfn w₁ η₁ hη₁) (hfn w₂ η₂ hη₂))
      map_smul' := fun r w => by
        obtain ⟨η, hη⟩ := m_src.tgt.isRealization.exists_rep w
        have hr := hfn (r • w) (r • η) (m_src.tgt.isRealization.rel_smul r _ _ hη)
        have hsm : (fun y : PlaneCoord => φ (y 1) • (r • η) (y + v)) =
            r • (fun y => φ (y 1) • η (y + v)) := by
          ext y u
          change φ (y 1) • (r • (η (y + v) u)) = r • (φ (y 1) • (η (y + v) u))
          exact smul_comm _ _ _
        rw [hsm] at hr
        exact m_dst.tgt.rel_injective hr
          (m_dst.tgt.isRealization.rel_smul r _ _ (hfn w η hη)) }
  have hcont : Continuous L0 := by
    refine L0.continuous_of_seq_closed_graph fun u w y hu hy => ?_
    have hv : Tendsto (fun n => u n - w) atTop (𝓝 0) := by simpa using hu.sub_const w
    set z : m_dst.Y := y - L0 w
    have hLv : Tendsto (fun n => L0 (u n - w)) atTop (𝓝 z) := by
      simp only [map_sub]; exact hy.sub_const (L0 w)
    have hev : ∀ n : ℕ, ∀ᶠ j in atTop,
        ‖u j - w‖ ≤ (1 / 2 : ℝ) ^ n ∧ ‖L0 (u j - w) - z‖ ≤ (1 / 2 : ℝ) ^ n := fun n =>
      ((tendsto_zero_iff_norm_tendsto_zero.1 hv).eventually_le_const (by positivity)).and
        ((tendsto_iff_norm_sub_tendsto_zero.1 hLv).eventually_le_const (by positivity))
    obtain ⟨ψ, -, hψ⟩ := extraction_forall_of_eventually hev
    choose a ha using fun n => m_src.tgt.isRealization.exists_rep (u (ψ n) - w)
    obtain ⟨θ, hθ⟩ := m_dst.tgt.isRealization.exists_rep z
    let a' : ℕ → PlaneCoord → (PlaneCoord →L[ℝ] T.E) := a
    let θ' : PlaneCoord → (PlaneCoord →L[ℝ] T.E) := θ
    let diffRep : ℕ → PlaneCoord → (PlaneCoord →L[ℝ] T.E) :=
      fun n x => φ (x 1) • a' n (x + v) - θ' x
    have hdiff_rel : ∀ n, m_dst.tgt.rel (L0 (u (ψ n) - w) - z) (diffRep n) := fun n => by
      have h1 := hfn (u (ψ n) - w) (a n) (ha n)
      have h2 := m_dst.tgt.isRealization.rel_smul (-1) z θ hθ
      have h3 := m_dst.tgt.isRealization.rel_add _ _ _ _ h1 h2
      have hsub_fn : (fun x : PlaneCoord => φ (x 1) • a' n (x + v)) +
          (-1 : ℝ) • θ' = diffRep n := by
        ext x w'; simp [diffRep, sub_eq_add_neg]
      rw [hsub_fn, neg_one_smul, ← sub_eq_add_neg] at h3
      exact h3
    have hθ0 : ∀ d : Fin 2, ∀ᵐ x : PlaneCoord, θ x (planeDir d) = 0 := fun d => by
      have ha_conv : ∀ᵐ x : PlaneCoord, Tendsto (fun n => a n x (planeDir d)) atTop (𝓝 0) :=
        (Seminorm.alongSeminorm m_src.stage.includeData.1 m_src.tgt.choice (k - 1)).2.2.2
          (fun n => component m_src.stage.includeData.1 d (a n))
          (fun n => (mem_targetCarrier_iff.1 (m_src.tgt.isRealization.rep_mem _ _ (ha n))).2.2 d)
          (fun n => (targetNorm_component m_src.tgt.choice (a n) d).trans
            (by rw [← m_src.tgt.isRealization.norm_rep _ _ (ha n)]; exact (hψ n).1))
      have hd_conv : ∀ᵐ x : PlaneCoord,
          Tendsto (fun n => diffRep n x (planeDir d)) atTop (𝓝 0) :=
        (Seminorm.alongSeminorm m_dst.stage.includeData.1 m_dst.tgt.choice (k - 1)).2.2.2
          (fun n => component m_dst.stage.includeData.1 d (diffRep n))
          (fun n => (mem_targetCarrier_iff.1 (m_dst.tgt.isRealization.rep_mem _ _ (hdiff_rel n))).2.2 d)
          (fun n => (targetNorm_component m_dst.tgt.choice _ d).trans
            (by rw [← m_dst.tgt.isRealization.norm_rep _ _ (hdiff_rel n)]; exact (hψ n).2))
      filter_upwards [(measurePreserving_add_right volume v).quasiMeasurePreserving.ae ha_conv,
        hd_conv] with x hax hdx
      have hsm : Tendsto (fun n => φ (x 1) • a' n (x + v) (planeDir d)) atTop (𝓝 0) := by
        simpa only [smul_zero] using hax.const_smul (φ (x 1))
      have hsub := hsm.sub hdx
      simp only [diffRep, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
        sub_sub_cancel, sub_zero] at hsub
      exact tendsto_nhds_unique tendsto_const_nhds hsub
    have hz0 : z = 0 := by
      rw [← norm_eq_zero, m_dst.tgt.isRealization.norm_rep z θ hθ]
      unfold FloerNormChoice.targetNorm
      exact Finset.sum_eq_zero fun d _ => alongNorm_eq_zero (hθ0 d)
    exact sub_eq_zero.1 hz0
  exact ⟨⟨L0, hcont⟩, hfn⟩

/-- Build right-supported cutoff-shift on targets (preserving `AntiLinearForm`). -/
private lemma mkCutShiftTargetRight
    {T : FloerTarget} {p q₁ q₂ : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m_src : FloerModelledDatum T p q₁ k δ) (m_dst : FloerModelledDatum T p q₂ k δ)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (a₀ a₁ c : ℝ)
    (hφ0 : ∀ s ≤ a₀, φ s = 0) (hφ1 : ∀ s, a₁ ≤ s → φ s = 1)
    (hJ : ∀ s : ℝ, a₀ - 1 ≤ s → m_dst.stage.path.J s = m_src.stage.path.J (s + c))
    (hmap : ∀ (t : FloerTime) (s : ℝ), a₀ - 1 ≤ s →
      m_dst.stage.map.u (t, s) = m_src.stage.map.u (t, s + c)) :
    ∃ L : m_src.Y →L[ℝ] m_dst.Y,
      ∀ (w : m_src.Y) (η : FloerForms m_src.stage.includeData.1.raw),
        m_src.tgt.rel w η → m_dst.tgt.rel (L w) (fun y => φ (y 1) • η (y + !₂[0, c])) := by
  refine mkCutShiftTarget m_src m_dst φ c fun η hη => ?_
  set v : PlaneCoord := !₂[0, c]
  rw [mem_targetCarrier_iff] at hη ⊢
  refine ⟨?_, ?_, fun d => ?_⟩
  · filter_upwards [Seminorm.ae_shift v hη.1] with y hy
    have h1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir]
    have hc : y + planeDir 0 + v = y + v + planeDir 0 := by abel
    simp only [h1, hc, hy]
  · filter_upwards [Seminorm.ae_shift v hη.2.1] with y hy u
    by_cases hy0 : y 1 ≤ a₀
    · change φ (y 1) • (η (y + v) (planeRot u)) =
        -((m_dst.stage.path.J (y 1)).endo (m_dst.stage.map.outward true y)
          (φ (y 1) • (η (y + v) u)))
      rw [hφ0 _ hy0, zero_smul, zero_smul, map_zero, neg_zero]
    · push_neg at hy0
      have h1 : (y + v) 1 = y 1 + c := by simp [v]
      have hpt : m_dst.stage.map.outward true y = m_src.stage.map.outward true (y + v) := by
        change m_dst.stage.map.u ((y 0 : FloerTime), y 1) =
          m_src.stage.map.u (((y + v) 0 : FloerTime), (y + v) 1)
        have h0 : (y + v) 0 = y 0 := by simp [v]
        rw [h0, h1, hmap _ _ (by linarith)]
      have hJy : m_dst.stage.path.J (y 1) = m_src.stage.path.J ((y + v) 1) := by
        rw [h1]; exact hJ (y 1) (by linarith)
      change φ (y 1) • (η (y + v) (planeRot u)) =
        -((m_dst.stage.path.J (y 1)).endo (m_dst.stage.map.outward true y)
          (φ (y 1) • (η (y + v) u)))
      rw [hJy, hpt, _root_.map_smul, hy u, smul_neg]
      rfl
  · exact cutShift_mem_alongSet_right m_src m_dst m_src.tgt.choice m_dst.tgt.choice
      (four_le_pred_order m_src.stage.includeData.1) (Nat.sub_le k 1)
      φ hφ a₀ a₁ c hφ0 hφ1 hmap (hη.2.2 d)

/-- Build left-supported cutoff-shift on targets (preserving `AntiLinearForm`). -/
private lemma mkCutShiftTargetLeft
    {T : FloerTarget} {p₁ p₂ q : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m_src : FloerModelledDatum T p₁ q k δ) (m_dst : FloerModelledDatum T p₂ q k δ)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (b₀ b₁ c : ℝ)
    (hφ0 : ∀ s, b₀ ≤ s → φ s = 0) (hφ1 : ∀ s ≤ b₁, φ s = 1)
    (hJ : ∀ s : ℝ, s ≤ b₀ + 1 → m_dst.stage.path.J s = m_src.stage.path.J (s + c))
    (hmap : ∀ (t : FloerTime) (s : ℝ), s ≤ b₀ + 1 →
      m_dst.stage.map.u (t, s) = m_src.stage.map.u (t, s + c)) :
    ∃ L : m_src.Y →L[ℝ] m_dst.Y,
      ∀ (w : m_src.Y) (η : FloerForms m_src.stage.includeData.1.raw),
        m_src.tgt.rel w η → m_dst.tgt.rel (L w) (fun y => φ (y 1) • η (y + !₂[0, c])) := by
  refine mkCutShiftTarget m_src m_dst φ c fun η hη => ?_
  set v : PlaneCoord := !₂[0, c]
  rw [mem_targetCarrier_iff] at hη ⊢
  refine ⟨?_, ?_, fun d => ?_⟩
  · filter_upwards [Seminorm.ae_shift v hη.1] with y hy
    have h1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir]
    have hc : y + planeDir 0 + v = y + v + planeDir 0 := by abel
    simp only [h1, hc, hy]
  · filter_upwards [Seminorm.ae_shift v hη.2.1] with y hy u
    by_cases hy0 : b₀ ≤ y 1
    · change φ (y 1) • (η (y + v) (planeRot u)) =
        -((m_dst.stage.path.J (y 1)).endo (m_dst.stage.map.outward true y)
          (φ (y 1) • (η (y + v) u)))
      rw [hφ0 _ hy0, zero_smul, zero_smul, map_zero, neg_zero]
    · push_neg at hy0
      have h1 : (y + v) 1 = y 1 + c := by simp [v]
      have hpt : m_dst.stage.map.outward true y = m_src.stage.map.outward true (y + v) := by
        change m_dst.stage.map.u ((y 0 : FloerTime), y 1) =
          m_src.stage.map.u (((y + v) 0 : FloerTime), (y + v) 1)
        have h0 : (y + v) 0 = y 0 := by simp [v]
        rw [h0, h1, hmap _ _ (by linarith)]
      have hJy : m_dst.stage.path.J (y 1) = m_src.stage.path.J ((y + v) 1) := by
        rw [h1]; exact hJ (y 1) (by linarith)
      change φ (y 1) • (η (y + v) (planeRot u)) =
        -((m_dst.stage.path.J (y 1)).endo (m_dst.stage.map.outward true y)
          (φ (y 1) • (η (y + v) u)))
      rw [hJy, hpt, _root_.map_smul, hy u, smul_neg]
      rfl
  · exact cutShift_mem_alongSet_left m_src m_dst m_src.tgt.choice m_dst.tgt.choice
      (four_le_pred_order m_src.stage.includeData.1) (Nat.sub_le k 1)
      φ hφ b₀ b₁ c hφ0 hφ1 hmap (hη.2.2 d)

/-- Package of split/glue operators on `gR.d₂₃` for `2 * D.R₀ + 8 ≤ L'₂`. -/
private structure D23SplitGlueOps
    {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    {D : SmoothTripleData T p q r s k δ} {L'₂ L'₁ : ℝ}
    (gR : RightIteratedGluing D L'₂ L'₁) where
  S_pos : gR.d₂₃.glued.Y →L[ℝ] D.m₂.Y
  S_neg : gR.d₂₃.glued.Y →L[ℝ] D.m₃.Y
  rho_pos : D.m₂.Y →L[ℝ] gR.d₂₃.glued.Y
  rho_neg : D.m₃.Y →L[ℝ] gR.d₂₃.glued.Y
  cutW_pos : D.m₂.W →L[ℝ] gR.d₂₃.glued.W
  cutW_neg : D.m₃.W →L[ℝ] gR.d₂₃.glued.W
  S_pos_rep : ∀ w η, gR.d₂₃.glued.tgt.rel w η →
    D.m₂.tgt.rel (S_pos w) (fun y => floerStep (y 1 + L'₂) • η (y + !₂[0, L'₂]))
  S_neg_rep : ∀ w η, gR.d₂₃.glued.tgt.rel w η →
    D.m₃.tgt.rel (S_neg w) (fun y => (1 - floerStep (y 1 - L'₂)) • η (y + !₂[0, -L'₂]))
  rho_split_id : ∀ w : gR.d₂₃.glued.Y, rho_pos (S_pos w) + rho_neg (S_neg w) = w
  cutW_pos_rep : ∀ w ξ, D.m₂.src.rel w ξ →
    gR.d₂₃.glued.src.rel (cutW_pos w)
      (fun y => floerCut (y 1 + L'₂ / 2 + 2) • ξ (y + !₂[0, -L'₂]))
  cutW_neg_rep : ∀ w ξ, D.m₃.src.rel w ξ →
    gR.d₂₃.glued.src.rel (cutW_neg w)
      (fun y => floerCut (-y 1 + L'₂ / 2 + 2) • ξ (y + !₂[0, L'₂]))

private lemma contDiff_floerCut' : ContDiff ℝ ∞ floerCut :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

private lemma contDiff_floerStep' : ContDiff ℝ ∞ floerStep :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const 2)

private lemma floerStep_zero_of_le_neg_one {x : ℝ} (hx : x ≤ -1) : floerStep x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private lemma floerStep_one_of_one_le {x : ℝ} (hx : 1 ≤ x) : floerStep x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private lemma exists_d23SplitGlueOps
    {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    {D : SmoothTripleData T p q r s k δ} {L'₂ L'₁ : ℝ}
    (gR : RightIteratedGluing D L'₂ L'₁)
    (hL'₂ : 2 * (D.R₀ : ℝ) + 8 ≤ L'₂) :
    Nonempty (D23SplitGlueOps gR) := by
  have hL4 : (D.R₀ : ℝ) + 4 ≤ L'₂ := by linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
  have hag := d23_agrees_with_shifted_pieces gR hL4
  -- 1. `S_pos : d23.Y →L D.m₂.Y`, `φ(s) = floerStep (s + L'₂)`, `c = L'₂`, `a₀ = -L'₂ - 1`, `a₁ = -L'₂ + 1`
  obtain ⟨S_pos, hS_pos⟩ := mkCutShiftTargetRight gR.d₂₃.glued D.m₂
    (fun s => floerStep (s + L'₂))
    (contDiff_floerStep'.comp (contDiff_id.add contDiff_const))
    (-L'₂ - 1) (-L'₂ + 1) L'₂
    (fun s hs => floerStep_zero_of_le_neg_one (by linarith))
    (fun s hs => floerStep_one_of_one_le (by linarith))
    (fun s hs => by
      have h := (hag.1 (s + L'₂) (by linarith)).2
      rw [add_sub_cancel_right] at h; exact h.symm)
    (fun t s hs => by
      have h := hag.2.1 t (s + L'₂) (by linarith)
      rw [add_sub_cancel_right] at h; exact h.symm)
  -- 2. `S_neg : d23.Y →L D.m₃.Y`, `φ(s) = 1 - floerStep (s - L'₂)`, `c = -L'₂`, `b₀ = L'₂ + 1`, `b₁ = L'₂ - 1`
  obtain ⟨S_neg, hS_neg⟩ := mkCutShiftTargetLeft gR.d₂₃.glued D.m₃
    (fun s => 1 - floerStep (s - L'₂))
    (contDiff_const.sub (contDiff_floerStep'.comp (contDiff_id.sub contDiff_const)))
    (L'₂ + 1) (L'₂ - 1) (-L'₂)
    (fun s hs => by dsimp only; rw [floerStep_one_of_one_le (by linarith), sub_self])
    (fun s hs => by dsimp only; rw [floerStep_zero_of_le_neg_one (by linarith), sub_zero])
    (fun s hs => by
      have h := (hag.2.2.1 (s + (-L'₂)) (by linarith)).2
      have hadd : s + -L'₂ + L'₂ = s := by ring
      rw [hadd] at h; exact h.symm)
    (fun t s hs => by
      have h := hag.2.2.2 t (s + (-L'₂)) (by linarith)
      have hadd : s + -L'₂ + L'₂ = s := by ring
      rw [hadd] at h; exact h.symm)
  -- 3. `rho_pos : D.m₂.Y →L d23.Y`, `φ(s) = floerCut (s + 3)`, `c = -L'₂`, `a₀ = -2`, `a₁ = -1`
  obtain ⟨rho_pos, hrho_pos⟩ := mkCutShiftTargetRight D.m₂ gR.d₂₃.glued
    (fun s => floerCut (s + 3))
    (contDiff_floerCut'.comp (contDiff_id.add contDiff_const))
    (-2) (-1) (-L'₂)
    (fun s hs => floerCut_eq_zero_of_le_one (by linarith))
    (fun s hs => floerCut_eq_one_of_two_le (by linarith))
    (fun s hs => by
      have h := (hag.1 s (by linarith)).2
      rwa [sub_eq_add_neg] at h)
    (fun t s hs => by
      have h := hag.2.1 t s (by linarith)
      rwa [sub_eq_add_neg] at h)
  -- 4. `rho_neg : D.m₃.Y →L d23.Y`, `φ(s) = floerCut (-s + 3)`, `c = L'₂`, `b₀ = 2`, `b₁ = 1`
  obtain ⟨rho_neg, hrho_neg⟩ := mkCutShiftTargetLeft D.m₃ gR.d₂₃.glued
    (fun s => floerCut (-s + 3))
    (contDiff_floerCut'.comp (contDiff_neg.add contDiff_const))
    2 1 L'₂
    (fun s hs => floerCut_eq_zero_of_le_one (by linarith))
    (fun s hs => floerCut_eq_one_of_two_le (by linarith))
    (fun s hs => (hag.2.2.1 s (by linarith)).2)
    (fun t s hs => hag.2.2.2 t s (by linarith))
  -- 5. `cutW_pos : D.m₂.W →L d23.W`, `φ(s) = floerCut (s + L'₂ / 2 + 2)`, `c = -L'₂`
  obtain ⟨cutW_pos, hcutW_pos⟩ := mkCutShiftSource D.m₂ gR.d₂₃.glued
    (fun s => floerCut (s + L'₂ / 2 + 2)) (-L'₂) fun ξ hξ =>
      cutShift_mem_alongSet_right D.m₂ gR.d₂₃.glued D.m₂.src.choice gR.d₂₃.glued.src.choice
        (four_le_order D.m₂.stage.includeData.1) le_rfl
        (fun s => floerCut (s + L'₂ / 2 + 2))
        (contDiff_floerCut'.comp ((contDiff_id.add contDiff_const).add contDiff_const))
        (-L'₂ / 2 - 1) (-L'₂ / 2) (-L'₂)
        (fun s hs => floerCut_eq_zero_of_le_one (by linarith))
        (fun s hs => floerCut_eq_one_of_two_le (by linarith))
        (fun t s hs => by
          have h := hag.2.1 t s (by linarith)
          rwa [sub_eq_add_neg] at h)
        hξ
  -- 6. `cutW_neg : D.m₃.W →L d23.W`, `φ(s) = floerCut (-s + L'₂ / 2 + 2)`, `c = L'₂`
  obtain ⟨cutW_neg, hcutW_neg⟩ := mkCutShiftSource D.m₃ gR.d₂₃.glued
    (fun s => floerCut (-s + L'₂ / 2 + 2)) L'₂ fun ξ hξ =>
      cutShift_mem_alongSet_left D.m₃ gR.d₂₃.glued D.m₃.src.choice gR.d₂₃.glued.src.choice
        (four_le_order D.m₃.stage.includeData.1) le_rfl
        (fun s => floerCut (-s + L'₂ / 2 + 2))
        (contDiff_floerCut'.comp ((contDiff_neg.add contDiff_const).add contDiff_const))
        (L'₂ / 2 + 1) (L'₂ / 2) L'₂
        (fun s hs => floerCut_eq_zero_of_le_one (by linarith))
        (fun s hs => floerCut_eq_one_of_two_le (by linarith))
        (fun t s hs => hag.2.2.2 t s (by linarith))
        hξ
  -- Verify `rho_pos (S_pos w) + rho_neg (S_neg w) = w`
  have hrho_id : ∀ w : gR.d₂₃.glued.Y, rho_pos (S_pos w) + rho_neg (S_neg w) = w := by
    intro w
    obtain ⟨η, hη⟩ := gR.d₂₃.glued.tgt.isRealization.exists_rep w
    have h1 := hrho_pos (S_pos w) _ (hS_pos w η hη)
    have h2 := hrho_neg (S_neg w) _ (hS_neg w η hη)
    have hsum := gR.d₂₃.glued.tgt.isRealization.rel_add _ _ _ _ h1 h2
    have heq : (fun y : PlaneCoord => floerCut (y 1 + 3) •
          (floerStep ((y + !₂[0, -L'₂]) 1 + L'₂) • η (y + !₂[0, -L'₂] + !₂[0, L'₂]))) +
        (fun y : PlaneCoord => floerCut (-y 1 + 3) •
          ((1 - floerStep ((y + !₂[0, L'₂]) 1 - L'₂)) • η (y + !₂[0, L'₂] + !₂[0, -L'₂]))) = η := by
      ext y u
      have harg1 : y + !₂[0, -L'₂] + !₂[0, L'₂] = y := by
        ext i; fin_cases i <;> simp
      have harg2 : y + !₂[0, L'₂] + !₂[0, -L'₂] = y := by
        ext i; fin_cases i <;> simp
      have hs1 : (y + !₂[0, -L'₂]) 1 + L'₂ = y 1 := by simp
      have hs2 : (y + !₂[0, L'₂]) 1 - L'₂ = y 1 := by simp
      rw [Pi.add_apply, harg1, harg2, hs1, hs2]
      have hp1 : floerCut (y 1 + 3) * floerStep (y 1) = floerStep (y 1) := by
        by_cases hle : y 1 ≤ -1
        · rw [floerStep_zero_of_le_neg_one hle, mul_zero]
        · rw [floerCut_eq_one_of_two_le (by linarith), one_mul]
      have hp2 : floerCut (-y 1 + 3) * (1 - floerStep (y 1)) = 1 - floerStep (y 1) := by
        by_cases hge : 1 ≤ y 1
        · rw [floerStep_one_of_one_le hge, sub_self, mul_zero]
        · rw [floerCut_eq_one_of_two_le (by linarith), one_mul]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_smul, hp1, hp2]
      rw [← add_smul]
      have hadd1 : floerStep (y 1) + (1 - floerStep (y 1)) = 1 := by ring
      rw [hadd1, one_smul]
    rw [heq] at hsum
    exact gR.d₂₃.glued.tgt.rel_injective hsum hη
  exact ⟨⟨S_pos, S_neg, rho_pos, rho_neg, cutW_pos, cutW_neg, hS_pos, hS_neg, hrho_id,
    hcutW_pos, hcutW_neg⟩⟩

end Section4

/-! ### Section 5: Commutator Formula for `D_{d₂₃}(φ • T_c w)`, `Q_approx`, and `E_err` -/

section Section5

open ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
  (chartWeakDeriv_comp_add_right)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model

/-- The `(0,1)`-projection `π^{0,1}_{Jq}(ds ⊗ ξ)` at `q.loop (y 0)`. -/
private def projDs {T : FloerTarget} (q : FloerEnd T) (Jq : AlmostComplexStructure T.I T.M)
    (y : PlaneCoord) (ξ : T.E) : PlaneCoord →L[ℝ] T.E :=
  let vJ : T.E := Jq.endo (q.loop (y 0 : FloerTime)) ξ
  (1 / 2 : ℝ) •
    ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).smulRight ξ -
      (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).smulRight vJ)

private lemma projDs_apply {T : FloerTarget} (q : FloerEnd T) (Jq : AlmostComplexStructure T.I T.M)
    (y : PlaneCoord) (ξ : T.E) (v : PlaneCoord) :
    projDs q Jq y ξ v =
      (1 / 2 : ℝ) • (v 1 • ξ - v 0 • (show T.E from Jq.endo (q.loop (y 0 : FloerTime)) ξ)) := by
  simp [projDs]

private lemma projDs_toCoords {T : FloerTarget} {p' q' : FloerEnd T} {k : ℕ} {δ : ℝ}
    {P' : FloerCylinderPath T p' q'} {hP' : P'.admissible k δ} {u' : FloerCylinderMap T p' q'}
    (q : FloerEnd T) (Jq : AlmostComplexStructure T.I T.M)
    (b : T.M) (y : PlaneCoord)
    (hm : u'.outward true y ∈ (extChartAt T.I b).source)
    (hJ : P'.J (y 1) = Jq)
    (hu : u'.outward true y = q.loop (y 0 : FloerTime))
    (ξ : T.E) (v : PlaneCoord) :
    let X : FloerCylinderInput := ⟨T, p', q', P', u', k, δ, hP'⟩
    X.toCoords b (X.liftMap y) (projDs q Jq y ξ v) =
      cylinderProject (X.complexAt (floerTS y).2 b (X.localMap b (floerTS y)))
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (X.toCoords b (X.liftMap y) ξ))
        (floerTS v) := by
  letI := T.σ.manifold
  let X : FloerCylinderInput := ⟨T, p', q', P', u', k, δ, hP'⟩
  have h1 : (X.localChart b).symm (X.localMap b (floerTS y)) = X.liftMap y :=
    (extChartAt T.I b).left_inv hm
  have hfc : X.fromCoords b (X.localMap b (floerTS y)) (X.toCoords b (X.liftMap y) ξ) = ξ :=
    FloerConnectionSection.Connection.fromCoords_toCoords X b hm.1 ξ
  have hcx : X.complexAt (floerTS y).2 b (X.localMap b (floerTS y))
      (X.toCoords b (X.liftMap y) ξ) =
      X.toCoords b (X.liftMap y) (show T.E from Jq.endo (q.loop (y 0 : FloerTime)) ξ) := by
    unfold FloerCylinderInput.complexAt
    simp only [ContinuousLinearMap.comp_apply]
    rw [h1]
    have hts2 : (floerTS y).2 = y 1 := rfl
    rw [hts2]
    have hstep : (show T.E from (X.path.J (y 1)).endo (X.liftMap y)
        (X.fromCoords b (X.localMap b (floerTS y)) (X.toCoords b (X.liftMap y) ξ))) =
        (show T.E from Jq.endo (q.loop (y 0 : FloerTime)) ξ) := by
      have hfc' : (X.fromCoords b (X.localMap b (floerTS y)) (X.toCoords b (X.liftMap y) ξ) :
          TangentSpace T.I (X.liftMap y)) = ξ := hfc
      rw [hfc']
      have hlift : X.liftMap y = q.loop (y 0 : FloerTime) := hu
      have hJ' : X.path.J (y 1) = Jq := hJ
      rw [hJ']
      have key : ∀ (m₁ m₂ : T.M) (hm : m₁ = m₂) (w : T.E),
          (show T.E from Jq.endo m₁ w) = (show T.E from Jq.endo m₂ w) := by rintro m _ rfl _; rfl
      exact key _ _ hlift ξ
    exact congrArg (X.toCoords b (X.liftMap y)) hstep
  dsimp only
  rw [projDs_apply, _root_.map_smul, map_sub, _root_.map_smul, _root_.map_smul]
  unfold cylinderProject
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    cylinderRotation, floerTS]
  dsimp only [X, floerTS] at hcx
  rw [neg_smul, map_neg, _root_.map_smul, hcx, sub_eq_add_neg]

/-- Two target representatives of the same element of `m.Y` agree almost everywhere. -/
private lemma target_rep_ae' {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m : FloerModelledDatum T p q k δ) {w : m.Y}
    {η₁ η₂ : FloerForms m.stage.includeData.1.raw}
    (h1 : m.tgt.rel w η₁) (h2 : m.tgt.rel w η₂) :
    AEEqOnPlane η₁ η₂ := by
  have hsub : m.tgt.rel 0 (η₁ - η₂) := by
    have h := m.tgt.isRealization.rel_add w ((-1 : ℝ) • w) η₁ ((-1 : ℝ) • η₂) h1
      (m.tgt.isRealization.rel_smul (-1) w η₂ h2)
    simpa only [neg_one_smul, add_neg_cancel, ← sub_eq_add_neg] using h
  have hnorm0 : m.tgt.choice.targetNorm (η₁ - η₂) = 0 := by
    rw [← m.tgt.isRealization.norm_rep 0 (η₁ - η₂) hsub, norm_zero]
  have hcomp0 : ∀ d : Fin 2, ∀ᵐ y : PlaneCoord, (η₁ - η₂) y (planeDir d) = 0 := fun d => by
    have hcd : (componentSpace m.tgt.choice).nrm
        (component m.stage.includeData.1 d (η₁ - η₂)) = 0 := by
      have hle := targetNorm_component m.tgt.choice (η₁ - η₂) d
      have hnn : 0 ≤ (componentSpace m.tgt.choice).nrm
          (component m.stage.includeData.1 d (η₁ - η₂)) := by
        unfold componentSpace FloerModels.alongCarrier FloerNormChoice.alongNorm
        exact add_nonneg
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
          (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
      linarith
    have hc := (Seminorm.alongSeminorm m.stage.includeData.1 m.tgt.choice (k - 1)).2.2.2
      (fun _ => component m.stage.includeData.1 d (η₁ - η₂))
      (fun _ => (mem_targetCarrier_iff.1 (m.tgt.isRealization.rep_mem 0 _ hsub)).2.2 d)
      (fun _ => by
        change (componentSpace m.tgt.choice).nrm
            (component m.stage.includeData.1 d (η₁ - η₂)) ≤ _
        rw [hcd]; positivity)
    filter_upwards [hc] with y hy
    exact tendsto_nhds_unique tendsto_const_nhds hy
  filter_upwards [hcomp0 0, hcomp0 1] with y h0 h1
  refine sub_eq_zero.mp (ContinuousLinearMap.ext fun u => ?_)
  have hu : u = u 0 • planeDir 0 + u 1 • planeDir 1 := by
    ext i; fin_cases i <;> simp [planeDir]
  conv_lhs => rw [hu]
  rw [map_add, _root_.map_smul, _root_.map_smul]
  change u 0 • (η₁ - η₂) y (planeDir 0) + u 1 • (η₁ - η₂) y (planeDir 1) = 0
  rw [h0, h1, smul_zero, smul_zero, add_zero]

/-- Two `FloerConnectionData` whose paths have the same almost complex structure at `s₁, s₂`
have the same Levi-Civita Christoffel tensor at `(s₁, a, y)` and `(s₂, a, y)`. -/
private lemma lc_eq_of_J_eq_shift {T : FloerTarget} {p₁ q₁ p₂ q₂ : FloerEnd T}
    {k₁ k₂ : ℕ} {δ₁ δ₂ : ℝ}
    {P₁ : FloerCylinderPath T p₁ q₁} {hP₁ : P₁.admissible k₁ δ₁} {u₁ : FloerCylinderMap T p₁ q₁}
    {P₂ : FloerCylinderPath T p₂ q₂} {hP₂ : P₂.admissible k₂ δ₂} {u₂ : FloerCylinderMap T p₂ q₂}
    (C₁ : FloerConnectionData ⟨T, p₁, q₁, P₁, u₁, k₁, δ₁, hP₁⟩)
    (C₂ : FloerConnectionData ⟨T, p₂, q₂, P₂, u₂, k₂, δ₂, hP₂⟩)
    (s₁ s₂ : ℝ) (hJ : P₁.J s₁ = P₂.J s₂)
    (a : T.M) (y : T.E) (hy : y ∈ (extChartAt T.I a).target) :
    C₁.lc s₁ a y = C₂.lc s₂ a y := by
  let F₁ : FloerCylinderInput := ⟨T, p₁, q₁, P₁, u₁, k₁, δ₁, hP₁⟩
  let F₂ : FloerCylinderInput := ⟨T, p₂, q₂, P₂, u₂, k₂, δ₂, hP₂⟩
  have hmet : ∀ z v w, F₁.metricAt s₁ a z v w = F₂.metricAt s₂ a z v w := fun z v w => by
    unfold FloerCylinderInput.metricAt FloerCylinderInput.floerMetric
    dsimp only [F₁, F₂]
    rw [hJ]; rfl
  have hpos : ∀ v : F₁.target.E, v ≠ 0 → 0 < F₁.metricAt s₁ a y v v := by
    intro v hv
    refine F₁.floerMetric_pos s₁ _ _ ?_
    intro h0
    letI := F₁.target.σ.manifold
    have hinv := FloerConnectionSection.Connection.toCoords_fromCoords F₁ a hy v
    have hzero : F₁.toCoords a ((F₁.localChart a).symm y) (F₁.fromCoords a y v) = 0 := by
      rw [h0, map_zero]
    exact hv (hinv.symm.trans hzero)
  have hsym1 : ∀ v w, F₁.metricAt s₁ a y v w = F₁.metricAt s₁ a y w v :=
    fun v w => F₁.floerMetric_symm s₁ _ _ _
  have koszul1 : ∀ (u v w : F₁.target.E),
      2 * F₁.metricAt s₁ a y (C₁.lc s₁ a y u v) w =
        fderiv ℝ (fun z => F₁.metricAt s₁ a z v w) y u +
        fderiv ℝ (fun z => F₁.metricAt s₁ a z w u) y v -
        fderiv ℝ (fun z => F₁.metricAt s₁ a z u v) y w := by
    intro u v w
    have m1 := C₁.metric s₁ a y hy u v w
    have m2 := C₁.metric s₁ a y hy v w u
    have m3 := C₁.metric s₁ a y hy w u v
    have s1 := C₁.symmetric s₁ a y hy u v
    have s2 := C₁.symmetric s₁ a y hy v w
    have s3 := C₁.symmetric s₁ a y hy w u
    rw [← s1] at m2
    rw [← s2] at m3
    rw [← s3] at m1
    have h1 := hsym1 w (C₁.lc s₁ a y u v)
    have h2 := hsym1 v (C₁.lc s₁ a y w u)
    have h3 := hsym1 (C₁.lc s₁ a y v w) u
    linarith
  have koszul2 : ∀ (u v w : F₁.target.E),
      2 * F₁.metricAt s₁ a y (C₂.lc s₂ a y u v) w =
        fderiv ℝ (fun z => F₁.metricAt s₁ a z v w) y u +
        fderiv ℝ (fun z => F₁.metricAt s₁ a z w u) y v -
        fderiv ℝ (fun z => F₁.metricAt s₁ a z u v) y w := by
    intro u v w
    have m1 := C₂.metric s₂ a y hy u v w
    have m2 := C₂.metric s₂ a y hy v w u
    have m3 := C₂.metric s₂ a y hy w u v
    have s1 := C₂.symmetric s₂ a y hy u v
    have s2 := C₂.symmetric s₂ a y hy v w
    have s3 := C₂.symmetric s₂ a y hy w u
    have he1 : (fun z => F₂.metricAt s₂ a z v w) = (fun z => F₁.metricAt s₁ a z v w) :=
      funext fun z => (hmet z v w).symm
    have he2 : (fun z => F₂.metricAt s₂ a z w u) = (fun z => F₁.metricAt s₁ a z w u) :=
      funext fun z => (hmet z w u).symm
    have he3 : (fun z => F₂.metricAt s₂ a z u v) = (fun z => F₁.metricAt s₁ a z u v) :=
      funext fun z => (hmet z u v).symm
    rw [he1, ← hmet, ← hmet] at m1
    rw [he2, ← hmet, ← hmet] at m2
    rw [he3, ← hmet, ← hmet] at m3
    rw [← s1] at m2
    rw [← s2] at m3
    rw [← s3] at m1
    have h1 := hsym1 w (C₂.lc s₂ a y u v)
    have h2 := hsym1 v (C₂.lc s₂ a y w u)
    have h3 := hsym1 (C₂.lc s₂ a y v w) u
    linarith
  ext u v
  by_contra hne
  set d := C₁.lc s₁ a y u v - C₂.lc s₂ a y u v
  have hd : d ≠ 0 := sub_ne_zero.mpr hne
  have hzero : F₁.metricAt s₁ a y d d = 0 := by
    have h1 : F₁.metricAt s₁ a y (C₁.lc s₁ a y u v) d = F₁.metricAt s₁ a y (C₂.lc s₂ a y u v) d := by
      linarith [koszul1 u v d, koszul2 u v d]
    have hlin : F₁.metricAt s₁ a y (C₁.lc s₁ a y u v - C₂.lc s₂ a y u v) d =
        F₁.metricAt s₁ a y (C₁.lc s₁ a y u v) d - F₁.metricAt s₁ a y (C₂.lc s₂ a y u v) d := by
      unfold FloerCylinderInput.metricAt FloerCylinderInput.floerMetric
      simp only [map_sub, LinearMap.sub_apply, ContinuousLinearMap.sub_apply]
    change F₁.metricAt s₁ a y (C₁.lc s₁ a y u v - C₂.lc s₂ a y u v) d = 0
    rw [hlin, h1, sub_self]
  linarith [hpos d hd]

/-- Agreement of `floerPrincipalValue` for two shifted Floer inputs coinciding at `y` and `y + v`. -/
private lemma pv_agree_shift {T : FloerTarget} {k : ℕ} {δ : ℝ}
    {p₁ q₁ p₂ q₂ : FloerEnd T}
    {P₁ : FloerCylinderPath T p₁ q₁} {hP₁ : P₁.admissible k δ} {u₁ : FloerCylinderMap T p₁ q₁}
    {P₂ : FloerCylinderPath T p₂ q₂} {hP₂ : P₂.admissible k δ} {u₂ : FloerCylinderMap T p₂ q₂}
    (C₁ : FloerConnectionData ⟨T, p₁, q₁, P₁, u₁, k, δ, hP₁⟩)
    (C₂ : FloerConnectionData ⟨T, p₂, q₂, P₂, u₂, k, δ, hP₂⟩)
    (base : T.M) (y v_sh : PlaneCoord)
    (hv0 : v_sh 0 = 0)
    (hH : P₁.H (y 1) = P₂.H ((y + v_sh) 1))
    (hJ : P₁.J (y 1) = P₂.J ((y + v_sh) 1))
    (hu : u₁.outward true y = u₂.outward true (y + v_sh))
    (hy_src : u₁.outward true y ∈ (extChartAt T.I base).source)
    (ξ0 : T.E) (U0 V0 : (ℝ × ℝ) →L[ℝ] T.E) (w : ℝ × ℝ) :
    floerPrincipalValue C₁ .trajectory base (floerTS y) ξ0 U0 V0 w =
      floerPrincipalValue C₂ .trajectory base (floerTS (y + v_sh)) ξ0 U0 V0 w := by
  letI := T.σ.manifold
  letI := T.σ.finite
  let X₁ : FloerCylinderInput := ⟨T, p₁, q₁, P₁, u₁, k, δ, hP₁⟩
  let X₂ : FloerCylinderInput := ⟨T, p₂, q₂, P₂, u₂, k, δ, hP₂⟩
  have hy_tgt : X₁.localMap base (floerTS y) ∈ (extChartAt T.I base).target :=
    (extChartAt T.I base).map_source hy_src
  have hloc_eq : X₁.localMap base (floerTS y) = X₂.localMap base (floerTS (y + v_sh)) := by
    show extChartAt T.I base (u₁.outward true y) = extChartAt T.I base (u₂.outward true (y + v_sh))
    rw [hu]
  have hcx_eq : X₁.complexAt (y 1) base = X₂.complexAt ((y + v_sh) 1) base := by
    funext z; ext u
    unfold FloerCylinderInput.complexAt
    dsimp only [X₁, X₂]
    rw [hJ]; rfl
  have hfld_eq : X₁.fieldAt (floerTS y) base = X₂.fieldAt (floerTS (y + v_sh)) base := by
    funext z
    unfold FloerCylinderInput.fieldAt
    have hts1 : (floerTS (y + v_sh)).1 = (floerTS y).1 := by
      change (y + v_sh) 0 = y 0
      simp [hv0]
    have hts2 : (floerTS y).2 = y 1 := rfl
    have hts2' : (floerTS (y + v_sh)).2 = (y + v_sh) 1 := rfl
    dsimp only [X₁, X₂]
    rw [hts1, hts2, hts2', hH]; rfl
  have hlc_eq : C₁.lc (y 1) base (X₁.localMap base (floerTS y)) =
      C₂.lc ((y + v_sh) 1) base (X₁.localMap base (floerTS y)) :=
    lc_eq_of_J_eq_shift C₁ C₂ (y 1) ((y + v_sh) 1) hJ base _ hy_tgt
  have hcor_eq : C₁.corrected (y 1) base (X₁.localMap base (floerTS y)) =
      C₂.corrected ((y + v_sh) 1) base (X₁.localMap base (floerTS y)) := by
    unfold FloerConnectionData.corrected
    dsimp only
    rw [hcx_eq, hlc_eq]
  have htor_eq : C₁.torsion (y 1) base (X₁.localMap base (floerTS y)) =
      C₂.torsion ((y + v_sh) 1) base (X₁.localMap base (floerTS y)) := by
    unfold FloerConnectionData.torsion
    rw [hcor_eq]
  have hts2 : (floerTS y).2 = y 1 := rfl
  have hts2' : (floerTS (y + v_sh)).2 = (y + v_sh) 1 := rfl
  unfold floerPrincipalValue floerPrincipalTensor
  rw [hts2, hts2']
  dsimp only [X₁, X₂] at hloc_eq hcx_eq hfld_eq hlc_eq hcor_eq htor_eq ⊢
  rw [← hloc_eq, hcx_eq, hfld_eq, hcor_eq, htor_eq]

private lemma principalValue_linear_1 {F : FloerCylinderInput} (C : FloerConnectionData F)
    (a : F.target.M) (z : ℝ × ℝ) (c : ℝ) (ξ : F.target.E)
    (D dD L : (ℝ × ℝ) →L[ℝ] F.target.E) (v : ℝ × ℝ) :
    floerPrincipalValue C .trajectory a z (c • ξ) D (c • dD + L) v =
      c • floerPrincipalValue C .trajectory a z ξ D dD v +
        cylinderProject (F.complexAt z.2 a (F.localMap a z)) L v := by
  have hten : ∀ w, floerPrincipalTensor C .trajectory a z (F.localMap a z)
      (c • ξ) D (c • dD + L) w =
      c • floerPrincipalTensor C .trajectory a z (F.localMap a z) ξ D dD w + L w := by
    intro w
    simp only [floerPrincipalTensor_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, map_add, _root_.map_smul, smul_add]
    rw [smul_comm w.1 c, smul_comm FloerHamiltonianConvention.trajectory.coeff c]
    module
  unfold floerPrincipalValue cylinderProject
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, hten, map_add, _root_.map_smul, smul_add]
  module

private lemma cylinderProject_smul' {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : E →L[ℝ] E) (c : ℝ) (M : (ℝ × ℝ) →L[ℝ] E) :
    cylinderProject J (c • M) = c • cylinderProject J M := by
  refine ContinuousLinearMap.ext fun w => ?_
  simp only [cylinderProject, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, _root_.map_smul, ← smul_add, smul_comm (1 / 2 : ℝ) c]

section PureWeak5

attribute [-instance]
  FloerModelledDatum.instW FloerModelledDatum.instSW
  FloerModelledDatum.instY FloerModelledDatum.instSY
  FloerModelledDatum.completeW FloerModelledDatum.completeY
  FloerTarget.group FloerTarget.space FloerTarget.topB
  FloerTarget.top FloerTarget.hausdorff FloerTarget.compact FloerTarget.charts

private lemma weakDeriv_congr_both'' {U : Set PlaneCoord} {v : PlaneCoord}
    {f f' g g' : PlaneCoord → ℝ}
    (hf : f =ᵐ[volume.restrict U] f') (hg : g =ᵐ[volume.restrict U] g')
    (h : chartWeakDeriv U v f g) : chartWeakDeriv U v f' g' := by
  have loc_congr : ∀ {a b : PlaneCoord → ℝ}, a =ᵐ[volume.restrict U] b →
      LocallyIntegrableOn a U volume → LocallyIntegrableOn b U volume := fun hab ha x hx => by
    obtain ⟨s, hs, hint⟩ := ha x hx
    exact ⟨s ∩ U, Filter.inter_mem hs self_mem_nhdsWithin,
      (hint.mono_set inter_subset_left).congr_fun_ae
        (ae_mono (Measure.restrict_mono inter_subset_right le_rfl) hab)⟩
  refine ⟨loc_congr hf h.1, loc_congr hg h.2.1, fun φ hφ => ?_⟩
  have e1 : (∫ y in U, f' y * fderiv ℝ φ y v) = ∫ y in U, f y * fderiv ℝ φ y v :=
    integral_congr_ae (hf.mono fun y hy => by dsimp only; rw [hy])
  have e2 : (∫ y in U, g' y * φ y) = ∫ y in U, g y * φ y :=
    integral_congr_ae (hg.mono fun y hy => by dsimp only; rw [hy])
  rw [e1, e2]
  exact h.2.2 φ hφ

private lemma weakDeriv_zero' (U : Set PlaneCoord) (v : PlaneCoord) :
    chartWeakDeriv U v (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ)) :=
  ⟨locallyIntegrableOn_const 0, locallyIntegrableOn_const 0, fun _ _ => by simp⟩

private lemma weakDeriv_mul_smooth_axis' {U : Set PlaneCoord} (hU : IsOpen U) (d : Fin 2)
    {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) {f g : PlaneCoord → ℝ}
    (hfg : chartWeakDeriv U (planeDir d) f g) :
    chartWeakDeriv U (planeDir d) (fun y => a (y 1) * f y)
      (fun y => a (y 1) * g y + (if d = 1 then deriv a (y 1) * f y else 0)) := by
  have ha_pl : ContDiff ℝ ∞ (fun y : PlaneCoord => a (y 1)) :=
    ha.comp (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff
  have hda_c : Continuous (fun y : PlaneCoord => deriv a (y 1)) :=
    ((ha.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤) :
      (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).continuous_deriv le_rfl).comp
      (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
  have loc_mul : ∀ {c : PlaneCoord → ℝ} {h : PlaneCoord → ℝ}, Continuous c →
      LocallyIntegrableOn h U volume → LocallyIntegrableOn (fun y => c y * h y) U volume := by
    intro c h hc hh
    exact (locallyIntegrableOn_iff hU.isLocallyClosed).mpr fun K hK hKc =>
      (hh.integrableOn_compact_subset hK hKc).continuousOn_mul hc.continuousOn hKc
  have hfd : ∀ y : PlaneCoord, fderiv ℝ (fun z : PlaneCoord => a (z 1)) y (planeDir d) =
      if d = 1 then deriv a (y 1) else 0 := by
    intro y
    have h1 : HasDerivAt a (deriv a (y 1)) (y 1) :=
      (ha.differentiable (by simp) (y 1)).hasDerivAt
    have h2 : HasFDerivAt (fun z : PlaneCoord => a (z 1))
        ((deriv a (y 1)) • (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ)) y := by
      have hc := h1.hasFDerivAt.comp y (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).hasFDerivAt
      convert hc using 1
      ext v; simp [mul_comm]
    rw [h2.fderiv]
    fin_cases d <;> simp [planeDir, EuclideanSpace.single_apply]
  have hloc1 : LocallyIntegrableOn (fun y => a (y 1) * f y) U volume :=
    loc_mul ha_pl.continuous hfg.1
  have hloc_da : LocallyIntegrableOn (fun y => (if d = 1 then deriv a (y 1) else 0) * f y) U volume := by
    split_ifs
    · exact loc_mul hda_c hfg.1
    · simp only [zero_mul]; exact locallyIntegrableOn_zero
  have hloc2 : LocallyIntegrableOn
      (fun y => a (y 1) * g y + (if d = 1 then deriv a (y 1) * f y else 0)) U volume := by
    refine (loc_mul ha_pl.continuous hfg.2.1).add ?_
    split_ifs
    · exact loc_mul hda_c hfg.1
    · exact locallyIntegrableOn_zero
  refine ⟨hloc1, hloc2, fun φ hφ => ?_⟩
  have haφ : IsChartTestFunction U (fun y => a (y 1) * φ y) :=
    ⟨fun m => (ha_pl.of_le (by exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤) :
        (m : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).mul (hφ.1 m),
      hφ.2.1.mul_left, (tsupport_mul_subset_right (f := fun y => a (y 1)) (g := φ)).trans hφ.2.2⟩
  have hfderiv : ∀ y, fderiv ℝ (fun z => a (z 1) * φ z) y (planeDir d) =
      a (y 1) * fderiv ℝ φ y (planeDir d) +
      (if d = 1 then deriv a (y 1) else 0) * φ y := by
    intro y
    have hda' : HasFDerivAt (fun z : PlaneCoord => a (z 1))
        (fderiv ℝ (fun z : PlaneCoord => a (z 1)) y) y :=
      (ha_pl.differentiable (by simp) y).hasFDerivAt
    have hdφ' : HasFDerivAt φ (fderiv ℝ φ y) y := ((hφ.1 1).differentiable le_rfl y).hasFDerivAt
    have hmul := congrArg (fun L => L (planeDir d)) (hda'.mul hdφ').fderiv
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      hfd y] at hmul
    linarith
  have hstep := hfg.2.2 (fun y => a (y 1) * φ y) haφ
  have hφ1 : ContDiff ℝ 1 φ := hφ.1 1
  have hdφc : Continuous (fun y => fderiv ℝ φ y (planeDir d)) :=
    (hφ1.continuous_fderiv le_rfl).clm_apply continuous_const
  have hd0 : ∀ y, y ∉ tsupport φ → fderiv ℝ φ y (planeDir d) = 0 := by
    intro y hy
    have : fderiv ℝ φ y = 0 := by
      by_contra hne; exact hy (support_fderiv_subset ℝ hne)
    rw [this]; rfl
  have h0 : ∀ y, y ∉ tsupport φ → φ y = 0 := fun y hy => image_eq_zero_of_nmem_tsupport hy
  have i1 : IntegrableOn (fun y => (a (y 1) * f y) * fderiv ℝ φ y (planeDir d)) U volume :=
    Seminorm.integrableOn_mul_test hU hloc1 hdφc hφ.2.1 hφ.2.2 hd0
  have i2 : IntegrableOn (fun y => ((if d = 1 then deriv a (y 1) else 0) * f y) * φ y) U volume :=
    Seminorm.integrableOn_mul_test hU hloc_da hφ1.continuous hφ.2.1 hφ.2.2 h0
  have i3 : IntegrableOn (fun y => (a (y 1) * g y) * φ y) U volume :=
    Seminorm.integrableOn_mul_test hU (loc_mul ha_pl.continuous hfg.2.1) hφ1.continuous hφ.2.1 hφ.2.2 h0
  have hlhs : (∫ y in U, f y * fderiv ℝ (fun z => a (z 1) * φ z) y (planeDir d)) =
      (∫ y in U, (a (y 1) * f y) * fderiv ℝ φ y (planeDir d)) +
      (∫ y in U, ((if d = 1 then deriv a (y 1) else 0) * f y) * φ y) := by
    rw [← integral_add i1 i2]
    refine setIntegral_congr_fun hU.measurableSet fun y _ => ?_
    rw [hfderiv y]; ring
  have hrhs : (∫ y in U, g y * (a (y 1) * φ y)) = ∫ y in U, (a (y 1) * g y) * φ y :=
    setIntegral_congr_fun hU.measurableSet fun y _ => by ring
  rw [hlhs, hrhs] at hstep
  have hadd : (∫ y in U, (a (y 1) * g y + (if d = 1 then deriv a (y 1) * f y else 0)) * φ y) =
      (∫ y in U, (a (y 1) * g y) * φ y) +
      (∫ y in U, ((if d = 1 then deriv a (y 1) else 0) * f y) * φ y) := by
    rw [← integral_add i3 i2]
    refine setIntegral_congr_fun hU.measurableSet fun y _ => ?_
    split_ifs <;> ring
  rw [hadd]
  linarith

end PureWeak5

/-- Unified shifted-cutoff commutator identity for a Floer linearization:
if `w_dst` is represented by `φ (y 1) • ξ_s (y + !₂[0, c])`, where `φ = 0` on `I_zero`,
`(H, J, u)` match with shift `c` on `I_match`, `I_zero ∪ I_match = univ`, and `(J, u)` equal
`(Jq, q.loop)` wherever `deriv φ (y 1) ≠ 0`, then
`η_d y = φ (y 1) • η_s (y + !₂[0, c]) + deriv φ (y 1) • projDs q Jq y (ξ_s (y + !₂[0, c]))` a.e. -/
private lemma weakEquation_cutShift
    {T : FloerTarget} {p₁ q₁ p₂ q₂ : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m_src : FloerModelledDatum T p₁ q₁ k δ) (m_dst : FloerModelledDatum T p₂ q₂ k δ)
    (q : FloerEnd T) (Jq : AlmostComplexStructure T.I T.M)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (c : ℝ)
    (I_zero I_match : Set ℝ) (hI_zero : IsOpen I_zero) (hI_match : IsOpen I_match)
    (hcov : ∀ s : ℝ, s ∈ I_zero ∨ s ∈ I_match)
    (hφ0 : ∀ s ∈ I_zero, φ s = 0)
    (hH : ∀ s ∈ I_match, m_dst.stage.path.H s = m_src.stage.path.H (s + c))
    (hJ : ∀ s ∈ I_match, m_dst.stage.path.J s = m_src.stage.path.J (s + c))
    (hu : ∀ y : PlaneCoord, y 1 ∈ I_match →
      m_dst.stage.map.outward true y = m_src.stage.map.outward true (y + !₂[0, c]))
    (hneck : ∀ y : PlaneCoord, deriv φ (y 1) ≠ 0 →
      m_dst.stage.path.J (y 1) = Jq ∧ m_dst.stage.map.outward true y = q.loop (y 0 : FloerTime))
    {w_src : m_src.W} {w_dst : m_dst.W}
    {ξ_s : PlaneCoord → T.E}
    {η_s η_d : PlaneCoord → (PlaneCoord →L[ℝ] T.E)}
    (hξ_s : m_src.src.rel w_src ξ_s)
    (hξ_d : m_dst.src.rel w_dst (fun y => φ (y 1) • ξ_s (y + !₂[0, c])))
    (hη_s : m_src.tgt.rel (m_src.op w_src) η_s)
    (hη_d : m_dst.tgt.rel (m_dst.op w_dst) η_d) :
    ∀ᵐ y : PlaneCoord,
      η_d y = φ (y 1) • η_s (y + !₂[0, c]) +
        deriv φ (y 1) • projDs q Jq y (ξ_s (y + !₂[0, c])) := by
  letI := T.σ.manifold
  letI := T.σ.finite
  classical
  set v : PlaneCoord := !₂[0, c]
  have hv0 : v 0 = 0 := by simp [v]
  let X_s : FloerCylinderInput := m_src.stage.includeData.1.raw
  let X_d : FloerCylinderInput := m_dst.stage.includeData.1.raw
  obtain ⟨C_s⟩ := m_src.models.1
  obtain ⟨C_d⟩ := m_dst.models.1
  have hws : FloerWeakEquation C_s .trajectory ξ_s η_s :=
    (m_src.models.2 C_s w_src ξ_s hξ_s η_s (m_src.tgt.isRealization.rep_mem _ _ hη_s)).mp hη_s
  have hwd : FloerWeakEquation C_d .trajectory (fun y => φ (y 1) • ξ_s (y + v)) η_d :=
    (m_dst.models.2 C_d w_dst _ hξ_d η_d (m_dst.tgt.isRealization.rep_mem _ _ hη_d)).mp hη_d
  let RHS : PlaneCoord → (PlaneCoord →L[ℝ] T.E) := fun y =>
    φ (y 1) • η_s (y + v) + deriv φ (y 1) • projDs q Jq y (ξ_s (y + v))
  have h1c : Continuous (fun y : PlaneCoord => y 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
  let c0 : FloerNormChoice X_d := m_dst.src.choice
  have h0cov : (0 : PlaneCoord) ∈ ⋃ j : Fin c0.m, (c0.patch j).region :=
    c0.covers (show (0 : PlaneCoord) ∈ {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 ≤ 1 ∧ |y 1| ≤ c0.cut} from
      ⟨le_rfl, zero_le_one, by simp [c0.zero_le_cut]⟩)
  let j0 : Fin c0.m := Classical.choose (mem_iUnion.1 h0cov)
  let edim := (c0.patch j0).dim
  let ef := (c0.patch j0).frame
  have hlocal : ∀ z : PlaneCoord, ∃ r > 0, ∀ᵐ y ∂volume.restrict (ball z r), η_d y = RHS y := by
    intro z
    let b0 : T.M := X_d.liftMap z
    have hsrc_open : IsOpen {y : PlaneCoord | X_d.liftMap y ∈ (extChartAt T.I b0).source} :=
      (isOpen_extChartAt_source b0 : IsOpen (extChartAt T.I b0).source).preimage
        (Norm.continuous_liftMap X_d)
    have hz_src : z ∈ {y : PlaneCoord | X_d.liftMap y ∈ (extChartAt T.I b0).source} :=
      mem_extChartAt_source b0
    rcases hcov (z 1) with hz0 | hzm
    · -- Case 1: `z 1 ∈ I_zero`
      have hO : IsOpen ({y : PlaneCoord | X_d.liftMap y ∈ (extChartAt T.I b0).source} ∩
          {y : PlaneCoord | y 1 ∈ I_zero}) := hsrc_open.inter (hI_zero.preimage h1c)
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hO z ⟨hz_src, hz0⟩
      refine ⟨r / 2, half_pos hr, ?_⟩
      have hbr : ∀ w ∈ closedBall z (r / 2),
          X_d.liftMap w ∈ (extChartAt T.I b0).source ∧ w 1 ∈ I_zero :=
        fun w hw => hsub (closedBall_subset_ball (by linarith) hw)
      let Pd : FloerPatch X_d :=
        ⟨b0, edim, ef, ball z (r / 2), isOpen_ball,
          (isCompact_closedBall z (r / 2)).of_isClosed_subset isClosed_closure
            closure_ball_subset_closedBall,
          fun w hw => (hbr w (closure_ball_subset_closedBall hw)).1⟩
      obtain ⟨Ud, _, hjd0⟩ := (hwd Pd).1
      have hjd : Pd.IsFirstJet (fun y => φ (y 1) • ξ_s (y + v)) Ud (fun _ _ => 0) := by
        refine ⟨hjd0.1, fun d i => ?_⟩
        refine weakDeriv_congr_both'' ?_ (Eventually.of_forall fun _ => by simp)
          (weakDeriv_zero' (ball z (r / 2)) (planeDir d))
        filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
        have hy0 := (hbr y (ball_subset_closedBall hy)).2
        simp only [FloerPatch.vCoord, hφ0 _ hy0, zero_smul, map_zero, Pi.zero_apply]
      have hfd := (hwd Pd).2 Ud (fun _ _ => 0) hjd
      filter_upwards [hfd, ae_restrict_mem isOpen_ball.measurableSet] with y hyd hyb
      have h1' := hbr y (ball_subset_closedBall hyb)
      have hφy : φ (y 1) = 0 := hφ0 _ h1'.2
      have hdφy : deriv φ (y 1) = 0 := by
        have hev : φ =ᶠ[𝓝 (y 1)] fun _ => (0 : ℝ) :=
          Filter.eventually_of_mem (hI_zero.mem_nhds h1'.2) fun t ht => hφ0 t ht
        rw [hev.deriv_eq, deriv_const]
      refine ContinuousLinearMap.ext fun w => ?_
      have hinj : ∀ u : T.E,
          X_d.fromCoords b0 (extChartAt T.I b0 (X_d.liftMap y))
            (X_d.toCoords b0 (X_d.liftMap y) u) = u :=
        fun u => FloerConnectionSection.Connection.fromCoords_toCoords X_d b0 h1'.1.1 u
      have hto : X_d.toCoords b0 (X_d.liftMap y) (η_d y w) =
          X_d.toCoords b0 (X_d.liftMap y) (RHS y w) := by
        have hyd_w := hyd w
        dsimp only [Pd] at hyd_w
        change X_d.toCoords b0 (X_d.liftMap y) (η_d y w) = _ at hyd_w
        rw [hyd_w]
        have hvc : Pd.vCoord (fun y => φ (y 1) • ξ_s (y + v)) y = (0 : ℝ) • 0 := by
          simp only [FloerPatch.vCoord, hφy, zero_smul, map_zero]
        have hcol : FloerColumns.atPoint (F := X_d) (fun _ _ => (0 : T.E)) y =
            (0 : ℝ) • 0 + 0 := by
          refine ContinuousLinearMap.ext fun u => ?_
          simp [FloerColumns.atPoint]
        rw [hvc, hcol, principalValue_linear_1]
        have h0c : cylinderProject (X_d.complexAt (floerTS y).2 b0 (X_d.localMap b0 (floerTS y)))
            (0 : (ℝ × ℝ) →L[ℝ] T.E) (floerTS w) = 0 := by
          simp [cylinderProject]
        rw [zero_smul, zero_add, h0c]
        simp only [RHS, hφy, hdφy, zero_smul, add_zero, ContinuousLinearMap.zero_apply, map_zero]
      have := congrArg (X_d.fromCoords b0 (extChartAt T.I b0 (X_d.liftMap y))) hto
      rwa [hinj, hinj] at this
    · -- Case 2: `z 1 ∈ I_match`
      have hO : IsOpen ({y : PlaneCoord | X_d.liftMap y ∈ (extChartAt T.I b0).source} ∩
          {y : PlaneCoord | y 1 ∈ I_match}) := hsrc_open.inter (hI_match.preimage h1c)
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hO z ⟨hz_src, hzm⟩
      refine ⟨r / 2, half_pos hr, ?_⟩
      have hbr : ∀ w ∈ closedBall z (r / 2),
          X_d.liftMap w ∈ (extChartAt T.I b0).source ∧ w 1 ∈ I_match :=
        fun w hw => hsub (closedBall_subset_ball (by linarith) hw)
      let Pd : FloerPatch X_d :=
        ⟨b0, edim, ef, ball z (r / 2), isOpen_ball,
          (isCompact_closedBall z (r / 2)).of_isClosed_subset isClosed_closure
            closure_ball_subset_closedBall,
          fun w hw => (hbr w (closure_ball_subset_closedBall hw)).1⟩
      let Ps : FloerPatch X_s :=
        ⟨b0, edim, ef, ball (z + v) (r / 2), isOpen_ball,
          (isCompact_closedBall (z + v) (r / 2)).of_isClosed_subset isClosed_closure
            closure_ball_subset_closedBall,
          fun w hw => by
            have hw1 : w ∈ closedBall (z + v) (r / 2) := closure_ball_subset_closedBall hw
            have hwc : w - v ∈ closedBall z (r / 2) := by
              rw [mem_closedBall, dist_eq_norm] at hw1 ⊢
              have heq : w - v - z = w - (z + v) := by abel
              rwa [heq]
            have hmem := hbr (w - v) hwc
            have hpt : X_d.liftMap (w - v) = X_s.liftMap w := by
              have h1 := hu (w - v) hmem.2
              rwa [sub_add_cancel] at h1
            change X_s.liftMap w ∈ (extChartAt T.I b0).source
            rw [← hpt]; exact hmem.1⟩
      obtain ⟨Us, Vs, hjs⟩ := (hws Ps).1
      have himg : (fun y : PlaneCoord => y + v) '' ball z (r / 2) = ball (z + v) (r / 2) := by
        ext w; constructor
        · rintro ⟨y, hy, rfl⟩
          rw [mem_ball, dist_eq_norm] at hy ⊢
          have heq : y + v - (z + v) = y - z := by abel
          rwa [heq]
        · intro hw
          refine ⟨w - v, ?_, sub_add_cancel w v⟩
          rw [mem_ball, dist_eq_norm] at hw ⊢
          have heq : w - v - z = w - (z + v) := by abel
          rwa [heq]
      let Us' : Fin 2 → PlaneCoord → T.E := Us
      let Vs' : Fin 2 → PlaneCoord → T.E := Vs
      let vc : PlaneCoord → T.E := fun y => Pd.vCoord (fun w => ξ_s (w + v)) y
      let Ud : FloerColumns X_d := fun d y => Us' d (y + v)
      let Vd : FloerColumns X_d := fun d y =>
        φ (y 1) • Vs' d (y + v) +
          if d = 1 then deriv φ (y 1) • vc y else (0 : T.E)
      have hkey_mf : ∀ (m₁ m₂ : T.M), m₁ = m₂ → ∀ (u : T.E),
          (mfderiv T.I 𝓘(ℝ, T.E) (extChartAt T.I b0) m₁ u : T.E) =
            mfderiv T.I 𝓘(ℝ, T.E) (extChartAt T.I b0) m₂ u := by
        rintro _ _ rfl _; rfl
      have hjd : Pd.IsFirstJet (fun y => φ (y 1) • ξ_s (y + v)) Ud Vd := by
        refine ⟨fun d i => ?_, fun d i => ?_⟩
        · have htr := chartWeakDeriv_comp_add_right (U := ball z (r / 2)) (v := v)
            (by rw [himg]; exact hjs.1 d i)
          refine weakDeriv_congr_both'' ?_ EventuallyEq.rfl htr
          filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
          have hy_m := (hbr y (ball_subset_closedBall hy)).2
          have heq_u : X_s.liftMap (y + v) = X_d.liftMap y := (hu y hy_m).symm
          show ef (extChartAt T.I b0 (X_s.liftMap (y + v))) i =
            ef (extChartAt T.I b0 (X_d.liftMap y)) i
          rw [heq_u]
        · have htr := chartWeakDeriv_comp_add_right (U := ball z (r / 2)) (v := v)
            (by rw [himg]; exact hjs.2 d i)
          have hmul := weakDeriv_mul_smooth_axis' isOpen_ball d hφ htr
          refine weakDeriv_congr_both'' ?_ ?_ hmul
          · filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
            have hy_m := (hbr y (ball_subset_closedBall hy)).2
            have heq_u : X_s.liftMap (y + v) = X_d.liftMap y := (hu y hy_m).symm
            show φ (y 1) * ef (X_s.toCoords b0 (X_s.liftMap (y + v)) (ξ_s (y + v))) i =
              ef (X_d.toCoords b0 (X_d.liftMap y) (φ (y 1) • ξ_s (y + v))) i
            rw [_root_.map_smul, _root_.map_smul, Pi.smul_apply, smul_eq_mul]
            congr 1
            exact congrFun (congrArg ef (hkey_mf _ _ heq_u _)) i
          · filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
            have hy_m := (hbr y (ball_subset_closedBall hy)).2
            have heq_u : X_s.liftMap (y + v) = X_d.liftMap y := (hu y hy_m).symm
            show φ (y 1) * ef (Vs d (y + v)) i +
                (if d = 1 then deriv φ (y 1) * ef (X_s.toCoords b0 (X_s.liftMap (y + v)) (ξ_s (y + v))) i else 0) =
              ef (φ (y 1) • Vs' d (y + v) +
                if d = 1 then deriv φ (y 1) • vc y else (0 : T.E)) i
            have hmf_i : ef (X_s.toCoords b0 (X_s.liftMap (y + v)) (ξ_s (y + v))) i =
                ef (vc y) i :=
              congrFun (congrArg ef (hkey_mf _ _ heq_u _)) i
            rw [hmf_i]
            split_ifs <;> simp [Vs', map_add, _root_.map_smul]
      have hfs_raw := (hws Ps).2 Us Vs hjs
      have hmp : MeasurePreserving (fun y : PlaneCoord => y + v) volume volume :=
        measurePreserving_add_right volume v
      have hme : MeasurableEmbedding (fun y : PlaneCoord => y + v) :=
        (Homeomorph.addRight v).measurableEmbedding
      have hpre : (fun y : PlaneCoord => y + v) ⁻¹' ball (z + v) (r / 2) = ball z (r / 2) := by
        rw [← himg]; exact Set.preimage_image_eq _ (add_left_injective v)
      have hres : MeasurePreserving (fun y : PlaneCoord => y + v)
          (volume.restrict (ball z (r / 2))) (volume.restrict (ball (z + v) (r / 2))) := by
        have h1 := hmp.restrict_preimage_emb hme (ball (z + v) (r / 2))
        rwa [hpre] at h1
      have hfs := hres.quasiMeasurePreserving.ae hfs_raw
      have hfd := (hwd Pd).2 Ud Vd hjd
      filter_upwards [hfs, hfd, ae_restrict_mem isOpen_ball.measurableSet] with y hys hyd hyb
      have h1' := hbr y (ball_subset_closedBall hyb)
      have hysrc := h1'.1
      have hy_m := h1'.2
      have hv1 : (y + v) 1 = y 1 + c := by simp [v]
      refine ContinuousLinearMap.ext fun w => ?_
      have hinj : ∀ u : T.E,
          X_d.fromCoords b0 (extChartAt T.I b0 (X_d.liftMap y))
            (X_d.toCoords b0 (X_d.liftMap y) u) = u :=
        fun u => FloerConnectionSection.Connection.fromCoords_toCoords X_d b0 hysrc.1 u
      have hto : X_d.toCoords b0 (X_d.liftMap y) (η_d y w) =
          X_d.toCoords b0 (X_d.liftMap y) (RHS y w) := by
        have hyd_w := hyd w
        dsimp only [Pd] at hyd_w
        change X_d.toCoords b0 (X_d.liftMap y) (η_d y w) = _ at hyd_w
        rw [hyd_w]
        let L₁ : (ℝ × ℝ) →L[ℝ] X_d.target.E :=
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
            (deriv φ (y 1) • Pd.vCoord (fun y => ξ_s (y + v)) y)
        have hvc : Pd.vCoord (fun y => φ (y 1) • ξ_s (y + v)) y =
            φ (y 1) • Pd.vCoord (fun y => ξ_s (y + v)) y := by
          simp [FloerPatch.vCoord, _root_.map_smul]
        have hcol : FloerColumns.atPoint (F := X_d) Vd y =
            φ (y 1) • FloerColumns.atPoint (F := X_d) Vs' (y + v) + L₁ := by
          refine ContinuousLinearMap.ext fun u => ?_
          dsimp only [X_d]
          simp only [FloerColumns.atPoint, Vd, L₁, ContinuousLinearMap.add_apply,
            ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply,
            ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
            show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) = 1 from rfl, ↓reduceIte, add_zero]
          simp only [smul_add]
          rw [smul_comm u.1 (φ (y 1)), smul_comm u.2 (φ (y 1))]
          abel
        have hUeq : FloerColumns.atPoint (F := X_d) Ud y =
            FloerColumns.atPoint (F := X_d) Us' (y + v) := rfl
        rw [hvc, hcol, hUeq, principalValue_linear_1]
        have hterm1 : floerPrincipalValue C_d .trajectory b0 (floerTS y)
            (Pd.vCoord (fun y => ξ_s (y + v)) y)
            (FloerColumns.atPoint (F := X_d) Us' (y + v))
            (FloerColumns.atPoint (F := X_d) Vs' (y + v)) (floerTS w) =
            X_d.toCoords b0 (X_d.liftMap y) (η_s (y + v) w) := by
          have hpv := pv_agree_shift C_d C_s b0 y v hv0
            (by rw [hv1]; exact hH (y 1) hy_m)
            (by rw [hv1]; exact hJ (y 1) hy_m)
            (hu y hy_m) hysrc
            (Pd.vCoord (fun y => ξ_s (y + v)) y)
            (FloerColumns.atPoint (F := X_d) Us' (y + v))
            (FloerColumns.atPoint (F := X_d) Vs' (y + v))
            (floerTS w)
          have hvp : Pd.vCoord (fun y => ξ_s (y + v)) y = Ps.vCoord ξ_s (y + v) :=
            hkey_mf _ _ (hu y hy_m) _
          refine hpv.trans ?_
          change floerPrincipalValue C_s .trajectory b0 (floerTS (y + v))
              (Pd.vCoord (fun y => ξ_s (y + v)) y)
              (FloerColumns.atPoint (F := X_s) Us (y + v))
              (FloerColumns.atPoint (F := X_s) Vs (y + v)) (floerTS w) = _
          rw [hvp]
          exact (hys w).symm.trans (hkey_mf _ _ (hu y hy_m) _).symm
        have hterm2 : cylinderProject
            (X_d.complexAt (floerTS y).2 b0 (X_d.localMap b0 (floerTS y))) L₁ (floerTS w) =
            deriv φ (y 1) • X_d.toCoords b0 (X_d.liftMap y) (projDs q Jq y (ξ_s (y + v)) w) := by
          by_cases hd0 : deriv φ (y 1) = 0
          · have hL0 : L₁ = 0 := by
              refine ContinuousLinearMap.ext fun u => ?_
              simp [L₁, hd0]
            rw [hL0, hd0, zero_smul]
            simp [cylinderProject]
          · have hL₁_sm : L₁ = deriv φ (y 1) •
                ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
                  (Pd.vCoord (fun y => ξ_s (y + v)) y)) := by
              refine ContinuousLinearMap.ext fun u => ?_
              simp only [L₁, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply,
                ContinuousLinearMap.coe_snd']
              exact smul_comm u.2 (deriv φ (y 1)) _
            rw [hL₁_sm, cylinderProject_smul', ContinuousLinearMap.smul_apply]
            have hnk := hneck y hd0
            have hproj := projDs_toCoords (P' := m_dst.stage.path)
              (hP' := m_dst.stage.small)
              (u' := m_dst.stage.map) q Jq b0 y hysrc hnk.1 hnk.2 (ξ_s (y + v)) w
            exact congrArg (deriv φ (y 1) • ·) hproj.symm
        rw [hterm1, hterm2]
        simp only [RHS, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
          map_add, _root_.map_smul]
      have := congrArg (X_d.fromCoords b0 (extChartAt T.I b0 (X_d.liftMap y))) hto
      rwa [hinj, hinj] at this
  choose r hr0 hball using hlocal
  have hbn : ∀ n : ℕ, ∀ᵐ y ∂volume.restrict (closedBall (0 : PlaneCoord) (n + 1)), η_d y = RHS y := by
    intro n
    obtain ⟨t, ht⟩ := (isCompact_closedBall (0 : PlaneCoord) (n + 1)).elim_finite_subcover
      (fun z : PlaneCoord => ball z (r z)) (fun _ => isOpen_ball)
      (fun y _ => mem_iUnion.2 ⟨y, mem_ball_self (hr0 y)⟩)
    refine ae_restrict_of_ae_restrict_of_subset ht ?_
    have hunion : ∀ s : Finset PlaneCoord,
        ∀ᵐ y ∂volume.restrict (⋃ z ∈ s, ball z (r z)), η_d y = RHS y := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | @insert z s _ ih =>
        rw [Finset.set_biUnion_insert, ae_restrict_union_iff]
        exact ⟨hball z, ih⟩
    exact hunion t
  have hmem_n : ∀ n : ℕ, ∀ᵐ y ∂volume, y ∈ closedBall (0 : PlaneCoord) (n + 1) → η_d y = RHS y :=
    fun n => (ae_restrict_iff' measurableSet_closedBall).mp (hbn n)
  filter_upwards [ae_all_iff.mpr hmem_n] with y hy
  obtain ⟨n, hn⟩ := exists_nat_gt ‖y‖
  exact hy n (by rw [mem_closedBall, dist_zero_right]; linarith)

/-- Approximate right inverse `Q_approx` and error operator `E_err = (D_{d₂₃} + L₃) ∘ Q_approx - id`
on `gR.d₂₃.glued.Y`, together with exact a.e. commutator formulas for `S_pos (E_err η)`,
`S_neg (E_err η)`, `S_pos η₀`, and `S_neg η₀`. -/
private structure D23ApproxInvData
    {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    {D : SmoothTripleData T p q r s k δ} {L'₂ L'₁ : ℝ}
    (gR : RightIteratedGluing D L'₂ L'₁)
    (ops : D23SplitGlueOps gR)
    (Q₂ : D.m₂.Y →L[ℝ] Aux D.C₂.n × D.m₂.W)
    (Q₃ : D.m₃.Y →L[ℝ] Aux D.C₃.n × D.m₃.W) where
  Q_approx : gR.d₂₃.glued.Y →L[ℝ] Aux (gR.S₂₃.n₁ + gR.S₂₃.n₂) × gR.d₂₃.glued.W
  E_err : gR.d₂₃.glued.Y →L[ℝ] gR.d₂₃.glued.Y
  hE_def : ∀ η : gR.d₂₃.glued.Y,
    E_err η = stabilizedValue gR.d₂₃.glued.op gR.S₂₃.L₃ (Q_approx η) - η
  hQ_fst : ∀ η : gR.d₂₃.glued.Y,
    (Q_approx η).1 = gR.S₂₃.e.toLinearMap
      (auxCast gR.hmatch₂₃.1.symm (Q₂ (ops.S_pos η)).1,
       auxCast gR.hmatch₂₃.2.1.symm (Q₃ (ops.S_neg η)).1)
  hQ_snd : ∀ η : gR.d₂₃.glued.Y,
    (Q_approx η).2 = ops.cutW_pos (Q₂ (ops.S_pos η)).2 + ops.cutW_neg (Q₃ (ops.S_neg η)).2
  hS_pos_E : ∀ (η : gR.d₂₃.glued.Y) (ξ₃ : PlaneCoord → T.E)
      (θ_pos : PlaneCoord → (PlaneCoord →L[ℝ] T.E)),
    D.m₃.src.rel (Q₃ (ops.S_neg η)).2 ξ₃ →
    D.m₂.tgt.rel (ops.S_pos (E_err η)) θ_pos →
    ∀ᵐ y : PlaneCoord,
      θ_pos y = (-deriv floerCut (-y 1 - L'₂ / 2 + 2)) •
        projDs r D.m₂.stage.path.minus y (ξ₃ (y + !₂[0, 2 * L'₂]))
  hS_neg_E : ∀ (η : gR.d₂₃.glued.Y) (ξ₂ : PlaneCoord → T.E)
      (θ_neg : PlaneCoord → (PlaneCoord →L[ℝ] T.E)),
    D.m₂.src.rel (Q₂ (ops.S_pos η)).2 ξ₂ →
    D.m₃.tgt.rel (ops.S_neg (E_err η)) θ_neg →
    ∀ᵐ y : PlaneCoord,
      θ_neg y = deriv floerCut (y 1 - L'₂ / 2 + 2) •
        projDs r D.m₂.stage.path.minus y (ξ₂ (y + !₂[0, -2 * L'₂]))
  hS_pos_def : ∀ (x : D.K) (ξ₂ : PlaneCoord → T.E)
      (θ_pos : PlaneCoord → (PlaneCoord →L[ℝ] T.E)),
    D.m₂.src.rel x.2.1.1.2 ξ₂ →
    D.m₂.tgt.rel (ops.S_pos (stabilizedValue gR.d₂₃.glued.op gR.S₂₃.L₃
      (rightIteratedStep1Preglue gR x))) θ_pos →
    ∀ᵐ y : PlaneCoord,
      θ_pos y = deriv floerCut (y 1 + L'₂) •
        projDs r D.m₂.stage.path.minus y (ξ₂ y)
  hS_neg_def : ∀ (x : D.K) (ξ₃ : PlaneCoord → T.E)
      (θ_neg : PlaneCoord → (PlaneCoord →L[ℝ] T.E)),
    D.m₃.src.rel x.2.2.1.2 ξ₃ →
    D.m₃.tgt.rel (ops.S_neg (stabilizedValue gR.d₂₃.glued.op gR.S₂₃.L₃
      (rightIteratedStep1Preglue gR x))) θ_neg →
    ∀ᵐ y : PlaneCoord,
      θ_neg y = (-deriv floerCut (-y 1 + L'₂)) •
        projDs r D.m₂.stage.path.minus y (ξ₃ y)

/-- Derivative of `floerCut` vanishes outside `(1, 2)`. -/
private lemma deriv_floerCut_eq_zero_of_not_mem {s : ℝ} (hs : s ≤ 1 ∨ 2 ≤ s) :
    deriv floerCut s = 0 := by
  rcases hs with h1 | h2
  · by_cases hlt : s < 1
    · have hev : floerCut =ᶠ[𝓝 s] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (isOpen_Iio.mem_nhds hlt) fun t ht =>
          floerCut_eq_zero_of_le_one (le_of_lt ht)
      rw [hev.deriv_eq, deriv_const]
    · have hs1 : s = 1 := by linarith
      subst hs1
      have hd : HasDerivAt floerCut (deriv floerCut 1) 1 :=
        (contDiff_floerCut'.differentiable (by simp) 1).hasDerivAt
      have hleft : HasDerivWithinAt floerCut 0 (Set.Iic 1) 1 :=
        (hasDerivWithinAt_const (1 : ℝ) (Set.Iic 1) (0 : ℝ)).congr
          (fun t ht => floerCut_eq_zero_of_le_one ht) (floerCut_eq_zero_of_le_one le_rfl)
      exact (hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Iic (1 : ℝ) (1 : ℝ) Set.right_mem_Iic)).symm.trans
        (hleft.derivWithin (uniqueDiffOn_Iic (1 : ℝ) (1 : ℝ) Set.right_mem_Iic))
  · by_cases hgt : 2 < s
    · have hev : floerCut =ᶠ[𝓝 s] fun _ => (1 : ℝ) :=
        Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hgt) fun t ht =>
          floerCut_eq_one_of_two_le (le_of_lt ht)
      rw [hev.deriv_eq, deriv_const]
    · have hs2 : s = 2 := by linarith
      subst hs2
      have hd : HasDerivAt floerCut (deriv floerCut 2) 2 :=
        (contDiff_floerCut'.differentiable (by simp) 2).hasDerivAt
      have hright : HasDerivWithinAt floerCut 0 (Set.Ici 2) 2 :=
        (hasDerivWithinAt_const (2 : ℝ) (Set.Ici 2) (1 : ℝ)).congr
          (fun t ht => floerCut_eq_one_of_two_le ht) (floerCut_eq_one_of_two_le le_rfl)
      exact (hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici (2 : ℝ) (2 : ℝ) Set.left_mem_Ici)).symm.trans
        (hright.derivWithin (uniqueDiffOn_Ici (2 : ℝ) (2 : ℝ) Set.left_mem_Ici))

private lemma deriv_floerCut_add (c s : ℝ) :
    deriv (fun t => floerCut (t + c)) s = deriv floerCut (s + c) := by
  have h1 : HasDerivAt floerCut (deriv floerCut (s + c)) (s + c) :=
    (contDiff_floerCut'.differentiable (by simp) (s + c)).hasDerivAt
  have h2 : HasDerivAt (fun t : ℝ => t + c) 1 s := (hasDerivAt_id s).add_const c
  simpa only [mul_one] using (h1.comp s h2).deriv

private lemma deriv_floerCut_neg_add (c s : ℝ) :
    deriv (fun t => floerCut (-t + c)) s = -deriv floerCut (-s + c) := by
  have h1 : HasDerivAt floerCut (deriv floerCut (-s + c)) (-s + c) :=
    (contDiff_floerCut'.differentiable (by simp) (-s + c)).hasDerivAt
  have h2 : HasDerivAt (fun t : ℝ => -t + c) (-1) s := (hasDerivAt_id s).neg.add_const c
  simpa only [mul_neg, mul_one] using (h1.comp s h2).deriv

private lemma deriv_floerCut_neg (s : ℝ) :
    deriv (fun t => floerCut (-t)) s = -deriv floerCut (-s) := by
  simpa only [add_zero] using deriv_floerCut_neg_add 0 s

/-- Construct `D23ApproxInvData` from `ops : D23SplitGlueOps gR` and fixed right inverses `Q₂, Q₃`,
when `2 * D.R₀ + 8 ≤ L'₂`. -/
private lemma exists_d23ApproxInvData
    {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    {D : SmoothTripleData T p q r s k δ} {L'₂ L'₁ : ℝ}
    (gR : RightIteratedGluing D L'₂ L'₁)
    (hL'₂ : 2 * (D.R₀ : ℝ) + 8 ≤ L'₂)
    (ops : D23SplitGlueOps gR)
    (Q₂ : D.m₂.Y →L[ℝ] Aux D.C₂.n × D.m₂.W)
    (hQ₂ : ∀ y : D.m₂.Y, stabilizedValue D.m₂.op D.C₂.L (Q₂ y) = y)
    (Q₃ : D.m₃.Y →L[ℝ] Aux D.C₃.n × D.m₃.W)
    (hQ₃ : ∀ y : D.m₃.Y, stabilizedValue D.m₃.op D.C₃.L (Q₃ y) = y) :
    Nonempty (D23ApproxInvData gR ops Q₂ Q₃) := by
  have hL'₂_basic : (D.R₀ : ℝ) + 4 ≤ L'₂ := by linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
  have hneck := d23_const_on_neck gR hL'₂_basic
  have hag := d23_agrees_with_shifted_pieces gR hL'₂_basic
  have hsh23 : gR.d₂₃.shift = !₂[0, -L'₂] := gR.hpre₂₃.1
  -- Build `Q_approx` and `E_err` as continuous linear maps
  let auxCast₂ : Aux D.C₂.n →L[ℝ] Aux gR.S₂₃.n₁ :=
    ⟨(auxCast gR.hmatch₂₃.1.symm).toLinearMap,
      (auxCast gR.hmatch₂₃.1.symm).toLinearMap.continuous_of_finiteDimensional⟩
  let auxCast₃ : Aux D.C₃.n →L[ℝ] Aux gR.S₂₃.n₂ :=
    ⟨(auxCast gR.hmatch₂₃.2.1.symm).toLinearMap,
      (auxCast gR.hmatch₂₃.2.1.symm).toLinearMap.continuous_of_finiteDimensional⟩
  let eCLM : Aux gR.S₂₃.n₁ × Aux gR.S₂₃.n₂ →L[ℝ] Aux (gR.S₂₃.n₁ + gR.S₂₃.n₂) :=
    ⟨gR.S₂₃.e.toLinearMap, gR.S₂₃.e.toLinearMap.continuous_of_finiteDimensional⟩
  let Q_aux : gR.d₂₃.glued.Y →L[ℝ] Aux (gR.S₂₃.n₁ + gR.S₂₃.n₂) :=
    eCLM.comp ((auxCast₂.comp ((ContinuousLinearMap.fst ℝ _ _).comp (Q₂.comp ops.S_pos))).prod
      (auxCast₃.comp ((ContinuousLinearMap.fst ℝ _ _).comp (Q₃.comp ops.S_neg))))
  let Q_sec : gR.d₂₃.glued.Y →L[ℝ] gR.d₂₃.glued.W :=
    ops.cutW_pos.comp ((ContinuousLinearMap.snd ℝ _ _).comp (Q₂.comp ops.S_pos)) +
      ops.cutW_neg.comp ((ContinuousLinearMap.snd ℝ _ _).comp (Q₃.comp ops.S_neg))
  let Q_approx : gR.d₂₃.glued.Y →L[ℝ] Aux (gR.S₂₃.n₁ + gR.S₂₃.n₂) × gR.d₂₃.glued.W :=
    Q_aux.prod Q_sec
  let E_err : gR.d₂₃.glued.Y →L[ℝ] gR.d₂₃.glued.Y :=
    (augmented gR.d₂₃.glued.op gR.S₂₃.L₃).comp Q_approx - ContinuousLinearMap.id ℝ gR.d₂₃.glued.Y
  -- Helper: casting `gR.S₂₃.L₁` and `gR.S₂₃.L₂` to `D.C₂.L` and `D.C₃.L`
  have hL1_cast : ∀ a₂ : Aux D.C₂.n,
      gR.S₂₃.L₁ (auxCast gR.hmatch₂₃.1.symm a₂) = D.C₂.L a₂ := by
    have hgen : ∀ {n₁ n₂ : ℕ} (hn : n₁ = n₂)
        (L₁ : Aux n₁ →ₗ[ℝ] D.m₂.Y) (L₂ : Aux n₂ →ₗ[ℝ] D.m₂.Y) (a : Aux n₂),
        HEq L₁ L₂ → L₁ (auxCast hn.symm a) = L₂ a := by
      rintro n _ rfl L₁ L₂ a hL
      cases eq_of_heq hL
      have ha : auxCast (rfl : n = n) a = a := by ext i; rfl
      rw [ha]
    exact fun a₂ => hgen gR.hmatch₂₃.1 gR.S₂₃.L₁ D.C₂.L a₂ gR.hmatch₂₃.2.2.1
  have hL2_cast : ∀ a₃ : Aux D.C₃.n,
      gR.S₂₃.L₂ (auxCast gR.hmatch₂₃.2.1.symm a₃) = D.C₃.L a₃ := by
    have hgen : ∀ {n₁ n₂ : ℕ} (hn : n₁ = n₂)
        (L₁ : Aux n₁ →ₗ[ℝ] D.m₃.Y) (L₂ : Aux n₂ →ₗ[ℝ] D.m₃.Y) (a : Aux n₂),
        HEq L₁ L₂ → L₁ (auxCast hn.symm a) = L₂ a := by
      rintro n _ rfl L₁ L₂ a hL
      cases eq_of_heq hL
      have ha : auxCast (rfl : n = n) a = a := by ext i; rfl
      rw [ha]
    exact fun a₃ => hgen gR.hmatch₂₃.2.1 gR.S₂₃.L₂ D.C₃.L a₃ gR.hmatch₂₃.2.2.2.1
  -- Helper: representative of `E_err η` on `gR.d₂₃.glued.Y`
  have hE_rep : ∀ (η : gR.d₂₃.glued.Y) (ξ₂ ξ₃ : PlaneCoord → T.E)
      (θE : PlaneCoord → (PlaneCoord →L[ℝ] T.E)),
      D.m₂.src.rel (Q₂ (ops.S_pos η)).2 ξ₂ →
      D.m₃.src.rel (Q₃ (ops.S_neg η)).2 ξ₃ →
      gR.d₂₃.glued.tgt.rel (E_err η) θE →
      ∀ᵐ y : PlaneCoord,
        θE y = deriv floerCut (y 1 + L'₂ / 2 + 2) •
            projDs r D.m₂.stage.path.minus y (ξ₂ (y + !₂[0, -L'₂])) +
          (-deriv floerCut (-y 1 + L'₂ / 2 + 2)) •
            projDs r D.m₂.stage.path.minus y (ξ₃ (y + !₂[0, L'₂])) := by
    intro η ξ₂ ξ₃ θE hξ₂ hξ₃ hθE
    set a₂ := (Q₂ (ops.S_pos η)).1
    set w₂ := (Q₂ (ops.S_pos η)).2
    set a₃ := (Q₃ (ops.S_neg η)).1
    set w₃ := (Q₃ (ops.S_neg η)).2
    obtain ⟨θ, hθ⟩ := gR.d₂₃.glued.tgt.isRealization.exists_rep η
    obtain ⟨η₂, hη₂⟩ := D.m₂.tgt.isRealization.exists_rep (D.m₂.op w₂)
    obtain ⟨η₃, hη₃⟩ := D.m₃.tgt.isRealization.exists_rep (D.m₃.op w₃)
    obtain ⟨α₂, hα₂, hα₂_supp⟩ := D.hSupp₂ a₂
    obtain ⟨α₃, hα₃, hα₃_supp⟩ := D.hSupp₃ a₃
    obtain ⟨η_d2, hη_d2⟩ := gR.d₂₃.glued.tgt.isRealization.exists_rep (gR.d₂₃.glued.op (ops.cutW_pos w₂))
    obtain ⟨η_d3, hη_d3⟩ := gR.d₂₃.glued.tgt.isRealization.exists_rep (gR.d₂₃.glued.op (ops.cutW_neg w₃))
    have hα₂' : D.m₂.tgt.rel (gR.S₂₃.L₁ (auxCast gR.hmatch₂₃.1.symm a₂)) α₂ := by
      rwa [hL1_cast a₂]
    have hα₃' : D.m₃.tgt.rel (gR.S₂₃.L₂ (auxCast gR.hmatch₂₃.2.1.symm a₃)) α₃ := by
      rwa [hL2_cast a₃]
    obtain ⟨α₃g, hα₃g, hα₃g_ae⟩ := gR.S₂₃.Λ_glued _ _ α₂ α₃ hα₂' hα₃'
    -- Apply `weakEquation_cutShift` to `ops.cutW_pos w₂`
    have hcomm2 := weakEquation_cutShift D.m₂ gR.d₂₃.glued r D.m₂.stage.path.minus
      (fun s => floerCut (s + L'₂ / 2 + 2))
      (contDiff_floerCut'.comp ((contDiff_id.add contDiff_const).add contDiff_const))
      (-L'₂) (Iio (-L'₂ / 2 - 1)) (Ioi (-L'₂ / 2 - 2)) isOpen_Iio isOpen_Ioi
      (fun s => if h : s < -L'₂ / 2 - 1 then Or.inl h else Or.inr (show -L'₂ / 2 - 2 < s by linarith))
      (fun s hs => floerCut_eq_zero_of_le_one (by change s < -L'₂ / 2 - 1 at hs; linarith))
      (fun s hs => by
        have h := (hag.1 s (by change -L'₂ / 2 - 2 < s at hs; linarith)).1
        rwa [sub_eq_add_neg] at h)
      (fun s hs => by
        have h := (hag.1 s (by change -L'₂ / 2 - 2 < s at hs; linarith)).2
        rwa [sub_eq_add_neg] at h)
      (fun y hy => by
        change gR.d₂₃.glued.stage.map.u ((y 0 : FloerTime), y 1) =
          D.m₂.stage.map.u (((y + !₂[0, -L'₂]) 0 : FloerTime), (y + !₂[0, -L'₂]) 1)
        have h0 : (y + !₂[0, -L'₂]) 0 = y 0 := by simp
        have h1 : (y + !₂[0, -L'₂]) 1 = y 1 - L'₂ := by simp [sub_eq_add_neg]
        rw [h0, h1]
        exact hag.2.1 _ _ (by change -L'₂ / 2 - 2 < y 1 at hy; linarith))
      (fun y hy => by
        have hfun : (fun s => floerCut (s + L'₂ / 2 + 2)) = fun s => floerCut (s + (L'₂ / 2 + 2)) :=
          funext fun s => by congr 1; ring
        rw [hfun, deriv_floerCut_add] at hy
        have hlt : 1 < y 1 + (L'₂ / 2 + 2) ∧ y 1 + (L'₂ / 2 + 2) < 2 := by
          by_contra hnot
          push_neg at hnot
          rcases le_or_lt (y 1 + (L'₂ / 2 + 2)) 1 with h1 | h1
          · exact hy (deriv_floerCut_eq_zero_of_not_mem (Or.inl h1))
          · exact hy (deriv_floerCut_eq_zero_of_not_mem (Or.inr (hnot h1)))
        have habs : |y 1| ≤ L'₂ - (D.R₀ : ℝ) - 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        exact ⟨(hneck.1 (y 1) habs).2, hneck.2 (y 0 : FloerTime) (y 1) habs⟩)
      hξ₂ (ops.cutW_pos_rep w₂ ξ₂ hξ₂) hη₂ hη_d2
    -- Apply `weakEquation_cutShift` to `ops.cutW_neg w₃`
    have hcomm3 := weakEquation_cutShift D.m₃ gR.d₂₃.glued r D.m₂.stage.path.minus
      (fun s => floerCut (-s + L'₂ / 2 + 2))
      (contDiff_floerCut'.comp ((contDiff_neg.add contDiff_const).add contDiff_const))
      L'₂ (Ioi (L'₂ / 2 + 1)) (Iio (L'₂ / 2 + 2)) isOpen_Ioi isOpen_Iio
      (fun s => if h : L'₂ / 2 + 1 < s then Or.inl h else Or.inr (show s < L'₂ / 2 + 2 by linarith))
      (fun s hs => floerCut_eq_zero_of_le_one (by change L'₂ / 2 + 1 < s at hs; linarith))
      (fun s hs => (hag.2.2.1 s (by change s < L'₂ / 2 + 2 at hs; linarith)).1)
      (fun s hs => (hag.2.2.1 s (by change s < L'₂ / 2 + 2 at hs; linarith)).2)
      (fun y hy => by
        change gR.d₂₃.glued.stage.map.u ((y 0 : FloerTime), y 1) =
          D.m₃.stage.map.u (((y + !₂[0, L'₂]) 0 : FloerTime), (y + !₂[0, L'₂]) 1)
        have h0 : (y + !₂[0, L'₂]) 0 = y 0 := by simp
        have h1 : (y + !₂[0, L'₂]) 1 = y 1 + L'₂ := by simp
        rw [h0, h1]
        exact hag.2.2.2 _ _ (by change y 1 < L'₂ / 2 + 2 at hy; linarith))
      (fun y hy => by
        have hfun : (fun s => floerCut (-s + L'₂ / 2 + 2)) = fun s => floerCut (-s + (L'₂ / 2 + 2)) :=
          funext fun s => by congr 1; ring
        rw [hfun, deriv_floerCut_neg_add] at hy
        have hy' : deriv floerCut (-y 1 + (L'₂ / 2 + 2)) ≠ 0 := by intro h0; apply hy; simp [h0]
        have hlt : 1 < -y 1 + (L'₂ / 2 + 2) ∧ -y 1 + (L'₂ / 2 + 2) < 2 := by
          by_contra hnot
          push_neg at hnot
          rcases le_or_lt (-y 1 + (L'₂ / 2 + 2)) 1 with h1 | h1
          · exact hy' (deriv_floerCut_eq_zero_of_not_mem (Or.inl h1))
          · exact hy' (deriv_floerCut_eq_zero_of_not_mem (Or.inr (hnot h1)))
        have habs : |y 1| ≤ L'₂ - (D.R₀ : ℝ) - 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        exact ⟨(hneck.1 (y 1) habs).2, hneck.2 (y 0 : FloerTime) (y 1) habs⟩)
      hξ₃ (ops.cutW_neg_rep w₃ ξ₃ hξ₃) hη₃ hη_d3
    -- Combine representatives of `E_err η = D(cutW_pos w₂) + D(cutW_neg w₃) + L₃(e(a₂, a₃)) - η`
    have hsum_eq : E_err η = gR.d₂₃.glued.op (ops.cutW_pos w₂) +
        gR.d₂₃.glued.op (ops.cutW_neg w₃) +
        gR.S₂₃.L₃ (gR.S₂₃.e.toLinearMap
          (auxCast gR.hmatch₂₃.1.symm a₂, auxCast gR.hmatch₂₃.2.1.symm a₃)) + (-1 : ℝ) • η := by
      change (gR.S₂₃.L₃ (gR.S₂₃.e.toLinearMap
          (auxCast gR.hmatch₂₃.1.symm a₂, auxCast gR.hmatch₂₃.2.1.symm a₃)) +
        gR.d₂₃.glued.op (ops.cutW_pos w₂ + ops.cutW_neg w₃)) - η = _
      rw [map_add, neg_one_smul, ← sub_eq_add_neg]
      abel
    let η_d2' : PlaneCoord → (PlaneCoord →L[ℝ] T.E) := η_d2
    let η_d3' : PlaneCoord → (PlaneCoord →L[ℝ] T.E) := η_d3
    let α₃g' : PlaneCoord → (PlaneCoord →L[ℝ] T.E) := α₃g
    let θ' : PlaneCoord → (PlaneCoord →L[ℝ] T.E) := θ
    let η₂' : PlaneCoord → (PlaneCoord →L[ℝ] T.E) := η₂
    let η₃' : PlaneCoord → (PlaneCoord →L[ℝ] T.E) := η₃
    have hrel_sum : gR.d₂₃.glued.tgt.rel (E_err η) (η_d2' + η_d3' + α₃g' + (-1 : ℝ) • θ') := by
      rw [hsum_eq]
      exact gR.d₂₃.glued.tgt.isRealization.rel_add _ _ _ _
        (gR.d₂₃.glued.tgt.isRealization.rel_add _ _ _ _
          (gR.d₂₃.glued.tgt.isRealization.rel_add _ _ _ _ hη_d2 hη_d3) hα₃g)
        (gR.d₂₃.glued.tgt.isRealization.rel_smul (-1) η θ hθ)
    have hθE_ae := target_rep_ae' gR.d₂₃.glued hθE hrel_sum
    -- Right-inverse equations `η₂ + α₂ = S_pos η` and `η₃ + α₃ = S_neg η` a.e.
    have hq2_rel : D.m₂.tgt.rel (ops.S_pos η) (α₂ + η₂') := by
      have h := hQ₂ (ops.S_pos η)
      change D.C₂.L a₂ + D.m₂.op w₂ = ops.S_pos η at h
      rw [← h]
      exact D.m₂.tgt.isRealization.rel_add _ _ _ _ hα₂ hη₂
    have hq2_ae := target_rep_ae' D.m₂ hq2_rel (ops.S_pos_rep η θ hθ)
    have hq3_rel : D.m₃.tgt.rel (ops.S_neg η) (α₃ + η₃') := by
      have h := hQ₃ (ops.S_neg η)
      change D.C₃.L a₃ + D.m₃.op w₃ = ops.S_neg η at h
      rw [← h]
      exact D.m₃.tgt.isRealization.rel_add _ _ _ _ hα₃ hη₃
    have hq3_ae := target_rep_ae' D.m₃ hq3_rel (ops.S_neg_rep η θ hθ)
    have hq2_sh := Seminorm.ae_shift (!₂[0, -L'₂] : PlaneCoord) hq2_ae
    have hq3_sh := Seminorm.ae_shift (!₂[0, L'₂] : PlaneCoord) hq3_ae
    filter_upwards [hθE_ae, hcomm2, hcomm3, hα₃g_ae, hq2_sh, hq3_sh]
      with y hyE hc2 hc3 hαg hq2y hq3y
    have hsh_neg : -gR.d₂₃.shift = !₂[0, L'₂] := by
      rw [hsh23]; ext i; fin_cases i <;> simp
    have hα2_eq : floerCut (y 1) • α₂ (y + gR.d₂₃.shift) =
        floerCut (y 1 + L'₂ / 2 + 2) • α₂ (y + !₂[0, -L'₂]) := by
      rw [hsh23]
      by_cases hsupp : (D.R₀ : ℝ) ≤ |(y + !₂[0, -L'₂]) 1|
      · rw [hα₂_supp _ hsupp, smul_zero, smul_zero]
      · push_neg at hsupp
        have h1 : (y + !₂[0, -L'₂]) 1 = y 1 - L'₂ := by simp [sub_eq_add_neg]
        rw [h1] at hsupp
        have hy_big : L'₂ - (D.R₀ : ℝ) < y 1 := by linarith [(abs_lt.mp hsupp).1]
        rw [floerCut_eq_one_of_two_le (by linarith), floerCut_eq_one_of_two_le (by linarith)]
    have hα3_eq : floerCut (-y 1) • α₃ (y - gR.d₂₃.shift) =
        floerCut (-y 1 + L'₂ / 2 + 2) • α₃ (y + !₂[0, L'₂]) := by
      rw [sub_eq_add_neg, hsh_neg]
      by_cases hsupp : (D.R₀ : ℝ) ≤ |(y + !₂[0, L'₂]) 1|
      · rw [hα₃_supp _ hsupp, smul_zero, smul_zero]
      · push_neg at hsupp
        have h1 : (y + !₂[0, L'₂]) 1 = y 1 + L'₂ := by simp
        rw [h1] at hsupp
        have hy_small : y 1 < -(L'₂ - (D.R₀ : ℝ)) := by linarith [(abs_lt.mp hsupp).2]
        rw [floerCut_eq_one_of_two_le (by linarith), floerCut_eq_one_of_two_le (by linarith)]
    have harg2 : y + !₂[0, -L'₂] + !₂[0, L'₂] = y := by ext i; fin_cases i <;> simp
    have harg3 : y + !₂[0, L'₂] + !₂[0, -L'₂] = y := by ext i; fin_cases i <;> simp
    have hs2 : (y + !₂[0, -L'₂]) 1 + L'₂ = y 1 := by simp
    have hs3 : (y + !₂[0, L'₂]) 1 - L'₂ = y 1 := by simp
    rw [Pi.add_apply, harg2, hs2] at hq2y
    rw [Pi.add_apply, harg3, hs3] at hq3y
    have hp2 : floerCut (y 1 + L'₂ / 2 + 2) * floerStep (y 1) = floerStep (y 1) := by
      by_cases hle : y 1 ≤ -1
      · rw [floerStep_zero_of_le_neg_one hle, mul_zero]
      · rw [floerCut_eq_one_of_two_le (by linarith), one_mul]
    have hp3 : floerCut (-y 1 + L'₂ / 2 + 2) * (1 - floerStep (y 1)) = 1 - floerStep (y 1) := by
      by_cases hge : 1 ≤ y 1
      · rw [floerStep_one_of_one_le hge, sub_self, mul_zero]
      · rw [floerCut_eq_one_of_two_le (by linarith), one_mul]
    have hfun2 : (fun s => floerCut (s + L'₂ / 2 + 2)) = fun s => floerCut (s + (L'₂ / 2 + 2)) :=
      funext fun s => by congr 1; ring
    have hfun3 : (fun s => floerCut (-s + L'₂ / 2 + 2)) = fun s => floerCut (-s + (L'₂ / 2 + 2)) :=
      funext fun s => by congr 1; ring
    rw [hyE]
    change η_d2' y + η_d3' y + α₃g' y + (-1 : ℝ) • θ' y = _
    dsimp only [η_d2', η_d3', α₃g', θ']
    rw [hc2, hc3, hαg, hα2_eq, hα3_eq, hfun2, hfun3, deriv_floerCut_add, deriv_floerCut_neg_add]
    have hadd2 : y 1 + (L'₂ / 2 + 2) = y 1 + L'₂ / 2 + 2 := by ring
    have hadd3 : -y 1 + (L'₂ / 2 + 2) = -y 1 + L'₂ / 2 + 2 := by ring
    rw [hadd2, hadd3]
    have hcomb2 : floerCut (y 1 + L'₂ / 2 + 2) • α₂ (y + !₂[0, -L'₂]) +
        floerCut (y 1 + L'₂ / 2 + 2) • η₂' (y + !₂[0, -L'₂]) = floerStep (y 1) • θ' y := by
      rw [← smul_add, hq2y, smul_smul, hp2]
    have hcomb3 : floerCut (-y 1 + L'₂ / 2 + 2) • α₃ (y + !₂[0, L'₂]) +
        floerCut (-y 1 + L'₂ / 2 + 2) • η₃' (y + !₂[0, L'₂]) = (1 - floerStep (y 1)) • θ' y := by
      rw [← smul_add, hq3y, smul_smul, hp3]
    have hsum_θ : floerStep (y 1) • θ' y + (1 - floerStep (y 1)) • θ' y + (-1 : ℝ) • θ' y = 0 := by
      rw [← add_smul, ← add_smul]
      have h0 : floerStep (y 1) + (1 - floerStep (y 1)) + (-1 : ℝ) = 0 := by ring
      rw [h0, zero_smul]
    calc (floerCut (y 1 + L'₂ / 2 + 2) • η₂' (y + !₂[0, -L'₂]) +
          deriv floerCut (y 1 + L'₂ / 2 + 2) • projDs r D.m₂.stage.path.minus y (ξ₂ (y + !₂[0, -L'₂]))) +
        (floerCut (-y 1 + L'₂ / 2 + 2) • η₃' (y + !₂[0, L'₂]) +
          (-deriv floerCut (-y 1 + L'₂ / 2 + 2)) • projDs r D.m₂.stage.path.minus y (ξ₃ (y + !₂[0, L'₂]))) +
        (floerCut (y 1 + L'₂ / 2 + 2) • α₂ (y + !₂[0, -L'₂]) +
          floerCut (-y 1 + L'₂ / 2 + 2) • α₃ (y + !₂[0, L'₂])) + (-1 : ℝ) • θ' y
      _ = (floerCut (y 1 + L'₂ / 2 + 2) • α₂ (y + !₂[0, -L'₂]) +
            floerCut (y 1 + L'₂ / 2 + 2) • η₂' (y + !₂[0, -L'₂])) +
          (floerCut (-y 1 + L'₂ / 2 + 2) • α₃ (y + !₂[0, L'₂]) +
            floerCut (-y 1 + L'₂ / 2 + 2) • η₃' (y + !₂[0, L'₂])) + (-1 : ℝ) • θ' y +
          (deriv floerCut (y 1 + L'₂ / 2 + 2) • projDs r D.m₂.stage.path.minus y (ξ₂ (y + !₂[0, -L'₂])) +
            (-deriv floerCut (-y 1 + L'₂ / 2 + 2)) • projDs r D.m₂.stage.path.minus y (ξ₃ (y + !₂[0, L'₂]))) := by
          abel
      _ = deriv floerCut (y 1 + L'₂ / 2 + 2) • projDs r D.m₂.stage.path.minus y (ξ₂ (y + !₂[0, -L'₂])) +
          (-deriv floerCut (-y 1 + L'₂ / 2 + 2)) • projDs r D.m₂.stage.path.minus y (ξ₃ (y + !₂[0, L'₂])) := by
          rw [hcomb2, hcomb3, hsum_θ, zero_add]
  -- Build single-piece pregluing operators `preW_pos`, `preW_neg` for `defect`
  obtain ⟨preW_pos, hpreW_pos⟩ := mkCutShiftSource D.m₂ gR.d₂₃.glued floerCut (-L'₂) fun ξ hξ =>
    cutShift_mem_alongSet_right D.m₂ gR.d₂₃.glued D.m₂.src.choice gR.d₂₃.glued.src.choice
      (four_le_order D.m₂.stage.includeData.1) le_rfl floerCut contDiff_floerCut' 1 2 (-L'₂)
      (fun _ hs => floerCut_eq_zero_of_le_one hs) (fun _ hs => floerCut_eq_one_of_two_le hs)
      (fun t s hs => by have h := hag.2.1 t s (by linarith); rwa [sub_eq_add_neg] at h) hξ
  obtain ⟨preW_neg, hpreW_neg⟩ := mkCutShiftSource D.m₃ gR.d₂₃.glued
    (fun s => floerCut (-s)) L'₂ fun ξ hξ =>
    cutShift_mem_alongSet_left D.m₃ gR.d₂₃.glued D.m₃.src.choice gR.d₂₃.glued.src.choice
      (four_le_order D.m₃.stage.includeData.1) le_rfl
      (fun s => floerCut (-s)) (contDiff_floerCut'.comp contDiff_neg) (-1) (-2) L'₂
      (fun _ hs => floerCut_eq_zero_of_le_one (by linarith))
      (fun _ hs => floerCut_eq_one_of_two_le (by linarith))
      (fun t s hs => hag.2.2.2 t s (by linarith)) hξ
  have hpre_split : ∀ (w₂ : D.m₂.W) (w₃ : D.m₃.W),
      gR.d₂₃.preglue (w₂, w₃) = preW_pos w₂ + preW_neg w₃ := by
    intro w₂ w₃
    obtain ⟨ξ₂, hξ₂⟩ := D.m₂.src.isRealization.exists_rep w₂
    obtain ⟨ξ₃, hξ₃⟩ := D.m₃.src.isRealization.exists_rep w₃
    obtain ⟨ζ, hζ, hζ_ae⟩ := gR.d₂₃.preglue_rep w₂ w₃ ξ₂ ξ₃ hξ₂ hξ₃
    have hsum := gR.d₂₃.glued.src.isRealization.rel_add _ _ _ _
      (hpreW_pos w₂ ξ₂ hξ₂) (hpreW_neg w₃ ξ₃ hξ₃)
    let ξ₂' : PlaneCoord → T.E := ξ₂
    let ξ₃' : PlaneCoord → T.E := ξ₃
    have hae : AEEqOnPlane ζ
        ((fun y => floerCut (y 1) • ξ₂' (y + !₂[0, -L'₂])) +
          fun y => floerCut (-y 1) • ξ₃' (y + !₂[0, L'₂])) := by
      filter_upwards [hζ_ae] with y hy
      rw [hy, hsh23, sub_eq_add_neg]
      have hneg' : -(!₂[0, -L'₂] : PlaneCoord) = !₂[0, L'₂] := by ext i; fin_cases i <;> simp
      rw [hneg']; rfl
    exact gR.d₂₃.glued.src.rel_injective (sourceModel_rel_of_ae gR.d₂₃.glued.src hζ hae) hsum
  -- Helper: representative of `η₀ = stabilizedValue ... (rightIteratedStep1Preglue gR x)`
  have hdef_rep : ∀ (x : D.K) (ξ₂ ξ₃ : PlaneCoord → T.E)
      (θ₀ : PlaneCoord → (PlaneCoord →L[ℝ] T.E)),
      D.m₂.src.rel x.2.1.1.2 ξ₂ →
      D.m₃.src.rel x.2.2.1.2 ξ₃ →
      gR.d₂₃.glued.tgt.rel (stabilizedValue gR.d₂₃.glued.op gR.S₂₃.L₃
        (rightIteratedStep1Preglue gR x)) θ₀ →
      ∀ᵐ y : PlaneCoord,
        θ₀ y = deriv floerCut (y 1) • projDs r D.m₂.stage.path.minus y (ξ₂ (y + !₂[0, -L'₂])) +
          (-deriv floerCut (-y 1)) • projDs r D.m₂.stage.path.minus y (ξ₃ (y + !₂[0, L'₂])) := by
    intro x ξ₂ ξ₃ θ₀ hξ₂ hξ₃ hθ₀
    set a₂ := x.2.1.1.1
    set w₂ := x.2.1.1.2
    set a₃ := x.2.2.1.1
    set w₃ := x.2.2.1.2
    obtain ⟨η₂, hη₂⟩ := D.m₂.tgt.isRealization.exists_rep (D.m₂.op w₂)
    obtain ⟨η₃, hη₃⟩ := D.m₃.tgt.isRealization.exists_rep (D.m₃.op w₃)
    obtain ⟨α₂, hα₂, -⟩ := D.hSupp₂ a₂
    obtain ⟨α₃, hα₃, -⟩ := D.hSupp₃ a₃
    obtain ⟨η_p2, hη_p2⟩ := gR.d₂₃.glued.tgt.isRealization.exists_rep (gR.d₂₃.glued.op (preW_pos w₂))
    obtain ⟨η_p3, hη_p3⟩ := gR.d₂₃.glued.tgt.isRealization.exists_rep (gR.d₂₃.glued.op (preW_neg w₃))
    have hα₂' : D.m₂.tgt.rel (gR.S₂₃.L₁ (auxCast gR.hmatch₂₃.1.symm a₂)) α₂ := by
      rwa [hL1_cast a₂]
    have hα₃' : D.m₃.tgt.rel (gR.S₂₃.L₂ (auxCast gR.hmatch₂₃.2.1.symm a₃)) α₃ := by
      rwa [hL2_cast a₃]
    obtain ⟨α₃g, hα₃g, hα₃g_ae⟩ := gR.S₂₃.Λ_glued _ _ α₂ α₃ hα₂' hα₃'
    have hcomm2 := weakEquation_cutShift D.m₂ gR.d₂₃.glued r D.m₂.stage.path.minus
      floerCut contDiff_floerCut' (-L'₂) (Iio 1) (Ioi 0) isOpen_Iio isOpen_Ioi
      (fun s => if h : s < 1 then Or.inl h else Or.inr (show 0 < s by linarith))
      (fun s hs => floerCut_eq_zero_of_le_one (le_of_lt hs))
      (fun s hs => by have h := (hag.1 s (by change 0 < s at hs; linarith)).1; rwa [sub_eq_add_neg] at h)
      (fun s hs => by have h := (hag.1 s (by change 0 < s at hs; linarith)).2; rwa [sub_eq_add_neg] at h)
      (fun y hy => by
        change gR.d₂₃.glued.stage.map.u ((y 0 : FloerTime), y 1) =
          D.m₂.stage.map.u (((y + !₂[0, -L'₂]) 0 : FloerTime), (y + !₂[0, -L'₂]) 1)
        have h0 : (y + !₂[0, -L'₂]) 0 = y 0 := by simp
        have h1 : (y + !₂[0, -L'₂]) 1 = y 1 - L'₂ := by simp [sub_eq_add_neg]
        rw [h0, h1]
        exact hag.2.1 _ _ (by change 0 < y 1 at hy; linarith))
      (fun y hy => by
        have hlt : 1 < y 1 ∧ y 1 < 2 := by
          by_contra hnot; push_neg at hnot
          rcases le_or_lt (y 1) 1 with h1 | h1
          · exact hy (deriv_floerCut_eq_zero_of_not_mem (Or.inl h1))
          · exact hy (deriv_floerCut_eq_zero_of_not_mem (Or.inr (hnot h1)))
        have habs : |y 1| ≤ L'₂ - (D.R₀ : ℝ) - 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        exact ⟨(hneck.1 (y 1) habs).2, hneck.2 (y 0 : FloerTime) (y 1) habs⟩)
      hξ₂ (hpreW_pos w₂ ξ₂ hξ₂) hη₂ hη_p2
    have hcomm3 := weakEquation_cutShift D.m₃ gR.d₂₃.glued r D.m₂.stage.path.minus
      (fun s => floerCut (-s)) (contDiff_floerCut'.comp contDiff_neg)
      L'₂ (Ioi (-1)) (Iio 0) isOpen_Ioi isOpen_Iio
      (fun s => if h : -1 < s then Or.inl h else Or.inr (show s < 0 by linarith))
      (fun s hs => floerCut_eq_zero_of_le_one (by change -1 < s at hs; linarith))
      (fun s hs => (hag.2.2.1 s (by change s < 0 at hs; linarith)).1)
      (fun s hs => (hag.2.2.1 s (by change s < 0 at hs; linarith)).2)
      (fun y hy => by
        change gR.d₂₃.glued.stage.map.u ((y 0 : FloerTime), y 1) =
          D.m₃.stage.map.u (((y + !₂[0, L'₂]) 0 : FloerTime), (y + !₂[0, L'₂]) 1)
        have h0 : (y + !₂[0, L'₂]) 0 = y 0 := by simp
        have h1 : (y + !₂[0, L'₂]) 1 = y 1 + L'₂ := by simp
        rw [h0, h1]
        exact hag.2.2.2 _ _ (by change y 1 < 0 at hy; linarith))
      (fun y hy => by
        rw [deriv_floerCut_neg] at hy
        have hy' : deriv floerCut (-y 1) ≠ 0 := by intro h0; apply hy; simp [h0]
        have hlt : 1 < -y 1 ∧ -y 1 < 2 := by
          by_contra hnot; push_neg at hnot
          rcases le_or_lt (-y 1) 1 with h1 | h1
          · exact hy' (deriv_floerCut_eq_zero_of_not_mem (Or.inl h1))
          · exact hy' (deriv_floerCut_eq_zero_of_not_mem (Or.inr (hnot h1)))
        have habs : |y 1| ≤ L'₂ - (D.R₀ : ℝ) - 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        exact ⟨(hneck.1 (y 1) habs).2, hneck.2 (y 0 : FloerTime) (y 1) habs⟩)
      hξ₃ (hpreW_neg w₃ ξ₃ hξ₃) hη₃ hη_p3
    have hval_eq : stabilizedValue gR.d₂₃.glued.op gR.S₂₃.L₃ (rightIteratedStep1Preglue gR x) =
        gR.d₂₃.glued.op (preW_pos w₂) + gR.d₂₃.glued.op (preW_neg w₃) +
          gR.S₂₃.L₃ (gR.S₂₃.e.toLinearMap
            (auxCast gR.hmatch₂₃.1.symm a₂, auxCast gR.hmatch₂₃.2.1.symm a₃)) := by
      change gR.S₂₃.L₃ (gR.S₂₃.e.toLinearMap (auxCast gR.hmatch₂₃.1.symm a₂, auxCast gR.hmatch₂₃.2.1.symm a₃)) +
        gR.d₂₃.glued.op (gR.d₂₃.preglue (w₂, w₃)) = _
      rw [hpre_split w₂ w₃, map_add]
      abel
    let η_p2' : PlaneCoord → (PlaneCoord →L[ℝ] T.E) := η_p2
    let η_p3' : PlaneCoord → (PlaneCoord →L[ℝ] T.E) := η_p3
    let α₃g' : PlaneCoord → (PlaneCoord →L[ℝ] T.E) := α₃g
    let η₂' : PlaneCoord → (PlaneCoord →L[ℝ] T.E) := η₂
    let η₃' : PlaneCoord → (PlaneCoord →L[ℝ] T.E) := η₃
    have hrel_sum : gR.d₂₃.glued.tgt.rel
        (stabilizedValue gR.d₂₃.glued.op gR.S₂₃.L₃ (rightIteratedStep1Preglue gR x))
        (η_p2' + η_p3' + α₃g') := by
      rw [hval_eq]
      exact gR.d₂₃.glued.tgt.isRealization.rel_add _ _ _ _
        (gR.d₂₃.glued.tgt.isRealization.rel_add _ _ _ _ hη_p2 hη_p3) hα₃g
    have hθ₀_ae := target_rep_ae' gR.d₂₃.glued hθ₀ hrel_sum
    -- Kernel equations `α₂ + η₂ = 0` and `α₃ + η₃ = 0` a.e.
    have hk2_rel : D.m₂.tgt.rel 0 (α₂ + η₂') := by
      have hk : D.C₂.L a₂ + D.m₂.op w₂ = 0 := x.2.1.2
      rw [← hk]
      exact D.m₂.tgt.isRealization.rel_add _ _ _ _ hα₂ hη₂
    have h0_m2 : D.m₂.tgt.rel 0 0 := by
      obtain ⟨ζ, hζ⟩ := D.m₂.tgt.isRealization.exists_rep 0
      simpa only [zero_smul] using D.m₂.tgt.isRealization.rel_smul 0 0 ζ hζ
    have hk2_ae := Seminorm.ae_shift (!₂[0, -L'₂] : PlaneCoord) (target_rep_ae' D.m₂ hk2_rel h0_m2)
    have hk3_rel : D.m₃.tgt.rel 0 (α₃ + η₃') := by
      have hk : D.C₃.L a₃ + D.m₃.op w₃ = 0 := x.2.2.2
      rw [← hk]
      exact D.m₃.tgt.isRealization.rel_add _ _ _ _ hα₃ hη₃
    have h0_m3 : D.m₃.tgt.rel 0 0 := by
      obtain ⟨ζ, hζ⟩ := D.m₃.tgt.isRealization.exists_rep 0
      simpa only [zero_smul] using D.m₃.tgt.isRealization.rel_smul 0 0 ζ hζ
    have hk3_ae := Seminorm.ae_shift (!₂[0, L'₂] : PlaneCoord) (target_rep_ae' D.m₃ hk3_rel h0_m3)
    filter_upwards [hθ₀_ae, hcomm2, hcomm3, hα₃g_ae, hk2_ae, hk3_ae]
      with y hy0 hc2 hc3 hαg hk2y hk3y
    rw [hy0]
    change η_p2' y + η_p3' y + α₃g' y = _
    dsimp only [η_p2', η_p3', α₃g']
    rw [hc2, hc3, hαg, hsh23, sub_eq_add_neg, deriv_floerCut_neg]
    have hneg' : -(!₂[0, -L'₂] : PlaneCoord) = !₂[0, L'₂] := by ext i; fin_cases i <;> simp
    rw [hneg']
    have h2z : floerCut (y 1) • α₂ (y + !₂[0, -L'₂]) + floerCut (y 1) • η₂' (y + !₂[0, -L'₂]) = 0 := by
      rw [← smul_add]; change floerCut (y 1) • ((α₂ + η₂') (y + !₂[0, -L'₂])) = 0
      rw [hk2y]; simp
    have h3z : floerCut (-y 1) • α₃ (y + !₂[0, L'₂]) + floerCut (-y 1) • η₃' (y + !₂[0, L'₂]) = 0 := by
      rw [← smul_add]; change floerCut (-y 1) • ((α₃ + η₃') (y + !₂[0, L'₂])) = 0
      rw [hk3y]; simp
    calc (floerCut (y 1) • η₂' (y + !₂[0, -L'₂]) +
          deriv floerCut (y 1) • projDs r D.m₂.stage.path.minus y (ξ₂ (y + !₂[0, -L'₂]))) +
        (floerCut (-y 1) • η₃' (y + !₂[0, L'₂]) +
          (-deriv floerCut (-y 1)) • projDs r D.m₂.stage.path.minus y (ξ₃ (y + !₂[0, L'₂]))) +
        (floerCut (y 1) • α₂ (y + !₂[0, -L'₂]) + floerCut (-y 1) • α₃ (y + !₂[0, L'₂]))
      _ = (floerCut (y 1) • α₂ (y + !₂[0, -L'₂]) + floerCut (y 1) • η₂' (y + !₂[0, -L'₂])) +
          (floerCut (-y 1) • α₃ (y + !₂[0, L'₂]) + floerCut (-y 1) • η₃' (y + !₂[0, L'₂])) +
          (deriv floerCut (y 1) • projDs r D.m₂.stage.path.minus y (ξ₂ (y + !₂[0, -L'₂])) +
            (-deriv floerCut (-y 1)) • projDs r D.m₂.stage.path.minus y (ξ₃ (y + !₂[0, L'₂]))) := by abel
      _ = deriv floerCut (y 1) • projDs r D.m₂.stage.path.minus y (ξ₂ (y + !₂[0, -L'₂])) +
          (-deriv floerCut (-y 1)) • projDs r D.m₂.stage.path.minus y (ξ₃ (y + !₂[0, L'₂])) := by
          rw [h2z, h3z, zero_add, zero_add]
  -- Helper: `projDs r Jq (y + !₂[0, c]) v = projDs r Jq y v` (independent of `y 1`)
  have hproj_shift : ∀ (c0 : ℝ) (y : PlaneCoord) (u : T.E),
      projDs r D.m₂.stage.path.minus (y + !₂[0, c0]) u =
        projDs r D.m₂.stage.path.minus y u := by
    intro c0 y u
    ext w
    rw [projDs_apply, projDs_apply]
    have h0 : (y + !₂[0, c0]) 0 = y 0 := by simp
    rw [h0]
  -- Assemble `D23ApproxInvData`
  refine ⟨⟨Q_approx, E_err, fun η => rfl, fun η => rfl, fun η => rfl, ?_, ?_, ?_, ?_⟩⟩
  · -- `hS_pos_E`
    intro η ξ₃ θ_pos hξ₃ hθ_pos
    obtain ⟨ξ₂, hξ₂⟩ := D.m₂.src.isRealization.exists_rep (Q₂ (ops.S_pos η)).2
    obtain ⟨θE, hθE⟩ := gR.d₂₃.glued.tgt.isRealization.exists_rep (E_err η)
    have h1 := target_rep_ae' D.m₂ hθ_pos (ops.S_pos_rep (E_err η) θE hθE)
    have h2 := Seminorm.ae_shift (!₂[0, L'₂] : PlaneCoord) (hE_rep η ξ₂ ξ₃ θE hξ₂ hξ₃ hθE)
    filter_upwards [h1, h2] with y hy1 hy2
    rw [hy1, hy2]
    have h1y : (y + !₂[0, L'₂]) 1 = y 1 + L'₂ := by simp
    have harg3 : y + !₂[0, L'₂] + !₂[0, L'₂] = y + !₂[0, 2 * L'₂] := by
      ext i; fin_cases i <;> simp; ring
    rw [h1y, harg3, hproj_shift, hproj_shift, smul_add, smul_smul, smul_smul]
    have hkill : floerStep (y 1 + L'₂) * deriv floerCut (y 1 + L'₂ + L'₂ / 2 + 2) = 0 := by
      by_cases hle : y 1 + L'₂ ≤ -1
      · rw [floerStep_zero_of_le_neg_one hle, zero_mul]
      · rw [deriv_floerCut_eq_zero_of_not_mem (Or.inr (by linarith)), mul_zero]
    have hkeep : floerStep (y 1 + L'₂) * (-deriv floerCut (-(y 1 + L'₂) + L'₂ / 2 + 2)) =
        -deriv floerCut (-y 1 - L'₂ / 2 + 2) := by
      have heq : -(y 1 + L'₂) + L'₂ / 2 + 2 = -y 1 - L'₂ / 2 + 2 := by ring
      rw [heq]
      by_cases hge : 1 ≤ y 1 + L'₂
      · rw [floerStep_one_of_one_le hge, one_mul]
      · rw [deriv_floerCut_eq_zero_of_not_mem (Or.inr (by linarith)), neg_zero, mul_zero]
    rw [hkill, zero_smul, zero_add, hkeep]
  · -- `hS_neg_E`
    intro η ξ₂ θ_neg hξ₂ hθ_neg
    obtain ⟨ξ₃, hξ₃⟩ := D.m₃.src.isRealization.exists_rep (Q₃ (ops.S_neg η)).2
    obtain ⟨θE, hθE⟩ := gR.d₂₃.glued.tgt.isRealization.exists_rep (E_err η)
    have h1 := target_rep_ae' D.m₃ hθ_neg (ops.S_neg_rep (E_err η) θE hθE)
    have h2 := Seminorm.ae_shift (!₂[0, -L'₂] : PlaneCoord) (hE_rep η ξ₂ ξ₃ θE hξ₂ hξ₃ hθE)
    filter_upwards [h1, h2] with y hy1 hy2
    rw [hy1, hy2]
    have h1y : (y + !₂[0, -L'₂]) 1 = y 1 - L'₂ := by simp [sub_eq_add_neg]
    have harg2 : y + !₂[0, -L'₂] + !₂[0, -L'₂] = y + !₂[0, -2 * L'₂] := by
      ext i; fin_cases i <;> simp; ring
    rw [h1y, harg2, hproj_shift, hproj_shift, smul_add, smul_smul, smul_smul]
    have hkill : (1 - floerStep (y 1 - L'₂)) * (-deriv floerCut (-(y 1 - L'₂) + L'₂ / 2 + 2)) = 0 := by
      by_cases hge : 1 ≤ y 1 - L'₂
      · rw [floerStep_one_of_one_le hge, sub_self, zero_mul]
      · rw [deriv_floerCut_eq_zero_of_not_mem (Or.inr (by linarith)), neg_zero, mul_zero]
    have hkeep : (1 - floerStep (y 1 - L'₂)) * deriv floerCut (y 1 - L'₂ + L'₂ / 2 + 2) =
        deriv floerCut (y 1 - L'₂ / 2 + 2) := by
      have heq : y 1 - L'₂ + L'₂ / 2 + 2 = y 1 - L'₂ / 2 + 2 := by ring
      rw [heq]
      by_cases hle : y 1 - L'₂ ≤ -1
      · rw [floerStep_zero_of_le_neg_one hle, sub_zero, one_mul]
      · rw [deriv_floerCut_eq_zero_of_not_mem (Or.inr (by linarith)), mul_zero]
    rw [hkill, zero_smul, add_zero, hkeep]
  · -- `hS_pos_def`
    intro x ξ₂ θ_pos hξ₂ hθ_pos
    obtain ⟨ξ₃, hξ₃⟩ := D.m₃.src.isRealization.exists_rep x.2.2.1.2
    obtain ⟨θ₀, hθ₀⟩ := gR.d₂₃.glued.tgt.isRealization.exists_rep
      (stabilizedValue gR.d₂₃.glued.op gR.S₂₃.L₃ (rightIteratedStep1Preglue gR x))
    have h1 := target_rep_ae' D.m₂ hθ_pos (ops.S_pos_rep _ θ₀ hθ₀)
    have h2 := Seminorm.ae_shift (!₂[0, L'₂] : PlaneCoord) (hdef_rep x ξ₂ ξ₃ θ₀ hξ₂ hξ₃ hθ₀)
    filter_upwards [h1, h2] with y hy1 hy2
    rw [hy1, hy2]
    have h1y : (y + !₂[0, L'₂]) 1 = y 1 + L'₂ := by simp
    have harg2 : y + !₂[0, L'₂] + !₂[0, -L'₂] = y := by ext i; fin_cases i <;> simp
    rw [h1y, harg2, hproj_shift, hproj_shift, smul_add, smul_smul, smul_smul]
    have hkill : floerStep (y 1 + L'₂) * (-deriv floerCut (-(y 1 + L'₂))) = 0 := by
      by_cases hle : y 1 + L'₂ ≤ -1
      · rw [floerStep_zero_of_le_neg_one hle, zero_mul]
      · rw [deriv_floerCut_eq_zero_of_not_mem (Or.inl (by linarith)), neg_zero, mul_zero]
    have hkeep : floerStep (y 1 + L'₂) * deriv floerCut (y 1 + L'₂) = deriv floerCut (y 1 + L'₂) := by
      by_cases hge : 1 ≤ y 1 + L'₂
      · rw [floerStep_one_of_one_le hge, one_mul]
      · rw [deriv_floerCut_eq_zero_of_not_mem (Or.inl (by linarith)), mul_zero]
    rw [hkill, zero_smul, add_zero, hkeep]
  · -- `hS_neg_def`
    intro x ξ₃ θ_neg hξ₃ hθ_neg
    obtain ⟨ξ₂, hξ₂⟩ := D.m₂.src.isRealization.exists_rep x.2.1.1.2
    obtain ⟨θ₀, hθ₀⟩ := gR.d₂₃.glued.tgt.isRealization.exists_rep
      (stabilizedValue gR.d₂₃.glued.op gR.S₂₃.L₃ (rightIteratedStep1Preglue gR x))
    have h1 := target_rep_ae' D.m₃ hθ_neg (ops.S_neg_rep _ θ₀ hθ₀)
    have h2 := Seminorm.ae_shift (!₂[0, -L'₂] : PlaneCoord) (hdef_rep x ξ₂ ξ₃ θ₀ hξ₂ hξ₃ hθ₀)
    filter_upwards [h1, h2] with y hy1 hy2
    rw [hy1, hy2]
    have h1y : (y + !₂[0, -L'₂]) 1 = y 1 - L'₂ := by simp [sub_eq_add_neg]
    have harg3 : y + !₂[0, -L'₂] + !₂[0, L'₂] = y := by ext i; fin_cases i <;> simp
    rw [h1y, harg3, hproj_shift, hproj_shift, smul_add, smul_smul, smul_smul]
    have hkill : (1 - floerStep (y 1 - L'₂)) * deriv floerCut (y 1 - L'₂) = 0 := by
      by_cases hge : 1 ≤ y 1 - L'₂
      · rw [floerStep_one_of_one_le hge, sub_self, zero_mul]
      · rw [deriv_floerCut_eq_zero_of_not_mem (Or.inl (by linarith)), mul_zero]
    have hkeep : (1 - floerStep (y 1 - L'₂)) * (-deriv floerCut (-(y 1 - L'₂))) =
        -deriv floerCut (-y 1 + L'₂) := by
      have heq : -(y 1 - L'₂) = -y 1 + L'₂ := by ring
      rw [heq]
      by_cases hle : y 1 - L'₂ ≤ -1
      · rw [floerStep_zero_of_le_neg_one hle, sub_zero, one_mul]
      · rw [deriv_floerCut_eq_zero_of_not_mem (Or.inl (by linarith)), neg_zero, mul_zero]
    rw [hkill, zero_smul, zero_add, hkeep]

end Section5

/-! ### Section 6: Weighted Tail Estimates, Neumann Series, and Step-1 Projection Error -/

section PureTail6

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

private lemma chartWeakDerivWord_congr_left {U : Set PlaneCoord} :
    ∀ (w : List PlaneCoord) {f f' g : PlaneCoord → ℝ},
      f =ᵐ[volume.restrict U] f' → chartWeakDerivWord U w f g → chartWeakDerivWord U w f' g
  | [], _, _, _, hff', h => hff'.symm.trans h
  | _ :: w, _, _, _, hff', ⟨k, hk, hd⟩ => ⟨k, chartWeakDerivWord_congr_left w hff' hk, hd⟩

private lemma chartWeakDeriv_smul' {U : Set PlaneCoord} {v : PlaneCoord} (c : ℝ)
    {f g : PlaneCoord → ℝ} (h : chartWeakDeriv U v f g) :
    chartWeakDeriv U v (fun y => c * f y) (fun y => c * g y) := by
  have hcm : ∀ {a : PlaneCoord → ℝ}, LocallyIntegrableOn a U volume →
      LocallyIntegrableOn (fun y => c * a y) U volume := fun ha x hx =>
    let ⟨s, hs, hint⟩ := ha x hx
    ⟨s, hs, hint.const_mul c⟩
  refine ⟨hcm h.1, hcm h.2.1, fun φ hφ => ?_⟩
  have e1 : (∫ y in U, (c * f y) * fderiv ℝ φ y v) = c * ∫ y in U, f y * fderiv ℝ φ y v := by
    simp_rw [mul_assoc]; exact integral_mul_left c _
  have e2 : (∫ y in U, (c * g y) * φ y) = c * ∫ y in U, g y * φ y := by
    simp_rw [mul_assoc]; exact integral_mul_left c _
  rw [e1, e2, h.2.2 φ hφ, mul_neg]

private lemma chartWeakDeriv_add' {U : Set PlaneCoord} {v : PlaneCoord}
    {f₁ f₂ g₁ g₂ : PlaneCoord → ℝ}
    (h₁ : chartWeakDeriv U v f₁ g₁) (h₂ : chartWeakDeriv U v f₂ g₂) :
    chartWeakDeriv U v (fun y => f₁ y + f₂ y) (fun y => g₁ y + g₂ y) := by
  refine ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, fun φ hφ => ?_⟩
  have hts_c : IsCompact (tsupport φ) := hφ.2.1
  have hts_sub : tsupport φ ⊆ U := hφ.2.2
  have hφ_c : Continuous φ := (hφ.1 0).continuous
  have hdφ_c : Continuous (fun y => fderiv ℝ φ y v) :=
    ((hφ.1 1).continuous_fderiv le_rfl).clm_apply continuous_const
  have int_mul_supp : ∀ {a b : PlaneCoord → ℝ}, LocallyIntegrableOn a U volume →
      Continuous b → (∀ y, y ∉ tsupport φ → b y = 0) →
      IntegrableOn (fun y => a y * b y) U volume := by
    intro a b ha hb h0
    have hint_ts : IntegrableOn (fun y => a y * b y) (tsupport φ) volume :=
      (ha.integrableOn_compact_subset hts_sub hts_c).mul_continuousOn hb.continuousOn hts_c
    have hint_c : IntegrableOn (fun y => a y * b y) (tsupport φ)ᶜ volume :=
      (integrableOn_zero (μ := volume)).congr_fun
        (fun y hy => by simp [h0 y hy]) (isClosed_tsupport φ).isOpen_compl.measurableSet
    exact (hint_ts.union hint_c).mono_set fun y _ => by
      by_cases hy : y ∈ tsupport φ
      · exact Or.inl hy
      · exact Or.inr hy
  have h0φ : ∀ y, y ∉ tsupport φ → φ y = 0 := fun y hy => image_eq_zero_of_nmem_tsupport hy
  have h0dφ : ∀ y, y ∉ tsupport φ → fderiv ℝ φ y v = 0 := fun y hy => by
    have hev : φ =ᶠ[𝓝 y] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (isClosed_tsupport φ |>.isOpen_compl.mem_nhds hy) fun z hz =>
        image_eq_zero_of_nmem_tsupport hz
    rw [hev.fderiv_eq, fderiv_const]; rfl
  have hi1 := int_mul_supp h₁.1 hdφ_c h0dφ
  have hi2 := int_mul_supp h₂.1 hdφ_c h0dφ
  have hj1 := int_mul_supp h₁.2.1 hφ_c h0φ
  have hj2 := int_mul_supp h₂.2.1 hφ_c h0φ
  have e1 : (∫ y in U, (f₁ y + f₂ y) * fderiv ℝ φ y v) =
      (∫ y in U, f₁ y * fderiv ℝ φ y v) + ∫ y in U, f₂ y * fderiv ℝ φ y v := by
    simp_rw [add_mul]; exact integral_add hi1 hi2
  have e2 : (∫ y in U, (g₁ y + g₂ y) * φ y) =
      (∫ y in U, g₁ y * φ y) + ∫ y in U, g₂ y * φ y := by
    simp_rw [add_mul]; exact integral_add hj1 hj2
  rw [e1, e2, h₁.2.2 φ hφ, h₂.2.2 φ hφ, neg_add]

private lemma chartWeakDeriv_finset_sum {U : Set PlaneCoord} {v : PlaneCoord}
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → PlaneCoord → ℝ)
    (h : ∀ i ∈ s, chartWeakDeriv U v (f i) (g i)) :
    chartWeakDeriv U v (fun y => ∑ i ∈ s, f i y) (fun y => ∑ i ∈ s, g i y) := by
  induction s using Finset.induction with
  | empty =>
    simpa only [Finset.sum_empty] using weakDeriv_zero' U v
  | @insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    simpa only [Finset.sum_insert ha] using chartWeakDeriv_add' h1 h2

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

private lemma floerTailJetPow_eq_ofReal_sq {n k : ℕ} {δ N : ℝ} {f : PlaneCoord → Fin n → ℝ}
    {G : Fin n → ℕ × ℕ → PlaneCoord → ℝ} (hG : FloerTailJet k N f G)
    (hfin : floerTailJetPow k δ N G < ⊤) :
    floerTailJetPow k δ N G = ENNReal.ofReal ((floerTailNorm k δ N f) ^ 2) := by
  rw [floerTailNorm_eq_jet hG]
  have hne : floerTailJetPow k δ N G ≠ ⊤ := hfin.ne
  have hsq : (((floerTailJetPow k δ N G) ^ (1 / 2 : ℝ)).toReal) ^ 2 =
      (floerTailJetPow k δ N G).toReal := by
    rw [← ENNReal.toReal_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [hsq, ENNReal.ofReal_toReal hne]

private lemma floerTailNorm_nonneg {n k : ℕ} {δ N : ℝ} {f : PlaneCoord → Fin n → ℝ} :
    0 ≤ floerTailNorm k δ N f :=
  ENNReal.toReal_nonneg

private lemma floerTailNorm_zero' {n : ℕ} (k : ℕ) (δ N : ℝ) :
    floerTailNorm k δ N (fun _ => (0 : Fin n → ℝ)) = 0 := by
  have hG : FloerTailJet k N (fun _ => (0 : Fin n → ℝ)) (fun _ _ _ => 0) := by
    intro i ab _
    have hw : ∀ w : List PlaneCoord,
        chartWeakDerivWord (endStrip N) w (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ)) := by
      intro w
      induction w with
      | nil => exact EventuallyEq.rfl
      | cons v w ih => exact ⟨fun _ => 0, ih, weakDeriv_zero' _ v⟩
    exact ⟨hw _, fun _ => rfl, aestronglyMeasurable_const⟩
  rw [floerTailNorm_eq_jet hG]
  have hpow : floerTailJetPow (n := n) k δ N (fun _ _ _ => (0 : ℝ)) = 0 := by
    simp [floerTailJetPow]
  rw [hpow]
  simp

private lemma floerTailNorm_congr_ae {n k : ℕ} {δ N : ℝ} {f g : PlaneCoord → Fin n → ℝ}
    (hfg : f =ᵐ[volume.restrict (endStrip N)] g) :
    (IsFloerTail k δ N f ↔ IsFloerTail k δ N g) ∧
      floerTailNorm k δ N f = floerTailNorm k δ N g := by
  have hjet : ∀ G, FloerTailJet k N f G ↔ FloerTailJet k N g G := fun G => by
    constructor <;> intro h i ab hab
    · exact ⟨chartWeakDerivWord_congr_left _ (hfg.mono fun y hy => congrFun hy i) (h i ab hab).1,
        (h i ab hab).2.1, (h i ab hab).2.2⟩
    · exact ⟨chartWeakDerivWord_congr_left _ (hfg.symm.mono fun y hy => congrFun hy i) (h i ab hab).1,
        (h i ab hab).2.1, (h i ab hab).2.2⟩
  refine ⟨⟨fun ⟨G, hG, hfin⟩ => ⟨G, (hjet G).1 hG, hfin⟩,
           fun ⟨G, hG, hfin⟩ => ⟨G, (hjet G).2 hG, hfin⟩⟩, ?_⟩
  unfold floerTailNorm
  congr 1; congr 1
  refine iInf_congr fun G => ?_
  exact iInf_congr_Prop (hjet G) fun _ => rfl

private lemma floerTailNorm_mono_cut {n k : ℕ} {δ N₁ N₂ : ℝ} (hN : N₁ ≤ N₂)
    {f : PlaneCoord → Fin n → ℝ} (hf : IsFloerTail k δ N₁ f) :
    IsFloerTail k δ N₂ f ∧ floerTailNorm k δ N₂ f ≤ floerTailNorm k δ N₁ f := by
  obtain ⟨G, hG, hfin⟩ := hf
  have hsubS : endStrip N₂ ⊆ endStrip N₁ := fun y hy => lt_of_le_of_lt hN hy
  have hsubP : endPeriod N₂ ⊆ endPeriod N₁ := fun y hy => ⟨hy.1, hy.2.1, hN.trans hy.2.2⟩
  have hG2 : FloerTailJet k N₂ f G := fun i ab hab =>
    ⟨ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap.word_restrict
        (isOpen_endStrip' N₂) (isOpen_endStrip' N₁) hsubS _ _ _ (hG i ab hab).1,
      (hG i ab hab).2.1,
      (hG i ab hab).2.2.mono_measure (Measure.restrict_mono hsubS le_rfl)⟩
  have hle : floerTailJetPow k δ N₂ G ≤ floerTailJetPow k δ N₁ G :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun ab _ => lintegral_mono_set hsubP
  refine ⟨⟨G, hG2, lt_of_le_of_lt hle hfin⟩, ?_⟩
  rw [floerTailNorm_eq_jet hG2, floerTailNorm_eq_jet hG]
  exact ENNReal.toReal_mono
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hfin.ne).ne
    (ENNReal.rpow_le_rpow hle (by norm_num))

private lemma floerTailNorm_mono_order {n k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {δ N : ℝ}
    {f : PlaneCoord → Fin n → ℝ} (hf : IsFloerTail k₂ δ N f) :
    IsFloerTail k₁ δ N f ∧ floerTailNorm k₁ δ N f ≤ floerTailNorm k₂ δ N f := by
  obtain ⟨G, hG, hfin⟩ := hf
  have hsub : chartMultiIndices k₁ ⊆ chartMultiIndices k₂ := by
    intro ab hab
    simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab ⊢
    omega
  have hG1 : FloerTailJet k₁ N f G := fun i ab hab => hG i ab (hsub hab)
  have hle : floerTailJetPow k₁ δ N G ≤ floerTailJetPow k₂ δ N G :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset hsub
  refine ⟨⟨G, hG1, lt_of_le_of_lt hle hfin⟩, ?_⟩
  rw [floerTailNorm_eq_jet hG1, floerTailNorm_eq_jet hG]
  exact ENNReal.toReal_mono
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hfin.ne).ne
    (ENNReal.rpow_le_rpow hle (by norm_num))

private lemma floerTailNorm_shift {n k : ℕ} {δ N c : ℝ} {f : PlaneCoord → Fin n → ℝ}
    (hf : IsFloerTail k δ (N + c) f) :
    IsFloerTail k δ N (fun y => f (y + !₂[0, c])) ∧
      floerTailNorm k δ N (fun y => f (y + !₂[0, c])) =
        Real.exp (-δ * c) * floerTailNorm k δ (N + c) f := by
  obtain ⟨G, hG, hfin⟩ := hf
  set v : PlaneCoord := !₂[0, c]
  have himgS : (fun y : PlaneCoord => y + v) '' endStrip N = endStrip (N + c) := by
    ext z; constructor
    · rintro ⟨y, hy, rfl⟩
      show N + c < (y + v) 1
      have h1 : (y + v) 1 = y 1 + c := by simp [v]
      rw [h1]; linarith [show N < y 1 from hy]
    · intro hz
      refine ⟨z - v, ?_, sub_add_cancel z v⟩
      show N < (z - v) 1
      have h1 : (z - v) 1 = z 1 - c := by simp [v]
      rw [h1]; linarith [show N + c < z 1 from hz]
  have himgP : (fun y : PlaneCoord => y + v) '' endPeriod N = endPeriod (N + c) := by
    ext z; constructor
    · rintro ⟨y, hy, rfl⟩
      have h0 : (y + v) 0 = y 0 := by simp [v]
      have h1 : (y + v) 1 = y 1 + c := by simp [v]
      exact ⟨by dsimp only; rw [h0]; exact hy.1,
             by dsimp only; rw [h0]; exact hy.2.1,
             by dsimp only; rw [h1]; linarith [hy.2.2]⟩
    · intro hz
      refine ⟨z - v, ?_, sub_add_cancel z v⟩
      have h0 : (z - v) 0 = z 0 := by simp [v]
      have h1 : (z - v) 1 = z 1 - c := by simp [v]
      exact ⟨by rw [h0]; exact hz.1, by rw [h0]; exact hz.2.1, by rw [h1]; linarith [hz.2.2]⟩
  have hmp : MeasurePreserving (fun y : PlaneCoord => y + v) volume volume :=
    measurePreserving_add_right volume v
  have hme : MeasurableEmbedding (fun y : PlaneCoord => y + v) :=
    (Homeomorph.addRight v).measurableEmbedding
  have hresS : MeasurePreserving (fun y : PlaneCoord => y + v)
      (volume.restrict (endStrip N)) (volume.restrict (endStrip (N + c))) := by
    have h1 := hmp.restrict_preimage_emb hme (endStrip (N + c))
    have hpre : (fun y : PlaneCoord => y + v) ⁻¹' endStrip (N + c) = endStrip N := by
      rw [← himgS]; exact Set.preimage_image_eq _ (add_left_injective v)
    rwa [hpre] at h1
  have hresP : MeasurePreserving (fun y : PlaneCoord => y + v)
      (volume.restrict (endPeriod N)) (volume.restrict (endPeriod (N + c))) := by
    have h1 := hmp.restrict_preimage_emb hme (endPeriod (N + c))
    have hpre : (fun y : PlaneCoord => y + v) ⁻¹' endPeriod (N + c) = endPeriod N := by
      rw [← himgP]; exact Set.preimage_image_eq _ (add_left_injective v)
    rwa [hpre] at h1
  let G' : Fin n → ℕ × ℕ → PlaneCoord → ℝ := fun i ab y => G i ab (y + v)
  have hG' : FloerTailJet k N (fun y => f (y + v)) G' := by
    intro i ab hab
    refine ⟨?_, ?_, ?_⟩
    · exact chartWeakDerivWord_comp_add_right (U := endStrip N) (v := v) (chartDirectionWord ab)
        (by rw [himgS]; exact (hG i ab hab).1)
    · intro y
      have hcomm : y + planeDir 0 + v = (y + v) + planeDir 0 := by abel
      dsimp only [G']; rw [hcomm]; exact (hG i ab hab).2.1 (y + v)
    · exact (hG i ab hab).2.2.comp_measurePreserving hresS
  have hpow : floerTailJetPow k δ N G' =
      ENNReal.ofReal (Real.exp (-2 * δ * c)) * floerTailJetPow k δ (N + c) G := by
    unfold floerTailJetPow
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ab _ => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hchg := hresP.lintegral_comp_emb hme
      (fun z => ENNReal.ofReal (Real.exp (-2 * δ * c)) *
        ENNReal.ofReal ((G i ab z) ^ 2 * Real.exp (2 * δ * z 1)))
    rw [← hchg]
    refine lintegral_congr fun y => ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    have h1 : (y + v) 1 = y 1 + c := by simp [v]
    dsimp only [G']
    rw [h1]
    have hexp : Real.exp (-2 * δ * c) * Real.exp (2 * δ * (y 1 + c)) = Real.exp (2 * δ * y 1) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (G i ab (y + v)) ^ 2 * Real.exp (2 * δ * y 1)
        = (G i ab (y + v)) ^ 2 * (Real.exp (-2 * δ * c) * Real.exp (2 * δ * (y 1 + c))) := by
          rw [hexp]
      _ = Real.exp (-2 * δ * c) * ((G i ab (y + v)) ^ 2 * Real.exp (2 * δ * (y 1 + c))) := by ring
  have hfin' : floerTailJetPow k δ N G' < ⊤ := by
    rw [hpow]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
  refine ⟨⟨G', hG', hfin'⟩, ?_⟩
  rw [floerTailNorm_eq_jet hG', floerTailNorm_eq_jet hG, hpow,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.toReal_mul]
  congr 1
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by norm_num),
    ENNReal.toReal_ofReal (by positivity), ← Real.exp_mul]
  congr 1; ring

private lemma contDiff_iteratedDeriv_infty'' {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ∀ j : ℕ, ContDiff ℝ ∞ (iteratedDeriv j φ)
  | 0 => by simpa [iteratedDeriv_zero] using hφ
  | j + 1 => by
    rw [iteratedDeriv_succ]
    have h1 := contDiff_iteratedDeriv_infty'' hφ j
    exact (contDiff_infty_iff_deriv.mp h1).2

private lemma chartWeakDerivMulti_leibniz_1d {U : Set PlaneCoord} (hU : IsOpen U)
    {m : ℕ} {f : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ}
    (hG : ∀ ab ∈ chartMultiIndices m, chartWeakDerivMulti U ab f (G ab))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    let H : ℕ × ℕ → PlaneCoord → ℝ := fun ab y =>
      ∑ j ∈ Finset.range (ab.2 + 1),
        (Nat.choose ab.2 j : ℝ) * iteratedDeriv j φ (y 1) * G (ab.1, ab.2 - j) y
    ∀ ab ∈ chartMultiIndices m,
      chartWeakDerivMulti U ab (fun y => φ (y 1) * f y) (H ab) := by
  intro H
  have hmem : ∀ a b : ℕ, a + b ≤ m → (a, b) ∈ chartMultiIndices m := by
    intro a b hab
    simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  have hstep1 : ∀ b : ℕ, b + 1 ≤ m → chartWeakDeriv U (planeDir 1) (G (0, b)) (G (0, b + 1)) := by
    intro b hb
    have hw := hG (0, b + 1) (hmem 0 (b + 1) (by omega))
    change chartWeakDerivWord U (planeDir 1 :: chartDirectionWord (0, b)) f (G (0, b + 1)) at hw
    obtain ⟨k, hk, hd⟩ := hw
    have hae := ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap.word_unique
      hU (chartDirectionWord (0, b)) f k (G (0, b)) hk (hG (0, b) (hmem 0 b (by omega)))
    exact weakDeriv_congr_both'' hae EventuallyEq.rfl hd
  have hstep0 : ∀ a b : ℕ, a + 1 + b ≤ m →
      chartWeakDeriv U (planeDir 0) (G (a, b)) (G (a + 1, b)) := by
    intro a b hab
    have hw := hG (a + 1, b) (hmem (a + 1) b hab)
    change chartWeakDerivWord U (planeDir 0 :: chartDirectionWord (a, b)) f (G (a + 1, b)) at hw
    obtain ⟨k, hk, hd⟩ := hw
    have hae := ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap.word_unique
      hU (chartDirectionWord (a, b)) f k (G (a, b)) hk (hG (a, b) (hmem a b (by omega)))
    exact weakDeriv_congr_both'' hae EventuallyEq.rfl hd
  -- First prove for `a = 0` by induction on `b`
  have hzero : ∀ b : ℕ, b ≤ m → chartWeakDerivMulti U (0, b) (fun y => φ (y 1) * f y) (H (0, b)) := by
    intro b
    induction b with
    | zero =>
      intro _
      have h00 : f =ᵐ[volume.restrict U] G (0, 0) := hG (0, 0) (hmem 0 0 (Nat.zero_le m))
      filter_upwards [h00] with y hy
      simp [H, iteratedDeriv_zero, hy]
    | succ b ih =>
      intro hb
      change ∃ k, chartWeakDerivMulti U (0, b) (fun y => φ (y 1) * f y) k ∧
        chartWeakDeriv U (planeDir 1) k (H (0, b + 1))
      refine ⟨H (0, b), ih (by omega), ?_⟩
      have hterm : ∀ j ∈ Finset.range (b + 1),
          chartWeakDeriv U (planeDir 1)
            (fun y => (Nat.choose b j : ℝ) * (iteratedDeriv j φ (y 1) * G (0, b - j) y))
            (fun y => (Nat.choose b j : ℝ) *
              (iteratedDeriv j φ (y 1) * G (0, b - j + 1) y +
                iteratedDeriv (j + 1) φ (y 1) * G (0, b - j) y)) := by
        intro j hj
        have hjb : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hd := weakDeriv_mul_smooth_axis' hU 1 (contDiff_iteratedDeriv_infty'' hφ j)
          (hstep1 (b - j) (by omega))
        have hsucc : deriv (iteratedDeriv j φ) = iteratedDeriv (j + 1) φ := by
          rw [iteratedDeriv_succ]
        simp only [↓reduceIte, hsucc] at hd
        exact chartWeakDeriv_smul' (Nat.choose b j : ℝ) hd
      have hsum := chartWeakDeriv_finset_sum (Finset.range (b + 1)) _ _ hterm
      refine weakDeriv_congr_both''
        (Filter.EventuallyEq.of_eq (funext fun y => Finset.sum_congr rfl fun j _ => by ring))
        (Filter.EventuallyEq.of_eq (funext fun y => ?_)) hsum
      -- Pascal's identity on the sum
      have hsplit : (∑ j ∈ Finset.range (b + 1),
          (Nat.choose b j : ℝ) * (iteratedDeriv j φ (y 1) * G (0, b - j + 1) y +
            iteratedDeriv (j + 1) φ (y 1) * G (0, b - j) y)) =
          (∑ j ∈ Finset.range (b + 1),
            (Nat.choose b j : ℝ) * iteratedDeriv j φ (y 1) * G (0, b + 1 - j) y) +
          (∑ j ∈ Finset.range (b + 1),
            (Nat.choose b j : ℝ) * iteratedDeriv (j + 1) φ (y 1) * G (0, b - j) y) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjb : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hsub : b - j + 1 = b + 1 - j := by omega
        rw [hsub]; ring
      rw [hsplit]
      -- Rewrite LHS and RHS by splitting off `j = 0` and `j = b + 1`
      have hS1 : (∑ j ∈ Finset.range (b + 1),
          (Nat.choose b j : ℝ) * iteratedDeriv j φ (y 1) * G (0, b + 1 - j) y) =
          iteratedDeriv 0 φ (y 1) * G (0, b + 1) y +
          ∑ j ∈ Finset.range b,
            (Nat.choose b (j + 1) : ℝ) * iteratedDeriv (j + 1) φ (y 1) * G (0, b - j) y := by
        rw [Finset.sum_range_succ']
        simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
          Nat.succ_sub_succ_eq_sub]
        ring
      have hS2 : (∑ j ∈ Finset.range (b + 1),
          (Nat.choose b j : ℝ) * iteratedDeriv (j + 1) φ (y 1) * G (0, b - j) y) =
          (∑ j ∈ Finset.range b,
            (Nat.choose b j : ℝ) * iteratedDeriv (j + 1) φ (y 1) * G (0, b - j) y) +
          iteratedDeriv (b + 1) φ (y 1) * G (0, 0) y := by
        rw [Finset.sum_range_succ]
        simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self]
      have hRHS : H (0, b + 1) y =
          iteratedDeriv 0 φ (y 1) * G (0, b + 1) y +
          (∑ j ∈ Finset.range b,
            ((Nat.choose b (j + 1) : ℝ) + (Nat.choose b j : ℝ)) *
              iteratedDeriv (j + 1) φ (y 1) * G (0, b - j) y) +
          iteratedDeriv (b + 1) φ (y 1) * G (0, 0) y := by
        dsimp only [H]
        rw [Finset.sum_range_succ, Finset.sum_range_succ']
        simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul,
          Nat.sub_zero, Nat.sub_self, Nat.succ_sub_succ_eq_sub]
        have hp : ∀ j ∈ Finset.range b,
            (Nat.choose (b + 1) (j + 1) : ℝ) * iteratedDeriv (j + 1) φ (y 1) * G (0, b - j) y =
            ((Nat.choose b (j + 1) : ℝ) + (Nat.choose b j : ℝ)) *
              iteratedDeriv (j + 1) φ (y 1) * G (0, b - j) y := by
          intro j _
          rw [Nat.choose_succ_succ, Nat.cast_add]; ring
        rw [Finset.sum_congr rfl hp]; ring
      rw [hS1, hS2, hRHS]
      have hcomb : (∑ j ∈ Finset.range b,
          ((Nat.choose b (j + 1) : ℝ) + (Nat.choose b j : ℝ)) *
            iteratedDeriv (j + 1) φ (y 1) * G (0, b - j) y) =
          (∑ j ∈ Finset.range b,
            (Nat.choose b (j + 1) : ℝ) * iteratedDeriv (j + 1) φ (y 1) * G (0, b - j) y) +
          (∑ j ∈ Finset.range b,
            (Nat.choose b j : ℝ) * iteratedDeriv (j + 1) φ (y 1) * G (0, b - j) y) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hcomb]; ring
  -- Now prove for general `(a, b)` by induction on `a`
  intro ab hab
  rcases ab with ⟨a, b⟩
  have hab_le : a + b ≤ m := by
    simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
    exact hab.2
  induction a with
  | zero => exact hzero b (by omega)
  | succ a ih =>
    change ∃ k, chartWeakDerivMulti U (a, b) (fun y => φ (y 1) * f y) k ∧
      chartWeakDeriv U (planeDir 0) k (H (a + 1, b))
    refine ⟨H (a, b), ih (hmem a b (by omega)) (by omega), ?_⟩
    have hterm : ∀ j ∈ Finset.range (b + 1),
        chartWeakDeriv U (planeDir 0)
          (fun y => (Nat.choose b j : ℝ) * (iteratedDeriv j φ (y 1) * G (a, b - j) y))
          (fun y => (Nat.choose b j : ℝ) * (iteratedDeriv j φ (y 1) * G (a + 1, b - j) y)) := by
      intro j hj
      have hjb : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hd := weakDeriv_mul_smooth_axis' hU 0 (contDiff_iteratedDeriv_infty'' hφ j)
        (hstep0 a (b - j) (by omega))
      simp only [show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte, add_zero] at hd
      exact chartWeakDeriv_smul' (Nat.choose b j : ℝ) hd
    have hsum := chartWeakDeriv_finset_sum (Finset.range (b + 1)) _ _ hterm
    exact weakDeriv_congr_both''
      (Filter.EventuallyEq.of_eq (funext fun y => Finset.sum_congr rfl fun j _ => by ring))
      (Filter.EventuallyEq.of_eq (funext fun y => Finset.sum_congr rfl fun j _ => by ring))
      hsum

private lemma chartWeakDeriv_extend_zero_band {N M₁ M₂ : ℝ} (hNM₁ : N < M₁) (_hM : M₁ + 1 ≤ M₂)
    {v : PlaneCoord} {f g : PlaneCoord → ℝ}
    (hfg : chartWeakDeriv {y : PlaneCoord | M₁ < y 1 ∧ y 1 < M₂ + 1} v f g)
    (hzero : ∀ y : PlaneCoord, y 1 < M₁ + 1 / 2 ∨ M₂ < y 1 → f y = 0 ∧ g y = 0) :
    chartWeakDeriv (endStrip N) v f g := by
  let U : Set PlaneCoord := {y : PlaneCoord | M₁ < y 1 ∧ y 1 < M₂ + 1}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).inter
      (isOpen_lt (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous continuous_const)
  have hloc_ext : ∀ {a : PlaneCoord → ℝ}, LocallyIntegrableOn a U volume →
      (∀ y : PlaneCoord, y 1 < M₁ + 1 / 2 ∨ M₂ < y 1 → a y = 0) →
      LocallyIntegrableOn a (endStrip N) volume := by
    intro a ha ha0 x hx
    by_cases hxU : x ∈ U
    · obtain ⟨s, hs, hint⟩ := ha x hxU
      have hs' : s ∈ 𝓝[endStrip N] x :=
        mem_nhdsWithin_of_mem_nhds (by rwa [nhdsWithin_eq_nhds.mpr (hU_open.mem_nhds hxU)] at hs)
      exact ⟨s, hs', hint⟩
    · have hopen_out : IsOpen {y : PlaneCoord | y 1 < M₁ + 1 / 2 ∨ M₂ < y 1} :=
        (isOpen_lt (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous continuous_const).union
          (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous)
      have hx_out : x ∈ {y : PlaneCoord | y 1 < M₁ + 1 / 2 ∨ M₂ < y 1} := by
        simp only [U, Set.mem_setOf_eq, not_and_or, not_lt] at hxU
        rcases hxU with h1 | h2
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
      refine ⟨{y : PlaneCoord | y 1 < M₁ + 1 / 2 ∨ M₂ < y 1},
        mem_nhdsWithin_of_mem_nhds (hopen_out.mem_nhds hx_out), ?_⟩
      exact (integrableOn_zero (μ := volume)).congr_fun (fun y hy => (ha0 y hy).symm)
        hopen_out.measurableSet
  refine ⟨hloc_ext hfg.1 (fun y hy => (hzero y hy).1),
          hloc_ext hfg.2.1 (fun y hy => (hzero y hy).2), fun φ hφ => ?_⟩
  let χ : PlaneCoord → ℝ := fun y =>
    floerCut (4 * (y 1 - M₁)) * floerCut (4 * (M₂ + 1 - y 1))
  have hχ_cd : ContDiff ℝ ∞ χ :=
    (contDiff_floerCut'.comp (contDiff_const.mul
      ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff.sub contDiff_const))).mul
    (contDiff_floerCut'.comp (contDiff_const.mul
      (contDiff_const.sub (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff)))
  let ψ : PlaneCoord → ℝ := fun y => χ y * φ y
  have hψ_supp : tsupport ψ ⊆ tsupport φ ∩ {y : PlaneCoord | M₁ + 1 / 4 ≤ y 1 ∧ y 1 ≤ M₂ + 3 / 4} := by
    have hcl : IsClosed (tsupport φ ∩ {y : PlaneCoord | M₁ + 1 / 4 ≤ y 1 ∧ y 1 ≤ M₂ + 3 / 4}) :=
      (isClosed_tsupport φ).inter
        ((isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).inter
          (isClosed_le (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous continuous_const))
    refine closure_minimal (fun y hy => ?_) hcl
    simp only [Function.mem_support, ψ, ne_eq, mul_eq_zero, not_or] at hy
    refine ⟨subset_tsupport φ hy.2, ?_, ?_⟩
    · by_contra hlt; push_neg at hlt
      have h0 : floerCut (4 * (y 1 - M₁)) = 0 := floerCut_eq_zero_of_le_one (by linarith)
      exact hy.1 (by simp [χ, h0])
    · by_contra hgt; push_neg at hgt
      have h0 : floerCut (4 * (M₂ + 1 - y 1)) = 0 := floerCut_eq_zero_of_le_one (by linarith)
      exact hy.1 (by simp [χ, h0])
  have hψ_test : IsChartTestFunction U ψ := by
    refine ⟨fun m => (hχ_cd.of_le (by exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤) :
        (m : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))).mul (hφ.1 m),
      hφ.2.1.of_isClosed_subset isClosed_closure (hψ_supp.trans inter_subset_left),
      hψ_supp.trans (fun y hy => ⟨by linarith [hy.2.1], by linarith [hy.2.2]⟩)⟩
  have hχ_one : ∀ y : PlaneCoord, M₁ + 1 / 2 < y 1 → y 1 < M₂ + 1 / 2 → χ y = 1 := fun y h1 h2 => by
    simp only [χ, floerCut_eq_one_of_two_le (by linarith : 2 ≤ 4 * (y 1 - M₁)),
      floerCut_eq_one_of_two_le (by linarith : 2 ≤ 4 * (M₂ + 1 - y 1)), mul_one]
  have hψ_eq_ae : ∀ᵐ y : PlaneCoord,
      f y * fderiv ℝ φ y v = U.indicator (fun z => f z * fderiv ℝ ψ z v) y ∧
      g y * φ y = U.indicator (fun z => g z * ψ z) y := by
    have h1 := compl_mem_ae_iff.2 (volume_line_eq_zero (M₁ + 1 / 2))
    have h2 := compl_mem_ae_iff.2 (volume_line_eq_zero M₂)
    filter_upwards [h1, h2] with y hy1 hy2
    have hy1' : y 1 ≠ M₁ + 1 / 2 := hy1
    have hy2' : y 1 ≠ M₂ := hy2
    by_cases hin : M₁ + 1 / 2 < y 1 ∧ y 1 < M₂
    · have hyU : y ∈ U := ⟨by linarith, by linarith⟩
      have hopen_in : IsOpen {z : PlaneCoord | M₁ + 1 / 2 < z 1 ∧ z 1 < M₂ + 1 / 2} :=
        (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).inter
          (isOpen_lt (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous continuous_const)
      have hev : ψ =ᶠ[𝓝 y] φ :=
        Filter.eventually_of_mem (hopen_in.mem_nhds ⟨hin.1, by linarith⟩) fun z hz => by
          simp [ψ, hχ_one z hz.1 hz.2]
      rw [Set.indicator_of_mem hyU, Set.indicator_of_mem hyU, hev.fderiv_eq, hev.eq_of_nhds]
      exact ⟨rfl, rfl⟩
    · have hout : y 1 < M₁ + 1 / 2 ∨ M₂ < y 1 := by
        rcases lt_or_gt_of_ne hy1' with h | h
        · exact Or.inl h
        · rcases lt_or_gt_of_ne hy2' with h' | h'
          · exact False.elim (hin ⟨h, h'⟩)
          · exact Or.inr h'
      have h0 := hzero y hout
      rw [h0.1, h0.2, zero_mul, zero_mul]
      by_cases hyU : y ∈ U
      · rw [Set.indicator_of_mem hyU, Set.indicator_of_mem hyU, h0.1, h0.2, zero_mul, zero_mul]
        exact ⟨rfl, rfl⟩
      · rw [Set.indicator_of_not_mem hyU, Set.indicator_of_not_mem hyU]
        exact ⟨rfl, rfl⟩
  have hsubU : U ⊆ endStrip N := fun y hy => lt_trans hNM₁ hy.1
  have e1 : (∫ y in endStrip N, f y * fderiv ℝ φ y v) = ∫ y in U, f y * fderiv ℝ ψ y v := by
    rw [integral_congr_ae (ae_restrict_of_ae (hψ_eq_ae.mono fun y hy => hy.1)),
      setIntegral_indicator hU_open.measurableSet, Set.inter_eq_right.mpr hsubU]
  have e2 : (∫ y in endStrip N, g y * φ y) = ∫ y in U, g y * ψ y := by
    rw [integral_congr_ae (ae_restrict_of_ae (hψ_eq_ae.mono fun y hy => hy.2)),
      setIntegral_indicator hU_open.measurableSet, Set.inter_eq_right.mpr hsubU]
  rw [e1, e2]
  exact hfg.2.2 ψ hψ_test

private lemma iterDeriv_eq_zero_of_eq_zero_on {φ : ℝ → ℝ} {S : Set ℝ} (hS : IsOpen S)
    (h0 : ∀ t ∈ S, φ t = 0) : ∀ (j : ℕ) (t : ℝ), t ∈ S → iteratedDeriv j φ t = 0
  | 0, t, ht => by simpa [iteratedDeriv_zero] using h0 t ht
  | j + 1, t, ht => by
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv j φ =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (hS.mem_nhds ht) fun s hs =>
        iterDeriv_eq_zero_of_eq_zero_on hS h0 j s hs
    rw [hev.deriv_eq, deriv_const]

/-- Explicit multiplicative constant for multiplying a `W^{m,2,δ}` tail by a `C^∞` 1D cutoff
with `C^m` bound `B`. -/
private def tailCutoffConst (m : ℕ) (B : ℝ) : ℝ :=
  (m + 1 : ℝ) * ((chartMultiIndices m).card : ℝ) * (2 ^ m : ℝ) * B

private lemma tailCutoffConst_nonneg (m : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    0 ≤ tailCutoffConst m B := by
  unfold tailCutoffConst; positivity

private lemma finset_sum_sq_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have h := sq_sum_le_card_mul_sum_sq (s := s) (f := f)
  simpa using h

private lemma floerTailNorm_mul_cutoff_le {n m : ℕ} {δ N M₁ M₂ B : ℝ}
    (hNM₁ : N < M₁) (hM : M₁ + 1 ≤ M₂) (hB : 0 ≤ B)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφ0 : ∀ t : ℝ, t ≤ M₁ + 1 / 2 ∨ M₂ ≤ t → φ t = 0)
    (hφB : ∀ j ≤ m, ∀ t : ℝ, |iteratedDeriv j φ t| ≤ B)
    {f : PlaneCoord → Fin n → ℝ} (hf : IsFloerTail m δ M₁ f) :
    IsFloerTail m δ N (fun y => φ (y 1) • f y) ∧
      floerTailNorm m δ N (fun y => φ (y 1) • f y) ≤
        tailCutoffConst m B * floerTailNorm m δ M₁ f := by
  obtain ⟨G, hG, hfin⟩ := hf
  let U : Set PlaneCoord := {y : PlaneCoord | M₁ < y 1 ∧ y 1 < M₂ + 1}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).inter
      (isOpen_lt (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous continuous_const)
  have hU_sub : U ⊆ endStrip M₁ := fun y hy => hy.1
  let H : Fin n → ℕ × ℕ → PlaneCoord → ℝ := fun i ab y =>
    ∑ j ∈ Finset.range (ab.2 + 1),
      (Nat.choose ab.2 j : ℝ) * iteratedDeriv j φ (y 1) * G i (ab.1, ab.2 - j) y
  have hS0_open : IsOpen {t : ℝ | t < M₁ + 1 / 2 ∨ M₂ < t} :=
    isOpen_Iio.union isOpen_Ioi
  have hφ_iter0 : ∀ j t, (t < M₁ + 1 / 2 ∨ M₂ < t) → iteratedDeriv j φ t = 0 := fun j t ht =>
    iterDeriv_eq_zero_of_eq_zero_on hS0_open
      (fun s hs => hφ0 s (hs.imp le_of_lt le_of_lt)) j t ht
  have hH_zero : ∀ i ab y, (y 1 < M₁ + 1 / 2 ∨ M₂ < y 1) → H i ab y = 0 := fun i ab y hy =>
    Finset.sum_eq_zero fun j _ => by rw [hφ_iter0 j (y 1) hy, mul_zero, zero_mul]
  have hq_zero : ∀ i y, (y 1 < M₁ + 1 / 2 ∨ M₂ < y 1) → φ (y 1) * f y i = 0 := fun i y hy => by
    rw [hφ0 (y 1) (hy.imp le_of_lt le_of_lt), zero_mul]
  have hmem : ∀ a b : ℕ, a + b ≤ m → (a, b) ∈ chartMultiIndices m := fun a b hab => by
    simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
  -- Weak derivatives on `U` by 1D Leibniz, extended to `endStrip N` by `chartWeakDeriv_extend_zero_band`
  have hHU : ∀ i, ∀ ab ∈ chartMultiIndices m,
      chartWeakDerivMulti U ab (fun y => φ (y 1) * f y i) (H i ab) := by
    intro i
    exact chartWeakDerivMulti_leibniz_1d hU_open
      (fun ab hab => ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap.word_restrict
        hU_open (isOpen_endStrip' M₁) hU_sub _ _ _ (hG i ab hab).1)
      hφ
  have hH_jet : FloerTailJet m N (fun y => φ (y 1) • f y) H := by
    intro i ab hab
    rcases ab with ⟨a, b⟩
    have hab_le : a + b ≤ m := by
      simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
      exact hab.2
    refine ⟨?_, ?_, ?_⟩
    · -- Prove `chartWeakDerivMulti (endStrip N) (a, b) (fun y => φ (y 1) * f y i) (H i (a, b))`
      have hwd : ∀ a' b' : ℕ, a' + b' ≤ m →
          chartWeakDerivMulti (endStrip N) (a', b') (fun y => φ (y 1) * f y i) (H i (a', b')) := by
        intro a'
        induction a' with
        | zero =>
          intro b'
          induction b' with
          | zero =>
            intro _
            have h00U : (fun y => φ (y 1) * f y i) =ᵐ[volume.restrict U] H i (0, 0) :=
              hHU i (0, 0) (hmem 0 0 (Nat.zero_le m))
            have h00_ae := (ae_restrict_iff' hU_open.measurableSet).1 h00U
            refine (ae_restrict_iff' (isOpen_endStrip' N).measurableSet).2 ?_
            filter_upwards [h00_ae, compl_mem_ae_iff.2 (volume_line_eq_zero (M₁ + 1 / 2)),
              compl_mem_ae_iff.2 (volume_line_eq_zero M₂)] with y hy hy1 hy2 _
            by_cases hin : M₁ + 1 / 2 < y 1 ∧ y 1 < M₂
            · exact hy ⟨by linarith, by linarith⟩
            · have hout : y 1 < M₁ + 1 / 2 ∨ M₂ < y 1 := by
                rcases lt_or_gt_of_ne (show y 1 ≠ M₁ + 1 / 2 from hy1) with h | h
                · exact Or.inl h
                · rcases lt_or_gt_of_ne (show y 1 ≠ M₂ from hy2) with h' | h'
                  · exact False.elim (hin ⟨h, h'⟩)
                  · exact Or.inr h'
              rw [hq_zero i y hout, hH_zero i (0, 0) y hout]
          | succ b' ihb =>
            intro hb'
            change ∃ k, chartWeakDerivMulti (endStrip N) (0, b') (fun y => φ (y 1) * f y i) k ∧
              chartWeakDeriv (endStrip N) (planeDir 1) k (H i (0, b' + 1))
            refine ⟨H i (0, b'), ihb (by omega), ?_⟩
            have hstepU : chartWeakDeriv U (planeDir 1) (H i (0, b')) (H i (0, b' + 1)) := by
              obtain ⟨k, hk, hd⟩ := hHU i (0, b' + 1) (hmem 0 (b' + 1) hb')
              have hae := ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap.word_unique
                hU_open (chartDirectionWord (0, b')) _ k (H i (0, b')) hk (hHU i (0, b') (hmem 0 b' (by omega)))
              exact weakDeriv_congr_both'' hae EventuallyEq.rfl hd
            exact chartWeakDeriv_extend_zero_band hNM₁ hM hstepU fun y hy =>
              ⟨hH_zero i (0, b') y hy, hH_zero i (0, b' + 1) y hy⟩
        | succ a' iha =>
          intro b' hab'
          change ∃ k, chartWeakDerivMulti (endStrip N) (a', b') (fun y => φ (y 1) * f y i) k ∧
            chartWeakDeriv (endStrip N) (planeDir 0) k (H i (a' + 1, b'))
          refine ⟨H i (a', b'), iha b' (by omega), ?_⟩
          have hstepU : chartWeakDeriv U (planeDir 0) (H i (a', b')) (H i (a' + 1, b')) := by
            obtain ⟨k, hk, hd⟩ := hHU i (a' + 1, b') (hmem (a' + 1) b' hab')
            have hae := ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap.word_unique
              hU_open (chartDirectionWord (a', b')) _ k (H i (a', b')) hk (hHU i (a', b') (hmem a' b' (by omega)))
            exact weakDeriv_congr_both'' hae EventuallyEq.rfl hd
          exact chartWeakDeriv_extend_zero_band hNM₁ hM hstepU fun y hy =>
            ⟨hH_zero i (a', b') y hy, hH_zero i (a' + 1, b') y hy⟩
      exact hwd a b hab_le
    · -- Periodicity of `H i (a, b)`
      intro y
      have h1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir]
      dsimp only [H]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjb : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [h1, (hG i (a, b - j) (hmem a (b - j) (by omega))).2.1 y]
    · -- `AEStronglyMeasurable` on `endStrip N`: `H` agrees with `U.indicator H` a.e.
      have hmU : AEStronglyMeasurable (H i (a, b)) (volume.restrict U) := by
        refine Finset.aestronglyMeasurable_sum _ fun j hj => ?_
        have hjb : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hc : Continuous (fun y : PlaneCoord =>
            (Nat.choose b j : ℝ) * iteratedDeriv j φ (y 1)) :=
          continuous_const.mul ((contDiff_iteratedDeriv_infty'' hφ j).continuous.comp
            (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous)
        exact hc.aestronglyMeasurable.mul
          ((hG i (a, b - j) (hmem a (b - j) (by omega))).2.2.mono_measure
            (Measure.restrict_mono hU_sub le_rfl))
      have hm_ind : AEStronglyMeasurable (U.indicator (H i (a, b))) (volume.restrict (endStrip N)) :=
        (aestronglyMeasurable_indicator_iff hU_open.measurableSet).mpr
          (hmU.mono_measure (by
            rw [Measure.restrict_restrict hU_open.measurableSet]
            exact Measure.restrict_mono Set.inter_subset_left le_rfl))
      refine hm_ind.congr ?_
      refine ae_restrict_of_ae ?_
      filter_upwards [compl_mem_ae_iff.2 (volume_line_eq_zero (M₁ + 1 / 2)),
        compl_mem_ae_iff.2 (volume_line_eq_zero M₂)] with y hy1 hy2
      by_cases hin : M₁ + 1 / 2 < y 1 ∧ y 1 < M₂
      · exact Set.indicator_of_mem (s := U) ⟨by linarith, by linarith⟩ _
      · have hout : y 1 < M₁ + 1 / 2 ∨ M₂ < y 1 := by
          rcases lt_or_gt_of_ne (show y 1 ≠ M₁ + 1 / 2 from hy1) with h | h
          · exact Or.inl h
          · rcases lt_or_gt_of_ne (show y 1 ≠ M₂ from hy2) with h' | h'
            · exact False.elim (hin ⟨h, h'⟩)
            · exact Or.inr h'
        by_cases hyU : y ∈ U
        · rw [Set.indicator_of_mem hyU]
        · rw [Set.indicator_of_not_mem hyU, hH_zero i (a, b) y hout]
  -- Bound `floerTailJetPow m δ N H`
  have hC_nn : 0 ≤ tailCutoffConst m B := tailCutoffConst_nonneg m hB
  have hpow_le : floerTailJetPow m δ N H ≤
      ENNReal.ofReal ((tailCutoffConst m B) ^ 2) * floerTailJetPow m δ M₁ G := by
    unfold floerTailJetPow
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    set S_i : ℝ≥0∞ := ∑ ab' ∈ chartMultiIndices m,
      ∫⁻ y in endPeriod M₁, ENNReal.ofReal ((G i ab' y) ^ 2 * Real.exp (2 * δ * y 1))
    have hterm_le : ∀ ab ∈ chartMultiIndices m,
        ∫⁻ y in endPeriod N, ENNReal.ofReal ((H i ab y) ^ 2 * Real.exp (2 * δ * y 1)) ≤
          ENNReal.ofReal (((m + 1 : ℝ) * (m + 1 : ℝ)) * ((2 ^ m : ℝ) * B) ^ 2) * S_i := by
      intro ab hab
      rcases ab with ⟨a, b⟩
      have hab_le : a + b ≤ m := by
        simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
        exact hab.2
      have hpw : ∀ᵐ y ∂(volume.restrict (endPeriod N)),
          ENNReal.ofReal ((H i (a, b) y) ^ 2 * Real.exp (2 * δ * y 1)) ≤
            ∑ j ∈ Finset.range (b + 1),
              ENNReal.ofReal ((m + 1 : ℝ) * ((2 ^ m : ℝ) * B) ^ 2) *
                (endPeriod M₁).indicator
                  (fun z => ENNReal.ofReal ((G i (a, b - j) z) ^ 2 * Real.exp (2 * δ * z 1))) y := by
        filter_upwards [ae_restrict_mem (measurableSet_endPeriod' N),
          ae_restrict_of_ae (compl_mem_ae_iff.2 (volume_line_eq_zero (M₁ + 1 / 2))),
          ae_restrict_of_ae (compl_mem_ae_iff.2 (volume_line_eq_zero M₂))] with y hyP hy1 hy2
        by_cases hin : M₁ + 1 / 2 < y 1 ∧ y 1 < M₂
        · have hyM₁ : y ∈ endPeriod M₁ := ⟨hyP.1, hyP.2.1, by linarith⟩
          have hcs := finset_sum_sq_le_card_mul_sum_sq (Finset.range (b + 1))
            (fun j => (Nat.choose b j : ℝ) * iteratedDeriv j φ (y 1) * G i (a, b - j) y)
          rw [Finset.card_range] at hcs
          have hstep : (H i (a, b) y) ^ 2 ≤
              (m + 1 : ℝ) * ((2 ^ m : ℝ) * B) ^ 2 *
                ∑ j ∈ Finset.range (b + 1), (G i (a, b - j) y) ^ 2 := by
            have hb_le : ((b + 1 : ℕ) : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast (by omega : b + 1 ≤ m + 1)
            have hsum_le : ∑ j ∈ Finset.range (b + 1),
                ((Nat.choose b j : ℝ) * iteratedDeriv j φ (y 1) * G i (a, b - j) y) ^ 2 ≤
                ((2 ^ m : ℝ) * B) ^ 2 * ∑ j ∈ Finset.range (b + 1), (G i (a, b - j) y) ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun j hj => ?_
              have hjb : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              have hch : (Nat.choose b j : ℝ) ≤ (2 ^ m : ℝ) := by
                have h1 : Nat.choose b j ≤ 2 ^ b := by
                  calc Nat.choose b j ≤ ∑ k ∈ Finset.range (b + 1), Nat.choose b k :=
                        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
                    _ = 2 ^ b := Nat.sum_range_choose b
                have h2 : 2 ^ b ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
                exact_mod_cast h1.trans h2
              have hder : |iteratedDeriv j φ (y 1)| ≤ B := hφB j (by omega) (y 1)
              have hprod : |(Nat.choose b j : ℝ) * iteratedDeriv j φ (y 1)| ≤ (2 ^ m : ℝ) * B := by
                rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
                exact mul_le_mul hch hder (abs_nonneg _) (by positivity)
              have hsq : ((Nat.choose b j : ℝ) * iteratedDeriv j φ (y 1)) ^ 2 ≤
                  ((2 ^ m : ℝ) * B) ^ 2 := by
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hprod 2
              have hmul : ((Nat.choose b j : ℝ) * iteratedDeriv j φ (y 1) * G i (a, b - j) y) ^ 2 =
                  ((Nat.choose b j : ℝ) * iteratedDeriv j φ (y 1)) ^ 2 * (G i (a, b - j) y) ^ 2 := by ring
              rw [hmul]
              exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
            calc (H i (a, b) y) ^ 2
                ≤ ((b + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range (b + 1),
                    ((Nat.choose b j : ℝ) * iteratedDeriv j φ (y 1) * G i (a, b - j) y) ^ 2 := hcs
              _ ≤ (m + 1 : ℝ) * (((2 ^ m : ℝ) * B) ^ 2 *
                    ∑ j ∈ Finset.range (b + 1), (G i (a, b - j) y) ^ 2) :=
                  mul_le_mul hb_le hsum_le (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
              _ = (m + 1 : ℝ) * ((2 ^ m : ℝ) * B) ^ 2 *
                    ∑ j ∈ Finset.range (b + 1), (G i (a, b - j) y) ^ 2 := by ring
          have hreal : (H i (a, b) y) ^ 2 * Real.exp (2 * δ * y 1) ≤
              ∑ j ∈ Finset.range (b + 1),
                ((m + 1 : ℝ) * ((2 ^ m : ℝ) * B) ^ 2) *
                  ((G i (a, b - j) y) ^ 2 * Real.exp (2 * δ * y 1)) := by
            have hexp_nn : 0 ≤ Real.exp (2 * δ * y 1) := (Real.exp_pos _).le
            calc (H i (a, b) y) ^ 2 * Real.exp (2 * δ * y 1)
                ≤ ((m + 1 : ℝ) * ((2 ^ m : ℝ) * B) ^ 2 *
                    ∑ j ∈ Finset.range (b + 1), (G i (a, b - j) y) ^ 2) *
                    Real.exp (2 * δ * y 1) := mul_le_mul_of_nonneg_right hstep hexp_nn
              _ = ∑ j ∈ Finset.range (b + 1),
                    ((m + 1 : ℝ) * ((2 ^ m : ℝ) * B) ^ 2) *
                      ((G i (a, b - j) y) ^ 2 * Real.exp (2 * δ * y 1)) := by
                  rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
          calc ENNReal.ofReal ((H i (a, b) y) ^ 2 * Real.exp (2 * δ * y 1))
              ≤ ENNReal.ofReal (∑ j ∈ Finset.range (b + 1),
                  ((m + 1 : ℝ) * ((2 ^ m : ℝ) * B) ^ 2) *
                    ((G i (a, b - j) y) ^ 2 * Real.exp (2 * δ * y 1))) := ENNReal.ofReal_le_ofReal hreal
            _ = ∑ j ∈ Finset.range (b + 1),
                  ENNReal.ofReal (((m + 1 : ℝ) * ((2 ^ m : ℝ) * B) ^ 2) *
                    ((G i (a, b - j) y) ^ 2 * Real.exp (2 * δ * y 1))) :=
                ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity
            _ = ∑ j ∈ Finset.range (b + 1),
                  ENNReal.ofReal ((m + 1 : ℝ) * ((2 ^ m : ℝ) * B) ^ 2) *
                    (endPeriod M₁).indicator
                      (fun z => ENNReal.ofReal ((G i (a, b - j) z) ^ 2 * Real.exp (2 * δ * z 1))) y := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Set.indicator_of_mem hyM₁, ENNReal.ofReal_mul (by positivity)]
        · have hout : y 1 < M₁ + 1 / 2 ∨ M₂ < y 1 := by
            rcases lt_or_gt_of_ne (show y 1 ≠ M₁ + 1 / 2 from hy1) with h | h
            · exact Or.inl h
            · rcases lt_or_gt_of_ne (show y 1 ≠ M₂ from hy2) with h' | h'
              · exact False.elim (hin ⟨h, h'⟩)
              · exact Or.inr h'
          rw [hH_zero i (a, b) y hout, zero_pow two_ne_zero, zero_mul, ENNReal.ofReal_zero]
          exact zero_le _
      have hsubP : endPeriod M₁ ⊆ endPeriod N := fun y hy => ⟨hy.1, hy.2.1, (le_of_lt hNM₁).trans hy.2.2⟩
      calc ∫⁻ y in endPeriod N, ENNReal.ofReal ((H i (a, b) y) ^ 2 * Real.exp (2 * δ * y 1))
          ≤ ∫⁻ y in endPeriod N, ∑ j ∈ Finset.range (b + 1),
              ENNReal.ofReal ((m + 1 : ℝ) * ((2 ^ m : ℝ) * B) ^ 2) *
                (endPeriod M₁).indicator
                  (fun z => ENNReal.ofReal ((G i (a, b - j) z) ^ 2 * Real.exp (2 * δ * z 1))) y :=
            lintegral_mono_ae hpw
        _ = ∑ j ∈ Finset.range (b + 1),
              ENNReal.ofReal ((m + 1 : ℝ) * ((2 ^ m : ℝ) * B) ^ 2) *
                ∫⁻ y in endPeriod M₁,
                  ENNReal.ofReal ((G i (a, b - j) y) ^ 2 * Real.exp (2 * δ * y 1)) := by
            rw [lintegral_finset_sum' _ (fun j hj => ?_)]
            · refine Finset.sum_congr rfl fun j _ => ?_
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
                lintegral_indicator (measurableSet_endPeriod' M₁),
                Measure.restrict_restrict (measurableSet_endPeriod' M₁),
                Set.inter_eq_self_of_subset_left hsubP]
            · have hjb : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              have hmG : AEMeasurable (G i (a, b - j)) (volume.restrict (endPeriod M₁)) :=
                ((hG i (a, b - j) (hmem a (b - j) (by omega))).2.2.mono_measure
                  (endPeriod_ae_le_endStrip M₁)).aemeasurable
              have hm_in : AEMeasurable
                  (fun z : PlaneCoord => ENNReal.ofReal ((G i (a, b - j) z) ^ 2 * Real.exp (2 * δ * z 1)))
                  (volume.restrict (endPeriod M₁)) :=
                ((hmG.pow_const 2).mul
                  ((Real.continuous_exp.comp (continuous_const.mul
                    (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous)).measurable.aemeasurable)).ennreal_ofReal
              exact ((aemeasurable_indicator_iff (measurableSet_endPeriod' M₁)).mpr
                (hm_in.mono_measure (by
                  rw [Measure.restrict_restrict (measurableSet_endPeriod' M₁)]
                  exact Measure.restrict_mono Set.inter_subset_left le_rfl))).const_mul _
        _ ≤ ∑ _j ∈ Finset.range (b + 1),
              ENNReal.ofReal ((m + 1 : ℝ) * ((2 ^ m : ℝ) * B) ^ 2) * S_i := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hjb : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            exact mul_le_mul_left'
              (Finset.single_le_sum
                (f := fun ab' => ∫⁻ y in endPeriod M₁, ENNReal.ofReal ((G i ab' y) ^ 2 * Real.exp (2 * δ * y 1)))
                (fun _ _ => zero_le _) (hmem a (b - j) (by omega))) _
        _ = ((b + 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal ((m + 1 : ℝ) * ((2 ^ m : ℝ) * B) ^ 2) * S_i) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ENNReal.ofReal (((m + 1 : ℝ) * (m + 1 : ℝ)) * ((2 ^ m : ℝ) * B) ^ 2) * S_i := by
            rw [← mul_assoc]
            refine mul_le_mul_right' ?_ S_i
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hb_le : ((b + 1 : ℕ) : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast (by omega : b + 1 ≤ m + 1)
            calc ((b + 1 : ℕ) : ℝ) * ((m + 1 : ℝ) * ((2 ^ m : ℝ) * B) ^ 2)
                ≤ (m + 1 : ℝ) * ((m + 1 : ℝ) * ((2 ^ m : ℝ) * B) ^ 2) :=
                  mul_le_mul_of_nonneg_right hb_le (by positivity)
              _ = ((m + 1 : ℝ) * (m + 1 : ℝ)) * ((2 ^ m : ℝ) * B) ^ 2 := by ring
    calc ∑ ab ∈ chartMultiIndices m,
            ∫⁻ y in endPeriod N, ENNReal.ofReal ((H i ab y) ^ 2 * Real.exp (2 * δ * y 1))
        ≤ ∑ _ab ∈ chartMultiIndices m,
            ENNReal.ofReal (((m + 1 : ℝ) * (m + 1 : ℝ)) * ((2 ^ m : ℝ) * B) ^ 2) * S_i :=
          Finset.sum_le_sum hterm_le
      _ = ((chartMultiIndices m).card : ℝ≥0∞) *
            (ENNReal.ofReal (((m + 1 : ℝ) * (m + 1 : ℝ)) * ((2 ^ m : ℝ) * B) ^ 2) * S_i) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ENNReal.ofReal ((tailCutoffConst m B) ^ 2) * S_i := by
          rw [← mul_assoc]
          refine mul_le_mul_right' ?_ S_i
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hcard : (1 : ℝ) ≤ ((chartMultiIndices m).card : ℝ) := by
            have hne : (0, 0) ∈ chartMultiIndices m := hmem 0 0 (Nat.zero_le m)
            exact_mod_cast Finset.card_pos.mpr ⟨(0, 0), hne⟩
          unfold tailCutoffConst
          have hsq_pos : 0 ≤ ((m + 1 : ℝ) * (m + 1 : ℝ)) * ((2 ^ m : ℝ) * B) ^ 2 := by positivity
          nlinarith [sq_nonneg ((chartMultiIndices m).card : ℝ)]
  have hfinH : floerTailJetPow m δ N H < ⊤ :=
    lt_of_le_of_lt hpow_le (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)
  refine ⟨⟨H, hH_jet, hfinH⟩, ?_⟩
  rw [floerTailNorm_eq_jet hH_jet, floerTailNorm_eq_jet hG]
  have hrpow : (floerTailJetPow m δ N H) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (tailCutoffConst m B) * (floerTailJetPow m δ M₁ G) ^ (1 / 2 : ℝ) := by
    calc (floerTailJetPow m δ N H) ^ (1 / 2 : ℝ)
        ≤ (ENNReal.ofReal ((tailCutoffConst m B) ^ 2) * floerTailJetPow m δ M₁ G) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow hpow_le (by norm_num)
      _ = (ENNReal.ofReal ((tailCutoffConst m B) ^ 2)) ^ (1 / 2 : ℝ) *
            (floerTailJetPow m δ M₁ G) ^ (1 / 2 : ℝ) :=
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
      _ = ENNReal.ofReal (tailCutoffConst m B) * (floerTailJetPow m δ M₁ G) ^ (1 / 2 : ℝ) := by
          congr 1
          rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), ← Real.rpow_natCast,
            ← Real.rpow_mul hC_nn]
          norm_num
  have hne : ENNReal.ofReal (tailCutoffConst m B) * (floerTailJetPow m δ M₁ G) ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hfin.ne).ne
  calc ((floerTailJetPow m δ N H) ^ (1 / 2 : ℝ)).toReal
      ≤ (ENNReal.ofReal (tailCutoffConst m B) * (floerTailJetPow m δ M₁ G) ^ (1 / 2 : ℝ)).toReal :=
        ENNReal.toReal_mono hne hrpow
    _ = tailCutoffConst m B * ((floerTailJetPow m δ M₁ G) ^ (1 / 2 : ℝ)).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_nn]

/-- Reflection-shift `R_L(t, s) = (t, 2L - s)` on `PlaneCoord`. -/
private def reflectShift (L : ℝ) (y : PlaneCoord) : PlaneCoord := !₂[y 0, 2 * L - y 1]

private lemma reflectShift_zero (L : ℝ) (y : PlaneCoord) : (reflectShift L y) 0 = y 0 := by
  simp [reflectShift]

private lemma reflectShift_one (L : ℝ) (y : PlaneCoord) : (reflectShift L y) 1 = 2 * L - y 1 := by
  simp [reflectShift]

private lemma reflectShift_invol (L : ℝ) (y : PlaneCoord) : reflectShift L (reflectShift L y) = y := by
  ext i; fin_cases i <;> simp [reflectShift]

private lemma reflectShift_eq_comp (L : ℝ) :
    reflectShift L = (fun y : PlaneCoord => y + !₂[0, 2 * L]) ∘
      (ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.reflIso false) := by
  ext y i
  fin_cases i
  · simp [reflectShift, ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.reflIso,
      Tube.refl1]
  · simp [reflectShift, ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.reflIso,
      Tube.refl1]; ring

private lemma reflectShift_measurePreserving (L : ℝ) :
    MeasurePreserving (reflectShift L) volume volume := by
  rw [reflectShift_eq_comp]
  exact (measurePreserving_add_right volume !₂[0, 2 * L]).comp
    (ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.reflIso false).measurePreserving

private lemma reflectShift_measurableEmbedding (L : ℝ) :
    MeasurableEmbedding (reflectShift L) := by
  rw [reflectShift_eq_comp]
  exact (Homeomorph.addRight (!₂[0, 2 * L] : PlaneCoord)).measurableEmbedding.comp
    (ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.reflIso false).toHomeomorph.measurableEmbedding

private lemma reflectShift_continuous (L : ℝ) : Continuous (reflectShift L) := by
  rw [reflectShift_eq_comp]
  exact (continuous_id.add continuous_const).comp
    (ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.reflIso false).continuous

private lemma chartWeakDeriv_comp_reflectShift (L : ℝ) {U : Set PlaneCoord} (d : Fin 2)
    {f g : PlaneCoord → ℝ}
    (h : chartWeakDeriv (reflectShift L '' U) (planeDir d) f g) :
    chartWeakDeriv U (planeDir d) (fun y => f (reflectShift L y))
      (fun y => (if d = 1 then -1 else 1) * g (reflectShift L y)) := by
  have hmp := reflectShift_measurePreserving L
  have hme := reflectShift_measurableEmbedding L
  have hinj : Function.Injective (reflectShift L) :=
    Function.LeftInverse.injective (reflectShift_invol L)
  have hpre : reflectShift L ⁻¹' (reflectShift L '' U) = U := Set.preimage_image_eq U hinj
  have hres : MeasurePreserving (reflectShift L) (volume.restrict U)
      (volume.restrict (reflectShift L '' U)) := by
    have h1 := hmp.restrict_preimage_emb hme (reflectShift L '' U)
    rwa [hpre] at h1
  have hloc : ∀ {hfn : PlaneCoord → ℝ}, LocallyIntegrableOn hfn (reflectShift L '' U) volume →
      LocallyIntegrableOn (fun y => hfn (reflectShift L y)) U volume := by
    intro hfn hfn_loc x hx
    obtain ⟨s, hs, hsint⟩ := hfn_loc (reflectShift L x) (Set.mem_image_of_mem _ hx)
    refine ⟨reflectShift L ⁻¹' s, ?_, (hmp.integrableOn_comp_preimage hme).2 hsint⟩
    exact (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((reflectShift_continuous L).continuousAt.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun y hy => Set.mem_image_of_mem _ hy)) hs
  have hloc_f := hloc h.1
  have hloc_g : LocallyIntegrableOn
      (fun y => (if d = 1 then -1 else 1) * g (reflectShift L y)) U volume := fun x hx =>
    let ⟨s, hs, hint⟩ := hloc h.2.1 x hx
    ⟨s, hs, hint.const_mul _⟩
  refine ⟨hloc_f, hloc_g, fun φ hφ => ?_⟩
  let ψ : PlaneCoord → ℝ := fun z => φ (reflectShift L z)
  have hR_cd : ContDiff ℝ ∞ (reflectShift L) := by
    rw [reflectShift_eq_comp]
    exact (contDiff_id.add contDiff_const).comp
      (ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.reflIso false).contDiff
  let hR_homeo : Homeomorph PlaneCoord PlaneCoord :=
    { toFun := reflectShift L
      invFun := reflectShift L
      left_inv := reflectShift_invol L
      right_inv := reflectShift_invol L
      continuous_toFun := reflectShift_continuous L
      continuous_invFun := reflectShift_continuous L }
  have hts : tsupport ψ ⊆ reflectShift L '' tsupport φ := by
    have hsub : Function.support ψ ⊆ reflectShift L '' Function.support φ := by
      intro z hz
      exact ⟨reflectShift L z, hz, reflectShift_invol L z⟩
    have hcl : IsClosed (reflectShift L '' tsupport φ) := by
      have hcoe : (hR_homeo : PlaneCoord → PlaneCoord) = reflectShift L := rfl
      rw [← hcoe]
      exact hR_homeo.isClosedMap (tsupport φ) isClosed_closure
    exact closure_minimal (hsub.trans (Set.image_subset _ subset_closure)) hcl
  have hψ : IsChartTestFunction (reflectShift L '' U) ψ :=
    ⟨fun m => (hφ.1 m).comp (hR_cd.of_le (by exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤) :
        (m : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))),
      (hφ.2.1.image (reflectShift_continuous L)).of_isClosed_subset isClosed_closure hts,
      hts.trans (Set.image_subset _ hφ.2.2)⟩
  have hfd_R : ∀ z : PlaneCoord,
      fderiv ℝ (reflectShift L) z (planeDir d) = (if d = 1 then (-1 : ℝ) else 1) • planeDir d := by
    intro z
    let reflLin : PlaneCoord →L[ℝ] PlaneCoord :=
      (ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.reflIso false).toContinuousLinearMap
    have hhas : HasFDerivAt (reflectShift L) reflLin z := by
      rw [reflectShift_eq_comp]
      exact ((hasFDerivAt_id _).add_const (!₂[0, 2 * L] : PlaneCoord)).comp z reflLin.hasFDerivAt
    rw [hhas.fderiv]
    fin_cases d
    · ext i; fin_cases i <;>
        simp [reflLin, ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.reflIso,
          Tube.refl1, planeDir]
    · ext i; fin_cases i <;>
        simp [reflLin, ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.reflIso,
          Tube.refl1, planeDir]
  have hderiv : ∀ y : PlaneCoord,
      fderiv ℝ ψ (reflectShift L y) (planeDir d) =
        (if d = 1 then (-1 : ℝ) else 1) * fderiv ℝ φ y (planeDir d) := by
    intro y
    have h1 : HasFDerivAt (reflectShift L) (fderiv ℝ (reflectShift L) (reflectShift L y)) (reflectShift L y) :=
      (hR_cd.differentiable (by simp) _).hasFDerivAt
    have h2 : HasFDerivAt φ (fderiv ℝ φ y) (reflectShift L (reflectShift L y)) := by
      rw [reflectShift_invol L y]
      exact ((hφ.1 1).differentiable le_rfl y).hasFDerivAt
    change fderiv ℝ (φ ∘ reflectShift L) (reflectShift L y) (planeDir d) = _
    rw [(h2.comp (reflectShift L y) h1).fderiv]
    simp only [ContinuousLinearMap.comp_apply, hfd_R, _root_.map_smul, smul_eq_mul]
  have h1 := hres.integral_comp hme (fun z => f z * fderiv ℝ ψ z (planeDir d))
  have h2 := hres.integral_comp hme (fun z => g z * ψ z)
  simp only [Function.comp_apply] at h1 h2
  have hψ_val : ∀ y, ψ (reflectShift L y) = φ y := fun y => by
    dsimp only [ψ]; rw [reflectShift_invol L y]
  have hlhs : (∫ y in U, f (reflectShift L y) * fderiv ℝ φ y (planeDir d)) =
      (if d = 1 then (-1 : ℝ) else 1) * ∫ z in reflectShift L '' U, f z * fderiv ℝ ψ z (planeDir d) := by
    rw [← h1, ← integral_mul_left]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    rw [hderiv y]
    split_ifs <;> ring
  have hrhs : (∫ y in U, ((if d = 1 then (-1 : ℝ) else 1) * g (reflectShift L y)) * φ y) =
      (if d = 1 then (-1 : ℝ) else 1) * ∫ z in reflectShift L '' U, g z * ψ z := by
    rw [← h2, ← integral_mul_left]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    rw [hψ_val y]; ring
  rw [hlhs, hrhs, h.2.2 ψ hψ, mul_neg]

private lemma chartWeakDerivMulti_comp_reflectShift (L : ℝ) {U : Set PlaneCoord} :
    ∀ (a b : ℕ) {f g : PlaneCoord → ℝ},
      chartWeakDerivMulti (reflectShift L '' U) (a, b) f g →
      chartWeakDerivMulti U (a, b) (fun y => f (reflectShift L y))
        (fun y => (-1 : ℝ) ^ b * g (reflectShift L y))
  | 0, 0, f, g, h => by
    have hmp := reflectShift_measurePreserving L
    have hme := reflectShift_measurableEmbedding L
    have hinj : Function.Injective (reflectShift L) :=
      Function.LeftInverse.injective (reflectShift_invol L)
    have hres : MeasurePreserving (reflectShift L) (volume.restrict U)
        (volume.restrict (reflectShift L '' U)) := by
      have h1 := hmp.restrict_preimage_emb hme (reflectShift L '' U)
      rwa [Set.preimage_image_eq U hinj] at h1
    filter_upwards [hres.quasiMeasurePreserving.ae h] with y hy
    simp [hy]
  | 0, b + 1, f, g, ⟨k, hk, hd⟩ => by
    refine ⟨fun y => (-1 : ℝ) ^ b * k (reflectShift L y),
      chartWeakDerivMulti_comp_reflectShift L 0 b hk, ?_⟩
    have hd1 := chartWeakDeriv_comp_reflectShift L 1 hd
    simp only [↓reduceIte] at hd1
    have hd2 := chartWeakDeriv_smul' ((-1 : ℝ) ^ b) hd1
    refine weakDeriv_congr_both'' EventuallyEq.rfl
      (Filter.EventuallyEq.of_eq (funext fun y => by rw [pow_succ]; ring)) hd2
  | a + 1, b, f, g, ⟨k, hk, hd⟩ => by
    refine ⟨fun y => (-1 : ℝ) ^ b * k (reflectShift L y),
      chartWeakDerivMulti_comp_reflectShift L a b hk, ?_⟩
    have hd0 := chartWeakDeriv_comp_reflectShift L 0 hd
    simp only [show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte, one_mul] at hd0
    exact chartWeakDeriv_smul' ((-1 : ℝ) ^ b) hd0

private lemma floerTailNorm_reflectShift_cutoff_le {n m : ℕ} {δ N M₁ M₂ N_src L B : ℝ}
    (hδ : 0 ≤ δ) (hNM₁ : N < M₁) (hM : M₁ + 1 ≤ M₂) (hL : M₂ + 1 + N_src ≤ 2 * L) (hB : 0 ≤ B)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφ0 : ∀ t : ℝ, t ≤ M₁ + 1 / 2 ∨ M₂ ≤ t → φ t = 0)
    (hφB : ∀ j ≤ m, ∀ t : ℝ, |iteratedDeriv j φ t| ≤ B)
    {f : PlaneCoord → Fin n → ℝ} (hf : IsFloerTail m δ N_src f) :
    IsFloerTail m δ N (fun y => φ (y 1) • f (reflectShift L y)) ∧
      floerTailNorm m δ N (fun y => φ (y 1) • f (reflectShift L y)) ≤
        tailCutoffConst m B * Real.exp (2 * δ * (M₂ - L)) * floerTailNorm m δ N_src f := by
  obtain ⟨G, hG, hfin⟩ := hf
  let U : Set PlaneCoord := {y : PlaneCoord | M₁ < y 1 ∧ y 1 < M₂ + 1}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).inter
      (isOpen_lt (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous continuous_const)
  have hRU_sub : reflectShift L '' U ⊆ endStrip N_src := by
    rintro _ ⟨y, hy, rfl⟩
    show N_src < (reflectShift L y) 1
    rw [reflectShift_one]; linarith [hy.2]
  have hRU_open : IsOpen (reflectShift L '' U) := by
    have hpre : reflectShift L '' U = reflectShift L ⁻¹' U := by
      ext z; constructor
      · rintro ⟨y, hy, rfl⟩; simpa [reflectShift_invol] using hy
      · intro hz; exact ⟨reflectShift L z, hz, reflectShift_invol L z⟩
    rw [hpre]; exact hU_open.preimage (reflectShift_continuous L)
  have hmem : ∀ a b : ℕ, a + b ≤ m → (a, b) ∈ chartMultiIndices m := fun a b hab => by
    simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
  let G_R : Fin n → ℕ × ℕ → PlaneCoord → ℝ := fun i ab y =>
    (-1 : ℝ) ^ ab.2 * G i ab (reflectShift L y)
  let H : Fin n → ℕ × ℕ → PlaneCoord → ℝ := fun i ab y =>
    ∑ j ∈ Finset.range (ab.2 + 1),
      (Nat.choose ab.2 j : ℝ) * iteratedDeriv j φ (y 1) * G_R i (ab.1, ab.2 - j) y
  have hS0_open : IsOpen {t : ℝ | t < M₁ + 1 / 2 ∨ M₂ < t} := isOpen_Iio.union isOpen_Ioi
  have hφ_iter0 : ∀ j t, (t < M₁ + 1 / 2 ∨ M₂ < t) → iteratedDeriv j φ t = 0 := fun j t ht =>
    iterDeriv_eq_zero_of_eq_zero_on hS0_open
      (fun s hs => hφ0 s (hs.imp le_of_lt le_of_lt)) j t ht
  have hH_zero : ∀ i ab y, (y 1 < M₁ + 1 / 2 ∨ M₂ < y 1) → H i ab y = 0 := fun i ab y hy =>
    Finset.sum_eq_zero fun j _ => by rw [hφ_iter0 j (y 1) hy, mul_zero, zero_mul]
  have hq_zero : ∀ i y, (y 1 < M₁ + 1 / 2 ∨ M₂ < y 1) → φ (y 1) * f (reflectShift L y) i = 0 :=
    fun i y hy => by rw [hφ0 (y 1) (hy.imp le_of_lt le_of_lt), zero_mul]
  have hHU : ∀ i, ∀ ab ∈ chartMultiIndices m,
      chartWeakDerivMulti U ab (fun y => φ (y 1) * f (reflectShift L y) i) (H i ab) := by
    intro i
    refine chartWeakDerivMulti_leibniz_1d hU_open (fun ab hab => ?_) hφ
    rcases ab with ⟨a, b⟩
    exact chartWeakDerivMulti_comp_reflectShift L a b
      (ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap.word_restrict
        hRU_open (isOpen_endStrip' N_src) hRU_sub _ _ _ (hG i (a, b) hab).1)
  have hresU : MeasurePreserving (reflectShift L) (volume.restrict U)
      (volume.restrict (reflectShift L '' U)) := by
    have hinj : Function.Injective (reflectShift L) :=
      Function.LeftInverse.injective (reflectShift_invol L)
    have h1 := (reflectShift_measurePreserving L).restrict_preimage_emb
      (reflectShift_measurableEmbedding L) (reflectShift L '' U)
    rwa [Set.preimage_image_eq U hinj] at h1
  have hH_jet : FloerTailJet m N (fun y => φ (y 1) • f (reflectShift L y)) H := by
    intro i ab hab
    rcases ab with ⟨a, b⟩
    have hab_le : a + b ≤ m := by
      simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
      exact hab.2
    refine ⟨?_, ?_, ?_⟩
    · have hwd : ∀ a' b' : ℕ, a' + b' ≤ m →
          chartWeakDerivMulti (endStrip N) (a', b')
            (fun y => φ (y 1) * f (reflectShift L y) i) (H i (a', b')) := by
        intro a'
        induction a' with
        | zero =>
          intro b'
          induction b' with
          | zero =>
            intro _
            have h00U : (fun y => φ (y 1) * f (reflectShift L y) i) =ᵐ[volume.restrict U] H i (0, 0) :=
              hHU i (0, 0) (hmem 0 0 (Nat.zero_le m))
            have h00_ae := (ae_restrict_iff' hU_open.measurableSet).1 h00U
            refine (ae_restrict_iff' (isOpen_endStrip' N).measurableSet).2 ?_
            filter_upwards [h00_ae, compl_mem_ae_iff.2 (volume_line_eq_zero (M₁ + 1 / 2)),
              compl_mem_ae_iff.2 (volume_line_eq_zero M₂)] with y hy hy1 hy2 _
            by_cases hin : M₁ + 1 / 2 < y 1 ∧ y 1 < M₂
            · exact hy ⟨by linarith, by linarith⟩
            · have hout : y 1 < M₁ + 1 / 2 ∨ M₂ < y 1 := by
                rcases lt_or_gt_of_ne (show y 1 ≠ M₁ + 1 / 2 from hy1) with h | h
                · exact Or.inl h
                · rcases lt_or_gt_of_ne (show y 1 ≠ M₂ from hy2) with h' | h'
                  · exact False.elim (hin ⟨h, h'⟩)
                  · exact Or.inr h'
              rw [hq_zero i y hout, hH_zero i (0, 0) y hout]
          | succ b' ihb =>
            intro hb'
            change ∃ k, chartWeakDerivMulti (endStrip N) (0, b')
              (fun y => φ (y 1) * f (reflectShift L y) i) k ∧
              chartWeakDeriv (endStrip N) (planeDir 1) k (H i (0, b' + 1))
            refine ⟨H i (0, b'), ihb (by omega), ?_⟩
            have hstepU : chartWeakDeriv U (planeDir 1) (H i (0, b')) (H i (0, b' + 1)) := by
              obtain ⟨k, hk, hd⟩ := hHU i (0, b' + 1) (hmem 0 (b' + 1) hb')
              have hae := ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap.word_unique
                hU_open (chartDirectionWord (0, b')) _ k (H i (0, b')) hk (hHU i (0, b') (hmem 0 b' (by omega)))
              exact weakDeriv_congr_both'' hae EventuallyEq.rfl hd
            exact chartWeakDeriv_extend_zero_band hNM₁ hM hstepU fun y hy =>
              ⟨hH_zero i (0, b') y hy, hH_zero i (0, b' + 1) y hy⟩
        | succ a' iha =>
          intro b' hab'
          change ∃ k, chartWeakDerivMulti (endStrip N) (a', b')
            (fun y => φ (y 1) * f (reflectShift L y) i) k ∧
            chartWeakDeriv (endStrip N) (planeDir 0) k (H i (a' + 1, b'))
          refine ⟨H i (a', b'), iha b' (by omega), ?_⟩
          have hstepU : chartWeakDeriv U (planeDir 0) (H i (a', b')) (H i (a' + 1, b')) := by
            obtain ⟨k, hk, hd⟩ := hHU i (a' + 1, b') (hmem (a' + 1) b' hab')
            have hae := ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap.word_unique
              hU_open (chartDirectionWord (a', b')) _ k (H i (a', b')) hk (hHU i (a', b') (hmem a' b' (by omega)))
            exact weakDeriv_congr_both'' hae EventuallyEq.rfl hd
          exact chartWeakDeriv_extend_zero_band hNM₁ hM hstepU fun y hy =>
            ⟨hH_zero i (a', b') y hy, hH_zero i (a' + 1, b') y hy⟩
      exact hwd a b hab_le
    · -- Periodicity
      intro y
      have h1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir]
      have hR : reflectShift L (y + planeDir 0) = reflectShift L y + planeDir 0 := by
        ext j; fin_cases j <;> simp [reflectShift, planeDir]
      dsimp only [H, G_R]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjb : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [h1, hR, (hG i (a, b - j) (hmem a (b - j) (by omega))).2.1 (reflectShift L y)]
    · -- `AEStronglyMeasurable`
      have hmU : AEStronglyMeasurable (H i (a, b)) (volume.restrict U) := by
        refine Finset.aestronglyMeasurable_sum _ fun j hj => ?_
        have hjb : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hc : Continuous (fun y : PlaneCoord =>
            (Nat.choose b j : ℝ) * iteratedDeriv j φ (y 1) * (-1 : ℝ) ^ (b - j)) :=
          (continuous_const.mul ((contDiff_iteratedDeriv_infty'' hφ j).continuous.comp
            (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous)).mul continuous_const
        have hmG : AEStronglyMeasurable (fun y => G i (a, b - j) (reflectShift L y)) (volume.restrict U) :=
          ((hG i (a, b - j) (hmem a (b - j) (by omega))).2.2.mono_measure
            (Measure.restrict_mono hRU_sub le_rfl)).comp_measurePreserving hresU
        have hmul := hc.aestronglyMeasurable.mul hmG
        exact hmul.congr (Filter.Eventually.of_forall fun y => by
          simp only [Pi.mul_apply]; dsimp only [G_R]; ring)
      have hm_ind : AEStronglyMeasurable (U.indicator (H i (a, b))) (volume.restrict (endStrip N)) :=
        (aestronglyMeasurable_indicator_iff hU_open.measurableSet).mpr
          (hmU.mono_measure (by
            rw [Measure.restrict_restrict hU_open.measurableSet]
            exact Measure.restrict_mono Set.inter_subset_left le_rfl))
      refine hm_ind.congr (ae_restrict_of_ae ?_)
      filter_upwards [compl_mem_ae_iff.2 (volume_line_eq_zero (M₁ + 1 / 2)),
        compl_mem_ae_iff.2 (volume_line_eq_zero M₂)] with y hy1 hy2
      by_cases hin : M₁ + 1 / 2 < y 1 ∧ y 1 < M₂
      · exact Set.indicator_of_mem (s := U) ⟨by linarith, by linarith⟩ _
      · have hout : y 1 < M₁ + 1 / 2 ∨ M₂ < y 1 := by
          rcases lt_or_gt_of_ne (show y 1 ≠ M₁ + 1 / 2 from hy1) with h | h
          · exact Or.inl h
          · rcases lt_or_gt_of_ne (show y 1 ≠ M₂ from hy2) with h' | h'
            · exact False.elim (hin ⟨h, h'⟩)
            · exact Or.inr h'
        by_cases hyU : y ∈ U
        · rw [Set.indicator_of_mem hyU]
        · rw [Set.indicator_of_not_mem hyU, hH_zero i (a, b) y hout]
  -- Bound `floerTailJetPow m δ N H` using `exp (2 δ y₁) ≤ exp (4 δ (M₂ - L)) * exp (2 δ (2L - y₁))`
  let Bset : Set PlaneCoord := endPeriod N ∩ U
  have hBset_m : MeasurableSet Bset := (measurableSet_endPeriod' N).inter hU_open.measurableSet
  have hBset_img : reflectShift L '' Bset ⊆ endPeriod N_src := by
    rintro _ ⟨y, ⟨hyP, hyU⟩, rfl⟩
    exact ⟨by rw [reflectShift_zero]; exact hyP.1,
           by rw [reflectShift_zero]; exact hyP.2.1,
           by rw [reflectShift_one]; linarith [hyU.2]⟩
  have hresB : MeasurePreserving (reflectShift L) (volume.restrict Bset)
      (volume.restrict (reflectShift L '' Bset)) := by
    have hinj : Function.Injective (reflectShift L) :=
      Function.LeftInverse.injective (reflectShift_invol L)
    have h1 := (reflectShift_measurePreserving L).restrict_preimage_emb
      (reflectShift_measurableEmbedding L) (reflectShift L '' Bset)
    rwa [Set.preimage_image_eq Bset hinj] at h1
  set Efac : ℝ := Real.exp (4 * δ * (M₂ - L))
  have hEfac_pos : 0 < Efac := Real.exp_pos _
  have hC_nn : 0 ≤ tailCutoffConst m B := tailCutoffConst_nonneg m hB
  have hpow_le : floerTailJetPow m δ N H ≤
      ENNReal.ofReal ((tailCutoffConst m B) ^ 2 * Efac) * floerTailJetPow m δ N_src G := by
    unfold floerTailJetPow
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    set S_i : ℝ≥0∞ := ∑ ab' ∈ chartMultiIndices m,
      ∫⁻ z in endPeriod N_src, ENNReal.ofReal ((G i ab' z) ^ 2 * Real.exp (2 * δ * z 1))
    have hterm_le : ∀ ab ∈ chartMultiIndices m,
        ∫⁻ y in endPeriod N, ENNReal.ofReal ((H i ab y) ^ 2 * Real.exp (2 * δ * y 1)) ≤
          ENNReal.ofReal (((m + 1 : ℝ) * (m + 1 : ℝ)) * ((2 ^ m : ℝ) * B) ^ 2 * Efac) * S_i := by
      intro ab hab
      rcases ab with ⟨a, b⟩
      have hab_le : a + b ≤ m := by
        simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
        exact hab.2
      have hpw : ∀ᵐ y ∂(volume.restrict (endPeriod N)),
          ENNReal.ofReal ((H i (a, b) y) ^ 2 * Real.exp (2 * δ * y 1)) ≤
            ∑ j ∈ Finset.range (b + 1),
              ENNReal.ofReal ((m + 1 : ℝ) * ((2 ^ m : ℝ) * B) ^ 2 * Efac) *
                Bset.indicator
                  (fun z => ENNReal.ofReal ((G i (a, b - j) (reflectShift L z)) ^ 2 *
                    Real.exp (2 * δ * (reflectShift L z) 1))) y := by
        filter_upwards [ae_restrict_mem (measurableSet_endPeriod' N),
          ae_restrict_of_ae (compl_mem_ae_iff.2 (volume_line_eq_zero (M₁ + 1 / 2))),
          ae_restrict_of_ae (compl_mem_ae_iff.2 (volume_line_eq_zero M₂))] with y hyP hy1 hy2
        by_cases hin : M₁ + 1 / 2 < y 1 ∧ y 1 < M₂
        · have hyB : y ∈ Bset := ⟨hyP, ⟨by linarith, by linarith⟩⟩
          have hcs := finset_sum_sq_le_card_mul_sum_sq (Finset.range (b + 1))
            (fun j => (Nat.choose b j : ℝ) * iteratedDeriv j φ (y 1) * G_R i (a, b - j) y)
          rw [Finset.card_range] at hcs
          have hstep : (H i (a, b) y) ^ 2 ≤
              (m + 1 : ℝ) * ((2 ^ m : ℝ) * B) ^ 2 *
                ∑ j ∈ Finset.range (b + 1), (G i (a, b - j) (reflectShift L y)) ^ 2 := by
            have hb_le : ((b + 1 : ℕ) : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast (by omega : b + 1 ≤ m + 1)
            have hsum_le : ∑ j ∈ Finset.range (b + 1),
                ((Nat.choose b j : ℝ) * iteratedDeriv j φ (y 1) * G_R i (a, b - j) y) ^ 2 ≤
                ((2 ^ m : ℝ) * B) ^ 2 *
                  ∑ j ∈ Finset.range (b + 1), (G i (a, b - j) (reflectShift L y)) ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun j hj => ?_
              have hjb : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              have hch : (Nat.choose b j : ℝ) ≤ (2 ^ m : ℝ) := by
                have h1 : Nat.choose b j ≤ 2 ^ b := by
                  calc Nat.choose b j ≤ ∑ k ∈ Finset.range (b + 1), Nat.choose b k :=
                        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
                    _ = 2 ^ b := Nat.sum_range_choose b
                exact_mod_cast h1.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
              have hder : |iteratedDeriv j φ (y 1)| ≤ B := hφB j (by omega) (y 1)
              have hprod : |(Nat.choose b j : ℝ) * iteratedDeriv j φ (y 1)| ≤ (2 ^ m : ℝ) * B := by
                rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
                exact mul_le_mul hch hder (abs_nonneg _) (by positivity)
              have hsq : ((Nat.choose b j : ℝ) * iteratedDeriv j φ (y 1)) ^ 2 ≤
                  ((2 ^ m : ℝ) * B) ^ 2 := by
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hprod 2
              have hGR_sq : (G_R i (a, b - j) y) ^ 2 = (G i (a, b - j) (reflectShift L y)) ^ 2 := by
                dsimp only [G_R]; rw [mul_pow, ← pow_mul, mul_comm (b - j) 2, pow_mul]; norm_num
              have hmul : ((Nat.choose b j : ℝ) * iteratedDeriv j φ (y 1) * G_R i (a, b - j) y) ^ 2 =
                  ((Nat.choose b j : ℝ) * iteratedDeriv j φ (y 1)) ^ 2 * (G_R i (a, b - j) y) ^ 2 := by ring
              rw [hmul, hGR_sq]
              exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
            calc (H i (a, b) y) ^ 2
                ≤ ((b + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range (b + 1),
                    ((Nat.choose b j : ℝ) * iteratedDeriv j φ (y 1) * G_R i (a, b - j) y) ^ 2 := hcs
              _ ≤ (m + 1 : ℝ) * (((2 ^ m : ℝ) * B) ^ 2 *
                    ∑ j ∈ Finset.range (b + 1), (G i (a, b - j) (reflectShift L y)) ^ 2) :=
                  mul_le_mul hb_le hsum_le (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
              _ = (m + 1 : ℝ) * ((2 ^ m : ℝ) * B) ^ 2 *
                    ∑ j ∈ Finset.range (b + 1), (G i (a, b - j) (reflectShift L y)) ^ 2 := by ring
          have hexp_le : Real.exp (2 * δ * y 1) ≤ Efac * Real.exp (2 * δ * (reflectShift L y) 1) := by
            dsimp only [Efac]
            rw [← Real.exp_add, reflectShift_one]
            exact Real.exp_le_exp.mpr (by nlinarith [hin.2])
          have hreal : (H i (a, b) y) ^ 2 * Real.exp (2 * δ * y 1) ≤
              ∑ j ∈ Finset.range (b + 1),
                ((m + 1 : ℝ) * ((2 ^ m : ℝ) * B) ^ 2 * Efac) *
                  ((G i (a, b - j) (reflectShift L y)) ^ 2 * Real.exp (2 * δ * (reflectShift L y) 1)) := by
            calc (H i (a, b) y) ^ 2 * Real.exp (2 * δ * y 1)
                ≤ ((m + 1 : ℝ) * ((2 ^ m : ℝ) * B) ^ 2 *
                    ∑ j ∈ Finset.range (b + 1), (G i (a, b - j) (reflectShift L y)) ^ 2) *
                    (Efac * Real.exp (2 * δ * (reflectShift L y) 1)) :=
                  mul_le_mul hstep hexp_le (Real.exp_pos _).le (by positivity)
              _ = ∑ j ∈ Finset.range (b + 1),
                    ((m + 1 : ℝ) * ((2 ^ m : ℝ) * B) ^ 2 * Efac) *
                      ((G i (a, b - j) (reflectShift L y)) ^ 2 *
                        Real.exp (2 * δ * (reflectShift L y) 1)) := by
                  have hdist : ∀ c d e : ℝ, (c * (∑ j ∈ Finset.range (b + 1),
                      (G i (a, b - j) (reflectShift L y)) ^ 2)) * (d * e) =
                      ∑ j ∈ Finset.range (b + 1), c * d * ((G i (a, b - j) (reflectShift L y)) ^ 2 * e) := by
                    intro c d e; rw [Finset.mul_sum, Finset.sum_mul]
                    exact Finset.sum_congr rfl fun _ _ => by ring
                  exact hdist _ _ _
          calc ENNReal.ofReal ((H i (a, b) y) ^ 2 * Real.exp (2 * δ * y 1))
              ≤ ENNReal.ofReal (∑ j ∈ Finset.range (b + 1),
                  ((m + 1 : ℝ) * ((2 ^ m : ℝ) * B) ^ 2 * Efac) *
                    ((G i (a, b - j) (reflectShift L y)) ^ 2 *
                      Real.exp (2 * δ * (reflectShift L y) 1))) := ENNReal.ofReal_le_ofReal hreal
            _ = ∑ j ∈ Finset.range (b + 1),
                  ENNReal.ofReal (((m + 1 : ℝ) * ((2 ^ m : ℝ) * B) ^ 2 * Efac) *
                    ((G i (a, b - j) (reflectShift L y)) ^ 2 *
                      Real.exp (2 * δ * (reflectShift L y) 1))) :=
                ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity
            _ = ∑ j ∈ Finset.range (b + 1),
                  ENNReal.ofReal ((m + 1 : ℝ) * ((2 ^ m : ℝ) * B) ^ 2 * Efac) *
                    Bset.indicator
                      (fun z => ENNReal.ofReal ((G i (a, b - j) (reflectShift L z)) ^ 2 *
                        Real.exp (2 * δ * (reflectShift L z) 1))) y := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Set.indicator_of_mem hyB, ENNReal.ofReal_mul (by positivity)]
        · have hout : y 1 < M₁ + 1 / 2 ∨ M₂ < y 1 := by
            rcases lt_or_gt_of_ne (show y 1 ≠ M₁ + 1 / 2 from hy1) with h | h
            · exact Or.inl h
            · rcases lt_or_gt_of_ne (show y 1 ≠ M₂ from hy2) with h' | h'
              · exact False.elim (hin ⟨h, h'⟩)
              · exact Or.inr h'
          rw [hH_zero i (a, b) y hout, zero_pow two_ne_zero, zero_mul, ENNReal.ofReal_zero]
          exact zero_le _
      calc ∫⁻ y in endPeriod N, ENNReal.ofReal ((H i (a, b) y) ^ 2 * Real.exp (2 * δ * y 1))
          ≤ ∫⁻ y in endPeriod N, ∑ j ∈ Finset.range (b + 1),
              ENNReal.ofReal ((m + 1 : ℝ) * ((2 ^ m : ℝ) * B) ^ 2 * Efac) *
                Bset.indicator
                  (fun z => ENNReal.ofReal ((G i (a, b - j) (reflectShift L z)) ^ 2 *
                    Real.exp (2 * δ * (reflectShift L z) 1))) y := lintegral_mono_ae hpw
        _ = ∑ j ∈ Finset.range (b + 1),
              ENNReal.ofReal ((m + 1 : ℝ) * ((2 ^ m : ℝ) * B) ^ 2 * Efac) *
                ∫⁻ y in Bset, ENNReal.ofReal ((G i (a, b - j) (reflectShift L y)) ^ 2 *
                  Real.exp (2 * δ * (reflectShift L y) 1)) := by
            rw [lintegral_finset_sum' _ (fun j hj => ?_)]
            · refine Finset.sum_congr rfl fun j _ => ?_
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
                lintegral_indicator hBset_m, Measure.restrict_restrict hBset_m,
                Set.inter_eq_self_of_subset_left inter_subset_left]
            · have hjb : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              have hmG : AEMeasurable (fun y => G i (a, b - j) (reflectShift L y)) (volume.restrict Bset) :=
                (((hG i (a, b - j) (hmem a (b - j) (by omega))).2.2.mono_measure
                  (Measure.restrict_mono hRU_sub le_rfl)).comp_measurePreserving hresU).aemeasurable.mono_measure
                  (Measure.restrict_mono inter_subset_right le_rfl)
              have hm_in : AEMeasurable
                  (fun z : PlaneCoord => ENNReal.ofReal ((G i (a, b - j) (reflectShift L z)) ^ 2 *
                    Real.exp (2 * δ * (reflectShift L z) 1))) (volume.restrict Bset) :=
                ((hmG.pow_const 2).mul
                  ((Real.continuous_exp.comp (continuous_const.mul
                    ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.comp
                      (reflectShift_continuous L)))).measurable.aemeasurable)).ennreal_ofReal
              exact ((aemeasurable_indicator_iff hBset_m).mpr
                (hm_in.mono_measure (by
                  rw [Measure.restrict_restrict hBset_m]
                  exact Measure.restrict_mono Set.inter_subset_left le_rfl))).const_mul _
        _ ≤ ∑ _j ∈ Finset.range (b + 1),
              ENNReal.ofReal ((m + 1 : ℝ) * ((2 ^ m : ℝ) * B) ^ 2 * Efac) * S_i := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hjb : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            refine mul_le_mul_left' ?_ _
            have hchg := hresB.lintegral_comp_emb (reflectShift_measurableEmbedding L)
              (fun z => ENNReal.ofReal ((G i (a, b - j) z) ^ 2 * Real.exp (2 * δ * z 1)))
            rw [hchg]
            exact (lintegral_mono_set hBset_img).trans
              (Finset.single_le_sum
                (f := fun ab' => ∫⁻ z in endPeriod N_src, ENNReal.ofReal ((G i ab' z) ^ 2 * Real.exp (2 * δ * z 1)))
                (fun _ _ => zero_le _) (hmem a (b - j) (by omega)))
        _ = ((b + 1 : ℕ) : ℝ≥0∞) *
              (ENNReal.ofReal ((m + 1 : ℝ) * ((2 ^ m : ℝ) * B) ^ 2 * Efac) * S_i) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ENNReal.ofReal (((m + 1 : ℝ) * (m + 1 : ℝ)) * ((2 ^ m : ℝ) * B) ^ 2 * Efac) * S_i := by
            rw [← mul_assoc]
            refine mul_le_mul_right' ?_ S_i
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hb_le : ((b + 1 : ℕ) : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast (by omega : b + 1 ≤ m + 1)
            calc ((b + 1 : ℕ) : ℝ) * ((m + 1 : ℝ) * ((2 ^ m : ℝ) * B) ^ 2 * Efac)
                ≤ (m + 1 : ℝ) * ((m + 1 : ℝ) * ((2 ^ m : ℝ) * B) ^ 2 * Efac) :=
                  mul_le_mul_of_nonneg_right hb_le (by positivity)
              _ = ((m + 1 : ℝ) * (m + 1 : ℝ)) * ((2 ^ m : ℝ) * B) ^ 2 * Efac := by ring
    calc ∑ ab ∈ chartMultiIndices m,
            ∫⁻ y in endPeriod N, ENNReal.ofReal ((H i ab y) ^ 2 * Real.exp (2 * δ * y 1))
        ≤ ∑ _ab ∈ chartMultiIndices m,
            ENNReal.ofReal (((m + 1 : ℝ) * (m + 1 : ℝ)) * ((2 ^ m : ℝ) * B) ^ 2 * Efac) * S_i :=
          Finset.sum_le_sum hterm_le
      _ = ((chartMultiIndices m).card : ℝ≥0∞) *
            (ENNReal.ofReal (((m + 1 : ℝ) * (m + 1 : ℝ)) * ((2 ^ m : ℝ) * B) ^ 2 * Efac) * S_i) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ENNReal.ofReal ((tailCutoffConst m B) ^ 2 * Efac) * S_i := by
          rw [← mul_assoc]
          refine mul_le_mul_right' ?_ S_i
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hcard : (1 : ℝ) ≤ ((chartMultiIndices m).card : ℝ) := by
            have hne : (0, 0) ∈ chartMultiIndices m := hmem 0 0 (Nat.zero_le m)
            exact_mod_cast Finset.card_pos.mpr ⟨(0, 0), hne⟩
          have hcard_sq : ((chartMultiIndices m).card : ℝ) ≤ ((chartMultiIndices m).card : ℝ) ^ 2 := by
            nlinarith
          unfold tailCutoffConst
          calc ((chartMultiIndices m).card : ℝ) * (((m + 1 : ℝ) * (m + 1 : ℝ)) * ((2 ^ m : ℝ) * B) ^ 2 * Efac)
              ≤ ((chartMultiIndices m).card : ℝ) ^ 2 * (((m + 1 : ℝ) * (m + 1 : ℝ)) * ((2 ^ m : ℝ) * B) ^ 2 * Efac) :=
                mul_le_mul_of_nonneg_right hcard_sq (by positivity)
            _ = ((m + 1 : ℝ) * ((chartMultiIndices m).card : ℝ) * (2 ^ m : ℝ) * B) ^ 2 * Efac := by ring
  have hfinH : floerTailJetPow m δ N H < ⊤ :=
    lt_of_le_of_lt hpow_le (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)
  refine ⟨⟨H, hH_jet, hfinH⟩, ?_⟩
  rw [floerTailNorm_eq_jet hH_jet, floerTailNorm_eq_jet hG]
  have hfac_eq : (tailCutoffConst m B * Real.exp (2 * δ * (M₂ - L))) ^ 2 =
      (tailCutoffConst m B) ^ 2 * Efac := by
    dsimp only [Efac]; rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
  have hfac_nn : 0 ≤ tailCutoffConst m B * Real.exp (2 * δ * (M₂ - L)) :=
    mul_nonneg hC_nn (Real.exp_pos _).le
  have hrpow : (floerTailJetPow m δ N H) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (tailCutoffConst m B * Real.exp (2 * δ * (M₂ - L))) *
        (floerTailJetPow m δ N_src G) ^ (1 / 2 : ℝ) := by
    calc (floerTailJetPow m δ N H) ^ (1 / 2 : ℝ)
        ≤ (ENNReal.ofReal ((tailCutoffConst m B) ^ 2 * Efac) *
            floerTailJetPow m δ N_src G) ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow hpow_le (by norm_num)
      _ = (ENNReal.ofReal ((tailCutoffConst m B * Real.exp (2 * δ * (M₂ - L))) ^ 2)) ^ (1 / 2 : ℝ) *
            (floerTailJetPow m δ N_src G) ^ (1 / 2 : ℝ) := by
          rw [hfac_eq, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
      _ = ENNReal.ofReal (tailCutoffConst m B * Real.exp (2 * δ * (M₂ - L))) *
            (floerTailJetPow m δ N_src G) ^ (1 / 2 : ℝ) := by
          congr 1
          rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), ← Real.rpow_natCast,
            ← Real.rpow_mul hfac_nn]
          norm_num
  have hne : ENNReal.ofReal (tailCutoffConst m B * Real.exp (2 * δ * (M₂ - L))) *
      (floerTailJetPow m δ N_src G) ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hfin.ne).ne
  calc ((floerTailJetPow m δ N H) ^ (1 / 2 : ℝ)).toReal
      ≤ (ENNReal.ofReal (tailCutoffConst m B * Real.exp (2 * δ * (M₂ - L))) *
          (floerTailJetPow m δ N_src G) ^ (1 / 2 : ℝ)).toReal := ENNReal.toReal_mono hne hrpow
    _ = tailCutoffConst m B * Real.exp (2 * δ * (M₂ - L)) *
          ((floerTailJetPow m δ N_src G) ^ (1 / 2 : ℝ)).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hfac_nn]

/-- Uniform weighted tail bound for multiplication by a smooth `1`-periodic `s`-independent matrix
`M(t) : (Fin a → ℝ) →L[ℝ] (Fin l → ℝ)` at ANY cutoff `N₀`, with constant independent of `N₀`. -/
private lemma floerTailNorm_constS_matrix_le {a l m : ℕ} (hm : 4 ≤ m) {δ : ℝ} (hδ : 0 ≤ δ)
    (M : ℝ → (Fin a → ℝ) →L[ℝ] (Fin l → ℝ)) (hM : ContDiff ℝ ∞ M) (hM_per : Function.Periodic M 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N₀ : ℝ) (g : PlaneCoord → Fin a → ℝ),
      IsFloerTail m δ N₀ g →
      IsFloerTail m δ (N₀ + 1) (fun y => M (y 0) (g y)) ∧
        floerTailNorm m δ (N₀ + 1) (fun y => M (y 0) (g y)) ≤ C * floerTailNorm m δ N₀ g := by
  let h0 : PlaneCoord → Fin 0 → ℝ := fun _ => Fin.elim0
  let Φ : ℝ × (Fin 0 → ℝ) → (Fin a → ℝ) →L[ℝ] (Fin l → ℝ) := fun z => M z.1
  let K : Set (ℝ × (Fin 0 → ℝ)) := Set.Icc (-1 : ℝ) 2 ×ˢ ({Fin.elim0} : Set (Fin 0 → ℝ))
  have hK : IsCompact K := isCompact_Icc.prod isCompact_singleton
  have hh0 : IsFloerTail m δ 0 h0 := by
    refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩
    simp [floerTailJetPow]
  have hΦ : ContDiffOn ℝ ∞ Φ Set.univ := (hM.comp contDiff_fst).contDiffOn
  have hper : Function.Periodic (fun y : PlaneCoord => Φ (y 0, h0 y)) (planeDir 0) := fun y => by
    have h0' : (y + planeDir 0) 0 = y 0 + 1 := by simp [planeDir]
    dsimp only [Φ]; rw [h0', hM_per (y 0)]
  obtain ⟨C, hC, hmul⟩ := Bound.farWeightedMultiplier 0 a l m hm δ 0 0 hδ le_rfl le_rfl
    h0 Set.univ K isOpen_univ hK (subset_univ K) Φ hΦ hh0 continuous_const.continuousOn
    (fun y _ h1 h2 => ⟨⟨h1, h2⟩, Set.mem_singleton_iff.mpr (Subsingleton.elim _ _)⟩) hper
  refine ⟨C, hC, fun N₀ g hg => ?_⟩
  have hg_sh := floerTailNorm_shift (N := 0) (c := N₀) (by simpa only [zero_add] using hg)
  have hq_sh := hmul (fun y => g (y + !₂[0, N₀]))
    (fun y => M (y 0) (g (y + !₂[0, N₀]))) hg_sh.1 (fun _ _ => rfl)
  have hback := floerTailNorm_shift (N := N₀ + 1) (c := -N₀)
    (f := fun y => M (y 0) (g (y + !₂[0, N₀])))
    (by
      have heq : N₀ + 1 + -N₀ = (0 : ℝ) + 1 := by ring
      rw [heq]; exact hq_sh.1)
  have hfn_eq : (fun y : PlaneCoord => M ((y + !₂[0, -N₀]) 0) (g ((y + !₂[0, -N₀]) + !₂[0, N₀]))) =
      fun y => M (y 0) (g y) := by
    ext y i
    have h0' : (y + !₂[0, -N₀]) 0 = y 0 := by simp
    have hadd : y + !₂[0, -N₀] + !₂[0, N₀] = y := by ext j; fin_cases j <;> simp
    rw [h0', hadd]
  rw [hfn_eq] at hback
  refine ⟨hback.1, ?_⟩
  have h1 : floerTailNorm m δ (N₀ + 1) (fun y => M (y 0) (g y)) =
      Real.exp (δ * N₀) * floerTailNorm m δ (0 + 1) (fun y => M (y 0) (g (y + !₂[0, N₀]))) := by
    have heq1 : -δ * -N₀ = δ * N₀ := by ring
    have heq2 : N₀ + 1 + -N₀ = (0 : ℝ) + 1 := by ring
    rw [hback.2, heq1, heq2]
  rw [h1]
  calc Real.exp (δ * N₀) * floerTailNorm m δ (0 + 1) (fun y => M (y 0) (g (y + !₂[0, N₀])))
      ≤ Real.exp (δ * N₀) * (C * floerTailNorm m δ 0 (fun y => g (y + !₂[0, N₀]))) :=
        mul_le_mul_of_nonneg_left hq_sh.2 (Real.exp_pos _).le
    _ = Real.exp (δ * N₀) * (C * (Real.exp (-δ * N₀) * floerTailNorm m δ (0 + N₀) g)) := by
        rw [hg_sh.2]
    _ = C * floerTailNorm m δ N₀ g := by
        rw [zero_add]
        have hexp : Real.exp (δ * N₀) * Real.exp (-δ * N₀) = 1 := by
          rw [← Real.exp_add]; simp
        calc Real.exp (δ * N₀) * (C * (Real.exp (-δ * N₀) * floerTailNorm m δ N₀ g))
            = C * ((Real.exp (δ * N₀) * Real.exp (-δ * N₀)) * floerTailNorm m δ N₀ g) := by ring
          _ = C * floerTailNorm m δ N₀ g := by rw [hexp, one_mul]

/-- The weighted tail norm of any fixed `IsFloerTail` function tends to `0` as the cutoff `R → ∞`. -/
private lemma floerTailNorm_tendsto_zero {n m : ℕ} {δ N₀ : ℝ} {f : PlaneCoord → Fin n → ℝ}
    (hf : IsFloerTail m δ N₀ f) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, N₀ ≤ M ∧ ∀ R : ℝ, M ≤ R → floerTailNorm m δ R f ≤ ε := by
  obtain ⟨G, hG, hfin⟩ := hf
  have hterm_tendsto : ∀ (i : Fin n) (ab : ℕ × ℕ), ab ∈ chartMultiIndices m →
      Tendsto (fun k : ℕ =>
        ∫ y in endPeriod (N₀ + (k : ℝ)), (G i ab y) ^ 2 * Real.exp (2 * δ * y 1))
        atTop (𝓝 0) := by
    intro i ab hab
    have hlt_top : (∫⁻ y in endPeriod N₀,
        ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1))) < ⊤ := by
      have h1 := Finset.single_le_sum
        (f := fun ab' => ∫⁻ y in endPeriod N₀, ENNReal.ofReal ((G i ab' y) ^ 2 * Real.exp (2 * δ * y 1)))
        (fun _ _ => zero_le _) hab
      have h2 := Finset.single_le_sum
        (f := fun i' => ∑ ab' ∈ chartMultiIndices m,
          ∫⁻ y in endPeriod N₀, ENNReal.ofReal ((G i' ab' y) ^ 2 * Real.exp (2 * δ * y 1)))
        (fun _ _ => zero_le _) (Finset.mem_univ i)
      exact lt_of_le_of_lt (h1.trans h2) hfin
    have hmG : AEStronglyMeasurable (G i ab) (volume.restrict (endPeriod N₀)) :=
      (hG i ab hab).2.2.mono_measure (endPeriod_ae_le_endStrip N₀)
    have hmeas : AEStronglyMeasurable (fun y => (G i ab y) ^ 2 * Real.exp (2 * δ * y 1))
        (volume.restrict (endPeriod N₀)) :=
      (hmG.pow 2).mul ((Real.continuous_exp.comp (continuous_const.mul
        (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous)).aestronglyMeasurable)
    have hint : IntegrableOn (fun y => (G i ab y) ^ 2 * Real.exp (2 * δ * y 1))
        (endPeriod N₀) volume := by
      refine ⟨hmeas, ?_⟩
      change (∫⁻ y in endPeriod N₀, ‖(G i ab y) ^ 2 * Real.exp (2 * δ * y 1)‖ₑ) < ⊤
      have heq : (fun y => ‖(G i ab y) ^ 2 * Real.exp (2 * δ * y 1)‖ₑ) =
          fun y => ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1)) := by
        ext y; exact Real.enorm_eq_ofReal (by positivity)
      rw [heq]; exact hlt_top
    have heq_int : ∀ k : ℕ,
        (∫ y in endPeriod (N₀ + (k : ℝ)), (G i ab y) ^ 2 * Real.exp (2 * δ * y 1)) =
        ∫ y in endPeriod N₀, (endPeriod (N₀ + (k : ℝ))).indicator
          (fun z => (G i ab z) ^ 2 * Real.exp (2 * δ * z 1)) y := by
      intro k
      have hsub_k : endPeriod (N₀ + (k : ℝ)) ⊆ endPeriod N₀ := fun y hy =>
        ⟨hy.1, hy.2.1, by linarith [hy.2.2, Nat.cast_nonneg (α := ℝ) k]⟩
      rw [setIntegral_indicator (measurableSet_endPeriod' (N₀ + k)),
        Set.inter_eq_self_of_subset_right hsub_k]
    simp_rw [heq_int]
    have hdom := tendsto_integral_of_dominated_convergence
      (fun y => (G i ab y) ^ 2 * Real.exp (2 * δ * y 1))
      (fun k => hmeas.indicator (measurableSet_endPeriod' (N₀ + k)))
      hint
      (fun k => Filter.Eventually.of_forall fun y => by
        by_cases hy : y ∈ endPeriod (N₀ + k)
        · rw [Set.indicator_of_mem hy, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        · rw [Set.indicator_of_not_mem hy, norm_zero]; positivity)
      (Filter.Eventually.of_forall fun y => by
        refine tendsto_const_nhds.congr' ?_
        obtain ⟨K, hK⟩ := exists_nat_gt (y 1 - N₀)
        filter_upwards [Filter.eventually_ge_atTop K] with k hk
        have hnot : y ∉ endPeriod (N₀ + k) := fun hy => by
          have hk' : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          linarith [hy.2.2]
        rw [Set.indicator_of_not_mem hnot])
    simpa only [integral_zero] using hdom
  have hsum_tendsto : Tendsto (fun k : ℕ =>
      ∑ i : Fin n, ∑ ab ∈ chartMultiIndices m,
        ∫ y in endPeriod (N₀ + (k : ℝ)), (G i ab y) ^ 2 * Real.exp (2 * δ * y 1))
      atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑ _i : Fin n, ∑ _ab ∈ chartMultiIndices m, (0 : ℝ) := by simp
    rw [h0]
    exact tendsto_finset_sum _ fun i _ =>
      tendsto_finset_sum _ fun ab hab => hterm_tendsto i ab hab
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hsum_tendsto) (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨N₀ + (K : ℝ), by linarith [Nat.cast_nonneg (α := ℝ) K], fun R hR => ?_⟩
  have hK_le : floerTailNorm m δ (N₀ + (K : ℝ)) f ≤ ε := by
    have hcut := floerTailNorm_mono_cut (by linarith [Nat.cast_nonneg (α := ℝ) K] : N₀ ≤ N₀ + K)
      ⟨G, hG, hfin⟩
    have hGK : FloerTailJet m (N₀ + (K : ℝ)) f G := fun i ab hab =>
      ⟨ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap.word_restrict
          (isOpen_endStrip' _) (isOpen_endStrip' _)
          (fun y hy => by show N₀ < y 1; linarith [show N₀ + K < y 1 from hy, Nat.cast_nonneg (α := ℝ) K])
          _ _ _ (hG i ab hab).1,
        (hG i ab hab).2.1,
        (hG i ab hab).2.2.mono_measure (Measure.restrict_mono
          (fun y hy => by show N₀ < y 1; linarith [show N₀ + K < y 1 from hy, Nat.cast_nonneg (α := ℝ) K]) le_rfl)⟩
    have hpow_eq : floerTailJetPow m δ (N₀ + (K : ℝ)) G =
        ENNReal.ofReal (∑ i : Fin n, ∑ ab ∈ chartMultiIndices m,
          ∫ y in endPeriod (N₀ + (K : ℝ)), (G i ab y) ^ 2 * Real.exp (2 * δ * y 1)) := by
      unfold floerTailJetPow
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ =>
        setIntegral_nonneg (measurableSet_endPeriod' _) fun _ _ => by positivity)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ =>
        setIntegral_nonneg (measurableSet_endPeriod' _) fun _ _ => by positivity)]
      refine Finset.sum_congr rfl fun ab hab => ?_
      have hmG : AEStronglyMeasurable (G i ab) (volume.restrict (endPeriod (N₀ + K))) :=
        (hGK i ab hab).2.2.mono_measure (endPeriod_ae_le_endStrip _)
      have hmeas : AEStronglyMeasurable (fun y => (G i ab y) ^ 2 * Real.exp (2 * δ * y 1))
          (volume.restrict (endPeriod (N₀ + K))) :=
        (hmG.pow 2).mul ((Real.continuous_exp.comp (continuous_const.mul
          (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous)).aestronglyMeasurable)
      rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => by positivity) hmeas,
        ENNReal.ofReal_toReal]
      have hsubP : endPeriod (N₀ + K) ⊆ endPeriod N₀ := fun y hy =>
        ⟨hy.1, hy.2.1, by linarith [hy.2.2, Nat.cast_nonneg (α := ℝ) K]⟩
      have h1 := Finset.single_le_sum
        (f := fun ab' => ∫⁻ y in endPeriod N₀, ENNReal.ofReal ((G i ab' y) ^ 2 * Real.exp (2 * δ * y 1)))
        (fun _ _ => zero_le _) hab
      have h2 := Finset.single_le_sum
        (f := fun i' => ∑ ab' ∈ chartMultiIndices m,
          ∫⁻ y in endPeriod N₀, ENNReal.ofReal ((G i' ab' y) ^ 2 * Real.exp (2 * δ * y 1)))
        (fun _ _ => zero_le _) (Finset.mem_univ i)
      exact (lt_of_le_of_lt ((lintegral_mono_set hsubP).trans (h1.trans h2)) hfin).ne
    rw [floerTailNorm_eq_jet hGK, hpow_eq]
    have hsum_nn : 0 ≤ ∑ i : Fin n, ∑ ab ∈ chartMultiIndices m,
        ∫ y in endPeriod (N₀ + (K : ℝ)), (G i ab y) ^ 2 * Real.exp (2 * δ * y 1) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        setIntegral_nonneg (measurableSet_endPeriod' _) fun _ _ => by positivity
    have hsum_lt : (∑ i : Fin n, ∑ ab ∈ chartMultiIndices m,
        ∫ y in endPeriod (N₀ + (K : ℝ)), (G i ab y) ^ 2 * Real.exp (2 * δ * y 1)) ≤ ε ^ 2 := by
      have hk := hK K le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hsum_nn] at hk
      exact hk.le
    rw [ENNReal.ofReal_rpow_of_nonneg hsum_nn (by norm_num), ENNReal.toReal_ofReal (by positivity)]
    calc (∑ i : Fin n, ∑ ab ∈ chartMultiIndices m,
            ∫ y in endPeriod (N₀ + (K : ℝ)), (G i ab y) ^ 2 * Real.exp (2 * δ * y 1)) ^ (1 / 2 : ℝ)
        ≤ (ε ^ 2) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hsum_nn hsum_lt (by norm_num)
      _ = ε := by rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le]; norm_num
  have hmono := floerTailNorm_mono_cut hR
    (floerTailNorm_mono_cut (by linarith [Nat.cast_nonneg (α := ℝ) K] : N₀ ≤ N₀ + K) ⟨G, hG, hfin⟩).1
  exact hmono.2.trans hK_le

private lemma exists_deriv_floerCut_bound (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j ≤ m, ∀ t : ℝ, |iteratedDeriv j (deriv floerCut) t| ≤ B := by
  have hd_cd : ContDiff ℝ ∞ (deriv floerCut) := (contDiff_infty_iff_deriv.mp contDiff_floerCut').2
  have hbd : ∀ j : ℕ, ∃ Bj : ℝ, 0 ≤ Bj ∧ ∀ t : ℝ, |iteratedDeriv j (deriv floerCut) t| ≤ Bj := by
    intro j
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
      (contDiff_iteratedDeriv_infty'' hd_cd j).continuous.continuousOn
    refine ⟨max B 0, le_max_right _ _, fun t => ?_⟩
    by_cases ht : t ∈ Set.Icc (1 : ℝ) 2
    · have h1 : |iteratedDeriv j (deriv floerCut) t| ≤ B := by
        simpa only [Real.norm_eq_abs] using hB t ht
      exact h1.trans (le_max_left _ _)
    · have hout : t ∈ {s : ℝ | s < 1 ∨ 2 < s} := by
        simp only [Set.mem_Icc, not_and_or, not_le] at ht
        exact ht
      have h0 := iterDeriv_eq_zero_of_eq_zero_on (isOpen_Iio.union isOpen_Ioi)
        (fun s hs => deriv_floerCut_eq_zero_of_not_mem (hs.imp le_of_lt le_of_lt)) j t hout
      rw [h0, abs_zero]; exact le_max_right _ _
  choose Bj hBj_nn hBj using hbd
  refine ⟨∑ j ∈ Finset.range (m + 1), Bj j, Finset.sum_nonneg fun j _ => hBj_nn j, fun j hj t => ?_⟩
  exact (hBj j t).trans
    (Finset.single_le_sum (fun i _ => hBj_nn i) (Finset.mem_range.mpr (by omega)))

private lemma iteratedDeriv_comp_add (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (c : ℝ) :
    ∀ (j : ℕ) (t : ℝ), iteratedDeriv j (fun s => f (s + c)) t = iteratedDeriv j f (t + c)
  | 0, t => by simp [iteratedDeriv_zero]
  | j + 1, t => by
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv j (fun s => f (s + c)) = fun s => iteratedDeriv j f (s + c) :=
      funext (iteratedDeriv_comp_add f hf c j)
    rw [hfun]
    have h1 : HasDerivAt (iteratedDeriv j f) (deriv (iteratedDeriv j f) (t + c)) (t + c) :=
      ((contDiff_iteratedDeriv_infty'' hf j).differentiable (by simp) (t + c)).hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ => s + c) 1 t := (hasDerivAt_id t).add_const c
    simpa only [mul_one] using (h1.comp t h2).deriv

private lemma iteratedDeriv_comp_neg_add (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (c : ℝ) :
    ∀ (j : ℕ) (t : ℝ),
      iteratedDeriv j (fun s => f (-s + c)) t = (-1 : ℝ) ^ j * iteratedDeriv j f (-t + c)
  | 0, t => by simp [iteratedDeriv_zero]
  | j + 1, t => by
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv j (fun s => f (-s + c)) =
        fun s => (-1 : ℝ) ^ j * iteratedDeriv j f (-s + c) :=
      funext (iteratedDeriv_comp_neg_add f hf c j)
    rw [hfun]
    have h1 : HasDerivAt (iteratedDeriv j f) (deriv (iteratedDeriv j f) (-t + c)) (-t + c) :=
      ((contDiff_iteratedDeriv_infty'' hf j).differentiable (by simp) (-t + c)).hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ => -s + c) (-1) t := (hasDerivAt_id t).neg.add_const c
    have h3 := (h1.comp t h2).const_mul ((-1 : ℝ) ^ j)
    exact h3.deriv.trans (by rw [pow_succ]; ring)

private lemma iteratedDeriv_neg_fun (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) :
    ∀ (j : ℕ) (t : ℝ), iteratedDeriv j (fun s => -f s) t = -iteratedDeriv j f t
  | 0, t => by simp [iteratedDeriv_zero]
  | j + 1, t => by
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv j (fun s => -f s) = fun s => -iteratedDeriv j f s :=
      funext (iteratedDeriv_neg_fun f hf j)
    rw [hfun, deriv.neg]

end PureTail6

/-! ### Section 6.2: Tube Matrix Smoothness and `L²` Control by Sobolev Norm -/

section TubeMatrixAndL2

private def projDsFiberCLM {T : FloerTarget} (r : FloerEnd T)
    (Jr : AlmostComplexStructure T.I T.M) (t : FloerTime) (d : Fin 2) :
    TangentSpace T.I (r.loop t) →L[ℝ] TangentSpace T.I (r.loop t) :=
  if d = 1 then
    (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (TangentSpace T.I (r.loop t))
  else
    (-(1 / 2 : ℝ)) • Jr.endo (r.loop t)

private lemma projDs_eq_fiberCLM {T : FloerTarget} (r : FloerEnd T)
    (Jr : AlmostComplexStructure T.I T.M) (y : PlaneCoord)
    (v : TangentSpace T.I (r.loop (y 0 : FloerTime))) (d : Fin 2) :
    projDs r Jr y v (planeDir d) = projDsFiberCLM r Jr (y 0 : FloerTime) d v := by
  rw [projDs_apply]
  fin_cases d
  · simp [projDsFiberCLM, planeDir, EuclideanSpace.single_apply, neg_smul]
  · simp [projDsFiberCLM, planeDir, EuclideanSpace.single_apply]

/-- Smooth `1`-periodic matrix representing `projDs r m₂.stage.path.minus` from tube `A_src`
to tube `A_tgt` along the periodic orbit `r.loop`. -/
private lemma exists_projDs_tube_matrix
    {T : FloerTarget} {q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m₂ : FloerModelledDatum T q r k δ)
    (A_src A_tgt : FloerTube r) (d : Fin 2) :
    ∃ M : ℝ → (Fin A_src.n → ℝ) →L[ℝ] (Fin A_tgt.n → ℝ),
      ContDiff ℝ ∞ M ∧
      Function.Periodic M 1 ∧
      ∀ (y : PlaneCoord) (v : TangentSpace T.I (r.loop (y 0 : FloerTime))),
        mfderiv T.I 𝓘(ℝ, Fin A_tgt.n → ℝ) (A_tgt.log (y 0 : FloerTime)) (r.loop (y 0 : FloerTime))
          (projDs r m₂.stage.path.minus y v (planeDir d)) =
        M (y 0) (mfderiv T.I 𝓘(ℝ, Fin A_src.n → ℝ) (A_src.log (y 0 : FloerTime))
          (r.loop (y 0 : FloerTime)) v) := by
  letI := T.σ.manifold
  letI := T.σ.finite
  letI : T.I.Boundaryless := ⟨T.boundaryless⟩
  let M_τ : FloerTime → (Fin A_src.n → ℝ) →L[ℝ] (Fin A_tgt.n → ℝ) := fun τ =>
    (mfderiv T.I 𝓘(ℝ, Fin A_tgt.n → ℝ) (A_tgt.log τ) (r.loop τ)).comp
      ((projDsFiberCLM r m₂.stage.path.minus τ d).comp
        (A_src.frame τ).toContinuousLinearMap)
  let M : ℝ → (Fin A_src.n → ℝ) →L[ℝ] (Fin A_tgt.n → ℝ) := fun t => M_τ (t : FloerTime)
  have hM_per : Function.Periodic M 1 := by
    intro t
    have hq : ((t + 1 : ℝ) : FloerTime) = (t : FloerTime) := by
      rw [QuotientAddGroup.eq]
      change -(t + 1) + t ∈ AddSubgroup.zmultiples (1 : ℝ)
      exact ⟨-1, by simp⟩
    exact congrArg M_τ hq
  have hM_eq : ∀ (y : PlaneCoord) (v : TangentSpace T.I (r.loop (y 0 : FloerTime))),
      mfderiv T.I 𝓘(ℝ, Fin A_tgt.n → ℝ) (A_tgt.log (y 0 : FloerTime)) (r.loop (y 0 : FloerTime))
        (projDs r m₂.stage.path.minus y v (planeDir d)) =
      M (y 0) (mfderiv T.I 𝓘(ℝ, Fin A_src.n → ℝ) (A_src.log (y 0 : FloerTime))
        (r.loop (y 0 : FloerTime)) v) := by
    intro y v
    rw [projDs_eq_fiberCLM]
    have hinv : A_src.frame (y 0 : FloerTime)
        (mfderiv T.I 𝓘(ℝ, Fin A_src.n → ℝ) (A_src.log (y 0 : FloerTime))
          (r.loop (y 0 : FloerTime)) v) = v := by
      have h1 := A_src.derivative (y 0 : FloerTime) ((A_src.frame (y 0 : FloerTime)).symm v)
      rw [ContinuousLinearEquiv.apply_symm_apply] at h1
      rw [h1, ContinuousLinearEquiv.apply_symm_apply]
    change _ = mfderiv T.I 𝓘(ℝ, Fin A_tgt.n → ℝ) (A_tgt.log (y 0 : FloerTime))
      (r.loop (y 0 : FloerTime))
      (projDsFiberCLM r m₂.stage.path.minus (y 0 : FloerTime) d
        (A_src.frame (y 0 : FloerTime)
          (mfderiv T.I 𝓘(ℝ, Fin A_src.n → ℝ) (A_src.log (y 0 : FloerTime))
            (r.loop (y 0 : FloerTime)) v)))
    rw [hinv]
  -- Smoothness: expand `M t` on the standard basis of `Fin A_src.n → ℝ`
  have hcol_cd : ∀ j : Fin A_src.n, ContDiff ℝ ∞ (fun t : ℝ => M t (Pi.single j 1)) := by
    intro j
    rw [contDiff_iff_contDiffAt]
    intro t₀
    let x₀ : T.M := r.loop (t₀ : FloerTime)
    let e_j : Fin A_src.n → ℝ := Pi.single j 1
    -- `t ↦ r.loop t` is smooth via `A_src.smoothExp` at `0`
    have hloop_md : ContMDiff 𝓘(ℝ, ℝ) T.I ∞ (fun t : ℝ => r.loop (t : FloerTime)) := by
      have h1 : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin A_src.n → ℝ)) ∞
          (fun t : ℝ => (t, (0 : Fin A_src.n → ℝ))) :=
        contMDiff_id.prod_mk contMDiff_const
      have h2 := A_src.smoothExp.comp_contMDiff h1 fun t => A_src.zero (t : FloerTime)
      have heq : ((fun z : ℝ × (Fin A_src.n → ℝ) => A_src.exp (z.1 : FloerTime) z.2) ∘
          fun t : ℝ => (t, (0 : Fin A_src.n → ℝ))) = fun t : ℝ => r.loop (t : FloerTime) :=
        funext fun t => A_src.center (t : FloerTime)
      rwa [heq] at h2
    -- `t ↦ ⟨r.loop t, projDsFiberCLM ... (A_src.frame t e_j)⟩` is smooth into `TangentBundle T.I T.M`
    have hframe_md : ContMDiff 𝓘(ℝ, ℝ) T.I.tangent ∞
        (fun t : ℝ => (⟨r.loop (t : FloerTime), A_src.frame (t : FloerTime) e_j⟩ :
          TangentBundle T.I T.M)) :=
      A_src.smoothFrame.comp (contMDiff_id.prod_mk contMDiff_const)
    let V : Set ℝ := {t : ℝ | r.loop (t : FloerTime) ∈ (extChartAt T.I x₀).source}
    have hV_open : IsOpen V := (isOpen_extChartAt_source x₀).preimage hloop_md.continuous
    have ht₀V : t₀ ∈ V := mem_extChartAt_source x₀
    let γ_c : ℝ → T.E := fun t => extChartAt T.I x₀ (r.loop (t : FloerTime))
    have hγ_cd : ContDiffOn ℝ ∞ γ_c V := by
      have h1 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, T.E) ∞ γ_c V :=
        (contMDiffOn_extChartAt (x := x₀) : ContMDiffOn T.I 𝓘(ℝ, T.E) ∞ (extChartAt T.I x₀)
          (chartAt T.B x₀).source).comp hloop_md.contMDiffOn
          (fun _ ht => by simpa [V, extChartAt_source] using ht)
      exact contMDiffOn_iff_contDiffOn.mp h1
    -- Smoothness of the chart-coordinate vector `v_c t` on `V`
    let v_sec : ℝ → TangentBundle T.I T.M := fun t =>
      if d = 1 then
        ⟨r.loop (t : FloerTime), A_src.frame (t : FloerTime) e_j⟩
      else
        ⟨r.loop (t : FloerTime),
          (m₂.stage.path.J (-(m₂.R : ℝ))).endo (r.loop (t : FloerTime))
            (A_src.frame (t : FloerTime) e_j)⟩
    have hv_sec_md : ContMDiff 𝓘(ℝ, ℝ) T.I.tangent ∞ v_sec := by
      by_cases hd1 : d = 1
      · simp only [v_sec, hd1, ↓reduceIte]; exact hframe_md
      · simp only [v_sec, hd1, ↓reduceIte]
        exact m₂.stage.path.smoothJ.comp (contMDiff_const.prod_mk hframe_md)
    have hφ_tm := ContMDiffOn.contMDiffOn_tangentMapWithin (m := ∞)
      (contMDiffOn_extChartAt (x := x₀) : ContMDiffOn T.I 𝓘(ℝ, T.E) ∞ (extChartAt T.I x₀)
        (chartAt T.B x₀).source)
      (by exact_mod_cast (le_top : (⊤ : ℕ∞) + 1 ≤ ⊤))
      (chartAt T.B x₀).open_source.uniqueMDiffOn
    let v_raw : ℝ → T.E := fun t =>
      (tangentMapWithin T.I 𝓘(ℝ, T.E) (extChartAt T.I x₀) (chartAt T.B x₀).source (v_sec t)).2
    have hv_raw_cd : ContDiffOn ℝ ∞ v_raw V := by
      have h1 := hφ_tm.comp hv_sec_md.contMDiffOn fun t ht => by
        have hbase : (v_sec t).1 = r.loop (t : FloerTime) := by dsimp [v_sec]; split_ifs <;> rfl
        change (v_sec t).1 ∈ (chartAt T.B x₀).source
        rw [hbase]; simpa [extChartAt_source] using ht
      have h2 := (contMDiff_snd_tangentBundle_modelSpace T.E 𝓘(ℝ, T.E) (n := (⊤ : ℕ∞))).comp_contMDiffOn h1
      have hV_eq : V = {t : ℝ | r.loop (t : FloerTime) ∈ (chartAt T.B x₀).source} := by
        ext t; simp [V, extChartAt_source]
      rw [hV_eq]
      exact contMDiffOn_iff_contDiffOn.mp h2
    let c_scl : ℝ := if d = 1 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)
    let v_c : ℝ → T.E := fun t => c_scl • v_raw t
    have hv_c_cd : ContDiffOn ℝ ∞ v_c V := contDiffOn_const.smul hv_raw_cd
    -- Smoothness of `ψ(t, x) = A_tgt.log t ((extChartAt T.I x₀).symm x)` on `U_log`
    let U_log : Set (ℝ × T.E) :=
      {z | z.2 ∈ (extChartAt T.I x₀).target ∧
        (extChartAt T.I x₀).symm z.2 ∈ A_tgt.image (z.1 : FloerTime)}
    have hU_log_open : IsOpen U_log := by
      have h1 : ContinuousOn (fun z : ℝ × T.E => (z.1, (extChartAt T.I x₀).symm z.2))
          (Set.univ ×ˢ (extChartAt T.I x₀).target) :=
        continuousOn_fst.prod ((continuousOn_extChartAt_symm x₀).comp continuousOn_snd
          fun _ hz => hz.2)
      have hopen_prod : IsOpen ((Set.univ : Set ℝ) ×ˢ (extChartAt T.I x₀).target) :=
        isOpen_univ.prod (isOpen_extChartAt_target x₀)
      have h2 := h1.isOpen_inter_preimage hopen_prod A_tgt.openImage
      convert h2 using 1
      ext z; simp [U_log]
    let ψ : ℝ × T.E → Fin A_tgt.n → ℝ :=
      fun z => A_tgt.log (z.1 : FloerTime) ((extChartAt T.I x₀).symm z.2)
    have hψ_cd : ContDiffOn ℝ ∞ ψ U_log := by
      have hsymm_md : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, T.E)) (𝓘(ℝ, ℝ).prod T.I) ∞
          (fun z : ℝ × T.E => (z.1, (extChartAt T.I x₀).symm z.2)) U_log :=
        contMDiffOn_fst.prod_mk
          ((contMDiffOn_extChartAt_symm x₀ : ContMDiffOn 𝓘(ℝ, T.E) T.I ∞
            (extChartAt T.I x₀).symm (extChartAt T.I x₀).target).comp contMDiffOn_snd
            fun _ hz => hz.1)
      have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, T.E)) 𝓘(ℝ, Fin A_tgt.n → ℝ) ∞ ψ U_log :=
        A_tgt.smoothLog.comp hsymm_md fun _ hz => hz.2
      have h2 := (contMDiffOn_iff.1 h1).2 (0, 0) 0
      simpa [extChartAt_prod, extChartAt_model_space_eq_id] using h2
    have hpt_U : (t₀, γ_c t₀) ∈ U_log := by
      refine ⟨(extChartAt T.I x₀).map_source ht₀V, ?_⟩
      rw [(extChartAt T.I x₀).left_inv ht₀V]
      have h0 := (A_tgt.log_exp (t₀ : FloerTime) 0 (A_tgt.zero _)).1
      rwa [A_tgt.center] at h0
    let V' : Set ℝ := V ∩ {t : ℝ | (t, γ_c t) ∈ U_log}
    have hV'_open : IsOpen V' :=
      (continuousOn_id.prod hγ_cd.continuousOn).isOpen_inter_preimage hV_open hU_log_open
    have ht₀V' : t₀ ∈ V' := ⟨ht₀V, hpt_U⟩
    -- Express `M t e_j` on `V'` as `fderiv ℝ ψ (t, γ_c t) (0, v_c t)`
    have hM_eq_V' : ∀ t ∈ V', M t e_j = fderiv ℝ ψ (t, γ_c t) (0, v_c t) := by
      intro t ht
      have hsrc : r.loop (t : FloerTime) ∈ (extChartAt T.I x₀).source := ht.1
      have hsrc_ch : r.loop (t : FloerTime) ∈ (chartAt T.B x₀).source := by
        simpa [extChartAt_source] using hsrc
      have himg : r.loop (t : FloerTime) ∈ A_tgt.image (t : FloerTime) := by
        have h0 := (A_tgt.log_exp (t : FloerTime) 0 (A_tgt.zero _)).1
        rwa [A_tgt.center] at h0
      have hdiff_ψ : DifferentiableAt ℝ ψ (t, γ_c t) :=
        (hψ_cd.contDiffAt (hU_log_open.mem_nhds ht.2)).differentiableAt (by exact_mod_cast le_top)
      have hcomp_inr : HasFDerivAt (fun x : T.E => ψ (t, x))
          ((fderiv ℝ ψ (t, γ_c t)).comp (ContinuousLinearMap.inr ℝ ℝ T.E)) (γ_c t) :=
        HasFDerivAt.comp (g := ψ) (f := fun x : T.E => (t, x)) (γ_c t)
          hdiff_ψ.hasFDerivAt (hasFDerivAt_prod_mk_right (𝕜 := ℝ) t (γ_c t))
      have hfd_eq : ∀ w : T.E,
          fderiv ℝ ψ (t, γ_c t) (0, w) = fderiv ℝ (fun x : T.E => ψ (t, x)) (γ_c t) w := fun w => by
        rw [hcomp_inr.fderiv]; rfl
      -- Chain rule on `A_tgt.log t = (x ↦ ψ (t, x)) ∘ extChartAt T.I x₀` near `r.loop t`
      have hlog_eq : A_tgt.log (t : FloerTime) =ᶠ[𝓝 (r.loop (t : FloerTime))]
          (fun x : T.E => ψ (t, x)) ∘ extChartAt T.I x₀ := by
        filter_upwards [(isOpen_extChartAt_source x₀).mem_nhds hsrc] with z hz
        simp only [Function.comp_apply, ψ, (extChartAt T.I x₀).left_inv hz]
      have hmd_psi : MDifferentiableAt 𝓘(ℝ, T.E) 𝓘(ℝ, Fin A_tgt.n → ℝ)
          (fun x : T.E => ψ (t, x)) (γ_c t) :=
        hcomp_inr.differentiableAt.mdifferentiableAt
      have hmd_ch : MDifferentiableAt T.I 𝓘(ℝ, T.E) (extChartAt T.I x₀) (r.loop (t : FloerTime)) :=
        ((contMDiffOn_extChartAt (x := x₀) : ContMDiffOn T.I 𝓘(ℝ, T.E) ∞ (extChartAt T.I x₀)
          (chartAt T.B x₀).source).contMDiffAt
          ((chartAt T.B x₀).open_source.mem_nhds hsrc_ch)).mdifferentiableAt (by exact_mod_cast le_top)
      have hmf_comp := mfderiv_comp (r.loop (t : FloerTime)) hmd_psi hmd_ch
      rw [← hlog_eq.mfderiv_eq] at hmf_comp
      have hmf_fderiv : mfderiv 𝓘(ℝ, T.E) 𝓘(ℝ, Fin A_tgt.n → ℝ)
          (fun x : T.E => ψ (t, x)) (γ_c t) =
          fderiv ℝ (fun x : T.E => ψ (t, x)) (γ_c t) := by
        rw [mfderiv_eq_fderiv]
      rw [hmf_fderiv] at hmf_comp
      have hv_c_eq : v_c t =
          mfderiv T.I 𝓘(ℝ, T.E) (extChartAt T.I x₀) (r.loop (t : FloerTime))
            (projDsFiberCLM r m₂.stage.path.minus (t : FloerTime) d
              (A_src.frame (t : FloerTime) e_j)) := by
        have hJ_eq : m₂.stage.path.J (-(m₂.R : ℝ)) = m₂.stage.path.minus :=
          (m₂.stage.left (-(m₂.R : ℝ)) le_rfl).2
        by_cases hd1 : d = 1
        · have hv_t : v_sec t = ⟨r.loop (t : FloerTime), A_src.frame (t : FloerTime) e_j⟩ := by
            dsimp only [v_sec]; rw [if_pos hd1]
          dsimp only [v_c, v_raw, c_scl, projDsFiberCLM]
          rw [hv_t, if_pos hd1, if_pos hd1, ContinuousLinearMap.smul_apply,
            ContinuousLinearMap.id_apply, _root_.map_smul,
            ← mfderivWithin_of_isOpen (chartAt T.B x₀).open_source hsrc_ch]
          rfl
        · have hv_t : v_sec t = ⟨r.loop (t : FloerTime),
              m₂.stage.path.minus.endo (r.loop (t : FloerTime)) (A_src.frame (t : FloerTime) e_j)⟩ := by
            dsimp only [v_sec]; rw [if_neg hd1, hJ_eq]
          dsimp only [v_c, v_raw, c_scl, projDsFiberCLM]
          rw [hv_t, if_neg hd1, if_neg hd1, ContinuousLinearMap.smul_apply, _root_.map_smul,
            ← mfderivWithin_of_isOpen (chartAt T.B x₀).open_source hsrc_ch]
          rfl
      rw [hfd_eq, hv_c_eq]
      exact DFunLike.congr_fun hmf_comp _
    -- Combine smoothness of `fderiv ℝ ψ`, `γ_c`, and `v_c` at `t₀`
    have hfd_cd : ContDiffOn ℝ ∞ (fderiv ℝ ψ) U_log :=
      hψ_cd.fderiv_of_isOpen (m := ∞) hU_log_open
        (by exact_mod_cast (le_top : (⊤ : ℕ∞) + 1 ≤ ⊤))
    have hcomp_cd : ContDiffAt ℝ ∞ (fun t : ℝ => fderiv ℝ ψ (t, γ_c t) (0, v_c t)) t₀ := by
      have h1 : ContDiffAt ℝ ∞ (fun t : ℝ => (t, γ_c t)) t₀ :=
        contDiffAt_id.prod (hγ_cd.contDiffAt (hV_open.mem_nhds ht₀V))
      have h2 : ContDiffAt ℝ ∞ (fun t : ℝ => fderiv ℝ ψ (t, γ_c t)) t₀ :=
        (hfd_cd.contDiffAt (hU_log_open.mem_nhds hpt_U)).comp t₀ h1
      have h3 : ContDiffAt ℝ ∞ (fun t : ℝ => ((0 : ℝ), v_c t)) t₀ :=
        contDiffAt_const.prod (hv_c_cd.contDiffAt (hV_open.mem_nhds ht₀V))
      exact h2.clm_apply h3
    exact hcomp_cd.congr_of_eventuallyEq
      (Filter.eventually_of_mem (hV'_open.mem_nhds ht₀V') hM_eq_V')
  have hM_cd : ContDiff ℝ ∞ M := by
    have hM_sum : M = fun t => ∑ j : Fin A_src.n,
        (ContinuousLinearMap.proj (R := ℝ) j).smulRight (M t (Pi.single j 1)) := by
      ext t v i
      have hv : v = ∑ j : Fin A_src.n, v j • (Pi.single j (1 : ℝ) : Fin A_src.n → ℝ) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv]
      simp only [map_sum, _root_.map_smul, ContinuousLinearMap.sum_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hM_sum]
    refine ContDiff.sum fun j _ => ?_
    exact (ContinuousLinearMap.smulRightL ℝ (Fin A_src.n → ℝ) (Fin A_tgt.n → ℝ)
      (ContinuousLinearMap.proj (R := ℝ) j)).contDiff.comp (hcol_cd j)
  exact ⟨M, hM_cd, hM_per, hM_eq⟩

private lemma exists_patch_radius {X : FloerCylinderInput} (c : FloerNormChoice X) :
    ∃ R_p : ℝ, 0 ≤ R_p ∧ ∀ (j : Fin c.m) (y : PlaneCoord), y ∈ (c.patch j).region → |y 1| ≤ R_p := by
  have hbd : ∀ j : Fin c.m, ∃ Rj : ℝ, 0 ≤ Rj ∧
      ∀ y ∈ (c.patch j).region, |y 1| ≤ Rj := by
    intro j
    obtain ⟨B, hB⟩ := (c.patch j).isCompact_closure.exists_bound_of_continuousOn
      (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.continuousOn
    refine ⟨max B 0, le_max_right _ _, fun y hy => ?_⟩
    have h1 : |y 1| ≤ B := by simpa only [Real.norm_eq_abs] using hB y (subset_closure hy)
    exact h1.trans (le_max_left _ _)
  choose Rj hRj_nn hRj using hbd
  refine ⟨∑ j : Fin c.m, Rj j, Finset.sum_nonneg fun j _ => hRj_nn j, fun j y hy => ?_⟩
  exact (hRj j y hy).trans (Finset.single_le_sum (fun i _ => hRj_nn i) (Finset.mem_univ j))

private lemma chartSobolevNorm_eq_zero_of_ae_zero {U : Set PlaneCoord} {k : ℕ}
    {f : PlaneCoord → ℝ} (hf : f =ᵐ[volume.restrict U] 0) :
    chartSobolevNorm U k 2 f = 0 := by
  have hjet : HasChartWeakJet U k 2 f (fun _ _ => 0) := by
    intro ab _
    have hw : ∀ w : List PlaneCoord, chartWeakDerivWord U w f (fun _ => (0 : ℝ)) := by
      intro w
      induction w with
      | nil => exact hf
      | cons v w ih => exact ⟨fun _ => 0, ih, weakDeriv_zero' U v⟩
    exact ⟨hw _, Memℒp.zero⟩
  have hpow0 : chartSobolevNormPow U k 2 f = 0 := by
    refine le_antisymm ?_ (zero_le _)
    calc chartSobolevNormPow U k 2 f
        ≤ chartJetNormPow U k 2 (fun _ _ => 0) := iInf₂_le (fun _ _ => (0 : ℝ)) hjet
      _ = 0 := by simp [chartJetNormPow]
  simp [chartSobolevNorm, chartSobolevENorm, hpow0]

/-- When a target form `η` vanishes outside the `b`-end beyond all patches and `cut`,
its norm in `m.Y` equals the sum of the two components' `b`-end tail norms. -/
private lemma targetNorm_eq_single_end_tail
    {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    (m : FloerModelledDatum T p q k δ) (b : Bool) {R_p : ℝ}
    (hRp : ∀ (j : Fin m.tgt.choice.m) (y : PlaneCoord),
      y ∈ (m.tgt.choice.patch j).region → |y 1| ≤ R_p)
    {w : m.Y} {η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)}
    (hw : m.tgt.rel w η)
    (hvan : ∀ᵐ y : PlaneCoord, y 1 ≤ max R_p m.tgt.choice.cut → η (reflectAt b y) = 0) :
    ‖w‖ = ∑ d : Fin 2, floerTailNorm (k - 1) δ m.tgt.choice.cut
      (m.stage.includeData.1.raw.tubeExpr b (m.tgt.choice.tube b)
        (fun y => η y (planeDir d))) := by
  rw [m.tgt.isRealization.norm_rep w η hw]
  unfold FloerNormChoice.targetNorm FloerNormChoice.alongNorm
  refine Finset.sum_congr rfl fun d _ => ?_
  have hhref : ∀ y : PlaneCoord, reflectAt b (reflectAt b y) = y := fun y => by
    cases b <;> ext i <;> fin_cases i <;> simp [reflectAt, planeDir]; ring
  have hvan_plain : ∀ᵐ y : PlaneCoord,
      (if b then y 1 else -y 1) ≤ max R_p m.tgt.choice.cut → η y = 0 := by
    cases b with
    | true => exact hvan
    | false =>
      have hmp := (ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.reflIso false).measurePreserving
      have href_eq : ∀ y : PlaneCoord,
          (ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.reflIso false) y =
            reflectAt false y := fun y => by
        ext i; fin_cases i <;>
          simp [ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.reflIso,
            Tube.refl1, reflectAt, planeDir]; ring
      filter_upwards [hmp.quasiMeasurePreserving.ae hvan] with y hy hle
      rw [href_eq] at hy
      have h1 : (reflectAt false y) 1 = -y 1 := by simp [reflectAt, planeDir]; ring
      have h2 := hy (by rw [h1]; exact hle)
      rwa [hhref] at h2
  -- 1. All patch norms vanish
  have hpatches : ∑ j : Fin m.tgt.choice.m,
      chartSobolevNormVec (m.tgt.choice.patch j).region (k - 1) 2
        ((m.tgt.choice.patch j).expr (fun y => η y (planeDir d))) = 0 := by
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun i _ => ?_
    refine chartSobolevNorm_eq_zero_of_ae_zero ?_
    filter_upwards [ae_restrict_of_ae hvan_plain,
      ae_restrict_mem (m.tgt.choice.patch j).isOpen_region.measurableSet] with y hy hyP
    have habs : |y 1| ≤ R_p := hRp j y hyP
    have hle : (if b then y 1 else -y 1) ≤ max R_p m.tgt.choice.cut := by
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact (neg_le_abs (y 1)).trans (habs.trans (le_max_left _ _))
      · simp only [↓reduceIte]
        exact (le_abs_self (y 1)).trans (habs.trans (le_max_left _ _))
    simp [FloerPatch.expr, hy hle]
  -- 2. The opposite end `!b` tail norm vanishes
  have hopp : floerTailNorm (k - 1) δ m.tgt.choice.cut
      (m.stage.includeData.1.raw.tubeExpr (!b) (m.tgt.choice.tube (!b))
        (fun y => η y (planeDir d))) = 0 := by
    have h0 : m.stage.includeData.1.raw.tubeExpr (!b) (m.tgt.choice.tube (!b))
        (fun y => η y (planeDir d)) =ᵐ[volume.restrict (endStrip m.tgt.choice.cut)]
        fun _ => (0 : Fin (m.tgt.choice.tube (!b)).n → ℝ) := by
      have hae_opp : ∀ᵐ y : PlaneCoord,
          -y 1 ≤ max R_p m.tgt.choice.cut → η (reflectAt (!b) y) = 0 := by
        cases b with
        | true =>
          have hmp := (ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.reflIso false).measurePreserving
          have href_eq : ∀ y : PlaneCoord,
              (ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.reflIso false) y =
                reflectAt false y := fun y => by
            ext i; fin_cases i <;>
              simp [ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.reflIso,
                Tube.refl1, reflectAt, planeDir]; ring
          filter_upwards [hmp.quasiMeasurePreserving.ae hvan_plain] with y hy hle
          rw [href_eq] at hy
          have h1 : (reflectAt false y) 1 = -y 1 := by simp [reflectAt, planeDir]; ring
          exact hy (by simp only [↓reduceIte, h1]; exact hle)
        | false =>
          filter_upwards [hvan_plain] with y hy hle
          exact hy (by simpa only [Bool.false_eq_true, ↓reduceIte] using hle)
      filter_upwards [ae_restrict_of_ae hae_opp,
        ae_restrict_mem (isOpen_endStrip' m.tgt.choice.cut).measurableSet] with y hy hyS
      have hcut0 : 0 ≤ m.tgt.choice.cut := m.tgt.choice.zero_le_cut
      have hy1 : m.tgt.choice.cut < y 1 := hyS
      have hη0 : η (reflectAt (!b) y) = 0 :=
        hy (by linarith [le_max_right R_p m.tgt.choice.cut])
      simp [FloerCylinderInput.tubeExpr, hη0]
    rw [(floerTailNorm_congr_ae h0).2, floerTailNorm_zero']
  change (∑ j : Fin m.tgt.choice.m,
      chartSobolevNormVec (m.tgt.choice.patch j).region (k - 1) 2
        ((m.tgt.choice.patch j).expr (fun y => η y (planeDir d)))) +
      ∑ b' : Bool, floerTailNorm (k - 1) δ m.tgt.choice.cut
        (m.stage.includeData.1.raw.tubeExpr b' (m.tgt.choice.tube b')
          (fun y => η y (planeDir d))) = _
  rw [hpatches, zero_add]
  cases b
  · rw [Fintype.sum_bool]
    change floerTailNorm (k - 1) δ m.tgt.choice.cut
      (m.stage.includeData.1.raw.tubeExpr true (m.tgt.choice.tube true)
        (fun y => η y (planeDir d))) = 0 at hopp
    rw [hopp, zero_add]
  · rw [Fintype.sum_bool]
    change floerTailNorm (k - 1) δ m.tgt.choice.cut
      (m.stage.includeData.1.raw.tubeExpr false (m.tgt.choice.tube false)
        (fun y => η y (planeDir d))) = 0 at hopp
    rw [hopp, add_zero]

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

end TubeMatrixAndL2

/-! ### Section 6.3: Neumann Series and Step-1 Projection Error on `gR.d₂₃` -/

section PureNeumann

/-- Abstract Banach Neumann series with respect to a splitting `R₁ ∘ S₁ + R₂ ∘ S₂ = id`. -/
private lemma exists_neumann_solution
    {Y Y₁ Y₂ : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
    [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂]
    (S₁ : Y →L[ℝ] Y₁) (S₂ : Y →L[ℝ] Y₂)
    (R₁ : Y₁ →L[ℝ] Y) (R₂ : Y₂ →L[ℝ] Y)
    (E : Y →L[ℝ] Y)
    (hsplit : ∀ y : Y, R₁ (S₁ y) + R₂ (S₂ y) = y)
    (hcontr : ∀ y : Y, ‖S₁ (E y)‖ + ‖S₂ (E y)‖ ≤ (1 / 2 : ℝ) * (‖S₁ y‖ + ‖S₂ y‖))
    (y₀ : Y) :
    ∃ ζ : Y, ζ + E ζ = y₀ ∧ ‖S₁ ζ‖ + ‖S₂ ζ‖ ≤ 2 * (‖S₁ y₀‖ + ‖S₂ y₀‖) := by
  let u : ℕ → Y := fun n => (-1 : ℝ) ^ n • (E^[n] y₀)
  have hu_S : ∀ n : ℕ, ‖S₁ (u n)‖ + ‖S₂ (u n)‖ ≤ (1 / 2 : ℝ) ^ n * (‖S₁ y₀‖ + ‖S₂ y₀‖) := by
    intro n
    induction n with
    | zero => simp [u]
    | succ n ih =>
      have hsucc : u (n + 1) = (-1 : ℝ) • E (u n) := by
        simp only [u, Function.iterate_succ_apply', _root_.map_smul, smul_smul]
        rw [pow_succ']
      rw [hsucc]
      simp only [_root_.map_smul, norm_smul, Real.norm_eq_abs, abs_neg, abs_one, one_mul]
      calc ‖S₁ (E (u n))‖ + ‖S₂ (E (u n))‖
          ≤ (1 / 2 : ℝ) * (‖S₁ (u n)‖ + ‖S₂ (u n)‖) := hcontr (u n)
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n * (‖S₁ y₀‖ + ‖S₂ y₀‖)) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (1 / 2 : ℝ) ^ (n + 1) * (‖S₁ y₀‖ + ‖S₂ y₀‖) := by rw [pow_succ']; ring
  have hnorm_u : ∀ n : ℕ,
      ‖u n‖ ≤ (‖R₁‖ + ‖R₂‖) * (‖S₁ y₀‖ + ‖S₂ y₀‖) * (1 / 2 : ℝ) ^ n := by
    intro n
    have hsp := hsplit (u n)
    calc ‖u n‖ = ‖R₁ (S₁ (u n)) + R₂ (S₂ (u n))‖ := by rw [hsp]
      _ ≤ ‖R₁ (S₁ (u n))‖ + ‖R₂ (S₂ (u n))‖ := norm_add_le _ _
      _ ≤ ‖R₁‖ * ‖S₁ (u n)‖ + ‖R₂‖ * ‖S₂ (u n)‖ := add_le_add (R₁.le_opNorm _) (R₂.le_opNorm _)
      _ ≤ (‖R₁‖ + ‖R₂‖) * (‖S₁ (u n)‖ + ‖S₂ (u n)‖) := by
          nlinarith [norm_nonneg R₁, norm_nonneg R₂, norm_nonneg (S₁ (u n)), norm_nonneg (S₂ (u n))]
      _ ≤ (‖R₁‖ + ‖R₂‖) * ((1 / 2 : ℝ) ^ n * (‖S₁ y₀‖ + ‖S₂ y₀‖)) :=
          mul_le_mul_of_nonneg_left (hu_S n) (add_nonneg (norm_nonneg R₁) (norm_nonneg R₂))
      _ = (‖R₁‖ + ‖R₂‖) * (‖S₁ y₀‖ + ‖S₂ y₀‖) * (1 / 2 : ℝ) ^ n := by ring
  have hgeom : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hsum : Summable u :=
    Summable.of_norm_bounded _ (hgeom.mul_left ((‖R₁‖ + ‖R₂‖) * (‖S₁ y₀‖ + ‖S₂ y₀‖))) hnorm_u
  refine ⟨∑' n : ℕ, u n, ?_, ?_⟩
  · -- `ζ + E ζ = y₀` by telescoping `E (u n) = -u (n + 1)`
    have hE_sum : E (∑' n : ℕ, u n) = ∑' n : ℕ, E (u n) := E.map_tsum hsum
    have hE_neg : ∀ n : ℕ, E (u n) = -u (n + 1) := fun n => by
      simp only [u, Function.iterate_succ_apply', _root_.map_smul]
      rw [pow_succ', neg_one_mul, neg_smul, neg_neg]
    rw [hE_sum]
    simp_rw [hE_neg]
    rw [tsum_neg, tsum_eq_zero_add hsum, add_neg_cancel_right]
    simp [u]
  · -- `‖S₁ ζ‖ + ‖S₂ ζ‖ ≤ 2 * (‖S₁ y₀‖ + ‖S₂ y₀‖)`
    have hS1_sum : Summable (fun n : ℕ => ‖S₁ (u n)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun n => (le_add_of_nonneg_right (norm_nonneg (S₂ (u n)))).trans (hu_S n))
        (hgeom.mul_right _)
    have hS2_sum : Summable (fun n : ℕ => ‖S₂ (u n)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun n => (le_add_of_nonneg_left (norm_nonneg (S₁ (u n)))).trans (hu_S n))
        (hgeom.mul_right _)
    have h1 : ‖S₁ (∑' n : ℕ, u n)‖ ≤ ∑' n : ℕ, ‖S₁ (u n)‖ := by
      rw [S₁.map_tsum hsum]
      exact norm_tsum_le_tsum_norm hS1_sum
    have h2 : ‖S₂ (∑' n : ℕ, u n)‖ ≤ ∑' n : ℕ, ‖S₂ (u n)‖ := by
      rw [S₂.map_tsum hsum]
      exact norm_tsum_le_tsum_norm hS2_sum
    calc ‖S₁ (∑' n : ℕ, u n)‖ + ‖S₂ (∑' n : ℕ, u n)‖
        ≤ (∑' n : ℕ, ‖S₁ (u n)‖) + (∑' n : ℕ, ‖S₂ (u n)‖) := add_le_add h1 h2
      _ = ∑' n : ℕ, (‖S₁ (u n)‖ + ‖S₂ (u n)‖) := (tsum_add hS1_sum hS2_sum).symm
      _ ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ n * (‖S₁ y₀‖ + ‖S₂ y₀‖) :=
          tsum_le_tsum hu_S (hS1_sum.add hS2_sum) (hgeom.mul_right _)
      _ = (∑' n : ℕ, (1 / 2 : ℝ) ^ n) * (‖S₁ y₀‖ + ‖S₂ y₀‖) := tsum_mul_right
      _ = 2 * (‖S₁ y₀‖ + ‖S₂ y₀‖) := by
          rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

end PureNeumann

section Step1Error

private lemma m2_map_left_eq
    {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    (D : SmoothTripleData T p q r s k δ) (t : FloerTime) (s' : ℝ)
    (hs' : s' ≤ -(D.R₀ : ℝ) - 1) :
    D.m₂.stage.map.u (t, s') = r.loop t := by
  obtain ⟨t₀, rfl⟩ := Quotient.exists_rep t
  have h1 : (!₂[t₀, s'] : PlaneCoord) 1 = s' := rfl
  have h0 : (!₂[t₀, s'] : PlaneCoord) 0 = t₀ := rfl
  have hneg : s' < 0 := by linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
  have h := D.hSmooth₂.2 !₂[t₀, s'] (by rw [h1, abs_of_neg hneg]; linarith)
  change D.m₂.stage.map.u (((!₂[t₀, s'] : PlaneCoord) 0 : FloerTime), (!₂[t₀, s'] : PlaneCoord) 1) = _ at h
  rw [h0, h1, if_neg (not_le.mpr hneg)] at h
  exact h

private lemma m3_map_right_eq
    {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    (D : SmoothTripleData T p q r s k δ) (t : FloerTime) (s' : ℝ)
    (hs' : (D.R₀ : ℝ) + 1 ≤ s') :
    D.m₃.stage.map.u (t, s') = r.loop t := by
  obtain ⟨t₀, rfl⟩ := Quotient.exists_rep t
  have h1 : (!₂[t₀, s'] : PlaneCoord) 1 = s' := rfl
  have h0 : (!₂[t₀, s'] : PlaneCoord) 0 = t₀ := rfl
  have hpos : 0 ≤ s' := by linarith [Nat.cast_nonneg (α := ℝ) D.R₀]
  have h := D.hSmooth₃.2 !₂[t₀, s'] (by rw [h1, abs_of_nonneg hpos]; linarith)
  change D.m₃.stage.map.u (((!₂[t₀, s'] : PlaneCoord) 0 : FloerTime), (!₂[t₀, s'] : PlaneCoord) 1) = _ at h
  rw [h0, h1, if_pos hpos] at h
  exact h

private lemma mfderiv_tube_congr_pt
    {T : FloerTarget} {r : FloerEnd T} (A : FloerTube r) (τ : FloerTime)
    {q₁ q₂ : T.M} (hq : q₁ = q₂) (v : T.E) :
    (mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log τ) q₁ v : Fin A.n → ℝ) =
      mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log τ) q₂ v := by
  subst hq; rfl

/-- Step-1 contraction bound for `E_err` on `gR.d₂₃`. -/
private lemma step1_contraction_bound
    {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    {D : SmoothTripleData T p q r s k δ} {L'₂ L'₁ : ℝ}
    (gR : RightIteratedGluing D L'₂ L'₁)
    (ops : D23SplitGlueOps gR)
    (Q₂ : D.m₂.Y →L[ℝ] Aux D.C₂.n × D.m₂.W)
    (Q₃ : D.m₃.Y →L[ℝ] Aux D.C₃.n × D.m₃.W)
    (inv : D23ApproxInvData gR ops Q₂ Q₃)
    {Rp₂ Rp₃ Bcut : ℝ}
    (hRp₂ : ∀ (j : Fin D.m₂.tgt.choice.m) (y : PlaneCoord),
      y ∈ (D.m₂.tgt.choice.patch j).region → |y 1| ≤ Rp₂)
    (hRp₃ : ∀ (j : Fin D.m₃.tgt.choice.m) (y : PlaneCoord),
      y ∈ (D.m₃.tgt.choice.patch j).region → |y 1| ≤ Rp₃)
    (hBcut_nn : 0 ≤ Bcut)
    (hBcut : ∀ j ≤ k - 1, ∀ t : ℝ, |iteratedDeriv j (deriv floerCut) t| ≤ Bcut)
    (M32 : Fin 2 → ℝ → (Fin (D.m₃.src.choice.tube true).n → ℝ) →L[ℝ]
      (Fin (D.m₂.tgt.choice.tube false).n → ℝ))
    (hM32_eq : ∀ (d : Fin 2) (y : PlaneCoord) (v : TangentSpace T.I (r.loop (y 0 : FloerTime))),
      let A₂t : FloerTube r := D.m₂.tgt.choice.tube false
      let A₃s : FloerTube r := D.m₃.src.choice.tube true
      mfderiv T.I 𝓘(ℝ, Fin A₂t.n → ℝ) (A₂t.log (y 0 : FloerTime)) (r.loop (y 0 : FloerTime))
        (projDs r D.m₂.stage.path.minus y v (planeDir d)) =
      M32 d (y 0) (mfderiv T.I 𝓘(ℝ, Fin A₃s.n → ℝ)
        (A₃s.log (y 0 : FloerTime)) (r.loop (y 0 : FloerTime)) v))
    (M23 : Fin 2 → ℝ → (Fin (D.m₂.src.choice.tube false).n → ℝ) →L[ℝ]
      (Fin (D.m₃.tgt.choice.tube true).n → ℝ))
    (hM23_eq : ∀ (d : Fin 2) (y : PlaneCoord) (v : TangentSpace T.I (r.loop (y 0 : FloerTime))),
      let A₃t : FloerTube r := D.m₃.tgt.choice.tube true
      let A₂s : FloerTube r := D.m₂.src.choice.tube false
      mfderiv T.I 𝓘(ℝ, Fin A₃t.n → ℝ) (A₃t.log (y 0 : FloerTime)) (r.loop (y 0 : FloerTime))
        (projDs r D.m₂.stage.path.minus y v (planeDir d)) =
      M23 d (y 0) (mfderiv T.I 𝓘(ℝ, Fin A₂s.n → ℝ)
        (A₂s.log (y 0 : FloerTime)) (r.loop (y 0 : FloerTime)) v))
    (CM32 CM23 : Fin 2 → ℝ)
    (hCM32_nn : ∀ d : Fin 2, 0 ≤ CM32 d)
    (hCM32 : ∀ (d : Fin 2) (N₀ : ℝ) (g : PlaneCoord → Fin (D.m₃.src.choice.tube true).n → ℝ),
      IsFloerTail (k - 1) δ N₀ g →
      IsFloerTail (k - 1) δ (N₀ + 1) (fun y => M32 d (y 0) (g y)) ∧
      floerTailNorm (k - 1) δ (N₀ + 1) (fun y => M32 d (y 0) (g y)) ≤
        CM32 d * floerTailNorm (k - 1) δ N₀ g)
    (hCM23_nn : ∀ d : Fin 2, 0 ≤ CM23 d)
    (hCM23 : ∀ (d : Fin 2) (N₀ : ℝ) (g : PlaneCoord → Fin (D.m₂.src.choice.tube false).n → ℝ),
      IsFloerTail (k - 1) δ N₀ g →
      IsFloerTail (k - 1) δ (N₀ + 1) (fun y => M23 d (y 0) (g y)) ∧
      floerTailNorm (k - 1) δ (N₀ + 1) (fun y => M23 d (y 0) (g y)) ≤
        CM23 d * floerTailNorm (k - 1) δ N₀ g)
    {R_geom : ℝ}
    (hL_geom : 2 * R_geom + 12 ≤ L'₂)
    (hRg_R0 : (D.R₀ : ℝ) ≤ R_geom) (hRg_Rp2 : Rp₂ ≤ R_geom) (hRg_Rp3 : Rp₃ ≤ R_geom)
    (hRg_c2t : D.m₂.tgt.choice.cut ≤ R_geom) (hRg_c3t : D.m₃.tgt.choice.cut ≤ R_geom)
    (hRg_c2s : D.m₂.src.choice.cut ≤ R_geom) (hRg_c3s : D.m₃.src.choice.cut ≤ R_geom)
    (hexp_half : (tailCutoffConst (k - 1) Bcut *
      ((CM32 0 + CM32 1) * ‖Q₃‖ + (CM23 0 + CM23 1) * ‖Q₂‖) + 1) * Real.exp (-δ * L'₂) ≤ 1 / 2)
    (η : gR.d₂₃.glued.Y) :
    ‖ops.S_pos (inv.E_err η)‖ + ‖ops.S_neg (inv.E_err η)‖ ≤
      (1 / 2 : ℝ) * (‖ops.S_pos η‖ + ‖ops.S_neg η‖) := by
  have hδ_pos : 0 < δ := D.m₂.stage.small.2.1
  have hRg_nn : 0 ≤ R_geom := (Nat.cast_nonneg (α := ℝ) D.R₀).trans hRg_R0
  set Ccut : ℝ := tailCutoffConst (k - 1) Bcut
  have hCcut_nn : 0 ≤ Ccut := tailCutoffConst_nonneg (k - 1) hBcut_nn
  have hd_cd : ContDiff ℝ ∞ (deriv floerCut) := (contDiff_infty_iff_deriv.mp contDiff_floerCut').2
  let A₂s : FloerTube r := D.m₂.src.choice.tube false
  let A₂t : FloerTube r := D.m₂.tgt.choice.tube false
  let A₃s : FloerTube r := D.m₃.src.choice.tube true
  let A₃t : FloerTube r := D.m₃.tgt.choice.tube true
  -- 7a. Bound `‖ops.S_pos (inv.E_err η)‖`
  have hpos_le : ‖ops.S_pos (inv.E_err η)‖ ≤
      Ccut * (CM32 0 + CM32 1) * Real.exp (-δ * L'₂) * ‖Q₃‖ * ‖ops.S_neg η‖ := by
    obtain ⟨ξ₃, hξ₃⟩ := D.m₃.src.isRealization.exists_rep (Q₃ (ops.S_neg η)).2
    obtain ⟨θp, hθp⟩ := D.m₂.tgt.isRealization.exists_rep (ops.S_pos (inv.E_err η))
    have hform := inv.hS_pos_E η ξ₃ θp hξ₃ hθp
    have hvan : ∀ᵐ y : PlaneCoord, y 1 ≤ max Rp₂ D.m₂.tgt.choice.cut → θp (reflectAt false y) = 0 := by
      have hmp := (ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.reflIso false).measurePreserving
      have href_eq : ∀ y : PlaneCoord,
          (ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.reflIso false) y =
            reflectAt false y := fun y => by
        ext i; fin_cases i <;>
          simp [ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.reflIso,
            Tube.refl1, reflectAt, planeDir]; ring
      filter_upwards [hmp.quasiMeasurePreserving.ae hform] with y hy hy_le
      rw [href_eq] at hy
      rw [hy]
      have h1 : (reflectAt false y) 1 = -y 1 := by simp [reflectAt, planeDir]; ring
      rw [h1]
      have harg : -(-y 1) - L'₂ / 2 + 2 ≤ 1 := by linarith [max_le hRg_Rp2 hRg_c2t]
      rw [deriv_floerCut_eq_zero_of_not_mem (Or.inl harg), neg_zero, zero_smul]
    rw [targetNorm_eq_single_end_tail D.m₂ false hRp₂ hθp hvan]
    have hcomp : ∀ d : Fin 2,
        floerTailNorm (k - 1) δ D.m₂.tgt.choice.cut
          (D.m₂.stage.includeData.1.raw.tubeExpr false A₂t (fun y => θp y (planeDir d))) ≤
        Ccut * CM32 d * Real.exp (-δ * L'₂) * ‖Q₃‖ * ‖ops.S_neg η‖ := by
      intro d
      let f_sh : ℝ → ℝ := fun s => deriv floerCut (s + (-L'₂ / 2 + 2))
      have hf_sh_cd : ContDiff ℝ ∞ f_sh := hd_cd.comp (contDiff_id.add contDiff_const)
      let φp : ℝ → ℝ := fun s => -f_sh s
      have hφp_cd : ContDiff ℝ ∞ φp := hf_sh_cd.neg
      have hφp0 : ∀ s : ℝ, s ≤ (L'₂ / 2 - 2) + 1 / 2 ∨ L'₂ / 2 ≤ s → φp s = 0 := fun s hs => by
        dsimp only [φp, f_sh]
        rcases hs with h1 | h2
        · rw [deriv_floerCut_eq_zero_of_not_mem (Or.inl (by linarith)), neg_zero]
        · rw [deriv_floerCut_eq_zero_of_not_mem (Or.inr (by linarith)), neg_zero]
      have hφpB : ∀ j ≤ k - 1, ∀ s : ℝ, |iteratedDeriv j φp s| ≤ Bcut := fun j hj s => by
        dsimp only [φp]
        rw [iteratedDeriv_neg_fun f_sh hf_sh_cd]
        dsimp only [f_sh]
        rw [iteratedDeriv_comp_add (deriv floerCut) hd_cd, abs_neg]
        exact hBcut j hj _
      let g₃ : PlaneCoord → Fin A₃s.n → ℝ :=
        D.m₃.stage.includeData.1.raw.tubeExpr true A₃s ξ₃
      have hg₃_tail : IsFloerTail (k - 1) δ D.m₃.src.choice.cut g₃ :=
        (floerTailNorm_mono_order (Nat.sub_le k 1)
          ((D.m₃.src.isRealization.rep_mem _ _ hξ₃).2.2 true)).1
      have hM_mul := hCM32 d D.m₃.src.choice.cut g₃ hg₃_tail
      have hcut_mul := floerTailNorm_reflectShift_cutoff_le (n := A₂t.n) (m := k - 1)
        (δ := δ) (N := D.m₂.tgt.choice.cut) (M₁ := L'₂ / 2 - 2) (M₂ := L'₂ / 2)
        (N_src := D.m₃.src.choice.cut + 1) (L := L'₂) (B := Bcut)
        hδ_pos.le (by linarith) (by linarith) (by linarith) hBcut_nn
        hφp_cd hφp0 hφpB hM_mul.1
      have hae_eq : D.m₂.stage.includeData.1.raw.tubeExpr false A₂t (fun y => θp y (planeDir d))
          =ᵐ[volume.restrict (endStrip D.m₂.tgt.choice.cut)]
          fun y => φp (y 1) • M32 d ((reflectShift L'₂ y) 0) (g₃ (reflectShift L'₂ y)) := by
        have hmp := (ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.reflIso false).measurePreserving
        have href_eq : ∀ y : PlaneCoord,
            (ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.reflIso false) y =
              reflectAt false y := fun y => by
          ext i; fin_cases i <;>
            simp [ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.reflIso,
              Tube.refl1, reflectAt, planeDir]; ring
        filter_upwards [ae_restrict_of_ae (hmp.quasiMeasurePreserving.ae hform)] with y hy
        rw [href_eq] at hy
        have hy1_r : (reflectAt false y) 1 = -y 1 := by simp [reflectAt, planeDir]; ring
        have hy0_r : (reflectAt false y) 0 = y 0 := by simp [reflectAt, planeDir]
        have harg_eq : reflectAt false y + !₂[0, 2 * L'₂] = reflectShift L'₂ y := by
          ext i; fin_cases i <;> simp [reflectAt, reflectShift, planeDir]; ring
        have hφ_eq : -deriv floerCut (-(reflectAt false y) 1 - L'₂ / 2 + 2) = φp (y 1) := by
          dsimp only [φp, f_sh]; rw [hy1_r]; ring_nf
        by_cases hsupp : y 1 ≤ L'₂ / 2 - 2 + 1 / 2 ∨ L'₂ / 2 ≤ y 1
        · have hφ0 : φp (y 1) = 0 := hφp0 (y 1) hsupp
          have hθ0 : θp (reflectAt false y) = 0 := by
            rw [hy, hφ_eq, hφ0, zero_smul]
          simp [FloerCylinderInput.tubeExpr, hθ0, hφ0]
        · push_neg at hsupp
          have hout2 : D.m₂.stage.map.outward false y = r.loop (y 0 : FloerTime) :=
            m2_map_left_eq D (y 0 : FloerTime) (-y 1) (by linarith)
          have hout3 : D.m₃.stage.map.outward true (reflectShift L'₂ y) = r.loop (y 0 : FloerTime) := by
            change D.m₃.stage.map.u (((reflectShift L'₂ y) 0 : FloerTime), (reflectShift L'₂ y) 1) = _
            rw [reflectShift_zero, reflectShift_one]
            exact m3_map_right_eq D (y 0 : FloerTime) (2 * L'₂ - y 1) (by linarith)
          have hte : D.m₂.stage.includeData.1.raw.tubeExpr false A₂t (fun z => θp z (planeDir d)) y =
              φp (y 1) • mfderiv T.I 𝓘(ℝ, Fin A₂t.n → ℝ) (A₂t.log (y 0 : FloerTime))
                (r.loop (y 0 : FloerTime))
                (projDs r D.m₂.stage.path.minus y (ξ₃ (reflectShift L'₂ y)) (planeDir d)) := by
            have hproj_y0 : projDs r D.m₂.stage.path.minus (reflectAt false y)
                (ξ₃ (reflectShift L'₂ y)) (planeDir d) =
                projDs r D.m₂.stage.path.minus y (ξ₃ (reflectShift L'₂ y)) (planeDir d) := by
              unfold projDs; rw [hy0_r]
            change mfderiv T.I 𝓘(ℝ, Fin A₂t.n → ℝ) (A₂t.log (y 0 : FloerTime))
                (D.m₂.stage.map.outward false y) (θp (reflectAt false y) (planeDir d)) = _
            rw [hy, hφ_eq, harg_eq]
            change mfderiv T.I 𝓘(ℝ, Fin A₂t.n → ℝ) (A₂t.log (y 0 : FloerTime))
                (D.m₂.stage.map.outward false y)
                (φp (y 1) • projDs r D.m₂.stage.path.minus (reflectAt false y)
                  (ξ₃ (reflectShift L'₂ y)) (planeDir d)) = _
            rw [hproj_y0, _root_.map_smul]
            exact congrArg (φp (y 1) • ·) (mfderiv_tube_congr_pt A₂t (y 0 : FloerTime) hout2 _)
          rw [hte, hM32_eq d y (ξ₃ (reflectShift L'₂ y)), reflectShift_zero]
          congr 2
          exact (mfderiv_tube_congr_pt A₃s (y 0 : FloerTime) hout3 (ξ₃ (reflectShift L'₂ y))).symm
      rw [(floerTailNorm_congr_ae hae_eq).2]
      have hexp_eq : Real.exp (2 * δ * (L'₂ / 2 - L'₂)) = Real.exp (-δ * L'₂) := by
        congr 1; ring
      have hg3_norm : floerTailNorm (k - 1) δ D.m₃.src.choice.cut g₃ ≤ ‖Q₃‖ * ‖ops.S_neg η‖ := by
        calc floerTailNorm (k - 1) δ D.m₃.src.choice.cut g₃
            ≤ floerTailNorm k δ D.m₃.src.choice.cut g₃ :=
              (floerTailNorm_mono_order (Nat.sub_le k 1)
                ((D.m₃.src.isRealization.rep_mem _ _ hξ₃).2.2 true)).2
          _ ≤ D.m₃.src.choice.sourceNorm ξ₃ := by
              unfold FloerNormChoice.sourceNorm FloerNormChoice.alongNorm
              have h1 : 0 ≤ ∑ j : Fin D.m₃.src.choice.m,
                  chartSobolevNormVec (D.m₃.src.choice.patch j).region k 2
                    ((D.m₃.src.choice.patch j).expr ξ₃) :=
                Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
              have h2 : floerTailNorm k δ D.m₃.src.choice.cut g₃ ≤
                  ∑ b' : Bool, floerTailNorm k δ D.m₃.src.choice.cut
                    (D.m₃.stage.includeData.1.raw.tubeExpr b' (D.m₃.src.choice.tube b') ξ₃) :=
                Finset.single_le_sum
                  (f := fun b' : Bool => floerTailNorm k δ D.m₃.src.choice.cut
                    (D.m₃.stage.includeData.1.raw.tubeExpr b' (D.m₃.src.choice.tube b') ξ₃))
                  (fun _ _ => floerTailNorm_nonneg) (Finset.mem_univ true)
              exact le_add_of_nonneg_of_le h1 h2
          _ = ‖(Q₃ (ops.S_neg η)).2‖ := (D.m₃.src.isRealization.norm_rep _ ξ₃ hξ₃).symm
          _ ≤ ‖Q₃ (ops.S_neg η)‖ := norm_snd_le _
          _ ≤ ‖Q₃‖ * ‖ops.S_neg η‖ := Q₃.le_opNorm _
      calc floerTailNorm (k - 1) δ D.m₂.tgt.choice.cut
            (fun y => φp (y 1) • M32 d ((reflectShift L'₂ y) 0) (g₃ (reflectShift L'₂ y)))
          ≤ Ccut * Real.exp (-δ * L'₂) *
              floerTailNorm (k - 1) δ (D.m₃.src.choice.cut + 1) (fun y => M32 d (y 0) (g₃ y)) := by
            rw [← hexp_eq]; exact hcut_mul.2
        _ ≤ Ccut * Real.exp (-δ * L'₂) * (CM32 d * floerTailNorm (k - 1) δ D.m₃.src.choice.cut g₃) :=
            mul_le_mul_of_nonneg_left hM_mul.2 (by positivity)
        _ ≤ Ccut * Real.exp (-δ * L'₂) * (CM32 d * (‖Q₃‖ * ‖ops.S_neg η‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg3_norm (hCM32_nn d)) (by positivity)
        _ = Ccut * CM32 d * Real.exp (-δ * L'₂) * ‖Q₃‖ * ‖ops.S_neg η‖ := by ring
    rw [Fin.sum_univ_two]
    calc floerTailNorm (k - 1) δ D.m₂.tgt.choice.cut
            (D.m₂.stage.includeData.1.raw.tubeExpr false A₂t (fun y => θp y (planeDir 0))) +
          floerTailNorm (k - 1) δ D.m₂.tgt.choice.cut
            (D.m₂.stage.includeData.1.raw.tubeExpr false A₂t (fun y => θp y (planeDir 1)))
        ≤ Ccut * CM32 0 * Real.exp (-δ * L'₂) * ‖Q₃‖ * ‖ops.S_neg η‖ +
          Ccut * CM32 1 * Real.exp (-δ * L'₂) * ‖Q₃‖ * ‖ops.S_neg η‖ :=
          add_le_add (hcomp 0) (hcomp 1)
      _ = Ccut * (CM32 0 + CM32 1) * Real.exp (-δ * L'₂) * ‖Q₃‖ * ‖ops.S_neg η‖ := by ring
  -- 7b. Bound `‖ops.S_neg (inv.E_err η)‖`
  have hneg_le : ‖ops.S_neg (inv.E_err η)‖ ≤
      Ccut * (CM23 0 + CM23 1) * Real.exp (-δ * L'₂) * ‖Q₂‖ * ‖ops.S_pos η‖ := by
    obtain ⟨ξ₂, hξ₂⟩ := D.m₂.src.isRealization.exists_rep (Q₂ (ops.S_pos η)).2
    obtain ⟨θn, hθn⟩ := D.m₃.tgt.isRealization.exists_rep (ops.S_neg (inv.E_err η))
    have hform := inv.hS_neg_E η ξ₂ θn hξ₂ hθn
    have hvan : ∀ᵐ y : PlaneCoord, y 1 ≤ max Rp₃ D.m₃.tgt.choice.cut → θn (reflectAt true y) = 0 := by
      filter_upwards [hform] with y hy hy_le
      rw [show reflectAt true y = y from rfl, hy]
      have harg : y 1 - L'₂ / 2 + 2 ≤ 1 := by linarith [max_le hRg_Rp3 hRg_c3t]
      rw [deriv_floerCut_eq_zero_of_not_mem (Or.inl harg), zero_smul]
    rw [targetNorm_eq_single_end_tail D.m₃ true hRp₃ hθn hvan]
    have hcomp : ∀ d : Fin 2,
        floerTailNorm (k - 1) δ D.m₃.tgt.choice.cut
          (D.m₃.stage.includeData.1.raw.tubeExpr true A₃t (fun y => θn y (planeDir d))) ≤
        Ccut * CM23 d * Real.exp (-δ * L'₂) * ‖Q₂‖ * ‖ops.S_pos η‖ := by
      intro d
      let φn : ℝ → ℝ := fun s => deriv floerCut (s + (-L'₂ / 2 + 2))
      have hφn_cd : ContDiff ℝ ∞ φn := hd_cd.comp (contDiff_id.add contDiff_const)
      have hφn0 : ∀ s : ℝ, s ≤ (L'₂ / 2 - 2) + 1 / 2 ∨ L'₂ / 2 ≤ s → φn s = 0 := fun s hs => by
        dsimp only [φn]
        rcases hs with h1 | h2
        · exact deriv_floerCut_eq_zero_of_not_mem (Or.inl (by linarith))
        · exact deriv_floerCut_eq_zero_of_not_mem (Or.inr (by linarith))
      have hφnB : ∀ j ≤ k - 1, ∀ s : ℝ, |iteratedDeriv j φn s| ≤ Bcut := fun j hj s => by
        dsimp only [φn]
        rw [iteratedDeriv_comp_add (deriv floerCut) hd_cd]
        exact hBcut j hj _
      let g₂ : PlaneCoord → Fin A₂s.n → ℝ :=
        D.m₂.stage.includeData.1.raw.tubeExpr false A₂s ξ₂
      have hg₂_tail : IsFloerTail (k - 1) δ D.m₂.src.choice.cut g₂ :=
        (floerTailNorm_mono_order (Nat.sub_le k 1)
          ((D.m₂.src.isRealization.rep_mem _ _ hξ₂).2.2 false)).1
      have hM_mul := hCM23 d D.m₂.src.choice.cut g₂ hg₂_tail
      have hcut_mul := floerTailNorm_reflectShift_cutoff_le (n := A₃t.n) (m := k - 1)
        (δ := δ) (N := D.m₃.tgt.choice.cut) (M₁ := L'₂ / 2 - 2) (M₂ := L'₂ / 2)
        (N_src := D.m₂.src.choice.cut + 1) (L := L'₂) (B := Bcut)
        hδ_pos.le (by linarith) (by linarith) (by linarith) hBcut_nn
        hφn_cd hφn0 hφnB hM_mul.1
      have hae_eq : D.m₃.stage.includeData.1.raw.tubeExpr true A₃t (fun y => θn y (planeDir d))
          =ᵐ[volume.restrict (endStrip D.m₃.tgt.choice.cut)]
          fun y => φn (y 1) • M23 d ((reflectShift L'₂ y) 0) (g₂ (reflectShift L'₂ y)) := by
        filter_upwards [ae_restrict_of_ae hform] with y hy
        have harg_eq : y + !₂[0, -2 * L'₂] = reflectAt false (reflectShift L'₂ y) := by
          ext i; fin_cases i <;> simp [reflectAt, reflectShift, planeDir]; ring
        have hφ_eq : deriv floerCut (y 1 - L'₂ / 2 + 2) = φn (y 1) := by
          dsimp only [φn]; ring_nf
        by_cases hsupp : y 1 ≤ L'₂ / 2 - 2 + 1 / 2 ∨ L'₂ / 2 ≤ y 1
        · have hφ0 : φn (y 1) = 0 := hφn0 (y 1) hsupp
          have hθ0 : θn y = 0 := by rw [hy, hφ_eq, hφ0, zero_smul]
          simp [FloerCylinderInput.tubeExpr, show reflectAt true y = y from rfl, hθ0, hφ0]
        · push_neg at hsupp
          have hout3 : D.m₃.stage.map.outward true y = r.loop (y 0 : FloerTime) :=
            m3_map_right_eq D (y 0 : FloerTime) (y 1) (by linarith)
          have hout2 : D.m₂.stage.map.outward false (reflectShift L'₂ y) = r.loop (y 0 : FloerTime) := by
            change D.m₂.stage.map.u (((reflectShift L'₂ y) 0 : FloerTime), -(reflectShift L'₂ y) 1) = _
            rw [reflectShift_zero, reflectShift_one]
            exact m2_map_left_eq D (y 0 : FloerTime) (-(2 * L'₂ - y 1)) (by linarith)
          have hte : D.m₃.stage.includeData.1.raw.tubeExpr true A₃t (fun z => θn z (planeDir d)) y =
              φn (y 1) • mfderiv T.I 𝓘(ℝ, Fin A₃t.n → ℝ) (A₃t.log (y 0 : FloerTime))
                (r.loop (y 0 : FloerTime))
                (projDs r D.m₂.stage.path.minus y (ξ₂ (reflectAt false (reflectShift L'₂ y))) (planeDir d)) := by
            change mfderiv T.I 𝓘(ℝ, Fin A₃t.n → ℝ) (A₃t.log (y 0 : FloerTime))
                (D.m₃.stage.map.outward true y) (θn y (planeDir d)) = _
            rw [hy, hφ_eq, harg_eq]
            change mfderiv T.I 𝓘(ℝ, Fin A₃t.n → ℝ) (A₃t.log (y 0 : FloerTime))
                (D.m₃.stage.map.outward true y)
                (φn (y 1) • projDs r D.m₂.stage.path.minus y
                  (ξ₂ (reflectAt false (reflectShift L'₂ y))) (planeDir d)) = _
            rw [_root_.map_smul]
            exact congrArg (φn (y 1) • ·) (mfderiv_tube_congr_pt A₃t (y 0 : FloerTime) hout3 _)
          rw [hte, hM23_eq d y (ξ₂ (reflectAt false (reflectShift L'₂ y))), reflectShift_zero]
          congr 2
          exact (mfderiv_tube_congr_pt A₂s (y 0 : FloerTime) hout2
            (ξ₂ (reflectAt false (reflectShift L'₂ y)))).symm
      rw [(floerTailNorm_congr_ae hae_eq).2]
      have hexp_eq : Real.exp (2 * δ * (L'₂ / 2 - L'₂)) = Real.exp (-δ * L'₂) := by
        congr 1; ring
      have hg2_norm : floerTailNorm (k - 1) δ D.m₂.src.choice.cut g₂ ≤ ‖Q₂‖ * ‖ops.S_pos η‖ := by
        calc floerTailNorm (k - 1) δ D.m₂.src.choice.cut g₂
            ≤ floerTailNorm k δ D.m₂.src.choice.cut g₂ :=
              (floerTailNorm_mono_order (Nat.sub_le k 1)
                ((D.m₂.src.isRealization.rep_mem _ _ hξ₂).2.2 false)).2
          _ ≤ D.m₂.src.choice.sourceNorm ξ₂ := by
              unfold FloerNormChoice.sourceNorm FloerNormChoice.alongNorm
              have h1 : 0 ≤ ∑ j : Fin D.m₂.src.choice.m,
                  chartSobolevNormVec (D.m₂.src.choice.patch j).region k 2
                    ((D.m₂.src.choice.patch j).expr ξ₂) :=
                Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
              have h2 : floerTailNorm k δ D.m₂.src.choice.cut g₂ ≤
                  ∑ b' : Bool, floerTailNorm k δ D.m₂.src.choice.cut
                    (D.m₂.stage.includeData.1.raw.tubeExpr b' (D.m₂.src.choice.tube b') ξ₂) :=
                Finset.single_le_sum
                  (f := fun b' : Bool => floerTailNorm k δ D.m₂.src.choice.cut
                    (D.m₂.stage.includeData.1.raw.tubeExpr b' (D.m₂.src.choice.tube b') ξ₂))
                  (fun _ _ => floerTailNorm_nonneg) (Finset.mem_univ false)
              exact le_add_of_nonneg_of_le h1 h2
          _ = ‖(Q₂ (ops.S_pos η)).2‖ := (D.m₂.src.isRealization.norm_rep _ ξ₂ hξ₂).symm
          _ ≤ ‖Q₂ (ops.S_pos η)‖ := norm_snd_le _
          _ ≤ ‖Q₂‖ * ‖ops.S_pos η‖ := Q₂.le_opNorm _
      calc floerTailNorm (k - 1) δ D.m₃.tgt.choice.cut
            (fun y => φn (y 1) • M23 d ((reflectShift L'₂ y) 0) (g₂ (reflectShift L'₂ y)))
          ≤ Ccut * Real.exp (-δ * L'₂) *
              floerTailNorm (k - 1) δ (D.m₂.src.choice.cut + 1) (fun y => M23 d (y 0) (g₂ y)) := by
            rw [← hexp_eq]; exact hcut_mul.2
        _ ≤ Ccut * Real.exp (-δ * L'₂) * (CM23 d * floerTailNorm (k - 1) δ D.m₂.src.choice.cut g₂) :=
            mul_le_mul_of_nonneg_left hM_mul.2 (by positivity)
        _ ≤ Ccut * Real.exp (-δ * L'₂) * (CM23 d * (‖Q₂‖ * ‖ops.S_pos η‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg2_norm (hCM23_nn d)) (by positivity)
        _ = Ccut * CM23 d * Real.exp (-δ * L'₂) * ‖Q₂‖ * ‖ops.S_pos η‖ := by ring
    rw [Fin.sum_univ_two]
    calc floerTailNorm (k - 1) δ D.m₃.tgt.choice.cut
            (D.m₃.stage.includeData.1.raw.tubeExpr true A₃t (fun y => θn y (planeDir 0))) +
          floerTailNorm (k - 1) δ D.m₃.tgt.choice.cut
            (D.m₃.stage.includeData.1.raw.tubeExpr true A₃t (fun y => θn y (planeDir 1)))
        ≤ Ccut * CM23 0 * Real.exp (-δ * L'₂) * ‖Q₂‖ * ‖ops.S_pos η‖ +
          Ccut * CM23 1 * Real.exp (-δ * L'₂) * ‖Q₂‖ * ‖ops.S_pos η‖ :=
          add_le_add (hcomp 0) (hcomp 1)
      _ = Ccut * (CM23 0 + CM23 1) * Real.exp (-δ * L'₂) * ‖Q₂‖ * ‖ops.S_pos η‖ := by ring
  set C_E : ℝ := Ccut * ((CM32 0 + CM32 1) * ‖Q₃‖ + (CM23 0 + CM23 1) * ‖Q₂‖) + 1
  have hcoeff1 : Ccut * (CM32 0 + CM32 1) * Real.exp (-δ * L'₂) * ‖Q₃‖ ≤ 1 / 2 := by
    have hle : Ccut * (CM32 0 + CM32 1) * ‖Q₃‖ ≤ C_E := by
      have h1 := hCM23_nn 0; have h2 := hCM23_nn 1
      have hpos : 0 ≤ Ccut * ((CM23 0 + CM23 1) * ‖Q₂‖) := by positivity
      dsimp only [C_E]; linarith
    calc Ccut * (CM32 0 + CM32 1) * Real.exp (-δ * L'₂) * ‖Q₃‖
        = (Ccut * (CM32 0 + CM32 1) * ‖Q₃‖) * Real.exp (-δ * L'₂) := by ring
      _ ≤ C_E * Real.exp (-δ * L'₂) := mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
      _ ≤ 1 / 2 := hexp_half
  have hcoeff2 : Ccut * (CM23 0 + CM23 1) * Real.exp (-δ * L'₂) * ‖Q₂‖ ≤ 1 / 2 := by
    have hle : Ccut * (CM23 0 + CM23 1) * ‖Q₂‖ ≤ C_E := by
      have h1 := hCM32_nn 0; have h2 := hCM32_nn 1
      have hpos : 0 ≤ Ccut * ((CM32 0 + CM32 1) * ‖Q₃‖) := by positivity
      dsimp only [C_E]; linarith
    calc Ccut * (CM23 0 + CM23 1) * Real.exp (-δ * L'₂) * ‖Q₂‖
        = (Ccut * (CM23 0 + CM23 1) * ‖Q₂‖) * Real.exp (-δ * L'₂) := by ring
      _ ≤ C_E * Real.exp (-δ * L'₂) := mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
      _ ≤ 1 / 2 := hexp_half
  calc ‖ops.S_pos (inv.E_err η)‖ + ‖ops.S_neg (inv.E_err η)‖
      ≤ (Ccut * (CM32 0 + CM32 1) * Real.exp (-δ * L'₂) * ‖Q₃‖) * ‖ops.S_neg η‖ +
        (Ccut * (CM23 0 + CM23 1) * Real.exp (-δ * L'₂) * ‖Q₂‖) * ‖ops.S_pos η‖ :=
        add_le_add hpos_le hneg_le
    _ ≤ (1 / 2 : ℝ) * ‖ops.S_neg η‖ + (1 / 2 : ℝ) * ‖ops.S_pos η‖ :=
        add_le_add (mul_le_mul_of_nonneg_right hcoeff1 (norm_nonneg _))
          (mul_le_mul_of_nonneg_right hcoeff2 (norm_nonneg _))
    _ = (1 / 2 : ℝ) * (‖ops.S_pos η‖ + ‖ops.S_neg η‖) := by ring

/-- Step-1 orthogonality and `L² ⊕ ℓ²` bound for `v = Q_approx ζ` on `gR.d₂₃`. -/
private lemma step1_ortho_and_v_bound
    {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    {D : SmoothTripleData T p q r s k δ} {L'₂ L'₁ : ℝ}
    (gR : RightIteratedGluing D L'₂ L'₁)
    (ops : D23SplitGlueOps gR)
    (Q₂ : D.m₂.Y →L[ℝ] Aux D.C₂.n × D.m₂.W)
    (Q₃ : D.m₃.Y →L[ℝ] Aux D.C₃.n × D.m₃.W)
    (inv : D23ApproxInvData gR ops Q₂ Q₃)
    {CL2 CL3 : ℝ} (hCL2_nn : 0 ≤ CL2)
    (hCL2 : ∀ w : D.m₂.W, floerL2NormSq D.m₂ w ≤ CL2 * ‖w‖ ^ 2)
    (hCL3_nn : 0 ≤ CL3)
    (hCL3 : ∀ w : D.m₃.W, floerL2NormSq D.m₃ w ≤ CL3 * ‖w‖ ^ 2)
    (hL_2R : 2 * (D.R₀ : ℝ) + 8 ≤ L'₂)
    (x : D.K) (ζ : gR.d₂₃.glued.Y)
    (hζ_eq : ζ + inv.E_err ζ = stabilizedValue gR.d₂₃.glued.op gR.S₂₃.L₃ (rightIteratedStep1Preglue gR x)) :
    gluedL2NormSq gR.d₂₃ gR.hl2₂₃
      (FloerGluingAssoc.stdAuxInnerProduct (gR.S₂₃.n₁ + gR.S₂₃.n₂))
      ((rightIteratedStep1Proj gR x : Aux _ × gR.d₂₃.glued.W) - rightIteratedStep1Preglue gR x) ≤
    (((D.C₂.n : ℝ) + 2 * CL2) * ‖Q₂‖ ^ 2 + ((D.C₃.n : ℝ) + 2 * CL3) * ‖Q₃‖ ^ 2 + 1) *
      (‖ops.S_pos ζ‖ + ‖ops.S_neg ζ‖) ^ 2 := by
  set u₂₃ := rightIteratedStep1Preglue gR x
  set z₂₃ := rightIteratedStep1Proj gR x
  set η₀ : gR.d₂₃.glued.Y := stabilizedValue gR.d₂₃.glued.op gR.S₂₃.L₃ u₂₃
  set v := inv.Q_approx ζ
  set C_v : ℝ := ((D.C₂.n : ℝ) + 2 * CL2) * ‖Q₂‖ ^ 2 + ((D.C₃.n : ℝ) + 2 * CL3) * ‖Q₃‖ ^ 2 + 1
  have hu_sub_v_ker : u₂₃ - v ∈ LinearMap.ker (augmented gR.d₂₃.glued.op gR.S₂₃.L₃).toLinearMap := by
    rw [LinearMap.mem_ker]
    change stabilizedValue gR.d₂₃.glued.op gR.S₂₃.L₃ (u₂₃ - v) = 0
    have hQv : stabilizedValue gR.d₂₃.glued.op gR.S₂₃.L₃ v = η₀ := by
      have h1 := inv.hE_def ζ
      calc stabilizedValue gR.d₂₃.glued.op gR.S₂₃.L₃ v = inv.E_err ζ + ζ := by
            rw [h1]; abel
        _ = ζ + inv.E_err ζ := add_comm _ _
        _ = η₀ := hζ_eq
    rw [map_sub, hQv, sub_self]
  let std23 := FloerGluingAssoc.stdAuxInnerProduct (gR.S₂₃.n₁ + gR.S₂₃.n₂)
  have hproj_le : gluedL2NormSq gR.d₂₃ gR.hl2₂₃ std23 ((z₂₃ : Aux _ × gR.d₂₃.glued.W) - u₂₃) ≤
      gluedL2NormSq gR.d₂₃ gR.hl2₂₃ std23 v := by
    let wK : stabilizedKernel gR.d₂₃.glued.op gR.S₂₃.L₃ :=
      z₂₃ - ⟨u₂₃ - v, hu_sub_v_ker⟩
    have hortho : gluedL2Inner gR.d₂₃ gR.hl2₂₃ std23 (u₂₃ - z₂₃.1) wK.1 = 0 := by
      unfold gluedL2Inner
      have hz_eq : z₂₃.1 = gR.S₂₃.proj u₂₃ := gR.hglued₂₃ (rightIteratedCastPair gR x)
      have hdim23 : gR.S₂₃.n₁ + gR.S₂₃.n₂ = D.C₂.n + D.C₃.n := by
        rw [gR.hmatch₂₃.1, gR.hmatch₂₃.2.1]
      have haux : std23.inner (u₂₃ - z₂₃.1).1 wK.1.1 = gR.S₂₃.innerF (u₂₃ - z₂₃.1).1 wK.1.1 :=
        (innerF_eq_std hdim23 gR.S₂₃.innerF gR.hmatch₂₃.2.2.2.2 _ _).symm
      rw [haux, hz_eq]
      exact gR.S₂₃.proj_ortho (rightIteratedCastPair gR x) wK
    have hv_decomp : v = (u₂₃ - z₂₃.1) + wK.1 := by
      change v = (u₂₃ - z₂₃.1) + (z₂₃.1 - (u₂₃ - v))
      abel
    have hinner_add_l : ∀ a b c : Aux (gR.S₂₃.n₁ + gR.S₂₃.n₂) × gR.d₂₃.glued.W,
        gluedL2Inner gR.d₂₃ gR.hl2₂₃ std23 (a + b) c =
          gluedL2Inner gR.d₂₃ gR.hl2₂₃ std23 a c + gluedL2Inner gR.d₂₃ gR.hl2₂₃ std23 b c := by
      intro a b c
      unfold gluedL2Inner
      have h1 : std23.inner (a.1 + b.1) c.1 = std23.inner a.1 c.1 + std23.inner b.1 c.1 := by
        simp [std23, FloerGluingAssoc.stdAuxInnerProduct, add_mul, Finset.sum_add_distrib]
      have h2 : gR.d₂₃.inner ⟨a.2 + b.2, gR.hl2₂₃.symm ▸ Submodule.mem_top⟩
            ⟨c.2, gR.hl2₂₃.symm ▸ Submodule.mem_top⟩ =
          gR.d₂₃.inner ⟨a.2, gR.hl2₂₃.symm ▸ Submodule.mem_top⟩
            ⟨c.2, gR.hl2₂₃.symm ▸ Submodule.mem_top⟩ +
          gR.d₂₃.inner ⟨b.2, gR.hl2₂₃.symm ▸ Submodule.mem_top⟩
            ⟨c.2, gR.hl2₂₃.symm ▸ Submodule.mem_top⟩ := by
        have ha : (⟨a.2 + b.2, gR.hl2₂₃.symm ▸ Submodule.mem_top⟩ : gR.d₂₃.L2Sub) =
            ⟨a.2, gR.hl2₂₃.symm ▸ Submodule.mem_top⟩ + ⟨b.2, gR.hl2₂₃.symm ▸ Submodule.mem_top⟩ := rfl
        rw [ha, map_add, LinearMap.add_apply]
      change std23.inner (a.1 + b.1) c.1 +
          gR.d₂₃.inner ⟨a.2 + b.2, gR.hl2₂₃.symm ▸ Submodule.mem_top⟩
            ⟨c.2, gR.hl2₂₃.symm ▸ Submodule.mem_top⟩ = _
      rw [h1, h2]; ring
    have hinner_add_r : ∀ a b c : Aux (gR.S₂₃.n₁ + gR.S₂₃.n₂) × gR.d₂₃.glued.W,
        gluedL2Inner gR.d₂₃ gR.hl2₂₃ std23 a (b + c) =
          gluedL2Inner gR.d₂₃ gR.hl2₂₃ std23 a b + gluedL2Inner gR.d₂₃ gR.hl2₂₃ std23 a c := by
      intro a b c
      unfold gluedL2Inner
      have h1 : std23.inner a.1 (b.1 + c.1) = std23.inner a.1 b.1 + std23.inner a.1 c.1 := by
        simp [std23, FloerGluingAssoc.stdAuxInnerProduct, mul_add, Finset.sum_add_distrib]
      have h2 : gR.d₂₃.inner ⟨a.2, gR.hl2₂₃.symm ▸ Submodule.mem_top⟩
            ⟨b.2 + c.2, gR.hl2₂₃.symm ▸ Submodule.mem_top⟩ =
          gR.d₂₃.inner ⟨a.2, gR.hl2₂₃.symm ▸ Submodule.mem_top⟩
            ⟨b.2, gR.hl2₂₃.symm ▸ Submodule.mem_top⟩ +
          gR.d₂₃.inner ⟨a.2, gR.hl2₂₃.symm ▸ Submodule.mem_top⟩
            ⟨c.2, gR.hl2₂₃.symm ▸ Submodule.mem_top⟩ := by
        have hb : (⟨b.2 + c.2, gR.hl2₂₃.symm ▸ Submodule.mem_top⟩ : gR.d₂₃.L2Sub) =
            ⟨b.2, gR.hl2₂₃.symm ▸ Submodule.mem_top⟩ + ⟨c.2, gR.hl2₂₃.symm ▸ Submodule.mem_top⟩ := rfl
        rw [hb, map_add]
      change std23.inner a.1 (b.1 + c.1) +
          gR.d₂₃.inner ⟨a.2, gR.hl2₂₃.symm ▸ Submodule.mem_top⟩
            ⟨b.2 + c.2, gR.hl2₂₃.symm ▸ Submodule.mem_top⟩ = _
      rw [h1, h2]; ring
    have hinner_symm : ∀ a b : Aux (gR.S₂₃.n₁ + gR.S₂₃.n₂) × gR.d₂₃.glued.W,
        gluedL2Inner gR.d₂₃ gR.hl2₂₃ std23 a b = gluedL2Inner gR.d₂₃ gR.hl2₂₃ std23 b a := by
      intro a b
      unfold gluedL2Inner
      rw [std23.symm, gR.d₂₃.inner_symm]
    have hinner_nn : ∀ a : Aux (gR.S₂₃.n₁ + gR.S₂₃.n₂) × gR.d₂₃.glued.W,
        0 ≤ gluedL2NormSq gR.d₂₃ gR.hl2₂₃ std23 a := fun a =>
      add_nonneg (std23.nonneg a.1) (gR.d₂₃.inner_nonneg _)
    have hneg_eq : gluedL2NormSq gR.d₂₃ gR.hl2₂₃ std23 (z₂₃.1 - u₂₃) =
        gluedL2NormSq gR.d₂₃ gR.hl2₂₃ std23 (u₂₃ - z₂₃.1) := by
      unfold gluedL2NormSq gluedL2Inner
      have h1 : std23.inner (z₂₃.1 - u₂₃).1 (z₂₃.1 - u₂₃).1 =
          std23.inner (u₂₃ - z₂₃.1).1 (u₂₃ - z₂₃.1).1 := by
        change (∑ i : Fin (gR.S₂₃.n₁ + gR.S₂₃.n₂), ((z₂₃.1.1 i - u₂₃.1 i) * (z₂₃.1.1 i - u₂₃.1 i))) =
          ∑ i : Fin (gR.S₂₃.n₁ + gR.S₂₃.n₂), ((u₂₃.1 i - z₂₃.1.1 i) * (u₂₃.1 i - z₂₃.1.1 i))
        refine Finset.sum_congr rfl fun _ _ => by ring
      have h2 : gR.d₂₃.inner ⟨z₂₃.1.2 - u₂₃.2, gR.hl2₂₃.symm ▸ Submodule.mem_top⟩
            ⟨z₂₃.1.2 - u₂₃.2, gR.hl2₂₃.symm ▸ Submodule.mem_top⟩ =
          gR.d₂₃.inner ⟨u₂₃.2 - z₂₃.1.2, gR.hl2₂₃.symm ▸ Submodule.mem_top⟩
            ⟨u₂₃.2 - z₂₃.1.2, gR.hl2₂₃.symm ▸ Submodule.mem_top⟩ := by
        have hneg : (⟨z₂₃.1.2 - u₂₃.2, gR.hl2₂₃.symm ▸ Submodule.mem_top⟩ : gR.d₂₃.L2Sub) =
            -(⟨u₂₃.2 - z₂₃.1.2, gR.hl2₂₃.symm ▸ Submodule.mem_top⟩ : gR.d₂₃.L2Sub) := by
          ext; change z₂₃.1.2 - u₂₃.2 = -(u₂₃.2 - z₂₃.1.2); abel
        rw [hneg, map_neg, map_neg, LinearMap.neg_apply, neg_neg]
      exact congrArg₂ (· + ·) h1 h2
    rw [hneg_eq]
    have hpyth : gluedL2NormSq gR.d₂₃ gR.hl2₂₃ std23 v =
        gluedL2NormSq gR.d₂₃ gR.hl2₂₃ std23 (u₂₃ - z₂₃.1) +
        gluedL2NormSq gR.d₂₃ gR.hl2₂₃ std23 wK.1 := by
      unfold gluedL2NormSq
      conv_lhs => rw [hv_decomp]
      rw [hinner_add_l, hinner_add_r, hinner_add_r, hortho, hinner_symm wK.1, hortho]
      ring
    linarith [hinner_nn wK.1]
  -- Bound `gluedL2NormSq ... v ≤ C_v * (‖S_pos ζ‖ + ‖S_neg ζ‖) ^ 2`
  have hv_bd : gluedL2NormSq gR.d₂₃ gR.hl2₂₃ std23 v ≤
      C_v * (‖ops.S_pos ζ‖ + ‖ops.S_neg ζ‖) ^ 2 := by
    set q₂ := Q₂ (ops.S_pos ζ)
    set q₃ := Q₃ (ops.S_neg ζ)
    unfold gluedL2NormSq gluedL2Inner
    have haux_v : std23.inner v.1 v.1 ≤
        (D.C₂.n : ℝ) * ‖Q₂‖ ^ 2 * ‖ops.S_pos ζ‖ ^ 2 +
        (D.C₃.n : ℝ) * ‖Q₃‖ ^ 2 * ‖ops.S_neg ζ‖ ^ 2 := by
      have hv1 : v.1 = gR.S₂₃.e.toLinearMap
          (auxCast gR.hmatch₂₃.1.symm q₂.1, auxCast gR.hmatch₂₃.2.1.symm q₃.1) := inv.hQ_fst ζ
      rw [hv1]
      have he_ap := gR.S₂₃.e_apply (auxCast gR.hmatch₂₃.1.symm q₂.1) (auxCast gR.hmatch₂₃.2.1.symm q₃.1)
      have hsum_eq : std23.inner
            (gR.S₂₃.e.toLinearMap (auxCast gR.hmatch₂₃.1.symm q₂.1, auxCast gR.hmatch₂₃.2.1.symm q₃.1))
            (gR.S₂₃.e.toLinearMap (auxCast gR.hmatch₂₃.1.symm q₂.1, auxCast gR.hmatch₂₃.2.1.symm q₃.1)) =
          (∑ i : Fin D.C₂.n, (q₂.1 i) ^ 2) + (∑ j : Fin D.C₃.n, (q₃.1 j) ^ 2) := by
        change ∑ i : Fin (gR.S₂₃.n₁ + gR.S₂₃.n₂), _ = _
        simp_rw [he_ap]
        rw [stdAux_addCases, stdAux_auxCast gR.hmatch₂₃.1.symm, stdAux_auxCast gR.hmatch₂₃.2.1.symm]
        simp_rw [sq]
      rw [hsum_eq]
      have hb2 : ∑ i : Fin D.C₂.n, (q₂.1 i) ^ 2 ≤ (D.C₂.n : ℝ) * ‖Q₂‖ ^ 2 * ‖ops.S_pos ζ‖ ^ 2 := by
        calc ∑ i : Fin D.C₂.n, (q₂.1 i) ^ 2
            ≤ ∑ _i : Fin D.C₂.n, (‖Q₂‖ * ‖ops.S_pos ζ‖) ^ 2 := by
              refine Finset.sum_le_sum fun i _ => ?_
              have h1 : |q₂.1 i| ≤ ‖Q₂‖ * ‖ops.S_pos ζ‖ :=
                (Real.norm_eq_abs _ ▸ norm_le_pi_norm q₂.1 i).trans
                  ((norm_fst_le q₂).trans (Q₂.le_opNorm _))
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
          _ = (D.C₂.n : ℝ) * ‖Q₂‖ ^ 2 * ‖ops.S_pos ζ‖ ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow]; ring
      have hb3 : ∑ j : Fin D.C₃.n, (q₃.1 j) ^ 2 ≤ (D.C₃.n : ℝ) * ‖Q₃‖ ^ 2 * ‖ops.S_neg ζ‖ ^ 2 := by
        calc ∑ j : Fin D.C₃.n, (q₃.1 j) ^ 2
            ≤ ∑ _j : Fin D.C₃.n, (‖Q₃‖ * ‖ops.S_neg ζ‖) ^ 2 := by
              refine Finset.sum_le_sum fun j _ => ?_
              have h1 : |q₃.1 j| ≤ ‖Q₃‖ * ‖ops.S_neg ζ‖ :=
                (Real.norm_eq_abs _ ▸ norm_le_pi_norm q₃.1 j).trans
                  ((norm_fst_le q₃).trans (Q₃.le_opNorm _))
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
          _ = (D.C₃.n : ℝ) * ‖Q₃‖ ^ 2 * ‖ops.S_neg ζ‖ ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow]; ring
      exact add_le_add hb2 hb3
    have hsec_v : gR.d₂₃.inner ⟨v.2, gR.hl2₂₃.symm ▸ Submodule.mem_top⟩
          ⟨v.2, gR.hl2₂₃.symm ▸ Submodule.mem_top⟩ ≤
        2 * CL2 * ‖Q₂‖ ^ 2 * ‖ops.S_pos ζ‖ ^ 2 +
        2 * CL3 * ‖Q₃‖ ^ 2 * ‖ops.S_neg ζ‖ ^ 2 := by
      obtain ⟨ξ₂, hξ₂⟩ := D.m₂.src.isRealization.exists_rep q₂.2
      obtain ⟨ξ₃, hξ₃⟩ := D.m₃.src.isRealization.exists_rep q₃.2
      let ξ₂' : PlaneCoord → T.E := ξ₂
      let ξ₃' : PlaneCoord → T.E := ξ₃
      let ξv : PlaneCoord → T.E := fun y =>
        floerCut (y 1 + L'₂ / 2 + 2) • ξ₂' (y + !₂[0, -L'₂]) +
        floerCut (-y 1 + L'₂ / 2 + 2) • ξ₃' (y + !₂[0, L'₂])
      have hv2_rel : gR.d₂₃.glued.src.rel v.2 ξv := by
        rw [inv.hQ_snd ζ]
        exact gR.d₂₃.glued.src.isRealization.rel_add _ _ _ _
          (ops.cutW_pos_rep q₂.2 ξ₂' hξ₂) (ops.cutW_neg_rep q₃.2 ξ₃' hξ₃)
      have hl2_v := gR.d₂₃.inner_l2 v.2 v.2 ξv ξv
        (gR.hl2₂₃.symm ▸ Submodule.mem_top) (gR.hl2₂₃.symm ▸ Submodule.mem_top) hv2_rel hv2_rel
      rw [hl2_v.2]
      let f₂ : PlaneCoord → ℝ := fun z =>
        D.m₂.stage.includeData.1.raw.floerMetric (z 1) (floerPoint D.m₂.stage.map z) (ξ₂' z) (ξ₂' z)
      let f₃ : PlaneCoord → ℝ := fun z =>
        D.m₃.stage.includeData.1.raw.floerMetric (z 1) (floerPoint D.m₃.stage.map z) (ξ₃' z) (ξ₃' z)
      have hint₂ := floerMetric_integrableOn D.m₂ q₂.2 q₂.2 ξ₂' ξ₂' hξ₂ hξ₂
      have hint₃ := floerMetric_integrableOn D.m₃ q₃.2 q₃.2 ξ₃' ξ₃' hξ₃ hξ₃
      have hsh₂ := integrableOn_comp_add_strip (f := f₂) (!₂[0, -L'₂] : PlaneCoord) (by simp) hint₂
      have hsh₃ := integrableOn_comp_add_strip (f := f₃) (!₂[0, L'₂] : PlaneCoord) (by simp) hint₃
      have hag := d23_agrees_with_shifted_pieces gR (by linarith [Nat.cast_nonneg (α := ℝ) D.R₀])
      have hbound_int : (∫ y in stripSet,
            gR.d₂₃.glued.stage.includeData.1.raw.floerMetric (y 1)
              (floerPoint gR.d₂₃.glued.stage.map y) (ξv y) (ξv y)) ≤
          2 * (∫ z in stripSet, f₂ z) + 2 * (∫ z in stripSet, f₃ z) := by
        rw [← hsh₂.2, ← hsh₃.2, ← integral_mul_left, ← integral_mul_left,
          ← integral_add (hsh₂.1.const_mul 2) (hsh₃.1.const_mul 2)]
        refine integral_mono_ae hl2_v.1 ((hsh₂.1.const_mul 2).add (hsh₃.1.const_mul 2)) ?_
        filter_upwards with y
        have hstep1 := floerMetric_add_sq_le gR.d₂₃.glued.stage.includeData.1.raw (y 1)
          (floerPoint gR.d₂₃.glued.stage.map y)
          (floerCut (y 1 + L'₂ / 2 + 2) • ξ₂' (y + !₂[0, -L'₂]))
          (floerCut (-y 1 + L'₂ / 2 + 2) • ξ₃' (y + !₂[0, L'₂]))
        have hterm2 : gR.d₂₃.glued.stage.includeData.1.raw.floerMetric (y 1)
              (floerPoint gR.d₂₃.glued.stage.map y)
              (floerCut (y 1 + L'₂ / 2 + 2) • ξ₂' (y + !₂[0, -L'₂]))
              (floerCut (y 1 + L'₂ / 2 + 2) • ξ₂' (y + !₂[0, -L'₂])) ≤ f₂ (y + !₂[0, -L'₂]) := by
          by_cases hge : -(L'₂ / 2 + 1) ≤ y 1
          · have hsq1 : (floerCut (y 1 + L'₂ / 2 + 2)) ^ 2 ≤ 1 := by
              have h0 := Real.smoothTransition.nonneg (y 1 + L'₂ / 2 + 2 - 1)
              have h1 := Real.smoothTransition.le_one (y 1 + L'₂ / 2 + 2 - 1)
              change (Real.smoothTransition (y 1 + L'₂ / 2 + 2 - 1)) ^ 2 ≤ 1
              nlinarith
            rw [floerMetric_smul_left', floerMetric_smul_right']
            have hmet : gR.d₂₃.glued.stage.includeData.1.raw.floerMetric (y 1)
                  (floerPoint gR.d₂₃.glued.stage.map y)
                  (ξ₂' (y + !₂[0, -L'₂])) (ξ₂' (y + !₂[0, -L'₂])) = f₂ (y + !₂[0, -L'₂]) := by
              have hJ : gR.d₂₃.glued.stage.path.J (y 1) = D.m₂.stage.path.J ((y + !₂[0, -L'₂]) 1) := by
                have h1y : (y + !₂[0, -L'₂]) 1 = y 1 - L'₂ := by simp [sub_eq_add_neg]
                rw [h1y]
                exact (hag.1 (y 1) (by linarith)).2
              have hpt : floerPoint gR.d₂₃.glued.stage.map y =
                  floerPoint D.m₂.stage.map (y + !₂[0, -L'₂]) := by
                have h0y : (y + !₂[0, -L'₂]) 0 = y 0 := by simp
                have h1y : (y + !₂[0, -L'₂]) 1 = y 1 - L'₂ := by simp [sub_eq_add_neg]
                change gR.d₂₃.glued.stage.map.u ((y 0 : FloerTime), y 1) =
                  D.m₂.stage.map.u (((y + !₂[0, -L'₂]) 0 : FloerTime), (y + !₂[0, -L'₂]) 1)
                rw [h0y, h1y]
                exact hag.2.1 (y 0 : FloerTime) (y 1) (by linarith)
              unfold f₂ FloerCylinderInput.floerMetric
              change T.σ.omega (floerPoint gR.d₂₃.glued.stage.map y) _
                  ((gR.d₂₃.glued.stage.path.J (y 1)).endo (floerPoint gR.d₂₃.glued.stage.map y) _) =
                T.σ.omega (floerPoint D.m₂.stage.map (y + !₂[0, -L'₂])) _
                  ((D.m₂.stage.path.J ((y + !₂[0, -L'₂]) 1)).endo
                    (floerPoint D.m₂.stage.map (y + !₂[0, -L'₂])) _)
              rw [hJ, hpt]
            rw [hmet]
            nlinarith [floerMetric_nonneg' D.m₂.stage.includeData.1.raw ((y + !₂[0, -L'₂]) 1)
              (floerPoint D.m₂.stage.map (y + !₂[0, -L'₂])) (ξ₂' (y + !₂[0, -L'₂]))]
          · rw [floerCut_eq_zero_of_le_one (by linarith), zero_smul]
            simp only [FloerCylinderInput.floerMetric, map_zero, LinearMap.zero_apply]
            exact floerMetric_nonneg' _ _ _ _
        have hterm3 : gR.d₂₃.glued.stage.includeData.1.raw.floerMetric (y 1)
              (floerPoint gR.d₂₃.glued.stage.map y)
              (floerCut (-y 1 + L'₂ / 2 + 2) • ξ₃' (y + !₂[0, L'₂]))
              (floerCut (-y 1 + L'₂ / 2 + 2) • ξ₃' (y + !₂[0, L'₂])) ≤ f₃ (y + !₂[0, L'₂]) := by
          by_cases hle : y 1 ≤ L'₂ / 2 + 1
          · have hsq1 : (floerCut (-y 1 + L'₂ / 2 + 2)) ^ 2 ≤ 1 := by
              have h0 := Real.smoothTransition.nonneg (-y 1 + L'₂ / 2 + 2 - 1)
              have h1 := Real.smoothTransition.le_one (-y 1 + L'₂ / 2 + 2 - 1)
              change (Real.smoothTransition (-y 1 + L'₂ / 2 + 2 - 1)) ^ 2 ≤ 1
              nlinarith
            rw [floerMetric_smul_left', floerMetric_smul_right']
            have hmet : gR.d₂₃.glued.stage.includeData.1.raw.floerMetric (y 1)
                  (floerPoint gR.d₂₃.glued.stage.map y)
                  (ξ₃' (y + !₂[0, L'₂])) (ξ₃' (y + !₂[0, L'₂])) = f₃ (y + !₂[0, L'₂]) := by
              have hJ : gR.d₂₃.glued.stage.path.J (y 1) = D.m₃.stage.path.J ((y + !₂[0, L'₂]) 1) := by
                have h1y : (y + !₂[0, L'₂]) 1 = y 1 + L'₂ := by simp
                rw [h1y]
                exact (hag.2.2.1 (y 1) (by linarith)).2
              have hpt : floerPoint gR.d₂₃.glued.stage.map y =
                  floerPoint D.m₃.stage.map (y + !₂[0, L'₂]) := by
                have h0y : (y + !₂[0, L'₂]) 0 = y 0 := by simp
                have h1y : (y + !₂[0, L'₂]) 1 = y 1 + L'₂ := by simp
                change gR.d₂₃.glued.stage.map.u ((y 0 : FloerTime), y 1) =
                  D.m₃.stage.map.u (((y + !₂[0, L'₂]) 0 : FloerTime), (y + !₂[0, L'₂]) 1)
                rw [h0y, h1y]
                exact hag.2.2.2 (y 0 : FloerTime) (y 1) (by linarith)
              unfold f₃ FloerCylinderInput.floerMetric
              change T.σ.omega (floerPoint gR.d₂₃.glued.stage.map y) _
                  ((gR.d₂₃.glued.stage.path.J (y 1)).endo (floerPoint gR.d₂₃.glued.stage.map y) _) =
                T.σ.omega (floerPoint D.m₃.stage.map (y + !₂[0, L'₂])) _
                  ((D.m₃.stage.path.J ((y + !₂[0, L'₂]) 1)).endo
                    (floerPoint D.m₃.stage.map (y + !₂[0, L'₂])) _)
              rw [hJ, hpt]
            rw [hmet]
            nlinarith [floerMetric_nonneg' D.m₃.stage.includeData.1.raw ((y + !₂[0, L'₂]) 1)
              (floerPoint D.m₃.stage.map (y + !₂[0, L'₂])) (ξ₃' (y + !₂[0, L'₂]))]
          · rw [floerCut_eq_zero_of_le_one (by linarith), zero_smul]
            simp only [FloerCylinderInput.floerMetric, map_zero, LinearMap.zero_apply]
            exact floerMetric_nonneg' _ _ _ _
        dsimp only [ξv]
        linarith
      have hf2_eq : (∫ z in stripSet, f₂ z) = floerL2NormSq D.m₂ q₂.2 :=
        (l2InnerVal_eq D.m₂ q₂.2 q₂.2 ξ₂' ξ₂' hξ₂ hξ₂).symm
      have hf3_eq : (∫ z in stripSet, f₃ z) = floerL2NormSq D.m₃ q₃.2 :=
        (l2InnerVal_eq D.m₃ q₃.2 q₃.2 ξ₃' ξ₃' hξ₃ hξ₃).symm
      have hq2_bd : ‖q₂.2‖ ^ 2 ≤ ‖Q₂‖ ^ 2 * ‖ops.S_pos ζ‖ ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) ((norm_snd_le q₂).trans (Q₂.le_opNorm _)) 2
      have hq3_bd : ‖q₃.2‖ ^ 2 ≤ ‖Q₃‖ ^ 2 * ‖ops.S_neg ζ‖ ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) ((norm_snd_le q₃).trans (Q₃.le_opNorm _)) 2
      calc (∫ y in stripSet, gR.d₂₃.glued.stage.includeData.1.raw.floerMetric (y 1)
              (floerPoint gR.d₂₃.glued.stage.map y) (ξv y) (ξv y))
          ≤ 2 * floerL2NormSq D.m₂ q₂.2 + 2 * floerL2NormSq D.m₃ q₃.2 := by
            rw [← hf2_eq, ← hf3_eq]; exact hbound_int
        _ ≤ 2 * (CL2 * ‖q₂.2‖ ^ 2) + 2 * (CL3 * ‖q₃.2‖ ^ 2) :=
            add_le_add (mul_le_mul_of_nonneg_left (hCL2 q₂.2) (by norm_num))
              (mul_le_mul_of_nonneg_left (hCL3 q₃.2) (by norm_num))
        _ ≤ 2 * CL2 * ‖Q₂‖ ^ 2 * ‖ops.S_pos ζ‖ ^ 2 +
            2 * CL3 * ‖Q₃‖ ^ 2 * ‖ops.S_neg ζ‖ ^ 2 := by
            have h1 := mul_le_mul_of_nonneg_left hq2_bd (by positivity : 0 ≤ 2 * CL2)
            have h2 := mul_le_mul_of_nonneg_left hq3_bd (by positivity : 0 ≤ 2 * CL3)
            linarith
    have ha_nn : 0 ≤ ‖ops.S_pos ζ‖ := norm_nonneg _
    have hb_nn : 0 ≤ ‖ops.S_neg ζ‖ := norm_nonneg _
    have hCv_nn : 0 ≤ C_v := by dsimp only [C_v]; positivity
    have h1 : ((D.C₂.n : ℝ) + 2 * CL2) * ‖Q₂‖ ^ 2 ≤ C_v := by
      dsimp only [C_v]; nlinarith [sq_nonneg ‖Q₃‖, Nat.cast_nonneg (α := ℝ) D.C₃.n]
    have h2 : ((D.C₃.n : ℝ) + 2 * CL3) * ‖Q₃‖ ^ 2 ≤ C_v := by
      dsimp only [C_v]; nlinarith [sq_nonneg ‖Q₂‖, Nat.cast_nonneg (α := ℝ) D.C₂.n]
    have h1x := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖ops.S_pos ζ‖)
    have h2y := mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖ops.S_neg ζ‖)
    have hcross : 0 ≤ C_v * (2 * ‖ops.S_pos ζ‖ * ‖ops.S_neg ζ‖) := by positivity
    linarith [show C_v * (‖ops.S_pos ζ‖ + ‖ops.S_neg ζ‖) ^ 2 =
      C_v * ‖ops.S_pos ζ‖ ^ 2 + C_v * ‖ops.S_neg ζ‖ ^ 2 +
      C_v * (2 * ‖ops.S_pos ζ‖ * ‖ops.S_neg ζ‖) by ring]
  exact hproj_le.trans hv_bd

/-- Step-1 defect bound for a single vector `z : D.K` whose `(k-1)`-tail norms at `L'₂ - 4` are `≤ ε_tail`. -/
private lemma step1_single_defect_bound
    {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    {D : SmoothTripleData T p q r s k δ} {L'₂ L'₁ : ℝ}
    (gR : RightIteratedGluing D L'₂ L'₁)
    (ops : D23SplitGlueOps gR)
    (Q₂ : D.m₂.Y →L[ℝ] Aux D.C₂.n × D.m₂.W)
    (Q₃ : D.m₃.Y →L[ℝ] Aux D.C₃.n × D.m₃.W)
    (inv : D23ApproxInvData gR ops Q₂ Q₃)
    {Rp₂ Rp₃ Bcut ε_tail : ℝ}
    (hRp₂ : ∀ (j : Fin D.m₂.tgt.choice.m) (y : PlaneCoord),
      y ∈ (D.m₂.tgt.choice.patch j).region → |y 1| ≤ Rp₂)
    (hRp₃ : ∀ (j : Fin D.m₃.tgt.choice.m) (y : PlaneCoord),
      y ∈ (D.m₃.tgt.choice.patch j).region → |y 1| ≤ Rp₃)
    (hBcut_nn : 0 ≤ Bcut)
    (hBcut : ∀ j ≤ k - 1, ∀ t : ℝ, |iteratedDeriv j (deriv floerCut) t| ≤ Bcut)
    (hε_pos : 0 < ε_tail)
    (M22 : Fin 2 → ℝ → (Fin (D.m₂.src.choice.tube false).n → ℝ) →L[ℝ]
      (Fin (D.m₂.tgt.choice.tube false).n → ℝ))
    (hM22_eq : ∀ (d : Fin 2) (y : PlaneCoord) (v : TangentSpace T.I (r.loop (y 0 : FloerTime))),
      let A₂t : FloerTube r := D.m₂.tgt.choice.tube false
      let A₂s : FloerTube r := D.m₂.src.choice.tube false
      mfderiv T.I 𝓘(ℝ, Fin A₂t.n → ℝ) (A₂t.log (y 0 : FloerTime)) (r.loop (y 0 : FloerTime))
        (projDs r D.m₂.stage.path.minus y v (planeDir d)) =
      M22 d (y 0) (mfderiv T.I 𝓘(ℝ, Fin A₂s.n → ℝ)
        (A₂s.log (y 0 : FloerTime)) (r.loop (y 0 : FloerTime)) v))
    (M33 : Fin 2 → ℝ → (Fin (D.m₃.src.choice.tube true).n → ℝ) →L[ℝ]
      (Fin (D.m₃.tgt.choice.tube true).n → ℝ))
    (hM33_eq : ∀ (d : Fin 2) (y : PlaneCoord) (v : TangentSpace T.I (r.loop (y 0 : FloerTime))),
      let A₃t : FloerTube r := D.m₃.tgt.choice.tube true
      let A₃s : FloerTube r := D.m₃.src.choice.tube true
      mfderiv T.I 𝓘(ℝ, Fin A₃t.n → ℝ) (A₃t.log (y 0 : FloerTime)) (r.loop (y 0 : FloerTime))
        (projDs r D.m₂.stage.path.minus y v (planeDir d)) =
      M33 d (y 0) (mfderiv T.I 𝓘(ℝ, Fin A₃s.n → ℝ)
        (A₃s.log (y 0 : FloerTime)) (r.loop (y 0 : FloerTime)) v))
    (CM22 CM33 : Fin 2 → ℝ)
    (hCM22_nn : ∀ d : Fin 2, 0 ≤ CM22 d)
    (hCM22 : ∀ (d : Fin 2) (N₀ : ℝ) (g : PlaneCoord → Fin (D.m₂.src.choice.tube false).n → ℝ),
      IsFloerTail (k - 1) δ N₀ g →
      IsFloerTail (k - 1) δ (N₀ + 1) (fun y => M22 d (y 0) (g y)) ∧
      floerTailNorm (k - 1) δ (N₀ + 1) (fun y => M22 d (y 0) (g y)) ≤
        CM22 d * floerTailNorm (k - 1) δ N₀ g)
    (hCM33_nn : ∀ d : Fin 2, 0 ≤ CM33 d)
    (hCM33 : ∀ (d : Fin 2) (N₀ : ℝ) (g : PlaneCoord → Fin (D.m₃.src.choice.tube true).n → ℝ),
      IsFloerTail (k - 1) δ N₀ g →
      IsFloerTail (k - 1) δ (N₀ + 1) (fun y => M33 d (y 0) (g y)) ∧
      floerTailNorm (k - 1) δ (N₀ + 1) (fun y => M33 d (y 0) (g y)) ≤
        CM33 d * floerTailNorm (k - 1) δ N₀ g)
    {R_geom : ℝ}
    (hL_geom : 2 * R_geom + 12 ≤ L'₂)
    (hRg_R0 : (D.R₀ : ℝ) ≤ R_geom) (hRg_Rp2 : Rp₂ ≤ R_geom) (hRg_Rp3 : Rp₃ ≤ R_geom)
    (hRg_c2t : D.m₂.tgt.choice.cut ≤ R_geom) (hRg_c3t : D.m₃.tgt.choice.cut ≤ R_geom)
    (hRg_c2s : D.m₂.src.choice.cut ≤ R_geom) (hRg_c3s : D.m₃.src.choice.cut ≤ R_geom)
    (z : D.K) (ξ₂ : PlaneCoord → T.E) (ξ₃ : PlaneCoord → T.E)
    (hξ₂ : D.m₂.src.rel z.2.1.1.2 ξ₂) (hξ₃ : D.m₃.src.rel z.2.2.1.2 ξ₃)
    (hM2_le : floerTailNorm (k - 1) δ (L'₂ - 4)
      (D.m₂.stage.includeData.1.raw.tubeExpr false (D.m₂.src.choice.tube false) ξ₂) ≤ ε_tail)
    (hM3_le : floerTailNorm (k - 1) δ (L'₂ - 4)
      (D.m₃.stage.includeData.1.raw.tubeExpr true (D.m₃.src.choice.tube true) ξ₃) ≤ ε_tail) :
    ‖ops.S_pos (stabilizedValue gR.d₂₃.glued.op gR.S₂₃.L₃ (rightIteratedStep1Preglue gR z))‖ +
    ‖ops.S_neg (stabilizedValue gR.d₂₃.glued.op gR.S₂₃.L₃ (rightIteratedStep1Preglue gR z))‖ ≤
    (tailCutoffConst (k - 1) Bcut * (CM22 0 + CM22 1 + CM33 0 + CM33 1) + 1) * ε_tail := by
  have hRg_nn : 0 ≤ R_geom := (Nat.cast_nonneg (α := ℝ) D.R₀).trans hRg_R0
  set Ccut : ℝ := tailCutoffConst (k - 1) Bcut
  have hCcut_nn : 0 ≤ Ccut := tailCutoffConst_nonneg (k - 1) hBcut_nn
  have hd_cd : ContDiff ℝ ∞ (deriv floerCut) := (contDiff_infty_iff_deriv.mp contDiff_floerCut').2
  let A₂s : FloerTube r := D.m₂.src.choice.tube false
  let A₂t : FloerTube r := D.m₂.tgt.choice.tube false
  let A₃s : FloerTube r := D.m₃.src.choice.tube true
  let A₃t : FloerTube r := D.m₃.tgt.choice.tube true
  have hpos_j : ‖ops.S_pos (stabilizedValue gR.d₂₃.glued.op gR.S₂₃.L₃
        (rightIteratedStep1Preglue gR z))‖ ≤
      Ccut * (CM22 0 + CM22 1) * ε_tail := by
    obtain ⟨θp, hθp⟩ := D.m₂.tgt.isRealization.exists_rep
      (ops.S_pos (stabilizedValue gR.d₂₃.glued.op gR.S₂₃.L₃ (rightIteratedStep1Preglue gR z)))
    have hform := inv.hS_pos_def z ξ₂ θp hξ₂ hθp
    have hvan : ∀ᵐ y : PlaneCoord, y 1 ≤ max Rp₂ D.m₂.tgt.choice.cut → θp (reflectAt false y) = 0 := by
      have hmp := (ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.reflIso false).measurePreserving
      have href_eq : ∀ y : PlaneCoord,
          (ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.reflIso false) y =
            reflectAt false y := fun y => by
        ext i; fin_cases i <;>
          simp [ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.reflIso,
            Tube.refl1, reflectAt, planeDir]; ring
      filter_upwards [hmp.quasiMeasurePreserving.ae hform] with y hy hy_le
      rw [href_eq] at hy
      rw [hy]
      have h1 : (reflectAt false y) 1 = -y 1 := by simp [reflectAt, planeDir]; ring
      rw [h1]
      have harg : 2 ≤ -y 1 + L'₂ := by linarith [max_le hRg_Rp2 hRg_c2t]
      rw [deriv_floerCut_eq_zero_of_not_mem (Or.inr harg), zero_smul]
    rw [targetNorm_eq_single_end_tail D.m₂ false hRp₂ hθp hvan]
    have hcomp : ∀ d : Fin 2,
        floerTailNorm (k - 1) δ D.m₂.tgt.choice.cut
          (D.m₂.stage.includeData.1.raw.tubeExpr false A₂t (fun y => θp y (planeDir d))) ≤
        Ccut * CM22 d * ε_tail := by
      intro d
      let φp : ℝ → ℝ := fun s => deriv floerCut (-s + L'₂)
      have hφp_cd : ContDiff ℝ ∞ φp := hd_cd.comp (contDiff_id.neg.add contDiff_const)
      have hφp0 : ∀ s : ℝ, s ≤ (L'₂ - 3) + 1 / 2 ∨ L'₂ - 1 ≤ s → φp s = 0 := fun s hs => by
        dsimp only [φp]
        rcases hs with h1 | h2
        · exact deriv_floerCut_eq_zero_of_not_mem (Or.inr (by linarith))
        · exact deriv_floerCut_eq_zero_of_not_mem (Or.inl (by linarith))
      have hφpB : ∀ i ≤ k - 1, ∀ s : ℝ, |iteratedDeriv i φp s| ≤ Bcut := fun i hi s => by
        dsimp only [φp]
        rw [iteratedDeriv_comp_neg_add (deriv floerCut) hd_cd, abs_mul, abs_pow, abs_neg,
          abs_one, one_pow, one_mul]
        exact hBcut i hi _
      let g₂ : PlaneCoord → Fin A₂s.n → ℝ :=
        D.m₂.stage.includeData.1.raw.tubeExpr false A₂s ξ₂
      have hg₂_tail : IsFloerTail (k - 1) δ (L'₂ - 4) g₂ :=
        (floerTailNorm_mono_cut (by linarith : D.m₂.src.choice.cut ≤ L'₂ - 4)
          (floerTailNorm_mono_order (Nat.sub_le k 1)
            ((D.m₂.src.isRealization.rep_mem _ _ hξ₂).2.2 false)).1).1
      have hM_mul := hCM22 d (L'₂ - 4) g₂ hg₂_tail
      have hcut_mul := floerTailNorm_mul_cutoff_le (n := A₂t.n) (m := k - 1)
        (δ := δ) (N := D.m₂.tgt.choice.cut) (M₁ := L'₂ - 3) (M₂ := L'₂ - 1) (B := Bcut)
        (by linarith) (by linarith) hBcut_nn hφp_cd hφp0 hφpB
        ((show L'₂ - 4 + 1 = L'₂ - 3 by ring) ▸ hM_mul.1)
      have hae_eq : D.m₂.stage.includeData.1.raw.tubeExpr false A₂t (fun y => θp y (planeDir d))
          =ᵐ[volume.restrict (endStrip D.m₂.tgt.choice.cut)]
          fun y => φp (y 1) • M22 d (y 0) (g₂ y) := by
        have hmp := (ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.reflIso false).measurePreserving
        have href_eq : ∀ y : PlaneCoord,
            (ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.reflIso false) y =
              reflectAt false y := fun y => by
          ext i; fin_cases i <;>
            simp [ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.reflIso,
              Tube.refl1, reflectAt, planeDir]; ring
        filter_upwards [ae_restrict_of_ae (hmp.quasiMeasurePreserving.ae hform)] with y hy
        rw [href_eq] at hy
        have hy1_r : (reflectAt false y) 1 = -y 1 := by simp [reflectAt, planeDir]; ring
        have hy0_r : (reflectAt false y) 0 = y 0 := by simp [reflectAt, planeDir]
        by_cases hsupp : y 1 ≤ (L'₂ - 3) + 1 / 2 ∨ L'₂ - 1 ≤ y 1
        · have hφ0 : φp (y 1) = 0 := hφp0 (y 1) hsupp
          have hθ0 : θp (reflectAt false y) = 0 := by
            rw [hy, hy1_r]; change φp (y 1) • _ = 0; rw [hφ0, zero_smul]
          simp [FloerCylinderInput.tubeExpr, hθ0, hφ0]
        · push_neg at hsupp
          have hout2 : D.m₂.stage.map.outward false y = r.loop (y 0 : FloerTime) :=
            m2_map_left_eq D (y 0 : FloerTime) (-y 1) (by linarith)
          have hte : D.m₂.stage.includeData.1.raw.tubeExpr false A₂t (fun z => θp z (planeDir d)) y =
              φp (y 1) • mfderiv T.I 𝓘(ℝ, Fin A₂t.n → ℝ) (A₂t.log (y 0 : FloerTime))
                (r.loop (y 0 : FloerTime))
                (projDs r D.m₂.stage.path.minus y (ξ₂ (reflectAt false y)) (planeDir d)) := by
            have hproj_y0 : projDs r D.m₂.stage.path.minus (reflectAt false y)
                (ξ₂ (reflectAt false y)) (planeDir d) =
                projDs r D.m₂.stage.path.minus y (ξ₂ (reflectAt false y)) (planeDir d) := by
              unfold projDs; rw [hy0_r]
            have hφ_eq : deriv floerCut ((reflectAt false y) 1 + L'₂) = φp (y 1) := by
              dsimp only [φp]; rw [hy1_r]
            change mfderiv T.I 𝓘(ℝ, Fin A₂t.n → ℝ) (A₂t.log (y 0 : FloerTime))
                (D.m₂.stage.map.outward false y) (θp (reflectAt false y) (planeDir d)) = _
            rw [hy, hφ_eq]
            change mfderiv T.I 𝓘(ℝ, Fin A₂t.n → ℝ) (A₂t.log (y 0 : FloerTime))
                (D.m₂.stage.map.outward false y)
                (φp (y 1) • projDs r D.m₂.stage.path.minus (reflectAt false y)
                  (ξ₂ (reflectAt false y)) (planeDir d)) = _
            rw [hproj_y0, _root_.map_smul]
            exact congrArg (φp (y 1) • ·) (mfderiv_tube_congr_pt A₂t (y 0 : FloerTime) hout2 _)
          rw [hte, hM22_eq d y (ξ₂ (reflectAt false y))]
          congr 2
          exact (mfderiv_tube_congr_pt A₂s (y 0 : FloerTime) hout2 (ξ₂ (reflectAt false y))).symm
      rw [(floerTailNorm_congr_ae hae_eq).2]
      have hcut_eq : L'₂ - 4 + 1 = L'₂ - 3 := by ring
      calc floerTailNorm (k - 1) δ D.m₂.tgt.choice.cut (fun y => φp (y 1) • M22 d (y 0) (g₂ y))
          ≤ Ccut * floerTailNorm (k - 1) δ (L'₂ - 3) (fun y => M22 d (y 0) (g₂ y)) := hcut_mul.2
        _ ≤ Ccut * (CM22 d * floerTailNorm (k - 1) δ (L'₂ - 4) g₂) := by
            rw [← hcut_eq]; exact mul_le_mul_of_nonneg_left hM_mul.2 hCcut_nn
        _ ≤ Ccut * (CM22 d * ε_tail) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM2_le (hCM22_nn d)) hCcut_nn
        _ = Ccut * CM22 d * ε_tail := by ring
    rw [Fin.sum_univ_two]
    calc floerTailNorm (k - 1) δ D.m₂.tgt.choice.cut
            (D.m₂.stage.includeData.1.raw.tubeExpr false A₂t (fun y => θp y (planeDir 0))) +
          floerTailNorm (k - 1) δ D.m₂.tgt.choice.cut
            (D.m₂.stage.includeData.1.raw.tubeExpr false A₂t (fun y => θp y (planeDir 1)))
        ≤ Ccut * CM22 0 * ε_tail + Ccut * CM22 1 * ε_tail := add_le_add (hcomp 0) (hcomp 1)
      _ = Ccut * (CM22 0 + CM22 1) * ε_tail := by ring
  have hneg_j : ‖ops.S_neg (stabilizedValue gR.d₂₃.glued.op gR.S₂₃.L₃
        (rightIteratedStep1Preglue gR z))‖ ≤
      Ccut * (CM33 0 + CM33 1) * ε_tail := by
    obtain ⟨θn, hθn⟩ := D.m₃.tgt.isRealization.exists_rep
      (ops.S_neg (stabilizedValue gR.d₂₃.glued.op gR.S₂₃.L₃ (rightIteratedStep1Preglue gR z)))
    have hform := inv.hS_neg_def z ξ₃ θn hξ₃ hθn
    have hvan : ∀ᵐ y : PlaneCoord, y 1 ≤ max Rp₃ D.m₃.tgt.choice.cut → θn (reflectAt true y) = 0 := by
      filter_upwards [hform] with y hy hy_le
      rw [show reflectAt true y = y from rfl, hy]
      have harg : 2 ≤ -y 1 + L'₂ := by linarith [max_le hRg_Rp3 hRg_c3t]
      rw [deriv_floerCut_eq_zero_of_not_mem (Or.inr harg), neg_zero, zero_smul]
    rw [targetNorm_eq_single_end_tail D.m₃ true hRp₃ hθn hvan]
    have hcomp : ∀ d : Fin 2,
        floerTailNorm (k - 1) δ D.m₃.tgt.choice.cut
          (D.m₃.stage.includeData.1.raw.tubeExpr true A₃t (fun y => θn y (planeDir d))) ≤
        Ccut * CM33 d * ε_tail := by
      intro d
      let f_neg : ℝ → ℝ := fun s => deriv floerCut (-s + L'₂)
      have hf_neg_cd : ContDiff ℝ ∞ f_neg := hd_cd.comp (contDiff_id.neg.add contDiff_const)
      let φn : ℝ → ℝ := fun s => -f_neg s
      have hφn_cd : ContDiff ℝ ∞ φn := hf_neg_cd.neg
      have hφn0 : ∀ s : ℝ, s ≤ (L'₂ - 3) + 1 / 2 ∨ L'₂ - 1 ≤ s → φn s = 0 := fun s hs => by
        dsimp only [φn, f_neg]
        rcases hs with h1 | h2
        · rw [deriv_floerCut_eq_zero_of_not_mem (Or.inr (by linarith)), neg_zero]
        · rw [deriv_floerCut_eq_zero_of_not_mem (Or.inl (by linarith)), neg_zero]
      have hφnB : ∀ i ≤ k - 1, ∀ s : ℝ, |iteratedDeriv i φn s| ≤ Bcut := fun i hi s => by
        dsimp only [φn]
        rw [iteratedDeriv_neg_fun f_neg hf_neg_cd]
        dsimp only [f_neg]
        rw [iteratedDeriv_comp_neg_add (deriv floerCut) hd_cd, abs_neg, abs_mul, abs_pow, abs_neg,
          abs_one, one_pow, one_mul]
        exact hBcut i hi _
      let g₃ : PlaneCoord → Fin A₃s.n → ℝ :=
        D.m₃.stage.includeData.1.raw.tubeExpr true A₃s ξ₃
      have hg₃_tail : IsFloerTail (k - 1) δ (L'₂ - 4) g₃ :=
        (floerTailNorm_mono_cut (by linarith : D.m₃.src.choice.cut ≤ L'₂ - 4)
          (floerTailNorm_mono_order (Nat.sub_le k 1)
            ((D.m₃.src.isRealization.rep_mem _ _ hξ₃).2.2 true)).1).1
      have hM_mul := hCM33 d (L'₂ - 4) g₃ hg₃_tail
      have hcut_mul := floerTailNorm_mul_cutoff_le (n := A₃t.n) (m := k - 1)
        (δ := δ) (N := D.m₃.tgt.choice.cut) (M₁ := L'₂ - 3) (M₂ := L'₂ - 1) (B := Bcut)
        (by linarith) (by linarith) hBcut_nn hφn_cd hφn0 hφnB
        ((show L'₂ - 4 + 1 = L'₂ - 3 by ring) ▸ hM_mul.1)
      have hae_eq : D.m₃.stage.includeData.1.raw.tubeExpr true A₃t (fun y => θn y (planeDir d))
          =ᵐ[volume.restrict (endStrip D.m₃.tgt.choice.cut)]
          fun y => φn (y 1) • M33 d (y 0) (g₃ y) := by
        filter_upwards [ae_restrict_of_ae hform] with y hy
        by_cases hsupp : y 1 ≤ (L'₂ - 3) + 1 / 2 ∨ L'₂ - 1 ≤ y 1
        · have hφ0 : φn (y 1) = 0 := hφn0 (y 1) hsupp
          have hθ0 : θn y = 0 := by
            rw [hy]; change φn (y 1) • _ = 0; rw [hφ0, zero_smul]
          simp [FloerCylinderInput.tubeExpr, show reflectAt true y = y from rfl, hθ0, hφ0]
        · push_neg at hsupp
          have hout3 : D.m₃.stage.map.outward true y = r.loop (y 0 : FloerTime) :=
            m3_map_right_eq D (y 0 : FloerTime) (y 1) (by linarith)
          have hte : D.m₃.stage.includeData.1.raw.tubeExpr true A₃t (fun z => θn z (planeDir d)) y =
              φn (y 1) • mfderiv T.I 𝓘(ℝ, Fin A₃t.n → ℝ) (A₃t.log (y 0 : FloerTime))
                (r.loop (y 0 : FloerTime))
                (projDs r D.m₂.stage.path.minus y (ξ₃ y) (planeDir d)) := by
            have hφ_eq : -deriv floerCut (-y 1 + L'₂) = φn (y 1) := rfl
            change mfderiv T.I 𝓘(ℝ, Fin A₃t.n → ℝ) (A₃t.log (y 0 : FloerTime))
                (D.m₃.stage.map.outward true y) (θn y (planeDir d)) = _
            rw [hy, hφ_eq]
            change mfderiv T.I 𝓘(ℝ, Fin A₃t.n → ℝ) (A₃t.log (y 0 : FloerTime))
                (D.m₃.stage.map.outward true y)
                (φn (y 1) • projDs r D.m₂.stage.path.minus y (ξ₃ y) (planeDir d)) = _
            rw [_root_.map_smul]
            exact congrArg (φn (y 1) • ·) (mfderiv_tube_congr_pt A₃t (y 0 : FloerTime) hout3 _)
          rw [hte, hM33_eq d y (ξ₃ y)]
          congr 2
          exact (mfderiv_tube_congr_pt A₃s (y 0 : FloerTime) hout3 (ξ₃ y)).symm
      rw [(floerTailNorm_congr_ae hae_eq).2]
      have hcut_eq : L'₂ - 4 + 1 = L'₂ - 3 := by ring
      calc floerTailNorm (k - 1) δ D.m₃.tgt.choice.cut (fun y => φn (y 1) • M33 d (y 0) (g₃ y))
          ≤ Ccut * floerTailNorm (k - 1) δ (L'₂ - 3) (fun y => M33 d (y 0) (g₃ y)) := hcut_mul.2
        _ ≤ Ccut * (CM33 d * floerTailNorm (k - 1) δ (L'₂ - 4) g₃) := by
            rw [← hcut_eq]; exact mul_le_mul_of_nonneg_left hM_mul.2 hCcut_nn
        _ ≤ Ccut * (CM33 d * ε_tail) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM3_le (hCM33_nn d)) hCcut_nn
        _ = Ccut * CM33 d * ε_tail := by ring
    rw [Fin.sum_univ_two]
    calc floerTailNorm (k - 1) δ D.m₃.tgt.choice.cut
            (D.m₃.stage.includeData.1.raw.tubeExpr true A₃t (fun y => θn y (planeDir 0))) +
          floerTailNorm (k - 1) δ D.m₃.tgt.choice.cut
            (D.m₃.stage.includeData.1.raw.tubeExpr true A₃t (fun y => θn y (planeDir 1)))
        ≤ Ccut * CM33 0 * ε_tail + Ccut * CM33 1 * ε_tail := add_le_add (hcomp 0) (hcomp 1)
      _ = Ccut * (CM33 0 + CM33 1) * ε_tail := by ring
  nlinarith [hpos_j, hneg_j, hε_pos]

/-- Uniform `L² ⊕ ℓ²` bound on the step-1 projection error `z₂₃ - u₂₃` on `gR.d₂₃` for all large `L'₂`. -/
private lemma exists_d23_proj_error_bound
    {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}
    (D : SmoothTripleData T p q r s k δ) :
    ∃ M₂₃ : ℝ, (D.R₀ : ℝ) + 4 ≤ M₂₃ ∧
      ∀ (L'₂ L'₁ : ℝ) (gR : RightIteratedGluing D L'₂ L'₁),
        M₂₃ ≤ L'₂ → M₂₃ + L'₂ ≤ L'₁ →
        ∀ x : D.K,
          Real.sqrt (gluedL2NormSq gR.d₂₃ gR.hl2₂₃
            (FloerGluingAssoc.stdAuxInnerProduct (gR.S₂₃.n₁ + gR.S₂₃.n₂))
            ((rightIteratedStep1Proj gR x : Aux (gR.S₂₃.n₁ + gR.S₂₃.n₂) × gR.d₂₃.glued.W) -
              rightIteratedStep1Preglue gR x)) ≤
          (1 / 8 : ℝ) * tripleL2Norm D x := by
  haveI : FiniteDimensional ℝ (stabilizedKernel D.m₁.op D.C₁.L) :=
    stabilized_finite D.m₁.op D.C₁.L D.m₁.fredholm
  haveI : FiniteDimensional ℝ (stabilizedKernel D.m₂.op D.C₂.L) :=
    stabilized_finite D.m₂.op D.C₂.L D.m₂.fredholm
  haveI : FiniteDimensional ℝ (stabilizedKernel D.m₃.op D.C₃.L) :=
    stabilized_finite D.m₃.op D.C₃.L D.m₃.fredholm
  haveI : FiniteDimensional ℝ D.K := inferInstance
  have hδ_pos : 0 < δ := D.m₂.stage.small.2.1
  have h4k : 4 ≤ k - 1 :=
    ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels.four_le_pred_order
      D.m₂.stage.includeData.1
  -- 1. Bounded right inverses for `D.m₂` and `D.m₃`
  obtain ⟨Q₂, hQ₂⟩ := exists_bounded_rightInverse (augmented D.m₂.op D.C₂.L) D.C₂.surj
    (stabilized_finite D.m₂.op D.C₂.L D.m₂.fredholm)
  obtain ⟨Q₃, hQ₃⟩ := exists_bounded_rightInverse (augmented D.m₃.op D.C₃.L) D.C₃.surj
    (stabilized_finite D.m₃.op D.C₃.L D.m₃.fredholm)
  -- 2. `L²` bounds on `D.m₂` and `D.m₃`
  obtain ⟨CL2, hCL2_nn, hCL2⟩ := exists_floerL2NormSq_bound D.m₂
  obtain ⟨CL3, hCL3_nn, hCL3⟩ := exists_floerL2NormSq_bound D.m₃
  -- 3. Patch radii for `D.m₂.tgt` and `D.m₃.tgt`
  obtain ⟨Rp₂, hRp₂_nn, hRp₂⟩ := exists_patch_radius D.m₂.tgt.choice
  obtain ⟨Rp₃, hRp₃_nn, hRp₃⟩ := exists_patch_radius D.m₃.tgt.choice
  -- 4. Uniform `C^{k-1}` bound on `deriv floerCut`
  obtain ⟨Bcut, hBcut_nn, hBcut⟩ := exists_deriv_floerCut_bound (k - 1)
  set Ccut : ℝ := tailCutoffConst (k - 1) Bcut
  have hCcut_nn : 0 ≤ Ccut := tailCutoffConst_nonneg (k - 1) hBcut_nn
  -- 5. Smooth `1`-periodic tube matrices for `projDs` (4 pairs of tubes × 2 directions `d : Fin 2`)
  let A₂s : FloerTube r := D.m₂.src.choice.tube false
  let A₂t : FloerTube r := D.m₂.tgt.choice.tube false
  let A₃s : FloerTube r := D.m₃.src.choice.tube true
  let A₃t : FloerTube r := D.m₃.tgt.choice.tube true
  choose M32 hM32_cd hM32_per hM32_eq using fun d : Fin 2 =>
    exists_projDs_tube_matrix D.m₂ A₃s A₂t d
  choose M23 hM23_cd hM23_per hM23_eq using fun d : Fin 2 =>
    exists_projDs_tube_matrix D.m₂ A₂s A₃t d
  choose M22 hM22_cd hM22_per hM22_eq using fun d : Fin 2 =>
    exists_projDs_tube_matrix D.m₂ A₂s A₂t d
  choose M33 hM33_cd hM33_per hM33_eq using fun d : Fin 2 =>
    exists_projDs_tube_matrix D.m₂ A₃s A₃t d
  choose CM32 hCM32_nn hCM32 using fun d : Fin 2 =>
    floerTailNorm_constS_matrix_le h4k hδ_pos.le (M32 d) (hM32_cd d) (hM32_per d)
  choose CM23 hCM23_nn hCM23 using fun d : Fin 2 =>
    floerTailNorm_constS_matrix_le h4k hδ_pos.le (M23 d) (hM23_cd d) (hM23_per d)
  choose CM22 hCM22_nn hCM22 using fun d : Fin 2 =>
    floerTailNorm_constS_matrix_le h4k hδ_pos.le (M22 d) (hM22_cd d) (hM22_per d)
  choose CM33 hCM33_nn hCM33 using fun d : Fin 2 =>
    floerTailNorm_constS_matrix_le h4k hδ_pos.le (M33 d) (hM33_cd d) (hM33_per d)
  set C_E : ℝ :=
    Ccut * ((CM32 0 + CM32 1) * ‖Q₃‖ + (CM23 0 + CM23 1) * ‖Q₂‖) + 1
  have hCE_pos : 0 < C_E := by
    have h1 := hCM32_nn 0; have h2 := hCM32_nn 1; have h3 := hCM23_nn 0; have h4 := hCM23_nn 1
    dsimp only [C_E]; positivity
  have hexp_tends : Tendsto (fun L : ℝ => C_E * Real.exp (-δ * L)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun L : ℝ => -δ * L) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hδ_pos) tendsto_id
    simpa only [mul_zero] using (Real.tendsto_exp_atBot.comp h1).const_mul C_E
  obtain ⟨L_contr, hL_contr⟩ := Metric.tendsto_atTop.mp hexp_tends (1 / 2) (by norm_num)
  set C_v : ℝ :=
    ((D.C₂.n : ℝ) + 2 * CL2) * ‖Q₂‖ ^ 2 + ((D.C₃.n : ℝ) + 2 * CL3) * ‖Q₃‖ ^ 2 + 1
  have hCv_pos : 0 < C_v := by dsimp only [C_v]; positivity
  obtain ⟨cK, hcK_pos, hcK⟩ := exists_tripleL2Norm_lower_bound D
  obtain ⟨rdim, b, Ccoord, hCcoord_pos, hCcoord⟩ := exists_basis_coord_bound_pure (K := D.K)
  set C_max : ℝ := (∑ j : Fin rdim, Ccoord j) + 1
  have hCmax_pos : 0 < C_max := by
    have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => (hCcoord_pos j).le
    dsimp only [C_max]; linarith
  choose ξ₂b hξ₂b using fun j : Fin rdim => D.m₂.src.isRealization.exists_rep (b j).2.1.1.2
  choose ξ₃b hξ₃b using fun j : Fin rdim => D.m₃.src.isRealization.exists_rep (b j).2.2.1.2
  set C_def : ℝ := Ccut * (CM22 0 + CM22 1 + CM33 0 + CM33 1) + 1
  have hCdef_pos : 0 < C_def := by
    have := hCM22_nn 0; have := hCM22_nn 1; have := hCM33_nn 0; have := hCM33_nn 1
    dsimp only [C_def]; positivity
  set ε_tail : ℝ := cK / (32 * Real.sqrt C_v * C_def * ((rdim : ℝ) + 1) * C_max)
  have hε_pos : 0 < ε_tail := by positivity
  have hT2 : ∀ j : Fin rdim, ∃ M : ℝ, D.m₂.src.choice.cut ≤ M ∧
      ∀ R : ℝ, M ≤ R →
        floerTailNorm (k - 1) δ R
          (D.m₂.stage.includeData.1.raw.tubeExpr false A₂s (ξ₂b j)) ≤ ε_tail := fun j =>
    floerTailNorm_tendsto_zero
      (floerTailNorm_mono_order (Nat.sub_le k 1)
        ((D.m₂.src.isRealization.rep_mem _ _ (hξ₂b j)).2.2 false)).1 hε_pos
  have hT3 : ∀ j : Fin rdim, ∃ M : ℝ, D.m₃.src.choice.cut ≤ M ∧
      ∀ R : ℝ, M ≤ R →
        floerTailNorm (k - 1) δ R
          (D.m₃.stage.includeData.1.raw.tubeExpr true A₃s (ξ₃b j)) ≤ ε_tail := fun j =>
    floerTailNorm_tendsto_zero
      (floerTailNorm_mono_order (Nat.sub_le k 1)
        ((D.m₃.src.isRealization.rep_mem _ _ (hξ₃b j)).2.2 true)).1 hε_pos
  choose M2b hM2b_ge hM2b using hT2
  choose M3b hM3b_ge hM3b using hT3
  set M_basis : ℝ := (∑ j : Fin rdim, max (M2b j) 0) + (∑ j : Fin rdim, max (M3b j) 0)
  have hM2b_le : ∀ j : Fin rdim, M2b j ≤ M_basis := fun j => by
    have h1 := Finset.single_le_sum (f := fun i => max (M2b i) 0)
      (fun _ _ => le_max_right _ _) (Finset.mem_univ j)
    have h2 : 0 ≤ ∑ i : Fin rdim, max (M3b i) 0 := Finset.sum_nonneg fun _ _ => le_max_right _ _
    dsimp only [M_basis]; linarith [le_max_left (M2b j) 0]
  have hM3b_le : ∀ j : Fin rdim, M3b j ≤ M_basis := fun j => by
    have h1 := Finset.single_le_sum (f := fun i => max (M3b i) 0)
      (fun _ _ => le_max_right _ _) (Finset.mem_univ j)
    have h2 : 0 ≤ ∑ i : Fin rdim, max (M2b i) 0 := Finset.sum_nonneg fun _ _ => le_max_right _ _
    dsimp only [M_basis]; linarith [le_max_left (M3b j) 0]
  set R_geom : ℝ :=
    max (D.R₀ : ℝ) (max (max Rp₂ Rp₃)
      (max (max D.m₂.tgt.choice.cut D.m₃.tgt.choice.cut)
        (max D.m₂.src.choice.cut D.m₃.src.choice.cut)))
  set M₂₃ : ℝ := max (max ((D.R₀ : ℝ) + 4) (2 * R_geom + 12)) (max (max L_contr 0) (M_basis + 6))
  have hM₂₃_R0 : (D.R₀ : ℝ) + 4 ≤ M₂₃ := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨M₂₃, hM₂₃_R0, fun L'₂ L'₁ gR hL'₂ hL'₁ x => ?_⟩
  have hL_geom : 2 * R_geom + 12 ≤ L'₂ :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans hL'₂
  have hL_contr_ge : L_contr ≤ L'₂ :=
    ((le_max_left L_contr 0).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hL'₂
  have hL_basis : M_basis + 6 ≤ L'₂ :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hL'₂
  have hRg_R0 : (D.R₀ : ℝ) ≤ R_geom := le_max_left _ _
  have hRg_Rp2 : Rp₂ ≤ R_geom := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hRg_Rp3 : Rp₃ ≤ R_geom := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hRg_c2t : D.m₂.tgt.choice.cut ≤ R_geom :=
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hRg_c3t : D.m₃.tgt.choice.cut ≤ R_geom :=
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hRg_c2s : D.m₂.src.choice.cut ≤ R_geom :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hRg_c3s : D.m₃.src.choice.cut ≤ R_geom :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  -- 6. Build splitting operators and approximate right inverse on `gR.d₂₃`
  obtain ⟨ops⟩ := exists_d23SplitGlueOps gR (by linarith)
  obtain ⟨inv⟩ := exists_d23ApproxInvData gR (by linarith) ops Q₂ hQ₂ Q₃ hQ₃
  -- 7. Contraction estimate for `E_err`
  have hexp_half : C_E * Real.exp (-δ * L'₂) ≤ 1 / 2 := by
    have h1 := hL_contr L'₂ hL_contr_ge
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hCE_pos.le (Real.exp_pos _).le)] at h1
    exact h1.le
  have hcontr : ∀ η : gR.d₂₃.glued.Y,
      ‖ops.S_pos (inv.E_err η)‖ + ‖ops.S_neg (inv.E_err η)‖ ≤
        (1 / 2 : ℝ) * (‖ops.S_pos η‖ + ‖ops.S_neg η‖) :=
    step1_contraction_bound gR ops Q₂ Q₃ inv hRp₂ hRp₃ hBcut_nn hBcut
      M32 hM32_eq M23 hM23_eq CM32 CM23 hCM32_nn hCM32 hCM23_nn hCM23
      hL_geom hRg_R0 hRg_Rp2 hRg_Rp3 hRg_c2t hRg_c3t hRg_c2s hRg_c3s hexp_half
  -- 8. Solve `(I + E_err) ζ = η₀` via Neumann series
  set η₀ : gR.d₂₃.glued.Y :=
    stabilizedValue gR.d₂₃.glued.op gR.S₂₃.L₃ (rightIteratedStep1Preglue gR x)
  obtain ⟨ζ, hζ_eq, hζ_bd⟩ := exists_neumann_solution ops.S_pos ops.S_neg ops.rho_pos ops.rho_neg
    inv.E_err ops.rho_split_id hcontr η₀
  -- 9 & 10. Orthogonality and `L² ⊕ ℓ²` bound for `z₂₃ - u₂₃`
  have hproj_v_bd := step1_ortho_and_v_bound gR ops Q₂ Q₃ inv hCL2_nn hCL2 hCL3_nn hCL3
    (by linarith) x ζ hζ_eq
  -- 11. Defect bound via basis expansion on `D.K`
  have hη₀_basis : ∀ j : Fin rdim,
      ‖ops.S_pos (stabilizedValue gR.d₂₃.glued.op gR.S₂₃.L₃ (rightIteratedStep1Preglue gR (b j)))‖ +
      ‖ops.S_neg (stabilizedValue gR.d₂₃.glued.op gR.S₂₃.L₃ (rightIteratedStep1Preglue gR (b j)))‖ ≤
      C_def * ε_tail := fun j =>
    step1_single_defect_bound gR ops Q₂ Q₃ inv hRp₂ hRp₃ hBcut_nn hBcut hε_pos
      M22 hM22_eq M33 hM33_eq CM22 CM33 hCM22_nn hCM22 hCM33_nn hCM33
      hL_geom hRg_R0 hRg_Rp2 hRg_Rp3 hRg_c2t hRg_c3t hRg_c2s hRg_c3s
      (b j) (ξ₂b j) (ξ₃b j) (hξ₂b j) (hξ₃b j)
      (hM2b j (L'₂ - 4) (by linarith [hM2b_le j]))
      (hM3b j (L'₂ - 4) (by linarith [hM3b_le j]))
  let defLin : D.K →ₗ[ℝ] gR.d₂₃.glued.Y :=
    { toFun := fun z => stabilizedValue gR.d₂₃.glued.op gR.S₂₃.L₃ (rightIteratedStep1Preglue gR z)
      map_add' := fun z₁ z₂ => by
        have hpk : rightIteratedStep1Preglue gR (z₁ + z₂) =
            rightIteratedStep1Preglue gR z₁ + rightIteratedStep1Preglue gR z₂ := by
          unfold rightIteratedStep1Preglue FloerGluingDiagram.preglueKernel rightIteratedCastPair
          have h1 : (z₁ + z₂).2.1 = z₁.2.1 + z₂.2.1 := rfl
          have h2 : (z₁ + z₂).2.2 = z₁.2.2 + z₂.2.2 := rfl
          rw [h1, h2, map_add, map_add]
          ext1
          · change gR.S₂₃.e.toLinearMap (_ + _, _ + _) = _
            rw [← Prod.mk_add_mk, map_add]; rfl
          · change gR.d₂₃.preglue (_ + _, _ + _) = _
            rw [← Prod.mk_add_mk, map_add]; rfl
        change stabilizedValue gR.d₂₃.glued.op gR.S₂₃.L₃ (rightIteratedStep1Preglue gR (z₁ + z₂)) = _
        rw [hpk, map_add]
      map_smul' := fun c z => by
        have hpk : rightIteratedStep1Preglue gR (c • z) =
            c • rightIteratedStep1Preglue gR z := by
          unfold rightIteratedStep1Preglue FloerGluingDiagram.preglueKernel rightIteratedCastPair
          have h1 : (c • z).2.1 = c • z.2.1 := rfl
          have h2 : (c • z).2.2 = c • z.2.2 := rfl
          rw [h1, h2, _root_.map_smul, _root_.map_smul]
          ext1
          · change gR.S₂₃.e.toLinearMap (c • _, c • _) = _
            rw [← Prod.smul_mk, _root_.map_smul]; rfl
          · change gR.d₂₃.preglue (c • _, c • _) = _
            rw [← Prod.smul_mk, _root_.map_smul]; rfl
        change stabilizedValue gR.d₂₃.glued.op gR.S₂₃.L₃ (rightIteratedStep1Preglue gR (c • z)) = _
        rw [hpk, _root_.map_smul]; rfl }
  have hη₀_bd : ‖ops.S_pos η₀‖ + ‖ops.S_neg η₀‖ ≤
      ((rdim : ℝ) * C_max * C_def * ε_tail) * ‖x‖ := by
    have hη₀_sum : η₀ = ∑ j : Fin rdim, (b.repr x j) • defLin (b j) := by
      change defLin x = _
      conv_lhs => rw [← b.sum_repr x]
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => _root_.map_smul defLin _ _
    have hp : ‖ops.S_pos η₀‖ ≤ ∑ j : Fin rdim, |b.repr x j| * ‖ops.S_pos (defLin (b j))‖ := by
      rw [hη₀_sum, map_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [_root_.map_smul, norm_smul, Real.norm_eq_abs]
    have hn : ‖ops.S_neg η₀‖ ≤ ∑ j : Fin rdim, |b.repr x j| * ‖ops.S_neg (defLin (b j))‖ := by
      rw [hη₀_sum, map_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [_root_.map_smul, norm_smul, Real.norm_eq_abs]
    calc ‖ops.S_pos η₀‖ + ‖ops.S_neg η₀‖
        ≤ ∑ j : Fin rdim, |b.repr x j| * (‖ops.S_pos (defLin (b j))‖ + ‖ops.S_neg (defLin (b j))‖) := by
          have hadd := add_le_add hp hn
          rw [← Finset.sum_add_distrib] at hadd
          refine hadd.trans_eq (Finset.sum_congr rfl fun j _ => by ring)
      _ ≤ ∑ _j : Fin rdim, (C_max * ‖x‖) * (C_def * ε_tail) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hcoord : |b.repr x j| ≤ C_max * ‖x‖ := by
            have h1 := hCcoord j x
            have h2 : Ccoord j ≤ C_max := by
              have := Finset.single_le_sum (f := Ccoord) (fun i _ => (hCcoord_pos i).le) (Finset.mem_univ j)
              dsimp only [C_max]; linarith
            exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg x))
          exact mul_le_mul hcoord (hη₀_basis j) (by positivity) (by positivity)
      _ = ((rdim : ℝ) * C_max * C_def * ε_tail) * ‖x‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  -- 12. Conclude `√(gluedL2NormSq ... (z₂₃ - u₂₃)) ≤ (1 / 8) * tripleL2Norm D x`
  have hsq_final : gluedL2NormSq gR.d₂₃ gR.hl2₂₃
      (FloerGluingAssoc.stdAuxInnerProduct (gR.S₂₃.n₁ + gR.S₂₃.n₂))
      ((rightIteratedStep1Proj gR x : Aux _ × gR.d₂₃.glued.W) - rightIteratedStep1Preglue gR x) ≤
      ((1 / 8 : ℝ) * tripleL2Norm D x) ^ 2 := by
    have h1 : 2 * Real.sqrt C_v * (‖ops.S_pos η₀‖ + ‖ops.S_neg η₀‖) ≤
        (1 / 8 : ℝ) * tripleL2Norm D x := by
      have hratio : 2 * Real.sqrt C_v * ((rdim : ℝ) * C_max * C_def * ε_tail) ≤ (1 / 8 : ℝ) * cK := by
        dsimp only [ε_tail]
        have hpos_den : 0 < 32 * Real.sqrt C_v * C_def * ((rdim : ℝ) + 1) * C_max := by positivity
        rw [show 2 * Real.sqrt C_v * ((rdim : ℝ) * C_max * C_def *
              (cK / (32 * Real.sqrt C_v * C_def * ((rdim : ℝ) + 1) * C_max))) =
            ((rdim : ℝ) / ((rdim : ℝ) + 1)) * ((1 / 16 : ℝ) * cK) by field_simp; ring]
        have hr_le : (rdim : ℝ) / ((rdim : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith
        nlinarith
      calc 2 * Real.sqrt C_v * (‖ops.S_pos η₀‖ + ‖ops.S_neg η₀‖)
          ≤ 2 * Real.sqrt C_v * (((rdim : ℝ) * C_max * C_def * ε_tail) * ‖x‖) :=
            mul_le_mul_of_nonneg_left hη₀_bd (by positivity)
        _ = (2 * Real.sqrt C_v * ((rdim : ℝ) * C_max * C_def * ε_tail)) * ‖x‖ := by ring
        _ ≤ ((1 / 8 : ℝ) * cK) * ‖x‖ := mul_le_mul_of_nonneg_right hratio (norm_nonneg x)
        _ = (1 / 8 : ℝ) * (cK * ‖x‖) := by ring
        _ ≤ (1 / 8 : ℝ) * tripleL2Norm D x := mul_le_mul_of_nonneg_left (hcK x) (by norm_num)
    have h2 : C_v * (‖ops.S_pos ζ‖ + ‖ops.S_neg ζ‖) ^ 2 ≤
        (2 * Real.sqrt C_v * (‖ops.S_pos η₀‖ + ‖ops.S_neg η₀‖)) ^ 2 := by
      have hsq_cv : (Real.sqrt C_v) ^ 2 = C_v := Real.sq_sqrt hCv_pos.le
      calc C_v * (‖ops.S_pos ζ‖ + ‖ops.S_neg ζ‖) ^ 2
          ≤ C_v * (2 * (‖ops.S_pos η₀‖ + ‖ops.S_neg η₀‖)) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hζ_bd 2) hCv_pos.le
        _ = (2 * Real.sqrt C_v * (‖ops.S_pos η₀‖ + ‖ops.S_neg η₀‖)) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, hsq_cv]; ring
    exact hproj_v_bd.trans (h2.trans (pow_le_pow_left₀ (by positivity) h1 2))
  exact Real.sqrt_le_iff.mpr ⟨mul_nonneg (by norm_num) (Real.sqrt_nonneg _), hsq_final⟩

end Step1Error

/-! ### Section 7: Final Theorem `TripleEndpointClosenessRightStep` -/

/-- Pillar 4b (`XT3_FA2_HOFER_GLUE_ASSOC_COMP_R`; Pardon arXiv:1309.2370v6 §C.13.5, pp. 197–199,
(C.13.22)–(C.13.24); Floer–Hofer [FH93], Prop. 9 & Thm. 10): at the right endpoint `τ = 1`,
for all neck lengths above a threshold `M₁ ≥ R₀ + 4` depending only on `D`, the `L² ⊕ ℓ²`
distance between `F.rightIteratedEquiv` and the triple orthogonal projection `Ψ₁` of `F.G 1`
is at most `(1 / 4) * tripleL2Norm D x`. -/
theorem proved : TripleEndpointClosenessRightStep := by
  intro T p q r s k δ D
  obtain ⟨M_cut, hMcut_R0, hcut⟩ := exists_cutoff_compare_bound D
  obtain ⟨M₂₃, hM23_R0, h23⟩ := exists_d23_proj_error_bound D
  refine ⟨max M_cut M₂₃, hMcut_R0.trans (le_max_left _ _), ?_⟩
  intro L₁ L₂ L'₂ L'₁ gL gR F _ _ hL'₂ hL'₁ Ψ₁ hP1 _ x
  letI := F.instW; letI := F.instSW; letI := F.instY; letI := F.instSY
  have h1 := rightIteratedEquiv_sub_Psi_le F Ψ₁ hP1 x
  have htri : gluedL2Norm (F.inner 1) (rightIteratedRawPreglue F x - F.G 1 x) ≤
      gluedL2Norm (F.inner 1) (rightIteratedRawPreglue F x - rightDoublePreglue F x) +
      gluedL2Norm (F.inner 1) (rightDoublePreglue F x - F.G 1 x) := by
    have hsplit : rightIteratedRawPreglue F x - F.G 1 x =
        (rightIteratedRawPreglue F x - rightDoublePreglue F x) +
        (rightDoublePreglue F x - F.G 1 x) := by abel
    rw [hsplit]
    exact gluedL2Norm_add_le (F.inner 1) (F.inner_symm 1) (F.inner_nonneg 1) _ _
  have h2 := rightIteratedRawPreglue_sub_doublePreglue_le F x
  have h3 := h23 L'₂ L'₁ gR ((le_max_right _ _).trans hL'₂)
    (le_trans (add_le_add_right (le_max_right _ _) L'₂) hL'₁) x
  have h4 := hcut L₁ L₂ L'₂ L'₁ gL gR F ((le_max_left _ _).trans hL'₂)
    (le_trans (add_le_add_right (le_max_left _ _) L'₂) hL'₁) x
  linarith

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.EndpointCompare.RightCompare

end
