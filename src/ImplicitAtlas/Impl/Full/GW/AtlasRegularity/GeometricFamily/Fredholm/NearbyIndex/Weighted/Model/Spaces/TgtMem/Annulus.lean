import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtMem.AnnulusFrame
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtMem.AnnulusChart

/-!
# Target Map `W^{k-1,2}` Regularity on Node Disc and Neck Annulus Charts

Proves `IsChartSobolevVec (A.dummyData.puncturedCore a) (g.D.k - 1) 2 ((A.tgtMap w η).1 a)`
for node disc charts `a = .inr (.inl e)` and active neck annulus charts `a = .inr (.inr j)`.
-/

noncomputable section
open scoped Manifold ContDiff Topology BigOperators ENNReal
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.Basic
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev
open MeasureTheory Set Topology Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtMem

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

/-! ### 1. `L²` integrability of jet components on a sub-rectangle of `period` -/

private lemma isCompact_closedBox (s₁ s₂ : ℝ) :
    IsCompact {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 ≤ 1 ∧ s₁ ≤ y 1 ∧ y 1 ≤ s₂} := by
  have heq : {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 ≤ 1 ∧ s₁ ≤ y 1 ∧ y 1 ≤ s₂} =
      (fun p : ℝ × ℝ => p.1 • planeDir 0 + p.2 • planeDir 1) '' (Icc (0 : ℝ) 1 ×ˢ Icc s₁ s₂) := by
    ext y; constructor
    · rintro ⟨h0, h1, h2, h3⟩
      refine ⟨(y 0, y 1), ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩, ?_⟩
      ext i; fin_cases i <;> simp [planeDir, EuclideanSpace.single_apply]
    · rintro ⟨⟨a, b⟩, ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩, rfl⟩
      simp [planeDir, EuclideanSpace.single_apply, h0, h1, h2, h3]
  rw [heq]
  exact (isCompact_Icc.prod isCompact_Icc).image
    ((continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const))

private lemma neckForm_jet_sq_integrableOn {I : Context} {g : G I} (hg : g.Good)
    {r : CylinderRegion} {f : PlaneCoord → Fin 2 × G.UnitFrame (I := I) → ℝ}
    {J : List (Fin 2) → PlaneCoord → Fin 2 × G.UnitFrame (I := I) → ℝ}
    (hJ : HasCovJet r.strip 0 (g.D.k - 1) f J)
    (hfin : IntegrableOn
      (fun y => (∑ j ∈ Finset.range ((g.D.k - 1) + 1), (pieceJets 0 f J y j) ^ 2) *
        Real.exp (2 * g.D.δ * r.distance y)) r.period volume)
    {s₁ s₂ : ℝ} (hsub_per : rect 0 1 s₁ s₂ ⊆ r.period)
    (hK_sub_strip : {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 ≤ 1 ∧ s₁ ≤ y 1 ∧ y 1 ≤ s₂} ⊆ r.strip)
    (hdist_nn : ∀ y ∈ rect 0 1 s₁ s₂, 0 ≤ r.distance y)
    (hF_meas : ∀ i, AEStronglyMeasurable (fun y => f y i) (volume.restrict r.strip))
    (m : G.UnitFrame (I := I)) (u : List (Fin 2)) (hu : u.length ≤ g.D.k - 1) :
    IntegrableOn (fun y => (J u y (1, m)) ^ 2) (rect 0 1 s₁ s₂) volume := by
  have hδ_pos : 0 < g.D.δ := by
    rcases hg.1 with ⟨_, _, _, _, _, _, _, _, _, hδ, _⟩; exact hδ
  have hrect_sub_K : rect 0 1 s₁ s₂ ⊆ {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 ≤ 1 ∧ s₁ ≤ y 1 ∧ y 1 ≤ s₂} :=
    fun y hy => ⟨hy.1.le, hy.2.1.le, hy.2.2.1.le, hy.2.2.2.le⟩
  have hsub_strip : rect 0 1 s₁ s₂ ⊆ r.strip := hrect_sub_K.trans hK_sub_strip
  have hE_int : IntegrableOn
      (fun y => (∑ j ∈ Finset.range ((g.D.k - 1) + 1), (pieceJets 0 f J y j) ^ 2) *
        Real.exp (2 * g.D.δ * r.distance y)) (rect 0 1 s₁ s₂) volume :=
    hfin.mono_set hsub_per
  have hwd : chartWeakDerivWord r.strip (u.map planeDir) (fun y => f y (1, m))
      (fun y => J u y (1, m)) :=
    chartWeakCovWord_zero_to_derivWord (hJ u hu) (1, m)
  have hJ_meas : AEStronglyMeasurable (fun y => J u y (1, m)) (volume.restrict (rect 0 1 s₁ s₂)) := by
    cases u with
    | nil =>
      exact ((hF_meas (1, m)).congr hwd).mono_measure (Measure.restrict_mono hsub_strip le_rfl)
    | cons d u' =>
      rcases hwd with ⟨_, _, hd⟩
      exact ((hd.2.1.mono_set hK_sub_strip).integrableOn_isCompact
        (isCompact_closedBox s₁ s₂)).aestronglyMeasurable.mono_measure
        (Measure.restrict_mono hrect_sub_K le_rfl)
  have hJ0_nil : f =ᵐ[volume.restrict (rect 0 1 s₁ s₂)] J [] :=
    ae_restrict_of_ae_restrict_of_subset hsub_strip (hJ [] (Nat.zero_le _))
  refine hE_int.mono' (hJ_meas.pow 2) ?_
  have hmem_ae : ∀ᵐ y ∂(volume.restrict (rect 0 1 s₁ s₂)), y ∈ rect 0 1 s₁ s₂ :=
    ae_restrict_mem (isOpen_rect 0 1 s₁ s₂).measurableSet
  filter_upwards [hmem_ae, hJ0_nil] with y hy hy0
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hle_sum : (J u y (1, m)) ^ 2 ≤
      ∑ j ∈ Finset.range ((g.D.k - 1) + 1), (pieceJets 0 f J y j) ^ 2 := by
    cases u with
    | nil =>
      have hnn : 0 ≤ frameNormSq (f y) := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hsq : (J [] y (1, m)) ^ 2 ≤ (pieceJets 0 f J y 0) ^ 2 := by
        rw [← congrFun hy0 (1, m), pieceJets, sub_zero, Real.sq_sqrt hnn]
        exact Finset.single_le_sum (f := fun i => (f y i) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ (1, m))
      exact hsq.trans (Finset.single_le_sum (f := fun j => (pieceJets 0 f J y j) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr (Nat.succ_pos _)))
    | cons d u' =>
      have hnn : 0 ≤ covTensorNormSq J (u'.length + 1) y :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hsq : (J (d :: u') y (1, m)) ^ 2 ≤ (pieceJets 0 f J y (u'.length + 1)) ^ 2 := by
        rw [pieceJets, Real.sq_sqrt hnn]
        simpa [List.length_cons] using sq_le_covTensorNormSq J (d :: u') y (1, m)
      exact hsq.trans (Finset.single_le_sum (f := fun j => (pieceJets 0 f J y j) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr (by simp at hu; omega)))
  have hexp : (1 : ℝ) ≤ Real.exp (2 * g.D.δ * r.distance y) :=
    Real.one_le_exp (by nlinarith [hdist_nn y hy])
  calc (J u y (1, m)) ^ 2
      ≤ ∑ j ∈ Finset.range ((g.D.k - 1) + 1), (pieceJets 0 f J y j) ^ 2 := hle_sum
    _ = (∑ j ∈ Finset.range ((g.D.k - 1) + 1), (pieceJets 0 f J y j) ^ 2) * 1 := (mul_one _).symm
    _ ≤ (∑ j ∈ Finset.range ((g.D.k - 1) + 1), (pieceJets 0 f J y j) ^ 2) *
        Real.exp (2 * g.D.δ * r.distance y) :=
      mul_le_mul_of_nonneg_left hexp (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-! ### 2. Sobolev membership on node disc and neck annulus charts -/

lemma tgtMap_sobolev_node {I : Context} {g : G I} (w : W g) (hg : g.Good)
    {p : g.D.P} (hp : p ∈ g.D.Ω) (η : (w.f p).H)
    (htgt : g.TargetSq p (w.form p η) (‖η‖ ^ 2)) (e : NodeEnd g p) :
    IsChartSobolevVec ((modelWeightedAtlasData hg hp).dummyData.puncturedCore (.inr (.inl e)))
      (g.D.k - 1) 2 (((modelWeightedAtlasData hg hp).tgtMap w η).1 (.inr (.inl e))) := by
  let A := modelWeightedAtlasData hg hp
  rcases htgt.2 with ⟨_, _, _, hneck, _⟩
  have hneck_e := hneck e.1.1
  simp only [CylSq, e.2, ↓reduceIte] at hneck_e
  rcases hneck_e with ⟨x_t, x_f, ht_piece, hf_piece, _⟩
  have hpiece : ∃ x_e,
      ContinuousOn (g.neckForm p (w.form p η) e.1.1 e.1.2) {y | valid (p.1 e.1.1) (y 1)} ∧
      IsPeriodicIn PieceKind.bubbleEnd.region (g.neckForm p (w.form p η) e.1.1 e.1.2) ∧
      HasPieceNormSq PieceKind.bubbleEnd.region 0 (g.D.k - 1) g.D.δ 0
        (g.neckForm p (w.form p η) e.1.1 e.1.2) x_e := by
    rw [e.2]; cases hb : e.1.2
    · exact ⟨x_f, hf_piece.1, hf_piece.2.1, hf_piece.2.2.2⟩
    · exact ⟨x_t, ht_piece.1, ht_piece.2.1, ht_piece.2.2.2⟩
  rcases hpiece with ⟨_, hcont, hper, ⟨J, hJ, hfin, _⟩⟩
  have hU_sub_val : PieceKind.bubbleEnd.region.strip ⊆ {y | valid (p.1 e.1.1) (y 1)} :=
    fun y hy => ⟨le_of_lt (show (0 : ℝ) < y 1 from hy), Or.inl e.2⟩
  have hF_meas : ∀ i, AEStronglyMeasurable (fun y => g.neckForm p (w.form p η) e.1.1 e.1.2 y i)
      (volume.restrict PieceKind.bubbleEnd.region.strip) := fun i =>
    ((continuous_apply i).comp_continuousOn (hcont.mono hU_sub_val)).aestronglyMeasurable
      PieceKind.bubbleEnd.region.isOpen_strip.measurableSet
  have hshift : ∀ y : PlaneCoord,
      y + planeDir 0 ∈ PieceKind.bubbleEnd.region.strip ↔ y ∈ PieceKind.bubbleEnd.region.strip := by
    intro y; change (0 : ℝ) < (y + planeDir 0) 1 ↔ (0 : ℝ) < y 1
    simp [planeDir, EuclideanSpace.single_apply]
  have hsob_ann : IsChartSobolevVec
      {z : PlaneCoord | Real.exp (-2) < ‖z‖ ∧ ‖z‖ < Real.exp (-1 / 8)} (g.D.k - 1) 2
      ((A.tgtMap w η).1 (.inr (.inl e))) := by
    refine annulus_isChartSobolevVec PieceKind.bubbleEnd.region.isOpen_strip hshift
      (r₁' := Real.exp (-3)) (r₂' := Real.exp (-1 / 16))
      (Real.exp_pos _) (Real.exp_lt_exp.mpr (by norm_num))
      (Real.exp_lt_exp.mpr (by norm_num)) (Real.exp_lt_exp.mpr (by norm_num))
      (fun y hy => by
        change (0 : ℝ) < y 1
        have h1 := hy.2.2.1; rw [Real.log_exp] at h1; linarith)
      (F := fun y m => g.neckForm p (w.form p η) e.1.1 e.1.2 y (1, m))
      (G := fun u y m => J u y (1, m))
      (hper.mono fun y hy => funext fun m => congrFun hy (1, m))
      (fun m => hF_meas (1, m))
      (fun m u hu => chartWeakCovWord_zero_to_derivWord (hJ u hu) (1, m))
      (fun m u hu => by
        rw [Real.log_exp, Real.log_exp]
        exact neckForm_jet_sq_integrableOn hg hJ hfin
          (fun y hy => ⟨hy.1.le, hy.2.1, by change (0 : ℝ) ≤ y 1; linarith [hy.2.2.1]⟩)
          (fun y hy => by change (0 : ℝ) < y 1; linarith [hy.2.2.1])
          (fun y hy => by change (0 : ℝ) ≤ y 1 - 0; linarith [hy.2.2.1])
          hF_meas m u hu)
      (nodeTgtFrame_contDiff g e.1.1)
      (fun y hy1 _ => by
        rw [Real.log_exp] at hy1
        exact nodeDiscMap_tgtFrame_eq w hg hp η htgt e (by linarith))
  have hsub_core : A.dummyData.puncturedCore (.inr (.inl e)) ⊆
      {z : PlaneCoord | Real.exp (-2) < ‖z‖ ∧ ‖z‖ < Real.exp (-1 / 8)} := by
    intro z ⟨hz_core, hz_nexc⟩
    refine ⟨?_, ?_⟩
    · by_contra hle; push_neg at hle
      have hexc : z ∈ (A.dummyData.endData e).excised := by
        change z ∈ Metric.closedBall (0 : PlaneCoord) (Real.exp (-2))
        simpa [Metric.mem_closedBall, dist_zero_right] using hle
      exact hz_nexc (mem_iUnion.mpr ⟨e, z, hexc, rfl⟩)
    · change z ∈ Metric.ball (0 : PlaneCoord) (Real.exp (-1 / 8)) at hz_core
      simpa [Metric.mem_ball, dist_zero_right] using hz_core
  exact isChartSobolevVec_mono_open (isOpen_puncturedCore hg hp (.inr (.inl e)))
    ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const))
    hsub_core hsob_ann

lemma tgtMap_sobolev_neck {I : Context} {g : G I} (w : W g) (hg : g.Good)
    {p : g.D.P} (hp : p ∈ g.D.Ω) (η : (w.f p).H)
    (htgt : g.TargetSq p (w.form p η) (‖η‖ ^ 2)) (j : {j : Fin g.D.N // p.1 j ≠ 0}) :
    IsChartSobolevVec ((modelWeightedAtlasData hg hp).dummyData.puncturedCore (.inr (.inr j)))
      (g.D.k - 1) 2 (((modelWeightedAtlasData hg hp).tgtMap w η).1 (.inr (.inr j))) := by
  let A := modelWeightedAtlasData hg hp
  rcases htgt.2 with ⟨_, _, _, hneck, _⟩
  have hneck_j := hneck j.1
  simp only [CylSq, j.2, ↓reduceIte] at hneck_j
  rcases hneck_j with ⟨c, hcont, hper, hc0, ⟨J, hJ, hfin, _⟩⟩
  simp only [Bool.false_eq_true, ↓reduceIte] at hc0
  subst hc0
  have hL : 4 < length (p.1 j.1) := ((hg.2.2.1.2 p hp).2.2 j.1).1 j.2
  have ha_pos : 0 < ‖p.1 j.1‖ := norm_pos_iff.mpr j.2
  have hlog_a : Real.log ‖p.1 j.1‖ = -(6 * length (p.1 j.1)) := by unfold length; ring
  let r₁' : ℝ := ‖p.1 j.1‖ * Real.exp (1 / 16)
  let r₁ : ℝ := ‖p.1 j.1‖ * Real.exp (1 / 8)
  let r₂ : ℝ := Real.exp (-1 / 8)
  let r₂' : ℝ := Real.exp (-1 / 16)
  have hlog_r₁' : -Real.log r₁' = 6 * length (p.1 j.1) - 1 / 16 := by
    rw [Real.log_mul ha_pos.ne' (Real.exp_pos _).ne', hlog_a, Real.log_exp]; ring
  have hlog_r₂' : -Real.log r₂' = 1 / 16 := by rw [Real.log_exp]; ring
  have hr₁_lt_r₂ : r₁ < r₂ := by
    change ‖p.1 j.1‖ * Real.exp (1 / 8) < Real.exp (-1 / 8)
    rw [← Real.exp_log ha_pos, hlog_a, ← Real.exp_add]
    exact Real.exp_lt_exp.mpr (by linarith)
  let reg := (PieceKind.bubbleNeck (length (p.1 j.1))).region
  have hU_sub_val : reg.strip ⊆ {y | valid (p.1 j.1) (y 1)} := fun y hy =>
    ⟨le_of_lt hy.1, Or.inr (le_of_lt hy.2)⟩
  have hF_meas : ∀ i, AEStronglyMeasurable (fun y => g.neckForm p (w.form p η) j.1 true y i)
      (volume.restrict reg.strip) := fun i =>
    ((continuous_apply i).comp_continuousOn (hcont.mono hU_sub_val)).aestronglyMeasurable
      reg.isOpen_strip.measurableSet
  have hshift : ∀ y : PlaneCoord, y + planeDir 0 ∈ reg.strip ↔ y ∈ reg.strip := by
    intro y; change ((0 : ℝ) < (y + planeDir 0) 1 ∧ (y + planeDir 0) 1 < 6 * length (p.1 j.1)) ↔
      ((0 : ℝ) < y 1 ∧ y 1 < 6 * length (p.1 j.1))
    simp [planeDir, EuclideanSpace.single_apply]
  have hsob_ann : IsChartSobolevVec {z : PlaneCoord | r₁ < ‖z‖ ∧ ‖z‖ < r₂} (g.D.k - 1) 2
      ((A.tgtMap w η).1 (.inr (.inr j))) := by
    refine annulus_isChartSobolevVec reg.isOpen_strip hshift
      (r₁' := r₁') (r₂' := r₂')
      (mul_pos ha_pos (Real.exp_pos _))
      (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by norm_num)) ha_pos)
      hr₁_lt_r₂ (Real.exp_lt_exp.mpr (by norm_num))
      (fun y hy => by
        rw [hlog_r₂', hlog_r₁'] at hy
        exact ⟨by linarith [hy.2.2.1], by linarith [hy.2.2.2]⟩)
      (F := fun y m => g.neckForm p (w.form p η) j.1 true y (1, m))
      (G := fun u y m => J u y (1, m))
      (hper.mono fun y hy => funext fun m => congrFun hy (1, m))
      (fun m => hF_meas (1, m))
      (fun m u hu => chartWeakCovWord_zero_to_derivWord (hJ u hu) (1, m))
      (fun m u hu => by
        rw [hlog_r₂', hlog_r₁']
        exact neckForm_jet_sq_integrableOn hg hJ hfin
          (fun y hy => ⟨hy.1.le, hy.2.1, by linarith [hy.2.2.1], by linarith [hy.2.2.2]⟩)
          (fun y hy => ⟨by linarith [hy.2.2.1], by linarith [hy.2.2.2]⟩)
          (fun y hy => le_min (by linarith [hy.2.2.1]) (by linarith [hy.2.2.2]))
          hF_meas m u hu)
      (nodeTgtFrame_contDiff g j.1)
      (fun y hy1 hy2 => by
        rw [hlog_r₂'] at hy1; rw [hlog_r₁'] at hy2
        exact neckAnnulusMap_tgtFrame_eq w hg hp η htgt j (by linarith) (by linarith))
  exact isChartSobolevVec_mono_open (isOpen_puncturedCore hg hp (.inr (.inr j)))
    ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const))
    (fun _ hy => hy.1) hsob_ann

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtMem
