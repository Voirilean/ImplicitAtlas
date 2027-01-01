import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.SrcNorm.Lower.EndWeight

/-!
# Node-End Piece Norm Bound (`p.1 j = 0`)

Bounds the `CylSq` contribution of every unsmoothed node (`p.1 j = 0`) by splitting each
branch `b ∈ {true, false}` into:
1. the constant mode `frameNormSq v ≤ (∑ i, |v i|) ^ 2 ≤ srcNorm^2`,
2. the finite collar `0 ≤ y 1 < 1` via `neckField_chartSobolev_bound`, and
3. the infinite tail `1 ≤ y 1` via `endTail_weightedIntegral_bound`.
-/

noncomputable section
open scoped Manifold ContDiff Topology BigOperators ENNReal
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.Basic
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel
open MeasureTheory Set Topology Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.SrcNorm.Lower

set_option maxHeartbeats 2400000
set_option maxRecDepth 3000

lemma puncturedSobolevNorm_le_srcNorm {ι : Type} [Fintype ι] [DecidableEq ι]
    (D : CylindricalEllipticData ι) (k : ℕ) (s : SrcTuple D) :
    D.puncturedSobolevNorm k 2 s.1 ≤ srcNorm D k s := by
  unfold srcNorm
  have hnn : 0 ≤ ∑ e : D.E, ((∑ i : ι, |s.2.1 e i|) +
      endSobolevNormVec (D.endData e).region k (s.2.2 e)) :=
    Finset.sum_nonneg fun e _ => add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.sum_nonneg fun _ _ => endNorm_nonneg _ _ _)
  linarith

lemma endPart_le_srcNorm' {ι : Type} [Fintype ι] [DecidableEq ι]
    (D : CylindricalEllipticData ι) (k : ℕ) (s : SrcTuple D) (e : D.E) :
    (∑ i : ι, |s.2.1 e i|) + endSobolevNormVec (D.endData e).region k (s.2.2 e) ≤
      srcNorm D k s := by
  unfold srcNorm
  have h1 : 0 ≤ D.puncturedSobolevNorm k 2 s.1 := core_norm_nonneg k s.1
  have h2 : (∑ i : ι, |s.2.1 e i|) + endSobolevNormVec (D.endData e).region k (s.2.2 e) ≤
      ∑ e' : D.E, ((∑ i : ι, |s.2.1 e' i|) +
        endSobolevNormVec (D.endData e').region k (s.2.2 e')) :=
    Finset.single_le_sum
      (f := fun e' => (∑ i : ι, |s.2.1 e' i|) + endSobolevNormVec (D.endData e').region k (s.2.2 e'))
      (fun e' _ => add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Finset.sum_nonneg fun _ _ => endNorm_nonneg _ _ _)) (Finset.mem_univ e)
  exact le_add_of_nonneg_of_le h1 h2

lemma end_collar_core_and_tube {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (j : Fin g.D.N) (hj : p.1 j = 0) (b : Bool) {y : PlaneCoord} (hy0 : 0 ≤ y 1) (hy1 : y 1 ≤ 1) :
    g.c.cyl p j b y ∈ (modelWeightedAtlasData hg hp).dummyData.coreSurf ∧
    (g.u p (g.c.endPt p j b y), g.node j) ∈ g.tube.target := by
  have hnode := hg.2.2.1.2 p hp
  have htube := hg.2.2.2.1
  have hpre := hg.2.2.2.2.1.2.2 p hp
  have hwide : y ∈ wide (p.1 j) := ⟨by linarith, Or.inl hj⟩
  have hvalid : valid (p.1 j) (y 1) := ⟨hy0, Or.inl hj⟩
  have hpair_eq : g.c.endPt p j b y = g.c.pair p j (box (p.1 j) b y) :=
    (((hnode.2.2 j).2.2.2 b).2 y hwide).1
  have hdisc_norm : ‖disc y‖ = Real.exp (-y 1) := by
    change ‖planeToC (endToDisc y)‖ = Real.exp (-y 1)
    rw [norm_planeToC, norm_endToDisc]
  have hdisc2 : Complex.abs (disc y) < 2 := by
    rw [← Complex.norm_eq_abs, hdisc_norm]
    exact lt_of_le_of_lt (Real.exp_le_one_iff.mpr (by linarith)) (by norm_num)
  have hbox_ann : box (p.1 j) b y ∈ ann (p.1 j) 2 := by
    rw [hj]; cases b <;> simp [box, ann, hdisc2]
  have hcore : g.c.cyl p j b y ∈ (modelWeightedAtlasData hg hp).dummyData.coreSurf := by
    rintro ⟨_, ⟨e, rfl⟩, w, hw_exc, heq⟩
    have hw_norm : ‖w‖ ≤ Real.exp (-2) := by
      change w ∈ Metric.closedBall (0 : PlaneCoord) (Real.exp (-2)) at hw_exc
      simpa [Metric.mem_closedBall, dist_zero_right] using hw_exc
    have hw_disk : w ∈ disk 1 := by
      simp only [disk, Metric.mem_ball, dist_zero_right]
      exact lt_of_le_of_lt hw_norm (Real.exp_lt_one_iff.mpr (by norm_num))
    have hν_eq : g.c.pair p j (box (p.1 j) b y) =
        g.c.pair p e.1.1 (if e.1.2 then (planeToC w, 0) else (0, planeToC w)) := by
      rw [← hpair_eq]
      have h1 := congrArg (g.D.norm p).ν heq
      change (g.D.norm p).ν (nodeDiscMap hg hp e w) = (g.D.norm p).ν (g.c.cyl p j b y) at h1
      rw [nodeDiscMap_nu hg hp e hw_disk] at h1
      exact h1.symm
    have he_ann : (if e.1.2 then (planeToC w, (0 : ℂ)) else (0, planeToC w)) ∈ ann (p.1 e.1.1) 2 := by
      have hw2 : Complex.abs (planeToC w) < 2 := by
        rw [← Complex.norm_eq_abs, norm_planeToC]
        exact lt_of_le_of_lt hw_norm (lt_trans (Real.exp_lt_one_iff.mpr (by norm_num)) (by norm_num))
      cases hb : e.1.2 <;> simp [hb, ann, e.2, hw2]
    by_cases hje : j = e.1.1
    · subst hje
      have hxy := (hnode.2.2 e.1.1).2.2.1
      have h1 := hxy _ hbox_ann
      have h2 := hxy _ he_ann
      have hbox_eq : box (p.1 e.1.1) b y = (if e.1.2 then (planeToC w, 0) else (0, planeToC w)) := by
        rw [← h1, hν_eq, h2]
      rw [hj] at hbox_eq
      cases b <;> cases hb : e.1.2
      · simp only [hb, box, Bool.false_eq_true, ↓reduceIte, zero_div] at hbox_eq
        have hd : disc y = planeToC w := (Prod.mk.inj hbox_eq).2
        have hle : Real.exp (-y 1) ≤ Real.exp (-2) := by
          rw [← hdisc_norm, hd, norm_planeToC]; exact hw_norm
        linarith [Real.exp_le_exp.mp hle]
      · simp only [hb, box, Bool.false_eq_true, ↓reduceIte, zero_div] at hbox_eq
        have hd : disc y = 0 := (Prod.mk.inj hbox_eq).2
        have := hdisc_norm; rw [hd, norm_zero] at this; linarith [Real.exp_pos (-y 1)]
      · simp only [hb, box, Bool.false_eq_true, ↓reduceIte, zero_div] at hbox_eq
        have hd : disc y = 0 := (Prod.mk.inj hbox_eq).1
        have := hdisc_norm; rw [hd, norm_zero] at this; linarith [Real.exp_pos (-y 1)]
      · simp only [hb, box, ↓reduceIte, zero_div] at hbox_eq
        have hd : disc y = planeToC w := (Prod.mk.inj hbox_eq).1
        have hle : Real.exp (-y 1) ≤ Real.exp (-2) := by
          rw [← hdisc_norm, hd, norm_planeToC]; exact hw_norm
        linarith [Real.exp_le_exp.mp hle]
    · exact Set.disjoint_left.mp (hnode.2.1 j e.1.1 hje)
        ⟨box (p.1 j) b y, hbox_ann, rfl⟩ ⟨_, he_ann, hν_eq.symm⟩
  have hpre_j := (hpre.2.2.2 j).2 b y hvalid
  have htgt_rev : (g.node j, g.u p (g.c.endPt p j b y)) ∈ g.tube.target := by
    rw [hpre_j.1]
    exact (htube.2.2.2.2.2.2.1 _ hpre_j.2.1).1
  exact ⟨hcore, (htube.2.2.2.2.2.2.2 _ _ htgt_rev).1⟩

lemma end_side_bound {I : Context} {g : G I} (w : W g) (hg : g.Good)
    {p : g.D.P} (hp : p ∈ g.D.Ω) (hsp : w.SpacesAt p) (j : Fin g.D.N) (hj : p.1 j = 0)
    (b : Bool) :
    let A := modelWeightedAtlasData hg hp
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ξ : ↥(FrozenSubspace w p)) (r : ℝ),
      HasPieceNormSq PieceKind.bubbleEnd.region 0 g.D.k g.D.δ
        (g.nodeFrame j (w.fld p ξ.1 (g.c.pair p j 0)))
        (g.neckField p (w.fld p ξ.1) j b) r →
      r ≤ C * (srcNorm A.dummyData g.D.k (A.srcMap w ξ)) ^ 2 := by
  intro A
  let e : NodeEnd g p := ⟨(j, b), hj⟩
  have hδ0 : 0 < g.D.δ := hg.1.2.2.2.2.2.2.2.2.2.1
  have hk6 : 6 ≤ g.D.k := hg.1.2.2.2.2.2.2.2.2.1
  let U_fin : Set PlaneCoord := {y | 0 < y 0 ∧ y 0 < 1 ∧ 0 < y 1 ∧ y 1 < 1}
  obtain ⟨C_fin, hC_fin, hbd_fin⟩ := neckField_chartSobolev_bound w hg hp hsp j b
    (isOpen_rect 0 1 0 1) (isCompact_closure_rect 0 1 0 1)
    (fun y hy => ⟨by linarith [(closure_rect_subset 0 1 0 1 hy).2.2.1], Or.inl hj⟩)
    (fun y hy => (end_collar_core_and_tube hg hp j hj b
      (closure_rect_subset 0 1 0 1 hy).2.2.1 (closure_rect_subset 0 1 0 1 hy).2.2.2).1)
    (fun y hy => (end_collar_core_and_tube hg hp j hj b
      (closure_rect_subset 0 1 0 1 hy).2.2.1 (closure_rect_subset 0 1 0 1 hy).2.2.2).2)
  obtain ⟨C_tail, hC_tail, hbd_tail⟩ := endTail_weightedIntegral_bound
    (ι := G.UnitFrame (I := I)) (k := g.D.k) (by omega) g.D.δ
  let vol₁ : ℝ := (volume U_fin).toReal
  let K_w : ℝ := Real.exp (2 * g.D.δ)
  let C_tot : ℝ := 1 + K_w * (2 * (2 : ℝ) ^ (g.D.k + 1) * C_fin ^ 2 + 2 * vol₁) + C_tail
  refine ⟨C_tot, by positivity, fun ξ r hr_piece => ?_⟩
  rcases hr_piece with ⟨J, hJ, hW_fin, hr_eq⟩
  set v := g.nodeFrame j (w.fld p ξ.1 (g.c.pair p j 0))
  set f := g.neckField p (w.fld p ξ.1) j b
  set N_src := srcNorm A.dummyData g.D.k (A.srcMap w ξ)
  set Np := A.dummyData.puncturedSobolevNorm g.D.k 2 (A.srcMap w ξ).1
  have hNp0 : 0 ≤ Np := core_norm_nonneg g.D.k (A.srcMap w ξ).1
  have hNp_le : Np ≤ N_src := puncturedSobolevNorm_le_srcNorm A.dummyData g.D.k (A.srcMap w ξ)
  have hN_src0 : 0 ≤ N_src := hNp0.trans hNp_le
  have hend_part := endPart_le_srcNorm' A.dummyData g.D.k (A.srcMap w ξ) e
  have hv_sum_nn : 0 ≤ ∑ i : G.UnitFrame (I := I), |v i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hend_nn : 0 ≤ endSobolevNormVec (A.dummyData.endData e).region g.D.k ((A.srcMap w ξ).2.2 e) :=
    Finset.sum_nonneg fun _ _ => endNorm_nonneg _ _ _
  have hv_le : ∑ i : G.UnitFrame (I := I), |v i| ≤ N_src := by
    change ∑ i, |(A.srcMap w ξ).2.1 e i| ≤ N_src; linarith
  have hv_sq : frameNormSq v ≤ N_src ^ 2 := by
    have h1 : frameNormSq v ≤ (∑ i : G.UnitFrame (I := I), |v i|) ^ 2 := by
      calc frameNormSq v = ∑ i, (v i) ^ 2 := rfl
        _ = ∑ i, |v i| ^ 2 := Finset.sum_congr rfl fun i _ => (sq_abs (v i)).symm
        _ ≤ (∑ i, |v i|) ^ 2 := sum_sq_le_sq_sum_nonneg Finset.univ fun _ _ => abs_nonneg _
    exact h1.trans (pow_le_pow_left₀ hv_sum_nn hv_le 2)
  have hend_norm_le : endSobolevNormVec (EndDirection.positive.region 1) g.D.k
      (fun y => Real.exp (g.D.δ * (y 1 - 1)) • (f y - v)) ≤ N_src := by
    have h : endSobolevNormVec (A.dummyData.endData e).region g.D.k ((A.srcMap w ξ).2.2 e) ≤ N_src := by
      have h0 : 0 ≤ ∑ i : G.UnitFrame (I := I), |((A.srcMap w ξ).2.1 e) i| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    exact h
  have hdist_eq : PieceKind.bubbleEnd.region.distance = fun y : PlaneCoord => y 1 :=
    funext fun y => sub_zero (y 1)
  rw [hdist_eq] at hW_fin hr_eq
  let S_fin : Set PlaneCoord := {y | 0 ≤ y 0 ∧ y 0 < 1 ∧ 0 ≤ y 1 ∧ y 1 < 1}
  let S_tail : Set PlaneCoord := (EndDirection.positive.region 1).period
  have hunion : PieceKind.bubbleEnd.region.period = S_fin ∪ S_tail := by
    ext y
    simp only [PieceKind.region, CylinderRegion.period, EndDirection.region, S_fin, S_tail,
      mem_union, mem_setOf_eq]
    constructor
    · rintro ⟨h0, h1, h2⟩
      by_cases hy1 : y 1 < 1
      · exact Or.inl ⟨h0, h1, h2, hy1⟩
      · exact Or.inr ⟨h0, h1, not_lt.mp hy1⟩
    · rintro (⟨h0, h1, h2, _⟩ | ⟨h0, h1, h2⟩)
      · exact ⟨h0, h1, h2⟩
      · exact ⟨h0, h1, by linarith⟩
  have hdisj : Disjoint S_fin S_tail := by
    rw [Set.disjoint_left]
    intro y hy1 hy2
    have hy2' : 1 ≤ y 1 := hy2.2.2
    linarith [hy1.2.2.2, hy2']
  have hS_tail_meas : MeasurableSet S_tail := by
    have h0 : Measurable fun y : PlaneCoord => y 0 := (continuous_apply 0).measurable
    have h1 : Measurable fun y : PlaneCoord => y 1 := (continuous_apply 1).measurable
    exact (measurableSet_le measurable_const h0).inter
      ((measurableSet_lt h0 measurable_const).inter (measurableSet_le measurable_const h1))
  have hW_int : IntegrableOn
      (fun y => (∑ l ∈ Finset.range (g.D.k + 1), (pieceJets v f J y l) ^ 2) *
        Real.exp (2 * g.D.δ * y 1)) PieceKind.bubbleEnd.region.period volume := hW_fin
  have hW_fin_sub : IntegrableOn
      (fun y => (∑ l ∈ Finset.range (g.D.k + 1), (pieceJets v f J y l) ^ 2) *
        Real.exp (2 * g.D.δ * y 1)) S_fin volume :=
    hW_int.mono_set (hunion ▸ subset_union_left)
  have hW_tail_sub : IntegrableOn
      (fun y => (∑ l ∈ Finset.range (g.D.k + 1), (pieceJets v f J y l) ^ 2) *
        Real.exp (2 * g.D.δ * y 1)) S_tail volume :=
    hW_int.mono_set (hunion ▸ subset_union_right)
  have hsplit : weightedIntegral (volume.restrict PieceKind.bubbleEnd.region.period)
      g.D.k g.D.δ (fun y : PlaneCoord => y 1) (pieceJets v f J) =
      (∫ y in S_fin, (∑ l ∈ Finset.range (g.D.k + 1), (pieceJets v f J y l) ^ 2) *
        Real.exp (2 * g.D.δ * y 1)) +
      (∫ y in S_tail, (∑ l ∈ Finset.range (g.D.k + 1), (pieceJets v f J y l) ^ 2) *
        Real.exp (2 * g.D.δ * y 1)) := by
    unfold weightedIntegral
    rw [hunion, setIntegral_union hdisj hS_tail_meas hW_fin_sub hW_tail_sub]
  have hJ_fin : HasCovJet U_fin 0 g.D.k f J :=
    hasCovJet_mono PieceKind.bubbleEnd.region.isOpen_strip
      (fun y hy => hy.2.2.1) hJ
  have hJ_tail : HasCovJet (EndDirection.positive.region 1).strip 0 g.D.k f J :=
    hasCovJet_mono PieceKind.bubbleEnd.region.isOpen_strip
      (fun y hy => by
        change 0 < y 1
        have : 1 < y 1 := hy
        linarith) hJ
  obtain ⟨hsob_fin, hnorm_fin⟩ := hbd_fin ξ
  obtain ⟨hint_fin, hE_fin⟩ := weightedIntegral_le_chartSobolevNormVec_sq
    (isOpen_rect 0 1 0 1) hJ_fin hsob_fin
  have hfin_vol : volume U_fin < ⊤ :=
    (measure_mono subset_closure).trans_lt (isCompact_closure_rect 0 1 0 1).measure_lt_top
  have hS_fin_eq : volume.restrict S_fin = volume.restrict U_fin := by
    apply Measure.restrict_congr_set
    rw [Filter.EventuallyEq, ae_iff]
    have hsub : {y : PlaneCoord | ¬((y ∈ S_fin) = (y ∈ U_fin))} ⊆
        {y : PlaneCoord | y 0 = 0} ∪ {y : PlaneCoord | y 1 = 0} := by
      intro y hy
      by_contra hnot
      rw [mem_union, not_or, mem_setOf_eq, mem_setOf_eq] at hnot
      apply hy; simp only [eq_iff_iff, S_fin, U_fin, mem_setOf_eq]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        exact ⟨lt_of_le_of_ne h1 (Ne.symm hnot.1), h2, lt_of_le_of_ne h3 (Ne.symm hnot.2), h4⟩
      · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1.le, h2, h3.le, h4⟩
    exact measure_mono_null hsub (measure_union_null (volume_coord_eq_zero 0 0) (volume_coord_eq_zero 1 0))
  have hpt_fin : ∀ y ∈ U_fin,
      (∑ l ∈ Finset.range (g.D.k + 1), (pieceJets v f J y l) ^ 2) * Real.exp (2 * g.D.δ * y 1) ≤
      K_w * (2 * (∑ l ∈ Finset.range (g.D.k + 1), (pieceJets 0 f J y l) ^ 2) + 2 * frameNormSq v) := by
    intro y hy
    have hexp : Real.exp (2 * g.D.δ * y 1) ≤ K_w := Real.exp_le_exp.mpr (by nlinarith [hy.2.2.2])
    have hjets : ∑ l ∈ Finset.range (g.D.k + 1), (pieceJets v f J y l) ^ 2 ≤
        2 * (∑ l ∈ Finset.range (g.D.k + 1), (pieceJets 0 f J y l) ^ 2) + 2 * frameNormSq v := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have h0_v : (pieceJets v f J y 0) ^ 2 = frameNormSq (f y - v) := by
        simp only [pieceJets]
        exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have h0_0 : (pieceJets 0 f J y 0) ^ 2 = frameNormSq (f y) := by
        simp only [pieceJets, sub_zero]
        exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hsub_le : frameNormSq (f y - v) ≤ 2 * frameNormSq (f y) + 2 * frameNormSq v := by
        unfold frameNormSq
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun i _ => by simp only [Pi.sub_apply]; nlinarith [sq_nonneg (f y i + v i)]
      have htail : ∑ l ∈ Finset.range g.D.k, (pieceJets v f J y (l + 1)) ^ 2 =
          ∑ l ∈ Finset.range g.D.k, (pieceJets 0 f J y (l + 1)) ^ 2 :=
        Finset.sum_congr rfl fun _ _ => rfl
      have htail_nn : 0 ≤ ∑ l ∈ Finset.range g.D.k, (pieceJets 0 f J y (l + 1)) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    have hnn_j : 0 ≤ ∑ l ∈ Finset.range (g.D.k + 1), (pieceJets v f J y l) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h1 := mul_le_mul_of_nonneg_left hexp hnn_j
    have h2 := mul_le_mul_of_nonneg_left hjets (Real.exp_pos (2 * g.D.δ)).le
    linarith
  have hint_rhs : IntegrableOn
      (fun y => K_w * (2 * (∑ l ∈ Finset.range (g.D.k + 1), (pieceJets 0 f J y l) ^ 2) +
        2 * frameNormSq v)) U_fin volume :=
    ((hint_fin.const_mul 2).add (integrableOn_const.mpr (Or.inr hfin_vol))).const_mul K_w
  have hcol_le : ∫ y in S_fin, (∑ l ∈ Finset.range (g.D.k + 1), (pieceJets v f J y l) ^ 2) *
        Real.exp (2 * g.D.δ * y 1) ≤
      K_w * (2 * (2 : ℝ) ^ (g.D.k + 1) * C_fin ^ 2 + 2 * vol₁) * N_src ^ 2 := by
    rw [hS_fin_eq]
    have hW_U : IntegrableOn
        (fun y => (∑ l ∈ Finset.range (g.D.k + 1), (pieceJets v f J y l) ^ 2) *
          Real.exp (2 * g.D.δ * y 1)) U_fin volume := by
      unfold IntegrableOn
      rw [← hS_fin_eq]
      exact hW_fin_sub
    have h1 := integral_mono_ae hW_U hint_rhs
      ((ae_restrict_mem (isOpen_rect 0 1 0 1).measurableSet).mono hpt_fin)
    have h2 : ∫ y in U_fin, K_w * (2 * (∑ l ∈ Finset.range (g.D.k + 1), (pieceJets 0 f J y l) ^ 2) +
          2 * frameNormSq v) =
        K_w * (2 * (∫ y in U_fin, ∑ l ∈ Finset.range (g.D.k + 1), (pieceJets 0 f J y l) ^ 2) +
          2 * vol₁ * frameNormSq v) := by
      rw [integral_mul_left, integral_add (hint_fin.const_mul 2)
        (integrableOn_const.mpr (Or.inr hfin_vol)), integral_mul_left, setIntegral_const,
        smul_eq_mul]
      dsimp [vol₁]; ring
    have hE_src : ∫ y in U_fin, ∑ l ∈ Finset.range (g.D.k + 1), (pieceJets 0 f J y l) ^ 2 ≤
        (2 : ℝ) ^ (g.D.k + 1) * C_fin ^ 2 * N_src ^ 2 := by
      have hsq := pow_le_pow_left₀ (cnorm_nonneg _ _ _) (hnorm_fin.trans (mul_le_mul_of_nonneg_left hNp_le hC_fin)) 2
      rw [mul_pow] at hsq
      calc ∫ y in U_fin, ∑ l ∈ Finset.range (g.D.k + 1), (pieceJets 0 f J y l) ^ 2
          ≤ (2 : ℝ) ^ (g.D.k + 1) * (chartSobolevNormVec U_fin g.D.k 2 f) ^ 2 := hE_fin
        _ ≤ (2 : ℝ) ^ (g.D.k + 1) * (C_fin ^ 2 * N_src ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = (2 : ℝ) ^ (g.D.k + 1) * C_fin ^ 2 * N_src ^ 2 := by ring
    have hK_w0 : 0 ≤ K_w := (Real.exp_pos _).le
    have hvol0 : 0 ≤ vol₁ := ENNReal.toReal_nonneg
    calc ∫ y in U_fin, (∑ l ∈ Finset.range (g.D.k + 1), (pieceJets v f J y l) ^ 2) *
            Real.exp (2 * g.D.δ * y 1)
        ≤ K_w * (2 * (∫ y in U_fin, ∑ l ∈ Finset.range (g.D.k + 1), (pieceJets 0 f J y l) ^ 2) +
            2 * vol₁ * frameNormSq v) := h2 ▸ h1
      _ ≤ K_w * (2 * ((2 : ℝ) ^ (g.D.k + 1) * C_fin ^ 2 * N_src ^ 2) + 2 * vol₁ * N_src ^ 2) :=
          mul_le_mul_of_nonneg_left (by nlinarith) hK_w0
      _ = K_w * (2 * (2 : ℝ) ^ (g.D.k + 1) * C_fin ^ 2 + 2 * vol₁) * N_src ^ 2 := by ring
  have htail_le : ∫ y in S_tail, (∑ l ∈ Finset.range (g.D.k + 1), (pieceJets v f J y l) ^ 2) *
        Real.exp (2 * g.D.δ * y 1) ≤ C_tail * N_src ^ 2 := by
    have h1 := hbd_tail v f J hJ_tail hW_tail_sub
    have hsq := pow_le_pow_left₀ hend_nn hend_norm_le 2
    exact h1.trans (mul_le_mul_of_nonneg_left hsq hC_tail)
  rw [hr_eq, hsplit]
  dsimp [C_tot]
  linarith

theorem end_piece_bound {I : Context} {g : G I} (w : W g) (hg : g.Good)
    {p : g.D.P} (hp : p ∈ g.D.Ω) (hsp : w.SpacesAt p) (j : Fin g.D.N) (hj : p.1 j = 0) :
    let A := modelWeightedAtlasData hg hp
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ξ : ↥(FrozenSubspace w p)) (r : ℝ),
      CylSq true g.D.k g.D.δ (p.1 j) (g.neckField p (w.fld p ξ.1) j)
        (g.nodeFrame j (w.fld p ξ.1 (g.c.pair p j 0))) r →
      r ≤ C * (srcNorm A.dummyData g.D.k (A.srcMap w ξ)) ^ 2 := by
  intro A
  obtain ⟨Ct, hCt, hbt⟩ := end_side_bound w hg hp hsp j hj true
  obtain ⟨Cf, hCf, hbf⟩ := end_side_bound w hg hp hsp j hj false
  refine ⟨Ct + Cf, add_nonneg hCt hCf, fun ξ r hCyl => ?_⟩
  rw [CylSq, if_pos hj] at hCyl
  rcases hCyl with ⟨x, y, hx, hy, rfl⟩
  have h1 := hbt ξ x hx.2.2.2
  have h2 := hbf ξ y hy.2.2.2
  linarith

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.SrcNorm.Lower
