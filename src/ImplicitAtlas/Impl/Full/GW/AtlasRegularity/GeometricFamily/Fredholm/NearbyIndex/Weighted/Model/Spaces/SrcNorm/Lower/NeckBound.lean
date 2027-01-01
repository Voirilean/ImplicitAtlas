import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.SrcNorm.Lower.Transport

/-!
# Neck Piece Norm Bound (`p.1 j ≠ 0`)

Bounds the `CylSq` contribution of every smoothed node neck (`p.1 j ≠ 0`) — both the
circle-average constant mode at `s = 3S` and the weighted integral over `[0, 6S]` — by
`C * (puncturedSobolevNorm ... ) ^ 2`.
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
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel
open MeasureTheory Set Topology Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.SrcNorm.Lower

set_option maxHeartbeats 2400000
set_option maxRecDepth 3000

lemma neck_valid_core_and_tube {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (j : Fin g.D.N) (hj : p.1 j ≠ 0) {y : PlaneCoord} (hy0 : 0 ≤ y 1)
    (hy1 : y 1 ≤ 6 * length (p.1 j)) :
    g.c.cyl p j true y ∈ (modelWeightedAtlasData hg hp).dummyData.coreSurf ∧
    (g.u p (g.c.endPt p j true y), g.node j) ∈ g.tube.target := by
  have hnode := hg.2.2.1.2 p hp
  have htube := hg.2.2.2.1
  have hpre := hg.2.2.2.2.1.2.2 p hp
  have hwide : y ∈ wide (p.1 j) := ⟨by linarith, Or.inr (by linarith)⟩
  have hvalid : valid (p.1 j) (y 1) := ⟨hy0, Or.inr hy1⟩
  have hpair_eq : g.c.endPt p j true y = g.c.pair p j (box (p.1 j) true y) :=
    (((hnode.2.2 j).2.2.2 true).2 y hwide).1
  have hcore : g.c.cyl p j true y ∈ (modelWeightedAtlasData hg hp).dummyData.coreSurf := by
    rintro ⟨_, ⟨e, rfl⟩, w, hw_exc, heq⟩
    have hne : j ≠ e.1.1 := fun h => hj (h ▸ e.2)
    have hbox_ann : box (p.1 j) true y ∈ ann (p.1 j) 2 := by
      have hdisc_norm : ‖disc y‖ = Real.exp (-y 1) := by
        change ‖planeToC (endToDisc y)‖ = Real.exp (-y 1)
        rw [norm_planeToC, norm_endToDisc]
      have hdisc_ne : disc y ≠ 0 := by
        intro h0; have := hdisc_norm; rw [h0, norm_zero] at this; linarith [Real.exp_pos (-y 1)]
      have hlen : 6 * length (p.1 j) = -Real.log ‖p.1 j‖ := by unfold length; ring
      have hpj_pos : 0 < ‖p.1 j‖ := norm_pos_iff.mpr hj
      have h1 : ‖disc y‖ < 2 := by
        rw [hdisc_norm]
        exact lt_of_le_of_lt (Real.exp_le_one_iff.mpr (by linarith)) (by norm_num)
      have h2 : ‖p.1 j / disc y‖ < 2 := by
        rw [norm_div, hdisc_norm, div_eq_mul_inv, ← Real.exp_neg, neg_neg]
        have hle : ‖p.1 j‖ * Real.exp (y 1) ≤ 1 := by
          rw [← Real.exp_log hpj_pos, ← Real.exp_add]
          exact Real.exp_le_one_iff.mpr (by linarith)
        linarith
      exact ⟨mul_div_cancel₀ _ hdisc_ne, h1, h2⟩
    have hw_norm : ‖w‖ ≤ Real.exp (-2) := by
      change w ∈ Metric.closedBall (0 : PlaneCoord) (Real.exp (-2)) at hw_exc
      simpa [Metric.mem_closedBall, dist_zero_right] using hw_exc
    have hw_disk : w ∈ disk 1 := by
      simp only [disk, Metric.mem_ball, dist_zero_right]
      exact lt_of_le_of_lt hw_norm (Real.exp_lt_one_iff.mpr (by norm_num))
    have hν_eq : g.c.pair p j (box (p.1 j) true y) =
        g.c.pair p e.1.1 (if e.1.2 then (planeToC w, 0) else (0, planeToC w)) := by
      rw [← hpair_eq]
      have h1 := congrArg (g.D.norm p).ν heq
      change (g.D.norm p).ν (nodeDiscMap hg hp e w) = (g.D.norm p).ν (g.c.cyl p j true y) at h1
      rw [nodeDiscMap_nu hg hp e hw_disk] at h1
      exact h1.symm
    have he_ann : (if e.1.2 then (planeToC w, (0 : ℂ)) else (0, planeToC w)) ∈ ann (p.1 e.1.1) 2 := by
      have hw2 : Complex.abs (planeToC w) < 2 := by
        rw [← Complex.norm_eq_abs, norm_planeToC]
        exact lt_of_le_of_lt hw_norm (lt_trans (Real.exp_lt_one_iff.mpr (by norm_num)) (by norm_num))
      cases hb : e.1.2 <;> simp [hb, ann, e.2, hw2]
    exact Set.disjoint_left.mp (hnode.2.1 j e.1.1 hne)
      ⟨box (p.1 j) true y, hbox_ann, rfl⟩ ⟨_, he_ann, hν_eq.symm⟩
  have hpre_j := (hpre.2.2.2 j).2 true y hvalid
  have htgt_rev : (g.node j, g.u p (g.c.endPt p j true y)) ∈ g.tube.target := by
    rw [hpre_j.1]
    exact (htube.2.2.2.2.2.2.1 _ hpre_j.2.1).1
  exact ⟨hcore, (htube.2.2.2.2.2.2.2 _ _ htgt_rev).1⟩

theorem neck_piece_bound {I : Context} {g : G I} (w : W g) (hg : g.Good)
    {p : g.D.P} (hp : p ∈ g.D.Ω) (hsp : w.SpacesAt p) (j : Fin g.D.N) (hj : p.1 j ≠ 0) :
    let A := modelWeightedAtlasData hg hp
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ξ : ↥(FrozenSubspace w p)) (r : ℝ),
      CylSq true g.D.k g.D.δ (p.1 j) (g.neckField p (w.fld p ξ.1) j)
        (g.nodeFrame j (w.fld p ξ.1 (g.c.pair p j 0))) r →
      r ≤ C * (A.dummyData.puncturedSobolevNorm g.D.k 2 (A.srcMap w ξ).1) ^ 2 := by
  intro A
  set S : ℝ := length (p.1 j)
  have hS_gt : 4 < S := ((hg.2.2.1.2 p hp).2.2 j).1 hj
  have hδ0 : 0 < g.D.δ := hg.1.2.2.2.2.2.2.2.2.2.1
  have hk6 : 6 ≤ g.D.k := hg.1.2.2.2.2.2.2.2.2.1
  let U₀ : Set PlaneCoord := {y | 0 < y 0 ∧ y 0 < 1 ∧ 0 < y 1 ∧ y 1 < 6 * S}
  let U_mid : Set PlaneCoord := {y | -1 / 4 < y 0 ∧ y 0 < 5 / 4 ∧ S < y 1 ∧ y 1 < 5 * S}
  let V_mid : Set PlaneCoord := {y | -1 / 8 < y 0 ∧ y 0 < 9 / 8 ∧ 2 * S < y 1 ∧ y 1 < 4 * S}
  obtain ⟨C₀, hC₀, hbd₀⟩ := neckField_chartSobolev_bound w hg hp hsp j true
    (isOpen_rect 0 1 0 (6 * S)) (isCompact_closure_rect 0 1 0 (6 * S))
    (fun y hy => by
      have h := closure_rect_subset 0 1 0 (6 * S) hy
      exact ⟨by linarith [h.2.2.1], Or.inr (by linarith [h.2.2.2])⟩)
    (fun y hy => (neck_valid_core_and_tube hg hp j hj (closure_rect_subset _ _ _ _ hy).2.2.1
      (closure_rect_subset _ _ _ _ hy).2.2.2).1)
    (fun y hy => (neck_valid_core_and_tube hg hp j hj (closure_rect_subset _ _ _ _ hy).2.2.1
      (closure_rect_subset _ _ _ _ hy).2.2.2).2)
  obtain ⟨C₁, hC₁, hbd₁⟩ := neckField_chartSobolev_bound w hg hp hsp j true
    (isOpen_rect (-1 / 4) (5 / 4) S (5 * S)) (isCompact_closure_rect (-1 / 4) (5 / 4) S (5 * S))
    (fun y hy => by
      have h := closure_rect_subset (-1 / 4) (5 / 4) S (5 * S) hy
      exact ⟨by linarith [h.2.2.1], Or.inr (by linarith [h.2.2.2])⟩)
    (fun y hy => (neck_valid_core_and_tube hg hp j hj
      (by linarith [(closure_rect_subset _ _ _ _ hy).2.2.1])
      (by linarith [(closure_rect_subset _ _ _ _ hy).2.2.2])).1)
    (fun y hy => (neck_valid_core_and_tube hg hp j hj
      (by linarith [(closure_rect_subset _ _ _ _ hy).2.2.1])
      (by linarith [(closure_rect_subset _ _ _ _ hy).2.2.2])).2)
  have hrc_mid : IsChartRelCompact V_mid U_mid :=
    ⟨isCompact_closure_rect _ _ _ _, fun y hy => by
      have h := closure_rect_subset (-1 / 8) (9 / 8) (2 * S) (4 * S) hy
      exact ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2.1], by linarith [h.2.2.2]⟩⟩
  obtain ⟨C_sob, hC_sob, hsob_pt⟩ := local_sobolev_vec_bound (ι := G.UnitFrame (I := I))
    U_mid V_mid (isOpen_rect _ _ _ _) (isOpen_rect _ _ _ _) hrc_mid g.D.k (by omega)
  let Ndim : ℝ := (Fintype.card (G.UnitFrame (I := I)) : ℝ)
  let K_c : ℝ := Ndim * C_sob ^ 2 * (2 : ℝ) ^ (g.D.k + 1) * C₁ ^ 2
  let vol₀ : ℝ := (volume U₀).toReal
  let K_w : ℝ := Real.exp (6 * g.D.δ * S)
  let C_tot : ℝ := K_c + K_w * (2 * (2 : ℝ) ^ (g.D.k + 1) * C₀ ^ 2 + 2 * vol₀ * K_c)
  refine ⟨C_tot, by positivity, fun ξ r hCyl => ?_⟩
  rw [CylSq, if_neg hj] at hCyl
  rcases hCyl with ⟨c, hcont, _, hconst, J, hJ, hW_fin, hr⟩
  set f := g.neckField p (w.fld p ξ.1) j true
  set Np := A.dummyData.puncturedSobolevNorm g.D.k 2 (A.srcMap w ξ).1
  have hNp0 : 0 ≤ Np := Finset.sum_nonneg fun _ _ => cnorm_nonneg _ _ _
  have hJ₀ : HasCovJet U₀ 0 g.D.k f J :=
    hasCovJet_mono (fun y (hy : y ∈ U₀) => show y ∈ (PieceKind.bubbleNeck S).region.strip from
      ⟨hy.2.2.1, hy.2.2.2⟩) (isOpen_rect _ _ _ _).measurableSet hJ
  have hJ_mid : HasCovJet U_mid 0 g.D.k f J :=
    hasCovJet_mono (fun y (hy : y ∈ U_mid) => show y ∈ (PieceKind.bubbleNeck S).region.strip from
      ⟨by linarith [hy.2.2.1], by linarith [hy.2.2.2]⟩)
      (isOpen_rect _ _ _ _).measurableSet hJ
  obtain ⟨hsob₀, hnorm₀⟩ := hbd₀ ξ
  obtain ⟨hsob₁, hnorm₁⟩ := hbd₁ ξ
  obtain ⟨hint₀, hE₀⟩ := weightedIntegral_le_chartSobolevNormVec_sq (isOpen_rect _ _ _ _) hJ₀ hsob₀
  obtain ⟨hint₁, hE₁⟩ := weightedIntegral_le_chartSobolevNormVec_sq (isOpen_rect _ _ _ _) hJ_mid hsob₁
  have hcont_mid : ContinuousOn f U_mid :=
    hcont.mono fun y hy => ⟨by linarith [hy.2.2.1], Or.inr (by linarith [hy.2.2.2])⟩
  have hpt_bd := (hsob_pt f J hcont_mid hJ_mid hint₁).2
  have hc_norm : ‖c‖ ≤ C_sob * Real.sqrt ((2 : ℝ) ^ (g.D.k + 1)) * C₁ * Np := by
    have hc_eq : c = ∫ t in Set.Ioc (0 : ℝ) 1, f !₂[t, 3 * S] := hconst.2.2
    rw [hc_eq]
    have hpt_t : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        ‖f !₂[t, 3 * S]‖ ≤ C_sob * Real.sqrt ((2 : ℝ) ^ (g.D.k + 1)) * C₁ * Np := by
      intro t ht
      have hmem : (!₂[t, 3 * S] : PlaneCoord) ∈ closure V_mid :=
        subset_closure ⟨by simp; linarith [ht.1], by simp; linarith [ht.2],
          by simp; linarith, by simp; linarith⟩
      have h0 := hpt_bd !₂[t, 3 * S] hmem 0 (by omega)
      rw [norm_iteratedFDeriv_zero] at h0
      calc ‖f !₂[t, 3 * S]‖
          ≤ C_sob * Real.sqrt (∫ y in U_mid, ∑ l ∈ Finset.range (g.D.k + 1), (pieceJets 0 f J y l) ^ 2) := h0
        _ ≤ C_sob * Real.sqrt ((2 : ℝ) ^ (g.D.k + 1) * (chartSobolevNormVec U_mid g.D.k 2 f) ^ 2) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hE₁) hC_sob.le
        _ = C_sob * Real.sqrt ((2 : ℝ) ^ (g.D.k + 1)) * chartSobolevNormVec U_mid g.D.k 2 f := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (cnorm_nonneg _ _ _), mul_assoc]
        _ ≤ C_sob * Real.sqrt ((2 : ℝ) ^ (g.D.k + 1)) * (C₁ * Np) :=
            mul_le_mul_of_nonneg_left hnorm₁ (by positivity)
        _ = C_sob * Real.sqrt ((2 : ℝ) ^ (g.D.k + 1)) * C₁ * Np := by ring
    have hnorm_le := norm_integral_le_of_norm_le_const (μ := volume.restrict (Set.Ioc (0 : ℝ) 1))
      (C := C_sob * Real.sqrt ((2 : ℝ) ^ (g.D.k + 1)) * C₁ * Np)
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => hpt_t t ht)
    rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal zero_le_one, mul_one] at hnorm_le
    exact hnorm_le
  have hc_sq : frameNormSq c ≤ K_c * Np ^ 2 := by
    have hsum : frameNormSq c ≤ Ndim * ‖c‖ ^ 2 := by
      calc frameNormSq c = ∑ i, (c i) ^ 2 := rfl
        _ ≤ ∑ _i : G.UnitFrame (I := I), ‖c‖ ^ 2 := Finset.sum_le_sum fun i _ => by
            rw [← sq_abs (c i)]
            exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm c i) 2
        _ = Ndim * ‖c‖ ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hpow : ‖c‖ ^ 2 ≤ (C_sob ^ 2 * (2 : ℝ) ^ (g.D.k + 1) * C₁ ^ 2) * Np ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg c) hc_norm 2
      have h2 : (C_sob * Real.sqrt ((2 : ℝ) ^ (g.D.k + 1)) * C₁ * Np) ^ 2 =
          (C_sob ^ 2 * (2 : ℝ) ^ (g.D.k + 1) * C₁ ^ 2) * Np ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      linarith
    calc frameNormSq c ≤ Ndim * ‖c‖ ^ 2 := hsum
      _ ≤ Ndim * ((C_sob ^ 2 * (2 : ℝ) ^ (g.D.k + 1) * C₁ ^ 2) * Np ^ 2) :=
          mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
      _ = K_c * Np ^ 2 := by dsimp [K_c]; ring
  have hfin_vol : volume U₀ < ⊤ :=
    (measure_mono subset_closure).trans_lt (isCompact_closure_rect 0 1 0 (6 * S)).measure_lt_top
  have hpt_w : ∀ y ∈ U₀,
      (∑ l ∈ Finset.range (g.D.k + 1), (pieceJets c f J y l) ^ 2) *
        Real.exp (2 * g.D.δ * (PieceKind.bubbleNeck S).region.distance y) ≤
      K_w * (2 * (∑ l ∈ Finset.range (g.D.k + 1), (pieceJets 0 f J y l) ^ 2) + 2 * frameNormSq c) := by
    intro y hy
    have hdist : (PieceKind.bubbleNeck S).region.distance y ≤ 3 * S := by
      change min (y 1 - 0) (6 * S - y 1) ≤ 3 * S
      by_cases hle : y 1 ≤ 3 * S
      · exact (min_le_left _ _).trans (by linarith)
      · exact (min_le_right _ _).trans (by linarith)
    have hexp : Real.exp (2 * g.D.δ * (PieceKind.bubbleNeck S).region.distance y) ≤ K_w :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hjets : ∑ l ∈ Finset.range (g.D.k + 1), (pieceJets c f J y l) ^ 2 ≤
        2 * (∑ l ∈ Finset.range (g.D.k + 1), (pieceJets 0 f J y l) ^ 2) + 2 * frameNormSq c := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have h0_c : (pieceJets c f J y 0) ^ 2 = frameNormSq (f y - c) := by
        simp only [pieceJets]
        exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have h0_0 : (pieceJets 0 f J y 0) ^ 2 = frameNormSq (f y) := by
        simp only [pieceJets, sub_zero]
        exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hsub_le : frameNormSq (f y - c) ≤ 2 * frameNormSq (f y) + 2 * frameNormSq c := by
        unfold frameNormSq
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun i _ => by simp only [Pi.sub_apply]; nlinarith [sq_nonneg (f y i + c i)]
      have htail : ∑ l ∈ Finset.range g.D.k, (pieceJets c f J y (l + 1)) ^ 2 =
          ∑ l ∈ Finset.range g.D.k, (pieceJets 0 f J y (l + 1)) ^ 2 :=
        Finset.sum_congr rfl fun _ _ => rfl
      have htail_nn : 0 ≤ ∑ l ∈ Finset.range g.D.k, (pieceJets 0 f J y (l + 1)) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    have hnn_j : 0 ≤ ∑ l ∈ Finset.range (g.D.k + 1), (pieceJets c f J y l) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h1 := mul_le_mul_of_nonneg_left hexp hnn_j
    have h2 := mul_le_mul_of_nonneg_left hjets (Real.exp_pos (6 * g.D.δ * S)).le
    linarith
  have hU₀_eq : volume.restrict (PieceKind.bubbleNeck S).region.period = volume.restrict U₀ :=
    restrict_period_rect_eq (6 * S)
  have hint_rhs : IntegrableOn
      (fun y => K_w * (2 * (∑ l ∈ Finset.range (g.D.k + 1), (pieceJets 0 f J y l) ^ 2) +
        2 * frameNormSq c)) U₀ volume := by
    refine ((hint₀.const_mul 2).add (integrableOn_const.mpr (Or.inr hfin_vol))).const_mul K_w
  have hint_le : weightedIntegral (volume.restrict (PieceKind.bubbleNeck S).region.period)
      g.D.k g.D.δ (PieceKind.bubbleNeck S).region.distance (pieceJets c f J) ≤
      K_w * (2 * (2 : ℝ) ^ (g.D.k + 1) * C₀ ^ 2 + 2 * vol₀ * K_c) * Np ^ 2 := by
    unfold weightedIntegral
    rw [hU₀_eq]
    rw [hU₀_eq] at hW_fin
    have h1 : ∫ y in U₀, (∑ l ∈ Finset.range (g.D.k + 1), (pieceJets c f J y l) ^ 2) *
          Real.exp (2 * g.D.δ * (PieceKind.bubbleNeck S).region.distance y) ≤
        ∫ y in U₀, K_w * (2 * (∑ l ∈ Finset.range (g.D.k + 1), (pieceJets 0 f J y l) ^ 2) +
          2 * frameNormSq c) :=
      integral_mono_ae hW_fin hint_rhs ((ae_restrict_mem (isOpen_rect _ _ _ _).measurableSet).mono hpt_w)
    have h2 : ∫ y in U₀, K_w * (2 * (∑ l ∈ Finset.range (g.D.k + 1), (pieceJets 0 f J y l) ^ 2) +
          2 * frameNormSq c) =
        K_w * (2 * (∫ y in U₀, ∑ l ∈ Finset.range (g.D.k + 1), (pieceJets 0 f J y l) ^ 2) +
          2 * vol₀ * frameNormSq c) := by
      rw [integral_mul_left, integral_add (hint₀.const_mul 2)
        (integrableOn_const.mpr (Or.inr hfin_vol)), integral_mul_left, setIntegral_const,
        smul_eq_mul]
      dsimp [vol₀]; ring
    have hE₀_np : ∫ y in U₀, ∑ l ∈ Finset.range (g.D.k + 1), (pieceJets 0 f J y l) ^ 2 ≤
        (2 : ℝ) ^ (g.D.k + 1) * C₀ ^ 2 * Np ^ 2 := by
      have hsq := pow_le_pow_left₀ (cnorm_nonneg _ _ _) hnorm₀ 2
      rw [mul_pow] at hsq
      calc ∫ y in U₀, ∑ l ∈ Finset.range (g.D.k + 1), (pieceJets 0 f J y l) ^ 2
          ≤ (2 : ℝ) ^ (g.D.k + 1) * (chartSobolevNormVec U₀ g.D.k 2 f) ^ 2 := hE₀
        _ ≤ (2 : ℝ) ^ (g.D.k + 1) * (C₀ ^ 2 * Np ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = (2 : ℝ) ^ (g.D.k + 1) * C₀ ^ 2 * Np ^ 2 := by ring
    have hK_w0 : 0 ≤ K_w := (Real.exp_pos _).le
    have hvol0 : 0 ≤ vol₀ := ENNReal.toReal_nonneg
    calc ∫ y in U₀, (∑ l ∈ Finset.range (g.D.k + 1), (pieceJets c f J y l) ^ 2) *
            Real.exp (2 * g.D.δ * (PieceKind.bubbleNeck S).region.distance y)
        ≤ K_w * (2 * (∫ y in U₀, ∑ l ∈ Finset.range (g.D.k + 1), (pieceJets 0 f J y l) ^ 2) +
            2 * vol₀ * frameNormSq c) := h2 ▸ h1
      _ ≤ K_w * (2 * ((2 : ℝ) ^ (g.D.k + 1) * C₀ ^ 2 * Np ^ 2) +
            2 * vol₀ * (K_c * Np ^ 2)) :=
          mul_le_mul_of_nonneg_left (by nlinarith) hK_w0
      _ = K_w * (2 * (2 : ℝ) ^ (g.D.k + 1) * C₀ ^ 2 + 2 * vol₀ * K_c) * Np ^ 2 := by ring
  rw [hr]
  dsimp [C_tot]
  linarith

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.SrcNorm.Lower
