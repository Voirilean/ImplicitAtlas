import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvContract
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvDefect

/-!
# Left-Piece Contraction Estimate (`StabHom.RightInvContractS1`)

Establishes `s1_err_bound`, bounding `‖ts.S₁ (D_L (Q_L y) - y)‖` in terms of the tail norms of
`ξ₁` and `ξ₂`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvContract

open Filter Topology Set MeasureTheory Metric
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
  (component componentSpace targetSpace targetSpace_sub mem_targetCarrier_iff
   sourceSpace sourceSpace_sub four_le_pred_order)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
  (contDiff_floerCut floerCut_zero_of_le_one floerCut_one_of_two_le
   chartWeakDerivWord_comp_add_right isChartSobolev_comp_add_right)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtTail
  (Ex Dlog coord_dist)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtPatch
  (sob_add enorm_add enorm_mono enorm_res enorm_real)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail
  (sob_shift enorm_shift two_exp2)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvBase
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvSplit
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvTarget
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvTube
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvTargetOps
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvTargetBound
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvBallCover
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvDefect
open scoped Manifold ContDiff ENNReal

set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 40000

section S1Bound

variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}

lemma s1_err_bound
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {A : FloerTube q} {C₁ : FloerCompactStabilization m₁} {C₂ : FloerCompactStabilization m₂}
    {L : ℝ} {d : FloerGluingDiagram m₁ m₂} (hd : d.IsPregluing A L)
    {L₃ : Aux (C₁.n + C₂.n) →ₗ[ℝ] d.glued.Y}
    {Q_L : d.glued.Y →L[ℝ] Aux (C₁.n + C₂.n) × d.glued.W}
    {ts : TargetSplitData d A L}
    {R₁ : m₁.Y →L[ℝ] Aux C₁.n × m₁.W} {R₂ : m₂.Y →L[ℝ] Aux C₂.n × m₂.W}
    {C_m1 : FloerConnectionData m₁.stage.includeData.1.raw}
    {C_m2 : FloerConnectionData m₂.stage.includeData.1.raw}
    {C_gl : FloerConnectionData d.glued.stage.includeData.1.raw}
    {y : d.glued.Y} (dd : DefectDecomp d A L L₃ Q_L ts R₁ R₂ C_m1 C_m2 C_gl y)
    (hδ : 0 < δ) (hL10 : 10 ≤ L)
    (htube3 : ∀ z : PlaneCoord, |z 1| ≤ 3 →
      m₁.stage.map.u ((z 0 : FloerTime), z 1 - L) ∈ A.image (z 0 : FloerTime) ∧
      m₂.stage.map.u ((z 0 : FloerTime), z 1 + L) ∈ A.image (z 0 : FloerTime) ∧
      d.glued.stage.map.u ((z 0 : FloerTime), z 1) ∈ A.image (z 0 : FloerTime))
    (c₁ : FloerNormChoice m₁.stage.includeData.1.raw) (hc₁_tube : c₁.tube false = A)
    (c₂ : FloerNormChoice m₂.stage.includeData.1.raw)
    (K_t1 : ℝ) (hKt1_pos : 0 < K_t1)
    (hKt1 : ∀ (y₁ : m₁.Y) (η : FloerForms m₁.stage.includeData.1.raw),
      m₁.tgt.rel y₁ η → ‖y₁‖ ≤ K_t1 * c₁.alongNorm (k - 1) δ (fun z => η z (planeDir 1)))
    (B₁ : ℝ) (hB₁ : ∀ (j : Fin c₁.m) (z : PlaneCoord), z ∈ (c₁.patch j).region → |z 1| ≤ B₁)
    (hL_B1 : 2 * B₁ + 10 ≤ L) (hL_c1 : 2 * c₁.cut + 10 ≤ L) (hL_c2 : 2 * c₂.cut + 10 ≤ L)
    (M_st M_st2 M_dcut : ℝ) (hMst_nn : 0 ≤ M_st)
    (hMst : ∀ j ≤ k - 1, ∀ s, |iteratedDeriv j floerStep s| ≤ M_st)
    (hcd_dcut : ContDiff ℝ ∞ (fun s => (1 / 2 : ℝ) * deriv floerCut s))
    (hMdcut_nn : 0 ≤ M_dcut)
    (hMdcut : ∀ j ≤ k - 1, ∀ s, |iteratedDeriv j (fun t => (1 / 2 : ℝ) * deriv floerCut t) s| ≤ M_dcut)
    (C_cut_mult C_m : ℝ) (hCcut_nn : 0 ≤ C_cut_mult) (hCm_pos : 0 < C_m)
    (hCm_def : C_m = (((k - 1 : ℕ) + 1 : ℝ) * (2 : ℝ) ^ (k - 1) * max M_st M_st2) *
      max C_cut_mult (((k - 1 : ℕ) + 1 : ℝ) * (2 : ℝ) ^ (k - 1) * M_dcut) + 1)
    (r_fn : ℝ → ℝ) (hr_Icc : ∀ τ ∈ Icc (0 : ℝ) 1, 0 < r_fn τ ∧ r_fn τ ≤ 1 / 4)
    (ac : AxialCoverData r_fn) (ε : ℝ) (hε_pos : 0 < ε)
    (hg₁_tail : IsFloerTail k δ c₁.cut (m₁.stage.includeData.1.raw.tubeExpr false A dd.ξ₁))
    (hg₂_tail : IsFloerTail k δ c₂.cut (m₂.stage.includeData.1.raw.tubeExpr true A dd.ξ₂))
    (hdiffL_ball : ∀ τ ∈ ac.S_τ, ∀ s₀ : ℝ, |s₀| ≤ L / 2 - 1 →
      (∀ i, IsChartSobolev (ball !₂[τ, s₀] (r_fn τ / 4)) k 2
        (fun z => m₁.stage.includeData.1.raw.tubeExpr false A dd.ξ₁ !₂[z 0, L - z 1] i)) →
      (∑ j : Fin A.n, chartSobolevENorm (ball !₂[τ, s₀] (r_fn τ / 8)) (k - 1) 2 (fun z =>
        (Dlog A (z 0) (d.glued.stage.includeData.1.raw.liftMap z) (dd.η_opL z (planeDir 1)) -
         Dlog A (z 0) ((shiftInput m₁.stage.includeData.1.raw (-L)).liftMap z) (dd.η₁_cut z (planeDir 1))) j)) ≤
      ENNReal.ofReal ε * ENNReal.ofReal C_cut_mult *
        ∑ i : Fin A.n, chartSobolevENorm (ball !₂[τ, s₀] (r_fn τ / 4)) k 2
          (fun z => m₁.stage.includeData.1.raw.tubeExpr false A dd.ξ₁ !₂[z 0, L - z 1] i))
    (hdiffR_ball : ∀ τ ∈ ac.S_τ, ∀ s₀ : ℝ, |s₀| ≤ L / 2 - 1 →
      (∀ i, IsChartSobolev (ball !₂[τ, s₀] (r_fn τ / 4)) k 2
        (fun z => m₂.stage.includeData.1.raw.tubeExpr true A dd.ξ₂ !₂[z 0, z 1 + L] i)) →
      (∑ j : Fin A.n, chartSobolevENorm (ball !₂[τ, s₀] (r_fn τ / 8)) (k - 1) 2 (fun z =>
        (Dlog A (z 0) (d.glued.stage.includeData.1.raw.liftMap z) (dd.η_opR z (planeDir 1)) -
         Dlog A (z 0) ((shiftInput m₂.stage.includeData.1.raw L).liftMap z) (dd.η₂_cut z (planeDir 1))) j)) ≤
      ENNReal.ofReal ε * ENNReal.ofReal C_cut_mult *
        ∑ i : Fin A.n, chartSobolevENorm (ball !₂[τ, s₀] (r_fn τ / 4)) k 2
          (fun z => m₂.stage.includeData.1.raw.tubeExpr true A dd.ξ₂ !₂[z 0, z 1 + L] i)) :
    let K_bdry : ℕ := Nat.ceil (2 / ac.h_step) + 2
    let C_univ : ℝ :=
      C_m * Real.sqrt (3 * (ac.S_τ.card : ℝ) *
        (Real.exp (8 * δ) * (A.n : ℝ) * (ac.K_ov : ℝ) * 3 +
         (K_bdry : ℝ) * Real.exp (16 * δ) * ((A.n : ℝ) ^ 2 * 3)))
    ‖ts.S₁ (stabilizedValue d.glued.op L₃ (Q_L y) - y)‖ ≤
      K_t1 * C_univ *
        (ε * floerTailNorm k δ c₁.cut (m₁.stage.includeData.1.raw.tubeExpr false A dd.ξ₁) +
          (ε + Real.exp (-(δ * L))) *
            floerTailNorm k δ c₂.cut (m₂.stage.includeData.1.raw.tubeExpr true A dd.ξ₂)) := by
  intro K_bdry C_univ
  let err : d.glued.Y := stabilizedValue d.glued.op L₃ (Q_L y) - y
  let g₁ : PlaneCoord → Fin A.n → ℝ := m₁.stage.includeData.1.raw.tubeExpr false A dd.ξ₁
  let g₂ : PlaneCoord → Fin A.n → ℝ := m₂.stage.includeData.1.raw.tubeExpr true A dd.ξ₂
  let C_st_mult : ℝ := ((k - 1 : ℕ) + 1 : ℝ) * (2 : ℝ) ^ (k - 1) * max M_st M_st2
  let C_dcut_mult : ℝ := ((k - 1 : ℕ) + 1 : ℝ) * (2 : ℝ) ^ (k - 1) * M_dcut
  have hrel1 := ts.S₁_rel err dd.η_err dd.rel_err
  have hle1 := hKt1 (ts.S₁ err) (split₁Rep d A L dd.η_err) hrel1
  let sv₁ : FloerAlong m₁.stage.includeData.1.raw :=
    fun z => split₁Rep d A L dd.η_err z (planeDir 1)
  let f₁ : PlaneCoord → Fin A.n → ℝ := m₁.stage.includeData.1.raw.tubeExpr false A sv₁
  have hsv₁_eq : ∀ z, sv₁ z = split₁Dir1 d A L dd.η_err z := fun z => by
    simp [sv₁, split₁Rep, mkAntiLinear_apply, planeDir]
  have hsv₁_mem : sv₁ ∈ (componentSpace c₁).sub := by
    have hm := m₁.tgt.isRealization.rep_mem _ _ hrel1
    change split₁Rep d A L dd.η_err ∈ (targetSpace m₁.tgt.choice).sub at hm
    rw [targetSpace_sub (x := m₁.stage.includeData.1) m₁.tgt.choice c₁] at hm
    exact (mem_targetCarrier_iff.1 hm).2.2 1
  have hf₁_tail : IsFloerTail (k - 1) δ c₁.cut f₁ := by
    have h := hsv₁_mem.2.2 false; rwa [hc₁_tube] at h
  have hsv₁_zero_gt : ∀ᵐ z ∂volume.restrict {z : PlaneCoord | -(L / 2) - 1 < z 1},
      sv₁ z = 0 := by
    have hmp : MeasurePreserving (fun z : PlaneCoord => z + !₂[0, L]) volume volume :=
      measurePreserving_add_right volume !₂[0, L]
    have hme : MeasurableEmbedding (fun z : PlaneCoord => z + !₂[0, L]) :=
      (Homeomorph.addRight !₂[0, L]).measurableEmbedding
    have hmp_res := hmp.restrict_preimage_emb hme {w : PlaneCoord | L / 2 - 1 < |w 1|}
    have hsub : {z : PlaneCoord | -(L / 2) - 1 < z 1} ⊆
        (fun z : PlaneCoord => z + !₂[0, L]) ⁻¹' {w : PlaneCoord | L / 2 - 1 < |w 1|} := by
      intro z hz
      show L / 2 - 1 < |(z + !₂[0, L]) 1|
      have h1 : (z + !₂[0, L]) 1 = z 1 + L := by simp
      rw [h1, abs_of_pos (by linarith [show -(L / 2) - 1 < z 1 from hz])]
      linarith [show -(L / 2) - 1 < z 1 from hz]
    have hae_ext := ae_restrict_of_ae_restrict_of_subset hsub
      (hmp_res.quasiMeasurePreserving.ae dd.ext_zero)
    filter_upwards [hae_ext] with z hz
    rw [hsv₁_eq]
    simp [split₁Dir1, hz, tubeTransport]
  have halong1 : c₁.alongNorm (k - 1) δ sv₁ = floerTailNorm (k - 1) δ c₁.cut f₁ := by
    unfold FloerNormChoice.alongNorm
    have hpatches : ∑ j : Fin c₁.m,
        chartSobolevNormVec (c₁.patch j).region (k - 1) 2
          ((c₁.patch j).expr sv₁) = 0 := by
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun i _ => ?_
      have hsub : (c₁.patch j).region ⊆ {z : PlaneCoord | -(L / 2) - 1 < z 1} := fun z hz => by
        have hb := (abs_le.1 (hB₁ j z hz)).1
        show -(L / 2) - 1 < z 1; linarith
      have hae := ae_restrict_of_ae_restrict_of_subset hsub hsv₁_zero_gt
      exact chartSobolevNorm_eq_zero_of_ae_zero (hae.mono fun z hz => by
        simp [FloerPatch.expr, hz])
    have htrue : floerTailNorm (k - 1) δ c₁.cut
        (m₁.stage.includeData.1.raw.tubeExpr true (c₁.tube true) sv₁) = 0 := by
      have hsub : endStrip c₁.cut ⊆ {z : PlaneCoord | -(L / 2) - 1 < z 1} := fun z hz => by
        show -(L / 2) - 1 < z 1; linarith [c₁.zero_le_cut, show c₁.cut < z 1 from hz]
      have hae := ae_restrict_of_ae_restrict_of_subset hsub hsv₁_zero_gt
      exact floerTailNorm_eq_zero_of_ae_zero (hae.mono fun z hz => by
        simp [FloerCylinderInput.tubeExpr, reflectAt_true, hz])
    have hfalse : floerTailNorm (k - 1) δ c₁.cut
        (m₁.stage.includeData.1.raw.tubeExpr false (c₁.tube false) sv₁) =
        floerTailNorm (k - 1) δ c₁.cut f₁ := by
      cases hc₁_tube; rfl
    rw [hpatches, Fintype.sum_bool, htrue, hfalse]; ring
  have hlo1 : ∀ᵐ w ∂volume.restrict {w : PlaneCoord | c₁.cut < w 1 ∧ w 1 < L / 2 + 1},
      f₁ w = 0 := by
    have hmp := reflect1Equiv.measurePreserving
    have hme := reflect1Equiv.toHomeomorph.measurableEmbedding
    have hmp_res := hmp.restrict_preimage_emb hme {z : PlaneCoord | -(L / 2) - 1 < z 1}
    have hsub : {w : PlaneCoord | c₁.cut < w 1 ∧ w 1 < L / 2 + 1} ⊆
        (reflect1Equiv : PlaneCoord → PlaneCoord) ⁻¹'
          {z : PlaneCoord | -(L / 2) - 1 < z 1} := by
      intro w hw
      show -(L / 2) - 1 < reflectAt false w 1
      have h1 : reflectAt false w 1 = -w 1 := by simp [reflectAt, planeDir]; ring
      rw [h1]; linarith [hw.2]
    have hae := ae_restrict_of_ae_restrict_of_subset hsub
      (hmp_res.quasiMeasurePreserving.ae hsv₁_zero_gt)
    filter_upwards [hae] with w hw
    change sv₁ (reflectAt false w) = 0 at hw
    change mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (w 0 : FloerTime))
      (m₁.stage.map.outward false w) (sv₁ (reflectAt false w)) = 0
    rw [hw, map_zero]
  have hhi1 : ∀ᵐ w ∂volume.restrict {w : PlaneCoord | L + 1 < w 1}, f₁ w = 0 := by
    have hopen : IsOpen {w : PlaneCoord | L + 1 < w 1} :=
      isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
    filter_upwards [ae_restrict_mem hopen.measurableSet] with w hw
    have h1 : reflectAt false w 1 + L = L - w 1 := by
      simp [reflectAt, planeDir]; ring
    have hstep0 : floerStep (reflectAt false w 1 + L) = 0 := by
      rw [h1]; exact floerStep_zero_of_le_neg_one (by linarith [show L + 1 < w 1 from hw])
    have hsv0 : sv₁ (reflectAt false w) = 0 := by
      rw [hsv₁_eq]; simp [split₁Dir1, hstep0]
    change mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (w 0 : FloerTime))
      (m₁.stage.map.outward false w) (sv₁ (reflectAt false w)) = 0
    rw [hsv0, map_zero]
  have hL_con1 : max 10 (max (2 * c₁.cut + 8) (max (2 * c₁.cut + 8) (2 * c₂.cut + 8))) ≤ L :=
    max_le hL10 (max_le (by linarith) (max_le (by linarith) (by linarith)))
  have htail1 := tail_ball_sum_contract ac hr_Icc hδ c₁.zero_le_cut c₁.zero_le_cut
    c₂.zero_le_cut hL_con1 hε_pos.le hCm_pos.le hf₁_tail hg₁_tail hg₂_tail hlo1 hhi1
    (by
      intro τ hτ idx hidx
      set w_m : ℝ := gridCenter ac L idx
      set s₀ : ℝ := L - w_m
      have hτ_Icc := ac.S_mem τ hτ
      have hr4 := hr_Icc τ hτ_Icc
      have hwm_hi : w_m ≤ L + 1 := by
        dsimp only [w_m, gridCenter]
        have : 0 ≤ (idx : ℝ) * ac.h_step := mul_nonneg (Nat.cast_nonneg _) ac.h_pos.le
        linarith
      have hwm_lo : L / 2 + 1 ≤ w_m := by
        have hlt : idx < Nat.floor ((L / 2) / ac.h_step) + 1 := Finset.mem_range.1 hidx
        have hle : idx ≤ Nat.floor ((L / 2) / ac.h_step) := Nat.lt_succ_iff.1 hlt
        have hle' : (idx : ℝ) ≤ (L / 2) / ac.h_step :=
          (Nat.cast_le.2 hle).trans (Nat.floor_le (div_nonneg (by linarith) ac.h_pos.le))
        have hmh : (idx : ℝ) * ac.h_step ≤ L / 2 := (le_div_iff₀ ac.h_pos).1 hle'
        dsimp only [w_m, gridCenter]; linarith
      have hs₀_abs : |s₀| ≤ L / 2 - 1 := by
        rw [abs_le]; constructor <;> linarith
      have hsub_g1 : ball !₂[τ, w_m] (r_fn τ / 4) ⊆ Tube.box (-1) 2 (L / 2) (L + 2) := by
        intro w hw
        have h0 : |w 0 - τ| < r_fn τ / 4 := by
          simpa [Real.dist_eq] using (coord_dist w !₂[τ, w_m] 0).trans_lt (mem_ball.1 hw)
        have h1 : |w 1 - w_m| < r_fn τ / 4 := by
          simpa [Real.dist_eq] using (coord_dist w !₂[τ, w_m] 1).trans_lt (mem_ball.1 hw)
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
          linarith [(abs_lt.1 h0).1, (abs_lt.1 h0).2, (abs_lt.1 h1).1, (abs_lt.1 h1).2,
            hτ_Icc.1, hτ_Icc.2, hr4.2]
      have hg1_box := box_enorm_le_exp_tail_pub hδ.le (by linarith) (by linarith)
        isOpen_ball hsub_g1 hg₁_tail
      have hsub_g2 : ball !₂[τ, 2 * L - w_m] (r_fn τ / 4) ⊆
          Tube.box (-1) 2 (L - 2) (3 * L / 2) := by
        intro w hw
        have h0 : |w 0 - τ| < r_fn τ / 4 := by
          simpa [Real.dist_eq] using (coord_dist w !₂[τ, 2 * L - w_m] 0).trans_lt (mem_ball.1 hw)
        have h1 : |w 1 - (2 * L - w_m)| < r_fn τ / 4 := by
          simpa [Real.dist_eq] using (coord_dist w !₂[τ, 2 * L - w_m] 1).trans_lt (mem_ball.1 hw)
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
          linarith [(abs_lt.1 h0).1, (abs_lt.1 h0).2, (abs_lt.1 h1).1, (abs_lt.1 h1).2,
            hτ_Icc.1, hτ_Icc.2, hr4.2]
      have hg2_box := box_enorm_le_exp_tail_pub hδ.le (by linarith) (by linarith)
        isOpen_ball hsub_g2 hg₂_tail
      have hg1_s0 : ∀ i : Fin A.n,
          IsChartSobolev (ball !₂[τ, s₀] (r_fn τ / 4)) k 2 (fun z => g₁ !₂[z 0, L - z 1] i) ∧
          chartSobolevENorm (ball !₂[τ, s₀] (r_fn τ / 4)) k 2 (fun z => g₁ !₂[z 0, L - z 1] i) =
            chartSobolevENorm (ball !₂[τ, w_m] (r_fn τ / 4)) k 2 (fun w => g₁ w i) := fun i => by
        have h := enorm_reflect1_shift_ball (m := k) τ s₀ L (r_fn τ / 4) (g := fun w => g₁ w i)
        have hLs : L - s₀ = w_m := by dsimp only [s₀]; ring
        rw [hLs] at h
        exact h (hg1_box.1 i)
      have hg2_ref : ∀ i : Fin A.n,
          IsChartSobolev (ball !₂[τ, w_m] (r_fn τ / 4)) k 2
            (fun w => g₂ !₂[w 0, 2 * L - w 1] i) ∧
          chartSobolevENorm (ball !₂[τ, w_m] (r_fn τ / 4)) k 2
            (fun w => g₂ !₂[w 0, 2 * L - w 1] i) =
            chartSobolevENorm (ball !₂[τ, 2 * L - w_m] (r_fn τ / 4)) k 2 (fun w => g₂ w i) :=
        fun i => enorm_reflect1_shift_ball (m := k) τ w_m (2 * L) (r_fn τ / 4) (hg2_box.1 i)
      have hg2_s0 : ∀ i : Fin A.n,
          IsChartSobolev (ball !₂[τ, s₀] (r_fn τ / 4)) k 2 (fun z => g₂ !₂[z 0, z 1 + L] i) ∧
          chartSobolevENorm (ball !₂[τ, s₀] (r_fn τ / 4)) k 2 (fun z => g₂ !₂[z 0, z 1 + L] i) =
            chartSobolevENorm (ball !₂[τ, w_m] (r_fn τ / 4)) k 2
              (fun w => g₂ !₂[w 0, 2 * L - w 1] i) := fun i => by
        have h := enorm_shift_ball (m := k) τ s₀ L (r_fn τ / 4) (g := fun w => g₂ w i)
        have hsL : s₀ + L = 2 * L - w_m := by dsimp only [s₀]; ring
        rw [hsL] at h
        have h' := h (hg2_box.1 i)
        exact ⟨h'.1, h'.2.trans (hg2_ref i).2.symm⟩
      let diffL : PlaneCoord → Fin A.n → ℝ := fun z =>
        Dlog A (z 0) (d.glued.stage.includeData.1.raw.liftMap z) (dd.η_opL z (planeDir 1)) -
        Dlog A (z 0) ((shiftInput m₁.stage.includeData.1.raw (-L)).liftMap z)
          (dd.η₁_cut z (planeDir 1))
      let diffR : PlaneCoord → Fin A.n → ℝ := fun z =>
        Dlog A (z 0) (d.glued.stage.includeData.1.raw.liftMap z) (dd.η_opR z (planeDir 1)) -
        Dlog A (z 0) ((shiftInput m₂.stage.includeData.1.raw L).liftMap z)
          (dd.η₂_cut z (planeDir 1))
      let term4 : PlaneCoord → Fin A.n → ℝ := fun w =>
        (-(1 / 2 : ℝ) * deriv floerCut (w 1 - L / 2)) • g₂ !₂[w 0, 2 * L - w 1]
      have hdL_s0 := hdiffL_ball τ hτ s₀ hs₀_abs (fun i => (hg1_s0 i).1)
      have hdR_s0 := hdiffR_ball τ hτ s₀ hs₀_abs (fun i => (hg2_s0 i).1)
      have hfin_g1 : (∑ i : Fin A.n,
          chartSobolevENorm (ball !₂[τ, s₀] (r_fn τ / 4)) k 2
            (fun z => g₁ !₂[z 0, L - z 1] i)) < ⊤ := by
        have heq : (∑ i : Fin A.n,
            chartSobolevENorm (ball !₂[τ, s₀] (r_fn τ / 4)) k 2
              (fun z => g₁ !₂[z 0, L - z 1] i)) =
            ∑ i : Fin A.n, chartSobolevENorm (ball !₂[τ, w_m] (r_fn τ / 4)) k 2
              (fun w => g₁ w i) :=
          Finset.sum_congr rfl fun i _ => (hg1_s0 i).2
        rw [heq]
        exact lt_of_le_of_lt hg1_box.2 (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.natCast_ne_top _).lt_top
            (ENNReal.rpow_lt_top_of_nonneg (by positivity) (by norm_num)))
            ENNReal.ofReal_lt_top))
      have hfin_g2 : (∑ i : Fin A.n,
          chartSobolevENorm (ball !₂[τ, s₀] (r_fn τ / 4)) k 2
            (fun z => g₂ !₂[z 0, z 1 + L] i)) < ⊤ := by
        have heq : (∑ i : Fin A.n,
            chartSobolevENorm (ball !₂[τ, s₀] (r_fn τ / 4)) k 2
              (fun z => g₂ !₂[z 0, z 1 + L] i)) =
            ∑ i : Fin A.n, chartSobolevENorm (ball !₂[τ, 2 * L - w_m] (r_fn τ / 4)) k 2
              (fun w => g₂ w i) :=
          Finset.sum_congr rfl fun i _ => (hg2_s0 i).2.trans (hg2_ref i).2
        rw [heq]
        exact lt_of_le_of_lt hg2_box.2 (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.natCast_ne_top _).lt_top
            (ENNReal.rpow_lt_top_of_nonneg (by positivity) (by norm_num)))
            ENNReal.ofReal_lt_top))
      have hdL_sob : ∀ j : Fin A.n,
          IsChartSobolev (ball !₂[τ, s₀] (r_fn τ / 8)) (k - 1) 2 (fun z => diffL z j) := by
        intro j
        refine isChartSobolev_of_enorm_lt_top ?_
        have hle := Finset.single_le_sum (f := fun i : Fin A.n =>
          chartSobolevENorm (ball !₂[τ, s₀] (r_fn τ / 8)) (k - 1) 2 (fun z => diffL z i))
          (fun _ _ => zero_le _) (Finset.mem_univ j)
        exact lt_of_le_of_lt (hle.trans hdL_s0)
          (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
            hfin_g1)
      have hdR_sob : ∀ j : Fin A.n,
          IsChartSobolev (ball !₂[τ, s₀] (r_fn τ / 8)) (k - 1) 2 (fun z => diffR z j) := by
        intro j
        refine isChartSobolev_of_enorm_lt_top ?_
        have hle := Finset.single_le_sum (f := fun i : Fin A.n =>
          chartSobolevENorm (ball !₂[τ, s₀] (r_fn τ / 8)) (k - 1) 2 (fun z => diffR z i))
          (fun _ _ => zero_le _) (Finset.mem_univ j)
        exact lt_of_le_of_lt (hle.trans hdR_s0)
          (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
            hfin_g2)
      have hdL_wm : ∀ j : Fin A.n,
          IsChartSobolev (ball !₂[τ, w_m] (r_fn τ / 8)) (k - 1) 2
            (fun w => diffL !₂[w 0, L - w 1] j) ∧
          chartSobolevENorm (ball !₂[τ, w_m] (r_fn τ / 8)) (k - 1) 2
            (fun w => diffL !₂[w 0, L - w 1] j) =
            chartSobolevENorm (ball !₂[τ, s₀] (r_fn τ / 8)) (k - 1) 2
              (fun z => diffL z j) := fun j =>
        enorm_reflect1_shift_ball (m := k - 1) τ w_m L (r_fn τ / 8) (hdL_sob j)
      have hdR_wm : ∀ j : Fin A.n,
          IsChartSobolev (ball !₂[τ, w_m] (r_fn τ / 8)) (k - 1) 2
            (fun w => diffR !₂[w 0, L - w 1] j) ∧
          chartSobolevENorm (ball !₂[τ, w_m] (r_fn τ / 8)) (k - 1) 2
            (fun w => diffR !₂[w 0, L - w 1] j) =
            chartSobolevENorm (ball !₂[τ, s₀] (r_fn τ / 8)) (k - 1) 2
              (fun z => diffR z j) := fun j =>
        enorm_reflect1_shift_ball (m := k - 1) τ w_m L (r_fn τ / 8) (hdR_sob j)
      have hg2_ref_km1 : ∀ j : Fin A.n,
          IsChartSobolev (ball !₂[τ, w_m] (r_fn τ / 8)) (k - 1) 2
            (fun w => g₂ !₂[w 0, 2 * L - w 1] j) ∧
          chartSobolevENorm (ball !₂[τ, w_m] (r_fn τ / 8)) (k - 1) 2
            (fun w => g₂ !₂[w 0, 2 * L - w 1] j) ≤
            chartSobolevENorm (ball !₂[τ, w_m] (r_fn τ / 4)) k 2
              (fun w => g₂ !₂[w 0, 2 * L - w 1] j) := fun j => by
        have hle_m : chartSobolevENorm (ball !₂[τ, w_m] (r_fn τ / 8)) (k - 1) 2
            (fun w => g₂ !₂[w 0, 2 * L - w 1] j) ≤
            chartSobolevENorm (ball !₂[τ, w_m] (r_fn τ / 4)) k 2
              (fun w => g₂ !₂[w 0, 2 * L - w 1] j) :=
          (FloerLinearization.Continuity.Norms.TgtPatch.enorm_mono (Nat.sub_le k 1) _).trans
            (FloerLinearization.Continuity.Norms.TgtPatch.enorm_res isOpen_ball isOpen_ball
              (ball_subset_ball (by linarith [hr4.1])) (hg2_ref j).1)
        have hfin_j : chartSobolevENorm (ball !₂[τ, w_m] (r_fn τ / 4)) k 2
            (fun w => g₂ !₂[w 0, 2 * L - w 1] j) < ⊤ := by
          have hle := Finset.single_le_sum (f := fun i : Fin A.n =>
            chartSobolevENorm (ball !₂[τ, s₀] (r_fn τ / 4)) k 2
              (fun z => g₂ !₂[z 0, z 1 + L] i))
            (fun _ _ => zero_le _) (Finset.mem_univ j)
          dsimp only at hle
          rw [(hg2_s0 j).2] at hle
          exact lt_of_le_of_lt hle hfin_g2
        exact ⟨isChartSobolev_of_enorm_lt_top (lt_of_le_of_lt hle_m hfin_j), hle_m⟩
      have hterm4_mult : ∀ j : Fin A.n,
          IsChartSobolev (ball !₂[τ, w_m] (r_fn τ / 8)) (k - 1) 2 (fun w => term4 w j) ∧
          chartSobolevENorm (ball !₂[τ, w_m] (r_fn τ / 8)) (k - 1) 2 (fun w => term4 w j) ≤
            if w_m ≤ L / 2 + 3 then
              ENNReal.ofReal C_dcut_mult *
                chartSobolevENorm (ball !₂[τ, w_m] (r_fn τ / 4)) k 2
                  (fun w => g₂ !₂[w 0, 2 * L - w 1] j)
            else 0 := fun j => by
        have hm := chartSobolevENorm_mul_axial_le isOpen_ball
          (a := fun s => -(1 / 2 : ℝ) * deriv floerCut (s - L / 2))
          (by
            have h1 : (fun s : ℝ => -(1 / 2 : ℝ) * deriv floerCut (s - L / 2)) =
                fun s => -((fun t => (1 / 2 : ℝ) * deriv floerCut t) (s + -(L / 2))) := by
              funext s; ring_nf
            rw [h1]
            exact (hcd_dcut.comp (contDiff_id.add contDiff_const)).neg)
          hMdcut_nn
          (fun m' hm' t => by
            have h1 : (fun s : ℝ => -(1 / 2 : ℝ) * deriv floerCut (s - L / 2)) =
                fun s => -((fun u => (1 / 2 : ℝ) * deriv floerCut u) (s + -(L / 2))) := by
              funext s; ring_nf
            rw [h1, iteratedDeriv_neg, abs_neg,
              iteratedDeriv_comp_add_const (fun u => (1 / 2 : ℝ) * deriv floerCut u) (-(L / 2))]
            exact hMdcut m' hm' (t + -(L / 2)))
          (hg2_ref_km1 j).1
        refine ⟨hm.1, ?_⟩
        split_ifs with hwm3
        · exact hm.2.trans (mul_le_mul_left' (hg2_ref_km1 j).2 _)
        · push_neg at hwm3
          have hzero : (fun w => term4 w j) =ᵐ[volume.restrict (ball !₂[τ, w_m] (r_fn τ / 8))]
              fun _ => (0 : ℝ) := by
            filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with w hw
            have h1 : |w 1 - w_m| < r_fn τ / 8 := by
              simpa [Real.dist_eq] using (coord_dist w !₂[τ, w_m] 1).trans_lt (mem_ball.1 hw)
            have hgt2 : 2 < w 1 - L / 2 := by linarith [(abs_lt.1 h1).1, hr4.2]
            have hev : floerCut =ᶠ[𝓝 (w 1 - L / 2)] fun _ => (1 : ℝ) :=
              Filter.eventually_of_mem (Ioi_mem_nhds hgt2) (fun t ht => floerCut_one_of_two_le ht.le)
            simp [term4, hev.deriv_eq, deriv_const]
          rw [chartSobolevENorm_zero_of_ae hzero]
      have hf1_ae : ∀ᵐ w ∂volume.restrict (ball !₂[τ, w_m] (r_fn τ / 8)),
          f₁ w = floerStep (L - w 1) •
            (diffL !₂[w 0, L - w 1] + diffR !₂[w 0, L - w 1] + term4 w) := by
        let φ : PlaneCoord → PlaneCoord := fun w => reflectAt false w + !₂[0, L]
        have hmp : MeasurePreserving φ volume volume :=
          (measurePreserving_add_right volume !₂[0, L]).comp reflect1Equiv.measurePreserving
        have hme : MeasurableEmbedding φ :=
          (Homeomorph.addRight !₂[0, L]).measurableEmbedding.comp
            reflect1Equiv.toHomeomorph.measurableEmbedding
        have hmp_res := hmp.restrict_preimage_emb hme {z : PlaneCoord | |z 1| < L / 2}
        have hsub : ball !₂[τ, w_m] (r_fn τ / 8) ⊆ φ ⁻¹' {z : PlaneCoord | |z 1| < L / 2} := by
          intro w hw
          have h1 : |w 1 - w_m| < r_fn τ / 8 := by
            simpa [Real.dist_eq] using (coord_dist w !₂[τ, w_m] 1).trans_lt (mem_ball.1 hw)
          have hφ1 : (φ w) 1 = L - w 1 := by simp [φ, reflectAt, planeDir]; ring
          show |(φ w) 1| < L / 2
          rw [hφ1, abs_lt]
          constructor <;> linarith [(abs_lt.1 h1).1, (abs_lt.1 h1).2, hr4.2]
        have hae := ae_restrict_of_ae_restrict_of_subset hsub
          (hmp_res.quasiMeasurePreserving.ae dd.interior_decomp)
        filter_upwards [hae, ae_restrict_mem isOpen_ball.measurableSet] with w hw_dec hw_ball
        have hφ_eq : φ w = !₂[w 0, L - w 1] := by
          ext i; fin_cases i <;> simp [φ, reflectAt, planeDir] <;> ring
        have hφ0 : (φ w) 0 = w 0 := by rw [hφ_eq]; simp
        have hφ1 : (φ w) 1 = L - w 1 := by rw [hφ_eq]; simp
        have hstep_f1 : f₁ w = floerStep (L - w 1) •
            Dlog A (w 0) (d.glued.stage.map.outward true (φ w))
              (dd.η_err (φ w) (planeDir 1)) := by
          change mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (w 0 : FloerTime))
            (m₁.stage.map.outward false w) (sv₁ (reflectAt false w)) = _
          rw [hsv₁_eq]
          dsimp only [split₁Dir1]
          change mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (w 0 : FloerTime))
            (m₁.stage.map.outward false w)
            (floerStep ((φ w) 1) •
              if 1 ≤ (φ w) 1 then dd.η_err (φ w) (planeDir 1)
              else tubeTransport A ((reflectAt false w) 0 : FloerTime)
                (d.glued.stage.map.outward true (φ w))
                (m₁.stage.map.outward true (reflectAt false w))
                (dd.η_err (φ w) (planeDir 1))) = _
          rw [_root_.map_smul, hφ1]
          by_cases h1 : 1 ≤ L - w 1
          · rw [if_pos h1]
            have hpt : m₁.stage.map.outward false w = d.glued.stage.map.outward true (φ w) := by
              have hgl := hd.2.2.2.2.2.1 (w 0 : FloerTime) (L - w 1) h1
              change m₁.stage.map.u ((w 0 : FloerTime), -w 1) =
                d.glued.stage.map.u (((φ w) 0 : FloerTime), (φ w) 1)
              rw [hφ0, hφ1, hgl]; congr 2; ring
            rw [hpt]; rfl
          · rw [if_neg h1]
            by_cases hneg1 : L - w 1 ≤ -1
            · rw [floerStep_zero_of_le_neg_one hneg1, zero_smul, zero_smul]
            · push_neg at h1 hneg1
              have habs3 : |(φ w) 1| ≤ 3 := by rw [hφ1, abs_le]; constructor <;> linarith
              have ht3 := htube3 (φ w) habs3
              have ht0 : ((reflectAt false w) 0 : FloerTime) = (w 0 : FloerTime) := by
                simp [reflectAt, planeDir]
              have hout : m₁.stage.map.outward true (reflectAt false w) =
                  m₁.stage.map.outward false w := by
                change m₁.stage.map.u (((reflectAt false w) 0 : FloerTime), (reflectAt false w) 1) =
                  m₁.stage.map.u ((w 0 : FloerTime), -w 1)
                have hr1 : reflectAt false w 1 = -w 1 := by simp [reflectAt, planeDir]; ring
                rw [ht0, hr1]
              have hx_mem : d.glued.stage.map.outward true (φ w) ∈ A.image (w 0 : FloerTime) := by
                simpa [FloerCylinderMap.outward, hφ0] using ht3.2.2
              have hy_mem : m₁.stage.map.outward false w ∈ A.image (w 0 : FloerTime) := by
                have h := ht3.1
                rw [hφ0, hφ1] at h
                have hsub : L - w 1 - L = -w 1 := by ring
                simpa [FloerCylinderMap.outward, hsub] using h
              rw [ht0, hout, dlog_tubeTransport A (w 0 : FloerTime) hx_mem hy_mem]
              rfl
        have hdec : Dlog A ((φ w) 0) (d.glued.stage.map.outward true (φ w))
            (dd.η_err (φ w) (planeDir 1)) =
            (Dlog A ((φ w) 0) (d.glued.stage.map.outward true (φ w))
                (dd.η_opL (φ w) (planeDir 1)) -
              Dlog A ((φ w) 0)
                ((shiftInput m₁.stage.includeData.1.raw (-L)).liftMap (φ w))
                (dd.η₁_cut (φ w) (planeDir 1))) +
            ((1 / 2 : ℝ) * deriv floerCut ((φ w) 1 + L / 2)) •
              Dlog A ((φ w) 0)
                (m₁.stage.map.outward true (φ w + !₂[0, -L])) (dd.ξ₁ (φ w + !₂[0, -L])) +
            (Dlog A ((φ w) 0) (d.glued.stage.map.outward true (φ w))
                (dd.η_opR (φ w) (planeDir 1)) -
              Dlog A ((φ w) 0)
                ((shiftInput m₂.stage.includeData.1.raw L).liftMap (φ w))
                (dd.η₂_cut (φ w) (planeDir 1))) +
            (-(1 / 2 : ℝ) * deriv floerCut (-((φ w) 1) + L / 2)) •
              Dlog A ((φ w) 0)
                (m₂.stage.map.outward true (φ w + !₂[0, L])) (dd.ξ₂ (φ w + !₂[0, L])) := hw_dec
        rw [hstep_f1, ← hφ0, hdec]
        by_cases hneg1 : L - w 1 ≤ -1
        · rw [floerStep_zero_of_le_neg_one hneg1, zero_smul, zero_smul]
        · push_neg at hneg1
          have hgt2 : 2 < (φ w) 1 + L / 2 := by rw [hφ1]; linarith
          have hev : floerCut =ᶠ[𝓝 ((φ w) 1 + L / 2)] fun _ => (1 : ℝ) :=
            Filter.eventually_of_mem (Ioi_mem_nhds hgt2) (fun t ht => floerCut_one_of_two_le ht.le)
          rw [hev.deriv_eq, deriv_const, mul_zero, zero_smul, add_zero]
          congr 1
          have ht4 : (-(1 / 2 : ℝ) * deriv floerCut (-((φ w) 1) + L / 2)) •
              Dlog A ((φ w) 0) (m₂.stage.map.outward true (φ w + !₂[0, L]))
                (dd.ξ₂ (φ w + !₂[0, L])) = term4 w := by
            have harg : -((φ w) 1) + L / 2 = w 1 - L / 2 := by rw [hφ1]; ring
            have hpt2 : φ w + !₂[0, L] = !₂[w 0, 2 * L - w 1] := by
              ext i; fin_cases i <;> simp [hφ_eq] <;> ring
            rw [harg, hφ0, hpt2]
            rfl
          rw [ht4, hφ_eq]
          rfl
      have hcoord : ∀ j : Fin A.n,
          chartSobolevENorm (ball !₂[τ, w_m] (r_fn τ / 8)) (k - 1) 2 (fun w => f₁ w j) ≤
          ENNReal.ofReal C_st_mult *
            (chartSobolevENorm (ball !₂[τ, s₀] (r_fn τ / 8)) (k - 1) 2 (fun z => diffL z j) +
             chartSobolevENorm (ball !₂[τ, s₀] (r_fn τ / 8)) (k - 1) 2 (fun z => diffR z j) +
             (if w_m ≤ L / 2 + 3 then
                ENNReal.ofReal C_dcut_mult *
                  chartSobolevENorm (ball !₂[τ, w_m] (r_fn τ / 4)) k 2
                    (fun w => g₂ !₂[w 0, 2 * L - w 1] j)
              else 0)) := by
        intro j
        rw [chartSobolevENorm_congr_ae (hf1_ae.mono fun w hw => congrFun hw j)]
        have hsum_sob12 : IsChartSobolev (ball !₂[τ, w_m] (r_fn τ / 8)) (k - 1) 2
            (fun w => diffL !₂[w 0, L - w 1] j + diffR !₂[w 0, L - w 1] j) :=
          FloerLinearization.Continuity.Norms.TgtPatch.sob_add isOpen_ball
            (hdL_wm j).1 (hdR_wm j).1
        have hsum_sob : IsChartSobolev (ball !₂[τ, w_m] (r_fn τ / 8)) (k - 1) 2
            (fun w => diffL !₂[w 0, L - w 1] j + diffR !₂[w 0, L - w 1] j + term4 w j) :=
          FloerLinearization.Continuity.Norms.TgtPatch.sob_add isOpen_ball
            hsum_sob12 (hterm4_mult j).1
        have hst := (chartSobolevENorm_mul_axial_le isOpen_ball
          (a := fun s => floerStep (L - s))
          (contDiff_floerStep.comp (contDiff_const.sub contDiff_id))
          (le_trans hMst_nn (le_max_left M_st M_st2))
          (fun m' hm' t => by
            rw [abs_iteratedDeriv_comp_const_sub]
            exact (hMst m' hm' (L - t)).trans (le_max_left M_st M_st2))
          hsum_sob).2
        refine hst.trans (mul_le_mul_left' ?_ _)
        have hadd1 := FloerLinearization.Continuity.Norms.TgtPatch.enorm_add isOpen_ball
          hsum_sob12 (hterm4_mult j).1
        have hadd2 := FloerLinearization.Continuity.Norms.TgtPatch.enorm_add isOpen_ball
          (hdL_wm j).1 (hdR_wm j).1
        refine hadd1.trans (add_le_add (hadd2.trans ?_) (hterm4_mult j).2)
        rw [(hdL_wm j).2, (hdR_wm j).2]
      calc
        (∑ j : Fin A.n,
            chartSobolevENorm (ball !₂[τ, w_m] (r_fn τ / 8)) (k - 1) 2 (fun w => f₁ w j))
          ≤ ∑ j : Fin A.n, ENNReal.ofReal C_st_mult *
              (chartSobolevENorm (ball !₂[τ, s₀] (r_fn τ / 8)) (k - 1) 2 (fun z => diffL z j) +
               chartSobolevENorm (ball !₂[τ, s₀] (r_fn τ / 8)) (k - 1) 2 (fun z => diffR z j) +
               (if w_m ≤ L / 2 + 3 then
                  ENNReal.ofReal C_dcut_mult *
                    chartSobolevENorm (ball !₂[τ, w_m] (r_fn τ / 4)) k 2
                      (fun w => g₂ !₂[w 0, 2 * L - w 1] j)
                else 0)) := Finset.sum_le_sum fun j _ => hcoord j
        _ = ENNReal.ofReal C_st_mult *
              ((∑ j : Fin A.n, chartSobolevENorm (ball !₂[τ, s₀] (r_fn τ / 8)) (k - 1) 2
                  (fun z => diffL z j)) +
               (∑ j : Fin A.n, chartSobolevENorm (ball !₂[τ, s₀] (r_fn τ / 8)) (k - 1) 2
                  (fun z => diffR z j)) +
               (if w_m ≤ L / 2 + 3 then
                  ENNReal.ofReal C_dcut_mult *
                    ∑ j : Fin A.n, chartSobolevENorm (ball !₂[τ, w_m] (r_fn τ / 4)) k 2
                      (fun w => g₂ !₂[w 0, 2 * L - w 1] j)
                else 0)) := by
              rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
              congr 2; split_ifs <;> simp [Finset.mul_sum]
        _ ≤ ENNReal.ofReal C_st_mult *
              (ENNReal.ofReal ε * ENNReal.ofReal C_cut_mult *
                (∑ i : Fin A.n, chartSobolevENorm (ball !₂[τ, w_m] (r_fn τ / 4)) k 2
                  (fun w => g₁ w i)) +
               ENNReal.ofReal ε * ENNReal.ofReal C_cut_mult *
                (∑ i : Fin A.n, chartSobolevENorm (ball !₂[τ, w_m] (r_fn τ / 4)) k 2
                  (fun w => g₂ !₂[w 0, 2 * L - w 1] i)) +
               (if w_m ≤ L / 2 + 3 then
                  ENNReal.ofReal C_dcut_mult *
                    ∑ j : Fin A.n, chartSobolevENorm (ball !₂[τ, w_m] (r_fn τ / 4)) k 2
                      (fun w => g₂ !₂[w 0, 2 * L - w 1] j)
                else 0)) := by
              refine mul_le_mul_left' (add_le_add (add_le_add ?_ ?_) le_rfl) _
              · refine hdL_s0.trans (mul_le_mul_left' ?_ _)
                exact Finset.sum_le_sum fun i _ => (hg1_s0 i).2.le
              · refine hdR_s0.trans (mul_le_mul_left' ?_ _)
                exact Finset.sum_le_sum fun i _ => (hg2_s0 i).2.le
        _ ≤ ENNReal.ofReal C_m *
              (ENNReal.ofReal ε *
                (∑ i : Fin A.n, chartSobolevENorm (ball !₂[τ, w_m] (r_fn τ / 4)) k 2
                  (fun w => g₁ w i)) +
               ENNReal.ofReal ε *
                (∑ i : Fin A.n, chartSobolevENorm (ball !₂[τ, w_m] (r_fn τ / 4)) k 2
                  (fun w => g₂ !₂[w 0, 2 * L - w 1] i)) +
               (if w_m ≤ L / 2 + 3 then
                  (∑ i : Fin A.n, chartSobolevENorm (ball !₂[τ, w_m] (r_fn τ / 4)) k 2
                    (fun w => g₂ !₂[w 0, 2 * L - w 1] i))
                else 0)) := by
              have hCst_nn : 0 ≤ C_st_mult := by
                dsimp only [C_st_mult]
                exact mul_nonneg (by positivity) (le_trans hMst_nn (le_max_left _ _))
              have hCdcut_nn : 0 ≤ C_dcut_mult := by dsimp only [C_dcut_mult]; positivity
              have hle_cut : ENNReal.ofReal C_st_mult * ENNReal.ofReal C_cut_mult ≤
                  ENNReal.ofReal C_m := by
                rw [← ENNReal.ofReal_mul hCst_nn]
                exact ENNReal.ofReal_le_ofReal (by
                  have h1 := mul_le_mul_of_nonneg_left (le_max_left C_cut_mult C_dcut_mult) hCst_nn
                  dsimp only [C_st_mult, C_dcut_mult] at h1 ⊢
                  rw [hCm_def]; linarith)
              have hle_dcut : ENNReal.ofReal C_st_mult * ENNReal.ofReal C_dcut_mult ≤
                  ENNReal.ofReal C_m := by
                rw [← ENNReal.ofReal_mul hCst_nn]
                exact ENNReal.ofReal_le_ofReal (by
                  have h1 := mul_le_mul_of_nonneg_left (le_max_right C_cut_mult C_dcut_mult) hCst_nn
                  dsimp only [C_st_mult, C_dcut_mult] at h1 ⊢
                  rw [hCm_def]; linarith)
              rw [mul_add, mul_add, mul_add, mul_add]
              refine add_le_add (add_le_add ?_ ?_) ?_
              · calc
                  ENNReal.ofReal C_st_mult * (ENNReal.ofReal ε * ENNReal.ofReal C_cut_mult *
                      ∑ i : Fin A.n, chartSobolevENorm (ball !₂[τ, w_m] (r_fn τ / 4)) k 2
                        (fun w => g₁ w i))
                    = (ENNReal.ofReal C_st_mult * ENNReal.ofReal C_cut_mult) *
                        (ENNReal.ofReal ε *
                          ∑ i : Fin A.n, chartSobolevENorm (ball !₂[τ, w_m] (r_fn τ / 4)) k 2
                            (fun w => g₁ w i)) := by ring
                  _ ≤ ENNReal.ofReal C_m * (ENNReal.ofReal ε *
                        ∑ i : Fin A.n, chartSobolevENorm (ball !₂[τ, w_m] (r_fn τ / 4)) k 2
                          (fun w => g₁ w i)) := mul_le_mul_right' hle_cut _
              · calc
                  ENNReal.ofReal C_st_mult * (ENNReal.ofReal ε * ENNReal.ofReal C_cut_mult *
                      ∑ i : Fin A.n, chartSobolevENorm (ball !₂[τ, w_m] (r_fn τ / 4)) k 2
                        (fun w => g₂ !₂[w 0, 2 * L - w 1] i))
                    = (ENNReal.ofReal C_st_mult * ENNReal.ofReal C_cut_mult) *
                        (ENNReal.ofReal ε *
                          ∑ i : Fin A.n, chartSobolevENorm (ball !₂[τ, w_m] (r_fn τ / 4)) k 2
                            (fun w => g₂ !₂[w 0, 2 * L - w 1] i)) := by ring
                  _ ≤ ENNReal.ofReal C_m * (ENNReal.ofReal ε *
                        ∑ i : Fin A.n, chartSobolevENorm (ball !₂[τ, w_m] (r_fn τ / 4)) k 2
                          (fun w => g₂ !₂[w 0, 2 * L - w 1] i)) := mul_le_mul_right' hle_cut _
              · split_ifs
                · rw [← mul_assoc]
                  exact mul_le_mul_right' hle_dcut _
                · simp)
  calc
    ‖ts.S₁ err‖ ≤ K_t1 * c₁.alongNorm (k - 1) δ sv₁ := hle1
    _ = K_t1 * floerTailNorm (k - 1) δ c₁.cut f₁ := by rw [halong1]
    _ ≤ K_t1 * (C_univ * (ε * floerTailNorm k δ c₁.cut g₁ +
          (ε + Real.exp (-(δ * L))) * floerTailNorm k δ c₂.cut g₂)) :=
        mul_le_mul_of_nonneg_left htail1 hKt1_pos.le
    _ = K_t1 * C_univ * (ε * floerTailNorm k δ c₁.cut g₁ +
          (ε + Real.exp (-(δ * L))) * floerTailNorm k δ c₂.cut g₂) := by ring

end S1Bound

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvContract

end
