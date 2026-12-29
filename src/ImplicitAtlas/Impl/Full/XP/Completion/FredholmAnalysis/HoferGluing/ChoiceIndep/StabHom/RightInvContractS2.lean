import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvContract
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvDefect

/-!
# Right-Piece Contraction Estimate (`StabHom.RightInvContractS2`)

Establishes `s2_err_bound`, bounding `‖ts.S₂ (D_L (Q_L y) - y)‖` in terms of the tail norms of
`ξ₂` and `ξ₁`.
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

section S2Bound

variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}

lemma s2_err_bound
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
    (c₁ : FloerNormChoice m₁.stage.includeData.1.raw)
    (c₂ : FloerNormChoice m₂.stage.includeData.1.raw) (hc₂_tube : c₂.tube true = A)
    (K_t2 : ℝ) (hKt2_pos : 0 < K_t2)
    (hKt2 : ∀ (y₂ : m₂.Y) (η : FloerForms m₂.stage.includeData.1.raw),
      m₂.tgt.rel y₂ η → ‖y₂‖ ≤ K_t2 * c₂.alongNorm (k - 1) δ (fun z => η z (planeDir 1)))
    (B₂ : ℝ) (hB₂ : ∀ (j : Fin c₂.m) (z : PlaneCoord), z ∈ (c₂.patch j).region → |z 1| ≤ B₂)
    (hL_B2 : 2 * B₂ + 10 ≤ L) (hL_c1 : 2 * c₁.cut + 10 ≤ L) (hL_c2 : 2 * c₂.cut + 10 ≤ L)
    (M_st M_st2 M_dcut : ℝ) (hMst2_nn : 0 ≤ M_st2)
    (hMst2 : ∀ j ≤ k - 1, ∀ s, |iteratedDeriv j (fun u => 1 - floerStep u) s| ≤ M_st2)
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
    ‖ts.S₂ (stabilizedValue d.glued.op L₃ (Q_L y) - y)‖ ≤
      K_t2 * C_univ *
        (ε * floerTailNorm k δ c₂.cut (m₂.stage.includeData.1.raw.tubeExpr true A dd.ξ₂) +
          (ε + Real.exp (-(δ * L))) *
            floerTailNorm k δ c₁.cut (m₁.stage.includeData.1.raw.tubeExpr false A dd.ξ₁)) := by
  intro K_bdry C_univ
  let err : d.glued.Y := stabilizedValue d.glued.op L₃ (Q_L y) - y
  let g₁ : PlaneCoord → Fin A.n → ℝ := m₁.stage.includeData.1.raw.tubeExpr false A dd.ξ₁
  let g₂ : PlaneCoord → Fin A.n → ℝ := m₂.stage.includeData.1.raw.tubeExpr true A dd.ξ₂
  let C_st_mult : ℝ := ((k - 1 : ℕ) + 1 : ℝ) * (2 : ℝ) ^ (k - 1) * max M_st M_st2
  let C_dcut_mult : ℝ := ((k - 1 : ℕ) + 1 : ℝ) * (2 : ℝ) ^ (k - 1) * M_dcut
  have hrel2 := ts.S₂_rel err dd.η_err dd.rel_err
  have hle2 := hKt2 (ts.S₂ err) (split₂Rep d A L dd.η_err) hrel2
  let sv₂ : FloerAlong m₂.stage.includeData.1.raw :=
    fun z => split₂Rep d A L dd.η_err z (planeDir 1)
  let f₂ : PlaneCoord → Fin A.n → ℝ := m₂.stage.includeData.1.raw.tubeExpr true A sv₂
  have hsv₂_eq : ∀ z, sv₂ z = split₂Dir1 d A L dd.η_err z := fun z => by
    simp [sv₂, split₂Rep, mkAntiLinear_apply, planeDir]
  have hsv₂_mem : sv₂ ∈ (componentSpace c₂).sub := by
    have hm := m₂.tgt.isRealization.rep_mem _ _ hrel2
    change split₂Rep d A L dd.η_err ∈ (targetSpace m₂.tgt.choice).sub at hm
    rw [targetSpace_sub (x := m₂.stage.includeData.1) m₂.tgt.choice c₂] at hm
    exact (mem_targetCarrier_iff.1 hm).2.2 1
  have hf₂_tail : IsFloerTail (k - 1) δ c₂.cut f₂ := by
    have h := hsv₂_mem.2.2 true; rwa [hc₂_tube] at h
  have hsv₂_zero_lt : ∀ᵐ z ∂volume.restrict {z : PlaneCoord | z 1 < L / 2 + 1},
      sv₂ z = 0 := by
    have hmp : MeasurePreserving (fun z : PlaneCoord => z + !₂[0, -L]) volume volume :=
      measurePreserving_add_right volume !₂[0, -L]
    have hme : MeasurableEmbedding (fun z : PlaneCoord => z + !₂[0, -L]) :=
      (Homeomorph.addRight !₂[0, -L]).measurableEmbedding
    have hmp_res := hmp.restrict_preimage_emb hme {w : PlaneCoord | L / 2 - 1 < |w 1|}
    have hsub : {z : PlaneCoord | z 1 < L / 2 + 1} ⊆
        (fun z : PlaneCoord => z + !₂[0, -L]) ⁻¹' {w : PlaneCoord | L / 2 - 1 < |w 1|} := by
      intro z hz
      show L / 2 - 1 < |(z + !₂[0, -L]) 1|
      have h1 : (z + !₂[0, -L]) 1 = z 1 - L := by simp; ring
      rw [h1, abs_of_neg (by linarith [show z 1 < L / 2 + 1 from hz])]
      linarith [show z 1 < L / 2 + 1 from hz]
    have hae_ext := ae_restrict_of_ae_restrict_of_subset hsub
      (hmp_res.quasiMeasurePreserving.ae dd.ext_zero)
    filter_upwards [hae_ext] with z hz
    rw [hsv₂_eq]
    simp [split₂Dir1, hz, tubeTransport]
  have halong2 : c₂.alongNorm (k - 1) δ sv₂ = floerTailNorm (k - 1) δ c₂.cut f₂ := by
    unfold FloerNormChoice.alongNorm
    have hpatches : ∑ j : Fin c₂.m,
        chartSobolevNormVec (c₂.patch j).region (k - 1) 2
          ((c₂.patch j).expr sv₂) = 0 := by
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun i _ => ?_
      have hsub : (c₂.patch j).region ⊆ {z : PlaneCoord | z 1 < L / 2 + 1} := fun z hz => by
        have hb := (abs_le.1 (hB₂ j z hz)).2
        show z 1 < L / 2 + 1; linarith
      have hae := ae_restrict_of_ae_restrict_of_subset hsub hsv₂_zero_lt
      exact chartSobolevNorm_eq_zero_of_ae_zero (hae.mono fun z hz => by
        simp [FloerPatch.expr, hz])
    have hfalse : floerTailNorm (k - 1) δ c₂.cut
        (m₂.stage.includeData.1.raw.tubeExpr false (c₂.tube false) sv₂) = 0 := by
      have hmp := reflect1Equiv.measurePreserving
      have hme := reflect1Equiv.toHomeomorph.measurableEmbedding
      have hmp_res := hmp.restrict_preimage_emb hme {z : PlaneCoord | z 1 < L / 2 + 1}
      have hsub : endStrip c₂.cut ⊆
          (reflect1Equiv : PlaneCoord → PlaneCoord) ⁻¹' {z : PlaneCoord | z 1 < L / 2 + 1} := by
        intro w hw
        show reflectAt false w 1 < L / 2 + 1
        have h1 : reflectAt false w 1 = -w 1 := by simp [reflectAt, planeDir]; ring
        rw [h1]; linarith [c₂.zero_le_cut, show c₂.cut < w 1 from hw]
      have hae := ae_restrict_of_ae_restrict_of_subset hsub
        (hmp_res.quasiMeasurePreserving.ae hsv₂_zero_lt)
      exact floerTailNorm_eq_zero_of_ae_zero (hae.mono fun w hw => by
        change sv₂ (reflectAt false w) = 0 at hw
        simp [FloerCylinderInput.tubeExpr, hw])
    have htrue : floerTailNorm (k - 1) δ c₂.cut
        (m₂.stage.includeData.1.raw.tubeExpr true (c₂.tube true) sv₂) =
        floerTailNorm (k - 1) δ c₂.cut f₂ := by
      cases hc₂_tube; rfl
    rw [hpatches, Fintype.sum_bool, htrue, hfalse]; ring
  have hlo2 : ∀ᵐ w ∂volume.restrict {w : PlaneCoord | c₂.cut < w 1 ∧ w 1 < L / 2 + 1},
      f₂ w = 0 := by
    have hsub : {w : PlaneCoord | c₂.cut < w 1 ∧ w 1 < L / 2 + 1} ⊆
        {z : PlaneCoord | z 1 < L / 2 + 1} := fun w hw => hw.2
    have hae := ae_restrict_of_ae_restrict_of_subset hsub hsv₂_zero_lt
    filter_upwards [hae] with w hw
    change mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (w 0 : FloerTime))
      (m₂.stage.map.outward true w) (sv₂ (reflectAt true w)) = 0
    rw [reflectAt_true, hw, map_zero]
  have hhi2 : ∀ᵐ w ∂volume.restrict {w : PlaneCoord | L + 1 < w 1}, f₂ w = 0 := by
    have hopen : IsOpen {w : PlaneCoord | L + 1 < w 1} :=
      isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
    filter_upwards [ae_restrict_mem hopen.measurableSet] with w hw
    have h1 : w 1 + -L = w 1 - L := by ring
    have hstep1 : floerStep (w 1 + -L) = 1 := by
      rw [h1]; exact floerStep_one_of_one_le (by linarith [show L + 1 < w 1 from hw])
    have hsv0 : sv₂ w = 0 := by
      rw [hsv₂_eq]; simp [split₂Dir1, hstep1]
    change mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (w 0 : FloerTime))
      (m₂.stage.map.outward true w) (sv₂ (reflectAt true w)) = 0
    rw [reflectAt_true, hsv0, map_zero]
  have hL_con2 : max 10 (max (2 * c₂.cut + 8) (max (2 * c₂.cut + 8) (2 * c₁.cut + 8))) ≤ L :=
    max_le hL10 (max_le (by linarith) (max_le (by linarith) (by linarith)))
  have htail2 := tail_ball_sum_contract ac hr_Icc hδ c₂.zero_le_cut c₂.zero_le_cut
    c₁.zero_le_cut hL_con2 hε_pos.le hCm_pos.le hf₂_tail hg₂_tail hg₁_tail hlo2 hhi2
    (by
      intro τ hτ idx hidx
      set w_m : ℝ := gridCenter ac L idx
      set s₀ : ℝ := w_m - L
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
      have hsub_g2 : ball !₂[τ, w_m] (r_fn τ / 4) ⊆ Tube.box (-1) 2 (L / 2) (L + 2) := by
        intro w hw
        have h0 : |w 0 - τ| < r_fn τ / 4 := by
          simpa [Real.dist_eq] using (coord_dist w !₂[τ, w_m] 0).trans_lt (mem_ball.1 hw)
        have h1 : |w 1 - w_m| < r_fn τ / 4 := by
          simpa [Real.dist_eq] using (coord_dist w !₂[τ, w_m] 1).trans_lt (mem_ball.1 hw)
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
          linarith [(abs_lt.1 h0).1, (abs_lt.1 h0).2, (abs_lt.1 h1).1, (abs_lt.1 h1).2,
            hτ_Icc.1, hτ_Icc.2, hr4.2]
      have hg2_box := box_enorm_le_exp_tail_pub hδ.le (by linarith) (by linarith)
        isOpen_ball hsub_g2 hg₂_tail
      have hsub_g1 : ball !₂[τ, 2 * L - w_m] (r_fn τ / 4) ⊆
          Tube.box (-1) 2 (L - 2) (3 * L / 2) := by
        intro w hw
        have h0 : |w 0 - τ| < r_fn τ / 4 := by
          simpa [Real.dist_eq] using (coord_dist w !₂[τ, 2 * L - w_m] 0).trans_lt (mem_ball.1 hw)
        have h1 : |w 1 - (2 * L - w_m)| < r_fn τ / 4 := by
          simpa [Real.dist_eq] using (coord_dist w !₂[τ, 2 * L - w_m] 1).trans_lt (mem_ball.1 hw)
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
          linarith [(abs_lt.1 h0).1, (abs_lt.1 h0).2, (abs_lt.1 h1).1, (abs_lt.1 h1).2,
            hτ_Icc.1, hτ_Icc.2, hr4.2]
      have hg1_box := box_enorm_le_exp_tail_pub hδ.le (by linarith) (by linarith)
        isOpen_ball hsub_g1 hg₁_tail
      have hg2_s0 : ∀ i : Fin A.n,
          IsChartSobolev (ball !₂[τ, s₀] (r_fn τ / 4)) k 2 (fun z => g₂ !₂[z 0, z 1 + L] i) ∧
          chartSobolevENorm (ball !₂[τ, s₀] (r_fn τ / 4)) k 2 (fun z => g₂ !₂[z 0, z 1 + L] i) =
            chartSobolevENorm (ball !₂[τ, w_m] (r_fn τ / 4)) k 2 (fun w => g₂ w i) := fun i => by
        have h := enorm_shift_ball (m := k) τ s₀ L (r_fn τ / 4) (g := fun w => g₂ w i)
        have hsL : s₀ + L = w_m := by dsimp only [s₀]; ring
        rw [hsL] at h
        exact h (hg2_box.1 i)
      have hg1_ref : ∀ i : Fin A.n,
          IsChartSobolev (ball !₂[τ, w_m] (r_fn τ / 4)) k 2
            (fun w => g₁ !₂[w 0, 2 * L - w 1] i) ∧
          chartSobolevENorm (ball !₂[τ, w_m] (r_fn τ / 4)) k 2
            (fun w => g₁ !₂[w 0, 2 * L - w 1] i) =
            chartSobolevENorm (ball !₂[τ, 2 * L - w_m] (r_fn τ / 4)) k 2 (fun w => g₁ w i) :=
        fun i => enorm_reflect1_shift_ball (m := k) τ w_m (2 * L) (r_fn τ / 4) (hg1_box.1 i)
      have hg1_s0 : ∀ i : Fin A.n,
          IsChartSobolev (ball !₂[τ, s₀] (r_fn τ / 4)) k 2 (fun z => g₁ !₂[z 0, L - z 1] i) ∧
          chartSobolevENorm (ball !₂[τ, s₀] (r_fn τ / 4)) k 2 (fun z => g₁ !₂[z 0, L - z 1] i) =
            chartSobolevENorm (ball !₂[τ, w_m] (r_fn τ / 4)) k 2
              (fun w => g₁ !₂[w 0, 2 * L - w 1] i) := fun i => by
        have h := enorm_reflect1_shift_ball (m := k) τ s₀ L (r_fn τ / 4) (g := fun w => g₁ w i)
        have hLs : L - s₀ = 2 * L - w_m := by dsimp only [s₀]; ring
        rw [hLs] at h
        have h' := h (hg1_box.1 i)
        exact ⟨h'.1, h'.2.trans (hg1_ref i).2.symm⟩
      let diffL : PlaneCoord → Fin A.n → ℝ := fun z =>
        Dlog A (z 0) (d.glued.stage.includeData.1.raw.liftMap z) (dd.η_opL z (planeDir 1)) -
        Dlog A (z 0) ((shiftInput m₁.stage.includeData.1.raw (-L)).liftMap z)
          (dd.η₁_cut z (planeDir 1))
      let diffR : PlaneCoord → Fin A.n → ℝ := fun z =>
        Dlog A (z 0) (d.glued.stage.includeData.1.raw.liftMap z) (dd.η_opR z (planeDir 1)) -
        Dlog A (z 0) ((shiftInput m₂.stage.includeData.1.raw L).liftMap z)
          (dd.η₂_cut z (planeDir 1))
      let term2 : PlaneCoord → Fin A.n → ℝ := fun w =>
        ((1 / 2 : ℝ) * deriv floerCut (w 1 - L / 2)) • g₁ !₂[w 0, 2 * L - w 1]
      have hdL_s0 := hdiffL_ball τ hτ s₀ hs₀_abs (fun i => (hg1_s0 i).1)
      have hdR_s0 := hdiffR_ball τ hτ s₀ hs₀_abs (fun i => (hg2_s0 i).1)
      have hfin_g2 : (∑ i : Fin A.n,
          chartSobolevENorm (ball !₂[τ, s₀] (r_fn τ / 4)) k 2
            (fun z => g₂ !₂[z 0, z 1 + L] i)) < ⊤ := by
        have heq : (∑ i : Fin A.n,
            chartSobolevENorm (ball !₂[τ, s₀] (r_fn τ / 4)) k 2
              (fun z => g₂ !₂[z 0, z 1 + L] i)) =
            ∑ i : Fin A.n, chartSobolevENorm (ball !₂[τ, w_m] (r_fn τ / 4)) k 2
              (fun w => g₂ w i) :=
          Finset.sum_congr rfl fun i _ => (hg2_s0 i).2
        rw [heq]
        exact lt_of_le_of_lt hg2_box.2 (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.natCast_ne_top _).lt_top
            (ENNReal.rpow_lt_top_of_nonneg (by positivity) (by norm_num)))
            ENNReal.ofReal_lt_top))
      have hfin_g1 : (∑ i : Fin A.n,
          chartSobolevENorm (ball !₂[τ, s₀] (r_fn τ / 4)) k 2
            (fun z => g₁ !₂[z 0, L - z 1] i)) < ⊤ := by
        have heq : (∑ i : Fin A.n,
            chartSobolevENorm (ball !₂[τ, s₀] (r_fn τ / 4)) k 2
              (fun z => g₁ !₂[z 0, L - z 1] i)) =
            ∑ i : Fin A.n, chartSobolevENorm (ball !₂[τ, 2 * L - w_m] (r_fn τ / 4)) k 2
              (fun w => g₁ w i) :=
          Finset.sum_congr rfl fun i _ => (hg1_s0 i).2.trans (hg1_ref i).2
        rw [heq]
        exact lt_of_le_of_lt hg1_box.2 (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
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
      have hdR_wm : ∀ j : Fin A.n,
          IsChartSobolev (ball !₂[τ, w_m] (r_fn τ / 8)) (k - 1) 2
            (fun w => diffR !₂[w 0, w 1 + (-L)] j) ∧
          chartSobolevENorm (ball !₂[τ, w_m] (r_fn τ / 8)) (k - 1) 2
            (fun w => diffR !₂[w 0, w 1 + (-L)] j) =
            chartSobolevENorm (ball !₂[τ, s₀] (r_fn τ / 8)) (k - 1) 2
              (fun z => diffR z j) := fun j => by
        have h := enorm_shift_ball (m := k - 1) τ w_m (-L) (r_fn τ / 8)
          (g := fun z => diffR z j)
        have hwL : w_m + (-L) = s₀ := by dsimp only [s₀]; ring
        rw [hwL] at h
        exact h (hdR_sob j)
      have hdL_wm : ∀ j : Fin A.n,
          IsChartSobolev (ball !₂[τ, w_m] (r_fn τ / 8)) (k - 1) 2
            (fun w => diffL !₂[w 0, w 1 + (-L)] j) ∧
          chartSobolevENorm (ball !₂[τ, w_m] (r_fn τ / 8)) (k - 1) 2
            (fun w => diffL !₂[w 0, w 1 + (-L)] j) =
            chartSobolevENorm (ball !₂[τ, s₀] (r_fn τ / 8)) (k - 1) 2
              (fun z => diffL z j) := fun j => by
        have h := enorm_shift_ball (m := k - 1) τ w_m (-L) (r_fn τ / 8)
          (g := fun z => diffL z j)
        have hwL : w_m + (-L) = s₀ := by dsimp only [s₀]; ring
        rw [hwL] at h
        exact h (hdL_sob j)
      have hg1_ref_km1 : ∀ j : Fin A.n,
          IsChartSobolev (ball !₂[τ, w_m] (r_fn τ / 8)) (k - 1) 2
            (fun w => g₁ !₂[w 0, 2 * L - w 1] j) ∧
          chartSobolevENorm (ball !₂[τ, w_m] (r_fn τ / 8)) (k - 1) 2
            (fun w => g₁ !₂[w 0, 2 * L - w 1] j) ≤
            chartSobolevENorm (ball !₂[τ, w_m] (r_fn τ / 4)) k 2
              (fun w => g₁ !₂[w 0, 2 * L - w 1] j) := fun j => by
        have hle_m : chartSobolevENorm (ball !₂[τ, w_m] (r_fn τ / 8)) (k - 1) 2
            (fun w => g₁ !₂[w 0, 2 * L - w 1] j) ≤
            chartSobolevENorm (ball !₂[τ, w_m] (r_fn τ / 4)) k 2
              (fun w => g₁ !₂[w 0, 2 * L - w 1] j) :=
          (FloerLinearization.Continuity.Norms.TgtPatch.enorm_mono (Nat.sub_le k 1) _).trans
            (FloerLinearization.Continuity.Norms.TgtPatch.enorm_res isOpen_ball isOpen_ball
              (ball_subset_ball (by linarith [hr4.1])) (hg1_ref j).1)
        have hfin_j : chartSobolevENorm (ball !₂[τ, w_m] (r_fn τ / 4)) k 2
            (fun w => g₁ !₂[w 0, 2 * L - w 1] j) < ⊤ := by
          have hle := Finset.single_le_sum (f := fun i : Fin A.n =>
            chartSobolevENorm (ball !₂[τ, s₀] (r_fn τ / 4)) k 2
              (fun z => g₁ !₂[z 0, L - z 1] i))
            (fun _ _ => zero_le _) (Finset.mem_univ j)
          dsimp only at hle
          rw [(hg1_s0 j).2] at hle
          exact lt_of_le_of_lt hle hfin_g1
        exact ⟨isChartSobolev_of_enorm_lt_top (lt_of_le_of_lt hle_m hfin_j), hle_m⟩
      have hterm2_mult : ∀ j : Fin A.n,
          IsChartSobolev (ball !₂[τ, w_m] (r_fn τ / 8)) (k - 1) 2 (fun w => term2 w j) ∧
          chartSobolevENorm (ball !₂[τ, w_m] (r_fn τ / 8)) (k - 1) 2 (fun w => term2 w j) ≤
            if w_m ≤ L / 2 + 3 then
              ENNReal.ofReal C_dcut_mult *
                chartSobolevENorm (ball !₂[τ, w_m] (r_fn τ / 4)) k 2
                  (fun w => g₁ !₂[w 0, 2 * L - w 1] j)
            else 0 := fun j => by
        have hm := chartSobolevENorm_mul_axial_le isOpen_ball
          (a := fun s => (1 / 2 : ℝ) * deriv floerCut (s - L / 2))
          (by
            have h1 : (fun s : ℝ => (1 / 2 : ℝ) * deriv floerCut (s - L / 2)) =
                fun s => (fun t => (1 / 2 : ℝ) * deriv floerCut t) (s + -(L / 2)) := by
              funext s; ring_nf
            rw [h1]
            exact hcd_dcut.comp (contDiff_id.add contDiff_const))
          hMdcut_nn
          (fun m' hm' t => by
            have h1 : (fun s : ℝ => (1 / 2 : ℝ) * deriv floerCut (s - L / 2)) =
                fun s => (fun u => (1 / 2 : ℝ) * deriv floerCut u) (s + -(L / 2)) := by
              funext s; ring_nf
            rw [h1, iteratedDeriv_comp_add_const (fun u => (1 / 2 : ℝ) * deriv floerCut u) (-(L / 2))]
            exact hMdcut m' hm' (t + -(L / 2)))
          (hg1_ref_km1 j).1
        refine ⟨hm.1, ?_⟩
        split_ifs with hwm3
        · exact hm.2.trans (mul_le_mul_left' (hg1_ref_km1 j).2 _)
        · push_neg at hwm3
          have hzero : (fun w => term2 w j) =ᵐ[volume.restrict (ball !₂[τ, w_m] (r_fn τ / 8))]
              fun _ => (0 : ℝ) := by
            filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with w hw
            have h1 : |w 1 - w_m| < r_fn τ / 8 := by
              simpa [Real.dist_eq] using (coord_dist w !₂[τ, w_m] 1).trans_lt (mem_ball.1 hw)
            have hgt2 : 2 < w 1 - L / 2 := by linarith [(abs_lt.1 h1).1, hr4.2]
            have hev : floerCut =ᶠ[𝓝 (w 1 - L / 2)] fun _ => (1 : ℝ) :=
              Filter.eventually_of_mem (Ioi_mem_nhds hgt2) (fun t ht => floerCut_one_of_two_le ht.le)
            simp [term2, hev.deriv_eq, deriv_const]
          rw [chartSobolevENorm_zero_of_ae hzero]
      have hf2_ae : ∀ᵐ w ∂volume.restrict (ball !₂[τ, w_m] (r_fn τ / 8)),
          f₂ w = (1 - floerStep (w 1 - L)) •
            (diffR !₂[w 0, w 1 + (-L)] + diffL !₂[w 0, w 1 + (-L)] + term2 w) := by
        let φ : PlaneCoord → PlaneCoord := fun w => w + !₂[0, -L]
        have hmp : MeasurePreserving φ volume volume :=
          measurePreserving_add_right volume !₂[0, -L]
        have hme : MeasurableEmbedding φ :=
          (Homeomorph.addRight !₂[0, -L]).measurableEmbedding
        have hmp_res := hmp.restrict_preimage_emb hme {z : PlaneCoord | |z 1| < L / 2}
        have hsub : ball !₂[τ, w_m] (r_fn τ / 8) ⊆ φ ⁻¹' {z : PlaneCoord | |z 1| < L / 2} := by
          intro w hw
          have h1 : |w 1 - w_m| < r_fn τ / 8 := by
            simpa [Real.dist_eq] using (coord_dist w !₂[τ, w_m] 1).trans_lt (mem_ball.1 hw)
          have hφ1 : (φ w) 1 = w 1 - L := by simp [φ]; ring
          show |(φ w) 1| < L / 2
          rw [hφ1, abs_lt]
          constructor <;> linarith [(abs_lt.1 h1).1, (abs_lt.1 h1).2, hr4.2]
        have hae := ae_restrict_of_ae_restrict_of_subset hsub
          (hmp_res.quasiMeasurePreserving.ae dd.interior_decomp)
        filter_upwards [hae, ae_restrict_mem isOpen_ball.measurableSet] with w hw_dec hw_ball
        have hφ_eq : φ w = !₂[w 0, w 1 + (-L)] := by
          ext i; fin_cases i <;> simp [φ]
        have hφ0 : (φ w) 0 = w 0 := by rw [hφ_eq]; simp
        have hφ1 : (φ w) 1 = w 1 - L := by rw [hφ_eq]; simp; ring
        have hstep_f2 : f₂ w = (1 - floerStep (w 1 - L)) •
            Dlog A (w 0) (d.glued.stage.map.outward true (φ w))
              (dd.η_err (φ w) (planeDir 1)) := by
          change mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (w 0 : FloerTime))
            (m₂.stage.map.outward true w) (sv₂ (reflectAt true w)) = _
          rw [reflectAt_true, hsv₂_eq]
          dsimp only [split₂Dir1]
          change mfderiv T.I 𝓘(ℝ, Fin A.n → ℝ) (A.log (w 0 : FloerTime))
            (m₂.stage.map.outward true w)
            ((1 - floerStep ((φ w) 1)) •
              if (φ w) 1 ≤ -1 then dd.η_err (φ w) (planeDir 1)
              else tubeTransport A (w 0 : FloerTime)
                (d.glued.stage.map.outward true (φ w))
                (m₂.stage.map.outward true w)
                (dd.η_err (φ w) (planeDir 1))) = _
          rw [_root_.map_smul, hφ1]
          by_cases h1 : w 1 - L ≤ -1
          · rw [if_pos h1]
            have hpt : m₂.stage.map.outward true w = d.glued.stage.map.outward true (φ w) := by
              have hgl := hd.2.2.2.2.2.2.1 (w 0 : FloerTime) (w 1 - L) h1
              change m₂.stage.map.u ((w 0 : FloerTime), w 1) =
                d.glued.stage.map.u (((φ w) 0 : FloerTime), (φ w) 1)
              rw [hφ0, hφ1, hgl]; congr 2; ring
            rw [hpt]; rfl
          · rw [if_neg h1]
            by_cases hpos1 : 1 ≤ w 1 - L
            · rw [floerStep_one_of_one_le hpos1, sub_self, zero_smul, zero_smul]
            · push_neg at h1 hpos1
              have habs3 : |(φ w) 1| ≤ 3 := by rw [hφ1, abs_le]; constructor <;> linarith
              have ht3 := htube3 (φ w) habs3
              have hx_mem : d.glued.stage.map.outward true (φ w) ∈ A.image (w 0 : FloerTime) := by
                simpa [FloerCylinderMap.outward, hφ0] using ht3.2.2
              have hy_mem : m₂.stage.map.outward true w ∈ A.image (w 0 : FloerTime) := by
                have h := ht3.2.1
                rw [hφ0, hφ1] at h
                have hadd : w 1 - L + L = w 1 := by ring
                simpa [FloerCylinderMap.outward, hadd] using h
              rw [dlog_tubeTransport A (w 0 : FloerTime) hx_mem hy_mem]
              rfl
        have hdec : Dlog A ((φ w) 0) (d.glued.stage.map.outward true (φ w))
            (dd.η_err (φ w) (planeDir 1)) =
            (Dlog A ((φ w) 0) (d.glued.stage.map.outward true (φ w)) (dd.η_opL (φ w) (planeDir 1)) -
             Dlog A ((φ w) 0) ((shiftInput m₁.stage.includeData.1.raw (-L)).liftMap (φ w))
               (dd.η₁_cut (φ w) (planeDir 1))) +
            ((1 / 2 : ℝ) * deriv floerCut ((φ w) 1 + L / 2)) •
              Dlog A ((φ w) 0) (m₁.stage.map.outward true (φ w + !₂[0, -L]))
                (dd.ξ₁ (φ w + !₂[0, -L])) +
            (Dlog A ((φ w) 0) (d.glued.stage.map.outward true (φ w)) (dd.η_opR (φ w) (planeDir 1)) -
             Dlog A ((φ w) 0) ((shiftInput m₂.stage.includeData.1.raw L).liftMap (φ w))
               (dd.η₂_cut (φ w) (planeDir 1))) +
            (-(1 / 2 : ℝ) * deriv floerCut (-((φ w) 1) + L / 2)) •
              Dlog A ((φ w) 0) (m₂.stage.map.outward true (φ w + !₂[0, L]))
                (dd.ξ₂ (φ w + !₂[0, L])) := hw_dec
        rw [hstep_f2, ← hφ0, hdec]
        by_cases hpos1 : 1 ≤ w 1 - L
        · rw [floerStep_one_of_one_le hpos1, sub_self, zero_smul, zero_smul]
        · push_neg at hpos1
          have hgt2 : 2 < -((φ w) 1) + L / 2 := by rw [hφ1]; linarith
          have hev : floerCut =ᶠ[𝓝 (-((φ w) 1) + L / 2)] fun _ => (1 : ℝ) :=
            Filter.eventually_of_mem (Ioi_mem_nhds hgt2) (fun t ht => floerCut_one_of_two_le ht.le)
          rw [hev.deriv_eq, deriv_const, mul_zero, zero_smul, add_zero]
          congr 1
          have ht2 : ((1 / 2 : ℝ) * deriv floerCut ((φ w) 1 + L / 2)) •
              Dlog A ((φ w) 0) (m₁.stage.map.outward true (φ w + !₂[0, -L]))
                (dd.ξ₁ (φ w + !₂[0, -L])) = term2 w := by
            have harg : (φ w) 1 + L / 2 = w 1 - L / 2 := by rw [hφ1]; ring
            have hpt2 : φ w + !₂[0, -L] = reflectAt false !₂[w 0, 2 * L - w 1] := by
              ext i; fin_cases i <;> simp [hφ_eq, reflectAt, planeDir] <;> ring
            rw [harg, hφ0]
            congr 1
            have h0 : (!₂[w 0, 2 * L - w 1] : PlaneCoord) 0 = w 0 := by simp
            unfold g₁ FloerCylinderInput.tubeExpr
            rw [hpt2, FloerLinearization.Continuity.Norms.TgtTail.outward_refl, h0]
            rfl
          rw [ht2, hφ_eq]
          change diffL !₂[w 0, w 1 + (-L)] + term2 w + diffR !₂[w 0, w 1 + (-L)] =
            diffR !₂[w 0, w 1 + (-L)] + diffL !₂[w 0, w 1 + (-L)] + term2 w
          abel
      have hcoord : ∀ j : Fin A.n,
          chartSobolevENorm (ball !₂[τ, w_m] (r_fn τ / 8)) (k - 1) 2 (fun w => f₂ w j) ≤
          ENNReal.ofReal C_st_mult *
            (chartSobolevENorm (ball !₂[τ, s₀] (r_fn τ / 8)) (k - 1) 2 (fun z => diffR z j) +
             chartSobolevENorm (ball !₂[τ, s₀] (r_fn τ / 8)) (k - 1) 2 (fun z => diffL z j) +
             (if w_m ≤ L / 2 + 3 then
                ENNReal.ofReal C_dcut_mult *
                  chartSobolevENorm (ball !₂[τ, w_m] (r_fn τ / 4)) k 2
                    (fun w => g₁ !₂[w 0, 2 * L - w 1] j)
              else 0)) := by
        intro j
        rw [chartSobolevENorm_congr_ae (hf2_ae.mono fun w hw => congrFun hw j)]
        have hsum_sob : IsChartSobolev (ball !₂[τ, w_m] (r_fn τ / 8)) (k - 1) 2
            (fun w => diffR !₂[w 0, w 1 + (-L)] j + diffL !₂[w 0, w 1 + (-L)] j + term2 w j) :=
          FloerLinearization.Continuity.Norms.TgtPatch.sob_add isOpen_ball
            (FloerLinearization.Continuity.Norms.TgtPatch.sob_add isOpen_ball (hdR_wm j).1 (hdL_wm j).1)
            (hterm2_mult j).1
        have hst := (chartSobolevENorm_mul_axial_le isOpen_ball
          (a := fun s => 1 - floerStep (s - L))
          (contDiff_const.sub (contDiff_floerStep.comp (contDiff_id.sub contDiff_const)))
          (le_trans hMst2_nn (le_max_right M_st M_st2))
          (fun m' hm' t => by
            have hfn : (fun s : ℝ => 1 - floerStep (s - L)) =
                fun s => (fun u => 1 - floerStep u) (s + (-L)) := by
              funext s; ring_nf
            rw [hfn, iteratedDeriv_comp_add_const (fun u => 1 - floerStep u) (-L)]
            exact (hMst2 m' hm' (t + (-L))).trans (le_max_right M_st M_st2))
          hsum_sob).2
        refine hst.trans (mul_le_mul_left' ?_ _)
        have hadd1 := FloerLinearization.Continuity.Norms.TgtPatch.enorm_add isOpen_ball
          (FloerLinearization.Continuity.Norms.TgtPatch.sob_add isOpen_ball (hdR_wm j).1 (hdL_wm j).1)
          (hterm2_mult j).1
        have hadd2 := FloerLinearization.Continuity.Norms.TgtPatch.enorm_add isOpen_ball
          (hdR_wm j).1 (hdL_wm j).1
        refine hadd1.trans (add_le_add (hadd2.trans ?_) (hterm2_mult j).2)
        rw [(hdR_wm j).2, (hdL_wm j).2]
      calc
        (∑ j : Fin A.n,
            chartSobolevENorm (ball !₂[τ, w_m] (r_fn τ / 8)) (k - 1) 2 (fun w => f₂ w j))
          ≤ ∑ j : Fin A.n, ENNReal.ofReal C_st_mult *
              (chartSobolevENorm (ball !₂[τ, s₀] (r_fn τ / 8)) (k - 1) 2 (fun z => diffR z j) +
               chartSobolevENorm (ball !₂[τ, s₀] (r_fn τ / 8)) (k - 1) 2 (fun z => diffL z j) +
               (if w_m ≤ L / 2 + 3 then
                  ENNReal.ofReal C_dcut_mult *
                    chartSobolevENorm (ball !₂[τ, w_m] (r_fn τ / 4)) k 2
                      (fun w => g₁ !₂[w 0, 2 * L - w 1] j)
                else 0)) := Finset.sum_le_sum fun j _ => hcoord j
        _ = ENNReal.ofReal C_st_mult *
              ((∑ j : Fin A.n, chartSobolevENorm (ball !₂[τ, s₀] (r_fn τ / 8)) (k - 1) 2
                  (fun z => diffR z j)) +
               (∑ j : Fin A.n, chartSobolevENorm (ball !₂[τ, s₀] (r_fn τ / 8)) (k - 1) 2
                  (fun z => diffL z j)) +
               (if w_m ≤ L / 2 + 3 then
                  ENNReal.ofReal C_dcut_mult *
                    ∑ j : Fin A.n, chartSobolevENorm (ball !₂[τ, w_m] (r_fn τ / 4)) k 2
                      (fun w => g₁ !₂[w 0, 2 * L - w 1] j)
                else 0)) := by
              rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
              congr 2; split_ifs <;> simp [Finset.mul_sum]
        _ ≤ ENNReal.ofReal C_st_mult *
              (ENNReal.ofReal ε * ENNReal.ofReal C_cut_mult *
                (∑ i : Fin A.n, chartSobolevENorm (ball !₂[τ, w_m] (r_fn τ / 4)) k 2
                  (fun w => g₂ w i)) +
               ENNReal.ofReal ε * ENNReal.ofReal C_cut_mult *
                (∑ i : Fin A.n, chartSobolevENorm (ball !₂[τ, w_m] (r_fn τ / 4)) k 2
                  (fun w => g₁ !₂[w 0, 2 * L - w 1] i)) +
               (if w_m ≤ L / 2 + 3 then
                  ENNReal.ofReal C_dcut_mult *
                    ∑ j : Fin A.n, chartSobolevENorm (ball !₂[τ, w_m] (r_fn τ / 4)) k 2
                      (fun w => g₁ !₂[w 0, 2 * L - w 1] j)
                else 0)) := by
              refine mul_le_mul_left' (add_le_add (add_le_add ?_ ?_) le_rfl) _
              · refine hdR_s0.trans (mul_le_mul_left' ?_ _)
                exact Finset.sum_le_sum fun i _ => (hg2_s0 i).2.le
              · refine hdL_s0.trans (mul_le_mul_left' ?_ _)
                exact Finset.sum_le_sum fun i _ => (hg1_s0 i).2.le
        _ ≤ ENNReal.ofReal C_m *
              (ENNReal.ofReal ε *
                (∑ i : Fin A.n, chartSobolevENorm (ball !₂[τ, w_m] (r_fn τ / 4)) k 2
                  (fun w => g₂ w i)) +
               ENNReal.ofReal ε *
                (∑ i : Fin A.n, chartSobolevENorm (ball !₂[τ, w_m] (r_fn τ / 4)) k 2
                  (fun w => g₁ !₂[w 0, 2 * L - w 1] i)) +
               (if w_m ≤ L / 2 + 3 then
                  (∑ i : Fin A.n, chartSobolevENorm (ball !₂[τ, w_m] (r_fn τ / 4)) k 2
                    (fun w => g₁ !₂[w 0, 2 * L - w 1] i))
                else 0)) := by
              have hCst_nn : 0 ≤ C_st_mult := by
                dsimp only [C_st_mult]
                exact mul_nonneg (by positivity) (le_trans hMst2_nn (le_max_right _ _))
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
                        (fun w => g₂ w i))
                    = (ENNReal.ofReal C_st_mult * ENNReal.ofReal C_cut_mult) *
                        (ENNReal.ofReal ε *
                          ∑ i : Fin A.n, chartSobolevENorm (ball !₂[τ, w_m] (r_fn τ / 4)) k 2
                            (fun w => g₂ w i)) := by ring
                  _ ≤ ENNReal.ofReal C_m * (ENNReal.ofReal ε *
                        ∑ i : Fin A.n, chartSobolevENorm (ball !₂[τ, w_m] (r_fn τ / 4)) k 2
                          (fun w => g₂ w i)) := mul_le_mul_right' hle_cut _
              · calc
                  ENNReal.ofReal C_st_mult * (ENNReal.ofReal ε * ENNReal.ofReal C_cut_mult *
                      ∑ i : Fin A.n, chartSobolevENorm (ball !₂[τ, w_m] (r_fn τ / 4)) k 2
                        (fun w => g₁ !₂[w 0, 2 * L - w 1] i))
                    = (ENNReal.ofReal C_st_mult * ENNReal.ofReal C_cut_mult) *
                        (ENNReal.ofReal ε *
                          ∑ i : Fin A.n, chartSobolevENorm (ball !₂[τ, w_m] (r_fn τ / 4)) k 2
                            (fun w => g₁ !₂[w 0, 2 * L - w 1] i)) := by ring
                  _ ≤ ENNReal.ofReal C_m * (ENNReal.ofReal ε *
                        ∑ i : Fin A.n, chartSobolevENorm (ball !₂[τ, w_m] (r_fn τ / 4)) k 2
                          (fun w => g₁ !₂[w 0, 2 * L - w 1] i)) := mul_le_mul_right' hle_cut _
              · split_ifs
                · rw [← mul_assoc]
                  exact mul_le_mul_right' hle_dcut _
                · simp)
  calc
    ‖ts.S₂ err‖ ≤ K_t2 * c₂.alongNorm (k - 1) δ sv₂ := hle2
    _ = K_t2 * floerTailNorm (k - 1) δ c₂.cut f₂ := by rw [halong2]
    _ ≤ K_t2 * (C_univ * (ε * floerTailNorm k δ c₂.cut g₂ +
          (ε + Real.exp (-(δ * L))) * floerTailNorm k δ c₁.cut g₁)) :=
        mul_le_mul_of_nonneg_left htail2 hKt2_pos.le
    _ = K_t2 * C_univ * (ε * floerTailNorm k δ c₂.cut g₂ +
          (ε + Real.exp (-(δ * L))) * floerTailNorm k δ c₁.cut g₁) := by ring

end S2Bound

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvContract

end
