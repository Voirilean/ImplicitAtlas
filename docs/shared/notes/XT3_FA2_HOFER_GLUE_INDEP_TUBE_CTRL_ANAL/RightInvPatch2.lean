import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal.RightInvPatch2Neck
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal.RightInvPatch2Op
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal.RightInvPatch2Tail

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 250000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal

open MeasureTheory Set Filter Topology
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Geom
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open scoped ENNReal ContDiff

section Patch2

variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}

/-- Half-2 patched approximate right inverse `Q₂_raw : m₂.W →L[ℝ] d₁.glued.W` with uniform
`W_L`-norm bound and uniform defect bound. -/
theorem exists_patch2_right_inv
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ)
    (hm : m₁.stage.path.matches m₂.stage.path)
    (A₁ A₂ : FloerTube q) (C₁ : FloerCompactStabilization m₁) (C₂ : FloerCompactStabilization m₂)
    (I : AuxInnerProduct (C₁.n + C₂.n))
    (S_q : ConstOrbitSetup m₁ A₁) (G : FixedGluingConstants m₁ m₂ A₁ S_q)
    (P : TubeDeformThreshold m₁ m₂ A₁ A₂)
    (Q₁ : EndTailThreshold m₁ A₁) (Q₂ : PosEndTailThreshold m₂ A₁)
    (B : PatchCutBounds k) (R_stab : ℝ) (hR_stab0 : 0 ≤ R_stab)
    (hC₂_rad : ∀ c₂ : Aux C₂.n, ∃ η₂, m₂.tgt.rel (C₂.L c₂) η₂ ∧ ∀ z : PlaneCoord, R_stab ≤ |z 1| → η₂ z = 0) :
    ∃ (C_Q2 C_err2 C_cut2 : ℝ), 0 < C_Q2 ∧ 0 < C_err2 ∧ 0 < C_cut2 ∧
      ∀ (L : ℝ) (hL_nd : neckDeformMinL P ≤ L)
        (hL_R : (max m₁.R m₂.R : ℝ) ≤ L / 2 - 4)
        (hL_tail : max (max Q₁.N Q₂.N) (G.M_all + 8) ≤ L / 2 - 4)
        (hL_stab : R_stab + 4 ≤ L / 2 - 4)
        (hUq_def : ∀ τ : unitInterval, neckDeformStage P L hL_nd τ ∈ G.V_iso)
        (hUq_t1 : tail1Stage Q₁ (L / 2 - 4)
          (max_le ((le_max_left _ _).trans ((le_max_left _ _).trans hL_tail))
            (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)])) ∈ G.V_iso)
        (hUq_t2 : tail2Stage m₁ Q₂ (L / 2 - 4)
          (max_le ((le_max_right _ _).trans ((le_max_left _ _).trans hL_tail))
            (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)])) ∈ G.V_iso)
        (qf : QFactoredDeformFamily m₁ m₂ hm A₁ A₂ S_q P L hL_nd
          (fun τ => (G.hV_iso _ (hUq_def τ)).choose))
        (D : GluedSplitData m₁ m₂ hm A₁ A₂ S_q G P Q₁ Q₂ L hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf),
        ∃ Q₂_raw : m₂.W →L[ℝ] qf.F₀.d₁.glued.W,
          (∀ w₂ : m₂.W, ‖D.splitW (Q₂_raw w₂)‖ ≤ C_Q2 * ‖w₂‖) ∧
          (∀ (S₁ : FloerStabilization qf.F₀.d₁) (hM₁ : S₁.Matches C₁ C₂ I)
            (y₂ : m₂.Y) (η_y2 : PlaneCoord → (PlaneCoord →L[ℝ] T.E)),
            m₂.tgt.rel y₂ η_y2 → (∀ z' : PlaneCoord, L + 1 ≤ z' 1 → η_y2 z' = 0) →
            ∀ (a₂ : Aux C₂.n) (w₂ : m₂.W), C₂.L a₂ + m₂.op w₂ = y₂ →
            let xq0 : S_q.Uq := ⟨(neckDeformStage P L hL_nd 0).includeData, (G.hV_iso _ (hUq_def 0)).choose⟩
            let xt1 : S_q.Uq := ⟨(tail1Stage Q₁ (L / 2 - 4)
              (max_le ((le_max_left _ _).trans ((le_max_left _ _).trans hL_tail))
                (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)]))).includeData,
              (G.hV_iso _ hUq_t1).choose⟩
            let xt2 : S_q.Uq := ⟨(tail2Stage m₁ Q₂ (L / 2 - 4)
              (max_le ((le_max_right _ _).trans ((le_max_left _ _).trans hL_tail))
                (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)]))).includeData,
              (G.hV_iso _ hUq_t2).choose⟩
            let xsq : S_q.Uq := ⟨S_q.sq.includeData, S_q.hsq_Uq⟩
            let ε_op : ℝ :=
              ‖S_q.g.toTrivialization.pull S_q.D xq0 - S_q.g.toTrivialization.pull S_q.D xsq‖ +
              ‖S_q.g.toTrivialization.pull S_q.D xt1 - S_q.g.toTrivialization.pull S_q.D xsq‖ +
              ‖S_q.g.toTrivialization.pull S_q.D xt2 - S_q.g.toTrivialization.pull S_q.D xsq‖
            ‖D.splitY (qf.F₀.d₁.glued.op (Q₂_raw w₂) +
                S₁.L₃ (matchAuxJoin S₁ hM₁ (0, a₂)) - D.glueY (0, y₂))‖ ≤
              (C_err2 * ε_op + C_cut2 * Real.exp (-δ * L)) * ‖w₂‖) := by
  have hδ : 0 < δ := m₁.stage.small.2.1
  obtain ⟨M_wb, hMwb_nn, hwb_bd⟩ := exists_winBumpNeg_deriv_bound k
  let M_chi : ℝ := (2 ^ k : ℝ) * B.M_step ^ 2
  let M_bump : ℝ := (2 ^ k : ℝ) * B.M_unit ^ 2
  let M_sn17 : ℝ := (2 ^ k : ℝ) * (max B.M_step B.M_n17) ^ 2
  have hMchi_nn : 0 ≤ M_chi := by dsimp [M_chi]; positivity
  have hMbump_nn : 0 ≤ M_bump := by dsimp [M_bump]; positivity
  have hMsn17_nn : 0 ≤ M_sn17 := by dsimp [M_sn17]; positivity
  have hMstep_nn : 0 ≤ B.M_step := by linarith only [B.hM_step]
  have hMnb2_nn : 0 ≤ B.M_nb2 := by linarith only [B.hM_nb2]
  have hMn17_nn : 0 ≤ B.M_n17 := by linarith only [B.hM_n17]
  let C_u2 : ℝ := axisMultConst k B.M_step
  let C_u1 : ℝ := G.C_eq * G.C_iso * G.C_eq * Real.exp (4 * δ) * G.C_iso * G.C_eq * axisMultConst k M_chi
  let C_Q2 : ℝ := max C_u1 C_u2 + 1
  let C_vn : ℝ := G.C_iso * G.C_eq * axisMultConst k B.M_nb2
  let C_zne : ℝ := (G.C_a₀ * axisMultConst (k - 1) B.M_nb2 * G.C_a₀ * Real.exp (δ * G.a₀) + 1) * C_vn
  let C_c2 : ℝ := G.C_eq * G.C_iso * axisMultConst (k - 1) M_sn17 * C_zne
  let C_1A : ℝ := G.C_eq * G.C_iso * axisMultConst (k - 1) M_sn17 * G.C_eq * Real.exp (6 * δ) *
    axisMultConst (k - 1) B.M_nb2 * C_zne
  let C_vt : ℝ := G.C_iso * G.C_eq * axisMultConst k M_bump
  let C_1B1 : ℝ := G.C_eq * G.C_iso * axisMultConst (k - 1) M_sn17 *
    (G.C_eq * Real.exp (4 * δ) + G.C_eq * Real.exp (4 * δ) * axisMultConst (k - 1) M_bump) * C_vt
  let C_win : ℝ := G.C_eq * G.C_iso * G.C_eq * Real.exp (6 * δ) * axisMultConst k M_wb * C_vt
  let C_comm : ℝ := ‖m₁.op‖ * (axisMultConst k B.M_step + axisMultConst (k - 1) B.M_step)
  let C_cut2 : ℝ := axisMultConst (k - 1) B.M_n17 * C_comm * C_win + 1
  let C_err2 : ℝ := max C_c2 (C_1A + C_1B1) + 1
  have hCQ2_pos : 0 < C_Q2 := by
    have h1 : 0 ≤ C_u2 := axisMultConst_nonneg k hMstep_nn
    have h2 : 0 ≤ max C_u1 C_u2 := le_trans h1 (le_max_right _ _)
    dsimp [C_Q2]; linarith only [h2]
  have hCerr2_pos : 0 < C_err2 := by
    have h1 : 0 ≤ C_c2 := by
      have := G.hC_eq_pos; have := G.hC_iso_pos; have := G.hC_a₀_pos
      have := axisMultConst_nonneg k hMnb2_nn
      have := axisMultConst_nonneg (k - 1) hMnb2_nn
      have := axisMultConst_nonneg (k - 1) hMsn17_nn
      dsimp [C_c2, C_zne, C_vn]; positivity
    dsimp [C_err2]; linarith only [h1, le_max_left C_c2 (C_1A + C_1B1)]
  have hCcut2_pos : 0 < C_cut2 := by
    have h1 : 0 ≤ C_win := by
      have := G.hC_eq_pos; have := G.hC_iso_pos
      have := axisMultConst_nonneg k hMwb_nn
      have := axisMultConst_nonneg k hMbump_nn
      dsimp [C_win, C_vt]; positivity
    have h2 : 0 ≤ C_comm := by
      have := axisMultConst_nonneg k hMstep_nn
      have := axisMultConst_nonneg (k - 1) hMstep_nn
      dsimp [C_comm]; positivity
    have h3 : 0 ≤ axisMultConst (k - 1) B.M_n17 := axisMultConst_nonneg (k - 1) hMn17_nn
    have hprod : 0 ≤ axisMultConst (k - 1) B.M_n17 * C_comm * C_win := mul_nonneg (mul_nonneg h3 h2) h1
    dsimp [C_cut2]; linarith only [hprod]
  refine ⟨C_Q2, C_err2, C_cut2, hCQ2_pos, hCerr2_pos, hCcut2_pos, ?_⟩
  intro L hL_nd hL_R hL_tail hL_stab hUq_def hUq_t1 hUq_t2 qf D
  have hR_half_1 : max Q₁.N 1 ≤ L / 2 - 4 :=
    max_le ((le_max_left _ _).trans ((le_max_left _ _).trans hL_tail))
      (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)])
  have hR_half_2 : max Q₂.N 1 ≤ L / 2 - 4 :=
    max_le ((le_max_right _ _).trans ((le_max_left _ _).trans hL_tail))
      (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)])
  let d₁ := qf.F₀.d₁
  let xq0 : S_q.Uq := ⟨(neckDeformStage P L hL_nd 0).includeData, (G.hV_iso _ (hUq_def 0)).choose⟩
  let xt1 : S_q.Uq := ⟨(tail1Stage Q₁ (L / 2 - 4) hR_half_1).includeData, (G.hV_iso _ hUq_t1).choose⟩
  let xt2 : S_q.Uq := ⟨(tail2Stage m₁ Q₂ (L / 2 - 4) hR_half_2).includeData, (G.hV_iso _ hUq_t2).choose⟩
  let xsq : S_q.Uq := ⟨S_q.sq.includeData, S_q.hsq_Uq⟩
  have hpre := qf.F₀.preglue₁
  have hu_d1_m2 : ∀ y : PlaneCoord, y 1 < -1 →
      m₂.stage.map.outward true (y + L • planeDir 1) = d₁.glued.stage.map.outward true y := fun y hy => by
    change m₂.stage.map.u (((y + L • planeDir 1) 0 : FloerTime), (y + L • planeDir 1) 1) =
      d₁.glued.stage.map.u ((y 0 : FloerTime), y 1)
    have h0 : (y + L • planeDir 1) 0 = y 0 := by simp [planeDir]
    have h1 : (y + L • planeDir 1) 1 = y 1 + L := by simp [planeDir]
    rw [h0, h1]; exact (hpre.2.2.2.2.2.2.1 (y 0 : FloerTime) (y 1) hy.le).symm
  have hHJ_d1_m2 : ∀ s : ℝ, s < -1 →
      d₁.glued.stage.path.H s = m₂.stage.path.H (s + L) ∧
      d₁.glued.stage.path.J s = m₂.stage.path.J (s + L) := fun s hs => hpre.2.2.2.2.1 s (by linarith only [hs])
  have hcol := mk_gluedCollarProps m₁ m₂ hm A₁ A₂ S_q G P Q₁ Q₂ L hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf
  have hL_20 : 20 ≤ L := hcol.hL_20
  have htr_src_t2_inv : ∀ y : PlaneCoord, y 1 ≤ -1 → |y 1| < 3 / 2 → ∀ u : T.E,
      S_q.g.toTrivialization.srcTransport xq0 y
        ((S_q.g.toTrivialization.srcTransport xt2 (y + L • planeDir 1)).symm u) = u := fun y hy1 hy3 u => by
    have h0 : S_q.g.toTrivialization.srcTransport xt2 (y + L • planeDir 1)
        ((S_q.g.toTrivialization.srcTransport xq0 y).symm u) = u := hcol.hT2_src_id y hy1 hy3 u
    conv_lhs => rw [← h0]
    rw [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.apply_symm_apply]
  have htr_tgt_t2_inv : ∀ y : PlaneCoord, y 1 ≤ -1 → |y 1| < 3 / 2 → ∀ u : T.E,
      S_q.g.toTrivialization.tgtTransport xq0 y
        ((S_q.g.toTrivialization.tgtTransport xt2 (y + L • planeDir 1)).symm u) = u := fun y hy1 hy3 u => by
    have h0 : S_q.g.toTrivialization.tgtTransport xt2 (y + L • planeDir 1)
        ((S_q.g.toTrivialization.tgtTransport xq0 y).symm u) = u := hcol.hT2_tgt_id y hy1 hy3 u
    conv_lhs => rw [← h0]
    rw [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.apply_symm_apply]
  obtain ⟨Q₂_raw, m2_to_xt2_s, xt1_to_m1_s, hQ2_norm, hQ2_rep_raw, hm2_to_xt2_s, hxt1_to_m1_s⟩ :=
    patch2_build_op m₁ m₂ hm A₁ A₂ S_q G P Q₁ Q₂ B L hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf D
  have hQ2_rep : ∀ (w₂ : m₂.W) (ξ₂ : PlaneCoord → T.E), m₂.src.rel w₂ ξ₂ →
      d₁.glued.src.rel (Q₂_raw w₂) (fun y =>
        if |y 1| < 3 / 2 then
          S_q.g.toTrivialization.srcTransport xq0 y
            ((S_q.g.toTrivialization.srcTransport xt2 (y + L • planeDir 1)).symm (ξ₂ (y + L • planeDir 1)))
        else if y 1 ≤ 0 then ξ₂ (y + L • planeDir 1)
        else (1 - floerStep (y 1 - L / 2)) • S_q.g.toTrivialization.srcTransport xt1 (y + (-L) • planeDir 1)
          ((S_q.g.toTrivialization.srcTransport xt2 (y + L • planeDir 1)).symm (ξ₂ (y + L • planeDir 1)))) := hQ2_rep_raw
  refine ⟨Q₂_raw, hQ2_norm, ?_⟩
  -- Defect bound!
  intro S₁ hM₁ y₂ η_y2 hy2_rel hy2_van a₂ w₂ hsolve
  let ε_op : ℝ :=
    ‖S_q.g.toTrivialization.pull S_q.D xq0 - S_q.g.toTrivialization.pull S_q.D xsq‖ +
    ‖S_q.g.toTrivialization.pull S_q.D xt1 - S_q.g.toTrivialization.pull S_q.D xsq‖ +
    ‖S_q.g.toTrivialization.pull S_q.D xt2 - S_q.g.toTrivialization.pull S_q.D xsq‖
  have hε_nn : 0 ≤ ε_op := by dsimp [ε_op]; positivity
  obtain ⟨ξ₂, hξ₂⟩ := m₂.src.isRealization.exists_rep w₂
  obtain ⟨(η_m2 : PlaneCoord → (PlaneCoord →L[ℝ] T.E)), hη_m2⟩ := m₂.tgt.isRealization.exists_rep (m₂.op w₂)
  obtain ⟨(η_L2 : PlaneCoord → (PlaneCoord →L[ℝ] T.E)), hη_L2, hη_L2_supp⟩ := hC₂_rad a₂
  have hm2_y2 : ∀ᵐ z' : PlaneCoord, η_L2 z' + η_m2 z' = η_y2 z' := by
    have hsum := m₂.tgt.isRealization.rel_add _ _ _ _ hη_L2 hη_m2
    rw [hsolve] at hsum
    have hsub := m₂.tgt.isRealization.rel_add _ _ _ _ hsum (m₂.tgt.isRealization.rel_smul (-1) _ _ hy2_rel)
    have hn := m₂.tgt.isRealization.norm_rep _ _ hsub
    rw [neg_one_smul, add_neg_cancel, norm_zero] at hn
    have h0 := targetSpace_ae_zero_of_nrm_zero m₂.tgt.choice (m₂.tgt.isRealization.rep_mem _ _ hsub) hn.symm
    filter_upwards [h0] with z' hz'
    simp only [Pi.add_apply, Pi.smul_apply, neg_one_smul] at hz'
    exact eq_of_sub_eq_zero (by rwa [sub_eq_add_neg])
  -- Representative of `S₁.L₃ (matchAuxJoin S₁ hM₁ (0, a₂))`: equals `η_L2 (y + L)` everywhere!
  have hS1_L3_rep : d₁.glued.tgt.rel (S₁.L₃ (matchAuxJoin S₁ hM₁ (0, a₂)))
      (fun y => η_L2 (y + L • planeDir 1)) := by
    have hL1_eq : S₁.L₁ (castAuxCLM hM₁.1 0) = 0 := by rw [map_zero, map_zero]
    have hL2_eq : S₁.L₂ (castAuxCLM hM₁.2.1 a₂) = C₂.L a₂ := castAuxCLM_apply_L hM₁.2.1 hM₁.2.2.2.1 a₂
    have hrel0 : m₁.tgt.rel 0 0 := by
      obtain ⟨η0, hη0⟩ := m₁.tgt.isRealization.exists_rep 0
      simpa using m₁.tgt.isRealization.rel_smul (0 : ℝ) _ _ hη0
    obtain ⟨η_s, hη_s_rel, hη_s_ae⟩ := S₁.Λ_glued (castAuxCLM hM₁.1 0) (castAuxCLM hM₁.2.1 a₂) 0 η_L2
      (hL1_eq.symm ▸ hrel0) (hL2_eq.symm ▸ hη_L2)
    have hsh : qf.F₀.d₁.shift = !₂[0, -L] := qf.F₀.preglue₁.1
    have hae : ∀ᵐ y : PlaneCoord, η_s y = η_L2 (y + L • planeDir 1) := by
      filter_upwards [hη_s_ae] with y hy
      rw [hy, hsh]
      have hvec : y - !₂[0, -L] = y + L • planeDir 1 := by
        ext j; fin_cases j <;> simp [planeDir, sub_eq_add_neg]
      rw [hvec, Pi.zero_apply, smul_zero, zero_add]
      by_cases hy2 : y 1 ≤ -2
      · have hfc1 : floerCut (-y 1) = 1 := by
          unfold floerCut; exact Real.smoothTransition.one_of_one_le (by linarith only [hy2])
        rw [hfc1, one_smul]
      · have hzero : η_L2 (y + L • planeDir 1) = 0 := by
          refine hη_L2_supp _ ?_
          have h1 : (y + L • planeDir 1) 1 = y 1 + L := by simp [planeDir]
          rw [h1, abs_of_nonneg (by linarith only [hy2, hL_20])]; linarith only [hy2, hL_stab, hL_20]
        rw [hzero, smul_zero]
    have hrel_d1 : d₁.glued.tgt.rel (S₁.L₃ (matchAuxJoin S₁ hM₁ (0, a₂))) η_s := hη_s_rel
    have hmem : (fun y => η_L2 (y + L • planeDir 1)) ∈
        (targetSpace (x := d₁.glued.stage.includeData.1) d₁.glued.tgt.choice).sub := by
      obtain ⟨hp, ha, hc⟩ := (mem_targetCarrier_iff (x := d₁.glued.stage.includeData.1)).1
        (d₁.glued.tgt.isRealization.rep_mem _ _ hrel_d1)
      refine (mem_targetCarrier_iff (x := d₁.glued.stage.includeData.1)).2 ⟨?_, ?_, fun d => ?_⟩
      · have hmp := (measurePreserving_add_right volume (planeDir 0)).quasiMeasurePreserving.ae hae
        filter_upwards [hp, hae, hmp] with y hyp h1 h2; rw [← h2, hyp, h1]
      · filter_upwards [ha, hae] with y hya h1 v; rw [← h1]; exact hya v
      · exact (alongSet_congr (hc d) (hae.mono fun y hy => congrArg (fun L => L (planeDir d)) hy.symm)).1
    exact d₁.glued.tgt.ae_rep _ _ _ hrel_d1 hae hmem
  have hrel0_m1 : m₁.tgt.rel 0 0 := by
    obtain ⟨η0, hη0⟩ := m₁.tgt.isRealization.exists_rep 0
    simpa using m₁.tgt.isRealization.rel_smul (0 : ℝ) _ _ hη0
  have hglueY2_rep : d₁.glued.tgt.rel (D.glueY (0, y₂)) (fun y =>
      (show PlaneCoord →L[ℝ] T.E from
        if |y 1| < 3 / 2 then
          ((S_q.g.toTrivialization.tgtTransport xq0 y).toContinuousLinearMap.comp
            ((S_q.g.toTrivialization.tgtTransport xt1 (y + (-L) • planeDir 1)).symm).toContinuousLinearMap).comp
            (0 : PlaneCoord →L[ℝ] T.E)
        else (0 : PlaneCoord →L[ℝ] T.E)) +
      (show PlaneCoord →L[ℝ] T.E from
        if |y 1| < 3 / 2 then
          ((S_q.g.toTrivialization.tgtTransport xq0 y).toContinuousLinearMap.comp
            ((S_q.g.toTrivialization.tgtTransport xt2 (y + L • planeDir 1)).symm).toContinuousLinearMap).comp
            (η_y2 (y + L • planeDir 1))
        else η_y2 (y + L • planeDir 1))) :=
    D.glueY_rep 0 y₂ 0 η_y2 hrel0_m1 hy2_rel (fun _ _ => rfl) hy2_van
  let e₂ : d₁.glued.Y := d₁.glued.op (Q₂_raw w₂) + S₁.L₃ (matchAuxJoin S₁ hM₁ (0, a₂)) - D.glueY (0, y₂)
  obtain ⟨(η_Q2 : PlaneCoord → (PlaneCoord →L[ℝ] T.E)), hη_Q2⟩ := d₁.glued.tgt.isRealization.exists_rep (d₁.glued.op (Q₂_raw w₂))
  let η_e2 : PlaneCoord → (PlaneCoord →L[ℝ] T.E) := fun y =>
    η_Q2 y + η_L2 (y + L • planeDir 1) -
      (show PlaneCoord →L[ℝ] T.E from
        if |y 1| < 3 / 2 then
          ((S_q.g.toTrivialization.tgtTransport xq0 y).toContinuousLinearMap.comp
            ((S_q.g.toTrivialization.tgtTransport xt2 (y + L • planeDir 1)).symm).toContinuousLinearMap).comp
            (η_y2 (y + L • planeDir 1))
        else η_y2 (y + L • planeDir 1))
  have he2_rep : d₁.glued.tgt.rel e₂ η_e2 := by
    have hadd := d₁.glued.tgt.isRealization.rel_add _ _ _ _ hη_Q2 hS1_L3_rep
    have hsub := d₁.glued.tgt.isRealization.rel_add _ _ _ _ hadd
      (d₁.glued.tgt.isRealization.rel_smul (-1) _ _ hglueY2_rep)
    have he2_eq : d₁.glued.op (Q₂_raw w₂) + S₁.L₃ (matchAuxJoin S₁ hM₁ (0, a₂)) + (-1 : ℝ) • D.glueY (0, y₂) = e₂ := by
      dsimp only [e₂]; rw [neg_one_smul, ← sub_eq_add_neg]
    rw [he2_eq] at hsub
    exact tgt_ae_rep_of_ae2 d₁.glued.tgt hsub (Filter.Eventually.of_forall fun y => by
      dsimp only [η_e2]
      simp only [Pi.add_apply, Pi.smul_apply, neg_one_smul, Pi.neg_apply, ← sub_eq_add_neg,
        ContinuousLinearMap.comp_zero, ite_self, zero_add])
  -- Region 1 (`y 1 < -1`): `η_e2 y = 0` a.e.
  have he2_neg : ∀ᵐ y ∂volume.restrict {y : PlaneCoord | y 1 ∈ Set.Iio (-1 : ℝ)}, η_e2 y = 0 := by
    have hloc := floerStageDeriv_shift_leibniz m₂.models d₁.glued.models (Set.Iio (-1 : ℝ)) isOpen_Iio L
      (fun s hs => (hHJ_d1_m2 s hs).1)
      (fun s hs => (hHJ_d1_m2 s hs).2)
      (fun y hy => (hu_d1_m2 y hy).symm)
      (a := fun _ => (1 : ℝ)) contDiff_const hξ₂ hη_m2 (hQ2_rep w₂ ξ₂ hξ₂) hη_Q2 (by
        filter_upwards [ae_restrict_mem (isOpen_Iio.preimage (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet]
          with y hy
        have hy1 : y 1 < -1 := hy
        rw [one_smul]
        by_cases hlt : |y 1| < 3 / 2
        · rw [if_pos hlt]; exact htr_src_t2_inv y hy1.le hlt _
        · rw [if_neg hlt, if_pos (by linarith only [hy1])])
    have hm2_sh := (measurePreserving_add_right volume (L • planeDir 1)).quasiMeasurePreserving.ae hm2_y2
    filter_upwards [hloc, ae_restrict_of_ae hm2_sh,
      ae_restrict_mem (isOpen_Iio.preimage (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet]
      with y hyQ hys hy1
    simp only [deriv_const, zero_smul, add_zero, one_smul] at hyQ
    change η_Q2 y + η_L2 (y + L • planeDir 1) - _ = 0
    by_cases hlt : |y 1| < 3 / 2
    · rw [if_pos hlt]
      have hcomp : ((S_q.g.toTrivialization.tgtTransport xq0 y).toContinuousLinearMap.comp
          ((S_q.g.toTrivialization.tgtTransport xt2 (y + L • planeDir 1)).symm).toContinuousLinearMap).comp
          (η_y2 (y + L • planeDir 1)) = η_y2 (y + L • planeDir 1) := by
        ext v
        change S_q.g.toTrivialization.tgtTransport xq0 y
          ((S_q.g.toTrivialization.tgtTransport xt2 (y + L • planeDir 1)).symm
            (η_y2 (y + L • planeDir 1) v)) = η_y2 (y + L • planeDir 1) v
        exact htr_tgt_t2_inv y (show y 1 < -1 from hy1).le hlt _
      rw [hcomp, hyQ, add_comm, hys, sub_self]
    · rw [if_neg hlt, hyQ, add_comm, hys, sub_self]
  -- Region 2 (`y 1 > L / 2 + 1`): `η_e2 y = 0` a.e.
  have he2_farpos : ∀ᵐ y ∂volume.restrict {y : PlaneCoord | y 1 ∈ Set.Ioi (L / 2 + 1)}, η_e2 y = 0 := by
    have hrel0_src : d₁.glued.src.rel 0 0 := by
      obtain ⟨ζ0, hζ0⟩ := d₁.glued.src.isRealization.exists_rep 0
      simpa using d₁.glued.src.isRealization.rel_smul (0 : ℝ) _ _ hζ0
    have hrel0_tgt : d₁.glued.tgt.rel (d₁.glued.op 0) 0 := by
      rw [map_zero]; obtain ⟨η0, hη0⟩ := d₁.glued.tgt.isRealization.exists_rep 0
      simpa using d₁.glued.tgt.isRealization.rel_smul (0 : ℝ) _ _ hη0
    have hloc := floerStageDeriv_local_eq d₁.glued.models d₁.glued.models (Set.Ioi (L / 2 + 1)) isOpen_Ioi
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hrel0_src hrel0_tgt (hQ2_rep w₂ ξ₂ hξ₂) hη_Q2 (by
        filter_upwards [ae_restrict_mem (isOpen_Ioi.preimage (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet]
          with y hy
        have hy_gt : L / 2 + 1 < y 1 := hy
        have hnot3 : ¬ |y 1| < 3 / 2 := by rw [abs_of_pos (by linarith only [hy_gt, hL_20])]; linarith only [hy_gt, hL_20]
        have hnot0 : ¬ y 1 ≤ 0 := by linarith only [hy_gt, hL_20]
        rw [if_neg hnot3, if_neg hnot0, floerStep_one_of_one_le (by linarith only [hy_gt]), sub_self, zero_smul]; rfl)
    filter_upwards [hloc,
      ae_restrict_mem (isOpen_Ioi.preimage (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet]
      with y hyQ hy_gt
    have hy_gt' : L / 2 + 1 < y 1 := hy_gt
    have hnot3 : ¬ |y 1| < 3 / 2 := by rw [abs_of_pos (by linarith only [hy_gt', hL_20])]; linarith only [hy_gt', hL_20]
    have hL2_0 : η_L2 (y + L • planeDir 1) = 0 := by
      refine hη_L2_supp _ ?_
      have h1 : (y + L • planeDir 1) 1 = y 1 + L := by simp [planeDir]
      rw [h1, abs_of_nonneg (by linarith only [hy_gt', hL_20])]; linarith only [hy_gt', hL_stab, hL_20]
    have hy2_0 : η_y2 (y + L • planeDir 1) = 0 := by
      refine hy2_van _ ?_
      have h1 : (y + L • planeDir 1) 1 = y 1 + L := by simp [planeDir]
      rw [h1]; linarith only [hy_gt', hL_20]
    change η_Q2 y + η_L2 (y + L • planeDir 1) - _ = 0
    rw [hyQ, Pi.zero_apply, hL2_0, if_neg hnot3, hy2_0, add_zero, sub_self]
  obtain ⟨mul_n17_1, hmul_n17_1_n, hmul_n17_1_rep⟩ := exists_axis_mul_tgt m₁.tgt hMn17_nn
    (show ContDiff ℝ ∞ (fun s => neckCut17 (s + L)) from neckCut17_contDiff.comp (contDiff_id.add contDiff_const))
    (R := L + 2) (cPos := 0) (cNeg := 0)
    (fun s hs => neckCut17_eq_zero (by rw [abs_of_nonneg (by linarith only [hs, hL_20])]; linarith only [hs, hL_20]))
    (fun s hs => neckCut17_eq_zero (by rw [abs_of_nonpos (by linarith only [hs])]; linarith only [hs]))
    (fun j hj s => B.h_n17 L j (hj.trans (Nat.sub_le _ _)) s)
  obtain ⟨mul_ext17_1, hmul_ext17_1_n, hmul_ext17_1_rep⟩ := exists_axis_mul_tgt m₁.tgt hMn17_nn
    (show ContDiff ℝ ∞ (fun s => 1 - neckCut17 (s + L)) from contDiff_const.sub (neckCut17_contDiff.comp (contDiff_id.add contDiff_const)))
    (R := L + 2) (cPos := 1) (cNeg := 1)
    (fun s hs => by rw [neckCut17_eq_zero (by rw [abs_of_nonneg (by linarith only [hs, hL_20] : 0 ≤ s + L)]; linarith only [hs, hL_20]), sub_zero])
    (fun s hs => by rw [neckCut17_eq_zero (by rw [abs_of_nonpos (by linarith only [hs] : s + L ≤ 0)]; linarith only [hs]), sub_zero])
    (fun j hj s => B.h_one_sub_n17 L j (hj.trans (Nat.sub_le _ _)) s)
  obtain ⟨hsy1, _⟩ := D.splitY_rep e₂ η_e2 he2_rep
  have hpart1 : (D.splitY e₂).1 = mul_n17_1 (D.splitY e₂).1 + mul_ext17_1 (D.splitY e₂).1 := by
    have hsum := m₁.tgt.isRealization.rel_add _ _ _ _ (hmul_n17_1_rep _ _ hsy1) (hmul_ext17_1_rep _ _ hsy1)
    exact tgt_eq_of_ae' m₁.tgt hsy1 hsum (Filter.Eventually.of_forall fun z => by
      simp only [Pi.add_apply, ← add_smul, add_sub_cancel, one_smul])
  -- Piece 1A: `‖mul_n17_1 (D.splitY e₂).1‖ ≤ C_1A * ε_op * ‖w₂‖`
  have hneck := patch2_neck_bounds m₁ m₂ hm A₁ A₂ S_q G P Q₁ Q₂ B R_stab hR_stab0
    L hL_nd hL_R hL_tail hL_stab hUq_def hUq_t1 hUq_t2 qf D Q₂_raw hQ2_rep_raw
    m2_to_xt2_s hm2_to_xt2_s mul_n17_1 hmul_n17_1_rep
    e₂ w₂ ξ₂ hξ₂ η_m2 hη_m2 η_L2 hη_L2_supp η_y2 hm2_y2 η_Q2 hη_Q2 η_e2 he2_rep he2_neg
    (fun y hlt hL2_0 hys => by
      have harg : ∀ v : PlaneCoord, (η_e2 y) v = (η_Q2 y) v -
          (show T.E from (S_q.g.toTrivialization.tgtTransport xq0 y)
            ((S_q.g.toTrivialization.tgtTransport xt2 (y + L • planeDir 1)).symm
              ((η_m2 (y + L • planeDir 1)) v))) := fun v => by
        dsimp only [η_e2]
        rw [hL2_0, add_zero, if_pos hlt, ← hys]
        rfl
      ext v
      have h1 : (S_q.g.toTrivialization.tgtTransport xq0 y).symm ((η_e2 y) v) =
          (S_q.g.toTrivialization.tgtTransport xq0 y).symm ((η_Q2 y) v) -
          (S_q.g.toTrivialization.tgtTransport xt2 (y + L • planeDir 1)).symm
            ((η_m2 (y + L • planeDir 1)) v) := by
        calc (S_q.g.toTrivialization.tgtTransport xq0 y).symm ((η_e2 y) v)
            = (S_q.g.toTrivialization.tgtTransport xq0 y).symm
                ((η_Q2 y) v - (show T.E from (S_q.g.toTrivialization.tgtTransport xq0 y)
                  ((S_q.g.toTrivialization.tgtTransport xt2 (y + L • planeDir 1)).symm
                    ((η_m2 (y + L • planeDir 1)) v)))) :=
                congrArg (fun u : T.E => (S_q.g.toTrivialization.tgtTransport xq0 y).symm u) (harg v)
          _ = (S_q.g.toTrivialization.tgtTransport xq0 y).symm ((η_Q2 y) v) -
              (S_q.g.toTrivialization.tgtTransport xq0 y).symm ((S_q.g.toTrivialization.tgtTransport xq0 y)
                ((S_q.g.toTrivialization.tgtTransport xt2 (y + L • planeDir 1)).symm
                  ((η_m2 (y + L • planeDir 1)) v))) :=
                ContinuousLinearEquiv.map_sub (S_q.g.toTrivialization.tgtTransport xq0 y).symm _ _
          _ = (S_q.g.toTrivialization.tgtTransport xq0 y).symm ((η_Q2 y) v) -
              (S_q.g.toTrivialization.tgtTransport xt2 (y + L • planeDir 1)).symm
                ((η_m2 (y + L • planeDir 1)) v) := by
                rw [ContinuousLinearEquiv.symm_apply_apply]
      exact h1)
  have hcomp2 : ‖(D.splitY e₂).2‖ ≤ C_c2 * ε_op * ‖w₂‖ := hneck.1
  have hpiece1A : ‖mul_n17_1 (D.splitY e₂).1‖ ≤ C_1A * ε_op * ‖w₂‖ := hneck.2
  -- Piece 1B: `‖mul_ext17_1 (D.splitY e₂).1‖ ≤ C_1B1 * ε_op * ‖w₂‖ + C_cut2 * e^{-δ L} * ‖w₂‖`
  have hpiece1B : ‖mul_ext17_1 (D.splitY e₂).1‖ ≤ C_1B1 * ε_op * ‖w₂‖ + C_cut2 * Real.exp (-δ * L) * ‖w₂‖ :=
    patch2_piece1B_bound m₁ m₂ hm A₁ A₂ S_q G P Q₁ Q₂ B R_stab hR_stab0 M_wb hMwb_nn hwb_bd
      L hL_nd hL_R hL_tail hL_stab hUq_def hUq_t1 hUq_t2 qf D Q₂_raw hQ2_rep_raw
      m2_to_xt2_s hm2_to_xt2_s xt1_to_m1_s hxt1_to_m1_s
      mul_ext17_1 hmul_ext17_1_n hmul_ext17_1_rep
      e₂ w₂ ξ₂ hξ₂ η_m2 hη_m2 η_L2 hη_L2_supp η_y2 hy2_van hm2_y2 η_Q2 hη_Q2 η_e2
      (fun y hL0 hy0 => by
        dsimp only [η_e2]
        rw [hL0, hy0, add_zero]
        by_cases hlt : |y 1| < 3 / 2
        · rw [if_pos hlt, ContinuousLinearMap.comp_zero, sub_zero]
        · rw [if_neg hlt, sub_zero])
      hsy1 he2_farpos
  have hcomp1 : ‖(D.splitY e₂).1‖ ≤ ((C_1A + C_1B1) * ε_op + C_cut2 * Real.exp (-δ * L)) * ‖w₂‖ := by
    rw [hpart1]
    calc ‖mul_n17_1 (D.splitY e₂).1 + mul_ext17_1 (D.splitY e₂).1‖
        ≤ ‖mul_n17_1 (D.splitY e₂).1‖ + ‖mul_ext17_1 (D.splitY e₂).1‖ := norm_add_le _ _
      _ ≤ C_1A * ε_op * ‖w₂‖ + (C_1B1 * ε_op * ‖w₂‖ + C_cut2 * Real.exp (-δ * L) * ‖w₂‖) :=
          add_le_add hpiece1A hpiece1B
      _ = ((C_1A + C_1B1) * ε_op + C_cut2 * Real.exp (-δ * L)) * ‖w₂‖ := by ring
  refine max_le ?_ ?_
  · have h1 : C_1A + C_1B1 ≤ C_err2 := by dsimp [C_err2]; linarith only [le_max_right C_c2 (C_1A + C_1B1)]
    calc ‖(D.splitY e₂).1‖ ≤ ((C_1A + C_1B1) * ε_op + C_cut2 * Real.exp (-δ * L)) * ‖w₂‖ := hcomp1
      _ ≤ (C_err2 * ε_op + C_cut2 * Real.exp (-δ * L)) * ‖w₂‖ :=
          mul_le_mul_of_nonneg_right (add_le_add_right (mul_le_mul_of_nonneg_right h1 hε_nn) _) (norm_nonneg w₂)
  · have h1 : C_c2 ≤ C_err2 := by dsimp [C_err2]; linarith only [le_max_left C_c2 (C_1A + C_1B1)]
    have h2 : 0 ≤ C_cut2 * Real.exp (-δ * L) * ‖w₂‖ :=
      mul_nonneg (mul_nonneg hCcut2_pos.le (Real.exp_pos _).le) (norm_nonneg w₂)
    calc ‖(D.splitY e₂).2‖ ≤ C_c2 * ε_op * ‖w₂‖ := hcomp2
      _ ≤ C_err2 * ε_op * ‖w₂‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hε_nn) (norm_nonneg w₂)
      _ ≤ C_err2 * ε_op * ‖w₂‖ + C_cut2 * Real.exp (-δ * L) * ‖w₂‖ := le_add_of_nonneg_right h2
      _ = (C_err2 * ε_op + C_cut2 * Real.exp (-δ * L)) * ‖w₂‖ := by ring

end Patch2

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal

end
