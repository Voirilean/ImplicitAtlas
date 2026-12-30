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
            (by linarith [G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)])) ∈ G.V_iso)
        (hUq_t2 : tail2Stage m₁ Q₂ (L / 2 - 4)
          (max_le ((le_max_right _ _).trans ((le_max_left _ _).trans hL_tail))
            (by linarith [G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)])) ∈ G.V_iso)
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
                (by linarith [G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)]))).includeData,
              (G.hV_iso _ hUq_t1).choose⟩
            let xt2 : S_q.Uq := ⟨(tail2Stage m₁ Q₂ (L / 2 - 4)
              (max_le ((le_max_right _ _).trans ((le_max_left _ _).trans hL_tail))
                (by linarith [G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)]))).includeData,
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
  have hMstep_nn : 0 ≤ B.M_step := by linarith [B.hM_step]
  have hMnb2_nn : 0 ≤ B.M_nb2 := by linarith [B.hM_nb2]
  have hMn17_nn : 0 ≤ B.M_n17 := by linarith [B.hM_n17]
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
    dsimp [C_Q2]; linarith
  have hCerr2_pos : 0 < C_err2 := by
    have h1 : 0 ≤ C_c2 := by
      have := G.hC_eq_pos; have := G.hC_iso_pos; have := G.hC_a₀_pos
      have := axisMultConst_nonneg k hMnb2_nn
      have := axisMultConst_nonneg (k - 1) hMnb2_nn
      have := axisMultConst_nonneg (k - 1) hMsn17_nn
      dsimp [C_c2, C_zne, C_vn]; positivity
    dsimp [C_err2]; linarith [le_max_left C_c2 (C_1A + C_1B1)]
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
    dsimp [C_cut2]; linarith
  refine ⟨C_Q2, C_err2, C_cut2, hCQ2_pos, hCerr2_pos, hCcut2_pos, ?_⟩
  intro L hL_nd hL_R hL_tail hL_stab hUq_def hUq_t1 hUq_t2 qf D
  have hR_half_1 : max Q₁.N 1 ≤ L / 2 - 4 :=
    max_le ((le_max_left _ _).trans ((le_max_left _ _).trans hL_tail))
      (by linarith [G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)])
  have hR_half_2 : max Q₂.N 1 ≤ L / 2 - 4 :=
    max_le ((le_max_right _ _).trans ((le_max_left _ _).trans hL_tail))
      (by linarith [G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)])
  have hM_half : G.M_all + 8 ≤ L / 2 - 4 := (le_max_right _ _).trans hL_tail
  have hL_ge : G.a₀ + 8 ≤ L := by linarith [G.ha₀_eq, G.hM_all_ge]
  let d₁ := qf.F₀.d₁
  let xq0 : S_q.Uq := ⟨(neckDeformStage P L hL_nd 0).includeData, (G.hV_iso _ (hUq_def 0)).choose⟩
  let xt1 : S_q.Uq := ⟨(tail1Stage Q₁ (L / 2 - 4) hR_half_1).includeData, (G.hV_iso _ hUq_t1).choose⟩
  let xt2 : S_q.Uq := ⟨(tail2Stage m₁ Q₂ (L / 2 - 4) hR_half_2).includeData, (G.hV_iso _ hUq_t2).choose⟩
  let xsq : S_q.Uq := ⟨S_q.sq.includeData, S_q.hsq_Uq⟩
  have hpre := qf.F₀.preglue₁
  -- Map/path agreements
  have hu_d1_m1 : ∀ y : PlaneCoord, 1 < y 1 →
      m₁.stage.map.outward true (y + (-L) • planeDir 1) = d₁.glued.stage.map.outward true y := fun y hy => by
    change m₁.stage.map.u (((y + (-L) • planeDir 1) 0 : FloerTime), (y + (-L) • planeDir 1) 1) =
      d₁.glued.stage.map.u ((y 0 : FloerTime), y 1)
    have h0 : (y + (-L) • planeDir 1) 0 = y 0 := by simp [planeDir]
    have h1 : (y + (-L) • planeDir 1) 1 = y 1 - L := by simp [planeDir]; ring
    rw [h0, h1]; exact (hpre.2.2.2.2.2.1 (y 0 : FloerTime) (y 1) hy.le).symm
  have hu_d1_m2 : ∀ y : PlaneCoord, y 1 < -1 →
      m₂.stage.map.outward true (y + L • planeDir 1) = d₁.glued.stage.map.outward true y := fun y hy => by
    change m₂.stage.map.u (((y + L • planeDir 1) 0 : FloerTime), (y + L • planeDir 1) 1) =
      d₁.glued.stage.map.u ((y 0 : FloerTime), y 1)
    have h0 : (y + L • planeDir 1) 0 = y 0 := by simp [planeDir]
    have h1 : (y + L • planeDir 1) 1 = y 1 + L := by simp [planeDir]
    rw [h0, h1]; exact (hpre.2.2.2.2.2.2.1 (y 0 : FloerTime) (y 1) hy.le).symm
  have hHJ_d1_m1 : ∀ s : ℝ, 1 < s →
      d₁.glued.stage.path.H s = m₁.stage.path.H (s - L) ∧
      d₁.glued.stage.path.J s = m₁.stage.path.J (s - L) := fun s hs => hpre.2.2.2.1 s (by linarith)
  have hHJ_d1_m2 : ∀ s : ℝ, s < -1 →
      d₁.glued.stage.path.H s = m₂.stage.path.H (s + L) ∧
      d₁.glued.stage.path.J s = m₂.stage.path.J (s + L) := fun s hs => hpre.2.2.2.2.1 s (by linarith)
  have hu_xq0 : ∀ y : PlaneCoord, |y 1| < 3 / 2 →
      (neckDeformStage P L hL_nd 0).map.outward true y = d₁.glued.stage.map.outward true y := fun y hy => by
    change (neckDeformStage P L hL_nd 0).map.u ((y 0 : FloerTime), y 1) = d₁.glued.stage.map.u ((y 0 : FloerTime), y 1)
    rw [neckDeformStage_eq_deformMap_on_neck P L hL_nd 0 (y 0 : FloerTime) hy.le, qf.d₁_map]; rfl
  have hHJ_xq0 : ∀ s : ℝ, |s| < 3 / 2 →
      d₁.glued.stage.path.H s = (neckDeformStage P L hL_nd 0).path.H s ∧
      d₁.glued.stage.path.J s = (neckDeformStage P L hL_nd 0).path.J s := fun s hs => by
    have hqH : (neckDeformStage P L hL_nd 0).path.H s = q.H := rfl
    have hqJ : (neckDeformStage P L hL_nd 0).path.J s = m₁.stage.path.minus := rfl
    rw [hqH, hqJ]
    by_cases hs0 : 0 ≤ s
    · rw [(hpre.2.2.2.1 s hs0).1, (hpre.2.2.2.1 s hs0).2]
      exact m₁.stage.left (s - L) (by linarith [(abs_lt.1 hs).2, le_max_left (m₁.R : ℝ) (m₂.R : ℝ)])
    · rw [(hpre.2.2.2.2.1 s (le_of_not_ge hs0)).1, (hpre.2.2.2.2.1 s (le_of_not_ge hs0)).2, hm]
      exact m₂.stage.right (s + L) (by linarith [(abs_lt.1 hs).1, le_max_right (m₁.R : ℝ) (m₂.R : ℝ)])
  have hu_xt1 : ∀ z : PlaneCoord, z 1 ≤ -(L / 2 - 2) →
      (tail1Stage Q₁ (L / 2 - 4) hR_half_1).map.outward true z = m₁.stage.map.outward true z := fun z hz =>
    tail1MapFun_eq_m₁ Q₁ ((le_max_left _ _).trans hR_half_1) (z 0 : FloerTime) (by simp only [if_true]; linarith)
  have hu_xt2 : ∀ z : PlaneCoord, L / 2 - 2 ≤ z 1 →
      (tail2Stage m₁ Q₂ (L / 2 - 4) hR_half_2).map.outward true z = m₂.stage.map.outward true z := fun z hz =>
    tail2MapFun_eq_m₂ Q₂ ((le_max_left _ _).trans hR_half_2) (z 0 : FloerTime) (by simp only [if_true]; linarith)
  have hHJ_xt1 : ∀ s : ℝ, s ≤ -(L / 2 - 2) →
      m₁.stage.path.H s = (tail1Stage Q₁ (L / 2 - 4) hR_half_1).path.H s ∧
      m₁.stage.path.J s = (tail1Stage Q₁ (L / 2 - 4) hR_half_1).path.J s := fun s hs =>
    m₁.stage.left s (by linarith [le_max_left (m₁.R : ℝ) (m₂.R : ℝ)])
  have hHJ_xt2 : ∀ s : ℝ, L / 2 - 2 ≤ s →
      m₂.stage.path.H s = (tail2Stage m₁ Q₂ (L / 2 - 4) hR_half_2).path.H s ∧
      m₂.stage.path.J s = (tail2Stage m₁ Q₂ (L / 2 - 4) hR_half_2).path.J s := fun s hs => by
    have h := m₂.stage.right s (by linarith [le_max_right (m₁.R : ℝ) (m₂.R : ℝ)])
    exact ⟨h.1, h.2.trans hm.symm⟩
  -- Transport agreements on `1 ≤ y 1 < 3/2` and `-3/2 < y 1 ≤ -1`
  have hcol := mk_gluedCollarProps m₁ m₂ hm A₁ A₂ S_q G P Q₁ Q₂ L hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf
  have hL_20 : 20 ≤ L := hcol.hL_20
  have hMall_ge : 4 ≤ G.M_all := G.hM_all_ge
  have htr_src_t2_inv : ∀ y : PlaneCoord, y 1 ≤ -1 → |y 1| < 3 / 2 → ∀ u : T.E,
      S_q.g.toTrivialization.srcTransport xq0 y
        ((S_q.g.toTrivialization.srcTransport xt2 (y + L • planeDir 1)).symm u) = u := fun y hy1 hy3 u => by
    have h0 : S_q.g.toTrivialization.srcTransport xt2 (y + L • planeDir 1)
        ((S_q.g.toTrivialization.srcTransport xq0 y).symm u) = u := hcol.hT2_src_id y hy1 hy3 u
    conv_lhs => rw [← h0]
    rw [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.apply_symm_apply]
  have htr_src_t1_pt : ∀ y : PlaneCoord, 1 ≤ y 1 → |y 1| < 3 / 2 → ∀ u : T.E,
      S_q.g.toTrivialization.srcTransport xt1 (y + (-L) • planeDir 1) u =
      S_q.g.toTrivialization.srcTransport xq0 y u := fun y hy1 hy3 u => by
    have h0 : S_q.g.toTrivialization.srcTransport xt1 (y + (-L) • planeDir 1)
        ((S_q.g.toTrivialization.srcTransport xq0 y).symm (S_q.g.toTrivialization.srcTransport xq0 y u)) =
        S_q.g.toTrivialization.srcTransport xq0 y u :=
      hcol.hT1_src_id y hy1 hy3 (S_q.g.toTrivialization.srcTransport xq0 y u)
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using h0
  have htr_tgt_t2_inv : ∀ y : PlaneCoord, y 1 ≤ -1 → |y 1| < 3 / 2 → ∀ u : T.E,
      S_q.g.toTrivialization.tgtTransport xq0 y
        ((S_q.g.toTrivialization.tgtTransport xt2 (y + L • planeDir 1)).symm u) = u := fun y hy1 hy3 u => by
    have h0 : S_q.g.toTrivialization.tgtTransport xt2 (y + L • planeDir 1)
        ((S_q.g.toTrivialization.tgtTransport xq0 y).symm u) = u := hcol.hT2_tgt_id y hy1 hy3 u
    conv_lhs => rw [← h0]
    rw [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.apply_symm_apply]
  have htr_tgt_t1_id : ∀ y : PlaneCoord, 1 ≤ y 1 → |y 1| < 3 / 2 → ∀ u : T.E,
      S_q.g.toTrivialization.tgtTransport xt1 (y + (-L) • planeDir 1)
        ((S_q.g.toTrivialization.tgtTransport xq0 y).symm u) = u := fun y hy1 hy3 u =>
    hcol.hT1_tgt_id y hy1 hy3 u
  obtain ⟨Q₂_raw, m2_to_xt2_s, xt1_to_m1_s, hQ2_norm, hQ2_rep, hm2_to_xt2_s, hxt1_to_m1_s⟩ :=
    patch2_build_op m₁ m₂ hm A₁ A₂ S_q G P Q₁ Q₂ B L hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf D
  have hQ2_rep : ∀ (w₂ : m₂.W) (ξ₂ : PlaneCoord → T.E), m₂.src.rel w₂ ξ₂ →
      d₁.glued.src.rel (Q₂_raw w₂) (fun y =>
        if |y 1| < 3 / 2 then
          S_q.g.toTrivialization.srcTransport xq0 y
            ((S_q.g.toTrivialization.srcTransport xt2 (y + L • planeDir 1)).symm (ξ₂ (y + L • planeDir 1)))
        else if y 1 ≤ 0 then ξ₂ (y + L • planeDir 1)
        else (1 - floerStep (y 1 - L / 2)) • S_q.g.toTrivialization.srcTransport xt1 (y + (-L) • planeDir 1)
          ((S_q.g.toTrivialization.srcTransport xt2 (y + L • planeDir 1)).symm (ξ₂ (y + L • planeDir 1)))) := hQ2_rep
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
          unfold floerCut; exact Real.smoothTransition.one_of_one_le (by linarith)
        rw [hfc1, one_smul]
      · have hzero : η_L2 (y + L • planeDir 1) = 0 := by
          refine hη_L2_supp _ ?_
          have h1 : (y + L • planeDir 1) 1 = y 1 + L := by simp [planeDir]
          rw [h1, abs_of_nonneg (by linarith)]; linarith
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
  have hglueY2_rep := D.glueY_rep 0 y₂ 0 η_y2 hrel0_m1 hy2_rel (fun _ _ => rfl) hy2_van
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
    have hsub' : d₁.glued.tgt.rel e₂ (fun y => (η_Q2 y + η_L2 (y + L • planeDir 1)) -
        ((show PlaneCoord →L[ℝ] T.E from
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
          else η_y2 (y + L • planeDir 1)))) := by
      simpa only [e₂, neg_one_smul, ← sub_eq_add_neg] using hsub
    exact tgt_ae_rep_of_ae2 d₁.glued.tgt hsub' (Filter.Eventually.of_forall fun y => by
      dsimp only [η_e2]
      simp only [ContinuousLinearMap.comp_zero, ite_self, zero_add])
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
        · rw [if_neg hlt, if_pos (by linarith)])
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
        have hnot3 : ¬ |y 1| < 3 / 2 := by rw [abs_of_pos (by linarith)]; linarith
        have hnot0 : ¬ y 1 ≤ 0 := by linarith
        rw [if_neg hnot3, if_neg hnot0, floerStep_one_of_one_le (by linarith), sub_self, zero_smul]; rfl)
    filter_upwards [hloc,
      ae_restrict_mem (isOpen_Ioi.preimage (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet]
      with y hyQ hy_gt
    have hy_gt' : L / 2 + 1 < y 1 := hy_gt
    have hnot3 : ¬ |y 1| < 3 / 2 := by rw [abs_of_pos (by linarith)]; linarith
    have hL2_0 : η_L2 (y + L • planeDir 1) = 0 := by
      refine hη_L2_supp _ ?_
      have h1 : (y + L • planeDir 1) 1 = y 1 + L := by simp [planeDir]
      rw [h1, abs_of_nonneg (by linarith)]; linarith
    have hy2_0 : η_y2 (y + L • planeDir 1) = 0 := by
      refine hy2_van _ ?_
      have h1 : (y + L • planeDir 1) 1 = y 1 + L := by simp [planeDir]
      rw [h1]; linarith
    change η_Q2 y + η_L2 (y + L • planeDir 1) - _ = 0
    rw [hyQ, Pi.zero_apply, hL2_0, if_neg hnot3, hy2_0, add_zero, sub_self]
  -- Region 3 (`|y 1| < 3 / 2`): build `z_neck_err : S_q.g.Y` with `‖z_neck_err‖ ≤ C_zne * ε_op * ‖w₂‖`
  obtain ⟨mul_nb2, hmul_nb2_n, hmul_nb2_rep⟩ := exists_axis_mul_src m₂.src hMnb2_nn
    (show ContDiff ℝ ∞ (fun s => neckBump2 (s - L)) from neckBump2_contDiff.comp (contDiff_id.sub contDiff_const))
    (R := L + 3) (cPos := 0) (cNeg := 0)
    (fun s hs => neckBump2_eq_zero (by rw [abs_of_nonneg (by linarith)]; linarith))
    (fun s hs => neckBump2_eq_zero (by rw [abs_of_nonpos (by linarith)]; linarith))
    (fun j hj s => by simpa only [sub_eq_add_neg] using B.h_nb2 (-L) j hj s)
  obtain ⟨mul_nb_y, hmul_nb_y_n, hmul_nb_y_rep⟩ := exists_axis_mul_tgt S_q.g.toTrivialization.tgtRef hMnb2_nn
    neckBump2_contDiff (R := 3) (cPos := 0) (cNeg := 0)
    (fun s hs => neckBump2_eq_zero (by rw [abs_of_nonneg (by linarith)]; linarith))
    (fun s hs => neckBump2_eq_zero (by rw [abs_of_nonpos (by linarith)]; linarith))
    (fun j hj s => by simpa only [add_zero] using B.h_nb2 0 j (hj.trans (Nat.sub_le _ _)) s)
  let v_neck : S_q.g.W := (S_q.g.toTrivialization.srcIso xt2).symm (m2_to_xt2_s (mul_nb2 w₂))
  have hv_neck_m2 : (S_q.g.toTrivialization.srcModel xt2).rel (m2_to_xt2_s (mul_nb2 w₂))
      (fun z' => neckBump2 (z' 1 - L) • ξ₂ z') := by
    have h1 := hm2_to_xt2_s _ _ (hmul_nb2_rep w₂ ξ₂ hξ₂)
    have hae : ∀ᵐ z' : PlaneCoord,
        stepCutoff (L / 2 - 7 / 4) (L / 2 - 3 / 2) ((z' + (0 : ℝ) • planeDir 1) 1) •
          (neckBump2 ((z' + (0 : ℝ) • planeDir 1) 1 - L) • ξ₂ (z' + (0 : ℝ) • planeDir 1)) =
        neckBump2 (z' 1 - L) • ξ₂ z' := Filter.Eventually.of_forall fun z' => by
      simp only [zero_smul, add_zero]
      by_cases hz : |z' 1 - L| < 2
      · rw [stepCutoff_eq_one (by linarith) (by linarith [(abs_lt.1 hz).1]), one_smul]
      · simp [neckBump2_eq_zero (not_lt.1 hz)]
    exact (S_q.g.toTrivialization.srcModel xt2).ae_rep _ _ _ h1 hae
      ((alongSet_congr ((S_q.g.toTrivialization.srcModel xt2).isRealization.rep_mem _ _ h1) (hae.mono fun _ h => h.symm)).1)
  have hv_neck_rep : S_q.g.toTrivialization.srcRef.rel v_neck
      (fun z' => (S_q.g.toTrivialization.srcTransport xt2 z').symm (neckBump2 (z' 1 - L) • ξ₂ z')) :=
    srcIso_symm_rep S_q xt2.2 _ _ hv_neck_m2
  have hv_neck_norm : ‖v_neck‖ ≤ C_vn * ‖w₂‖ := by
    have h1 : ‖v_neck‖ ≤ G.C_iso * ‖m2_to_xt2_s (mul_nb2 w₂)‖ := by
      have h := ((G.hV_iso _ hUq_t2).choose_spec.1 v_neck).2
      rwa [ContinuousLinearEquiv.apply_symm_apply] at h
    have h2 : ‖m2_to_xt2_s (mul_nb2 w₂)‖ ≤ G.C_eq * ‖mul_nb2 w₂‖ :=
      (norm_eq_m2_ws_pos_tail G xt2.2 (M_supp := L / 2 - 2) (by linarith)
        (fun z' hz' => hu_xt2 z' hz') (mul_nb2 w₂) _ _ (hmul_nb2_rep w₂ ξ₂ hξ₂) hv_neck_m2
        (fun z' hz' => by rw [neckBump2_eq_zero (by rw [abs_of_nonpos (by linarith : z' 1 - L ≤ 0)]; linarith), zero_smul])).1
    have h3 : ‖mul_nb2 w₂‖ ≤ axisMultConst k B.M_nb2 * ‖w₂‖ :=
      (mul_nb2.le_opNorm w₂).trans (mul_le_mul_of_nonneg_right hmul_nb2_n (norm_nonneg w₂))
    have hCeq_nn : 0 ≤ G.C_eq := by linarith [G.hC_eq_pos]
    calc ‖v_neck‖ ≤ G.C_iso * (G.C_eq * (axisMultConst k B.M_nb2 * ‖w₂‖)) :=
          h1.trans (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 hCeq_nn)) G.hC_iso_pos.le)
      _ = C_vn * ‖w₂‖ := by dsimp [C_vn]; ring
  let z_neck_err : S_q.g.Y :=
    sqShiftTgt S_q (-L) (mul_nb_y ((S_q.g.toTrivialization.pull S_q.D xq0 -
        S_q.g.toTrivialization.pull S_q.D xsq) (sqShiftSrc S_q L v_neck))) +
    (S_q.g.toTrivialization.pull S_q.D xsq - S_q.g.toTrivialization.pull S_q.D xt2) v_neck
  have hzne_norm : ‖z_neck_err‖ ≤ C_zne * ε_op * ‖w₂‖ := by
    let Δ₁ := S_q.g.toTrivialization.pull S_q.D xq0 - S_q.g.toTrivialization.pull S_q.D xsq
    let Δ₂ := S_q.g.toTrivialization.pull S_q.D xsq - S_q.g.toTrivialization.pull S_q.D xt2
    obtain ⟨η_Δ₁, hη_Δ₁⟩ := S_q.g.toTrivialization.tgtRef.isRealization.exists_rep (Δ₁ (sqShiftSrc S_q L v_neck))
    have hsh_y : ‖sqShiftTgt S_q (-L) (mul_nb_y (Δ₁ (sqShiftSrc S_q L v_neck)))‖ ≤
        G.C_a₀ * Real.exp (δ * L) * ‖mul_nb_y (Δ₁ (sqShiftSrc S_q L v_neck))‖ :=
      sqShiftTgt_origin_to_pos_le G (by linarith) _ _ (hmul_nb_y_rep _ _ hη_Δ₁)
        (fun y hy => by rw [neckBump2_eq_zero hy, zero_smul])
    have hsh_w : ‖sqShiftSrc S_q L v_neck‖ ≤
        G.C_a₀ * Real.exp (δ * G.a₀) * Real.exp (-δ * L) * ‖v_neck‖ :=
      sqShiftSrc_pos_to_origin_le G (by linarith) _ _ hv_neck_rep
        (fun z' hz' => by rw [neckBump2_eq_zero (by rw [abs_of_nonpos (by linarith : z' 1 - L ≤ 0)]; linarith), zero_smul, ContinuousLinearEquiv.map_zero])
    have hcancel : Real.exp (δ * L) * Real.exp (-δ * L) = 1 := by rw [← Real.exp_add]; simp
    have hΔ₁_le : ‖Δ₁‖ ≤ ε_op := by
      dsimp [Δ₁, ε_op]; linarith [norm_nonneg (S_q.g.toTrivialization.pull S_q.D xt1 - S_q.g.toTrivialization.pull S_q.D xsq),
        norm_nonneg (S_q.g.toTrivialization.pull S_q.D xt2 - S_q.g.toTrivialization.pull S_q.D xsq)]
    have hΔ₂_le : ‖Δ₂‖ ≤ ε_op := by
      have hneg : ‖Δ₂‖ = ‖S_q.g.toTrivialization.pull S_q.D xt2 - S_q.g.toTrivialization.pull S_q.D xsq‖ := by
        rw [← norm_neg]; congr 1; ext v; simp [Δ₂]
      rw [hneg]; dsimp [ε_op]
      linarith [norm_nonneg (S_q.g.toTrivialization.pull S_q.D xq0 - S_q.g.toTrivialization.pull S_q.D xsq),
        norm_nonneg (S_q.g.toTrivialization.pull S_q.D xt1 - S_q.g.toTrivialization.pull S_q.D xsq)]
    have hCa0_nn : 0 ≤ G.C_a₀ := by linarith [G.hC_a₀_pos]
    have hmul_y_nn : 0 ≤ axisMultConst (k - 1) B.M_nb2 := axisMultConst_nonneg (k - 1) hMnb2_nn
    have ht1 : ‖sqShiftTgt S_q (-L) (mul_nb_y (Δ₁ (sqShiftSrc S_q L v_neck)))‖ ≤
        G.C_a₀ * axisMultConst (k - 1) B.M_nb2 * G.C_a₀ * Real.exp (δ * G.a₀) * ε_op * ‖v_neck‖ := by
      have hm := (mul_nb_y.le_opNorm (Δ₁ (sqShiftSrc S_q L v_neck))).trans
        (mul_le_mul_of_nonneg_right hmul_nb_y_n (norm_nonneg _))
      have hd := (Δ₁.le_opNorm (sqShiftSrc S_q L v_neck)).trans
        (mul_le_mul_of_nonneg_right hΔ₁_le (norm_nonneg _))
      calc ‖sqShiftTgt S_q (-L) (mul_nb_y (Δ₁ (sqShiftSrc S_q L v_neck)))‖
          ≤ G.C_a₀ * Real.exp (δ * L) * (axisMultConst (k - 1) B.M_nb2 *
              (ε_op * (G.C_a₀ * Real.exp (δ * G.a₀) * Real.exp (-δ * L) * ‖v_neck‖))) :=
            hsh_y.trans (mul_le_mul_of_nonneg_left (hm.trans (mul_le_mul_of_nonneg_left
              (hd.trans (mul_le_mul_of_nonneg_left hsh_w hε_nn)) hmul_y_nn)) (by positivity))
        _ = G.C_a₀ * axisMultConst (k - 1) B.M_nb2 * G.C_a₀ * Real.exp (δ * G.a₀) * ε_op *
              (Real.exp (δ * L) * Real.exp (-δ * L)) * ‖v_neck‖ := by ring
        _ = G.C_a₀ * axisMultConst (k - 1) B.M_nb2 * G.C_a₀ * Real.exp (δ * G.a₀) * ε_op * ‖v_neck‖ := by
              rw [hcancel, mul_one]
    have ht2 : ‖Δ₂ v_neck‖ ≤ ε_op * ‖v_neck‖ :=
      (Δ₂.le_opNorm v_neck).trans (mul_le_mul_of_nonneg_right hΔ₂_le (norm_nonneg v_neck))
    calc ‖z_neck_err‖ ≤ ‖sqShiftTgt S_q (-L) (mul_nb_y (Δ₁ (sqShiftSrc S_q L v_neck)))‖ + ‖Δ₂ v_neck‖ :=
          norm_add_le _ _
      _ ≤ (G.C_a₀ * axisMultConst (k - 1) B.M_nb2 * G.C_a₀ * Real.exp (δ * G.a₀) + 1) * ε_op * ‖v_neck‖ := by
          linarith
      _ ≤ (G.C_a₀ * axisMultConst (k - 1) B.M_nb2 * G.C_a₀ * Real.exp (δ * G.a₀) + 1) * ε_op * (C_vn * ‖w₂‖) :=
          mul_le_mul_of_nonneg_left hv_neck_norm (by positivity)
      _ = C_zne * ε_op * ‖w₂‖ := by dsimp [C_zne]; ring
  obtain ⟨η_zne, hη_zne⟩ := S_q.g.toTrivialization.tgtRef.isRealization.exists_rep z_neck_err
  have hzne_neck_ae : ∀ᵐ y ∂volume.restrict {y : PlaneCoord | y 1 ∈ Set.Ioo (-(3 / 2) : ℝ) (3 / 2)},
      ((S_q.g.toTrivialization.tgtTransport xq0 y).symm).toContinuousLinearMap.comp (η_e2 y) =
      η_zne (y + L • planeDir 1) := by
    obtain ⟨η_pxq0, hη_pxq0⟩ := S_q.g.toTrivialization.tgtRef.isRealization.exists_rep
      (S_q.g.toTrivialization.pull S_q.D xq0 (sqShiftSrc S_q L v_neck))
    obtain ⟨η_psq0, hη_psq0⟩ := S_q.g.toTrivialization.tgtRef.isRealization.exists_rep
      (S_q.g.toTrivialization.pull S_q.D xsq (sqShiftSrc S_q L v_neck))
    obtain ⟨η_pxt2, hη_pxt2⟩ := S_q.g.toTrivialization.tgtRef.isRealization.exists_rep
      (S_q.g.toTrivialization.pull S_q.D xt2 v_neck)
    have hcomm_sq : S_q.g.toTrivialization.pull S_q.D xsq v_neck =
        sqShiftTgt S_q (-L) (S_q.g.toTrivialization.pull S_q.D xsq (sqShiftSrc S_q L v_neck)) := by
      have h1 := pull_sq_comm_shift S_q L v_neck
      have h2 := congrArg (sqShiftTgt S_q (-L)) h1
      have h3 := congrArg (fun F => F (S_q.g.toTrivialization.pull S_q.D xsq v_neck)) (sqShiftTgt_comp S_q (-L) L)
      simp only [ContinuousLinearMap.comp_apply, neg_add_cancel] at h3
      have hid : sqShiftTgt S_q 0 = ContinuousLinearMap.id ℝ S_q.g.Y := by
        ext u; obtain ⟨η, hη⟩ := S_q.g.toTrivialization.tgtRef.isRealization.exists_rep u
        exact tgt_eq_of_ae' S_q.g.toTrivialization.tgtRef (sqShiftTgt_rep S_q 0 u η hη) hη
          (Filter.Eventually.of_forall fun y => by simp)
      rw [hid, ContinuousLinearMap.id_apply] at h3
      exact h3.symm.trans h2.symm
    have hrel_zne_sum : S_q.g.toTrivialization.tgtRef.rel z_neck_err
        (fun z' => neckBump2 ((z' + (-L) • planeDir 1) 1) • (η_pxq0 (z' + (-L) • planeDir 1) - η_psq0 (z' + (-L) • planeDir 1)) +
          (η_psq0 (z' + (-L) • planeDir 1) - η_pxt2 z')) := by
      have hsub1 := S_q.g.toTrivialization.tgtRef.isRealization.rel_add _ _ _ _ hη_pxq0
        (S_q.g.toTrivialization.tgtRef.isRealization.rel_smul (-1) _ _ hη_psq0)
      have hsub1' : S_q.g.toTrivialization.tgtRef.rel
          ((S_q.g.toTrivialization.pull S_q.D xq0 - S_q.g.toTrivialization.pull S_q.D xsq) (sqShiftSrc S_q L v_neck))
          (fun y => η_pxq0 y - η_psq0 y) := by
        simpa only [neg_one_smul, ← sub_eq_add_neg] using hsub1
      have hsh1 := sqShiftTgt_rep S_q (-L) _ _ (hmul_nb_y_rep _ _ hsub1')
      have hsh_psq := sqShiftTgt_rep S_q (-L) _ _ hη_psq0
      rw [← hcomm_sq] at hsh_psq
      have hsub2 := S_q.g.toTrivialization.tgtRef.isRealization.rel_add _ _ _ _ hsh_psq
        (S_q.g.toTrivialization.tgtRef.isRealization.rel_smul (-1) _ _ hη_pxt2)
      have hsub2' : S_q.g.toTrivialization.tgtRef.rel
          ((S_q.g.toTrivialization.pull S_q.D xsq - S_q.g.toTrivialization.pull S_q.D xt2) v_neck)
          (fun z' => η_psq0 (z' + (-L) • planeDir 1) - η_pxt2 z') := by
        simpa only [neg_one_smul, ← sub_eq_add_neg] using hsub2
      exact S_q.g.toTrivialization.tgtRef.isRealization.rel_add _ _ _ _ hsh1 hsub2'
    have hzne_ae_z' : ∀ᵐ z' : PlaneCoord, η_zne z' =
        neckBump2 ((z' + (-L) • planeDir 1) 1) • (η_pxq0 (z' + (-L) • planeDir 1) - η_psq0 (z' + (-L) • planeDir 1)) +
        (η_psq0 (z' + (-L) • planeDir 1) - η_pxt2 z') := by
      have hsub := S_q.g.toTrivialization.tgtRef.isRealization.rel_add _ _ _ _ hη_zne
        (S_q.g.toTrivialization.tgtRef.isRealization.rel_smul (-1) _ _ hrel_zne_sum)
      have hn := S_q.g.toTrivialization.tgtRef.isRealization.norm_rep _ _ hsub
      rw [neg_one_smul, add_neg_cancel, norm_zero] at hn
      have h0 := targetSpace_ae_zero_of_nrm_zero S_q.g.toTrivialization.tgtRef.choice
        (S_q.g.toTrivialization.tgtRef.isRealization.rep_mem _ _ hsub) hn.symm
      filter_upwards [h0] with z' hz'
      simp only [Pi.add_apply, Pi.smul_apply, neg_one_smul] at hz'
      exact eq_of_sub_eq_zero (by rwa [sub_eq_add_neg])
    have hloc_xq0 : ∀ᵐ y ∂volume.restrict {y : PlaneCoord | y 1 ∈ Set.Ioo (-(3 / 2) : ℝ) (3 / 2)},
        η_Q2 y = (S_q.g.toTrivialization.tgtTransport xq0 y).toContinuousLinearMap.comp (η_pxq0 y) := by
      have hDxq : S_q.D xq0 (S_q.g.toTrivialization.srcIso xq0 (sqShiftSrc S_q L v_neck)) =
          S_q.g.toTrivialization.tgtIso xq0 (S_q.g.toTrivialization.pull S_q.D xq0 (sqShiftSrc S_q L v_neck)) :=
        ((S_q.g.toTrivialization.tgtIso xq0).apply_symm_apply _).symm
      have htgt_xq0 := S_q.g.toTrivialization.tgt_rep xq0 _ _ hη_pxq0
      rw [← hDxq] at htgt_xq0
      exact floerStageDeriv_local_eq (S_q.hD xq0) d₁.glued.models (Set.Ioo (-(3 / 2) : ℝ) (3 / 2)) isOpen_Ioo
        (fun s hs => (hHJ_xq0 s (abs_lt.2 hs)).1)
        (fun s hs => (hHJ_xq0 s (abs_lt.2 hs)).2)
        (fun y hy => (hu_xq0 y (abs_lt.2 hy)).symm)
        (S_q.g.toTrivialization.src_rep xq0 _ _ (sqShiftSrc_rep S_q L _ _ hv_neck_rep))
        htgt_xq0 (hQ2_rep w₂ ξ₂ hξ₂) hη_Q2 (by
          filter_upwards [ae_restrict_mem (isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet]
            with y hy
          have hlt : |y 1| < 3 / 2 := abs_lt.2 hy
          have hnb1 : neckBump2 ((y + L • planeDir 1) 1 - L) = 1 := by
            have : (y + L • planeDir 1) 1 - L = y 1 := by simp [planeDir]
            rw [this]; exact neckBump2_eq_one hlt.le
          simp only [if_pos hlt, floerTransportSection, hnb1, one_smul])
    have hloc_xt2 : ∀ᵐ z' ∂volume.restrict {z' : PlaneCoord | z' 1 ∈ Set.Ioo (L - 3 / 2) (L + 3 / 2)},
        η_m2 z' = (S_q.g.toTrivialization.tgtTransport xt2 z').toContinuousLinearMap.comp (η_pxt2 z') := by
      have hDxt2 : S_q.D xt2 (S_q.g.toTrivialization.srcIso xt2 v_neck) =
          S_q.g.toTrivialization.tgtIso xt2 (S_q.g.toTrivialization.pull S_q.D xt2 v_neck) :=
        ((S_q.g.toTrivialization.tgtIso xt2).apply_symm_apply _).symm
      have htgt_xt2 := S_q.g.toTrivialization.tgt_rep xt2 _ _ hη_pxt2
      rw [← hDxt2] at htgt_xt2
      have hsrc_xt2 : (S_q.g.toTrivialization.srcModel xt2).rel (S_q.g.toTrivialization.srcIso xt2 v_neck)
          (fun z' => neckBump2 (z' 1 - L) • ξ₂ z') := by
        dsimp only [v_neck]; rw [ContinuousLinearEquiv.apply_symm_apply]; exact hv_neck_m2
      exact floerStageDeriv_local_eq (S_q.hD xt2) m₂.models (Set.Ioo (L - 3 / 2) (L + 3 / 2)) isOpen_Ioo
        (fun s hs => (hHJ_xt2 s (by linarith [hs.1])).1)
        (fun s hs => (hHJ_xt2 s (by linarith [hs.1])).2)
        (fun z' hz' => (hu_xt2 z' (by linarith [hz'.1])).symm)
        hsrc_xt2 htgt_xt2 hξ₂ hη_m2 (by
          filter_upwards [ae_restrict_mem (isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet]
            with z' hz'
          have hnb1 : neckBump2 (z' 1 - L) = 1 := neckBump2_eq_one (abs_le.2 ⟨by linarith [hz'.1], by linarith [hz'.2]⟩)
          rw [hnb1, one_smul])
    have hloc_xt2_sh : ∀ᵐ y ∂volume.restrict {y : PlaneCoord | y 1 ∈ Set.Ioo (-(3 / 2) : ℝ) (3 / 2)},
        η_m2 (y + L • planeDir 1) =
          (S_q.g.toTrivialization.tgtTransport xt2 (y + L • planeDir 1)).toContinuousLinearMap.comp
            (η_pxt2 (y + L • planeDir 1)) := by
      rw [ae_restrict_axis_iff2 isOpen_Ioo] at hloc_xt2 ⊢
      have hmp := (measurePreserving_add_right volume (L • planeDir 1)).quasiMeasurePreserving.ae hloc_xt2
      filter_upwards [hmp] with y hy hyS
      have h1 : (y + L • planeDir 1) 1 = y 1 + L := by simp [planeDir]
      exact hy ⟨by rw [h1]; linarith [hyS.1], by rw [h1]; linarith [hyS.2]⟩
    have hzne_sh := (measurePreserving_add_right volume (L • planeDir 1)).quasiMeasurePreserving.ae hzne_ae_z'
    have hm2_sh := (measurePreserving_add_right volume (L • planeDir 1)).quasiMeasurePreserving.ae hm2_y2
    filter_upwards [hloc_xq0, hloc_xt2_sh, ae_restrict_of_ae hzne_sh, ae_restrict_of_ae hm2_sh,
      ae_restrict_mem (isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet]
      with y hyQ hym2 hyz hys hyS
    have hlt : |y 1| < 3 / 2 := abs_lt.2 hyS
    have hc : y + L • planeDir 1 + (-L) • planeDir 1 = y := by
      rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
    rw [hc] at hyz
    have hnb1 : neckBump2 (y 1) = 1 := neckBump2_eq_one hlt.le
    rw [hnb1, one_smul] at hyz
    have hL2_0 : η_L2 (y + L • planeDir 1) = 0 := by
      refine hη_L2_supp _ ?_
      have h1 : (y + L • planeDir 1) 1 = y 1 + L := by simp [planeDir]
      rw [h1, abs_of_nonneg (by linarith [hyS.1])]; linarith [hyS.1]
    rw [hL2_0, zero_add] at hys
    change ((S_q.g.toTrivialization.tgtTransport xq0 y).symm).toContinuousLinearMap.comp
      (η_Q2 y + η_L2 (y + L • planeDir 1) - _) = η_zne (y + L • planeDir 1)
    rw [if_pos hlt, hL2_0, add_zero, ← hys, hyQ, hym2, hyz]
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearEquiv.coe_coe, map_sub, ContinuousLinearEquiv.symm_apply_apply]
    abel
  -- COMPONENT 2: `‖(D.splitY e₂).2‖ ≤ C_c2 * ε_op * ‖w₂‖`
  have hcomp2 : ‖(D.splitY e₂).2‖ ≤ C_c2 * ε_op * ‖w₂‖ := by
    let φ₂ : ℝ → ℝ := fun z' => (1 - floerStep (z' - L)) * neckCut17 (z' - L)
    have hφ₂_cd : ContDiff ℝ ∞ φ₂ :=
      (contDiff_const.sub (floerStep_contDiff.comp (contDiff_id.sub contDiff_const))).mul
        (neckCut17_contDiff.comp (contDiff_id.sub contDiff_const))
    have hφ₂_bd : ∀ j ≤ k - 1, ∀ s : ℝ, |iteratedDeriv j φ₂ s| ≤ M_sn17 := fun j hj s =>
      iteratedDeriv_mul_bound (le_trans hMstep_nn (le_max_left _ _))
        (contDiff_const.sub (floerStep_contDiff.comp (contDiff_id.sub contDiff_const)))
        (neckCut17_contDiff.comp (contDiff_id.sub contDiff_const))
        (fun i hi s' => by simpa only [sub_eq_add_neg] using (B.h_one_sub_step (-L) i hi s').trans (le_max_left _ _))
        (fun i hi s' => by simpa only [sub_eq_add_neg] using (B.h_n17 (-L) i hi s').trans (le_max_right _ _))
        j (hj.trans (Nat.sub_le _ _)) s
    obtain ⟨mul_φ₂, hmul_φ₂_n, hmul_φ₂_rep⟩ := exists_axis_mul_tgt S_q.g.toTrivialization.tgtRef hMsn17_nn
      hφ₂_cd (R := L + 2) (cPos := 0) (cNeg := 0)
      (fun s hs => by dsimp only [φ₂]; rw [floerStep_one_of_one_le (by linarith : 1 ≤ s - L), sub_self, zero_mul])
      (fun s hs => by dsimp only [φ₂]; rw [neckCut17_eq_zero (by rw [abs_of_nonpos (by linarith : s - L ≤ 0)]; linarith), mul_zero]) hφ₂_bd
    let z₂_err : S_q.g.Y := mul_φ₂ z_neck_err
    let yt2_err := S_q.g.toTrivialization.tgtIso xt2 z₂_err
    have hyt2_rep := S_q.g.toTrivialization.tgt_rep xt2 z₂_err _ (hmul_φ₂_rep z_neck_err η_zne hη_zne)
    obtain ⟨_, hsy2⟩ := D.splitY_rep e₂ η_e2 he2_rep
    have hrep_eq_ae : ∀ᵐ z' : PlaneCoord,
        (1 - floerStep (z' 1 - L)) • (if |(z' + (-L) • planeDir 1) 1| < 3 / 2 then
          ((S_q.g.toTrivialization.tgtTransport xt2 (z' + (-L) • planeDir 1 + L • planeDir 1)).toContinuousLinearMap.comp
            ((S_q.g.toTrivialization.tgtTransport xq0 (z' + (-L) • planeDir 1)).symm).toContinuousLinearMap).comp
            (η_e2 (z' + (-L) • planeDir 1))
        else η_e2 (z' + (-L) • planeDir 1)) =
        (S_q.g.toTrivialization.tgtTransport xt2 z').toContinuousLinearMap.comp (φ₂ (z' 1) • η_zne z') := by
      have he2_neg_z' : ∀ᵐ z' ∂volume.restrict {z' : PlaneCoord | z' 1 ∈ Set.Iio (L - 1)},
          η_e2 (z' + (-L) • planeDir 1) = 0 := by
        rw [ae_restrict_axis_iff2 isOpen_Iio] at he2_neg ⊢
        have hmp := (measurePreserving_add_right volume ((-L) • planeDir 1)).quasiMeasurePreserving.ae he2_neg
        filter_upwards [hmp] with z' hz' hzS
        exact hz' (show (z' + (-L) • planeDir 1) 1 < -1 by
          have : (z' + (-L) • planeDir 1) 1 = z' 1 - L := by simp [planeDir]; ring
          rw [this]; linarith [show z' 1 < L - 1 from hzS])
      have hzne_z' : ∀ᵐ z' ∂volume.restrict {z' : PlaneCoord | z' 1 ∈ Set.Ioo (L - 3 / 2) (L + 3 / 2)},
          ((S_q.g.toTrivialization.tgtTransport xq0 (z' + (-L) • planeDir 1)).symm).toContinuousLinearMap.comp
            (η_e2 (z' + (-L) • planeDir 1)) = η_zne z' := by
        rw [ae_restrict_axis_iff2 isOpen_Ioo] at hzne_neck_ae ⊢
        have hmp := (measurePreserving_add_right volume ((-L) • planeDir 1)).quasiMeasurePreserving.ae hzne_neck_ae
        filter_upwards [hmp] with z' hz' hzS
        have hc : z' + (-L) • planeDir 1 + L • planeDir 1 = z' := by
          rw [add_assoc, ← add_smul, neg_add_cancel, zero_smul, add_zero]
        have h1 : (z' + (-L) • planeDir 1) 1 = z' 1 - L := by simp [planeDir]; ring
        have hres := hz' ⟨by rw [h1]; linarith [hzS.1], by rw [h1]; linarith [hzS.2]⟩
        rwa [hc] at hres
      refine ae_of_open_cover_axis4 (S₁ := Set.Ioi (L + 1)) (S₂ := Set.Ioo (L - 17 / 16) (L + 3 / 2))
        (S₃ := Set.Ioo (L - 3 / 2) (L - 1)) (S₄ := Set.Iio (L - 9 / 8))
        isOpen_Ioi isOpen_Ioo isOpen_Ioo isOpen_Iio
        (fun s => by
          by_cases h1 : L + 1 < s; · exact Or.inl h1
          by_cases h2 : L - 17 / 16 < s; · exact Or.inr (Or.inl ⟨h2, by linarith⟩)
          by_cases h3 : L - 3 / 2 < s; · exact Or.inr (Or.inr (Or.inl ⟨h3, by linarith⟩))
          exact Or.inr (Or.inr (Or.inr (show s < L - 9 / 8 by linarith))))
        (by
          filter_upwards [ae_restrict_mem (isOpen_Ioi.preimage (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet]
            with z' hz'
          have hs1 : floerStep (z' 1 - L) = 1 := floerStep_one_of_one_le (by linarith [show L + 1 < z' 1 from hz'])
          rw [hs1, sub_self, zero_smul]; dsimp only [φ₂]; rw [hs1, sub_self, zero_mul, zero_smul, ContinuousLinearMap.comp_zero])
        (by
          have hsub : {z' : PlaneCoord | z' 1 ∈ Set.Ioo (L - 17 / 16) (L + 3 / 2)} ⊆
              {z' : PlaneCoord | z' 1 ∈ Set.Ioo (L - 3 / 2) (L + 3 / 2)} :=
            fun z' hz' => ⟨by linarith [hz'.1], hz'.2⟩
          filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hzne_z',
            ae_restrict_mem (isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet]
            with z' hz' hzS
          have h1 : (z' + (-L) • planeDir 1) 1 = z' 1 - L := by simp [planeDir]; ring
          have hc : z' + (-L) • planeDir 1 + L • planeDir 1 = z' := by
            rw [add_assoc, ← add_smul, neg_add_cancel, zero_smul, add_zero]
          have hlt : |(z' + (-L) • planeDir 1) 1| < 3 / 2 := by rw [h1, abs_lt]; exact ⟨by linarith [hzS.1], by linarith [hzS.2]⟩
          have hT2 : S_q.g.toTrivialization.tgtTransport xt2 (z' + (-L) • planeDir 1 + L • planeDir 1) =
              S_q.g.toTrivialization.tgtTransport xt2 z' := congrArg _ hc
          rw [if_pos hlt, hT2]
          by_cases hge : 1 ≤ z' 1 - L
          · have hs1 : floerStep (z' 1 - L) = 1 := floerStep_one_of_one_le hge
            rw [hs1, sub_self, zero_smul]; dsimp only [φ₂]; rw [hs1, sub_self, zero_mul, zero_smul, ContinuousLinearMap.comp_zero]
          · have h17 : neckCut17 (z' 1 - L) = 1 := neckCut17_eq_one (abs_le.2 ⟨by linarith [hzS.1], by linarith⟩)
            ext v
            have hv := congrArg (fun L => L v) hz'
            simp only [φ₂, h17, mul_one, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
              _root_.map_smul] at hv ⊢
            rw [← hv])
        (by
          have hsub1 : {z' : PlaneCoord | z' 1 ∈ Set.Ioo (L - 3 / 2) (L - 1)} ⊆
              {z' : PlaneCoord | z' 1 ∈ Set.Iio (L - 1)} := fun z' hz' => hz'.2
          have hsub2 : {z' : PlaneCoord | z' 1 ∈ Set.Ioo (L - 3 / 2) (L - 1)} ⊆
              {z' : PlaneCoord | z' 1 ∈ Set.Ioo (L - 3 / 2) (L + 3 / 2)} :=
            fun z' hz' => ⟨hz'.1, by linarith [hz'.2]⟩
          filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub1 he2_neg_z',
            ae_restrict_of_ae_restrict_of_subset hsub2 hzne_z']
            with z' h0 hz'
          have hzne0 : η_zne z' = 0 := by rw [← hz', h0, ContinuousLinearMap.comp_zero]
          rw [h0, ContinuousLinearMap.comp_zero, ite_self, smul_zero, hzne0, smul_zero, ContinuousLinearMap.comp_zero])
        (by
          have hsub3 : {z' : PlaneCoord | z' 1 ∈ Set.Iio (L - 9 / 8)} ⊆
              {z' : PlaneCoord | z' 1 ∈ Set.Iio (L - 1)} :=
            fun z' hz' => show z' 1 < L - 1 by linarith [show z' 1 < L - 9 / 8 from hz']
          filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub3 he2_neg_z',
            ae_restrict_mem (isOpen_Iio.preimage (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet]
            with z' h0 hz'
          have h17 : neckCut17 (z' 1 - L) = 0 := neckCut17_eq_zero (by rw [abs_of_neg (by linarith [show z' 1 < L - 9 / 8 from hz'])]; linarith [show z' 1 < L - 9 / 8 from hz'])
          rw [h0, ContinuousLinearMap.comp_zero, ite_self, smul_zero]; dsimp only [φ₂]; rw [h17, mul_zero, zero_smul, ContinuousLinearMap.comp_zero])
    have hm2_rel_eq := m₂.tgt.ae_rep _ _ _ hsy2 hrep_eq_ae (by
      obtain ⟨hp, ha, hc⟩ := (mem_targetCarrier_iff (x := m₂.stage.includeData.1)).1
        (m₂.tgt.isRealization.rep_mem _ _ hsy2)
      refine (mem_targetCarrier_iff (x := m₂.stage.includeData.1)).2 ⟨?_, ?_, fun d => ?_⟩
      · have hmp := (measurePreserving_add_right volume (planeDir 0)).quasiMeasurePreserving.ae hrep_eq_ae
        filter_upwards [hp, hrep_eq_ae, hmp] with z' hzp h1 h2; rw [← h2, hzp, h1]
      · filter_upwards [ha, hrep_eq_ae] with z' hza h1 v; rw [← h1]; exact hza v
      · exact (alongSet_congr (hc d) (hrep_eq_ae.mono fun z' hz' => congrArg (fun L => L (planeDir d)) hz'.symm)).1)
    have hn1 : ‖(D.splitY e₂).2‖ ≤ G.C_eq * ‖yt2_err‖ :=
      (norm_eq_m2_ys_pos_tail G xt2.2 (M_supp := L / 2 - 2) (by linarith)
        (fun z' hz' => hu_xt2 z' hz') (D.splitY e₂).2 yt2_err _ hm2_rel_eq hyt2_rep (fun z' hz' => by
          dsimp only [φ₂]; rw [neckCut17_eq_zero (by rw [abs_of_nonpos (by linarith : z' 1 - L ≤ 0)]; linarith), mul_zero, zero_smul, ContinuousLinearMap.comp_zero])).2
    have hn2 : ‖yt2_err‖ ≤ G.C_iso * ‖z₂_err‖ := ((G.hV_iso _ hUq_t2).choose_spec.2 z₂_err).1
    have hn3 : ‖z₂_err‖ ≤ axisMultConst (k - 1) M_sn17 * ‖z_neck_err‖ :=
      (mul_φ₂.le_opNorm z_neck_err).trans (mul_le_mul_of_nonneg_right hmul_φ₂_n (norm_nonneg z_neck_err))
    have hCeq_nn : 0 ≤ G.C_eq := by linarith [G.hC_eq_pos]
    calc ‖(D.splitY e₂).2‖
        ≤ G.C_eq * (G.C_iso * (axisMultConst (k - 1) M_sn17 * (C_zne * ε_op * ‖w₂‖))) :=
          hn1.trans (mul_le_mul_of_nonneg_left (hn2.trans (mul_le_mul_of_nonneg_left
            (hn3.trans (mul_le_mul_of_nonneg_left hzne_norm (axisMultConst_nonneg (k - 1) hMsn17_nn)))
            G.hC_iso_pos.le)) hCeq_nn)
      _ = C_c2 * ε_op * ‖w₂‖ := by dsimp [C_c2]; ring
  -- COMPONENT 1: partition `(D.splitY e₂).1` by `neckCut17 (z 1 + L) + (1 - neckCut17 (z 1 + L))`
  obtain ⟨mul_n17_1, hmul_n17_1_n, hmul_n17_1_rep⟩ := exists_axis_mul_tgt m₁.tgt hMn17_nn
    (show ContDiff ℝ ∞ (fun s => neckCut17 (s + L)) from neckCut17_contDiff.comp (contDiff_id.add contDiff_const))
    (R := L + 2) (cPos := 0) (cNeg := 0)
    (fun s hs => neckCut17_eq_zero (by rw [abs_of_nonneg (by linarith)]; linarith))
    (fun s hs => neckCut17_eq_zero (by rw [abs_of_nonpos (by linarith)]; linarith))
    (fun j hj s => B.h_n17 L j (hj.trans (Nat.sub_le _ _)) s)
  obtain ⟨mul_ext17_1, hmul_ext17_1_n, hmul_ext17_1_rep⟩ := exists_axis_mul_tgt m₁.tgt hMn17_nn
    (show ContDiff ℝ ∞ (fun s => 1 - neckCut17 (s + L)) from contDiff_const.sub (neckCut17_contDiff.comp (contDiff_id.add contDiff_const)))
    (R := L + 2) (cPos := 1) (cNeg := 1)
    (fun s hs => by rw [neckCut17_eq_zero (by rw [abs_of_nonneg (by linarith : 0 ≤ s + L)]; linarith), sub_zero])
    (fun s hs => by rw [neckCut17_eq_zero (by rw [abs_of_nonpos (by linarith : s + L ≤ 0)]; linarith), sub_zero])
    (fun j hj s => B.h_one_sub_n17 L j (hj.trans (Nat.sub_le _ _)) s)
  obtain ⟨hsy1, _⟩ := D.splitY_rep e₂ η_e2 he2_rep
  have hpart1 : (D.splitY e₂).1 = mul_n17_1 (D.splitY e₂).1 + mul_ext17_1 (D.splitY e₂).1 := by
    have hsum := m₁.tgt.isRealization.rel_add _ _ _ _ (hmul_n17_1_rep _ _ hsy1) (hmul_ext17_1_rep _ _ hsy1)
    exact tgt_eq_of_ae' m₁.tgt hsy1 hsum (Filter.Eventually.of_forall fun z => by
      simp only [Pi.add_apply, ← add_smul, add_sub_cancel, one_smul])
  -- Piece 1A: `‖mul_n17_1 (D.splitY e₂).1‖ ≤ C_1A * ε_op * ‖w₂‖`
  have hpiece1A : ‖mul_n17_1 (D.splitY e₂).1‖ ≤ C_1A * ε_op * ‖w₂‖ := by
    obtain ⟨mul_nb_z', hmul_nb_z'_n, hmul_nb_z'_rep⟩ := exists_axis_mul_tgt S_q.g.toTrivialization.tgtRef hMnb2_nn
      (show ContDiff ℝ ∞ (fun s => neckBump2 (s - L)) from neckBump2_contDiff.comp (contDiff_id.sub contDiff_const))
      (R := L + 3) (cPos := 0) (cNeg := 0)
      (fun s hs => neckBump2_eq_zero (by rw [abs_of_nonneg (by linarith)]; linarith))
      (fun s hs => neckBump2_eq_zero (by rw [abs_of_nonpos (by linarith)]; linarith))
      (fun j hj s => by simpa only [sub_eq_add_neg] using B.h_nb2 (-L) j (hj.trans (Nat.sub_le _ _)) s)
    let φ₁ : ℝ → ℝ := fun z => floerStep (z + L) * neckCut17 (z + L)
    have hφ₁_cd : ContDiff ℝ ∞ φ₁ :=
      (floerStep_contDiff.comp (contDiff_id.add contDiff_const)).mul
        (neckCut17_contDiff.comp (contDiff_id.add contDiff_const))
    have hφ₁_bd : ∀ j ≤ k - 1, ∀ s : ℝ, |iteratedDeriv j φ₁ s| ≤ M_sn17 := fun j hj s =>
      iteratedDeriv_mul_bound (le_trans hMstep_nn (le_max_left _ _))
        (floerStep_contDiff.comp (contDiff_id.add contDiff_const))
        (neckCut17_contDiff.comp (contDiff_id.add contDiff_const))
        (fun i hi s' => (B.h_step L i hi s').trans (le_max_left _ _))
        (fun i hi s' => (B.h_n17 L i hi s').trans (le_max_right _ _))
        j (hj.trans (Nat.sub_le _ _)) s
    obtain ⟨mul_φ₁, hmul_φ₁_n, hmul_φ₁_rep⟩ := exists_axis_mul_tgt S_q.g.toTrivialization.tgtRef hMsn17_nn
      hφ₁_cd (R := L + 2) (cPos := 0) (cNeg := 0)
      (fun s hs => by dsimp only [φ₁]; rw [neckCut17_eq_zero (by rw [abs_of_nonneg (by linarith : 0 ≤ s + L)]; linarith), mul_zero])
      (fun s hs => by dsimp only [φ₁]; rw [neckCut17_eq_zero (by rw [abs_of_nonpos (by linarith : s + L ≤ 0)]; linarith), mul_zero]) hφ₁_bd
    let z₁_err : S_q.g.Y := mul_φ₁ (sqShiftTgt S_q (2 * L) (mul_nb_z' z_neck_err))
    let yt1_err := S_q.g.toTrivialization.tgtIso xt1 z₁_err
    have hyt1_rep := S_q.g.toTrivialization.tgt_rep xt1 z₁_err _
      (hmul_φ₁_rep _ _ (sqShiftTgt_rep S_q (2 * L) _ _ (hmul_nb_z'_rep z_neck_err η_zne hη_zne)))
    have h1A_rel := hmul_n17_1_rep _ _ hsy1
    have hzne_z : ∀ᵐ z ∂volume.restrict {z : PlaneCoord | z 1 ∈ Set.Ioo (-L - 3 / 2) (-L + 3 / 2)},
        ((S_q.g.toTrivialization.tgtTransport xq0 (z + L • planeDir 1)).symm).toContinuousLinearMap.comp
          (η_e2 (z + L • planeDir 1)) = η_zne (z + (2 * L) • planeDir 1) := by
      rw [ae_restrict_axis_iff2 isOpen_Ioo] at hzne_neck_ae ⊢
      have hmp := (measurePreserving_add_right volume (L • planeDir 1)).quasiMeasurePreserving.ae hzne_neck_ae
      filter_upwards [hmp] with z hz hzS
      have hc : z + L • planeDir 1 + L • planeDir 1 = z + (2 * L) • planeDir 1 := by
        rw [add_assoc, ← add_smul]; congr 2; ring
      have h1 : (z + L • planeDir 1) 1 = z 1 + L := by simp [planeDir]
      have hres := hz ⟨by rw [h1]; linarith [hzS.1], by rw [h1]; linarith [hzS.2]⟩
      rwa [hc] at hres
    have hae_1A : ∀ᵐ z : PlaneCoord,
        neckCut17 (z 1 + L) • (floerStep (z 1 + L) •
          (if |(z + L • planeDir 1) 1| < 3 / 2 then
            ((S_q.g.toTrivialization.tgtTransport xt1 (z + L • planeDir 1 + (-L) • planeDir 1)).toContinuousLinearMap.comp
              ((S_q.g.toTrivialization.tgtTransport xq0 (z + L • planeDir 1)).symm).toContinuousLinearMap).comp
              (η_e2 (z + L • planeDir 1))
          else η_e2 (z + L • planeDir 1))) =
        (S_q.g.toTrivialization.tgtTransport xt1 z).toContinuousLinearMap.comp
          (φ₁ (z 1) • (neckBump2 ((z + (2 * L) • planeDir 1) 1 - L) • η_zne (z + (2 * L) • planeDir 1))) := by
      refine ae_of_open_cover_axis4 (S₁ := Set.Iio (-L - 9 / 8)) (S₂ := Set.Ioo (-L - 3 / 2) (-L + 3 / 2))
        (S₃ := Set.Ioi (-L + 9 / 8)) (S₄ := Set.Ioi (-L + 9 / 8))
        isOpen_Iio isOpen_Ioo isOpen_Ioi isOpen_Ioi
        (fun s => by
          by_cases h1 : s < -L - 9 / 8; · exact Or.inl h1
          by_cases h2 : s < -L + 3 / 2; · exact Or.inr (Or.inl ⟨by linarith, h2⟩)
          exact Or.inr (Or.inr (Or.inl (show -L + 9 / 8 < s by linarith))))
        (by
          filter_upwards [ae_restrict_mem (isOpen_Iio.preimage (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet]
            with z hz
          have h17 : neckCut17 (z 1 + L) = 0 := neckCut17_eq_zero (by rw [abs_of_neg (by linarith [show z 1 < -L - 9 / 8 from hz])]; linarith [show z 1 < -L - 9 / 8 from hz])
          rw [h17, zero_smul]; dsimp only [φ₁]; rw [h17, mul_zero, zero_smul, ContinuousLinearMap.comp_zero])
        (by
          filter_upwards [hzne_z,
            ae_restrict_mem (isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet]
            with z hz hzS
          have h1 : (z + L • planeDir 1) 1 = z 1 + L := by simp [planeDir]
          have hc : z + L • planeDir 1 + (-L) • planeDir 1 = z := by
            rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
          have hlt : |(z + L • planeDir 1) 1| < 3 / 2 := by rw [h1, abs_lt]; exact ⟨by linarith [hzS.1], by linarith [hzS.2]⟩
          have hnb1 : neckBump2 ((z + (2 * L) • planeDir 1) 1 - L) = 1 := by
            have : (z + (2 * L) • planeDir 1) 1 - L = z 1 + L := by simp [planeDir]; ring
            rw [this]; exact neckBump2_eq_one (abs_le.2 ⟨by linarith [hzS.1], by linarith [hzS.2]⟩)
          have hT1 : S_q.g.toTrivialization.tgtTransport xt1 (z + L • planeDir 1 + (-L) • planeDir 1) =
              S_q.g.toTrivialization.tgtTransport xt1 z := congrArg _ hc
          rw [if_pos hlt, hT1, hnb1, one_smul]
          ext v
          have hv := congrArg (fun L => L v) hz
          simp only [φ₁, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, _root_.map_smul,
            smul_smul] at hv ⊢
          rw [← hv, mul_comm])
        (by
          filter_upwards [ae_restrict_mem (isOpen_Ioi.preimage (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet]
            with z hz
          have h17 : neckCut17 (z 1 + L) = 0 := neckCut17_eq_zero (by rw [abs_of_nonneg (by linarith [show -L + 9 / 8 < z 1 from hz])]; linarith [show -L + 9 / 8 < z 1 from hz])
          rw [h17, zero_smul]; dsimp only [φ₁]; rw [h17, mul_zero, zero_smul, ContinuousLinearMap.comp_zero])
        (by
          filter_upwards [ae_restrict_mem (isOpen_Ioi.preimage (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet]
            with z hz
          have h17 : neckCut17 (z 1 + L) = 0 := neckCut17_eq_zero (by rw [abs_of_nonneg (by linarith [show -L + 9 / 8 < z 1 from hz])]; linarith [show -L + 9 / 8 < z 1 from hz])
          rw [h17, zero_smul]; dsimp only [φ₁]; rw [h17, mul_zero, zero_smul, ContinuousLinearMap.comp_zero])
    have hm1_rel_1A := m₁.tgt.ae_rep _ _ _ h1A_rel hae_1A (by
      obtain ⟨hp, ha, hc⟩ := (mem_targetCarrier_iff (x := m₁.stage.includeData.1)).1
        (m₁.tgt.isRealization.rep_mem _ _ h1A_rel)
      refine (mem_targetCarrier_iff (x := m₁.stage.includeData.1)).2 ⟨?_, ?_, fun d => ?_⟩
      · have hmp := (measurePreserving_add_right volume (planeDir 0)).quasiMeasurePreserving.ae hae_1A
        filter_upwards [hp, hae_1A, hmp] with z hzp h1 h2; rw [← h2, hzp, h1]
      · filter_upwards [ha, hae_1A] with z hza h1 v; rw [← h1]; exact hza v
      · exact (alongSet_congr (hc d) (hae_1A.mono fun z hz => congrArg (fun L => L (planeDir d)) hz.symm)).1)
    have hn1 : ‖mul_n17_1 (D.splitY e₂).1‖ ≤ G.C_eq * ‖yt1_err‖ :=
      (norm_eq_m1_ys_neg_tail G xt1.2 (M_supp := L / 2 - 2) (by linarith)
        (fun z hz => hu_xt1 z hz) _ yt1_err _ hm1_rel_1A hyt1_rep (fun z hz => by
          dsimp only [φ₁]; rw [neckCut17_eq_zero (by rw [abs_of_nonneg (by linarith : 0 ≤ z 1 + L)]; linarith), mul_zero, zero_smul, ContinuousLinearMap.comp_zero])).2
    have hn2 : ‖yt1_err‖ ≤ G.C_iso * ‖z₁_err‖ := ((G.hV_iso _ hUq_t1).choose_spec.2 z₁_err).1
    have hn3 : ‖z₁_err‖ ≤ axisMultConst (k - 1) M_sn17 * ‖sqShiftTgt S_q (2 * L) (mul_nb_z' z_neck_err)‖ :=
      (mul_φ₁.le_opNorm _).trans (mul_le_mul_of_nonneg_right hmul_φ₁_n (norm_nonneg _))
    have hn4 : ‖sqShiftTgt S_q (2 * L) (mul_nb_z' z_neck_err)‖ ≤
        G.C_eq * Real.exp (2 * δ * ((L + 3) - L)) * ‖mul_nb_z' z_neck_err‖ :=
      sqShiftTgt_pos_to_neg_le G (B_supp := L + 2) (B := L + 3) (by linarith) (by linarith) (by linarith)
        _ _ (hmul_nb_z'_rep z_neck_err η_zne hη_zne)
        (fun z' hz' => by rw [neckBump2_eq_zero (by rw [abs_of_nonpos (by linarith : z' 1 - L ≤ 0)]; linarith), zero_smul])
        (fun z' hz' => by rw [neckBump2_eq_zero (by rw [abs_of_nonneg (by linarith : 0 ≤ z' 1 - L)]; linarith), zero_smul])
    have hn5 : ‖mul_nb_z' z_neck_err‖ ≤ axisMultConst (k - 1) B.M_nb2 * ‖z_neck_err‖ :=
      (mul_nb_z'.le_opNorm _).trans (mul_le_mul_of_nonneg_right hmul_nb_z'_n (norm_nonneg _))
    have hexp : Real.exp (2 * δ * (L + 3 - L)) = Real.exp (6 * δ) := by congr 1; ring
    rw [hexp] at hn4
    have hCeq_nn : 0 ≤ G.C_eq := by linarith [G.hC_eq_pos]
    calc ‖mul_n17_1 (D.splitY e₂).1‖
        ≤ G.C_eq * (G.C_iso * (axisMultConst (k - 1) M_sn17 *
            (G.C_eq * Real.exp (6 * δ) * (axisMultConst (k - 1) B.M_nb2 * (C_zne * ε_op * ‖w₂‖))))) :=
          hn1.trans (mul_le_mul_of_nonneg_left (hn2.trans (mul_le_mul_of_nonneg_left
            (hn3.trans (mul_le_mul_of_nonneg_left (hn4.trans (mul_le_mul_of_nonneg_left
              (hn5.trans (mul_le_mul_of_nonneg_left hzne_norm (axisMultConst_nonneg (k - 1) hMnb2_nn)))
              (by positivity))) (axisMultConst_nonneg (k - 1) hMsn17_nn))) G.hC_iso_pos.le)) hCeq_nn)
      _ = C_1A * ε_op * ‖w₂‖ := by dsimp [C_1A]; ring
  -- Piece 1B: `‖mul_ext17_1 (D.splitY e₂).1‖ ≤ C_1B1 * ε_op * ‖w₂‖ + C_cut2 * e^{-δ L} * ‖w₂‖`
  have hpiece1B : ‖mul_ext17_1 (D.splitY e₂).1‖ ≤ C_1B1 * ε_op * ‖w₂‖ + C_cut2 * Real.exp (-δ * L) * ‖w₂‖ :=
    patch2_piece1B_bound m₁ m₂ hm A₁ A₂ S_q G P Q₁ Q₂ B R_stab hR_stab0 M_wb hMwb_nn hwb_bd
      L hL_nd hL_R hL_tail hL_stab hUq_def hUq_t1 hUq_t2 qf D Q₂_raw hQ2_rep
      m2_to_xt2_s hm2_to_xt2_s xt1_to_m1_s hxt1_to_m1_s
      mul_ext17_1 hmul_ext17_1_n hmul_ext17_1_rep
      e₂ w₂ ξ₂ hξ₂ η_m2 hη_m2 η_L2 hη_L2_supp η_y2 hy2_van hm2_y2 η_Q2 hη_Q2 η_e2
      (fun y hL0 hy0 => by
        change η_Q2 y + η_L2 (y + L • planeDir 1) - _ = η_Q2 y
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
  · have h1 : C_1A + C_1B1 ≤ C_err2 := by dsimp [C_err2]; linarith [le_max_right C_c2 (C_1A + C_1B1)]
    calc ‖(D.splitY e₂).1‖ ≤ ((C_1A + C_1B1) * ε_op + C_cut2 * Real.exp (-δ * L)) * ‖w₂‖ := hcomp1
      _ ≤ (C_err2 * ε_op + C_cut2 * Real.exp (-δ * L)) * ‖w₂‖ :=
          mul_le_mul_of_nonneg_right (add_le_add_right (mul_le_mul_of_nonneg_right h1 hε_nn) _) (norm_nonneg w₂)
  · have h1 : C_c2 ≤ C_err2 := by dsimp [C_err2]; linarith [le_max_left C_c2 (C_1A + C_1B1)]
    have h2 : 0 ≤ C_cut2 * Real.exp (-δ * L) * ‖w₂‖ := by positivity
    calc ‖(D.splitY e₂).2‖ ≤ C_c2 * ε_op * ‖w₂‖ := hcomp2
      _ ≤ C_err2 * ε_op * ‖w₂‖ + C_cut2 * Real.exp (-δ * L) * ‖w₂‖ := by
          nlinarith [mul_nonneg hε_nn (norm_nonneg w₂)]
      _ = (C_err2 * ε_op + C_cut2 * Real.exp (-δ * L)) * ‖w₂‖ := by ring

end Patch2

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal

end
