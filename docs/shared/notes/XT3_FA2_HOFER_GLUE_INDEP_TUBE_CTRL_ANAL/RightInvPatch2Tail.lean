import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal.GluedSplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal.RightInvPatchHelpers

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

theorem patch2_piece1B_bound
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ)
    (hm : m₁.stage.path.matches m₂.stage.path)
    (A₁ A₂ : FloerTube q)
    (S_q : ConstOrbitSetup m₁ A₁) (G : FixedGluingConstants m₁ m₂ A₁ S_q)
    (P : TubeDeformThreshold m₁ m₂ A₁ A₂)
    (Q₁ : EndTailThreshold m₁ A₁) (Q₂ : PosEndTailThreshold m₂ A₁)
    (B : PatchCutBounds k) (R_stab : ℝ) (hR_stab0 : 0 ≤ R_stab)
    (M_wb : ℝ) (hMwb_nn : 0 ≤ M_wb)
    (hwb_bd : ∀ (a b : ℝ), ∀ j ≤ k, ∀ s : ℝ, |iteratedDeriv j (winBumpNeg a b) s| ≤ M_wb)
    (L : ℝ) (hL_nd : neckDeformMinL P ≤ L)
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
    (D : GluedSplitData m₁ m₂ hm A₁ A₂ S_q G P Q₁ Q₂ L hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf)
    (Q₂_raw : m₂.W →L[ℝ] qf.F₀.d₁.glued.W)
    (hQ2_rep : ∀ (w₂ : m₂.W) (ξ₂ : PlaneCoord → T.E), m₂.src.rel w₂ ξ₂ →
      qf.F₀.d₁.glued.src.rel (Q₂_raw w₂) (fun y =>
        if |y 1| < 3 / 2 then
          S_q.g.toTrivialization.srcTransport ⟨(neckDeformStage P L hL_nd 0).includeData, (G.hV_iso _ (hUq_def 0)).choose⟩ y
            ((S_q.g.toTrivialization.srcTransport ⟨(tail2Stage m₁ Q₂ (L / 2 - 4)
              (max_le ((le_max_right _ _).trans ((le_max_left _ _).trans hL_tail))
                (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)]))).includeData,
              (G.hV_iso _ hUq_t2).choose⟩ (y + L • planeDir 1)).symm (ξ₂ (y + L • planeDir 1)))
        else if y 1 ≤ 0 then ξ₂ (y + L • planeDir 1)
        else (1 - floerStep (y 1 - L / 2)) •
          S_q.g.toTrivialization.srcTransport ⟨(tail1Stage Q₁ (L / 2 - 4)
            (max_le ((le_max_left _ _).trans ((le_max_left _ _).trans hL_tail))
              (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)]))).includeData,
            (G.hV_iso _ hUq_t1).choose⟩ (y + (-L) • planeDir 1)
            ((S_q.g.toTrivialization.srcTransport ⟨(tail2Stage m₁ Q₂ (L / 2 - 4)
              (max_le ((le_max_right _ _).trans ((le_max_left _ _).trans hL_tail))
                (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)]))).includeData,
              (G.hV_iso _ hUq_t2).choose⟩ (y + L • planeDir 1)).symm (ξ₂ (y + L • planeDir 1)))))
    (m2_to_xt2_s : m₂.W →L[ℝ] S_q.g.toTrivialization.Ws ⟨(tail2Stage m₁ Q₂ (L / 2 - 4)
      (max_le ((le_max_right _ _).trans ((le_max_left _ _).trans hL_tail))
        (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)]))).includeData,
      (G.hV_iso _ hUq_t2).choose⟩)
    (hm2_to_xt2_s : ∀ (u : m₂.W) (ξ : PlaneCoord → T.E), m₂.src.rel u ξ →
      (S_q.g.toTrivialization.srcModel _).rel (m2_to_xt2_s u)
        (fun y => stepCutoff (L / 2 - 7 / 4) (L / 2 - 3 / 2) ((y + (0 : ℝ) • planeDir 1) 1) • ξ (y + (0 : ℝ) • planeDir 1)))
    (xt1_to_m1_s : S_q.g.toTrivialization.Ws ⟨(tail1Stage Q₁ (L / 2 - 4)
      (max_le ((le_max_left _ _).trans ((le_max_left _ _).trans hL_tail))
        (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)]))).includeData,
      (G.hV_iso _ hUq_t1).choose⟩ →L[ℝ] m₁.W)
    (hxt1_to_m1_s : ∀ (u : S_q.g.toTrivialization.Ws _) (ξ : PlaneCoord → T.E), (S_q.g.toTrivialization.srcModel _).rel u ξ →
      m₁.src.rel (xt1_to_m1_s u)
        (fun y => (1 - stepCutoff (-(L / 2 - 3 / 2)) (-(L / 2 - 7 / 4)) ((y + (0 : ℝ) • planeDir 1) 1)) • ξ (y + (0 : ℝ) • planeDir 1)))
    (mul_ext17_1 : m₁.Y →L[ℝ] m₁.Y)
    (hmul_ext17_1_n : ‖mul_ext17_1‖ ≤ axisMultConst (k - 1) B.M_n17)
    (hmul_ext17_1_rep : ∀ (u : m₁.Y) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)), m₁.tgt.rel u η →
      m₁.tgt.rel (mul_ext17_1 u) (fun z => (1 - neckCut17 (z 1 + L)) • η z))
    (e₂ : qf.F₀.d₁.glued.Y) (w₂ : m₂.W) (ξ₂ : PlaneCoord → T.E) (hξ₂ : m₂.src.rel w₂ ξ₂)
    (η_m2 : PlaneCoord → (PlaneCoord →L[ℝ] T.E)) (hη_m2 : m₂.tgt.rel (m₂.op w₂) η_m2)
    (η_L2 : PlaneCoord → (PlaneCoord →L[ℝ] T.E)) (hη_L2_supp : ∀ z : PlaneCoord, R_stab ≤ |z 1| → η_L2 z = 0)
    (η_y2 : PlaneCoord → (PlaneCoord →L[ℝ] T.E)) (hy2_van : ∀ z' : PlaneCoord, L + 1 ≤ z' 1 → η_y2 z' = 0)
    (hm2_y2 : ∀ᵐ z' : PlaneCoord, η_L2 z' + η_m2 z' = η_y2 z')
    (η_Q2 : PlaneCoord → (PlaneCoord →L[ℝ] T.E)) (hη_Q2 : qf.F₀.d₁.glued.tgt.rel (qf.F₀.d₁.glued.op (Q₂_raw w₂)) η_Q2)
    (η_e2 : PlaneCoord → (PlaneCoord →L[ℝ] T.E))
    (hη_e2_eq_Q2 : ∀ y : PlaneCoord, η_L2 (y + L • planeDir 1) = 0 → η_y2 (y + L • planeDir 1) = 0 → η_e2 y = η_Q2 y)
    (hsy1 : m₁.tgt.rel (D.splitY e₂).1 (fun z => floerStep (z 1 + L) •
      (if |(z + L • planeDir 1) 1| < 3 / 2 then
        ((S_q.g.toTrivialization.tgtTransport ⟨(tail1Stage Q₁ (L / 2 - 4)
          (max_le ((le_max_left _ _).trans ((le_max_left _ _).trans hL_tail))
            (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)]))).includeData,
          (G.hV_iso _ hUq_t1).choose⟩ (z + L • planeDir 1 + (-L) • planeDir 1)).toContinuousLinearMap.comp
          ((S_q.g.toTrivialization.tgtTransport ⟨(neckDeformStage P L hL_nd 0).includeData,
            (G.hV_iso _ (hUq_def 0)).choose⟩ (z + L • planeDir 1)).symm).toContinuousLinearMap).comp
          (η_e2 (z + L • planeDir 1))
      else η_e2 (z + L • planeDir 1))))
    (he2_farpos : ∀ᵐ y ∂volume.restrict {y : PlaneCoord | y 1 ∈ Set.Ioi (L / 2 + 1)}, η_e2 y = 0) :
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
    let M_bump : ℝ := (2 ^ k : ℝ) * B.M_unit ^ 2
    let M_sn17 : ℝ := (2 ^ k : ℝ) * (max B.M_step B.M_n17) ^ 2
    let C_vt : ℝ := G.C_iso * G.C_eq * axisMultConst k M_bump
    let C_1B1 : ℝ := G.C_eq * G.C_iso * axisMultConst (k - 1) M_sn17 *
      (G.C_eq * Real.exp (4 * δ) + G.C_eq * Real.exp (4 * δ) * axisMultConst (k - 1) M_bump) * C_vt
    let C_win : ℝ := G.C_eq * G.C_iso * G.C_eq * Real.exp (6 * δ) * axisMultConst k M_wb * C_vt
    let C_comm : ℝ := ‖m₁.op‖ * (axisMultConst k B.M_step + axisMultConst (k - 1) B.M_step)
    let C_cut2 : ℝ := axisMultConst (k - 1) B.M_n17 * C_comm * C_win + 1
    ‖mul_ext17_1 (D.splitY e₂).1‖ ≤ C_1B1 * ε_op * ‖w₂‖ + C_cut2 * Real.exp (-δ * L) * ‖w₂‖ := by
  have hδ : 0 < δ := m₁.stage.small.2.1
  let M_bump : ℝ := (2 ^ k : ℝ) * B.M_unit ^ 2
  let M_sn17 : ℝ := (2 ^ k : ℝ) * (max B.M_step B.M_n17) ^ 2
  have hMbump_nn : 0 ≤ M_bump := by dsimp [M_bump]; positivity
  have hMsn17_nn : 0 ≤ M_sn17 := by dsimp [M_sn17]; positivity
  have hMstep_nn : 0 ≤ B.M_step := by linarith only [B.hM_step]
  have hMn17_nn : 0 ≤ B.M_n17 := by linarith only [B.hM_n17]
  let C_vt : ℝ := G.C_iso * G.C_eq * axisMultConst k M_bump
  let C_1B1 : ℝ := G.C_eq * G.C_iso * axisMultConst (k - 1) M_sn17 *
    (G.C_eq * Real.exp (4 * δ) + G.C_eq * Real.exp (4 * δ) * axisMultConst (k - 1) M_bump) * C_vt
  let C_win : ℝ := G.C_eq * G.C_iso * G.C_eq * Real.exp (6 * δ) * axisMultConst k M_wb * C_vt
  let C_comm : ℝ := ‖m₁.op‖ * (axisMultConst k B.M_step + axisMultConst (k - 1) B.M_step)
  let C_cut2 : ℝ := axisMultConst (k - 1) B.M_n17 * C_comm * C_win + 1
  have hR_half_1 : max Q₁.N 1 ≤ L / 2 - 4 :=
    max_le ((le_max_left _ _).trans ((le_max_left _ _).trans hL_tail))
      (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)])
  have hR_half_2 : max Q₂.N 1 ≤ L / 2 - 4 :=
    max_le ((le_max_right _ _).trans ((le_max_left _ _).trans hL_tail))
      (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)])
  have hM_half : G.M_all + 8 ≤ L / 2 - 4 := (le_max_right _ _).trans hL_tail
  have hL_ge : G.a₀ + 8 ≤ L := by linarith [G.ha₀_eq, G.hM_all_ge]
  let d₁ := qf.F₀.d₁
  let xq0 : S_q.Uq := ⟨(neckDeformStage P L hL_nd 0).includeData, (G.hV_iso _ (hUq_def 0)).choose⟩
  let xt1 : S_q.Uq := ⟨(tail1Stage Q₁ (L / 2 - 4) hR_half_1).includeData, (G.hV_iso _ hUq_t1).choose⟩
  let xt2 : S_q.Uq := ⟨(tail2Stage m₁ Q₂ (L / 2 - 4) hR_half_2).includeData, (G.hV_iso _ hUq_t2).choose⟩
  let xsq : S_q.Uq := ⟨S_q.sq.includeData, S_q.hsq_Uq⟩
  let ε_op : ℝ :=
    ‖S_q.g.toTrivialization.pull S_q.D xq0 - S_q.g.toTrivialization.pull S_q.D xsq‖ +
    ‖S_q.g.toTrivialization.pull S_q.D xt1 - S_q.g.toTrivialization.pull S_q.D xsq‖ +
    ‖S_q.g.toTrivialization.pull S_q.D xt2 - S_q.g.toTrivialization.pull S_q.D xsq‖
  have hε_nn : 0 ≤ ε_op := by dsimp [ε_op]; positivity
  have hQ2_rep : ∀ (w₂ : m₂.W) (ξ₂ : PlaneCoord → T.E), m₂.src.rel w₂ ξ₂ →
      d₁.glued.src.rel (Q₂_raw w₂) (fun y =>
        if |y 1| < 3 / 2 then
          S_q.g.toTrivialization.srcTransport xq0 y
            ((S_q.g.toTrivialization.srcTransport xt2 (y + L • planeDir 1)).symm (ξ₂ (y + L • planeDir 1)))
        else if y 1 ≤ 0 then ξ₂ (y + L • planeDir 1)
        else (1 - floerStep (y 1 - L / 2)) • S_q.g.toTrivialization.srcTransport xt1 (y + (-L) • planeDir 1)
          ((S_q.g.toTrivialization.srcTransport xt2 (y + L • planeDir 1)).symm (ξ₂ (y + L • planeDir 1)))) := hQ2_rep
  have hsy1 : m₁.tgt.rel (D.splitY e₂).1 (fun z => floerStep (z 1 + L) •
      (if |(z + L • planeDir 1) 1| < 3 / 2 then
        ((S_q.g.toTrivialization.tgtTransport xt1 (z + L • planeDir 1 + (-L) • planeDir 1)).toContinuousLinearMap.comp
          ((S_q.g.toTrivialization.tgtTransport xq0 (z + L • planeDir 1)).symm).toContinuousLinearMap).comp
          (η_e2 (z + L • planeDir 1))
      else η_e2 (z + L • planeDir 1))) := hsy1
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
  have hbu_bd : ∀ a b : ℝ, ∀ j ≤ k, ∀ s : ℝ, |iteratedDeriv j (bumpUnit a b) s| ≤ M_bump := fun a b =>
    iteratedDeriv_mul_bound (by linarith only [B.hM_unit])
      (stepCutoff_contDiff (a - 1) a) (contDiff_const.sub (stepCutoff_contDiff b (b + 1)))
      (B.h_unit a) (fun j hj s => by simpa only [add_sub_cancel_right] using B.h_one_sub_unit (b + 1) j hj s)
  obtain ⟨mul_tail, hmul_tail_n, hmul_tail_rep⟩ := exists_axis_mul_src m₂.src hMbump_nn
    (bumpUnit_contDiff L (3 * L / 2 + 2)) (R := 2 * L + 4) (cPos := 0) (cNeg := 0)
    (fun s hs => bumpUnit_eq_zero_right (by linarith))
    (fun s hs => bumpUnit_eq_zero_left (by linarith)) (hbu_bd _ _)
  let v_tail : S_q.g.W := (S_q.g.toTrivialization.srcIso xt2).symm (m2_to_xt2_s (mul_tail w₂))
  have hv_tail_m2 : (S_q.g.toTrivialization.srcModel xt2).rel (m2_to_xt2_s (mul_tail w₂))
      (fun z' => bumpUnit L (3 * L / 2 + 2) (z' 1) • ξ₂ z') := by
    have hm := hm2_to_xt2_s _ _ (hmul_tail_rep w₂ ξ₂ hξ₂)
    have hae : ∀ᵐ z' : PlaneCoord,
        stepCutoff (L / 2 - 7 / 4) (L / 2 - 3 / 2) ((z' + (0 : ℝ) • planeDir 1) 1) •
          (bumpUnit L (3 * L / 2 + 2) ((z' + (0 : ℝ) • planeDir 1) 1) • ξ₂ (z' + (0 : ℝ) • planeDir 1)) =
        bumpUnit L (3 * L / 2 + 2) (z' 1) • ξ₂ z' := Filter.Eventually.of_forall fun z' => by
      simp only [zero_smul, add_zero]
      by_cases hz : L - 1 ≤ z' 1
      · rw [stepCutoff_eq_one (by linarith) (by linarith), one_smul]
      · rw [bumpUnit_eq_zero_left (by linarith : z' 1 ≤ L - 1), zero_smul, smul_zero]
    exact (S_q.g.toTrivialization.srcModel xt2).ae_rep _ _ _ hm hae
      ((alongSet_congr ((S_q.g.toTrivialization.srcModel xt2).isRealization.rep_mem _ _ hm) (hae.mono fun _ h => h.symm)).1)
  have hv_tail_rep : S_q.g.toTrivialization.srcRef.rel v_tail
      (fun z' => (S_q.g.toTrivialization.srcTransport xt2 z').symm (bumpUnit L (3 * L / 2 + 2) (z' 1) • ξ₂ z')) :=
    srcIso_symm_rep S_q xt2.2 _ _ hv_tail_m2
  have hv_tail_norm : ‖v_tail‖ ≤ C_vt * ‖w₂‖ := by
    have h1 : ‖v_tail‖ ≤ G.C_iso * ‖m2_to_xt2_s (mul_tail w₂)‖ := by
      have h := ((G.hV_iso _ hUq_t2).choose_spec.1 v_tail).2
      rwa [ContinuousLinearEquiv.apply_symm_apply] at h
    have h2 : ‖m2_to_xt2_s (mul_tail w₂)‖ ≤ G.C_eq * ‖mul_tail w₂‖ :=
      (norm_eq_m2_ws_pos_tail G xt2.2 (M_supp := L / 2 - 2) (by linarith)
        (fun z' hz' => hu_xt2 z' hz') (mul_tail w₂) _ _ (hmul_tail_rep w₂ ξ₂ hξ₂) hv_tail_m2
        (fun z' hz' => by rw [bumpUnit_eq_zero_left (by linarith : z' 1 ≤ L - 1), zero_smul])).1
    have h3 : ‖mul_tail w₂‖ ≤ axisMultConst k M_bump * ‖w₂‖ :=
      (mul_tail.le_opNorm w₂).trans (mul_le_mul_of_nonneg_right hmul_tail_n (norm_nonneg w₂))
    have hCeq_nn : 0 ≤ G.C_eq := by linarith only [G.hC_eq_pos]
    calc ‖v_tail‖ ≤ G.C_iso * (G.C_eq * (axisMultConst k M_bump * ‖w₂‖)) :=
          h1.trans (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 hCeq_nn)) G.hC_iso_pos.le)
      _ = C_vt * ‖w₂‖ := by dsimp [C_vt]; ring
  obtain ⟨mul_sub, hmul_sub_n, hmul_sub_rep⟩ := exists_axis_mul_tgt S_q.g.toTrivialization.tgtRef hMbump_nn
    (bumpUnit_contDiff (L + 1) (3 * L / 2 + 2)) (R := 2 * L + 4) (cPos := 0) (cNeg := 0)
    (fun s hs => bumpUnit_eq_zero_right (by linarith))
    (fun s hs => bumpUnit_eq_zero_left (by linarith))
    (fun j hj s => hbu_bd _ _ j (hj.trans (Nat.sub_le _ _)) s)
  let z_tail_err : S_q.g.Y :=
    (S_q.g.toTrivialization.pull S_q.D xt1 - S_q.g.toTrivialization.pull S_q.D xsq) (sqShiftSrc S_q (2 * L) v_tail) +
    sqShiftTgt S_q (2 * L) (mul_sub ((S_q.g.toTrivialization.pull S_q.D xsq - S_q.g.toTrivialization.pull S_q.D xt2) v_tail))
  have hcut_id : ∀ s : ℝ, (1 - neckCut17 s) * floerStep s = stepCutoff (17 / 16) (9 / 8) s := fun s => by
    by_cases h1 : 17 / 16 ≤ s
    · have hs1 : floerStep s = 1 := floerStep_one_of_one_le (by linarith)
      have hsc0 : stepCutoff (17 / 16) (9 / 8) (-s) = 0 := stepCutoff_eq_zero (by norm_num) (by linarith)
      simp [neckCut17, hs1, hsc0]
    · have hsc0 : stepCutoff (17 / 16) (9 / 8) s = 0 := stepCutoff_eq_zero (by norm_num) (le_of_not_ge h1)
      rw [hsc0]
      by_cases h2 : -17 / 16 ≤ s
      · rw [neckCut17_eq_one (abs_le.2 ⟨by linarith, by linarith⟩), sub_self, zero_mul]
      · rw [floerStep_zero_of_le_neg_one (by linarith), mul_zero]
  have hsc_bd : ∀ j ≤ k, ∀ s : ℝ,
      |iteratedDeriv j (fun z => stepCutoff (17 / 16) (9 / 8) (z + L)) s| ≤ B.M_n17 := fun j hj s => by
    by_cases hs : -1 < s + L
    · have hev : (fun z => stepCutoff (17 / 16) (9 / 8) (z + L)) =ᶠ[𝓝 s]
          (fun z => 1 - neckCut17 (z + L)) := by
        filter_upwards [(isOpen_lt continuous_const (continuous_id.add continuous_const)).mem_nhds hs] with z hz
        have hsc0 : stepCutoff (17 / 16) (9 / 8) (-(z + L)) = 0 :=
          stepCutoff_eq_zero (by norm_num) (by linarith [show -1 < z + L from hz])
        simp only [neckCut17, hsc0]; ring
      rw [hev.iteratedDeriv_eq]
      exact B.h_one_sub_n17 L j hj s
    · have hev : (fun z => stepCutoff (17 / 16) (9 / 8) (z + L)) =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
        filter_upwards [(isOpen_lt (continuous_id.add continuous_const) continuous_const).mem_nhds (show s + L < 17 / 16 by linarith)]
          with z hz
        exact stepCutoff_eq_zero (by norm_num) (le_of_lt hz)
      rw [hev.iteratedDeriv_eq, iteratedDeriv_zero_fun2, abs_zero]
      linarith only [B.hM_n17]
  let ψ_1B : ℝ → ℝ := fun z => stepCutoff (17 / 16) (9 / 8) (z + L) * (1 - floerStep (z + L / 2))
  have hψ_1B_cd : ContDiff ℝ ∞ ψ_1B :=
    ((stepCutoff_contDiff _ _).comp (contDiff_id.add contDiff_const)).mul
      (contDiff_const.sub (floerStep_contDiff.comp (contDiff_id.add contDiff_const)))
  have hψ_1B_bd : ∀ j ≤ k - 1, ∀ s : ℝ, |iteratedDeriv j ψ_1B s| ≤ M_sn17 := fun j hj s =>
    iteratedDeriv_mul_bound (le_trans hMstep_nn (le_max_left _ _))
      ((stepCutoff_contDiff _ _).comp (contDiff_id.add contDiff_const))
      (contDiff_const.sub (floerStep_contDiff.comp (contDiff_id.add contDiff_const)))
      (fun i hi s' => (hsc_bd i hi s').trans (le_max_right _ _))
      (fun i hi s' => (B.h_one_sub_step (L / 2) i hi s').trans (le_max_left _ _))
      j (hj.trans (Nat.sub_le _ _)) s
  obtain ⟨mul_ψ1B, hmul_ψ1B_n, hmul_ψ1B_rep⟩ := exists_axis_mul_tgt S_q.g.toTrivialization.tgtRef hMsn17_nn
    hψ_1B_cd (R := L + 2) (cPos := 0) (cNeg := 0)
    (fun s hs => by dsimp only [ψ_1B]; rw [floerStep_one_of_one_le (by linarith : 1 ≤ s + L / 2), sub_self, mul_zero])
    (fun s hs => by dsimp only [ψ_1B]; rw [stepCutoff_eq_zero (by norm_num) (by linarith), zero_mul]) hψ_1B_bd
  obtain ⟨xt1_to_m1_t, hxt1_to_m1_t⟩ := exists_shift_neg_clm_tgt (S_q.g.toTrivialization.tgtModel xt1) m₁.tgt
    (a := 0) (B' := L / 2 - 2) (B := L / 2 - 7 / 4) (by linarith)
    (fun s hs => by simpa only [sub_zero] using (hHJ_xt1 s hs.le).2)
    (fun z hz => by simpa only [neg_zero, zero_smul, add_zero] using (hu_xt1 z hz.le).symm)
    (φ := fun z => 1 - stepCutoff (-(L / 2 - 3 / 2)) (-(L / 2 - 7 / 4)) z)
    (contDiff_const.sub (stepCutoff_contDiff _ _))
    (Rφ := L) (cNeg := 1)
    (fun s hs => by dsimp only; rw [stepCutoff_eq_zero (by linarith) (by linarith [G.hM_all_ge])]; ring)
    (fun s hs => by dsimp only; rw [stepCutoff_eq_one (by linarith) hs]; ring)
  let e_1B1 : m₁.Y := xt1_to_m1_t (S_q.g.toTrivialization.tgtIso xt1 (mul_ψ1B z_tail_err))
  -- Subpiece 1B-2: commutator in `m₁.Y`
  obtain ⟨mul_win, hmul_win_n, hmul_win_rep⟩ := exists_axis_mul_src S_q.g.toTrivialization.srcRef hMwb_nn
    (winBumpNeg_contDiff (3 * L / 2 - 1) (3 * L / 2 + 1)) (R := 2 * L + 4) (cPos := 0) (cNeg := 0)
    (fun s hs => winBumpNeg_eq_zero_right (by linarith))
    (fun s hs => winBumpNeg_eq_zero_left (by linarith)) (hwb_bd _ _)
  let u_win : m₁.W := xt1_to_m1_s (S_q.g.toTrivialization.srcIso xt1 (sqShiftSrc S_q (2 * L) (mul_win v_tail)))
  have hu_win_rep : m₁.src.rel u_win (fun z =>
      winBumpNeg (3 * L / 2 - 1) (3 * L / 2 + 1) (z 1 + 2 * L) •
        S_q.g.toTrivialization.srcTransport xt1 z
          ((S_q.g.toTrivialization.srcTransport xt2 (z + (2 * L) • planeDir 1)).symm
            (ξ₂ (z + (2 * L) • planeDir 1)))) := by
    have h1 := hmul_win_rep v_tail _ hv_tail_rep
    have h2 := sqShiftSrc_rep S_q (2 * L) _ _ h1
    have h3 := S_q.g.toTrivialization.src_rep xt1 _ _ h2
    have h4 := hxt1_to_m1_s _ _ h3
    exact src_ae_rep_of_ae2 m₁.src h4 (Filter.Eventually.of_forall fun z => by
      dsimp only [floerTransportSection]
      simp only [zero_smul, add_zero]
      have hz1 : (z + (2 * L) • planeDir 1) 1 = z 1 + 2 * L := by simp [planeDir]
      rw [hz1]
      by_cases hw : -L / 2 - 2 ≤ z 1 ∧ z 1 ≤ -(L / 2 - 3 / 2)
      · have hsc0 : stepCutoff (-(L / 2 - 3 / 2)) (-(L / 2 - 7 / 4)) (z 1) = 0 :=
          stepCutoff_eq_zero (by linarith) hw.2
        have hbu1 : bumpUnit L (3 * L / 2 + 2) (z 1 + 2 * L) = 1 :=
          bumpUnit_eq_one (by linarith) (by linarith)
        rw [hsc0, sub_zero, one_smul, hbu1, one_smul, _root_.map_smul]
      · rw [not_and_or] at hw
        have hbu0 : winBumpNeg (3 * L / 2 - 1) (3 * L / 2 + 1) (z 1 + 2 * L) = 0 := by
          rcases hw with h | h
          · exact winBumpNeg_eq_zero_left (by linarith)
          · exact winBumpNeg_eq_zero_right (by linarith)
        rw [hbu0, zero_smul, map_zero, smul_zero, zero_smul])
  have hu_win_norm : ‖u_win‖ ≤ C_win * Real.exp (-δ * L) * ‖w₂‖ := by
    have h1 := hmul_win_rep v_tail _ hv_tail_rep
    have h2 := sqShiftSrc_rep S_q (2 * L) _ _ h1
    have h3 := S_q.g.toTrivialization.src_rep xt1 _ _ h2
    have h3' : (S_q.g.toTrivialization.srcModel xt1).rel
        (S_q.g.toTrivialization.srcIso xt1 (sqShiftSrc S_q (2 * L) (mul_win v_tail)))
        (fun z => winBumpNeg (3 * L / 2 - 1) (3 * L / 2 + 1) (z 1 + 2 * L) •
          S_q.g.toTrivialization.srcTransport xt1 z
            ((S_q.g.toTrivialization.srcTransport xt2 (z + (2 * L) • planeDir 1)).symm
              (ξ₂ (z + (2 * L) • planeDir 1)))) :=
      src_ae_rep_of_ae2 (S_q.g.toTrivialization.srcModel xt1) h3 (Filter.Eventually.of_forall fun z => by
        dsimp only [floerTransportSection]
        have hz1 : (z + (2 * L) • planeDir 1) 1 = z 1 + 2 * L := by simp [planeDir]
        rw [hz1]
        by_cases hw : -L / 2 - 2 ≤ z 1 ∧ z 1 ≤ -(L / 2 - 3 / 2)
        · rw [bumpUnit_eq_one (by linarith) (by linarith), one_smul, _root_.map_smul]
        · rw [not_and_or] at hw
          have hbu0 : winBumpNeg (3 * L / 2 - 1) (3 * L / 2 + 1) (z 1 + 2 * L) = 0 := by
            rcases hw with h | h
            · exact winBumpNeg_eq_zero_left (by linarith)
            · exact winBumpNeg_eq_zero_right (by linarith)
          rw [hbu0, zero_smul, map_zero, zero_smul])
    have hn1 : ‖u_win‖ ≤ G.C_eq * ‖S_q.g.toTrivialization.srcIso xt1 (sqShiftSrc S_q (2 * L) (mul_win v_tail))‖ :=
      (norm_eq_m1_ws_neg_tail G xt1.2 (M_supp := L / 2 - 2) (by linarith)
        (fun z hz => hu_xt1 z hz) u_win _ _ hu_win_rep h3' (fun z hz => by
          rw [winBumpNeg_eq_zero_right (by linarith : 3 * L / 2 + 1 + 1 / 2 ≤ z 1 + 2 * L), zero_smul])).2
    have hn2 : ‖S_q.g.toTrivialization.srcIso xt1 (sqShiftSrc S_q (2 * L) (mul_win v_tail))‖ ≤
        G.C_iso * ‖sqShiftSrc S_q (2 * L) (mul_win v_tail)‖ := ((G.hV_iso _ hUq_t1).choose_spec.1 _).1
    have hn3 : ‖sqShiftSrc S_q (2 * L) (mul_win v_tail)‖ ≤
        G.C_eq * Real.exp (2 * δ * ((L / 2 + 3) - L)) * ‖mul_win v_tail‖ :=
      sqShiftSrc_pos_to_neg_le G (B_supp := L / 2 + 2) (B := L / 2 + 3)
        (by linarith) (by linarith) (by linarith) _ _ h1
        (fun z' hz' => by rw [winBumpNeg_eq_zero_left (by linarith : z' 1 ≤ 3 * L / 2 - 1 - 1), zero_smul])
        (fun z' hz' => by rw [winBumpNeg_eq_zero_right (by linarith : 3 * L / 2 + 1 + 1 / 2 ≤ z' 1), zero_smul])
    have hn4 : ‖mul_win v_tail‖ ≤ axisMultConst k M_wb * ‖v_tail‖ :=
      (mul_win.le_opNorm v_tail).trans (mul_le_mul_of_nonneg_right hmul_win_n (norm_nonneg v_tail))
    have hexp : Real.exp (2 * δ * (L / 2 + 3 - L)) = Real.exp (6 * δ) * Real.exp (-δ * L) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp] at hn3
    have hCeq_nn : 0 ≤ G.C_eq := by linarith only [G.hC_eq_pos]
    calc ‖u_win‖
        ≤ G.C_eq * (G.C_iso * (G.C_eq * (Real.exp (6 * δ) * Real.exp (-δ * L)) *
            (axisMultConst k M_wb * (C_vt * ‖w₂‖)))) :=
          hn1.trans (mul_le_mul_of_nonneg_left (hn2.trans (mul_le_mul_of_nonneg_left
            (hn3.trans (mul_le_mul_of_nonneg_left (hn4.trans (mul_le_mul_of_nonneg_left
              hv_tail_norm (axisMultConst_nonneg k hMwb_nn))) (by positivity))) G.hC_iso_pos.le)) hCeq_nn)
      _ = C_win * Real.exp (-δ * L) * ‖w₂‖ := by dsimp [C_win]; ring
  obtain ⟨e_1B2, he1B2_norm, he1B2_rep⟩ := floer_cutoff_commutator_norm hMstep_nn
    (show ContDiff ℝ ∞ (fun s => 1 - floerStep (s + L / 2)) from contDiff_const.sub (floerStep_contDiff.comp (contDiff_id.add contDiff_const)))
    (R := L + 2) (cPos := 0) (cNeg := 1)
    (fun s hs => by rw [floerStep_one_of_one_le (by linarith), sub_self])
    (fun s hs => by rw [floerStep_zero_of_le_neg_one (by linarith), sub_zero])
    (B.h_one_sub_step (L / 2))
    u_win _ hu_win_rep
  obtain ⟨η_zt, hη_zt⟩ := S_q.g.toTrivialization.tgtRef.isRealization.exists_rep z_tail_err
  have he1B1_rep : m₁.tgt.rel e_1B1
      (fun z => (S_q.g.toTrivialization.tgtTransport xt1 z).toContinuousLinearMap.comp (ψ_1B (z 1) • η_zt z)) := by
    have h1 := hxt1_to_m1_t _ _ (S_q.g.toTrivialization.tgt_rep xt1 _ _ (hmul_ψ1B_rep z_tail_err η_zt hη_zt))
    exact tgt_ae_rep_of_ae2 m₁.tgt h1 (Filter.Eventually.of_forall fun z => by
      dsimp only [floerTransportForm]
      simp only [zero_smul, add_zero]
      by_cases hz : z 1 ≤ -L / 2 + 1
      · rw [stepCutoff_eq_zero (by linarith) (by linarith), sub_zero, one_smul]
      · dsimp only [ψ_1B]; rw [floerStep_one_of_one_le (by linarith : 1 ≤ z 1 + L / 2), sub_self, mul_zero, zero_smul, ContinuousLinearMap.comp_zero, smul_zero])
  have he1B1_norm : ‖e_1B1‖ ≤ C_1B1 * ε_op * ‖w₂‖ := by
    have hyt1_rep := S_q.g.toTrivialization.tgt_rep xt1 _ _ (hmul_ψ1B_rep z_tail_err η_zt hη_zt)
    have hn1 : ‖e_1B1‖ ≤ G.C_eq * ‖S_q.g.toTrivialization.tgtIso xt1 (mul_ψ1B z_tail_err)‖ :=
      (norm_eq_m1_ys_neg_tail G xt1.2 (M_supp := L / 2 - 2) (by linarith)
        (fun z hz => hu_xt1 z hz) e_1B1 _ _ he1B1_rep hyt1_rep (fun z hz => by
          dsimp only [ψ_1B]; rw [floerStep_one_of_one_le (by linarith : 1 ≤ z 1 + L / 2), sub_self, mul_zero, zero_smul, ContinuousLinearMap.comp_zero])).2
    have hn2 : ‖S_q.g.toTrivialization.tgtIso xt1 (mul_ψ1B z_tail_err)‖ ≤
        G.C_iso * ‖mul_ψ1B z_tail_err‖ := ((G.hV_iso _ hUq_t1).choose_spec.2 _).1
    have hn3 : ‖mul_ψ1B z_tail_err‖ ≤ axisMultConst (k - 1) M_sn17 * ‖z_tail_err‖ :=
      (mul_ψ1B.le_opNorm _).trans (mul_le_mul_of_nonneg_right hmul_ψ1B_n (norm_nonneg _))
    let Δ₃ := S_q.g.toTrivialization.pull S_q.D xt1 - S_q.g.toTrivialization.pull S_q.D xsq
    let Δ₄ := S_q.g.toTrivialization.pull S_q.D xsq - S_q.g.toTrivialization.pull S_q.D xt2
    have hΔ₃_le : ‖Δ₃‖ ≤ ε_op := by
      dsimp [Δ₃, ε_op]; linarith [norm_nonneg (S_q.g.toTrivialization.pull S_q.D xq0 - S_q.g.toTrivialization.pull S_q.D xsq),
        norm_nonneg (S_q.g.toTrivialization.pull S_q.D xt2 - S_q.g.toTrivialization.pull S_q.D xsq)]
    have hΔ₄_le : ‖Δ₄‖ ≤ ε_op := by
      have hneg : ‖Δ₄‖ = ‖S_q.g.toTrivialization.pull S_q.D xt2 - S_q.g.toTrivialization.pull S_q.D xsq‖ := by
        rw [← norm_neg]; congr 1; ext v; simp [Δ₄]
      rw [hneg]; dsimp [ε_op]
      linarith [norm_nonneg (S_q.g.toTrivialization.pull S_q.D xq0 - S_q.g.toTrivialization.pull S_q.D xsq),
        norm_nonneg (S_q.g.toTrivialization.pull S_q.D xt1 - S_q.g.toTrivialization.pull S_q.D xsq)]
    have hsh_vt : ‖sqShiftSrc S_q (2 * L) v_tail‖ ≤ G.C_eq * Real.exp (2 * δ * ((L + 2) - L)) * ‖v_tail‖ :=
      sqShiftSrc_pos_to_neg_le G (B_supp := L + 1) (B := L + 2) (by linarith) (by linarith) (by linarith)
        v_tail _ hv_tail_rep
        (fun z' hz' => by rw [bumpUnit_eq_zero_left (by linarith : z' 1 ≤ L - 1), zero_smul, map_zero])
        (fun z' hz' => by rw [bumpUnit_eq_zero_right (by linarith : 3 * L / 2 + 2 + 1 ≤ z' 1), zero_smul, map_zero])
    obtain ⟨η_Δ₄, hη_Δ₄⟩ := S_q.g.toTrivialization.tgtRef.isRealization.exists_rep (Δ₄ v_tail)
    have hsh_y4 : ‖sqShiftTgt S_q (2 * L) (mul_sub (Δ₄ v_tail))‖ ≤
        G.C_eq * Real.exp (2 * δ * ((L + 2) - L)) * ‖mul_sub (Δ₄ v_tail)‖ :=
      sqShiftTgt_pos_to_neg_le G (B_supp := L + 1) (B := L + 2) (by linarith) (by linarith) (by linarith)
        _ _ (hmul_sub_rep _ _ hη_Δ₄)
        (fun z' hz' => by rw [bumpUnit_eq_zero_left (by linarith : z' 1 ≤ L + 1 - 1), zero_smul])
        (fun z' hz' => by rw [bumpUnit_eq_zero_right (by linarith : 3 * L / 2 + 2 + 1 ≤ z' 1), zero_smul])
    have hexp4 : Real.exp (2 * δ * (L + 2 - L)) = Real.exp (4 * δ) := by congr 1; ring
    rw [hexp4] at hsh_vt hsh_y4
    have ht_a : ‖Δ₃ (sqShiftSrc S_q (2 * L) v_tail)‖ ≤ G.C_eq * Real.exp (4 * δ) * ε_op * ‖v_tail‖ := by
      calc ‖Δ₃ (sqShiftSrc S_q (2 * L) v_tail)‖
          ≤ ε_op * (G.C_eq * Real.exp (4 * δ) * ‖v_tail‖) :=
            (Δ₃.le_opNorm _).trans (mul_le_mul hΔ₃_le hsh_vt (norm_nonneg _) hε_nn)
        _ = G.C_eq * Real.exp (4 * δ) * ε_op * ‖v_tail‖ := by ring
    have ht_b : ‖sqShiftTgt S_q (2 * L) (mul_sub (Δ₄ v_tail))‖ ≤
        G.C_eq * Real.exp (4 * δ) * axisMultConst (k - 1) M_bump * ε_op * ‖v_tail‖ := by
      have hm := (mul_sub.le_opNorm (Δ₄ v_tail)).trans (mul_le_mul_of_nonneg_right hmul_sub_n (norm_nonneg _))
      have hd := (Δ₄.le_opNorm v_tail).trans (mul_le_mul_of_nonneg_right hΔ₄_le (norm_nonneg _))
      calc ‖sqShiftTgt S_q (2 * L) (mul_sub (Δ₄ v_tail))‖
          ≤ G.C_eq * Real.exp (4 * δ) * (axisMultConst (k - 1) M_bump * (ε_op * ‖v_tail‖)) :=
            hsh_y4.trans (mul_le_mul_of_nonneg_left (hm.trans (mul_le_mul_of_nonneg_left hd
              (axisMultConst_nonneg (k - 1) hMbump_nn))) (mul_nonneg (by linarith only [G.hC_eq_pos]) (Real.exp_pos _).le))
        _ = G.C_eq * Real.exp (4 * δ) * axisMultConst (k - 1) M_bump * ε_op * ‖v_tail‖ := by ring
    have hzt_norm : ‖z_tail_err‖ ≤
        (G.C_eq * Real.exp (4 * δ) + G.C_eq * Real.exp (4 * δ) * axisMultConst (k - 1) M_bump) *
          C_vt * ε_op * ‖w₂‖ := by
      have h1 : ‖z_tail_err‖ ≤
          (G.C_eq * Real.exp (4 * δ) + G.C_eq * Real.exp (4 * δ) * axisMultConst (k - 1) M_bump) *
            ε_op * ‖v_tail‖ := by
        have := norm_add_le (Δ₃ (sqShiftSrc S_q (2 * L) v_tail)) (sqShiftTgt S_q (2 * L) (mul_sub (Δ₄ v_tail)))
        linarith
      calc ‖z_tail_err‖
          ≤ (G.C_eq * Real.exp (4 * δ) + G.C_eq * Real.exp (4 * δ) * axisMultConst (k - 1) M_bump) *
              ε_op * (C_vt * ‖w₂‖) :=
            h1.trans (mul_le_mul_of_nonneg_left hv_tail_norm (by
              have := G.hC_eq_pos; have := axisMultConst_nonneg (k - 1) hMbump_nn; positivity))
        _ = _ := by ring
    have hCeq_nn : 0 ≤ G.C_eq := by linarith only [G.hC_eq_pos]
    calc ‖e_1B1‖
        ≤ G.C_eq * (G.C_iso * (axisMultConst (k - 1) M_sn17 *
            ((G.C_eq * Real.exp (4 * δ) + G.C_eq * Real.exp (4 * δ) * axisMultConst (k - 1) M_bump) *
              C_vt * ε_op * ‖w₂‖))) :=
          hn1.trans (mul_le_mul_of_nonneg_left (hn2.trans (mul_le_mul_of_nonneg_left
            (hn3.trans (mul_le_mul_of_nonneg_left hzt_norm (axisMultConst_nonneg (k - 1) hMsn17_nn)))
            G.hC_iso_pos.le)) hCeq_nn)
      _ = C_1B1 * ε_op * ‖w₂‖ := by dsimp [C_1B1]; ring
  have heq_1B : mul_ext17_1 (D.splitY e₂).1 = e_1B1 + mul_ext17_1 e_1B2 := by
    have hlhs_rel := hmul_ext17_1_rep _ _ hsy1
    have hrhs_rel := m₁.tgt.isRealization.rel_add _ _ _ _ he1B1_rep (hmul_ext17_1_rep _ _ he1B2_rep)
    obtain ⟨η_pt1, hη_pt1⟩ := S_q.g.toTrivialization.tgtRef.isRealization.exists_rep
      (S_q.g.toTrivialization.pull S_q.D xt1 (sqShiftSrc S_q (2 * L) v_tail))
    obtain ⟨η_pt2, hη_pt2⟩ := S_q.g.toTrivialization.tgtRef.isRealization.exists_rep
      (S_q.g.toTrivialization.pull S_q.D xt2 v_tail)
    obtain ⟨η_psq2, hη_psq2⟩ := S_q.g.toTrivialization.tgtRef.isRealization.exists_rep
      (S_q.g.toTrivialization.pull S_q.D xsq v_tail)
    have hcomm_2L : S_q.g.toTrivialization.pull S_q.D xsq (sqShiftSrc S_q (2 * L) v_tail) =
        sqShiftTgt S_q (2 * L) (S_q.g.toTrivialization.pull S_q.D xsq v_tail) :=
      pull_sq_comm_shift S_q (2 * L) v_tail
    have hrel_zt_sum : S_q.g.toTrivialization.tgtRef.rel z_tail_err
        (fun z => (η_pt1 z - η_psq2 (z + (2 * L) • planeDir 1)) +
          bumpUnit (L + 1) (3 * L / 2 + 2) ((z + (2 * L) • planeDir 1) 1) •
            (η_psq2 (z + (2 * L) • planeDir 1) - η_pt2 (z + (2 * L) • planeDir 1))) := by
      have hsh_psq := sqShiftTgt_rep S_q (2 * L) _ _ hη_psq2
      rw [← hcomm_2L] at hsh_psq
      have hsub1 := S_q.g.toTrivialization.tgtRef.isRealization.rel_add _ _ _ _ hη_pt1
        (S_q.g.toTrivialization.tgtRef.isRealization.rel_smul (-1) _ _ hsh_psq)
      have hsub2 := S_q.g.toTrivialization.tgtRef.isRealization.rel_add _ _ _ _ hη_psq2
        (S_q.g.toTrivialization.tgtRef.isRealization.rel_smul (-1) _ _ hη_pt2)
      have hsub2' : S_q.g.toTrivialization.tgtRef.rel
          ((S_q.g.toTrivialization.pull S_q.D xsq - S_q.g.toTrivialization.pull S_q.D xt2) v_tail)
          (fun z' => η_psq2 z' - η_pt2 z') := by
        simpa only [neg_one_smul, ← sub_eq_add_neg] using hsub2
      have hsh2 := sqShiftTgt_rep S_q (2 * L) _ _ (hmul_sub_rep _ _ hsub2')
      have hsub1' : S_q.g.toTrivialization.tgtRef.rel
          ((S_q.g.toTrivialization.pull S_q.D xt1 - S_q.g.toTrivialization.pull S_q.D xsq) (sqShiftSrc S_q (2 * L) v_tail))
          (fun z => η_pt1 z - η_psq2 (z + (2 * L) • planeDir 1)) := by
        simpa only [neg_one_smul, ← sub_eq_add_neg] using hsub1
      exact S_q.g.toTrivialization.tgtRef.isRealization.rel_add _ _ _ _ hsub1' hsh2
    have hzt_ae : ∀ᵐ z : PlaneCoord, η_zt z =
        (η_pt1 z - η_psq2 (z + (2 * L) • planeDir 1)) +
          bumpUnit (L + 1) (3 * L / 2 + 2) ((z + (2 * L) • planeDir 1) 1) •
            (η_psq2 (z + (2 * L) • planeDir 1) - η_pt2 (z + (2 * L) • planeDir 1)) := by
      have hsub := S_q.g.toTrivialization.tgtRef.isRealization.rel_add _ _ _ _ hη_zt
        (S_q.g.toTrivialization.tgtRef.isRealization.rel_smul (-1) _ _ hrel_zt_sum)
      have hn := S_q.g.toTrivialization.tgtRef.isRealization.norm_rep _ _ hsub
      rw [neg_one_smul, add_neg_cancel, norm_zero] at hn
      have h0 := targetSpace_ae_zero_of_nrm_zero S_q.g.toTrivialization.tgtRef.choice
        (S_q.g.toTrivialization.tgtRef.isRealization.rep_mem _ _ hsub) hn.symm
      filter_upwards [h0] with z hz
      simp only [Pi.add_apply, Pi.smul_apply, neg_one_smul] at hz
      exact eq_of_sub_eq_zero (by rwa [sub_eq_add_neg])
    have hpt2_zero : ∀ᵐ z' ∂volume.restrict {z' : PlaneCoord | z' 1 ∈ Set.Ioo (L + 1) (3 * L / 2 + 2)},
        η_pt2 z' = 0 := by
      have hDxt2 : S_q.D xt2 (S_q.g.toTrivialization.srcIso xt2 v_tail) =
          S_q.g.toTrivialization.tgtIso xt2 (S_q.g.toTrivialization.pull S_q.D xt2 v_tail) :=
        ((S_q.g.toTrivialization.tgtIso xt2).apply_symm_apply _).symm
      have htgt_xt2 := S_q.g.toTrivialization.tgt_rep xt2 _ _ hη_pt2
      rw [← hDxt2] at htgt_xt2
      have hsrc_xt2 : (S_q.g.toTrivialization.srcModel xt2).rel (S_q.g.toTrivialization.srcIso xt2 v_tail)
          (fun z' => bumpUnit L (3 * L / 2 + 2) (z' 1) • ξ₂ z') := by
        dsimp only [v_tail]; rw [ContinuousLinearEquiv.apply_symm_apply]; exact hv_tail_m2
      have hloc := floerStageDeriv_local_eq m₂.models (S_q.hD xt2) (Set.Ioo (L + 1) (3 * L / 2 + 2)) isOpen_Ioo
        (fun s hs => (hHJ_xt2 s (by linarith [hs.1])).1.symm)
        (fun s hs => (hHJ_xt2 s (by linarith [hs.1])).2.symm)
        (fun z' hz' => hu_xt2 z' (by linarith [hz'.1]))
        hξ₂ hη_m2 hsrc_xt2 htgt_xt2 (by
          filter_upwards [ae_restrict_mem (isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet]
            with z' hz'
          rw [bumpUnit_eq_one (by linarith [hz'.1]) (by linarith [hz'.2]), one_smul])
      filter_upwards [hloc, ae_restrict_of_ae hm2_y2,
        ae_restrict_mem (isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet]
        with z' hz' hys hzS
      have hL2_0 : η_L2 z' = 0 := hη_L2_supp z' (by rw [abs_of_nonneg (by linarith [hzS.1])]; linarith [hzS.1])
      have hy2_0 : η_y2 z' = 0 := hy2_van z' (by linarith [hzS.1])
      rw [hL2_0, zero_add, hy2_0] at hys
      rw [hys] at hz'
      ext v
      have hv := congrArg (fun L => L v) hz'
      exact (S_q.g.toTrivialization.tgtTransport xt2 z').injective
        (by simpa only [floerTransportForm, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          ContinuousLinearMap.zero_apply, map_zero] using hv)
    have hleib_tail : ∀ᵐ z ∂volume.restrict {z : PlaneCoord | z 1 ∈ Set.Ioo (-L + 1) (-L / 2 + 2)},
        η_Q2 (z + L • planeDir 1) =
          (show PlaneCoord →L[ℝ] T.E from
            (1 - floerStep (z 1 + L / 2)) •
              (S_q.g.toTrivialization.tgtTransport xt1 z).toContinuousLinearMap.comp (η_pt1 z)) +
          deriv (fun s => 1 - floerStep (s + L / 2)) (z 1) •
            projDsAt (m₁.stage.path.J (z 1)) (m₁.stage.map.outward true z)
              (S_q.g.toTrivialization.srcTransport xt1 z
                ((S_q.g.toTrivialization.srcTransport xt2 (z + (2 * L) • planeDir 1)).symm
                  (ξ₂ (z + (2 * L) • planeDir 1)))) := by
      have hDxt1 : S_q.D xt1 (S_q.g.toTrivialization.srcIso xt1 (sqShiftSrc S_q (2 * L) v_tail)) =
          S_q.g.toTrivialization.tgtIso xt1 (S_q.g.toTrivialization.pull S_q.D xt1 (sqShiftSrc S_q (2 * L) v_tail)) :=
        ((S_q.g.toTrivialization.tgtIso xt1).apply_symm_apply _).symm
      have htgt_xt1 := S_q.g.toTrivialization.tgt_rep xt1 _ _ hη_pt1
      rw [← hDxt1] at htgt_xt1
      have hsrc_xt1 := S_q.g.toTrivialization.src_rep xt1 _ _ (sqShiftSrc_rep S_q (2 * L) _ _ hv_tail_rep)
      have hleib := floerStageDeriv_shift_leibniz (S_q.hD xt1) d₁.glued.models
        (Set.Ioo (1 : ℝ) (L / 2 + 2)) isOpen_Ioo (-L)
        (fun s hs => by
          have h1 := (hHJ_d1_m1 s hs.1).1
          rw [sub_eq_add_neg] at h1
          rw [h1, (hHJ_xt1 (s + -L) (by linarith [hs.2])).1])
        (fun s hs => by
          have h1 := (hHJ_d1_m1 s hs.1).2
          rw [sub_eq_add_neg] at h1
          rw [h1, (hHJ_xt1 (s + -L) (by linarith [hs.2])).2])
        (fun y hy => by
          have h1 : (y + (-L) • planeDir 1) 1 = y 1 - L := by simp [planeDir]; ring
          rw [← hu_d1_m1 y hy.1, ← hu_xt1 (y + (-L) • planeDir 1) (by rw [h1]; linarith [hy.2])])
        (a := fun s => 1 - floerStep (s - L / 2))
        (show ContDiff ℝ ∞ (fun s => 1 - floerStep (s - L / 2)) from contDiff_const.sub (floerStep_contDiff.comp (contDiff_id.sub contDiff_const)))
        hsrc_xt1 htgt_xt1 (hQ2_rep w₂ ξ₂ hξ₂) hη_Q2 (by
          filter_upwards [ae_restrict_mem (isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet]
            with y hy
          dsimp only [floerTransportSection]
          have h1 : (y + (-L) • planeDir 1 + (2 * L) • planeDir 1) 1 = y 1 + L := by simp [planeDir]; ring
          have hc : y + (-L) • planeDir 1 + (2 * L) • planeDir 1 = y + L • planeDir 1 := by
            rw [add_assoc, ← add_smul]; congr 2; ring
          have hbu1 : bumpUnit L (3 * L / 2 + 2) (y 1 + L) = 1 :=
            bumpUnit_eq_one (by linarith [hy.1]) (by linarith [hy.2])
          rw [h1, hc, hbu1, one_smul]
          by_cases hlt : |y 1| < 3 / 2
          · rw [if_pos hlt, htr_src_t1_pt y hy.1.le hlt]
            have hβ1 : 1 - floerStep (y 1 - L / 2) = 1 := by
              rw [floerStep_zero_of_le_neg_one (by linarith [hy.2, (abs_lt.1 hlt).2, G.hM_all_ge]), sub_zero]
            rw [hβ1, one_smul]
          · rw [if_neg hlt, if_neg (by linarith [hy.1])])
      rw [ae_restrict_axis_iff2 isOpen_Ioo] at hleib ⊢
      have hmp := (measurePreserving_add_right volume (L • planeDir 1)).quasiMeasurePreserving.ae hleib
      filter_upwards [hmp] with z hz hzS
      have h1 : (z + L • planeDir 1) 1 = z 1 + L := by simp [planeDir]
      have hc1 : z + L • planeDir 1 + (-L) • planeDir 1 = z := by
        rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
      have hres := hz ⟨by rw [h1]; linarith [hzS.1], by rw [h1]; linarith [hzS.2]⟩
      dsimp only [floerTransportForm, floerTransportSection] at hres
      rw [h1, hc1] at hres
      have hsub_L : z 1 + L - L / 2 = z 1 + L / 2 := by ring
      have hderiv_eq : deriv (fun s => 1 - floerStep (s - L / 2)) (z 1 + L) =
          deriv (fun s => 1 - floerStep (s + L / 2)) (z 1) := by
        have hdiff : DifferentiableAt ℝ (fun s => 1 - floerStep (s - L / 2)) (z 1 + L) :=
          (show ContDiff ℝ ∞ (fun s => 1 - floerStep (s - L / 2)) from
            contDiff_const.sub (floerStep_contDiff.comp (contDiff_id.sub contDiff_const))).differentiable (by simp) _
        have hhd : HasDerivAt (fun s => 1 - floerStep (s + L / 2))
            (deriv (fun s => 1 - floerStep (s - L / 2)) (z 1 + L) * 1) (z 1) := by
          have h1 := hdiff.hasDerivAt.comp (z 1) ((hasDerivAt_id (z 1)).add_const L)
          have hfun : (fun s => 1 - floerStep (s - L / 2)) ∘ (fun x => id x + L) = (fun s => 1 - floerStep (s + L / 2)) := by
            ext s; simp only [Function.comp_def, id_eq]; congr 2; ring
          rwa [hfun] at h1
        rw [hhd.deriv, mul_one]
      have hbu1 : bumpUnit L (3 * L / 2 + 2) ((z + (2 * L) • planeDir 1) 1) = 1 := by
        have : (z + (2 * L) • planeDir 1) 1 = z 1 + 2 * L := by simp [planeDir]
        rw [this]; exact bumpUnit_eq_one (by linarith [hzS.1]) (by linarith [hzS.2])
      have hJeq : d₁.glued.stage.path.J (z 1 + L) = m₁.stage.path.J (z 1) := by
        have h := (hHJ_d1_m1 (z 1 + L) (by linarith [hzS.1])).2
        have hadd : z 1 + L - L = z 1 := by ring
        rwa [hadd] at h
      have hueq : d₁.glued.stage.map.outward true (z + L • planeDir 1) = m₁.stage.map.outward true z := by
        have h := hu_d1_m1 (z + L • planeDir 1) (by rw [h1]; linarith [hzS.1])
        rw [hc1] at h; exact h.symm
      rw [hsub_L, hderiv_eq, hbu1, one_smul, hJeq, hueq] at hres
      exact hres
    refine tgt_eq_of_ae' m₁.tgt hlhs_rel hrhs_rel ?_
    refine ae_of_open_cover_axis4 (S₁ := Set.Ioi (-L / 2 + 1)) (S₂ := Set.Ioo (-L + 1) (-L / 2 + 2))
      (S₃ := Set.Iio (-L + 17 / 16)) (S₄ := Set.Iio (-L + 17 / 16))
      isOpen_Ioi isOpen_Ioo isOpen_Iio isOpen_Iio
      (fun s => by
        by_cases h1 : -L / 2 + 1 < s; · exact Or.inl h1
        by_cases h2 : -L + 1 < s; · exact Or.inr (Or.inl ⟨h2, by linarith⟩)
        exact Or.inr (Or.inr (Or.inl (show s < -L + 17 / 16 by linarith))))
      (by
        have he2_farpos_z : ∀ᵐ z ∂volume.restrict {z : PlaneCoord | z 1 ∈ Set.Ioi (-L / 2 + 1)},
            η_e2 (z + L • planeDir 1) = 0 := by
          rw [ae_restrict_axis_iff2 isOpen_Ioi] at he2_farpos ⊢
          have hmp := (measurePreserving_add_right volume (L • planeDir 1)).quasiMeasurePreserving.ae he2_farpos
          filter_upwards [hmp] with z hz hzS
          exact hz (show L / 2 + 1 < (z + L • planeDir 1) 1 by
            have : (z + L • planeDir 1) 1 = z 1 + L := by simp [planeDir]
            rw [this]; linarith [show -L / 2 + 1 < z 1 from hzS])
        filter_upwards [he2_farpos_z,
          ae_restrict_mem (isOpen_Ioi.preimage (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet]
          with z h0 hzS
        have hz_gt : -L / 2 + 1 < z 1 := hzS
        have hβ0 : 1 - floerStep (z 1 + L / 2) = 0 := by rw [floerStep_one_of_one_le (by linarith), sub_self]
        have hderiv0 : deriv (fun s => 1 - floerStep (s + L / 2)) (z 1) = 0 := by
          have hev : (fun s => 1 - floerStep (s + L / 2)) =ᶠ[𝓝 (z 1)] fun _ => (0 : ℝ) := by
            filter_upwards [(isOpen_Ioi (a := -L / 2 + 1)).mem_nhds hz_gt] with s hs
            rw [floerStep_one_of_one_le (by linarith [show -L / 2 + 1 < s from hs]), sub_self]
          rw [hev.deriv_eq, deriv_const]
        dsimp only [Pi.add_apply]
        rw [h0, ContinuousLinearMap.comp_zero, ite_self, smul_zero, smul_zero]
        dsimp only [ψ_1B]
        rw [hβ0, mul_zero, zero_smul, ContinuousLinearMap.comp_zero, hderiv0, zero_smul, smul_zero]
        exact (add_zero _).symm)
      (by
        have hpt2_z : ∀ᵐ z ∂volume.restrict {z : PlaneCoord | z 1 ∈ Set.Ioo (-L + 1) (-L / 2 + 2)},
            η_pt2 (z + (2 * L) • planeDir 1) = 0 := by
          rw [ae_restrict_axis_iff2 isOpen_Ioo] at hpt2_zero ⊢
          have hmp := (measurePreserving_add_right volume ((2 * L) • planeDir 1)).quasiMeasurePreserving.ae hpt2_zero
          filter_upwards [hmp] with z hz hzS
          have h1 : (z + (2 * L) • planeDir 1) 1 = z 1 + 2 * L := by simp [planeDir]
          exact hz ⟨by rw [h1]; linarith [hzS.1], by rw [h1]; linarith [hzS.2]⟩
        filter_upwards [hleib_tail, ae_restrict_of_ae hzt_ae, hpt2_z,
          ae_restrict_mem (isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet]
          with z hleib hzt hpt2_0 hzS
        have h1 : (z + L • planeDir 1) 1 = z 1 + L := by simp [planeDir]
        have hc1 : z + L • planeDir 1 + (-L) • planeDir 1 = z := by
          rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
        have hc2 : z + L • planeDir 1 + L • planeDir 1 = z + (2 * L) • planeDir 1 := by
          rw [add_assoc, ← add_smul]; congr 2; ring
        have hL2_0 : η_L2 (z + (2 * L) • planeDir 1) = 0 := by
          refine hη_L2_supp _ ?_
          have : (z + (2 * L) • planeDir 1) 1 = z 1 + 2 * L := by simp [planeDir]
          rw [this, abs_of_nonneg (by linarith [hzS.1])]; linarith [hzS.1]
        have hy2_0 : η_y2 (z + (2 * L) • planeDir 1) = 0 := by
          refine hy2_van _ ?_
          have : (z + (2 * L) • planeDir 1) 1 = z 1 + 2 * L := by simp [planeDir]
          rw [this]; linarith [hzS.1]
        have he2_eq : η_e2 (z + L • planeDir 1) = η_Q2 (z + L • planeDir 1) :=
          hη_e2_eq_Q2 _ (by rw [hc2]; exact hL2_0) (by rw [hc2]; exact hy2_0)
        have hT1_id : (if |(z + L • planeDir 1) 1| < 3 / 2 then
            ((S_q.g.toTrivialization.tgtTransport xt1 (z + L • planeDir 1 + (-L) • planeDir 1)).toContinuousLinearMap.comp
              ((S_q.g.toTrivialization.tgtTransport xq0 (z + L • planeDir 1)).symm).toContinuousLinearMap).comp
              (η_e2 (z + L • planeDir 1))
          else η_e2 (z + L • planeDir 1)) = η_e2 (z + L • planeDir 1) := by
          by_cases hlt : |(z + L • planeDir 1) 1| < 3 / 2
          · rw [if_pos hlt]
            ext v
            change S_q.g.toTrivialization.tgtTransport xt1 (z + L • planeDir 1 + (-L) • planeDir 1)
              ((S_q.g.toTrivialization.tgtTransport xq0 (z + L • planeDir 1)).symm
                (η_e2 (z + L • planeDir 1) v)) = η_e2 (z + L • planeDir 1) v
            exact htr_tgt_t1_id (z + L • planeDir 1) (by rw [h1]; linarith [hzS.1]) hlt _
          · rw [if_neg hlt]
        have hbu_sub : bumpUnit (L + 1) (3 * L / 2 + 2) ((z + (2 * L) • planeDir 1) 1) = 1 := by
          have : (z + (2 * L) • planeDir 1) 1 = z 1 + 2 * L := by simp [planeDir]
          rw [this]; exact bumpUnit_eq_one (by linarith [hzS.1]) (by linarith [hzS.2])
        rw [hbu_sub, one_smul, hpt2_0, sub_zero, sub_add_cancel] at hzt
        have hcut_eq : (1 - neckCut17 (z 1 + L)) * floerStep (z 1 + L) =
            stepCutoff (17 / 16) (9 / 8) (z 1 + L) := hcut_id (z 1 + L)
        have hfs1 : floerStep (z 1 + L) = 1 := floerStep_one_of_one_le (by linarith [hzS.1])
        have hsc_eq : stepCutoff (17 / 16) (9 / 8) (z 1 + L) = 1 - neckCut17 (z 1 + L) := by
          rw [← hcut_eq, hfs1, mul_one]
        have hwin_deriv : deriv (fun s => 1 - floerStep (s + L / 2)) (z 1) •
            projDsAt (m₁.stage.path.J (z 1)) (m₁.stage.map.outward true z)
              (winBumpNeg (3 * L / 2 - 1) (3 * L / 2 + 1) (z 1 + 2 * L) •
                S_q.g.toTrivialization.srcTransport xt1 z
                  ((S_q.g.toTrivialization.srcTransport xt2 (z + (2 * L) • planeDir 1)).symm
                    (ξ₂ (z + (2 * L) • planeDir 1)))) =
            deriv (fun s => 1 - floerStep (s + L / 2)) (z 1) •
            projDsAt (m₁.stage.path.J (z 1)) (m₁.stage.map.outward true z)
              (S_q.g.toTrivialization.srcTransport xt1 z
                ((S_q.g.toTrivialization.srcTransport xt2 (z + (2 * L) • planeDir 1)).symm
                  (ξ₂ (z + (2 * L) • planeDir 1)))) := by
          by_cases hmid : -L / 2 - 1 ≤ z 1 ∧ z 1 ≤ -L / 2 + 1
          · rw [winBumpNeg_eq_one (by linarith [hmid.1]) (by linarith [hmid.2]), one_smul]
          · rw [not_and_or] at hmid
            have hderiv0 : deriv (fun s => 1 - floerStep (s + L / 2)) (z 1) = 0 := by
              rcases hmid with h | h
              · have hev : (fun s => 1 - floerStep (s + L / 2)) =ᶠ[𝓝 (z 1)] fun _ => (1 : ℝ) := by
                  filter_upwards [(isOpen_Iio (a := -L / 2 - 1)).mem_nhds (lt_of_not_ge h)] with s hs
                  rw [floerStep_zero_of_le_neg_one (by linarith [show s < -L / 2 - 1 from hs]), sub_zero]
                rw [hev.deriv_eq, deriv_const]
              · have hev : (fun s => 1 - floerStep (s + L / 2)) =ᶠ[𝓝 (z 1)] fun _ => (0 : ℝ) := by
                  filter_upwards [(isOpen_Ioi (a := -L / 2 + 1)).mem_nhds (lt_of_not_ge h)] with s hs
                  rw [floerStep_one_of_one_le (by linarith [show -L / 2 + 1 < s from hs]), sub_self]
                rw [hev.deriv_eq, deriv_const]
            rw [hderiv0, zero_smul, zero_smul]
        dsimp only [Pi.add_apply]
        rw [hT1_id, he2_eq, hfs1, one_smul, hleib, hzt, hwin_deriv, smul_add]
        congr 1
        dsimp only [ψ_1B]
        rw [hsc_eq, smul_smul]
        ext v
        change ((1 - neckCut17 (z 1 + L)) * (1 - floerStep (z 1 + L / 2))) •
            (S_q.g.toTrivialization.tgtTransport xt1 z (η_pt1 z v)) =
          S_q.g.toTrivialization.tgtTransport xt1 z
            (((1 - neckCut17 (z 1 + L)) * (1 - floerStep (z 1 + L / 2))) • η_pt1 z v)
        rw [_root_.map_smul])
      (by
        filter_upwards [ae_restrict_mem (isOpen_Iio.preimage (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet]
          with z hzS
        have hz_lt : z 1 < -L + 17 / 16 := hzS
        have hsc0 : stepCutoff (17 / 16) (9 / 8) (z 1 + L) = 0 :=
          stepCutoff_eq_zero (by norm_num) (by linarith)
        have hcut0 : (1 - neckCut17 (z 1 + L)) * floerStep (z 1 + L) = 0 := by
          rw [hcut_id, hsc0]
        have hderiv0 : deriv (fun s => 1 - floerStep (s + L / 2)) (z 1) = 0 := by
          have hev : (fun s => 1 - floerStep (s + L / 2)) =ᶠ[𝓝 (z 1)] fun _ => (1 : ℝ) := by
            filter_upwards [(isOpen_Iio (a := -L / 2 - 1)).mem_nhds (show z 1 < -L / 2 - 1 by linarith)] with s hs
            rw [floerStep_zero_of_le_neg_one (by linarith [show s < -L / 2 - 1 from hs]), sub_zero]
          rw [hev.deriv_eq, deriv_const]
        simp only [Pi.add_apply, smul_smul, hcut0, zero_smul, ψ_1B, hsc0, zero_mul, mul_zero,
          ContinuousLinearMap.comp_zero, hderiv0, add_zero])
      (by
        filter_upwards [ae_restrict_mem (isOpen_Iio.preimage (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet]
          with z hzS
        have hz_lt : z 1 < -L + 17 / 16 := hzS
        have hsc0 : stepCutoff (17 / 16) (9 / 8) (z 1 + L) = 0 :=
          stepCutoff_eq_zero (by norm_num) (by linarith)
        have hcut0 : (1 - neckCut17 (z 1 + L)) * floerStep (z 1 + L) = 0 := by
          rw [hcut_id, hsc0]
        have hderiv0 : deriv (fun s => 1 - floerStep (s + L / 2)) (z 1) = 0 := by
          have hev : (fun s => 1 - floerStep (s + L / 2)) =ᶠ[𝓝 (z 1)] fun _ => (1 : ℝ) := by
            filter_upwards [(isOpen_Iio (a := -L / 2 - 1)).mem_nhds (show z 1 < -L / 2 - 1 by linarith)] with s hs
            rw [floerStep_zero_of_le_neg_one (by linarith [show s < -L / 2 - 1 from hs]), sub_zero]
          rw [hev.deriv_eq, deriv_const]
        simp only [Pi.add_apply, smul_smul, hcut0, zero_smul, ψ_1B, hsc0, zero_mul, mul_zero,
          ContinuousLinearMap.comp_zero, hderiv0, add_zero])
  rw [heq_1B]
  have h2_bd : ‖mul_ext17_1 e_1B2‖ ≤ C_cut2 * Real.exp (-δ * L) * ‖w₂‖ := by
    have hm := (mul_ext17_1.le_opNorm e_1B2).trans (mul_le_mul_of_nonneg_right hmul_ext17_1_n (norm_nonneg e_1B2))
    have hcomm_nn : 0 ≤ C_comm := by
      have := axisMultConst_nonneg k hMstep_nn; have := axisMultConst_nonneg (k - 1) hMstep_nn
      dsimp [C_comm]; positivity
    have h1 : ‖mul_ext17_1 e_1B2‖ ≤ axisMultConst (k - 1) B.M_n17 * (C_comm * (C_win * Real.exp (-δ * L) * ‖w₂‖)) :=
      hm.trans (mul_le_mul_of_nonneg_left (he1B2_norm.trans (mul_le_mul_of_nonneg_left hu_win_norm hcomm_nn))
        (axisMultConst_nonneg (k - 1) hMn17_nn))
    calc ‖mul_ext17_1 e_1B2‖
        ≤ axisMultConst (k - 1) B.M_n17 * C_comm * C_win * Real.exp (-δ * L) * ‖w₂‖ := by linarith
      _ ≤ C_cut2 * Real.exp (-δ * L) * ‖w₂‖ := by
          have : axisMultConst (k - 1) B.M_n17 * C_comm * C_win ≤ C_cut2 := by dsimp [C_cut2]; linarith
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this (Real.exp_nonneg _)) (norm_nonneg w₂)
  exact (norm_add_le e_1B1 (mul_ext17_1 e_1B2)).trans (add_le_add he1B1_norm h2_bd)


end Patch2

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal

end
