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

theorem patch2_build_op
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ)
    (hm : m₁.stage.path.matches m₂.stage.path)
    (A₁ A₂ : FloerTube q)
    (S_q : ConstOrbitSetup m₁ A₁) (G : FixedGluingConstants m₁ m₂ A₁ S_q)
    (P : TubeDeformThreshold m₁ m₂ A₁ A₂)
    (Q₁ : EndTailThreshold m₁ A₁) (Q₂ : PosEndTailThreshold m₂ A₁)
    (B : PatchCutBounds k)
    (L : ℝ) (hL_nd : neckDeformMinL P ≤ L)
    (hL_R : (max m₁.R m₂.R : ℝ) ≤ L / 2 - 4)
    (hL_tail : max (max Q₁.N Q₂.N) (G.M_all + 8) ≤ L / 2 - 4)
    (hUq_def : ∀ τ : unitInterval, neckDeformStage P L hL_nd τ ∈ G.V_iso)
    (hUq_t1 : tail1Stage Q₁ (L / 2 - 4)
      (max_le ((le_max_left _ _).trans ((le_max_left _ _).trans hL_tail))
        (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)])) ∈ G.V_iso)
    (hUq_t2 : tail2Stage m₁ Q₂ (L / 2 - 4)
      (max_le ((le_max_right _ _).trans ((le_max_left _ _).trans hL_tail))
        (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)])) ∈ G.V_iso)
    (qf : QFactoredDeformFamily m₁ m₂ hm A₁ A₂ S_q P L hL_nd
      (fun τ => (G.hV_iso _ (hUq_def τ)).choose))
    (D : GluedSplitData m₁ m₂ hm A₁ A₂ S_q G P Q₁ Q₂ L hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf) :
    let hR_half_1 : max Q₁.N 1 ≤ L / 2 - 4 :=
      max_le ((le_max_left _ _).trans ((le_max_left _ _).trans hL_tail))
        (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)])
    let hR_half_2 : max Q₂.N 1 ≤ L / 2 - 4 :=
      max_le ((le_max_right _ _).trans ((le_max_left _ _).trans hL_tail))
        (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)])
    let xq0 : S_q.Uq := ⟨(neckDeformStage P L hL_nd 0).includeData, (G.hV_iso _ (hUq_def 0)).choose⟩
    let xt1 : S_q.Uq := ⟨(tail1Stage Q₁ (L / 2 - 4) hR_half_1).includeData, (G.hV_iso _ hUq_t1).choose⟩
    let xt2 : S_q.Uq := ⟨(tail2Stage m₁ Q₂ (L / 2 - 4) hR_half_2).includeData, (G.hV_iso _ hUq_t2).choose⟩
    let M_chi : ℝ := (2 ^ k : ℝ) * B.M_step ^ 2
    let C_u2 : ℝ := axisMultConst k B.M_step
    let C_u1 : ℝ := G.C_eq * G.C_iso * G.C_eq * Real.exp (4 * δ) * G.C_iso * G.C_eq * axisMultConst k M_chi
    let C_Q2 : ℝ := max C_u1 C_u2 + 1
    ∃ (Q₂_raw : m₂.W →L[ℝ] qf.F₀.d₁.glued.W)
      (m2_to_xt2_s : m₂.W →L[ℝ] S_q.g.toTrivialization.Ws xt2)
      (xt1_to_m1_s : S_q.g.toTrivialization.Ws xt1 →L[ℝ] m₁.W),
      (∀ w₂ : m₂.W, ‖D.splitW (Q₂_raw w₂)‖ ≤ C_Q2 * ‖w₂‖) ∧
      (∀ (w₂ : m₂.W) (ξ₂ : PlaneCoord → T.E), m₂.src.rel w₂ ξ₂ →
        qf.F₀.d₁.glued.src.rel (Q₂_raw w₂) (fun y =>
          if |y 1| < 3 / 2 then
            S_q.g.toTrivialization.srcTransport xq0 y
              ((S_q.g.toTrivialization.srcTransport xt2 (y + L • planeDir 1)).symm (ξ₂ (y + L • planeDir 1)))
          else if y 1 ≤ 0 then ξ₂ (y + L • planeDir 1)
          else (1 - floerStep (y 1 - L / 2)) • S_q.g.toTrivialization.srcTransport xt1 (y + (-L) • planeDir 1)
            ((S_q.g.toTrivialization.srcTransport xt2 (y + L • planeDir 1)).symm (ξ₂ (y + L • planeDir 1))))) ∧
      (∀ (u : m₂.W) (ξ : PlaneCoord → T.E), m₂.src.rel u ξ →
        (S_q.g.toTrivialization.srcModel xt2).rel (m2_to_xt2_s u)
          (fun y => stepCutoff (L / 2 - 7 / 4) (L / 2 - 3 / 2) ((y + (0 : ℝ) • planeDir 1) 1) • ξ (y + (0 : ℝ) • planeDir 1))) ∧
      (∀ (u : S_q.g.toTrivialization.Ws xt1) (ξ : PlaneCoord → T.E), (S_q.g.toTrivialization.srcModel xt1).rel u ξ →
        m₁.src.rel (xt1_to_m1_s u)
          (fun y => (1 - stepCutoff (-(L / 2 - 3 / 2)) (-(L / 2 - 7 / 4)) ((y + (0 : ℝ) • planeDir 1) 1)) • ξ (y + (0 : ℝ) • planeDir 1))) := by
  have hδ : 0 < δ := m₁.stage.small.2.1
  let M_chi : ℝ := (2 ^ k : ℝ) * B.M_step ^ 2
  have hMchi_nn : 0 ≤ M_chi := by dsimp [M_chi]; positivity
  have hMstep_nn : 0 ≤ B.M_step := by linarith only [B.hM_step]
  let C_u2 : ℝ := axisMultConst k B.M_step
  let C_u1 : ℝ := G.C_eq * G.C_iso * G.C_eq * Real.exp (4 * δ) * G.C_iso * G.C_eq * axisMultConst k M_chi
  let C_Q2 : ℝ := max C_u1 C_u2 + 1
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
  -- Build `u₂_op : m₂.W →L m₂.W` and `u₁_op : m₂.W →L m₁.W`
  obtain ⟨u₂_op, hu₂_n, hu₂_rep⟩ := exists_axis_mul_src m₂.src hMstep_nn
    (show ContDiff ℝ ∞ (fun s => 1 - floerStep (s - L)) from contDiff_const.sub (floerStep_contDiff.comp (contDiff_id.sub contDiff_const)))
    (R := L + 2) (cPos := 0) (cNeg := 1)
    (fun s hs => by rw [floerStep_one_of_one_le (by linarith), sub_self])
    (fun s hs => by rw [floerStep_zero_of_le_neg_one (by linarith), sub_zero])
    (fun j hj s => by simpa only [sub_eq_add_neg] using B.h_one_sub_step (-L) j hj s)
  let χ₂ : ℝ → ℝ := fun z' => floerStep (z' - L) * (1 - floerStep (z' - 3 * L / 2))
  have hχ₂_cd : ContDiff ℝ ∞ χ₂ :=
    (floerStep_contDiff.comp (contDiff_id.sub contDiff_const)).mul
      (contDiff_const.sub (floerStep_contDiff.comp (contDiff_id.sub contDiff_const)))
  have hχ₂_bd : ∀ j ≤ k, ∀ s : ℝ, |iteratedDeriv j χ₂ s| ≤ M_chi :=
    iteratedDeriv_mul_bound hMstep_nn
      (floerStep_contDiff.comp (contDiff_id.sub contDiff_const))
      (contDiff_const.sub (floerStep_contDiff.comp (contDiff_id.sub contDiff_const)))
      (fun j hj s => by simpa only [sub_eq_add_neg] using B.h_step (-L) j hj s)
      (fun j hj s => by simpa only [sub_eq_add_neg] using B.h_one_sub_step (-(3 * L / 2)) j hj s)
  obtain ⟨mul_χ₂, hmul_χ₂_n, hmul_χ₂_rep⟩ := exists_axis_mul_src m₂.src hMchi_nn hχ₂_cd
    (R := 2 * L + 2) (cPos := 0) (cNeg := 0)
    (fun s hs => by dsimp only [χ₂]; rw [show floerStep (s - 3 * L / 2) = 1 from floerStep_one_of_one_le (by linarith [G.hM_all_ge]), sub_self, mul_zero])
    (fun s hs => by dsimp only [χ₂]; rw [floerStep_zero_of_le_neg_one (by linarith [G.hM_all_ge]), zero_mul]) hχ₂_bd
  obtain ⟨m2_to_xt2_s, hm2_to_xt2_s⟩ := exists_shift_pos_clm_src m₂.src (S_q.g.toTrivialization.srcModel xt2)
    (a := 0) (B' := L / 2 - 2) (B := L / 2 - 7 / 4) (by linarith)
    (fun z hz => by simpa only [neg_zero, zero_smul, add_zero] using hu_xt2 z hz.le)
    (φ := fun z => stepCutoff (L / 2 - 7 / 4) (L / 2 - 3 / 2) z) (stepCutoff_contDiff _ _)
    (Rφ := L) (cPos := 1)
    (fun s hs => stepCutoff_eq_one (by linarith) (by linarith [G.hM_all_ge]))
    (fun s hs => stepCutoff_eq_zero (by linarith) hs)
  obtain ⟨xt1_to_m1_s, hxt1_to_m1_s⟩ := exists_shift_neg_clm_src (S_q.g.toTrivialization.srcModel xt1) m₁.src
    (a := 0) (B' := L / 2 - 2) (B := L / 2 - 7 / 4) (by linarith)
    (fun z hz => by simpa only [neg_zero, zero_smul, add_zero] using (hu_xt1 z hz.le).symm)
    (φ := fun z => 1 - stepCutoff (-(L / 2 - 3 / 2)) (-(L / 2 - 7 / 4)) z)
    (contDiff_const.sub (stepCutoff_contDiff _ _))
    (Rφ := L) (cNeg := 1)
    (fun s hs => by dsimp only; rw [stepCutoff_eq_zero (by linarith) (by linarith [G.hM_all_ge])]; ring)
    (fun s hs => by dsimp only; rw [stepCutoff_eq_one (by linarith) hs]; ring)
  let u₁_op : m₂.W →L[ℝ] m₁.W :=
    xt1_to_m1_s.comp ((S_q.g.toTrivialization.srcIso xt1).toContinuousLinearMap.comp
      ((sqShiftSrc S_q (2 * L)).comp
        (((S_q.g.toTrivialization.srcIso xt2).symm).toContinuousLinearMap.comp
          (m2_to_xt2_s.comp mul_χ₂))))
  let Q₂_raw : m₂.W →L[ℝ] d₁.glued.W := D.glueW.comp (u₁_op.prod u₂_op)
  have hu₁_rep : ∀ (w₂ : m₂.W) (ξ₂ : PlaneCoord → T.E), m₂.src.rel w₂ ξ₂ →
      m₁.src.rel (u₁_op w₂) (fun z => χ₂ (z 1 + 2 * L) •
        S_q.g.toTrivialization.srcTransport xt1 z
          ((S_q.g.toTrivialization.srcTransport xt2 (z + (2 * L) • planeDir 1)).symm
            (ξ₂ (z + (2 * L) • planeDir 1)))) := by
    intro w₂ ξ₂ hξ₂
    have h1 := hmul_χ₂_rep w₂ ξ₂ hξ₂
    have h2 := hm2_to_xt2_s _ _ h1
    have h2' : (S_q.g.toTrivialization.srcModel xt2).rel (m2_to_xt2_s (mul_χ₂ w₂))
        (fun z' => χ₂ (z' 1) • ξ₂ z') := by
      have hae : ∀ᵐ z' : PlaneCoord,
          stepCutoff (L / 2 - 7 / 4) (L / 2 - 3 / 2) ((z' + (0 : ℝ) • planeDir 1) 1) •
            (χ₂ ((z' + (0 : ℝ) • planeDir 1) 1) • ξ₂ (z' + (0 : ℝ) • planeDir 1)) = χ₂ (z' 1) • ξ₂ z' :=
        Filter.Eventually.of_forall fun z' => by
          simp only [zero_smul, add_zero]
          by_cases hz : L - 1 ≤ z' 1
          · rw [stepCutoff_eq_one (by linarith) (by linarith), one_smul]
          · simp [χ₂, floerStep_zero_of_le_neg_one (by linarith : z' 1 - L ≤ -1)]
      exact (S_q.g.toTrivialization.srcModel xt2).ae_rep _ _ _ h2 hae
        ((alongSet_congr ((S_q.g.toTrivialization.srcModel xt2).isRealization.rep_mem _ _ h2) (hae.mono fun _ h => h.symm)).1)
    have h3 := srcIso_symm_rep S_q xt2.2 _ _ h2'
    have h4 := sqShiftSrc_rep S_q (2 * L) _ _ h3
    have h5 := S_q.g.toTrivialization.src_rep xt1 _ _ h4
    have h6 := hxt1_to_m1_s _ _ h5
    have hae : ∀ᵐ z : PlaneCoord,
        (1 - stepCutoff (-(L / 2 - 3 / 2)) (-(L / 2 - 7 / 4)) ((z + (0 : ℝ) • planeDir 1) 1)) •
          S_q.g.toTrivialization.srcTransport xt1 (z + (0 : ℝ) • planeDir 1)
            ((S_q.g.toTrivialization.srcTransport xt2 (z + (0 : ℝ) • planeDir 1 + (2 * L) • planeDir 1)).symm
              (χ₂ ((z + (0 : ℝ) • planeDir 1 + (2 * L) • planeDir 1) 1) •
                ξ₂ (z + (0 : ℝ) • planeDir 1 + (2 * L) • planeDir 1))) =
        χ₂ (z 1 + 2 * L) • S_q.g.toTrivialization.srcTransport xt1 z
          ((S_q.g.toTrivialization.srcTransport xt2 (z + (2 * L) • planeDir 1)).symm
            (ξ₂ (z + (2 * L) • planeDir 1))) := Filter.Eventually.of_forall fun z => by
      simp only [zero_smul, add_zero]
      have hz1 : (z + (2 * L) • planeDir 1) 1 = z 1 + 2 * L := by simp [planeDir]
      rw [hz1, _root_.map_smul, _root_.map_smul]
      by_cases hz : z 1 ≤ -L / 2 + 1
      · rw [stepCutoff_eq_zero (by linarith) (by linarith), sub_zero, one_smul]
      · simp [χ₂, floerStep_one_of_one_le (by linarith : 1 ≤ z 1 + 2 * L - 3 * L / 2)]
    exact m₁.src.ae_rep _ _ _ h6 hae ((alongSet_congr (m₁.src.isRealization.rep_mem _ _ h6) (hae.mono fun _ h => h.symm)).1)
  have hu₁_norm : ∀ w₂ : m₂.W, ‖u₁_op w₂‖ ≤ C_u1 * ‖w₂‖ := by
    intro w₂
    obtain ⟨ξ₂, hξ₂⟩ := m₂.src.isRealization.exists_rep w₂
    have h1 := hmul_χ₂_rep w₂ ξ₂ hξ₂
    have h2 : (S_q.g.toTrivialization.srcModel xt2).rel (m2_to_xt2_s (mul_χ₂ w₂))
        (fun z' => χ₂ (z' 1) • ξ₂ z') := by
      have hm := hm2_to_xt2_s _ _ h1
      have hae : ∀ᵐ z' : PlaneCoord,
          stepCutoff (L / 2 - 7 / 4) (L / 2 - 3 / 2) ((z' + (0 : ℝ) • planeDir 1) 1) •
            (χ₂ ((z' + (0 : ℝ) • planeDir 1) 1) • ξ₂ (z' + (0 : ℝ) • planeDir 1)) = χ₂ (z' 1) • ξ₂ z' :=
        Filter.Eventually.of_forall fun z' => by
          simp only [zero_smul, add_zero]
          by_cases hz : L - 1 ≤ z' 1
          · rw [stepCutoff_eq_one (by linarith) (by linarith), one_smul]
          · simp [χ₂, floerStep_zero_of_le_neg_one (by linarith : z' 1 - L ≤ -1)]
      exact (S_q.g.toTrivialization.srcModel xt2).ae_rep _ _ _ hm hae
        ((alongSet_congr ((S_q.g.toTrivialization.srcModel xt2).isRealization.rep_mem _ _ hm) (hae.mono fun _ h => h.symm)).1)
    have h3 := srcIso_symm_rep S_q xt2.2 _ _ h2
    have h4 := sqShiftSrc_rep S_q (2 * L) _ _ h3
    have h5 := S_q.g.toTrivialization.src_rep xt1 _ _ h4
    have h6 := hu₁_rep w₂ ξ₂ hξ₂
    have h5' : (S_q.g.toTrivialization.srcModel xt1).rel
        (S_q.g.toTrivialization.srcIso xt1 (sqShiftSrc S_q (2 * L) ((S_q.g.toTrivialization.srcIso xt2).symm (m2_to_xt2_s (mul_χ₂ w₂)))))
        (fun z => χ₂ (z 1 + 2 * L) • S_q.g.toTrivialization.srcTransport xt1 z
          ((S_q.g.toTrivialization.srcTransport xt2 (z + (2 * L) • planeDir 1)).symm
            (ξ₂ (z + (2 * L) • planeDir 1)))) :=
      src_ae_rep_of_ae2 (S_q.g.toTrivialization.srcModel xt1) h5 (Filter.Eventually.of_forall fun z => by
        dsimp only [floerTransportSection]
        have hz1 : (z + (2 * L) • planeDir 1) 1 = z 1 + 2 * L := by simp [planeDir]
        rw [hz1, _root_.map_smul, _root_.map_smul])
    have hn_m1 : ‖u₁_op w₂‖ ≤ G.C_eq * ‖S_q.g.toTrivialization.srcIso xt1
        (sqShiftSrc S_q (2 * L) ((S_q.g.toTrivialization.srcIso xt2).symm (m2_to_xt2_s (mul_χ₂ w₂))))‖ :=
      (norm_eq_m1_ws_neg_tail G xt1.2 (M_supp := L / 2 - 2) (by linarith)
        (fun z hz => hu_xt1 z hz) _ _ _ h6 h5' (fun z hz => by
          simp [χ₂, floerStep_one_of_one_le (by linarith : 1 ≤ z 1 + 2 * L - 3 * L / 2)])).2
    have hn_iso1 : ‖S_q.g.toTrivialization.srcIso xt1 _‖ ≤
        G.C_iso * ‖sqShiftSrc S_q (2 * L) ((S_q.g.toTrivialization.srcIso xt2).symm (m2_to_xt2_s (mul_χ₂ w₂)))‖ :=
      ((G.hV_iso _ hUq_t1).choose_spec.1 _).1
    have hn_sh : ‖sqShiftSrc S_q (2 * L) ((S_q.g.toTrivialization.srcIso xt2).symm (m2_to_xt2_s (mul_χ₂ w₂)))‖ ≤
        G.C_eq * Real.exp (2 * δ * ((L + 2) - L)) *
          ‖(S_q.g.toTrivialization.srcIso xt2).symm (m2_to_xt2_s (mul_χ₂ w₂))‖ :=
      sqShiftSrc_pos_to_neg_le G (B_supp := L + 1) (B := L + 2) (by linarith) (by linarith) (by linarith)
        _ _ h3
        (fun z' hz' => by simp [χ₂, floerStep_zero_of_le_neg_one (by linarith : z' 1 - L ≤ -1)])
        (fun z' hz' => by simp [χ₂, floerStep_one_of_one_le (by linarith : 1 ≤ z' 1 - 3 * L / 2)])
    have hn_iso2 : ‖(S_q.g.toTrivialization.srcIso xt2).symm (m2_to_xt2_s (mul_χ₂ w₂))‖ ≤
        G.C_iso * ‖m2_to_xt2_s (mul_χ₂ w₂)‖ := by
      have h := ((G.hV_iso _ hUq_t2).choose_spec.1 ((S_q.g.toTrivialization.srcIso xt2).symm (m2_to_xt2_s (mul_χ₂ w₂)))).2
      rwa [ContinuousLinearEquiv.apply_symm_apply] at h
    have hn_m2 : ‖m2_to_xt2_s (mul_χ₂ w₂)‖ ≤ G.C_eq * ‖mul_χ₂ w₂‖ :=
      (norm_eq_m2_ws_pos_tail G xt2.2 (M_supp := L / 2 - 2) (by linarith)
        (fun z' hz' => hu_xt2 z' hz') (mul_χ₂ w₂) _ _ h1 h2 (fun z' hz' => by
          simp [χ₂, floerStep_zero_of_le_neg_one (by linarith : z' 1 - L ≤ -1)])).1
    have hn_mul : ‖mul_χ₂ w₂‖ ≤ axisMultConst k M_chi * ‖w₂‖ :=
      (mul_χ₂.le_opNorm w₂).trans (mul_le_mul_of_nonneg_right hmul_χ₂_n (norm_nonneg w₂))
    have hexp : Real.exp (2 * δ * (L + 2 - L)) = Real.exp (4 * δ) := by congr 1; ring
    rw [hexp] at hn_sh
    have hCeq_nn : 0 ≤ G.C_eq := by linarith only [G.hC_eq_pos]
    have hCiso_nn : 0 ≤ G.C_iso := G.hC_iso_pos.le
    calc ‖u₁_op w₂‖
        ≤ G.C_eq * (G.C_iso * (G.C_eq * Real.exp (4 * δ) * (G.C_iso * (G.C_eq * (axisMultConst k M_chi * ‖w₂‖))))) :=
          hn_m1.trans (mul_le_mul_of_nonneg_left (hn_iso1.trans (mul_le_mul_of_nonneg_left
            (hn_sh.trans (mul_le_mul_of_nonneg_left (hn_iso2.trans (mul_le_mul_of_nonneg_left
              (hn_m2.trans (mul_le_mul_of_nonneg_left hn_mul hCeq_nn)) hCiso_nn)) (by positivity)))
            hCiso_nn)) hCeq_nn)
      _ = C_u1 * ‖w₂‖ := by dsimp [C_u1]; ring
  -- Exact representative of `Q₂_raw w₂` and `D.splitW (Q₂_raw w₂) = (u₁_op w₂, u₂_op w₂)`
  have hQ2_rep : ∀ (w₂ : m₂.W) (ξ₂ : PlaneCoord → T.E), m₂.src.rel w₂ ξ₂ →
      d₁.glued.src.rel (Q₂_raw w₂) (fun y =>
        if |y 1| < 3 / 2 then
          S_q.g.toTrivialization.srcTransport xq0 y
            ((S_q.g.toTrivialization.srcTransport xt2 (y + L • planeDir 1)).symm (ξ₂ (y + L • planeDir 1)))
        else if y 1 ≤ 0 then ξ₂ (y + L • planeDir 1)
        else (1 - floerStep (y 1 - L / 2)) • S_q.g.toTrivialization.srcTransport xt1 (y + (-L) • planeDir 1)
          ((S_q.g.toTrivialization.srcTransport xt2 (y + L • planeDir 1)).symm (ξ₂ (y + L • planeDir 1)))) := by
    intro w₂ ξ₂ hξ₂
    have hgl := D.glueW_rep (u₁_op w₂) (u₂_op w₂) _ _ (hu₁_rep w₂ ξ₂ hξ₂) (hu₂_rep w₂ ξ₂ hξ₂)
      (fun z hz => by simp [χ₂, floerStep_zero_of_le_neg_one (by linarith : z 1 + 2 * L - L ≤ -1)])
      (fun z' hz' => by simp [floerStep_one_of_one_le (by linarith : 1 ≤ z' 1 - L)])
    have hae : ∀ᵐ y : PlaneCoord,
        ((if |y 1| < 3 / 2 then
            S_q.g.toTrivialization.srcTransport xq0 y
              ((S_q.g.toTrivialization.srcTransport xt1 (y + (-L) • planeDir 1)).symm
                (χ₂ ((y + (-L) • planeDir 1) 1 + 2 * L) •
                  S_q.g.toTrivialization.srcTransport xt1 (y + (-L) • planeDir 1)
                    ((S_q.g.toTrivialization.srcTransport xt2 (y + (-L) • planeDir 1 + (2 * L) • planeDir 1)).symm
                      (ξ₂ (y + (-L) • planeDir 1 + (2 * L) • planeDir 1)))))
          else χ₂ ((y + (-L) • planeDir 1) 1 + 2 * L) •
            S_q.g.toTrivialization.srcTransport xt1 (y + (-L) • planeDir 1)
              ((S_q.g.toTrivialization.srcTransport xt2 (y + (-L) • planeDir 1 + (2 * L) • planeDir 1)).symm
                (ξ₂ (y + (-L) • planeDir 1 + (2 * L) • planeDir 1)))) +
          (if |y 1| < 3 / 2 then
            S_q.g.toTrivialization.srcTransport xq0 y
              ((S_q.g.toTrivialization.srcTransport xt2 (y + L • planeDir 1)).symm
                ((1 - floerStep ((y + L • planeDir 1) 1 - L)) • ξ₂ (y + L • planeDir 1)))
          else (1 - floerStep ((y + L • planeDir 1) 1 - L)) • ξ₂ (y + L • planeDir 1))) =
        (if |y 1| < 3 / 2 then
          S_q.g.toTrivialization.srcTransport xq0 y
            ((S_q.g.toTrivialization.srcTransport xt2 (y + L • planeDir 1)).symm (ξ₂ (y + L • planeDir 1)))
        else if y 1 ≤ 0 then ξ₂ (y + L • planeDir 1)
        else (1 - floerStep (y 1 - L / 2)) • S_q.g.toTrivialization.srcTransport xt1 (y + (-L) • planeDir 1)
          ((S_q.g.toTrivialization.srcTransport xt2 (y + L • planeDir 1)).symm (ξ₂ (y + L • planeDir 1)))) :=
      Filter.Eventually.of_forall fun y => by
        have h1 : (y + (-L) • planeDir 1) 1 + 2 * L = y 1 + L := by simp [planeDir]; ring
        have h2 : (y + L • planeDir 1) 1 - L = y 1 := by simp [planeDir]
        have hc : y + (-L) • planeDir 1 + (2 * L) • planeDir 1 = y + L • planeDir 1 := by
          rw [add_assoc, ← add_smul]; congr 2; ring
        rw [h1, h2, hc]
        have hχ_eq : χ₂ (y 1 + L) = floerStep (y 1) * (1 - floerStep (y 1 - L / 2)) := by
          unfold χ₂; congr 2 <;> ring
        rw [hχ_eq]
        by_cases hlt : |y 1| < 3 / 2
        · rw [if_pos hlt, if_pos hlt, if_pos hlt]
          have hβ1 : 1 - floerStep (y 1 - L / 2) = 1 := by
            rw [floerStep_zero_of_le_neg_one (by linarith [(abs_lt.1 hlt).2, G.hM_all_ge]), sub_zero]
          rw [hβ1, mul_one, _root_.map_smul, _root_.map_smul, _root_.map_smul, _root_.map_smul,
            ContinuousLinearEquiv.symm_apply_apply, ← add_smul, add_sub_cancel, one_smul]
        · rw [if_neg hlt, if_neg hlt, if_neg hlt]
          by_cases hle : y 1 ≤ 0
          · rw [if_pos hle]
            have hs0 : floerStep (y 1) = 0 := floerStep_zero_of_le_neg_one (by linarith [abs_of_nonpos hle, not_lt.1 hlt])
            rw [hs0, zero_mul, zero_smul, sub_zero, one_smul, zero_add]
          · rw [if_neg hle]
            have hs1 : floerStep (y 1) = 1 := floerStep_one_of_one_le (by linarith [abs_of_pos (lt_of_not_ge hle), not_lt.1 hlt])
            rw [hs1, one_mul, sub_self, zero_smul, add_zero]
    exact src_ae_rep_of_ae2 d₁.glued.src hgl hae
  have hsplit_Q2 : ∀ w₂ : m₂.W, D.splitW (Q₂_raw w₂) = (u₁_op w₂, u₂_op w₂) := by
    intro w₂
    obtain ⟨ξ₂, hξ₂⟩ := m₂.src.isRealization.exists_rep w₂
    obtain ⟨hs1, hs2⟩ := D.splitW_rep (Q₂_raw w₂) _ (hQ2_rep w₂ ξ₂ hξ₂)
    refine Prod.ext (src_eq_of_ae' m₁.src hs1 (hu₁_rep w₂ ξ₂ hξ₂) ?_)
      (src_eq_of_ae' m₂.src hs2 (hu₂_rep w₂ ξ₂ hξ₂) ?_)
    · refine Filter.Eventually.of_forall fun z => ?_
      dsimp only
      have hz1 : (z + L • planeDir 1) 1 = z 1 + L := by simp [planeDir]
      have hc1 : z + L • planeDir 1 + (-L) • planeDir 1 = z := by
        rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
      have hc2 : z + L • planeDir 1 + L • planeDir 1 = z + (2 * L) • planeDir 1 := by
        rw [add_assoc, ← add_smul]; congr 2; ring
      have hχ_eq : χ₂ (z 1 + 2 * L) = floerStep (z 1 + L) * (1 - floerStep ((z + L • planeDir 1) 1 - L / 2)) := by
        rw [hz1]; unfold χ₂; congr 2 <;> ring
      rw [hχ_eq]
      exact split_cancel_cross2 _ _ _ _ _ _ _ _ _ _ _
        (fun hlt => by rw [floerStep_zero_of_le_neg_one (by rw [hz1] at hlt; linarith [(abs_lt.1 hlt).2, G.hM_all_ge]), sub_zero])
        (fun hlt hle => floerStep_zero_of_le_neg_one (by rw [hz1] at hlt hle; linarith [abs_of_nonpos hle, not_lt.1 hlt]))
        (congrArg _ hc2) (congrArg _ hc1) (congrArg ξ₂ hc2)
    · refine Filter.Eventually.of_forall fun z' => ?_
      dsimp only
      have hz1 : (z' + (-L) • planeDir 1) 1 = z' 1 - L := by simp [planeDir]; ring
      have hc : z' + (-L) • planeDir 1 + L • planeDir 1 = z' := by
        rw [add_assoc, ← add_smul, neg_add_cancel, zero_smul, add_zero]
      exact split_cancel_self2 _ _ _ _ _ _ _ _
        (fun hlt hle => by
          rw [floerStep_one_of_one_le (by rw [hz1] at hlt hle; linarith [abs_of_pos (lt_of_not_ge hle), not_lt.1 hlt]), sub_self])
        (congrArg ξ₂ hc)
  refine ⟨Q₂_raw, m2_to_xt2_s, xt1_to_m1_s, fun w₂ => ?_, hQ2_rep, hm2_to_xt2_s, hxt1_to_m1_s⟩
  rw [hsplit_Q2 w₂]
  have h1 : ‖u₁_op w₂‖ ≤ C_u1 * ‖w₂‖ := hu₁_norm w₂
  have h2 : ‖u₂_op w₂‖ ≤ C_u2 * ‖w₂‖ :=
    (u₂_op.le_opNorm w₂).trans (mul_le_mul_of_nonneg_right hu₂_n (norm_nonneg w₂))
  exact max_le
    (h1.trans (mul_le_mul_of_nonneg_right (le_trans (le_max_left C_u1 C_u2) (by linarith)) (norm_nonneg w₂)))
    (h2.trans (mul_le_mul_of_nonneg_right (le_trans (le_max_right C_u1 C_u2) (by linarith)) (norm_nonneg w₂)))


end Patch2

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal

end
