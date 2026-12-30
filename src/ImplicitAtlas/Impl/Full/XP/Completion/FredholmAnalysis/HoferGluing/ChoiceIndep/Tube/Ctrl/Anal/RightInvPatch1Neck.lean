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

section Patch1

variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}

theorem patch1_neck_bounds
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ)
    (hm : m₁.stage.path.matches m₂.stage.path)
    (A₁ A₂ : FloerTube q)
    (S_q : ConstOrbitSetup m₁ A₁) (G : FixedGluingConstants m₁ m₂ A₁ S_q)
    (P : TubeDeformThreshold m₁ m₂ A₁ A₂)
    (Q₁ : EndTailThreshold m₁ A₁) (Q₂ : PosEndTailThreshold m₂ A₁)
    (B : PatchCutBounds k) (R_stab : ℝ) (hR_stab0 : 0 ≤ R_stab)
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
    (Q₁_raw : m₁.W →L[ℝ] qf.F₀.d₁.glued.W)
    (hQ1_rep : ∀ (w₁ : m₁.W) (ξ₁ : PlaneCoord → T.E), m₁.src.rel w₁ ξ₁ →
      qf.F₀.d₁.glued.src.rel (Q₁_raw w₁) (fun y =>
        if |y 1| < 3 / 2 then
          S_q.g.toTrivialization.srcTransport ⟨(neckDeformStage P L hL_nd 0).includeData, (G.hV_iso _ (hUq_def 0)).choose⟩ y
            ((S_q.g.toTrivialization.srcTransport ⟨(tail1Stage Q₁ (L / 2 - 4)
              (max_le ((le_max_left _ _).trans ((le_max_left _ _).trans hL_tail))
                (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)]))).includeData,
              (G.hV_iso _ hUq_t1).choose⟩ (y + (-L) • planeDir 1)).symm (ξ₁ (y + (-L) • planeDir 1)))
        else if 0 ≤ y 1 then ξ₁ (y + (-L) • planeDir 1)
        else floerStep (y 1 + L / 2) •
          S_q.g.toTrivialization.srcTransport ⟨(tail2Stage m₁ Q₂ (L / 2 - 4)
            (max_le ((le_max_right _ _).trans ((le_max_left _ _).trans hL_tail))
              (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)]))).includeData,
            (G.hV_iso _ hUq_t2).choose⟩ (y + L • planeDir 1)
            ((S_q.g.toTrivialization.srcTransport ⟨(tail1Stage Q₁ (L / 2 - 4)
              (max_le ((le_max_left _ _).trans ((le_max_left _ _).trans hL_tail))
                (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)]))).includeData,
              (G.hV_iso _ hUq_t1).choose⟩ (y + (-L) • planeDir 1)).symm (ξ₁ (y + (-L) • planeDir 1)))))
    (m1_to_xt1_s : m₁.W →L[ℝ] S_q.g.toTrivialization.Ws ⟨(tail1Stage Q₁ (L / 2 - 4)
      (max_le ((le_max_left _ _).trans ((le_max_left _ _).trans hL_tail))
        (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)]))).includeData,
      (G.hV_iso _ hUq_t1).choose⟩)
    (hm1_to_xt1_s : ∀ (u : m₁.W) (ξ : PlaneCoord → T.E), m₁.src.rel u ξ →
      (S_q.g.toTrivialization.srcModel _).rel (m1_to_xt1_s u)
        (fun y => (1 - stepCutoff (-(L / 2 - 3 / 2)) (-(L / 2 - 7 / 4)) ((y + (0 : ℝ) • planeDir 1) 1)) • ξ (y + (0 : ℝ) • planeDir 1)))
    (mul_n17_2 : m₂.Y →L[ℝ] m₂.Y)
    (hmul_n17_2_rep : ∀ (u : m₂.Y) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)), m₂.tgt.rel u η →
      m₂.tgt.rel (mul_n17_2 u) (fun z' => neckCut17 (z' 1 - L) • η z'))
    (e₁ : qf.F₀.d₁.glued.Y) (w₁ : m₁.W) (ξ₁ : PlaneCoord → T.E) (hξ₁ : m₁.src.rel w₁ ξ₁)
    (η_m1 : PlaneCoord → (PlaneCoord →L[ℝ] T.E)) (hη_m1 : m₁.tgt.rel (m₁.op w₁) η_m1)
    (η_L1 : PlaneCoord → (PlaneCoord →L[ℝ] T.E)) (hη_L1_supp : ∀ z : PlaneCoord, R_stab ≤ |z 1| → η_L1 z = 0)
    (η_y1 : PlaneCoord → (PlaneCoord →L[ℝ] T.E))
    (hm1_y1 : ∀ᵐ z : PlaneCoord, η_L1 z + η_m1 z = η_y1 z)
    (η_Q1 : PlaneCoord → (PlaneCoord →L[ℝ] T.E)) (hη_Q1 : qf.F₀.d₁.glued.tgt.rel (qf.F₀.d₁.glued.op (Q₁_raw w₁)) η_Q1)
    (η_e1 : PlaneCoord → (PlaneCoord →L[ℝ] T.E)) (he1_rep : qf.F₀.d₁.glued.tgt.rel e₁ η_e1)
    (he1_pos : ∀ᵐ y ∂volume.restrict {y : PlaneCoord | y 1 ∈ Set.Ioi (1 : ℝ)}, η_e1 y = 0)
    (hη_e1_neck : ∀ y : PlaneCoord, |y 1| < 3 / 2 → η_L1 (y + (-L) • planeDir 1) = 0 →
      η_m1 (y + (-L) • planeDir 1) = η_y1 (y + (-L) • planeDir 1) →
      ((S_q.g.toTrivialization.tgtTransport ⟨(neckDeformStage P L hL_nd 0).includeData, (G.hV_iso _ (hUq_def 0)).choose⟩ y).symm).toContinuousLinearMap.comp (η_e1 y) =
        ((S_q.g.toTrivialization.tgtTransport ⟨(neckDeformStage P L hL_nd 0).includeData, (G.hV_iso _ (hUq_def 0)).choose⟩ y).symm).toContinuousLinearMap.comp (η_Q1 y) -
        ((S_q.g.toTrivialization.tgtTransport ⟨(tail1Stage Q₁ (L / 2 - 4)
          (max_le ((le_max_left _ _).trans ((le_max_left _ _).trans hL_tail))
            (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)]))).includeData,
          (G.hV_iso _ hUq_t1).choose⟩ (y + (-L) • planeDir 1)).symm).toContinuousLinearMap.comp (η_m1 (y + (-L) • planeDir 1))) :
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
    let M_sn17 : ℝ := (2 ^ k : ℝ) * (max B.M_step B.M_n17) ^ 2
    let C_vn : ℝ := G.C_iso * G.C_eq * axisMultConst k B.M_nb2
    let C_zne : ℝ := (G.C_a₀ * axisMultConst (k - 1) B.M_nb2 * G.C_a₀ * Real.exp (δ * G.a₀) + 1) * C_vn
    let C_c1 : ℝ := G.C_eq * G.C_iso * axisMultConst (k - 1) M_sn17 * C_zne
    let C_2A : ℝ := G.C_eq * G.C_iso * axisMultConst (k - 1) M_sn17 * G.C_eq * Real.exp (6 * δ) *
      axisMultConst (k - 1) B.M_nb2 * C_zne
    ‖(D.splitY e₁).1‖ ≤ C_c1 * ε_op * ‖w₁‖ ∧ ‖mul_n17_2 (D.splitY e₁).2‖ ≤ C_2A * ε_op * ‖w₁‖ := by
  have hδ : 0 < δ := m₁.stage.small.2.1
  let M_sn17 : ℝ := (2 ^ k : ℝ) * (max B.M_step B.M_n17) ^ 2
  have hMsn17_nn : 0 ≤ M_sn17 := by dsimp [M_sn17]; positivity
  have hMstep_nn : 0 ≤ B.M_step := by linarith only [B.hM_step]
  have hMnb2_nn : 0 ≤ B.M_nb2 := by linarith only [B.hM_nb2]
  have hMn17_nn : 0 ≤ B.M_n17 := by linarith only [B.hM_n17]
  let C_vn : ℝ := G.C_iso * G.C_eq * axisMultConst k B.M_nb2
  let C_zne : ℝ := (G.C_a₀ * axisMultConst (k - 1) B.M_nb2 * G.C_a₀ * Real.exp (δ * G.a₀) + 1) * C_vn
  let C_c1 : ℝ := G.C_eq * G.C_iso * axisMultConst (k - 1) M_sn17 * C_zne
  let C_2A : ℝ := G.C_eq * G.C_iso * axisMultConst (k - 1) M_sn17 * G.C_eq * Real.exp (6 * δ) *
    axisMultConst (k - 1) B.M_nb2 * C_zne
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
  have hQ1_rep : ∀ (w₁ : m₁.W) (ξ₁ : PlaneCoord → T.E), m₁.src.rel w₁ ξ₁ →
      d₁.glued.src.rel (Q₁_raw w₁) (fun y =>
        if |y 1| < 3 / 2 then
          S_q.g.toTrivialization.srcTransport xq0 y
            ((S_q.g.toTrivialization.srcTransport xt1 (y + (-L) • planeDir 1)).symm (ξ₁ (y + (-L) • planeDir 1)))
        else if 0 ≤ y 1 then ξ₁ (y + (-L) • planeDir 1)
        else floerStep (y 1 + L / 2) • S_q.g.toTrivialization.srcTransport xt2 (y + L • planeDir 1)
          ((S_q.g.toTrivialization.srcTransport xt1 (y + (-L) • planeDir 1)).symm (ξ₁ (y + (-L) • planeDir 1)))) := hQ1_rep
  have hη_e1_neck : ∀ y : PlaneCoord, |y 1| < 3 / 2 → η_L1 (y + (-L) • planeDir 1) = 0 →
      η_m1 (y + (-L) • planeDir 1) = η_y1 (y + (-L) • planeDir 1) →
      ((S_q.g.toTrivialization.tgtTransport xq0 y).symm).toContinuousLinearMap.comp (η_e1 y) =
        ((S_q.g.toTrivialization.tgtTransport xq0 y).symm).toContinuousLinearMap.comp (η_Q1 y) -
        ((S_q.g.toTrivialization.tgtTransport xt1 (y + (-L) • planeDir 1)).symm).toContinuousLinearMap.comp (η_m1 (y + (-L) • planeDir 1)) := hη_e1_neck
  have hpre := qf.F₀.preglue₁
  -- Map/path agreements on collar and far tails (down to `L / 2 - 3`)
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
  -- Pointwise identity of `T₁_src/tgt` on `1 ≤ y 1 < 3/2` and `T₂_src/tgt` on `-3/2 < y 1 ≤ -1`
  have hcol := mk_gluedCollarProps m₁ m₂ hm A₁ A₂ S_q G P Q₁ Q₂ L hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf
  have hL_20 : 20 ≤ L := hcol.hL_20
  have hMall_ge : 4 ≤ G.M_all := G.hM_all_ge
  have htr_src_t1_inv : ∀ y : PlaneCoord, 1 ≤ y 1 → |y 1| < 3 / 2 → ∀ u : T.E,
      S_q.g.toTrivialization.srcTransport xq0 y
        ((S_q.g.toTrivialization.srcTransport xt1 (y + (-L) • planeDir 1)).symm u) = u := fun y hy1 hy3 u => by
    have h0 : S_q.g.toTrivialization.srcTransport xt1 (y + (-L) • planeDir 1)
        ((S_q.g.toTrivialization.srcTransport xq0 y).symm u) = u := hcol.hT1_src_id y hy1 hy3 u
    conv_lhs => rw [← h0]
    rw [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.apply_symm_apply]
  have htr_src_t2_pt : ∀ y : PlaneCoord, y 1 ≤ -1 → |y 1| < 3 / 2 → ∀ u : T.E,
      S_q.g.toTrivialization.srcTransport xt2 (y + L • planeDir 1) u =
      S_q.g.toTrivialization.srcTransport xq0 y u := fun y hy1 hy3 u => by
    have h0 : S_q.g.toTrivialization.srcTransport xt2 (y + L • planeDir 1)
        ((S_q.g.toTrivialization.srcTransport xq0 y).symm (S_q.g.toTrivialization.srcTransport xq0 y u)) =
        S_q.g.toTrivialization.srcTransport xq0 y u :=
      hcol.hT2_src_id y hy1 hy3 (S_q.g.toTrivialization.srcTransport xq0 y u)
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using h0
  have htr_tgt_t1_inv : ∀ y : PlaneCoord, 1 ≤ y 1 → |y 1| < 3 / 2 → ∀ u : T.E,
      S_q.g.toTrivialization.tgtTransport xq0 y
        ((S_q.g.toTrivialization.tgtTransport xt1 (y + (-L) • planeDir 1)).symm u) = u := fun y hy1 hy3 u => by
    have h0 : S_q.g.toTrivialization.tgtTransport xt1 (y + (-L) • planeDir 1)
        ((S_q.g.toTrivialization.tgtTransport xq0 y).symm u) = u := hcol.hT1_tgt_id y hy1 hy3 u
    conv_lhs => rw [← h0]
    rw [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.apply_symm_apply]
  have htr_tgt_t2_id : ∀ y : PlaneCoord, y 1 ≤ -1 → |y 1| < 3 / 2 → ∀ u : T.E,
      S_q.g.toTrivialization.tgtTransport xt2 (y + L • planeDir 1)
        ((S_q.g.toTrivialization.tgtTransport xq0 y).symm u) = u := fun y hy1 hy3 u =>
    hcol.hT2_tgt_id y hy1 hy3 u
  -- Region 3 (`|y 1| < 3 / 2`): build `z_neck_err : S_q.g.Y` with `‖z_neck_err‖ ≤ C_zne * ε_op * ‖w₁‖`!
  obtain ⟨mul_nb1, hmul_nb1_n, hmul_nb1_rep⟩ := exists_axis_mul_src m₁.src hMnb2_nn
    (show ContDiff ℝ ∞ (fun s => neckBump2 (s + L)) from neckBump2_contDiff.comp (contDiff_id.add contDiff_const))
    (R := L + 3) (cPos := 0) (cNeg := 0)
    (fun s hs => neckBump2_eq_zero (by rw [abs_of_nonneg (by linarith)]; linarith))
    (fun s hs => neckBump2_eq_zero (by rw [abs_of_nonpos (by linarith)]; linarith))
    (B.h_nb2 L)
  obtain ⟨mul_nb_y, hmul_nb_y_n, hmul_nb_y_rep⟩ := exists_axis_mul_tgt S_q.g.toTrivialization.tgtRef hMnb2_nn
    neckBump2_contDiff (R := 3) (cPos := 0) (cNeg := 0)
    (fun s hs => neckBump2_eq_zero (by rw [abs_of_nonneg (by linarith)]; linarith))
    (fun s hs => neckBump2_eq_zero (by rw [abs_of_nonpos (by linarith)]; linarith))
    (fun j hj s => by
      have h := B.h_nb2 0 j (hj.trans (Nat.sub_le _ _)) s
      simpa only [add_zero] using h)
  let v_neck : S_q.g.W := (S_q.g.toTrivialization.srcIso xt1).symm (m1_to_xt1_s (mul_nb1 w₁))
  have hv_neck_m1 : (S_q.g.toTrivialization.srcModel xt1).rel (m1_to_xt1_s (mul_nb1 w₁))
      (fun z => neckBump2 (z 1 + L) • ξ₁ z) := by
    have h1 := hm1_to_xt1_s _ _ (hmul_nb1_rep w₁ ξ₁ hξ₁)
    have hae : ∀ᵐ z : PlaneCoord,
        (1 - stepCutoff (-(L / 2 - 3 / 2)) (-(L / 2 - 7 / 4)) ((z + (0 : ℝ) • planeDir 1) 1)) •
          (neckBump2 ((z + (0 : ℝ) • planeDir 1) 1 + L) • ξ₁ (z + (0 : ℝ) • planeDir 1)) =
        neckBump2 (z 1 + L) • ξ₁ z := Filter.Eventually.of_forall fun z => by
      simp only [zero_smul, add_zero]
      by_cases hz : |z 1 + L| < 2
      · rw [stepCutoff_eq_zero (by linarith) (by linarith [(abs_lt.1 hz).2]), sub_zero, one_smul]
      · simp [neckBump2_eq_zero (not_lt.1 hz)]
    exact (S_q.g.toTrivialization.srcModel xt1).ae_rep _ _ _ h1 hae
      ((alongSet_congr ((S_q.g.toTrivialization.srcModel xt1).isRealization.rep_mem _ _ h1) (hae.mono fun _ h => h.symm)).1)
  have hv_neck_rep : S_q.g.toTrivialization.srcRef.rel v_neck
      (fun z => (S_q.g.toTrivialization.srcTransport xt1 z).symm (neckBump2 (z 1 + L) • ξ₁ z)) :=
    srcIso_symm_rep S_q xt1.2 _ _ hv_neck_m1
  have hv_neck_norm : ‖v_neck‖ ≤ C_vn * ‖w₁‖ := by
    have h1 : ‖v_neck‖ ≤ G.C_iso * ‖m1_to_xt1_s (mul_nb1 w₁)‖ := by
      have h := ((G.hV_iso _ hUq_t1).choose_spec.1 v_neck).2
      rwa [ContinuousLinearEquiv.apply_symm_apply] at h
    have h2 : ‖m1_to_xt1_s (mul_nb1 w₁)‖ ≤ G.C_eq * ‖mul_nb1 w₁‖ :=
      (norm_eq_m1_ws_neg_tail G xt1.2 (M_supp := L / 2 - 2) (by linarith)
        (fun z hz => hu_xt1 z hz) (mul_nb1 w₁) _ _ (hmul_nb1_rep w₁ ξ₁ hξ₁) hv_neck_m1
        (fun z hz => by rw [neckBump2_eq_zero (by rw [abs_of_nonneg (by linarith : 0 ≤ z 1 + L)]; linarith), zero_smul])).1
    have h3 : ‖mul_nb1 w₁‖ ≤ axisMultConst k B.M_nb2 * ‖w₁‖ :=
      (mul_nb1.le_opNorm w₁).trans (mul_le_mul_of_nonneg_right hmul_nb1_n (norm_nonneg w₁))
    have hCeq_nn : 0 ≤ G.C_eq := by linarith only [G.hC_eq_pos]
    calc ‖v_neck‖ ≤ G.C_iso * (G.C_eq * (axisMultConst k B.M_nb2 * ‖w₁‖)) :=
          h1.trans (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 hCeq_nn)) G.hC_iso_pos.le)
      _ = C_vn * ‖w₁‖ := by dsimp [C_vn]; ring
  let z_neck_err : S_q.g.Y :=
    sqShiftTgt S_q L (mul_nb_y ((S_q.g.toTrivialization.pull S_q.D xq0 -
        S_q.g.toTrivialization.pull S_q.D xsq) (sqShiftSrc S_q (-L) v_neck))) +
    (S_q.g.toTrivialization.pull S_q.D xsq - S_q.g.toTrivialization.pull S_q.D xt1) v_neck
  have hzne_norm : ‖z_neck_err‖ ≤ C_zne * ε_op * ‖w₁‖ := by
    let Δ₁ := S_q.g.toTrivialization.pull S_q.D xq0 - S_q.g.toTrivialization.pull S_q.D xsq
    let Δ₂ := S_q.g.toTrivialization.pull S_q.D xsq - S_q.g.toTrivialization.pull S_q.D xt1
    obtain ⟨η_Δ₁, hη_Δ₁⟩ := S_q.g.toTrivialization.tgtRef.isRealization.exists_rep (Δ₁ (sqShiftSrc S_q (-L) v_neck))
    have hsh_y : ‖sqShiftTgt S_q L (mul_nb_y (Δ₁ (sqShiftSrc S_q (-L) v_neck)))‖ ≤
        G.C_a₀ * Real.exp (δ * L) * ‖mul_nb_y (Δ₁ (sqShiftSrc S_q (-L) v_neck))‖ :=
      sqShiftTgt_origin_to_neg_le G (by linarith) _ _ (hmul_nb_y_rep _ _ hη_Δ₁)
        (fun y hy => by rw [neckBump2_eq_zero hy, zero_smul])
    have hsh_w : ‖sqShiftSrc S_q (-L) v_neck‖ ≤
        G.C_a₀ * Real.exp (δ * G.a₀) * Real.exp (-δ * L) * ‖v_neck‖ :=
      sqShiftSrc_neg_to_origin_le G (by linarith) _ _ hv_neck_rep
        (fun z hz => by rw [neckBump2_eq_zero (by rw [abs_of_nonneg (by linarith : 0 ≤ z 1 + L)]; linarith), zero_smul, ContinuousLinearEquiv.map_zero])
    have hcancel : Real.exp (δ * L) * Real.exp (-δ * L) = 1 := by rw [← Real.exp_add]; simp
    have hΔ₁_le : ‖Δ₁‖ ≤ ε_op := by
      dsimp [Δ₁, ε_op]; linarith [norm_nonneg (S_q.g.toTrivialization.pull S_q.D xt1 - S_q.g.toTrivialization.pull S_q.D xsq),
        norm_nonneg (S_q.g.toTrivialization.pull S_q.D xt2 - S_q.g.toTrivialization.pull S_q.D xsq)]
    have hΔ₂_le : ‖Δ₂‖ ≤ ε_op := by
      have hneg : ‖Δ₂‖ = ‖S_q.g.toTrivialization.pull S_q.D xt1 - S_q.g.toTrivialization.pull S_q.D xsq‖ := by
        rw [← norm_neg]; congr 1; ext v; simp [Δ₂]
      rw [hneg]; dsimp [ε_op]
      linarith [norm_nonneg (S_q.g.toTrivialization.pull S_q.D xq0 - S_q.g.toTrivialization.pull S_q.D xsq),
        norm_nonneg (S_q.g.toTrivialization.pull S_q.D xt2 - S_q.g.toTrivialization.pull S_q.D xsq)]
    have hCa0_nn : 0 ≤ G.C_a₀ := by linarith only [G.hC_a₀_pos]
    have hmul_y_nn : 0 ≤ axisMultConst (k - 1) B.M_nb2 := axisMultConst_nonneg (k - 1) hMnb2_nn
    have ht1 : ‖sqShiftTgt S_q L (mul_nb_y (Δ₁ (sqShiftSrc S_q (-L) v_neck)))‖ ≤
        G.C_a₀ * axisMultConst (k - 1) B.M_nb2 * G.C_a₀ * Real.exp (δ * G.a₀) * ε_op * ‖v_neck‖ := by
      have hm := (mul_nb_y.le_opNorm (Δ₁ (sqShiftSrc S_q (-L) v_neck))).trans
        (mul_le_mul_of_nonneg_right hmul_nb_y_n (norm_nonneg _))
      have hd := (Δ₁.le_opNorm (sqShiftSrc S_q (-L) v_neck)).trans
        (mul_le_mul_of_nonneg_right hΔ₁_le (norm_nonneg _))
      calc ‖sqShiftTgt S_q L (mul_nb_y (Δ₁ (sqShiftSrc S_q (-L) v_neck)))‖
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
    calc ‖z_neck_err‖ ≤ ‖sqShiftTgt S_q L (mul_nb_y (Δ₁ (sqShiftSrc S_q (-L) v_neck)))‖ + ‖Δ₂ v_neck‖ :=
          norm_add_le _ _
      _ ≤ (G.C_a₀ * axisMultConst (k - 1) B.M_nb2 * G.C_a₀ * Real.exp (δ * G.a₀) + 1) * ε_op * ‖v_neck‖ := by
          linarith
      _ ≤ (G.C_a₀ * axisMultConst (k - 1) B.M_nb2 * G.C_a₀ * Real.exp (δ * G.a₀) + 1) * ε_op * (C_vn * ‖w₁‖) :=
          mul_le_mul_of_nonneg_left hv_neck_norm (by positivity)
      _ = C_zne * ε_op * ‖w₁‖ := by dsimp [C_zne]; ring
  -- Verify representative identity on `|y 1| < 3 / 2`: `T₁t y (η_e1 y) = (tgtIso xt1 z_neck_err)_rep (y - L)`!
  obtain ⟨η_zne, hη_zne⟩ := S_q.g.toTrivialization.tgtRef.isRealization.exists_rep z_neck_err
  have hzne_neck_ae : ∀ᵐ y ∂volume.restrict {y : PlaneCoord | y 1 ∈ Set.Ioo (-(3 / 2) : ℝ) (3 / 2)},
      ((S_q.g.toTrivialization.tgtTransport xq0 y).symm).toContinuousLinearMap.comp (η_e1 y) =
      η_zne (y + (-L) • planeDir 1) := by
    -- Compute `pull D xq0 (sqShiftSrc (-L) v_neck)` vs `η_Q1` on `|y 1| < 3/2`
    obtain ⟨η_pxq0, hη_pxq0⟩ := S_q.g.toTrivialization.tgtRef.isRealization.exists_rep
      (S_q.g.toTrivialization.pull S_q.D xq0 (sqShiftSrc S_q (-L) v_neck))
    obtain ⟨η_psq0, hη_psq0⟩ := S_q.g.toTrivialization.tgtRef.isRealization.exists_rep
      (S_q.g.toTrivialization.pull S_q.D xsq (sqShiftSrc S_q (-L) v_neck))
    obtain ⟨η_pxt1, hη_pxt1⟩ := S_q.g.toTrivialization.tgtRef.isRealization.exists_rep
      (S_q.g.toTrivialization.pull S_q.D xt1 v_neck)
    -- `pull D xsq v_neck = sqShiftTgt L (pull D xsq (sqShiftSrc (-L) v_neck))` by `pull_sq_comm_shift`!
    have hcomm_sq : S_q.g.toTrivialization.pull S_q.D xsq v_neck =
        sqShiftTgt S_q L (S_q.g.toTrivialization.pull S_q.D xsq (sqShiftSrc S_q (-L) v_neck)) := by
      have h1 := pull_sq_comm_shift S_q (-L) v_neck
      have h2 := congrArg (sqShiftTgt S_q L) h1
      have h3 := congrArg (fun F => F (S_q.g.toTrivialization.pull S_q.D xsq v_neck)) (sqShiftTgt_comp S_q L (-L))
      simp only [ContinuousLinearMap.comp_apply, add_neg_cancel] at h3
      have hid : sqShiftTgt S_q 0 = ContinuousLinearMap.id ℝ S_q.g.Y := by
        ext u; obtain ⟨η, hη⟩ := S_q.g.toTrivialization.tgtRef.isRealization.exists_rep u
        exact tgt_eq_of_ae' S_q.g.toTrivialization.tgtRef (sqShiftTgt_rep S_q 0 u η hη) hη
          (Filter.Eventually.of_forall fun y => by simp)
      rw [hid, ContinuousLinearMap.id_apply] at h3
      exact h3.symm.trans h2.symm
    have hrel_zne_sum : S_q.g.toTrivialization.tgtRef.rel z_neck_err
        (fun z => neckBump2 ((z + L • planeDir 1) 1) • (η_pxq0 (z + L • planeDir 1) - η_psq0 (z + L • planeDir 1)) +
          (η_psq0 (z + L • planeDir 1) - η_pxt1 z)) := by
      have hsub1 := S_q.g.toTrivialization.tgtRef.isRealization.rel_add _ _ _ _ hη_pxq0
        (S_q.g.toTrivialization.tgtRef.isRealization.rel_smul (-1) _ _ hη_psq0)
      have hsub1' : S_q.g.toTrivialization.tgtRef.rel
          ((S_q.g.toTrivialization.pull S_q.D xq0 - S_q.g.toTrivialization.pull S_q.D xsq) (sqShiftSrc S_q (-L) v_neck))
          (fun y => η_pxq0 y - η_psq0 y) := by
        simpa only [neg_one_smul, ← sub_eq_add_neg] using hsub1
      have hmul1 := hmul_nb_y_rep _ _ hsub1'
      have hsh1 := sqShiftTgt_rep S_q L _ _ hmul1
      have hsh_psq := sqShiftTgt_rep S_q L _ _ hη_psq0
      rw [← hcomm_sq] at hsh_psq
      have hsub2 := S_q.g.toTrivialization.tgtRef.isRealization.rel_add _ _ _ _ hsh_psq
        (S_q.g.toTrivialization.tgtRef.isRealization.rel_smul (-1) _ _ hη_pxt1)
      have hsub2' : S_q.g.toTrivialization.tgtRef.rel
          ((S_q.g.toTrivialization.pull S_q.D xsq - S_q.g.toTrivialization.pull S_q.D xt1) v_neck)
          (fun z => η_psq0 (z + L • planeDir 1) - η_pxt1 z) := by
        simpa only [neg_one_smul, ← sub_eq_add_neg] using hsub2
      exact S_q.g.toTrivialization.tgtRef.isRealization.rel_add _ _ _ _ hsh1 hsub2'
    have hzne_ae_z : ∀ᵐ z : PlaneCoord, η_zne z =
        neckBump2 ((z + L • planeDir 1) 1) • (η_pxq0 (z + L • planeDir 1) - η_psq0 (z + L • planeDir 1)) +
        (η_psq0 (z + L • planeDir 1) - η_pxt1 z) := by
      have hsub := S_q.g.toTrivialization.tgtRef.isRealization.rel_add _ _ _ _ hη_zne
        (S_q.g.toTrivialization.tgtRef.isRealization.rel_smul (-1) _ _ hrel_zne_sum)
      have hn := S_q.g.toTrivialization.tgtRef.isRealization.norm_rep _ _ hsub
      rw [neg_one_smul, add_neg_cancel, norm_zero] at hn
      have h0 := targetSpace_ae_zero_of_nrm_zero S_q.g.toTrivialization.tgtRef.choice
        (S_q.g.toTrivialization.tgtRef.isRealization.rep_mem _ _ hsub) hn.symm
      filter_upwards [h0] with z hz
      simp only [Pi.add_apply, Pi.smul_apply, neg_one_smul] at hz
      exact eq_of_sub_eq_zero (by rwa [sub_eq_add_neg])
    -- Locality 1: on `|y 1| < 3/2`, `η_Q1 y = (tgtTransport xq0 y) ∘ η_pxq0 y`
    have hloc_xq0 : ∀ᵐ y ∂volume.restrict {y : PlaneCoord | y 1 ∈ Set.Ioo (-(3 / 2) : ℝ) (3 / 2)},
        η_Q1 y = (S_q.g.toTrivialization.tgtTransport xq0 y).toContinuousLinearMap.comp (η_pxq0 y) := by
      have hDxq : S_q.D xq0 (S_q.g.toTrivialization.srcIso xq0 (sqShiftSrc S_q (-L) v_neck)) =
          S_q.g.toTrivialization.tgtIso xq0 (S_q.g.toTrivialization.pull S_q.D xq0 (sqShiftSrc S_q (-L) v_neck)) :=
        ((S_q.g.toTrivialization.tgtIso xq0).apply_symm_apply _).symm
      have htgt_xq0 := S_q.g.toTrivialization.tgt_rep xq0 _ _ hη_pxq0
      rw [← hDxq] at htgt_xq0
      exact floerStageDeriv_local_eq (S_q.hD xq0) d₁.glued.models (Set.Ioo (-(3 / 2) : ℝ) (3 / 2)) isOpen_Ioo
        (fun s hs => (hHJ_xq0 s (abs_lt.2 hs)).1)
        (fun s hs => (hHJ_xq0 s (abs_lt.2 hs)).2)
        (fun y hy => (hu_xq0 y (abs_lt.2 hy)).symm)
        (S_q.g.toTrivialization.src_rep xq0 _ _ (sqShiftSrc_rep S_q (-L) _ _ hv_neck_rep))
        htgt_xq0 (hQ1_rep w₁ ξ₁ hξ₁) hη_Q1 (by
          filter_upwards [ae_restrict_mem (isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet]
            with y hy
          have hlt : |y 1| < 3 / 2 := abs_lt.2 hy
          have hnb1 : neckBump2 ((y + (-L) • planeDir 1) 1 + L) = 1 := by
            have : (y + (-L) • planeDir 1) 1 + L = y 1 := by simp [planeDir]
            rw [this]; exact neckBump2_eq_one hlt.le
          simp only [if_pos hlt, floerTransportSection, hnb1, one_smul])
    -- Locality 2: on `|z 1 + L| < 3/2`, `η_m1 z = (tgtTransport xt1 z) ∘ η_pxt1 z`
    have hloc_xt1 : ∀ᵐ z ∂volume.restrict {z : PlaneCoord | z 1 ∈ Set.Ioo (-L - 3 / 2) (-L + 3 / 2)},
        η_m1 z = (S_q.g.toTrivialization.tgtTransport xt1 z).toContinuousLinearMap.comp (η_pxt1 z) := by
      have hDxt1 : S_q.D xt1 (S_q.g.toTrivialization.srcIso xt1 v_neck) =
          S_q.g.toTrivialization.tgtIso xt1 (S_q.g.toTrivialization.pull S_q.D xt1 v_neck) :=
        ((S_q.g.toTrivialization.tgtIso xt1).apply_symm_apply _).symm
      have htgt_xt1 := S_q.g.toTrivialization.tgt_rep xt1 _ _ hη_pxt1
      rw [← hDxt1] at htgt_xt1
      have hsrc_xt1 : (S_q.g.toTrivialization.srcModel xt1).rel (S_q.g.toTrivialization.srcIso xt1 v_neck)
          (fun z => neckBump2 (z 1 + L) • ξ₁ z) := by
        dsimp only [v_neck]; rw [ContinuousLinearEquiv.apply_symm_apply]; exact hv_neck_m1
      exact floerStageDeriv_local_eq (S_q.hD xt1) m₁.models (Set.Ioo (-L - 3 / 2) (-L + 3 / 2)) isOpen_Ioo
        (fun s hs => (hHJ_xt1 s (by linarith [hs.2])).1)
        (fun s hs => (hHJ_xt1 s (by linarith [hs.2])).2)
        (fun z hz => (hu_xt1 z (by linarith [hz.2])).symm)
        hsrc_xt1 htgt_xt1 hξ₁ hη_m1 (by
          filter_upwards [ae_restrict_mem (isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet]
            with z hz
          have hnb1 : neckBump2 (z 1 + L) = 1 := neckBump2_eq_one (abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩)
          rw [hnb1, one_smul])
    have hloc_xt1_sh : ∀ᵐ y ∂volume.restrict {y : PlaneCoord | y 1 ∈ Set.Ioo (-(3 / 2) : ℝ) (3 / 2)},
        η_m1 (y + (-L) • planeDir 1) =
          (S_q.g.toTrivialization.tgtTransport xt1 (y + (-L) • planeDir 1)).toContinuousLinearMap.comp
            (η_pxt1 (y + (-L) • planeDir 1)) := by
      rw [ae_restrict_axis_iff1 isOpen_Ioo] at hloc_xt1 ⊢
      have hmp := (measurePreserving_add_right volume ((-L) • planeDir 1)).quasiMeasurePreserving.ae hloc_xt1
      filter_upwards [hmp] with y hy hyS
      have h1 : (y + (-L) • planeDir 1) 1 = y 1 - L := by simp [planeDir]; ring
      exact hy ⟨by rw [h1]; linarith [hyS.1], by rw [h1]; linarith [hyS.2]⟩
    have hzne_sh := (measurePreserving_add_right volume ((-L) • planeDir 1)).quasiMeasurePreserving.ae hzne_ae_z
    have hm1_sh := (measurePreserving_add_right volume ((-L) • planeDir 1)).quasiMeasurePreserving.ae hm1_y1
    filter_upwards [hloc_xq0, hloc_xt1_sh, ae_restrict_of_ae hzne_sh, ae_restrict_of_ae hm1_sh,
      ae_restrict_mem (isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet]
      with y hyQ hym1 hyz hys hyS
    have hlt : |y 1| < 3 / 2 := abs_lt.2 hyS
    have hc : y + (-L) • planeDir 1 + L • planeDir 1 = y := by
      rw [add_assoc, ← add_smul, neg_add_cancel, zero_smul, add_zero]
    rw [hc] at hyz
    have hnb1 : neckBump2 (y 1) = 1 := neckBump2_eq_one hlt.le
    rw [hnb1, one_smul] at hyz
    have hL1_0 : η_L1 (y + (-L) • planeDir 1) = 0 := by
      refine hη_L1_supp _ ?_
      have h1 : (y + (-L) • planeDir 1) 1 = y 1 - L := by simp [planeDir]; ring
      rw [h1, abs_of_nonpos (by linarith [hyS.2])]; linarith [hyS.2]
    rw [hL1_0, zero_add] at hys
    rw [hη_e1_neck y hlt hL1_0 hys, hyQ, hym1, hyz]
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
    abel
  -- NOW BOUND COMPONENT 1: `‖(D.splitY e₁).1‖ ≤ C_c1 * ε_op * ‖w₁‖`!
  have hcomp1 : ‖(D.splitY e₁).1‖ ≤ C_c1 * ε_op * ‖w₁‖ := by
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
      (fun s hs => by dsimp only [φ₁]; rw [floerStep_zero_of_le_neg_one (by linarith : s + L ≤ -1), zero_mul]) hφ₁_bd
    let z₁_err : S_q.g.Y := mul_φ₁ z_neck_err
    let yt1_err := S_q.g.toTrivialization.tgtIso xt1 z₁_err
    have hyt1_rep : (S_q.g.toTrivialization.tgtModel xt1).rel yt1_err
        (fun z => (S_q.g.toTrivialization.tgtTransport xt1 z).toContinuousLinearMap.comp (φ₁ (z 1) • η_zne z)) :=
      S_q.g.toTrivialization.tgt_rep xt1 z₁_err _ (hmul_φ₁_rep z_neck_err η_zne hη_zne)
    -- Show `(D.splitY e₁).1` and `yt1_err` have the SAME representative a.e.!
    obtain ⟨hsy1, _⟩ := D.splitY_rep e₁ η_e1 he1_rep
    have hrep_eq_ae : ∀ᵐ z : PlaneCoord,
        floerStep (z 1 + L) • (if |(z + L • planeDir 1) 1| < 3 / 2 then
          ((S_q.g.toTrivialization.tgtTransport xt1 (z + L • planeDir 1 + (-L) • planeDir 1)).toContinuousLinearMap.comp
            ((S_q.g.toTrivialization.tgtTransport xq0 (z + L • planeDir 1)).symm).toContinuousLinearMap).comp
            (η_e1 (z + L • planeDir 1))
        else η_e1 (z + L • planeDir 1)) =
        (S_q.g.toTrivialization.tgtTransport xt1 z).toContinuousLinearMap.comp (φ₁ (z 1) • η_zne z) := by
      have he1_pos_z : ∀ᵐ z ∂volume.restrict {z : PlaneCoord | z 1 ∈ Set.Ioi (-L + 1)},
          η_e1 (z + L • planeDir 1) = 0 := by
        rw [ae_restrict_axis_iff1 isOpen_Ioi] at he1_pos ⊢
        have hmp := (measurePreserving_add_right volume (L • planeDir 1)).quasiMeasurePreserving.ae he1_pos
        filter_upwards [hmp] with z hz hzS
        exact hz (show 1 < (z + L • planeDir 1) 1 by
          have : (z + L • planeDir 1) 1 = z 1 + L := by simp [planeDir]
          rw [this]; linarith [show -L + 1 < z 1 from hzS])
      have hzne_z : ∀ᵐ z ∂volume.restrict {z : PlaneCoord | z 1 ∈ Set.Ioo (-L - 3 / 2) (-L + 3 / 2)},
          ((S_q.g.toTrivialization.tgtTransport xq0 (z + L • planeDir 1)).symm).toContinuousLinearMap.comp
            (η_e1 (z + L • planeDir 1)) = η_zne z := by
        rw [ae_restrict_axis_iff1 isOpen_Ioo] at hzne_neck_ae ⊢
        have hmp := (measurePreserving_add_right volume (L • planeDir 1)).quasiMeasurePreserving.ae hzne_neck_ae
        filter_upwards [hmp] with z hz hzS
        have hc : z + L • planeDir 1 + (-L) • planeDir 1 = z := by
          rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
        have h1 : (z + L • planeDir 1) 1 = z 1 + L := by simp [planeDir]
        have hres := hz ⟨by rw [h1]; linarith [hzS.1], by rw [h1]; linarith [hzS.2]⟩
        rwa [hc] at hres
      refine ae_of_open_cover_axis4 (S₁ := Set.Iio (-L - 1)) (S₂ := Set.Ioo (-L - 3 / 2) (-L + 17 / 16))
        (S₃ := Set.Ioo (-L + 1) (-L + 3 / 2)) (S₄ := Set.Ioi (-L + 9 / 8))
        isOpen_Iio isOpen_Ioo isOpen_Ioo isOpen_Ioi
        (fun s => by
          by_cases h1 : s < -L - 1; · exact Or.inl h1
          by_cases h2 : s < -L + 17 / 16; · exact Or.inr (Or.inl ⟨by linarith, h2⟩)
          by_cases h3 : s < -L + 3 / 2; · exact Or.inr (Or.inr (Or.inl ⟨by linarith, h3⟩))
          exact Or.inr (Or.inr (Or.inr (show -L + 9 / 8 < s by linarith))))
        (by
          filter_upwards [ae_restrict_mem (isOpen_Iio.preimage (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet]
            with z hz
          have hs0 : floerStep (z 1 + L) = 0 := floerStep_zero_of_le_neg_one (by linarith [show z 1 < -L - 1 from hz])
          rw [hs0, zero_smul]; dsimp only [φ₁]; rw [hs0, zero_mul, zero_smul, ContinuousLinearMap.comp_zero])
        (by
          have hsub : {z : PlaneCoord | z 1 ∈ Set.Ioo (-L - 3 / 2) (-L + 17 / 16)} ⊆
              {z : PlaneCoord | z 1 ∈ Set.Ioo (-L - 3 / 2) (-L + 3 / 2)} :=
            fun z hz => ⟨hz.1, by linarith [hz.2]⟩
          filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hzne_z,
            ae_restrict_mem (isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet]
            with z hz hzS
          have h1 : (z + L • planeDir 1) 1 = z 1 + L := by simp [planeDir]
          have hc : z + L • planeDir 1 + (-L) • planeDir 1 = z := by
            rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
          have hlt : |(z + L • planeDir 1) 1| < 3 / 2 := by rw [h1, abs_lt]; exact ⟨by linarith [hzS.1], by linarith [hzS.2]⟩
          have hT1 : S_q.g.toTrivialization.tgtTransport xt1 (z + L • planeDir 1 + (-L) • planeDir 1) =
              S_q.g.toTrivialization.tgtTransport xt1 z := congrArg _ hc
          rw [if_pos hlt, hT1]
          by_cases hle : z 1 + L ≤ -1
          · have hs0 : floerStep (z 1 + L) = 0 := floerStep_zero_of_le_neg_one hle
            rw [hs0, zero_smul]; dsimp only [φ₁]; rw [hs0, zero_mul, zero_smul, ContinuousLinearMap.comp_zero]
          · have h17 : neckCut17 (z 1 + L) = 1 := neckCut17_eq_one (abs_le.2 ⟨by linarith, by linarith [hzS.2]⟩)
            ext v
            have hv := congrArg (fun L => L v) hz
            simp only [φ₁, h17, mul_one, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
              _root_.map_smul] at hv ⊢
            rw [← hv])
        (by
          have hsub1 : {z : PlaneCoord | z 1 ∈ Set.Ioo (-L + 1) (-L + 3 / 2)} ⊆
              {z : PlaneCoord | z 1 ∈ Set.Ioi (-L + 1)} := fun z hz => hz.1
          have hsub2 : {z : PlaneCoord | z 1 ∈ Set.Ioo (-L + 1) (-L + 3 / 2)} ⊆
              {z : PlaneCoord | z 1 ∈ Set.Ioo (-L - 3 / 2) (-L + 3 / 2)} :=
            fun z hz => ⟨by linarith [hz.1], hz.2⟩
          filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub1 he1_pos_z,
            ae_restrict_of_ae_restrict_of_subset hsub2 hzne_z]
            with z h0 hz
          have hzne0 : η_zne z = 0 := by rw [← hz, h0, ContinuousLinearMap.comp_zero]
          rw [h0, ContinuousLinearMap.comp_zero, ite_self, smul_zero, hzne0, smul_zero, ContinuousLinearMap.comp_zero])
        (by
          have hsub3 : {z : PlaneCoord | z 1 ∈ Set.Ioi (-L + 9 / 8)} ⊆
              {z : PlaneCoord | z 1 ∈ Set.Ioi (-L + 1)} :=
            fun z hz => show -L + 1 < z 1 by linarith [show -L + 9 / 8 < z 1 from hz]
          filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub3 he1_pos_z,
            ae_restrict_mem (isOpen_Ioi.preimage (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet]
            with z h0 hz
          have h17 : neckCut17 (z 1 + L) = 0 := neckCut17_eq_zero (by rw [abs_of_nonneg (by linarith [show -L + 9 / 8 < z 1 from hz])]; linarith [show -L + 9 / 8 < z 1 from hz])
          rw [h0, ContinuousLinearMap.comp_zero, ite_self, smul_zero]; dsimp only [φ₁]; rw [h17, mul_zero, zero_smul, ContinuousLinearMap.comp_zero])
    have hm1_rel_eq : m₁.tgt.rel (D.splitY e₁).1
        (fun z => (S_q.g.toTrivialization.tgtTransport xt1 z).toContinuousLinearMap.comp (φ₁ (z 1) • η_zne z)) :=
      m₁.tgt.ae_rep _ _ _ hsy1 hrep_eq_ae (by
        obtain ⟨hp, ha, hc⟩ := (mem_targetCarrier_iff (x := m₁.stage.includeData.1)).1
          (m₁.tgt.isRealization.rep_mem _ _ hsy1)
        refine (mem_targetCarrier_iff (x := m₁.stage.includeData.1)).2 ⟨?_, ?_, fun d => ?_⟩
        · have hmp := (measurePreserving_add_right volume (planeDir 0)).quasiMeasurePreserving.ae hrep_eq_ae
          filter_upwards [hp, hrep_eq_ae, hmp] with z hzp h1 h2; rw [← h2, hzp, h1]
        · filter_upwards [ha, hrep_eq_ae] with z hza h1 v; rw [← h1]; exact hza v
        · exact (alongSet_congr (hc d) (hrep_eq_ae.mono fun z hz => congrArg (fun L => L (planeDir d)) hz.symm)).1)
    have hn1 : ‖(D.splitY e₁).1‖ ≤ G.C_eq * ‖yt1_err‖ :=
      (norm_eq_m1_ys_neg_tail G xt1.2 (M_supp := L / 2 - 2) (by linarith)
        (fun z hz => hu_xt1 z hz) (D.splitY e₁).1 yt1_err _ hm1_rel_eq hyt1_rep (fun z hz => by
          dsimp only [φ₁]; rw [neckCut17_eq_zero (by rw [abs_of_nonneg (by linarith : 0 ≤ z 1 + L)]; linarith), mul_zero, zero_smul, ContinuousLinearMap.comp_zero])).2
    have hn2 : ‖yt1_err‖ ≤ G.C_iso * ‖z₁_err‖ := ((G.hV_iso _ hUq_t1).choose_spec.2 z₁_err).1
    have hn3 : ‖z₁_err‖ ≤ axisMultConst (k - 1) M_sn17 * ‖z_neck_err‖ :=
      (mul_φ₁.le_opNorm z_neck_err).trans (mul_le_mul_of_nonneg_right hmul_φ₁_n (norm_nonneg z_neck_err))
    have hCeq_nn : 0 ≤ G.C_eq := by linarith only [G.hC_eq_pos]
    calc ‖(D.splitY e₁).1‖
        ≤ G.C_eq * (G.C_iso * (axisMultConst (k - 1) M_sn17 * (C_zne * ε_op * ‖w₁‖))) :=
          hn1.trans (mul_le_mul_of_nonneg_left (hn2.trans (mul_le_mul_of_nonneg_left
            (hn3.trans (mul_le_mul_of_nonneg_left hzne_norm (axisMultConst_nonneg (k - 1) hMsn17_nn)))
            G.hC_iso_pos.le)) hCeq_nn)
      _ = C_c1 * ε_op * ‖w₁‖ := by dsimp [C_c1]; ring
  -- NOW BOUND COMPONENT 2: `‖(D.splitY e₁).2‖ ≤ (C_2A + C_2B1) * ε_op * ‖w₁‖ + C_cut1 * e^{-δ L} * ‖w₁‖`!
  -- Partition `(D.splitY e₁).2 = mul_n17_2 ((D.splitY e₁).2) + mul_ext17_2 ((D.splitY e₁).2)`!
  obtain ⟨_, hsy2⟩ := D.splitY_rep e₁ η_e1 he1_rep
  have hpiece2A : ‖mul_n17_2 (D.splitY e₁).2‖ ≤ C_2A * ε_op * ‖w₁‖ := by
    obtain ⟨mul_nb_z, hmul_nb_z_n, hmul_nb_z_rep⟩ := exists_axis_mul_tgt S_q.g.toTrivialization.tgtRef hMnb2_nn
      (show ContDiff ℝ ∞ (fun s => neckBump2 (s + L)) from neckBump2_contDiff.comp (contDiff_id.add contDiff_const))
      (R := L + 3) (cPos := 0) (cNeg := 0)
      (fun s hs => neckBump2_eq_zero (by rw [abs_of_nonneg (by linarith)]; linarith))
      (fun s hs => neckBump2_eq_zero (by rw [abs_of_nonpos (by linarith)]; linarith))
      (fun j hj s => B.h_nb2 L j (hj.trans (Nat.sub_le _ _)) s)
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
      (fun s hs => by dsimp only [φ₂]; rw [neckCut17_eq_zero (by rw [abs_of_nonneg (by linarith : 0 ≤ s - L)]; linarith), mul_zero])
      (fun s hs => by dsimp only [φ₂]; rw [neckCut17_eq_zero (by rw [abs_of_nonpos (by linarith : s - L ≤ 0)]; linarith), mul_zero]) hφ₂_bd
    let z₂_err : S_q.g.Y := mul_φ₂ (sqShiftTgt S_q (-2 * L) (mul_nb_z z_neck_err))
    let yt2_err := S_q.g.toTrivialization.tgtIso xt2 z₂_err
    have hyt2_rep := S_q.g.toTrivialization.tgt_rep xt2 z₂_err _
      (hmul_φ₂_rep _ _ (sqShiftTgt_rep S_q (-2 * L) _ _ (hmul_nb_z_rep z_neck_err η_zne hη_zne)))
    have h2A_rel := hmul_n17_2_rep _ _ hsy2
    have hzne_z' : ∀ᵐ z' ∂volume.restrict {z' : PlaneCoord | z' 1 ∈ Set.Ioo (L - 3 / 2) (L + 3 / 2)},
        ((S_q.g.toTrivialization.tgtTransport xq0 (z' + (-L) • planeDir 1)).symm).toContinuousLinearMap.comp
          (η_e1 (z' + (-L) • planeDir 1)) = η_zne (z' + (-2 * L) • planeDir 1) := by
      rw [ae_restrict_axis_iff1 isOpen_Ioo] at hzne_neck_ae ⊢
      have hmp := (measurePreserving_add_right volume ((-L) • planeDir 1)).quasiMeasurePreserving.ae hzne_neck_ae
      filter_upwards [hmp] with z' hz' hzS
      have hc : z' + (-L) • planeDir 1 + (-L) • planeDir 1 = z' + (-2 * L) • planeDir 1 := by
        rw [add_assoc, ← add_smul]; congr 2; ring
      have h1 : (z' + (-L) • planeDir 1) 1 = z' 1 - L := by simp [planeDir]; ring
      have hres := hz' ⟨by rw [h1]; linarith [hzS.1], by rw [h1]; linarith [hzS.2]⟩
      rwa [hc] at hres
    have hae_2A : ∀ᵐ z' : PlaneCoord,
        neckCut17 (z' 1 - L) • ((1 - floerStep (z' 1 - L)) •
          (if |(z' + (-L) • planeDir 1) 1| < 3 / 2 then
            ((S_q.g.toTrivialization.tgtTransport xt2 (z' + (-L) • planeDir 1 + L • planeDir 1)).toContinuousLinearMap.comp
              ((S_q.g.toTrivialization.tgtTransport xq0 (z' + (-L) • planeDir 1)).symm).toContinuousLinearMap).comp
              (η_e1 (z' + (-L) • planeDir 1))
          else η_e1 (z' + (-L) • planeDir 1))) =
        (S_q.g.toTrivialization.tgtTransport xt2 z').toContinuousLinearMap.comp
          (φ₂ (z' 1) • (neckBump2 ((z' + (-2 * L) • planeDir 1) 1 + L) • η_zne (z' + (-2 * L) • planeDir 1))) := by
      refine ae_of_open_cover_axis4 (S₁ := Set.Iio (L - 9 / 8)) (S₂ := Set.Ioo (L - 3 / 2) (L + 3 / 2))
        (S₃ := Set.Ioi (L + 9 / 8)) (S₄ := Set.Ioi (L + 9 / 8))
        isOpen_Iio isOpen_Ioo isOpen_Ioi isOpen_Ioi
        (fun s => by
          by_cases h1 : s < L - 9 / 8; · exact Or.inl h1
          by_cases h2 : s < L + 3 / 2; · exact Or.inr (Or.inl ⟨by linarith, h2⟩)
          exact Or.inr (Or.inr (Or.inl (show L + 9 / 8 < s by linarith))))
        (by
          filter_upwards [ae_restrict_mem (isOpen_Iio.preimage (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet]
            with z' hz'
          have h17 : neckCut17 (z' 1 - L) = 0 := neckCut17_eq_zero (by rw [abs_of_neg (by linarith [show z' 1 < L - 9 / 8 from hz'])]; linarith [show z' 1 < L - 9 / 8 from hz'])
          rw [h17, zero_smul]; dsimp only [φ₂]; rw [h17, mul_zero, zero_smul, ContinuousLinearMap.comp_zero])
        (by
          filter_upwards [hzne_z',
            ae_restrict_mem (isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet]
            with z' hz' hzS
          have h1 : (z' + (-L) • planeDir 1) 1 = z' 1 - L := by simp [planeDir]; ring
          have hc : z' + (-L) • planeDir 1 + L • planeDir 1 = z' := by
            rw [add_assoc, ← add_smul, neg_add_cancel, zero_smul, add_zero]
          have hlt : |(z' + (-L) • planeDir 1) 1| < 3 / 2 := by rw [h1, abs_lt]; exact ⟨by linarith [hzS.1], by linarith [hzS.2]⟩
          have hnb1 : neckBump2 ((z' + (-2 * L) • planeDir 1) 1 + L) = 1 := by
            have : (z' + (-2 * L) • planeDir 1) 1 + L = z' 1 - L := by simp [planeDir]; ring
            rw [this]; exact neckBump2_eq_one (abs_le.2 ⟨by linarith [hzS.1], by linarith [hzS.2]⟩)
          have hT2 : S_q.g.toTrivialization.tgtTransport xt2 (z' + (-L) • planeDir 1 + L • planeDir 1) =
              S_q.g.toTrivialization.tgtTransport xt2 z' := congrArg _ hc
          rw [if_pos hlt, hT2, hnb1, one_smul]
          ext v
          have hv := congrArg (fun L => L v) hz'
          simp only [φ₂, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, _root_.map_smul,
            smul_smul] at hv ⊢
          rw [← hv, mul_comm])
        (by
          filter_upwards [ae_restrict_mem (isOpen_Ioi.preimage (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet]
            with z' hz'
          have h17 : neckCut17 (z' 1 - L) = 0 := neckCut17_eq_zero (by rw [abs_of_nonneg (by linarith [show L + 9 / 8 < z' 1 from hz'])]; linarith [show L + 9 / 8 < z' 1 from hz'])
          rw [h17, zero_smul]; dsimp only [φ₂]; rw [h17, mul_zero, zero_smul, ContinuousLinearMap.comp_zero])
        (by
          filter_upwards [ae_restrict_mem (isOpen_Ioi.preimage (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet]
            with z' hz'
          have h17 : neckCut17 (z' 1 - L) = 0 := neckCut17_eq_zero (by rw [abs_of_nonneg (by linarith [show L + 9 / 8 < z' 1 from hz'])]; linarith [show L + 9 / 8 < z' 1 from hz'])
          rw [h17, zero_smul]; dsimp only [φ₂]; rw [h17, mul_zero, zero_smul, ContinuousLinearMap.comp_zero])
    have hm2_rel_2A := m₂.tgt.ae_rep _ _ _ h2A_rel hae_2A (by
      obtain ⟨hp, ha, hc⟩ := (mem_targetCarrier_iff (x := m₂.stage.includeData.1)).1
        (m₂.tgt.isRealization.rep_mem _ _ h2A_rel)
      refine (mem_targetCarrier_iff (x := m₂.stage.includeData.1)).2 ⟨?_, ?_, fun d => ?_⟩
      · have hmp := (measurePreserving_add_right volume (planeDir 0)).quasiMeasurePreserving.ae hae_2A
        filter_upwards [hp, hae_2A, hmp] with z' hzp h1 h2; rw [← h2, hzp, h1]
      · filter_upwards [ha, hae_2A] with z' hza h1 v; rw [← h1]; exact hza v
      · exact (alongSet_congr (hc d) (hae_2A.mono fun z' hz' => congrArg (fun L => L (planeDir d)) hz'.symm)).1)
    have hn1 : ‖mul_n17_2 (D.splitY e₁).2‖ ≤ G.C_eq * ‖yt2_err‖ :=
      (norm_eq_m2_ys_pos_tail G xt2.2 (M_supp := L / 2 - 2) (by linarith)
        (fun z' hz' => hu_xt2 z' hz') _ yt2_err _ hm2_rel_2A hyt2_rep (fun z' hz' => by
          dsimp only [φ₂]; rw [neckCut17_eq_zero (by rw [abs_of_nonpos (by linarith : z' 1 - L ≤ 0)]; linarith), mul_zero, zero_smul, ContinuousLinearMap.comp_zero])).2
    have hn2 : ‖yt2_err‖ ≤ G.C_iso * ‖z₂_err‖ := ((G.hV_iso _ hUq_t2).choose_spec.2 z₂_err).1
    have hn3 : ‖z₂_err‖ ≤ axisMultConst (k - 1) M_sn17 * ‖sqShiftTgt S_q (-2 * L) (mul_nb_z z_neck_err)‖ :=
      (mul_φ₂.le_opNorm _).trans (mul_le_mul_of_nonneg_right hmul_φ₂_n (norm_nonneg _))
    have hn4 : ‖sqShiftTgt S_q (-2 * L) (mul_nb_z z_neck_err)‖ ≤
        G.C_eq * Real.exp (2 * δ * ((L + 3) - L)) * ‖mul_nb_z z_neck_err‖ :=
      sqShiftTgt_neg_to_pos_le G (B_supp := L + 2) (B := L + 3) (by linarith) (by linarith) (by linarith)
        _ _ (hmul_nb_z_rep z_neck_err η_zne hη_zne)
        (fun z hz => by rw [neckBump2_eq_zero (by rw [abs_of_nonpos (by linarith : z 1 + L ≤ 0)]; linarith), zero_smul])
        (fun z hz => by rw [neckBump2_eq_zero (by rw [abs_of_nonneg (by linarith : 0 ≤ z 1 + L)]; linarith), zero_smul])
    have hn5 : ‖mul_nb_z z_neck_err‖ ≤ axisMultConst (k - 1) B.M_nb2 * ‖z_neck_err‖ :=
      (mul_nb_z.le_opNorm _).trans (mul_le_mul_of_nonneg_right hmul_nb_z_n (norm_nonneg _))
    have hexp : Real.exp (2 * δ * (L + 3 - L)) = Real.exp (6 * δ) := by congr 1; ring
    rw [hexp] at hn4
    have hCeq_nn : 0 ≤ G.C_eq := by linarith only [G.hC_eq_pos]
    calc ‖mul_n17_2 (D.splitY e₁).2‖
        ≤ G.C_eq * (G.C_iso * (axisMultConst (k - 1) M_sn17 *
            (G.C_eq * Real.exp (6 * δ) * (axisMultConst (k - 1) B.M_nb2 * (C_zne * ε_op * ‖w₁‖))))) :=
          hn1.trans (mul_le_mul_of_nonneg_left (hn2.trans (mul_le_mul_of_nonneg_left
            (hn3.trans (mul_le_mul_of_nonneg_left (hn4.trans (mul_le_mul_of_nonneg_left
              (hn5.trans (mul_le_mul_of_nonneg_left hzne_norm (axisMultConst_nonneg (k - 1) hMnb2_nn)))
              (by positivity))) (axisMultConst_nonneg (k - 1) hMsn17_nn))) G.hC_iso_pos.le)) hCeq_nn)
      _ = C_2A * ε_op * ‖w₁‖ := by dsimp [C_2A]; ring
  exact ⟨hcomp1, hpiece2A⟩

end Patch1

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal

end
