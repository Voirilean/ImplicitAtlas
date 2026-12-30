import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal.RightInvPatch1Neck
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal.RightInvPatch1Op
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal.RightInvPatch1Tail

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

/-- Half-1 patched approximate right inverse `Q₁_raw : m₁.W →L[ℝ] d₁.glued.W` with uniform
`W_L`-norm bound and uniform defect bound. -/
theorem exists_patch1_right_inv
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ)
    (hm : m₁.stage.path.matches m₂.stage.path)
    (A₁ A₂ : FloerTube q) (C₁ : FloerCompactStabilization m₁) (C₂ : FloerCompactStabilization m₂)
    (I : AuxInnerProduct (C₁.n + C₂.n))
    (S_q : ConstOrbitSetup m₁ A₁) (G : FixedGluingConstants m₁ m₂ A₁ S_q)
    (P : TubeDeformThreshold m₁ m₂ A₁ A₂)
    (Q₁ : EndTailThreshold m₁ A₁) (Q₂ : PosEndTailThreshold m₂ A₁)
    (B : PatchCutBounds k) (R_stab : ℝ) (hR_stab0 : 0 ≤ R_stab)
    (hC₁_rad : ∀ c₁ : Aux C₁.n, ∃ η₁, m₁.tgt.rel (C₁.L c₁) η₁ ∧ ∀ z : PlaneCoord, R_stab ≤ |z 1| → η₁ z = 0) :
    ∃ (C_Q1 C_err1 C_cut1 : ℝ), 0 < C_Q1 ∧ 0 < C_err1 ∧ 0 < C_cut1 ∧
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
        ∃ Q₁_raw : m₁.W →L[ℝ] qf.F₀.d₁.glued.W,
          (∀ w₁ : m₁.W, ‖D.splitW (Q₁_raw w₁)‖ ≤ C_Q1 * ‖w₁‖) ∧
          (∀ (S₁ : FloerStabilization qf.F₀.d₁) (hM₁ : S₁.Matches C₁ C₂ I)
            (y₁ : m₁.Y) (η_y1 : PlaneCoord → (PlaneCoord →L[ℝ] T.E)),
            m₁.tgt.rel y₁ η_y1 → (∀ z : PlaneCoord, z 1 ≤ -L - 1 → η_y1 z = 0) →
            ∀ (a₁ : Aux C₁.n) (w₁ : m₁.W), C₁.L a₁ + m₁.op w₁ = y₁ →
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
            ‖D.splitY (qf.F₀.d₁.glued.op (Q₁_raw w₁) +
                S₁.L₃ (matchAuxJoin S₁ hM₁ (a₁, 0)) - D.glueY (y₁, 0))‖ ≤
              (C_err1 * ε_op + C_cut1 * Real.exp (-δ * L)) * ‖w₁‖) := by
  have hδ : 0 < δ := m₁.stage.small.2.1
  obtain ⟨M_wb, hMwb_nn, hwb_bd⟩ := exists_winBumpPos_deriv_bound k
  let M_chi : ℝ := (2 ^ k : ℝ) * B.M_step ^ 2
  let M_bump : ℝ := (2 ^ k : ℝ) * B.M_unit ^ 2
  let M_sn17 : ℝ := (2 ^ k : ℝ) * (max B.M_step B.M_n17) ^ 2
  have hMchi_nn : 0 ≤ M_chi := by dsimp [M_chi]; positivity
  have hMbump_nn : 0 ≤ M_bump := by dsimp [M_bump]; positivity
  have hMsn17_nn : 0 ≤ M_sn17 := by dsimp [M_sn17]; positivity
  have hMstep_nn : 0 ≤ B.M_step := by linarith only [B.hM_step]
  have hMnb2_nn : 0 ≤ B.M_nb2 := by linarith only [B.hM_nb2]
  have hMn17_nn : 0 ≤ B.M_n17 := by linarith only [B.hM_n17]
  -- Fixed `L`-independent constants
  let C_u1 : ℝ := axisMultConst k B.M_step
  let C_u2 : ℝ := G.C_eq * G.C_iso * G.C_eq * Real.exp (4 * δ) * G.C_iso * G.C_eq * axisMultConst k M_chi
  let C_Q1 : ℝ := max C_u1 C_u2 + 1
  -- Neck-error constant: `‖z_neck_err‖ ≤ C_zne * ε_op * ‖w₁‖`
  let C_vn : ℝ := G.C_iso * G.C_eq * axisMultConst k B.M_nb2
  let C_zne : ℝ := (G.C_a₀ * axisMultConst (k - 1) B.M_nb2 * G.C_a₀ * Real.exp (δ * G.a₀) + 1) * C_vn
  -- Component 1 constant:
  let C_c1 : ℝ := G.C_eq * G.C_iso * axisMultConst (k - 1) M_sn17 * C_zne
  -- Component 2A constant (neck overlap `|z' - L| ≤ 9/8` via `sqShiftTgt (-2*L)` at `B = L + 3`):
  let C_2A : ℝ := G.C_eq * G.C_iso * axisMultConst (k - 1) M_sn17 * G.C_eq * Real.exp (6 * δ) *
    axisMultConst (k - 1) B.M_nb2 * C_zne
  -- Component 2B-1 constant (far tail operator difference via `sqShiftSrc/Tgt (-2*L)` at `B = L + 2`):
  let C_vt : ℝ := G.C_iso * G.C_eq * axisMultConst k M_bump
  let C_2B1 : ℝ := G.C_eq * G.C_iso * axisMultConst (k - 1) M_sn17 *
    (G.C_eq * Real.exp (4 * δ) + G.C_eq * Real.exp (4 * δ) * axisMultConst (k - 1) M_bump) * C_vt
  -- Component 2B-2 constant (cutoff derivative commutator, `B = L/2 + 3` → `e^{6 δ} * e^{-δ L}`):
  let C_win : ℝ := G.C_eq * G.C_iso * G.C_eq * Real.exp (6 * δ) * axisMultConst k M_wb * C_vt
  let C_comm : ℝ := ‖m₂.op‖ * (axisMultConst k B.M_step + axisMultConst (k - 1) B.M_step)
  let C_cut1 : ℝ := axisMultConst (k - 1) B.M_n17 * C_comm * C_win + 1
  let C_err1 : ℝ := max C_c1 (C_2A + C_2B1) + 1
  have hCQ1_pos : 0 < C_Q1 := by
    have h1 : 0 ≤ C_u1 := axisMultConst_nonneg k hMstep_nn
    have h2 : 0 ≤ max C_u1 C_u2 := le_trans h1 (le_max_left _ _)
    dsimp [C_Q1]; linarith only [h2]
  have hCerr1_pos : 0 < C_err1 := by
    have h1 : 0 ≤ C_c1 := by
      have := G.hC_eq_pos; have := G.hC_iso_pos; have := G.hC_a₀_pos
      have := axisMultConst_nonneg k hMnb2_nn
      have := axisMultConst_nonneg (k - 1) hMnb2_nn
      have := axisMultConst_nonneg (k - 1) hMsn17_nn
      dsimp [C_c1, C_zne, C_vn]; positivity
    dsimp [C_err1]; linarith only [h1, le_max_left C_c1 (C_2A + C_2B1)]
  have hCcut1_pos : 0 < C_cut1 := by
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
    dsimp [C_cut1]; linarith only [hprod]
  refine ⟨C_Q1, C_err1, C_cut1, hCQ1_pos, hCerr1_pos, hCcut1_pos, ?_⟩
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
  have hu_d1_m1 : ∀ y : PlaneCoord, 1 < y 1 →
      m₁.stage.map.outward true (y + (-L) • planeDir 1) = d₁.glued.stage.map.outward true y := fun y hy => by
    change m₁.stage.map.u (((y + (-L) • planeDir 1) 0 : FloerTime), (y + (-L) • planeDir 1) 1) =
      d₁.glued.stage.map.u ((y 0 : FloerTime), y 1)
    have h0 : (y + (-L) • planeDir 1) 0 = y 0 := by simp [planeDir]
    have h1 : (y + (-L) • planeDir 1) 1 = y 1 - L := by simp [planeDir]; ring
    rw [h0, h1]; exact (hpre.2.2.2.2.2.1 (y 0 : FloerTime) (y 1) hy.le).symm
  have hHJ_d1_m1 : ∀ s : ℝ, 1 < s →
      d₁.glued.stage.path.H s = m₁.stage.path.H (s - L) ∧
      d₁.glued.stage.path.J s = m₁.stage.path.J (s - L) := fun s hs => hpre.2.2.2.1 s (by linarith only [hs])
  have hcol := mk_gluedCollarProps m₁ m₂ hm A₁ A₂ S_q G P Q₁ Q₂ L hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf
  have hL_20 : 20 ≤ L := hcol.hL_20
  have htr_src_t1_inv : ∀ y : PlaneCoord, 1 ≤ y 1 → |y 1| < 3 / 2 → ∀ u : T.E,
      S_q.g.toTrivialization.srcTransport xq0 y
        ((S_q.g.toTrivialization.srcTransport xt1 (y + (-L) • planeDir 1)).symm u) = u := fun y hy1 hy3 u => by
    have h0 : S_q.g.toTrivialization.srcTransport xt1 (y + (-L) • planeDir 1)
        ((S_q.g.toTrivialization.srcTransport xq0 y).symm u) = u := hcol.hT1_src_id y hy1 hy3 u
    conv_lhs => rw [← h0]
    rw [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.apply_symm_apply]
  have htr_tgt_t1_inv : ∀ y : PlaneCoord, 1 ≤ y 1 → |y 1| < 3 / 2 → ∀ u : T.E,
      S_q.g.toTrivialization.tgtTransport xq0 y
        ((S_q.g.toTrivialization.tgtTransport xt1 (y + (-L) • planeDir 1)).symm u) = u := fun y hy1 hy3 u => by
    have h0 : S_q.g.toTrivialization.tgtTransport xt1 (y + (-L) • planeDir 1)
        ((S_q.g.toTrivialization.tgtTransport xq0 y).symm u) = u := hcol.hT1_tgt_id y hy1 hy3 u
    conv_lhs => rw [← h0]
    rw [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.apply_symm_apply]
  obtain ⟨Q₁_raw, m1_to_xt1_s, xt2_to_m2_s, hQ1_norm, hQ1_rep_raw, hm1_to_xt1_s, hxt2_to_m2_s⟩ :=
    patch1_build_op m₁ m₂ hm A₁ A₂ S_q G P Q₁ Q₂ B L hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf D
  have hQ1_rep : ∀ (w₁ : m₁.W) (ξ₁ : PlaneCoord → T.E), m₁.src.rel w₁ ξ₁ →
      d₁.glued.src.rel (Q₁_raw w₁) (fun y =>
        if |y 1| < 3 / 2 then
          S_q.g.toTrivialization.srcTransport xq0 y
            ((S_q.g.toTrivialization.srcTransport xt1 (y + (-L) • planeDir 1)).symm (ξ₁ (y + (-L) • planeDir 1)))
        else if 0 ≤ y 1 then ξ₁ (y + (-L) • planeDir 1)
        else floerStep (y 1 + L / 2) • S_q.g.toTrivialization.srcTransport xt2 (y + L • planeDir 1)
          ((S_q.g.toTrivialization.srcTransport xt1 (y + (-L) • planeDir 1)).symm (ξ₁ (y + (-L) • planeDir 1)))) := hQ1_rep_raw
  refine ⟨Q₁_raw, hQ1_norm, ?_⟩
  -- Now prove the defect bound!
  intro S₁ hM₁ y₁ η_y1 hy1_rel hy1_van a₁ w₁ hsolve
  let ε_op : ℝ :=
    ‖S_q.g.toTrivialization.pull S_q.D xq0 - S_q.g.toTrivialization.pull S_q.D xsq‖ +
    ‖S_q.g.toTrivialization.pull S_q.D xt1 - S_q.g.toTrivialization.pull S_q.D xsq‖ +
    ‖S_q.g.toTrivialization.pull S_q.D xt2 - S_q.g.toTrivialization.pull S_q.D xsq‖
  have hε_nn : 0 ≤ ε_op := by dsimp [ε_op]; positivity
  obtain ⟨ξ₁, hξ₁⟩ := m₁.src.isRealization.exists_rep w₁
  obtain ⟨(η_m1 : PlaneCoord → (PlaneCoord →L[ℝ] T.E)), hη_m1⟩ := m₁.tgt.isRealization.exists_rep (m₁.op w₁)
  obtain ⟨(η_L1 : PlaneCoord → (PlaneCoord →L[ℝ] T.E)), hη_L1, hη_L1_supp⟩ := hC₁_rad a₁
  have hm1_y1 : ∀ᵐ z : PlaneCoord, η_L1 z + η_m1 z = η_y1 z := by
    have hsum := m₁.tgt.isRealization.rel_add _ _ _ _ hη_L1 hη_m1
    rw [hsolve] at hsum
    have hsub := m₁.tgt.isRealization.rel_add _ _ _ _ hsum (m₁.tgt.isRealization.rel_smul (-1) _ _ hy1_rel)
    have hn := m₁.tgt.isRealization.norm_rep _ _ hsub
    rw [neg_one_smul, add_neg_cancel, norm_zero] at hn
    have h0 := targetSpace_ae_zero_of_nrm_zero m₁.tgt.choice (m₁.tgt.isRealization.rep_mem _ _ hsub) hn.symm
    filter_upwards [h0] with z hz
    simp only [Pi.add_apply, Pi.smul_apply, neg_one_smul] at hz
    exact eq_of_sub_eq_zero (by rwa [sub_eq_add_neg])
  -- Representative of `S₁.L₃ (matchAuxJoin S₁ hM₁ (a₁, 0))`: equals `η_L1 (y - L)` everywhere!
  have hS1_L3_rep : d₁.glued.tgt.rel (S₁.L₃ (matchAuxJoin S₁ hM₁ (a₁, 0)))
      (fun y => η_L1 (y + (-L) • planeDir 1)) := by
    have hL1_eq : S₁.L₁ (castAuxCLM hM₁.1 a₁) = C₁.L a₁ := castAuxCLM_apply_L hM₁.1 hM₁.2.2.1 a₁
    have hL2_eq : S₁.L₂ (castAuxCLM hM₁.2.1 0) = 0 := by rw [map_zero, map_zero]
    have hrel0 : m₂.tgt.rel 0 0 := by
      obtain ⟨η0, hη0⟩ := m₂.tgt.isRealization.exists_rep 0
      simpa using m₂.tgt.isRealization.rel_smul (0 : ℝ) _ _ hη0
    obtain ⟨η_s, hη_s_rel, hη_s_ae⟩ := S₁.Λ_glued (castAuxCLM hM₁.1 a₁) (castAuxCLM hM₁.2.1 0) η_L1 0
      (hL1_eq.symm ▸ hη_L1) (hL2_eq.symm ▸ hrel0)
    have hsh : qf.F₀.d₁.shift = !₂[0, -L] := qf.F₀.preglue₁.1
    have hae : ∀ᵐ y : PlaneCoord, η_s y = η_L1 (y + (-L) • planeDir 1) := by
      filter_upwards [hη_s_ae] with y hy
      rw [hy, hsh]
      have hvec : y + !₂[0, -L] = y + (-L) • planeDir 1 := by
        ext j; fin_cases j <;> simp [planeDir]
      rw [hvec, Pi.zero_apply, smul_zero, add_zero]
      by_cases hy2 : 2 ≤ y 1
      · have hfc1 : floerCut (y 1) = 1 := by
          unfold floerCut; exact Real.smoothTransition.one_of_one_le (by linarith only [hy2])
        rw [hfc1, one_smul]
      · have hzero : η_L1 (y + (-L) • planeDir 1) = 0 := by
          refine hη_L1_supp _ ?_
          have h1 : (y + (-L) • planeDir 1) 1 = y 1 - L := by simp [planeDir]; ring
          rw [h1, abs_of_nonpos (by linarith only [hy2, hL_20])]
          linarith only [hy2, hL_stab, hL_20]
        rw [hzero, smul_zero]
    have hrel_d1 : d₁.glued.tgt.rel (S₁.L₃ (matchAuxJoin S₁ hM₁ (a₁, 0))) η_s := hη_s_rel
    have hmem : (fun y => η_L1 (y + (-L) • planeDir 1)) ∈
        (targetSpace (x := d₁.glued.stage.includeData.1) d₁.glued.tgt.choice).sub := by
      obtain ⟨hp, ha, hc⟩ := (mem_targetCarrier_iff (x := d₁.glued.stage.includeData.1)).1
        (d₁.glued.tgt.isRealization.rep_mem _ _ hrel_d1)
      refine (mem_targetCarrier_iff (x := d₁.glued.stage.includeData.1)).2 ⟨?_, ?_, fun d => ?_⟩
      · have hmp := (measurePreserving_add_right volume (planeDir 0)).quasiMeasurePreserving.ae hae
        filter_upwards [hp, hae, hmp] with y hyp h1 h2; rw [← h2, hyp, h1]
      · filter_upwards [ha, hae] with y hya h1 v; rw [← h1]; exact hya v
      · exact (alongSet_congr (hc d) (hae.mono fun y hy => congrArg (fun L => L (planeDir d)) hy.symm)).1
    exact d₁.glued.tgt.ae_rep _ _ _ hrel_d1 hae hmem
  -- Representative of `D.glueY (y₁, 0)`
  have hrel0_m2 : m₂.tgt.rel 0 0 := by
    obtain ⟨η0, hη0⟩ := m₂.tgt.isRealization.exists_rep 0
    simpa using m₂.tgt.isRealization.rel_smul (0 : ℝ) _ _ hη0
  have hglueY1_rep : d₁.glued.tgt.rel (D.glueY (y₁, 0)) (fun y =>
      (show PlaneCoord →L[ℝ] T.E from
        if |y 1| < 3 / 2 then
          ((S_q.g.toTrivialization.tgtTransport xq0 y).toContinuousLinearMap.comp
            ((S_q.g.toTrivialization.tgtTransport xt1 (y + (-L) • planeDir 1)).symm).toContinuousLinearMap).comp
            (η_y1 (y + (-L) • planeDir 1))
        else η_y1 (y + (-L) • planeDir 1)) +
      (show PlaneCoord →L[ℝ] T.E from
        if |y 1| < 3 / 2 then
          ((S_q.g.toTrivialization.tgtTransport xq0 y).toContinuousLinearMap.comp
            ((S_q.g.toTrivialization.tgtTransport xt2 (y + L • planeDir 1)).symm).toContinuousLinearMap).comp
            (0 : PlaneCoord →L[ℝ] T.E)
        else (0 : PlaneCoord →L[ℝ] T.E))) :=
    D.glueY_rep y₁ 0 η_y1 0 hy1_rel hrel0_m2 hy1_van (fun _ _ => rfl)
  -- Let `e₁ := d₁.glued.op (Q₁_raw w₁) + S₁.L₃ (a₁', 0) - D.glueY (y₁, 0)` with rep `η_e1`
  let e₁ : d₁.glued.Y := d₁.glued.op (Q₁_raw w₁) + S₁.L₃ (matchAuxJoin S₁ hM₁ (a₁, 0)) - D.glueY (y₁, 0)
  obtain ⟨(η_Q1 : PlaneCoord → (PlaneCoord →L[ℝ] T.E)), hη_Q1⟩ := d₁.glued.tgt.isRealization.exists_rep (d₁.glued.op (Q₁_raw w₁))
  let η_e1 : PlaneCoord → (PlaneCoord →L[ℝ] T.E) := fun y =>
    η_Q1 y + η_L1 (y + (-L) • planeDir 1) -
      (show PlaneCoord →L[ℝ] T.E from
        if |y 1| < 3 / 2 then
          ((S_q.g.toTrivialization.tgtTransport xq0 y).toContinuousLinearMap.comp
            ((S_q.g.toTrivialization.tgtTransport xt1 (y + (-L) • planeDir 1)).symm).toContinuousLinearMap).comp
            (η_y1 (y + (-L) • planeDir 1))
        else η_y1 (y + (-L) • planeDir 1))
  have he1_rep : d₁.glued.tgt.rel e₁ η_e1 := by
    have hadd := d₁.glued.tgt.isRealization.rel_add _ _ _ _ hη_Q1 hS1_L3_rep
    have hsub := d₁.glued.tgt.isRealization.rel_add _ _ _ _ hadd
      (d₁.glued.tgt.isRealization.rel_smul (-1) _ _ hglueY1_rep)
    have he1_eq : d₁.glued.op (Q₁_raw w₁) + S₁.L₃ (matchAuxJoin S₁ hM₁ (a₁, 0)) + (-1 : ℝ) • D.glueY (y₁, 0) = e₁ := by
      dsimp only [e₁]; rw [neg_one_smul, ← sub_eq_add_neg]
    rw [he1_eq] at hsub
    exact tgt_ae_rep_of_ae1 d₁.glued.tgt hsub (Filter.Eventually.of_forall fun y => by
      dsimp only [η_e1]
      simp only [Pi.add_apply, Pi.smul_apply, neg_one_smul, Pi.neg_apply, ← sub_eq_add_neg,
        ContinuousLinearMap.comp_zero, ite_self, add_zero])
  -- Region 1 (`y 1 > 1`): `η_e1 y = 0` a.e.
  have he1_pos : ∀ᵐ y ∂volume.restrict {y : PlaneCoord | y 1 ∈ Set.Ioi (1 : ℝ)}, η_e1 y = 0 := by
    have hloc := floerStageDeriv_shift_leibniz m₁.models d₁.glued.models (Set.Ioi (1 : ℝ)) isOpen_Ioi (-L)
      (fun s hs => by have := (hHJ_d1_m1 s hs).1; rwa [sub_eq_add_neg] at this)
      (fun s hs => by have := (hHJ_d1_m1 s hs).2; rwa [sub_eq_add_neg] at this)
      (fun y hy => (hu_d1_m1 y hy).symm)
      (a := fun _ => (1 : ℝ)) contDiff_const hξ₁ hη_m1 (hQ1_rep w₁ ξ₁ hξ₁) hη_Q1 (by
        filter_upwards [ae_restrict_mem (isOpen_Ioi.preimage (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet]
          with y hy
        have hy1 : 1 < y 1 := hy
        rw [one_smul]
        by_cases hlt : |y 1| < 3 / 2
        · rw [if_pos hlt]; exact htr_src_t1_inv y hy1.le hlt _
        · rw [if_neg hlt, if_pos (by linarith only [hy1])])
    have hm1_sh : ∀ᵐ y : PlaneCoord, η_L1 (y + (-L) • planeDir 1) + η_m1 (y + (-L) • planeDir 1) =
        η_y1 (y + (-L) • planeDir 1) :=
      (measurePreserving_add_right volume ((-L) • planeDir 1)).quasiMeasurePreserving.ae hm1_y1
    filter_upwards [hloc, ae_restrict_of_ae hm1_sh,
      ae_restrict_mem (isOpen_Ioi.preimage (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet]
      with y hyQ hys hy1
    simp only [deriv_const, zero_smul, add_zero, one_smul] at hyQ
    change η_Q1 y + η_L1 (y + (-L) • planeDir 1) - _ = 0
    by_cases hlt : |y 1| < 3 / 2
    · rw [if_pos hlt]
      have hcomp : ((S_q.g.toTrivialization.tgtTransport xq0 y).toContinuousLinearMap.comp
          ((S_q.g.toTrivialization.tgtTransport xt1 (y + (-L) • planeDir 1)).symm).toContinuousLinearMap).comp
          (η_y1 (y + (-L) • planeDir 1)) = η_y1 (y + (-L) • planeDir 1) := by
        ext v
        change S_q.g.toTrivialization.tgtTransport xq0 y
          ((S_q.g.toTrivialization.tgtTransport xt1 (y + (-L) • planeDir 1)).symm
            (η_y1 (y + (-L) • planeDir 1) v)) = η_y1 (y + (-L) • planeDir 1) v
        exact htr_tgt_t1_inv y (show 1 < y 1 from hy1).le hlt _
      rw [hcomp, hyQ, add_comm, hys, sub_self]
    · rw [if_neg hlt, hyQ, add_comm, hys, sub_self]
  -- Region 2 (`y 1 < -L / 2 - 1`): `η_e1 y = 0` a.e.
  have he1_farneg : ∀ᵐ y ∂volume.restrict {y : PlaneCoord | y 1 ∈ Set.Iio (-L / 2 - 1)}, η_e1 y = 0 := by
    have hrel0_src : d₁.glued.src.rel 0 0 := by
      obtain ⟨ζ0, hζ0⟩ := d₁.glued.src.isRealization.exists_rep 0
      simpa using d₁.glued.src.isRealization.rel_smul (0 : ℝ) _ _ hζ0
    have hrel0_tgt : d₁.glued.tgt.rel (d₁.glued.op 0) 0 := by
      rw [map_zero]; obtain ⟨η0, hη0⟩ := d₁.glued.tgt.isRealization.exists_rep 0
      simpa using d₁.glued.tgt.isRealization.rel_smul (0 : ℝ) _ _ hη0
    have hloc := floerStageDeriv_local_eq d₁.glued.models d₁.glued.models (Set.Iio (-L / 2 - 1)) isOpen_Iio
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hrel0_src hrel0_tgt (hQ1_rep w₁ ξ₁ hξ₁) hη_Q1 (by
        filter_upwards [ae_restrict_mem (isOpen_Iio.preimage (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet]
          with y hy
        have hy_lt : y 1 < -L / 2 - 1 := hy
        have hnot3 : ¬ |y 1| < 3 / 2 := by rw [abs_of_neg (by linarith only [hy_lt, hL_20])]; linarith only [hy_lt, hL_20]
        have hnot0 : ¬ (0 : ℝ) ≤ y 1 := by linarith only [hy_lt, hL_20]
        rw [if_neg hnot3, if_neg hnot0, floerStep_zero_of_le_neg_one (by linarith only [hy_lt]), zero_smul]; rfl)
    filter_upwards [hloc,
      ae_restrict_mem (isOpen_Iio.preimage (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet]
      with y hyQ hy_lt
    have hy_lt' : y 1 < -L / 2 - 1 := hy_lt
    have hnot3 : ¬ |y 1| < 3 / 2 := by rw [abs_of_neg (by linarith only [hy_lt', hL_20])]; linarith only [hy_lt', hL_20]
    have hL1_0 : η_L1 (y + (-L) • planeDir 1) = 0 := by
      refine hη_L1_supp _ ?_
      have h1 : (y + (-L) • planeDir 1) 1 = y 1 - L := by simp [planeDir]; ring
      rw [h1, abs_of_nonpos (by linarith only [hy_lt', hL_20])]; linarith only [hy_lt', hL_stab, hL_20]
    have hy1_0 : η_y1 (y + (-L) • planeDir 1) = 0 := by
      refine hy1_van _ ?_
      have h1 : (y + (-L) • planeDir 1) 1 = y 1 - L := by simp [planeDir]; ring
      rw [h1]; linarith only [hy_lt', hL_20]
    change η_Q1 y + η_L1 (y + (-L) • planeDir 1) - _ = 0
    rw [hyQ, Pi.zero_apply, hL1_0, if_neg hnot3, hy1_0, add_zero, sub_self]
  obtain ⟨mul_n17_2, hmul_n17_2_n, hmul_n17_2_rep⟩ := exists_axis_mul_tgt m₂.tgt hMn17_nn
    (show ContDiff ℝ ∞ (fun s => neckCut17 (s - L)) from neckCut17_contDiff.comp (contDiff_id.sub contDiff_const))
    (R := L + 2) (cPos := 0) (cNeg := 0)
    (fun s hs => neckCut17_eq_zero (by rw [abs_of_nonneg (by linarith only [hs])]; linarith only [hs]))
    (fun s hs => neckCut17_eq_zero (by rw [abs_of_nonpos (by linarith only [hs, hL_20])]; linarith only [hs, hL_20]))
    (fun j hj s => by simpa only [sub_eq_add_neg] using B.h_n17 (-L) j (hj.trans (Nat.sub_le _ _)) s)
  obtain ⟨mul_ext17_2, hmul_ext17_2_n, hmul_ext17_2_rep⟩ := exists_axis_mul_tgt m₂.tgt hMn17_nn
    (show ContDiff ℝ ∞ (fun s => 1 - neckCut17 (s - L)) from contDiff_const.sub (neckCut17_contDiff.comp (contDiff_id.sub contDiff_const)))
    (R := L + 2) (cPos := 1) (cNeg := 1)
    (fun s hs => by rw [neckCut17_eq_zero (by rw [abs_of_nonneg (by linarith only [hs] : 0 ≤ s - L)]; linarith only [hs]), sub_zero])
    (fun s hs => by rw [neckCut17_eq_zero (by rw [abs_of_nonpos (by linarith only [hs, hL_20] : s - L ≤ 0)]; linarith only [hs, hL_20]), sub_zero])
    (fun j hj s => by simpa only [sub_eq_add_neg] using B.h_one_sub_n17 (-L) j (hj.trans (Nat.sub_le _ _)) s)
  obtain ⟨_, hsy2⟩ := D.splitY_rep e₁ η_e1 he1_rep
  have hpart2 : (D.splitY e₁).2 = mul_n17_2 (D.splitY e₁).2 + mul_ext17_2 (D.splitY e₁).2 := by
    have hsum := m₂.tgt.isRealization.rel_add _ _ _ _ (hmul_n17_2_rep _ _ hsy2) (hmul_ext17_2_rep _ _ hsy2)
    exact tgt_eq_of_ae' m₂.tgt hsy2 hsum (Filter.Eventually.of_forall fun z' => by
      simp only [Pi.add_apply, ← add_smul, add_sub_cancel, one_smul])
  -- Piece 2A: `‖mul_n17_2 (D.splitY e₁).2‖ ≤ C_2A * ε_op * ‖w₁‖`
  have hneck := patch1_neck_bounds m₁ m₂ hm A₁ A₂ S_q G P Q₁ Q₂ B R_stab hR_stab0
    L hL_nd hL_R hL_tail hL_stab hUq_def hUq_t1 hUq_t2 qf D Q₁_raw hQ1_rep_raw
    m1_to_xt1_s hm1_to_xt1_s mul_n17_2 hmul_n17_2_rep
    e₁ w₁ ξ₁ hξ₁ η_m1 hη_m1 η_L1 hη_L1_supp η_y1 hm1_y1 η_Q1 hη_Q1 η_e1 he1_rep he1_pos
    (fun y hlt hL1_0 hys => by
      have harg : ∀ v : PlaneCoord, (η_e1 y) v = (η_Q1 y) v -
          (show T.E from (S_q.g.toTrivialization.tgtTransport xq0 y)
            ((S_q.g.toTrivialization.tgtTransport xt1 (y + (-L) • planeDir 1)).symm
              ((η_m1 (y + (-L) • planeDir 1)) v))) := fun v => by
        dsimp only [η_e1]
        rw [hL1_0, add_zero, if_pos hlt, ← hys]
        rfl
      ext v
      have h1 : (S_q.g.toTrivialization.tgtTransport xq0 y).symm ((η_e1 y) v) =
          (S_q.g.toTrivialization.tgtTransport xq0 y).symm ((η_Q1 y) v) -
          (S_q.g.toTrivialization.tgtTransport xt1 (y + (-L) • planeDir 1)).symm
            ((η_m1 (y + (-L) • planeDir 1)) v) := by
        calc (S_q.g.toTrivialization.tgtTransport xq0 y).symm ((η_e1 y) v)
            = (S_q.g.toTrivialization.tgtTransport xq0 y).symm
                ((η_Q1 y) v - (show T.E from (S_q.g.toTrivialization.tgtTransport xq0 y)
                  ((S_q.g.toTrivialization.tgtTransport xt1 (y + (-L) • planeDir 1)).symm
                    ((η_m1 (y + (-L) • planeDir 1)) v)))) :=
                congrArg (fun u : T.E => (S_q.g.toTrivialization.tgtTransport xq0 y).symm u) (harg v)
          _ = (S_q.g.toTrivialization.tgtTransport xq0 y).symm ((η_Q1 y) v) -
              (S_q.g.toTrivialization.tgtTransport xq0 y).symm ((S_q.g.toTrivialization.tgtTransport xq0 y)
                ((S_q.g.toTrivialization.tgtTransport xt1 (y + (-L) • planeDir 1)).symm
                  ((η_m1 (y + (-L) • planeDir 1)) v))) :=
                ContinuousLinearEquiv.map_sub (S_q.g.toTrivialization.tgtTransport xq0 y).symm _ _
          _ = (S_q.g.toTrivialization.tgtTransport xq0 y).symm ((η_Q1 y) v) -
              (S_q.g.toTrivialization.tgtTransport xt1 (y + (-L) • planeDir 1)).symm
                ((η_m1 (y + (-L) • planeDir 1)) v) := by
                rw [ContinuousLinearEquiv.symm_apply_apply]
      exact h1)
  have hcomp1 : ‖(D.splitY e₁).1‖ ≤ C_c1 * ε_op * ‖w₁‖ := hneck.1
  have hpiece2A : ‖mul_n17_2 (D.splitY e₁).2‖ ≤ C_2A * ε_op * ‖w₁‖ := hneck.2
  -- Piece 2B: `‖mul_ext17_2 (D.splitY e₁).2‖ ≤ C_2B1 * ε_op * ‖w₁‖ + C_cut1 * e^{-δ L} * ‖w₁‖`!
  have hpiece2B : ‖mul_ext17_2 (D.splitY e₁).2‖ ≤ C_2B1 * ε_op * ‖w₁‖ + C_cut1 * Real.exp (-δ * L) * ‖w₁‖ :=
    patch1_piece2B_bound m₁ m₂ hm A₁ A₂ S_q G P Q₁ Q₂ B R_stab hR_stab0 M_wb hMwb_nn hwb_bd
      L hL_nd hL_R hL_tail hL_stab hUq_def hUq_t1 hUq_t2 qf D Q₁_raw hQ1_rep_raw
      m1_to_xt1_s hm1_to_xt1_s xt2_to_m2_s hxt2_to_m2_s
      mul_ext17_2 hmul_ext17_2_n hmul_ext17_2_rep
      e₁ w₁ ξ₁ hξ₁ η_m1 hη_m1 η_L1 hη_L1_supp η_y1 hy1_van hm1_y1 η_Q1 hη_Q1 η_e1
      (fun y hL0 hy0 => by
        dsimp only [η_e1]
        rw [hL0, hy0, add_zero]
        by_cases hlt : |y 1| < 3 / 2
        · rw [if_pos hlt, ContinuousLinearMap.comp_zero, sub_zero]
        · rw [if_neg hlt, sub_zero])
      hsy2 he1_farneg
  have hcomp2 : ‖(D.splitY e₁).2‖ ≤ ((C_2A + C_2B1) * ε_op + C_cut1 * Real.exp (-δ * L)) * ‖w₁‖ := by
    rw [hpart2]
    calc ‖mul_n17_2 (D.splitY e₁).2 + mul_ext17_2 (D.splitY e₁).2‖
        ≤ ‖mul_n17_2 (D.splitY e₁).2‖ + ‖mul_ext17_2 (D.splitY e₁).2‖ := norm_add_le _ _
      _ ≤ C_2A * ε_op * ‖w₁‖ + (C_2B1 * ε_op * ‖w₁‖ + C_cut1 * Real.exp (-δ * L) * ‖w₁‖) :=
          add_le_add hpiece2A hpiece2B
      _ = ((C_2A + C_2B1) * ε_op + C_cut1 * Real.exp (-δ * L)) * ‖w₁‖ := by ring
  refine max_le ?_ ?_
  · have h1 : C_c1 ≤ C_err1 := by dsimp [C_err1]; linarith only [le_max_left C_c1 (C_2A + C_2B1)]
    have h2 : 0 ≤ C_cut1 * Real.exp (-δ * L) * ‖w₁‖ :=
      mul_nonneg (mul_nonneg hCcut1_pos.le (Real.exp_pos _).le) (norm_nonneg w₁)
    calc ‖(D.splitY e₁).1‖ ≤ C_c1 * ε_op * ‖w₁‖ := hcomp1
      _ ≤ C_err1 * ε_op * ‖w₁‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hε_nn) (norm_nonneg w₁)
      _ ≤ C_err1 * ε_op * ‖w₁‖ + C_cut1 * Real.exp (-δ * L) * ‖w₁‖ := le_add_of_nonneg_right h2
      _ = (C_err1 * ε_op + C_cut1 * Real.exp (-δ * L)) * ‖w₁‖ := by ring
  · have h1 : C_2A + C_2B1 ≤ C_err1 := by dsimp [C_err1]; linarith only [le_max_right C_c1 (C_2A + C_2B1)]
    calc ‖(D.splitY e₁).2‖ ≤ ((C_2A + C_2B1) * ε_op + C_cut1 * Real.exp (-δ * L)) * ‖w₁‖ := hcomp2
      _ ≤ (C_err1 * ε_op + C_cut1 * Real.exp (-δ * L)) * ‖w₁‖ :=
          mul_le_mul_of_nonneg_right (add_le_add_right (mul_le_mul_of_nonneg_right h1 hε_nn) _) (norm_nonneg w₁)

end Patch1

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal

end
