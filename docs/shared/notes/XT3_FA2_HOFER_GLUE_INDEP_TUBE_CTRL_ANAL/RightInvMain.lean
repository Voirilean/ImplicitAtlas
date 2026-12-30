import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal.RightInvPatch1
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal.RightInvPatch2

/-!
# Uniform contractive right inverse `R₀` via Neumann series (`RightInvMain.lean`)

Combines `exists_patch1_right_inv`, `exists_patch2_right_inv`, `neumann_right_inv`, and
`GluedSplitData.op_diff_le` to produce a uniform `L`-independent bound `C₀ > 0`, a fixed
operator-closeness threshold `ε_op > 0`, and a minimum neck length `L_min` such that for
every `L ≥ L_min` and every matching stabilization `S₁`, there exists
`R₀ : D.F.transport.Y →L[ℝ] Aux (S₁.n₁ + S₁.n₂) × D.F.transport.W` satisfying:
1. `R₀_right_inv` for `((D.F.transport.path 0).1, D.F.transport.exit.toLinearMap.comp S₁.L₃)`,
2. `‖R₀‖ ≤ C₀`,
3. `pert_small` (`≤ 1 / 4`) uniformly over `t ∈ unitInterval`.
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 250000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal

open MeasureTheory Set Filter Topology
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Geom
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization
open scoped ENNReal ContDiff

section UniformRightInv

variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}

private theorem right_inv_congr {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {A₁ A₂ : FloerTube q}
    {C₁ : FloerCompactStabilization m₁} {C₂ : FloerCompactStabilization m₂}
    {I : AuxInnerProduct (C₁.n + C₂.n)} {L : ℝ} {C₀ : ℝ}
    {F₁ F₂ : FloerTubeDeformFamily m₁ m₂ A₁ A₂ L} (hF : F₁ = F₂)
    (h : ∀ (S₁ : FloerStabilization F₂.d₁), S₁.Matches C₁ C₂ I →
      ∃ R₀ : F₂.transport.Y →L[ℝ] Aux (S₁.n₁ + S₁.n₂) × F₂.transport.W,
        (∀ y : F₂.transport.Y,
          stabilizedValue (F₂.transport.path 0).1 (F₂.transport.exit.toLinearMap.comp S₁.L₃) (R₀ y) = y) ∧
        ‖R₀‖ ≤ C₀ ∧
        (∀ t : unitInterval,
          ‖((F₂.transport.path t).1 - (F₂.transport.path 0).1).comp
            ((ContinuousLinearMap.snd ℝ (Aux (S₁.n₁ + S₁.n₂)) F₂.transport.W).comp R₀)‖ ≤ (1 / 4 : ℝ))) :
    ∀ (S₁ : FloerStabilization F₁.d₁), S₁.Matches C₁ C₂ I →
      ∃ R₀ : F₁.transport.Y →L[ℝ] Aux (S₁.n₁ + S₁.n₂) × F₁.transport.W,
        (∀ y : F₁.transport.Y,
          stabilizedValue (F₁.transport.path 0).1 (F₁.transport.exit.toLinearMap.comp S₁.L₃) (R₀ y) = y) ∧
        ‖R₀‖ ≤ C₀ ∧
        (∀ t : unitInterval,
          ‖((F₁.transport.path t).1 - (F₁.transport.path 0).1).comp
            ((ContinuousLinearMap.snd ℝ (Aux (S₁.n₁ + S₁.n₂)) F₁.transport.W).comp R₀)‖ ≤ (1 / 4 : ℝ)) := by
  subst hF; exact h

private theorem op_diff_congr {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {A₁ A₂ : FloerTube q} {L : ℝ} {B : ℝ}
    {F₁ F₂ : FloerTubeDeformFamily m₁ m₂ A₁ A₂ L} (hF : F₁ = F₂) (t : unitInterval)
    (h : ‖(F₁.transport.path t).1 - (F₁.transport.path 0).1‖ ≤ B) :
    ‖(F₂.transport.path t).1 - (F₂.transport.path 0).1‖ ≤ B := by
  subst hF; exact h

/-- Main uniform contractive right-inverse theorem: produces fixed `(C₀, ε_op, L_min)` giving
`R₀` with `R₀_right_inv`, `‖R₀‖ ≤ C₀`, and `pert_small` (`≤ 1 / 4`) for every `L ≥ L_min`
and every matching stabilization `S₁`. -/
theorem exists_uniform_right_inv
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ)
    (hm : m₁.stage.path.matches m₂.stage.path)
    (A₁ A₂ : FloerTube q) (C₁ : FloerCompactStabilization m₁) (C₂ : FloerCompactStabilization m₂)
    (I : AuxInnerProduct (C₁.n + C₂.n))
    (S_q : ConstOrbitSetup m₁ A₁) (G : FixedGluingConstants m₁ m₂ A₁ S_q)
    (P : TubeDeformThreshold m₁ m₂ A₁ A₂)
    (Q₁ : EndTailThreshold m₁ A₁) (Q₂ : PosEndTailThreshold m₂ A₁)
    (M_cut : ℝ) (hM_cut : 0 < M_cut) :
    ∃ (C₀ ε_op L_min : ℝ), 0 < C₀ ∧ 0 < ε_op ∧ 0 ≤ L_min ∧
      ∀ (L : ℝ) (hL_min : L_min ≤ L)
        (hL_nd : neckDeformMinL P ≤ L)
        (hL_R : (max m₁.R m₂.R : ℝ) ≤ L / 2 - 4)
        (hL_tail : max (max Q₁.N Q₂.N) (G.M_all + 8) ≤ L / 2 - 4)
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
        D.C_diff = opDiffConst G M_cut →
        (let xsq : S_q.Uq := ⟨S_q.sq.includeData, S_q.hsq_Uq⟩
         (∀ τ : unitInterval,
           ‖S_q.g.toTrivialization.pull S_q.D ⟨(neckDeformStage P L hL_nd τ).includeData, (G.hV_iso _ (hUq_def τ)).choose⟩ -
             S_q.g.toTrivialization.pull S_q.D xsq‖ < ε_op) ∧
         ‖S_q.g.toTrivialization.pull S_q.D ⟨(tail1Stage Q₁ (L / 2 - 4)
           (max_le ((le_max_left _ _).trans ((le_max_left _ _).trans hL_tail))
             (by linarith [G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)]))).includeData,
           (G.hV_iso _ hUq_t1).choose⟩ - S_q.g.toTrivialization.pull S_q.D xsq‖ < ε_op ∧
         ‖S_q.g.toTrivialization.pull S_q.D ⟨(tail2Stage m₁ Q₂ (L / 2 - 4)
           (max_le ((le_max_right _ _).trans ((le_max_left _ _).trans hL_tail))
             (by linarith [G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)]))).includeData,
           (G.hV_iso _ hUq_t2).choose⟩ - S_q.g.toTrivialization.pull S_q.D xsq‖ < ε_op) →
        ∀ (S₁ : FloerStabilization D.F.d₁), S₁.Matches C₁ C₂ I →
          ∃ R₀ : D.F.transport.Y →L[ℝ] Aux (S₁.n₁ + S₁.n₂) × D.F.transport.W,
            (∀ y : D.F.transport.Y,
              stabilizedValue (D.F.transport.path 0).1 (D.F.transport.exit.toLinearMap.comp S₁.L₃) (R₀ y) = y) ∧
            ‖R₀‖ ≤ C₀ ∧
            (∀ t : unitInterval,
              ‖((D.F.transport.path t).1 - (D.F.transport.path 0).1).comp
                ((ContinuousLinearMap.snd ℝ (Aux (S₁.n₁ + S₁.n₂)) D.F.transport.W).comp R₀)‖ ≤ (1 / 4 : ℝ)) := by
  have hδ : 0 < δ := m₁.stage.small.2.1
  obtain ⟨R₁, hR₁⟩ := exists_fixed_right_inv C₁
  obtain ⟨R₂, hR₂⟩ := exists_fixed_right_inv C₂
  obtain ⟨R_s1, hRs1_0, hC₁_rad⟩ := exists_compactStab_radius C₁
  obtain ⟨R_s2, hRs2_0, hC₂_rad⟩ := exists_compactStab_radius C₂
  let R_stab : ℝ := max R_s1 R_s2
  have hR_stab0 : 0 ≤ R_stab := le_trans hRs1_0 (le_max_left _ _)
  obtain ⟨B⟩ := exists_patchCutBounds k
  obtain ⟨C_Q1, C_err1, C_cut1, hCQ1, hCerr1, hCcut1, hP1⟩ := exists_patch1_right_inv m₁ m₂ hm A₁ A₂ C₁ C₂ I
    S_q G P Q₁ Q₂ B R_stab hR_stab0 (fun c₁ => by
      obtain ⟨η₁, h1, h2⟩ := hC₁_rad c₁
      exact ⟨η₁, h1, fun z hz => h2 z ((le_max_left R_s1 R_s2).trans hz)⟩)
  obtain ⟨C_Q2, C_err2, C_cut2, hCQ2, hCerr2, hCcut2, hP2⟩ := exists_patch2_right_inv m₁ m₂ hm A₁ A₂ C₁ C₂ I
    S_q G P Q₁ Q₂ B R_stab hR_stab0 (fun c₂ => by
      obtain ⟨η₂, h1, h2⟩ := hC₂_rad c₂
      exact ⟨η₂, h1, fun z hz => h2 z ((le_max_right R_s1 R_s2).trans hz)⟩)
  let N_R : ℝ := ‖R₁‖ + ‖R₂‖ + 1
  have hNR_pos : 0 < N_R := by dsimp [N_R]; linarith [norm_nonneg R₁, norm_nonneg R₂]
  let C_Q : ℝ := max N_R ((C_Q1 + C_Q2) * N_R)
  have hCQ_pos : 0 < C_Q := lt_of_lt_of_le hNR_pos (le_max_left _ _)
  let C₀ : ℝ := 2 * C_Q
  have hC₀_pos : 0 < C₀ := by dsimp [C₀]; positivity
  let C_err : ℝ := (C_err1 + C_err2) * N_R
  let C_cut : ℝ := (C_cut1 + C_cut2) * N_R
  have hCerr_pos : 0 < C_err := by dsimp [C_err]; positivity
  have hCcut_pos : 0 < C_cut := by dsimp [C_cut]; positivity
  let C_d : ℝ := max (opDiffConst G M_cut) 1
  have hCd_pos : 0 < C_d := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let ε_op : ℝ := min (1 / (12 * C_err)) (1 / (8 * C_d * C₀))
  have hε_pos : 0 < ε_op := lt_min (by positivity) (by positivity)
  -- Choose `L_min` so `R_stab + 4 ≤ L / 2 - 4` AND `C_cut * exp (-δ * L) ≤ 1 / 4`!
  let L_exp : ℝ := max 0 (Real.log (4 * C_cut) / δ + 1)
  let L_min : ℝ := max (2 * (R_stab + 8)) L_exp
  have hLmin_nn : 0 ≤ L_min := le_trans (le_max_left 0 _) (le_max_right _ _)
  refine ⟨C₀, ε_op, L_min, hC₀_pos, hε_pos, hLmin_nn, ?_⟩
  intro L hL_min hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf D hCdiff hsmall
  refine right_inv_congr D.F_eq ?_
  intro S₁ hM₁
  let F₂ := renormTubeDeformFamily qf.F₀ D.eW D.eY
  have hL_stab : R_stab + 4 ≤ L / 2 - 4 := by
    have h1 : 2 * (R_stab + 8) ≤ L := (le_max_left _ _).trans hL_min
    linarith
  refine Exists.elim (hP1 L hL_nd hL_R hL_tail hL_stab hUq_def hUq_t1 hUq_t2 qf D) fun Q₁_raw hQ1_all => ?_
  have hQ1_norm := hQ1_all.1
  have hQ1_def := hQ1_all.2
  refine Exists.elim (hP2 L hL_nd hL_R hL_tail hL_stab hUq_def hUq_t1 hUq_t2 qf D) fun Q₂_raw hQ2_all => ?_
  have hQ2_norm := hQ2_all.1
  have hQ2_def := hQ2_all.2
  -- Build `Q_L : F₂.transport.Y →L[ℝ] Aux (S₁.n₁ + S₁.n₂) × F₂.transport.W`!
  let d₁ := qf.F₀.d₁
  let to_m1Y : F₂.transport.Y →L[ℝ] m₁.Y :=
    (ContinuousLinearMap.fst ℝ m₁.Y m₂.Y).comp (D.splitY.comp F₂.transport.exit.symm.toContinuousLinearMap)
  let to_m2Y : F₂.transport.Y →L[ℝ] m₂.Y :=
    (ContinuousLinearMap.snd ℝ m₁.Y m₂.Y).comp (D.splitY.comp F₂.transport.exit.symm.toContinuousLinearMap)
  let comp_aux : F₂.transport.Y →L[ℝ] Aux (S₁.n₁ + S₁.n₂) :=
    (matchAuxJoin S₁ hM₁).comp
      (((ContinuousLinearMap.fst ℝ (Aux C₁.n) m₁.W).comp (R₁.comp to_m1Y)).prod
        ((ContinuousLinearMap.fst ℝ (Aux C₂.n) m₂.W).comp (R₂.comp to_m2Y)))
  let comp_W_raw : F₂.transport.Y →L[ℝ] d₁.glued.W :=
    Q₁_raw.comp ((ContinuousLinearMap.snd ℝ (Aux C₁.n) m₁.W).comp (R₁.comp to_m1Y)) +
    Q₂_raw.comp ((ContinuousLinearMap.snd ℝ (Aux C₂.n) m₂.W).comp (R₂.comp to_m2Y))
  let comp_W : F₂.transport.Y →L[ℝ] F₂.transport.W :=
    F₂.transport.entry.toContinuousLinearMap.comp comp_W_raw
  let Q_L : F₂.transport.Y →L[ℝ] Aux (S₁.n₁ + S₁.n₂) × F₂.transport.W :=
    comp_aux.prod comp_W
  -- Helper norm identities for `F₂.transport.entry` and `F₂.transport.exit`!
  have hnorm_exit : ∀ y₀ : d₁.glued.Y, ‖F₂.transport.exit y₀‖ = ‖D.splitY y₀‖ := fun y₀ => D.norm_eY y₀
  have hnorm_entry : ∀ w₀ : d₁.glued.W, ‖F₂.transport.entry w₀‖ = ‖D.splitW w₀‖ := fun w₀ => D.norm_eW w₀
  have hnorm_splitY : ∀ y : F₂.transport.Y, ‖D.splitY (F₂.transport.exit.symm y)‖ = ‖y‖ := by
    intro y
    have h1 := D.norm_eY (F₂.transport.exit.symm y)
    change ‖F₂.transport.exit (F₂.transport.exit.symm y)‖ = ‖D.splitY (F₂.transport.exit.symm y)‖ at h1
    rw [ContinuousLinearEquiv.apply_symm_apply] at h1
    exact h1.symm
  -- 1. Uniform bound `‖Q_L‖ ≤ C_Q`
  have hQL_norm : ‖Q_L‖ ≤ C_Q := by
    refine Q_L.opNorm_le_bound hCQ_pos.le fun y => ?_
    let y₀ : d₁.glued.Y := F₂.transport.exit.symm y
    have hy₀_n : ‖D.splitY y₀‖ = ‖y‖ := hnorm_splitY y
    have hy1_le : ‖to_m1Y y‖ ≤ ‖y‖ := (le_max_left ‖(D.splitY y₀).1‖ ‖(D.splitY y₀).2‖).trans_eq hy₀_n
    have hy2_le : ‖to_m2Y y‖ ≤ ‖y‖ := (le_max_right ‖(D.splitY y₀).1‖ ‖(D.splitY y₀).2‖).trans_eq hy₀_n
    have hR1_le : ‖R₁ (to_m1Y y)‖ ≤ ‖R₁‖ * ‖y‖ :=
      (R₁.le_opNorm _).trans (mul_le_mul_of_nonneg_left hy1_le (norm_nonneg R₁))
    have hR2_le : ‖R₂ (to_m2Y y)‖ ≤ ‖R₂‖ * ‖y‖ :=
      (R₂.le_opNorm _).trans (mul_le_mul_of_nonneg_left hy2_le (norm_nonneg R₂))
    have haux_le : ‖comp_aux y‖ ≤ C_Q * ‖y‖ := by
      have hmj : ‖matchAuxJoin S₁ hM₁‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
      have h1 : ‖comp_aux y‖ ≤ 1 * max ‖(R₁ (to_m1Y y)).1‖ ‖(R₂ (to_m2Y y)).1‖ :=
        ((matchAuxJoin S₁ hM₁).le_opNorm _).trans (mul_le_mul_of_nonneg_right hmj (norm_nonneg _))
      have h2 : max ‖(R₁ (to_m1Y y)).1‖ ‖(R₂ (to_m2Y y)).1‖ ≤ N_R * ‖y‖ := by
        refine max_le ?_ ?_
        · exact ((le_max_left _ _).trans hR1_le).trans
            (mul_le_mul_of_nonneg_right (by dsimp [N_R]; linarith [norm_nonneg R₂]) (norm_nonneg y))
        · exact ((le_max_left _ _).trans hR2_le).trans
            (mul_le_mul_of_nonneg_right (by dsimp [N_R]; linarith [norm_nonneg R₁]) (norm_nonneg y))
      rw [one_mul] at h1
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg y)))
    have hW_le : ‖comp_W y‖ ≤ C_Q * ‖y‖ := by
      rw [show ‖comp_W y‖ = ‖D.splitW (comp_W_raw y)‖ from hnorm_entry (comp_W_raw y)]
      have h1 : ‖D.splitW (Q₁_raw (R₁ (to_m1Y y)).2)‖ ≤ C_Q1 * (‖R₁‖ * ‖y‖) :=
        (hQ1_norm _).trans (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hR1_le) hCQ1.le)
      have h2 : ‖D.splitW (Q₂_raw (R₂ (to_m2Y y)).2)‖ ≤ C_Q2 * (‖R₂‖ * ‖y‖) :=
        (hQ2_norm _).trans (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hR2_le) hCQ2.le)
      have hadd : D.splitW (comp_W_raw y) = D.splitW (Q₁_raw (R₁ (to_m1Y y)).2) +
          D.splitW (Q₂_raw (R₂ (to_m2Y y)).2) := map_add D.splitW _ _
      rw [hadd]
      calc ‖D.splitW (Q₁_raw (R₁ (to_m1Y y)).2) + D.splitW (Q₂_raw (R₂ (to_m2Y y)).2)‖
          ≤ ‖D.splitW (Q₁_raw (R₁ (to_m1Y y)).2)‖ + ‖D.splitW (Q₂_raw (R₂ (to_m2Y y)).2)‖ := norm_add_le _ _
        _ ≤ C_Q1 * (‖R₁‖ * ‖y‖) + C_Q2 * (‖R₂‖ * ‖y‖) := add_le_add h1 h2
        _ ≤ (C_Q1 + C_Q2) * N_R * ‖y‖ := by
            have hnr1 : ‖R₁‖ ≤ N_R := by dsimp [N_R]; linarith [norm_nonneg R₂]
            have hnr2 : ‖R₂‖ ≤ N_R := by dsimp [N_R]; linarith [norm_nonneg R₁]
            nlinarith [norm_nonneg y, norm_nonneg R₁, norm_nonneg R₂]
        _ ≤ C_Q * ‖y‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg y)
    exact max_le haux_le hW_le
  -- 2. Defect bound `‖A₀.comp Q_L - id‖ ≤ 1 / 2`!
  let A₀ : Aux (S₁.n₁ + S₁.n₂) × F₂.transport.W →L[ℝ] F₂.transport.Y :=
    augmented (F₂.transport.path 0).1 (F₂.transport.exit.toLinearMap.comp S₁.L₃)
  have hdefect : ‖A₀.comp Q_L - ContinuousLinearMap.id ℝ F₂.transport.Y‖ ≤ (1 / 2 : ℝ) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun y => ?_
    let y₀ : d₁.glued.Y := F₂.transport.exit.symm y
    refine Exists.elim (d₁.glued.tgt.isRealization.exists_rep y₀) fun η₀ hη₀ => ?_
    have hsy := D.splitY_rep y₀ η₀ hη₀
    have hsy1 := hsy.1
    have hsy2 := hsy.2
    have hy₀_n : ‖D.splitY y₀‖ = ‖y‖ := hnorm_splitY y
    have hy1_le : ‖to_m1Y y‖ ≤ ‖y‖ := (le_max_left ‖(D.splitY y₀).1‖ ‖(D.splitY y₀).2‖).trans_eq hy₀_n
    have hy2_le : ‖to_m2Y y‖ ≤ ‖y‖ := (le_max_right ‖(D.splitY y₀).1‖ ‖(D.splitY y₀).2‖).trans_eq hy₀_n
    have hw1_le : ‖(R₁ (to_m1Y y)).2‖ ≤ ‖R₁‖ * ‖y‖ :=
      (le_max_right _ _).trans ((R₁.le_opNorm _).trans (mul_le_mul_of_nonneg_left hy1_le (norm_nonneg R₁)))
    have hw2_le : ‖(R₂ (to_m2Y y)).2‖ ≤ ‖R₂‖ * ‖y‖ :=
      (le_max_right _ _).trans ((R₂.le_opNorm _).trans (mul_le_mul_of_nonneg_left hy2_le (norm_nonneg R₂)))
    -- Rewrite `(A₀ (Q_L y) - y)` as `exit (e₁ + e₂)`!
    let a₁ := (R₁ (to_m1Y y)).1; let w₁ := (R₁ (to_m1Y y)).2
    let a₂ := (R₂ (to_m2Y y)).1; let w₂ := (R₂ (to_m2Y y)).2
    have hval_eq : A₀ (Q_L y) - y =
        F₂.transport.exit
          ((d₁.glued.op (Q₁_raw w₁) + S₁.L₃ (matchAuxJoin S₁ hM₁ (a₁, 0)) - D.glueY (to_m1Y y, 0)) +
           (d₁.glued.op (Q₂_raw w₂) + S₁.L₃ (matchAuxJoin S₁ hM₁ (0, a₂)) - D.glueY (0, to_m2Y y))) := by
      have hp0 : (F₂.transport.path 0).1 (F₂.transport.entry (Q₁_raw w₁ + Q₂_raw w₂)) =
          F₂.transport.exit (d₁.glued.op (Q₁_raw w₁ + Q₂_raw w₂)) := by
        have hs := congrArg (fun p : Locus _ _ => p.1 (F₂.transport.entry (Q₁_raw w₁ + Q₂_raw w₂))) F₂.transport.path.source
        simpa only [conjugated, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          ContinuousLinearEquiv.symm_apply_apply] using hs
      have hglue_id : D.glueY (to_m1Y y, 0) + D.glueY (0, to_m2Y y) = y₀ := by
        rw [← map_add]
        have hp : (to_m1Y y, (0 : m₂.Y)) + ((0 : m₁.Y), to_m2Y y) = D.splitY y₀ := by
          ext <;> simp [to_m1Y, to_m2Y, y₀]
        rw [hp]
        exact congrArg (fun F => F y₀) D.glueY_comp_splitY
      have hjoin_add : matchAuxJoin S₁ hM₁ (a₁, a₂) = matchAuxJoin S₁ hM₁ (a₁, 0) + matchAuxJoin S₁ hM₁ (0, a₂) := by
        rw [← map_add]; congr 1; ext <;> simp
      change F₂.transport.exit (S₁.L₃ (matchAuxJoin S₁ hM₁ (a₁, a₂))) +
          (F₂.transport.path 0).1 (F₂.transport.entry (Q₁_raw w₁ + Q₂_raw w₂)) - y = _
      rw [hp0, hjoin_add, map_add S₁.L₃, map_add d₁.glued.op, ← map_add F₂.transport.exit,
        show y = F₂.transport.exit y₀ from (F₂.transport.exit.apply_symm_apply y).symm,
        ← map_sub F₂.transport.exit, ← hglue_id]
      congr 1; abel
    rw [show (A₀.comp Q_L - ContinuousLinearMap.id ℝ F₂.transport.Y) y = A₀ (Q_L y) - y from rfl,
      hval_eq, hnorm_exit]
    -- Apply `hQ1_def` and `hQ2_def`!
    have hd1 := hQ1_def S₁ hM₁ (to_m1Y y) _ hsy1
      (fun z hz => by simp [floerStep_zero_of_le_neg_one (by linarith : z 1 + L ≤ -1)])
      a₁ w₁ (hR₁ (to_m1Y y))
    have hd2 := hQ2_def S₁ hM₁ (to_m2Y y) _ hsy2
      (fun z' hz' => by simp [floerStep_one_of_one_le (by linarith : 1 ≤ z' 1 - L)])
      a₂ w₂ (hR₂ (to_m2Y y))
    let ε_sum : ℝ :=
      ‖S_q.g.toTrivialization.pull S_q.D ⟨(neckDeformStage P L hL_nd 0).includeData, (G.hV_iso _ (hUq_def 0)).choose⟩ -
        S_q.g.toTrivialization.pull S_q.D ⟨S_q.sq.includeData, S_q.hsq_Uq⟩‖ +
      ‖S_q.g.toTrivialization.pull S_q.D ⟨(tail1Stage Q₁ (L / 2 - 4)
        (max_le ((le_max_left _ _).trans ((le_max_left _ _).trans hL_tail))
          (by linarith [G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)]))).includeData,
        (G.hV_iso _ hUq_t1).choose⟩ -
        S_q.g.toTrivialization.pull S_q.D ⟨S_q.sq.includeData, S_q.hsq_Uq⟩‖ +
      ‖S_q.g.toTrivialization.pull S_q.D ⟨(tail2Stage m₁ Q₂ (L / 2 - 4)
        (max_le ((le_max_right _ _).trans ((le_max_left _ _).trans hL_tail))
          (by linarith [G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)]))).includeData,
        (G.hV_iso _ hUq_t2).choose⟩ -
        S_q.g.toTrivialization.pull S_q.D ⟨S_q.sq.includeData, S_q.hsq_Uq⟩‖
    have hε_sum_le : ε_sum ≤ 3 * ε_op := by
      have h1 := hsmall.1 0
      have h2 := hsmall.2.1
      have h3 := hsmall.2.2
      dsimp [ε_sum]; linarith
    have hexp_le : C_cut * Real.exp (-δ * L) ≤ 1 / 4 := by
      have hL_exp : Real.log (4 * C_cut) / δ + 1 ≤ L :=
        (le_max_right 0 _).trans ((le_max_right _ _).trans hL_min)
      have h1 : Real.log (4 * C_cut) ≤ δ * L := by
        have := mul_le_mul_of_nonneg_left hL_exp hδ.le
        rw [mul_add, mul_div_cancel₀ _ hδ.ne'] at this
        linarith
      have h2 : 4 * C_cut ≤ Real.exp (δ * L) := by
        rw [← Real.exp_log (by positivity : 0 < 4 * C_cut)]
        exact Real.exp_le_exp.2 h1
      have h3 : Real.exp (-δ * L) = (Real.exp (δ * L))⁻¹ := by
        rw [show -δ * L = -(δ * L) by ring, Real.exp_neg]
      rw [h3]
      have h4 : 4 * C_cut * (Real.exp (δ * L))⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv]
        exact (div_le_one (Real.exp_pos _)).2 h2
      linarith
    have hCerr_le : C_err * ε_sum ≤ 1 / 4 := by
      have h1 : ε_op ≤ 1 / (12 * C_err) := min_le_left _ _
      have h2 : C_err * (3 * ε_op) ≤ 1 / 4 := by
        have := mul_le_mul_of_nonneg_left (show 3 * ε_op ≤ 3 * (1 / (12 * C_err)) by linarith) hCerr_pos.le
        have heq : C_err * (3 * (1 / (12 * C_err))) = 1 / 4 := by field_simp [hCerr_pos.ne']; ring
        linarith
      exact (mul_le_mul_of_nonneg_left hε_sum_le hCerr_pos.le).trans h2
    have hsplit_add : ‖D.splitY ((d₁.glued.op (Q₁_raw w₁) + S₁.L₃ (matchAuxJoin S₁ hM₁ (a₁, 0)) - D.glueY (to_m1Y y, 0)) +
          (d₁.glued.op (Q₂_raw w₂) + S₁.L₃ (matchAuxJoin S₁ hM₁ (0, a₂)) - D.glueY (0, to_m2Y y)))‖ ≤
        ‖D.splitY (d₁.glued.op (Q₁_raw w₁) + S₁.L₃ (matchAuxJoin S₁ hM₁ (a₁, 0)) - D.glueY (to_m1Y y, 0))‖ +
        ‖D.splitY (d₁.glued.op (Q₂_raw w₂) + S₁.L₃ (matchAuxJoin S₁ hM₁ (0, a₂)) - D.glueY (0, to_m2Y y))‖ := by
      rw [map_add]; exact norm_add_le _ _
    have hnr1 : ‖R₁‖ ≤ N_R := by dsimp [N_R]; linarith [norm_nonneg R₂]
    have hnr2 : ‖R₂‖ ≤ N_R := by dsimp [N_R]; linarith [norm_nonneg R₁]
    have hε_sum_nn : 0 ≤ ε_sum := by dsimp [ε_sum]; positivity
    have h1 : (C_err1 * ε_sum + C_cut1 * Real.exp (-δ * L)) * ‖w₁‖ ≤
        (C_err1 * ε_sum + C_cut1 * Real.exp (-δ * L)) * (N_R * ‖y‖) :=
      mul_le_mul_of_nonneg_left (hw1_le.trans (mul_le_mul_of_nonneg_right hnr1 (norm_nonneg y))) (by positivity)
    have h2 : (C_err2 * ε_sum + C_cut2 * Real.exp (-δ * L)) * ‖w₂‖ ≤
        (C_err2 * ε_sum + C_cut2 * Real.exp (-δ * L)) * (N_R * ‖y‖) :=
      mul_le_mul_of_nonneg_left (hw2_le.trans (mul_le_mul_of_nonneg_right hnr2 (norm_nonneg y))) (by positivity)
    have hsum_le : (C_err1 * ε_sum + C_cut1 * Real.exp (-δ * L)) * (N_R * ‖y‖) +
        (C_err2 * ε_sum + C_cut2 * Real.exp (-δ * L)) * (N_R * ‖y‖) =
        (C_err * ε_sum + C_cut * Real.exp (-δ * L)) * ‖y‖ := by dsimp [C_err, C_cut]; ring
    have hd1' : ‖D.splitY (d₁.glued.op (Q₁_raw w₁) + S₁.L₃ (matchAuxJoin S₁ hM₁ (a₁, 0)) - D.glueY (to_m1Y y, 0))‖ ≤
        (C_err1 * ε_sum + C_cut1 * Real.exp (-δ * L)) * ‖w₁‖ := hd1
    have hd2' : ‖D.splitY (d₁.glued.op (Q₂_raw w₂) + S₁.L₃ (matchAuxJoin S₁ hM₁ (0, a₂)) - D.glueY (0, to_m2Y y))‖ ≤
        (C_err2 * ε_sum + C_cut2 * Real.exp (-δ * L)) * ‖w₂‖ := hd2
    calc _ ≤ _ := hsplit_add
      _ ≤ (C_err * ε_sum + C_cut * Real.exp (-δ * L)) * ‖y‖ := by linarith
      _ ≤ (1 / 2 : ℝ) * ‖y‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg y)
  -- 3. Apply `neumann_right_inv`!
  refine Exists.elim (neumann_right_inv A₀ Q_L hdefect) fun R₀ hR₀_all => ?_
  have hR₀_inv := hR₀_all.1
  have hR₀_norm_Q := hR₀_all.2
  have hR₀_norm : ‖R₀‖ ≤ C₀ := hR₀_norm_Q.trans (by dsimp [C₀]; linarith)
  refine ⟨R₀, hR₀_inv, hR₀_norm, fun t => ?_⟩
  -- 4. Prove `pert_small` (`≤ 1 / 4`) via `D.op_diff_le`!
  have hdiff_t := op_diff_congr D.F_eq t (D.op_diff_le t)
  rw [hCdiff] at hdiff_t
  let xq_t : S_q.Uq := ⟨(neckDeformStage P L hL_nd t).includeData, (G.hV_iso _ (hUq_def t)).choose⟩
  let xq_0 : S_q.Uq := ⟨(neckDeformStage P L hL_nd 0).includeData, (G.hV_iso _ (hUq_def 0)).choose⟩
  let xsq : S_q.Uq := ⟨S_q.sq.includeData, S_q.hsq_Uq⟩
  have htri_pull : ‖S_q.g.toTrivialization.pull S_q.D xq_t - S_q.g.toTrivialization.pull S_q.D xq_0‖ ≤ 2 * ε_op := by
    have hsub : S_q.g.toTrivialization.pull S_q.D xq_t - S_q.g.toTrivialization.pull S_q.D xq_0 =
        (S_q.g.toTrivialization.pull S_q.D xq_t - S_q.g.toTrivialization.pull S_q.D xsq) -
        (S_q.g.toTrivialization.pull S_q.D xq_0 - S_q.g.toTrivialization.pull S_q.D xsq) := by abel
    rw [hsub]
    have ht1 := hsmall.1 t
    have ht0 := hsmall.1 0
    exact (norm_sub_le _ _).trans (by linarith)
  have hdiff_le : ‖(F₂.transport.path t).1 - (F₂.transport.path 0).1‖ ≤ C_d * (2 * ε_op) :=
    hdiff_t.trans (mul_le_mul (le_max_left _ _) htri_pull (norm_nonneg _) hCd_pos.le)
  have hsnd_le : ‖(ContinuousLinearMap.snd ℝ (Aux (S₁.n₁ + S₁.n₂)) F₂.transport.W).comp R₀‖ ≤ C₀ := by
    refine ContinuousLinearMap.opNorm_le_bound _ hC₀_pos.le fun y => ?_
    exact (le_max_right _ _).trans ((R₀.le_opNorm y).trans (mul_le_mul_of_nonneg_right hR₀_norm (norm_nonneg y)))
  have hε_pert : ε_op ≤ 1 / (8 * C_d * C₀) := min_le_right _ _
  calc ‖((F₂.transport.path t).1 - (F₂.transport.path 0).1).comp
          ((ContinuousLinearMap.snd ℝ (Aux (S₁.n₁ + S₁.n₂)) F₂.transport.W).comp R₀)‖
      ≤ ‖(F₂.transport.path t).1 - (F₂.transport.path 0).1‖ *
          ‖(ContinuousLinearMap.snd ℝ (Aux (S₁.n₁ + S₁.n₂)) F₂.transport.W).comp R₀‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (C_d * (2 * ε_op)) * C₀ :=
        mul_le_mul hdiff_le hsnd_le (norm_nonneg _) (by positivity)
    _ ≤ (C_d * (2 * (1 / (8 * C_d * C₀)))) * C₀ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hCd_pos.le) hC₀_pos.le
    _ = (1 / 4 : ℝ) := by field_simp [hCd_pos.ne', hC₀_pos.ne']; ring

end UniformRightInv

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal

end
