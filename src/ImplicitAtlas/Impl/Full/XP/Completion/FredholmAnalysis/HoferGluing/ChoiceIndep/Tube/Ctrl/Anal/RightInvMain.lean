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
set_option maxHeartbeats 1500000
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

/-- Abstract Neumann-series assembly for an opaque `FloerTubeDeformFamily` `F`: keeps `F`
abstract so the Lean kernel never unfolds `renormTubeDeformFamily` or stage data during
typechecking. -/
private theorem build_right_inv_at_L
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {A₁ A₂ : FloerTube q}
    {C₁ : FloerCompactStabilization m₁} {C₂ : FloerCompactStabilization m₂}
    {I : AuxInnerProduct (C₁.n + C₂.n)} {L : ℝ}
    (F : FloerTubeDeformFamily m₁ m₂ A₁ A₂ L)
    (splitW : F.d₁.glued.W →L[ℝ] m₁.W × m₂.W)
    (splitY : F.d₁.glued.Y →L[ℝ] m₁.Y × m₂.Y)
    (glueY : m₁.Y × m₂.Y →L[ℝ] F.d₁.glued.Y)
    (hglueY_comp : glueY.comp splitY = ContinuousLinearMap.id ℝ F.d₁.glued.Y)
    (hnorm_entry : ∀ w₀ : F.d₁.glued.W, ‖F.transport.entry w₀‖ = ‖splitW w₀‖)
    (hnorm_exit : ∀ y₀ : F.d₁.glued.Y, ‖F.transport.exit y₀‖ = ‖splitY y₀‖)
    (R₁ : m₁.Y →L[ℝ] Aux C₁.n × m₁.W)
    (hR₁ : ∀ y₁ : m₁.Y, C₁.L (R₁ y₁).1 + m₁.op (R₁ y₁).2 = y₁)
    (R₂ : m₂.Y →L[ℝ] Aux C₂.n × m₂.W)
    (hR₂ : ∀ y₂ : m₂.Y, C₂.L (R₂ y₂).1 + m₂.op (R₂ y₂).2 = y₂)
    (Q₁_raw : m₁.W →L[ℝ] F.d₁.glued.W) (Q₂_raw : m₂.W →L[ℝ] F.d₁.glued.W)
    {C_Q1 C_Q2 E₁ E₂ C₀ δ_pert : ℝ}
    (hCQ1 : 0 < C_Q1) (hCQ2 : 0 < C_Q2) (hE1_nn : 0 ≤ E₁) (hE2_nn : 0 ≤ E₂)
    (hC₀_eq : C₀ = 2 * max (‖R₁‖ + ‖R₂‖ + 1) ((C_Q1 + C_Q2) * (‖R₁‖ + ‖R₂‖ + 1)))
    (hQ1_norm : ∀ w₁ : m₁.W, ‖splitW (Q₁_raw w₁)‖ ≤ C_Q1 * ‖w₁‖)
    (hQ2_norm : ∀ w₂ : m₂.W, ‖splitW (Q₂_raw w₂)‖ ≤ C_Q2 * ‖w₂‖)
    (S₁ : FloerStabilization F.d₁) (hM₁ : S₁.Matches C₁ C₂ I)
    (hQ1_def : ∀ (y₀ : F.d₁.glued.Y) (a₁ : Aux C₁.n) (w₁ : m₁.W),
      C₁.L a₁ + m₁.op w₁ = (splitY y₀).1 →
      ‖splitY (F.d₁.glued.op (Q₁_raw w₁) + S₁.L₃ (matchAuxJoin S₁ hM₁ (a₁, 0)) -
        glueY ((splitY y₀).1, 0))‖ ≤ E₁ * ‖w₁‖)
    (hQ2_def : ∀ (y₀ : F.d₁.glued.Y) (a₂ : Aux C₂.n) (w₂ : m₂.W),
      C₂.L a₂ + m₂.op w₂ = (splitY y₀).2 →
      ‖splitY (F.d₁.glued.op (Q₂_raw w₂) + S₁.L₃ (matchAuxJoin S₁ hM₁ (0, a₂)) -
        glueY (0, (splitY y₀).2))‖ ≤ E₂ * ‖w₂‖)
    (hE_small : (E₁ + E₂) * (‖R₁‖ + ‖R₂‖ + 1) ≤ 1 / 2)
    (hδ_pert_nn : 0 ≤ δ_pert)
    (hdiff_le : ∀ t : unitInterval, ‖(F.transport.path t).1 - (F.transport.path 0).1‖ ≤ δ_pert)
    (hδ_small : δ_pert * C₀ ≤ 1 / 4) :
    ∃ R₀ : F.transport.Y →L[ℝ] Aux (S₁.n₁ + S₁.n₂) × F.transport.W,
      (∀ y : F.transport.Y,
        stabilizedValue (F.transport.path 0).1 (F.transport.exit.toLinearMap.comp S₁.L₃) (R₀ y) = y) ∧
      ‖R₀‖ ≤ C₀ ∧
      (∀ t : unitInterval,
        ‖((F.transport.path t).1 - (F.transport.path 0).1).comp
          ((ContinuousLinearMap.snd ℝ (Aux (S₁.n₁ + S₁.n₂)) F.transport.W).comp R₀)‖ ≤ (1 / 4 : ℝ)) := by
  let N_R : ℝ := ‖R₁‖ + ‖R₂‖ + 1
  have hNR_pos : 0 < N_R := by dsimp [N_R]; linarith only [norm_nonneg R₁, norm_nonneg R₂]
  have hnr1 : ‖R₁‖ ≤ N_R := by dsimp [N_R]; linarith only [norm_nonneg R₂]
  have hnr2 : ‖R₂‖ ≤ N_R := by dsimp [N_R]; linarith only [norm_nonneg R₁]
  let C_Q : ℝ := max N_R ((C_Q1 + C_Q2) * N_R)
  have hCQ_pos : 0 < C_Q := lt_of_lt_of_le hNR_pos (le_max_left _ _)
  have hC₀_pos : 0 < C₀ := by rw [hC₀_eq]; exact mul_pos two_pos hCQ_pos
  let to_m1Y : F.transport.Y →L[ℝ] m₁.Y :=
    (ContinuousLinearMap.fst ℝ m₁.Y m₂.Y).comp (splitY.comp F.transport.exit.symm.toContinuousLinearMap)
  let to_m2Y : F.transport.Y →L[ℝ] m₂.Y :=
    (ContinuousLinearMap.snd ℝ m₁.Y m₂.Y).comp (splitY.comp F.transport.exit.symm.toContinuousLinearMap)
  let comp_aux : F.transport.Y →L[ℝ] Aux (S₁.n₁ + S₁.n₂) :=
    (matchAuxJoin S₁ hM₁).comp
      (((ContinuousLinearMap.fst ℝ (Aux C₁.n) m₁.W).comp (R₁.comp to_m1Y)).prod
        ((ContinuousLinearMap.fst ℝ (Aux C₂.n) m₂.W).comp (R₂.comp to_m2Y)))
  let comp_W_raw : F.transport.Y →L[ℝ] F.d₁.glued.W :=
    Q₁_raw.comp ((ContinuousLinearMap.snd ℝ (Aux C₁.n) m₁.W).comp (R₁.comp to_m1Y)) +
    Q₂_raw.comp ((ContinuousLinearMap.snd ℝ (Aux C₂.n) m₂.W).comp (R₂.comp to_m2Y))
  let comp_W : F.transport.Y →L[ℝ] F.transport.W :=
    F.transport.entry.toContinuousLinearMap.comp comp_W_raw
  let Q_L : F.transport.Y →L[ℝ] Aux (S₁.n₁ + S₁.n₂) × F.transport.W :=
    comp_aux.prod comp_W
  have hnorm_splitY : ∀ y : F.transport.Y, ‖splitY (F.transport.exit.symm y)‖ = ‖y‖ := by
    intro y
    have h1 := hnorm_exit (F.transport.exit.symm y)
    rw [ContinuousLinearEquiv.apply_symm_apply] at h1
    exact h1.symm
  -- 1. Uniform bound `‖Q_L‖ ≤ C_Q`
  have hQL_norm : ‖Q_L‖ ≤ C_Q := by
    refine Q_L.opNorm_le_bound hCQ_pos.le fun y => ?_
    let y₀ : F.d₁.glued.Y := F.transport.exit.symm y
    have hy₀_n : ‖splitY y₀‖ = ‖y‖ := hnorm_splitY y
    have hy1_le : ‖to_m1Y y‖ ≤ ‖y‖ := (le_max_left ‖(splitY y₀).1‖ ‖(splitY y₀).2‖).trans_eq hy₀_n
    have hy2_le : ‖to_m2Y y‖ ≤ ‖y‖ := (le_max_right ‖(splitY y₀).1‖ ‖(splitY y₀).2‖).trans_eq hy₀_n
    have hR1_le : ‖R₁ (to_m1Y y)‖ ≤ ‖R₁‖ * ‖y‖ :=
      (R₁.le_opNorm _).trans (mul_le_mul_of_nonneg_left hy1_le (norm_nonneg R₁))
    have hR2_le : ‖R₂ (to_m2Y y)‖ ≤ ‖R₂‖ * ‖y‖ :=
      (R₂.le_opNorm _).trans (mul_le_mul_of_nonneg_left hy2_le (norm_nonneg R₂))
    have haux_le : ‖comp_aux y‖ ≤ C_Q * ‖y‖ := by
      have hmj : ‖matchAuxJoin S₁ hM₁‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
      have h1 : ‖comp_aux y‖ ≤ max ‖(R₁ (to_m1Y y)).1‖ ‖(R₂ (to_m2Y y)).1‖ :=
        ((matchAuxJoin S₁ hM₁).le_opNorm ((R₁ (to_m1Y y)).1, (R₂ (to_m2Y y)).1)).trans <|
          (mul_le_mul_of_nonneg_right hmj (norm_nonneg _)).trans_eq (one_mul _)
      have h2 : max ‖(R₁ (to_m1Y y)).1‖ ‖(R₂ (to_m2Y y)).1‖ ≤ N_R * ‖y‖ := by
        refine max_le ?_ ?_
        · exact ((le_max_left _ _).trans hR1_le).trans (mul_le_mul_of_nonneg_right hnr1 (norm_nonneg y))
        · exact ((le_max_left _ _).trans hR2_le).trans (mul_le_mul_of_nonneg_right hnr2 (norm_nonneg y))
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg y)))
    have hW_le : ‖comp_W y‖ ≤ C_Q * ‖y‖ := by
      refine (hnorm_entry (comp_W_raw y)).trans_le ?_
      have h1 : ‖splitW (Q₁_raw (R₁ (to_m1Y y)).2)‖ ≤ C_Q1 * (‖R₁‖ * ‖y‖) :=
        (hQ1_norm _).trans (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hR1_le) hCQ1.le)
      have h2 : ‖splitW (Q₂_raw (R₂ (to_m2Y y)).2)‖ ≤ C_Q2 * (‖R₂‖ * ‖y‖) :=
        (hQ2_norm _).trans (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hR2_le) hCQ2.le)
      have hadd : splitW (comp_W_raw y) = splitW (Q₁_raw (R₁ (to_m1Y y)).2) +
          splitW (Q₂_raw (R₂ (to_m2Y y)).2) := map_add splitW _ _
      calc ‖splitW (comp_W_raw y)‖
          = ‖splitW (Q₁_raw (R₁ (to_m1Y y)).2) + splitW (Q₂_raw (R₂ (to_m2Y y)).2)‖ := congrArg norm hadd
        _ ≤ ‖splitW (Q₁_raw (R₁ (to_m1Y y)).2)‖ + ‖splitW (Q₂_raw (R₂ (to_m2Y y)).2)‖ := norm_add_le _ _
        _ ≤ C_Q1 * (‖R₁‖ * ‖y‖) + C_Q2 * (‖R₂‖ * ‖y‖) := add_le_add h1 h2
        _ ≤ C_Q1 * (N_R * ‖y‖) + C_Q2 * (N_R * ‖y‖) :=
            add_le_add
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hnr1 (norm_nonneg y)) hCQ1.le)
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hnr2 (norm_nonneg y)) hCQ2.le)
        _ = (C_Q1 + C_Q2) * N_R * ‖y‖ := by ring
        _ ≤ C_Q * ‖y‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg y)
    exact max_le haux_le hW_le
  -- 2. Defect bound `‖A₀.comp Q_L - id‖ ≤ 1 / 2`
  let A₀ : Aux (S₁.n₁ + S₁.n₂) × F.transport.W →L[ℝ] F.transport.Y :=
    augmented (F.transport.path 0).1 (F.transport.exit.toLinearMap.comp S₁.L₃)
  have hdefect : ‖A₀.comp Q_L - ContinuousLinearMap.id ℝ F.transport.Y‖ ≤ (1 / 2 : ℝ) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun y => ?_
    let y₀ : F.d₁.glued.Y := F.transport.exit.symm y
    have hy₀_n : ‖splitY y₀‖ = ‖y‖ := hnorm_splitY y
    have hy1_le : ‖to_m1Y y‖ ≤ ‖y‖ := (le_max_left ‖(splitY y₀).1‖ ‖(splitY y₀).2‖).trans_eq hy₀_n
    have hy2_le : ‖to_m2Y y‖ ≤ ‖y‖ := (le_max_right ‖(splitY y₀).1‖ ‖(splitY y₀).2‖).trans_eq hy₀_n
    have hw1_le : ‖(R₁ (to_m1Y y)).2‖ ≤ N_R * ‖y‖ :=
      ((le_max_right _ _).trans ((R₁.le_opNorm _).trans (mul_le_mul_of_nonneg_left hy1_le (norm_nonneg R₁)))).trans
        (mul_le_mul_of_nonneg_right hnr1 (norm_nonneg y))
    have hw2_le : ‖(R₂ (to_m2Y y)).2‖ ≤ N_R * ‖y‖ :=
      ((le_max_right _ _).trans ((R₂.le_opNorm _).trans (mul_le_mul_of_nonneg_left hy2_le (norm_nonneg R₂)))).trans
        (mul_le_mul_of_nonneg_right hnr2 (norm_nonneg y))
    let a₁ := (R₁ (to_m1Y y)).1; let w₁ := (R₁ (to_m1Y y)).2
    let a₂ := (R₂ (to_m2Y y)).1; let w₂ := (R₂ (to_m2Y y)).2
    have hval_eq : A₀ (Q_L y) - y =
        F.transport.exit
          ((F.d₁.glued.op (Q₁_raw w₁) + S₁.L₃ (matchAuxJoin S₁ hM₁ (a₁, 0)) - glueY ((splitY y₀).1, 0)) +
           (F.d₁.glued.op (Q₂_raw w₂) + S₁.L₃ (matchAuxJoin S₁ hM₁ (0, a₂)) - glueY (0, (splitY y₀).2))) := by
      have hp0 : (F.transport.path 0).1 (F.transport.entry (Q₁_raw w₁ + Q₂_raw w₂)) =
          F.transport.exit (F.d₁.glued.op (Q₁_raw w₁ + Q₂_raw w₂)) := by
        have hs := congrArg (fun p : Locus _ _ => p.1 (F.transport.entry (Q₁_raw w₁ + Q₂_raw w₂))) F.transport.path.source
        simpa only [conjugated, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          ContinuousLinearEquiv.symm_apply_apply] using hs
      have hglue_id : glueY ((splitY y₀).1, 0) + glueY (0, (splitY y₀).2) = y₀ := by
        rw [← map_add]
        have hp : ((splitY y₀).1, (0 : m₂.Y)) + ((0 : m₁.Y), (splitY y₀).2) = splitY y₀ :=
          Prod.ext (add_zero _) (zero_add _)
        rw [hp]
        exact congrArg (fun G => G y₀) hglueY_comp
      have hjoin_add : matchAuxJoin S₁ hM₁ (a₁, a₂) =
          matchAuxJoin S₁ hM₁ (a₁, 0) + matchAuxJoin S₁ hM₁ (0, a₂) := by
        rw [← map_add]; congr 1; exact Prod.ext (add_zero a₁).symm (zero_add a₂).symm
      have h1' : A₀ (Q_L y) - y =
          F.transport.exit (S₁.L₃ (matchAuxJoin S₁ hM₁ (a₁, a₂))) +
          F.transport.exit (F.d₁.glued.op (Q₁_raw w₁ + Q₂_raw w₂)) - F.transport.exit y₀ :=
        congrArg₂ (· - ·)
          (congrArg (F.transport.exit (S₁.L₃ (matchAuxJoin S₁ hM₁ (a₁, a₂))) + ·) hp0)
          (F.transport.exit.apply_symm_apply y).symm
      have h2 : F.transport.exit (S₁.L₃ (matchAuxJoin S₁ hM₁ (a₁, a₂))) +
          F.transport.exit (F.d₁.glued.op (Q₁_raw w₁ + Q₂_raw w₂)) - F.transport.exit y₀ =
          F.transport.exit
            ((F.d₁.glued.op (Q₁_raw w₁) + S₁.L₃ (matchAuxJoin S₁ hM₁ (a₁, 0)) - glueY ((splitY y₀).1, 0)) +
             (F.d₁.glued.op (Q₂_raw w₂) + S₁.L₃ (matchAuxJoin S₁ hM₁ (0, a₂)) - glueY (0, (splitY y₀).2))) := by
        rw [← ContinuousLinearEquiv.map_add, ← ContinuousLinearEquiv.map_sub]
        refine congrArg F.transport.exit ?_
        rw [hjoin_add, map_add S₁.L₃, map_add F.d₁.glued.op]
        conv_lhs => rw [← hglue_id]
        abel
      exact h1'.trans h2
    refine (congrArg norm hval_eq).trans_le ?_
    refine (hnorm_exit _).trans_le ?_
    have hd1 := (hQ1_def y₀ a₁ w₁ (hR₁ (to_m1Y y))).trans (mul_le_mul_of_nonneg_left hw1_le hE1_nn)
    have hd2 := (hQ2_def y₀ a₂ w₂ (hR₂ (to_m2Y y))).trans (mul_le_mul_of_nonneg_left hw2_le hE2_nn)
    have hsplit_add : ‖splitY ((F.d₁.glued.op (Q₁_raw w₁) + S₁.L₃ (matchAuxJoin S₁ hM₁ (a₁, 0)) - glueY ((splitY y₀).1, 0)) +
          (F.d₁.glued.op (Q₂_raw w₂) + S₁.L₃ (matchAuxJoin S₁ hM₁ (0, a₂)) - glueY (0, (splitY y₀).2)))‖ ≤
        ‖splitY (F.d₁.glued.op (Q₁_raw w₁) + S₁.L₃ (matchAuxJoin S₁ hM₁ (a₁, 0)) - glueY ((splitY y₀).1, 0))‖ +
        ‖splitY (F.d₁.glued.op (Q₂_raw w₂) + S₁.L₃ (matchAuxJoin S₁ hM₁ (0, a₂)) - glueY (0, (splitY y₀).2))‖ := by
      rw [map_add]; exact norm_add_le _ _
    calc _ ≤ _ := hsplit_add
      _ ≤ E₁ * (N_R * ‖y‖) + E₂ * (N_R * ‖y‖) := add_le_add hd1 hd2
      _ = (E₁ + E₂) * N_R * ‖y‖ := by ring
      _ ≤ (1 / 2 : ℝ) * ‖y‖ := mul_le_mul_of_nonneg_right hE_small (norm_nonneg y)
  -- 3. Neumann-series right inverse `R₀` and contraction bound `pert_small`
  refine Exists.elim (neumann_right_inv A₀ Q_L hdefect) fun R₀ hR₀_all => ?_
  have hR₀_inv := hR₀_all.1
  have hR₀_norm : ‖R₀‖ ≤ C₀ := hR₀_all.2.trans (by rw [hC₀_eq]; exact mul_le_mul_of_nonneg_left hQL_norm two_pos.le)
  refine ⟨R₀, hR₀_inv, hR₀_norm, fun t => ?_⟩
  have hsnd_le : ‖(ContinuousLinearMap.snd ℝ (Aux (S₁.n₁ + S₁.n₂)) F.transport.W).comp R₀‖ ≤ C₀ := by
    refine ContinuousLinearMap.opNorm_le_bound _ hC₀_pos.le fun y => ?_
    exact (le_max_right _ _).trans ((R₀.le_opNorm y).trans (mul_le_mul_of_nonneg_right hR₀_norm (norm_nonneg y)))
  calc ‖((F.transport.path t).1 - (F.transport.path 0).1).comp
          ((ContinuousLinearMap.snd ℝ (Aux (S₁.n₁ + S₁.n₂)) F.transport.W).comp R₀)‖
      ≤ ‖(F.transport.path t).1 - (F.transport.path 0).1‖ *
          ‖(ContinuousLinearMap.snd ℝ (Aux (S₁.n₁ + S₁.n₂)) F.transport.W).comp R₀‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ δ_pert * C₀ := mul_le_mul (hdiff_le t) hsnd_le (norm_nonneg _) hδ_pert_nn
    _ ≤ (1 / 4 : ℝ) := hδ_small

/-- Isolates the single `renormTubeDeformFamily` reduction over completely opaque variables
`(F₀, W', Y', eW, eY)` so callers never trigger `whnf` on `SplitBanach` or `QFactoredDeformFamily`. -/
private theorem build_right_inv_renorm
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {A₁ A₂ : FloerTube q}
    {C₁ : FloerCompactStabilization m₁} {C₂ : FloerCompactStabilization m₂}
    {I : AuxInnerProduct (C₁.n + C₂.n)} {L : ℝ}
    (F₀ : FloerTubeDeformFamily m₁ m₂ A₁ A₂ L)
    {W' Y' : Type}
    [NormedAddCommGroup W'] [NormedSpace ℝ W'] [CompleteSpace W']
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [CompleteSpace Y']
    (eW : F₀.transport.W ≃L[ℝ] W') (eY : F₀.transport.Y ≃L[ℝ] Y')
    (F : FloerTubeDeformFamily m₁ m₂ A₁ A₂ L)
    (hF : F = renormTubeDeformFamily F₀ eW eY)
    (splitW : F₀.d₁.glued.W →L[ℝ] m₁.W × m₂.W)
    (splitY : F₀.d₁.glued.Y →L[ℝ] m₁.Y × m₂.Y)
    (glueY : m₁.Y × m₂.Y →L[ℝ] F₀.d₁.glued.Y)
    (hglueY_comp : glueY.comp splitY = ContinuousLinearMap.id ℝ F₀.d₁.glued.Y)
    (hnorm_eW : ∀ w₀ : F₀.d₁.glued.W, ‖eW (F₀.transport.entry w₀)‖ = ‖splitW w₀‖)
    (hnorm_eY : ∀ y₀ : F₀.d₁.glued.Y, ‖eY (F₀.transport.exit y₀)‖ = ‖splitY y₀‖)
    (R₁ : m₁.Y →L[ℝ] Aux C₁.n × m₁.W)
    (hR₁ : ∀ y₁ : m₁.Y, C₁.L (R₁ y₁).1 + m₁.op (R₁ y₁).2 = y₁)
    (R₂ : m₂.Y →L[ℝ] Aux C₂.n × m₂.W)
    (hR₂ : ∀ y₂ : m₂.Y, C₂.L (R₂ y₂).1 + m₂.op (R₂ y₂).2 = y₂)
    (Q₁_raw : m₁.W →L[ℝ] F₀.d₁.glued.W) (Q₂_raw : m₂.W →L[ℝ] F₀.d₁.glued.W)
    {C_Q1 C_Q2 E₁ E₂ C₀ δ_pert : ℝ}
    (hCQ1 : 0 < C_Q1) (hCQ2 : 0 < C_Q2) (hE1_nn : 0 ≤ E₁) (hE2_nn : 0 ≤ E₂)
    (hC₀_eq : C₀ = 2 * max (‖R₁‖ + ‖R₂‖ + 1) ((C_Q1 + C_Q2) * (‖R₁‖ + ‖R₂‖ + 1)))
    (hQ1_norm : ∀ w₁ : m₁.W, ‖splitW (Q₁_raw w₁)‖ ≤ C_Q1 * ‖w₁‖)
    (hQ2_norm : ∀ w₂ : m₂.W, ‖splitW (Q₂_raw w₂)‖ ≤ C_Q2 * ‖w₂‖)
    (hQ1_def : ∀ (S₁ : FloerStabilization F₀.d₁) (hM₁ : S₁.Matches C₁ C₂ I)
      (y₀ : F₀.d₁.glued.Y) (a₁ : Aux C₁.n) (w₁ : m₁.W),
      C₁.L a₁ + m₁.op w₁ = (splitY y₀).1 →
      ‖splitY (F₀.d₁.glued.op (Q₁_raw w₁) + S₁.L₃ (matchAuxJoin S₁ hM₁ (a₁, 0)) -
        glueY ((splitY y₀).1, 0))‖ ≤ E₁ * ‖w₁‖)
    (hQ2_def : ∀ (S₁ : FloerStabilization F₀.d₁) (hM₁ : S₁.Matches C₁ C₂ I)
      (y₀ : F₀.d₁.glued.Y) (a₂ : Aux C₂.n) (w₂ : m₂.W),
      C₂.L a₂ + m₂.op w₂ = (splitY y₀).2 →
      ‖splitY (F₀.d₁.glued.op (Q₂_raw w₂) + S₁.L₃ (matchAuxJoin S₁ hM₁ (0, a₂)) -
        glueY (0, (splitY y₀).2))‖ ≤ E₂ * ‖w₂‖)
    (hE_small : (E₁ + E₂) * (‖R₁‖ + ‖R₂‖ + 1) ≤ 1 / 2)
    (hδ_pert_nn : 0 ≤ δ_pert)
    (hdiff_le : ∀ t : unitInterval, ‖(F.transport.path t).1 - (F.transport.path 0).1‖ ≤ δ_pert)
    (hδ_small : δ_pert * C₀ ≤ 1 / 4) :
    ∀ (S₁ : FloerStabilization F.d₁), S₁.Matches C₁ C₂ I →
      ∃ R₀ : F.transport.Y →L[ℝ] Aux (S₁.n₁ + S₁.n₂) × F.transport.W,
        (∀ y : F.transport.Y,
          stabilizedValue (F.transport.path 0).1 (F.transport.exit.toLinearMap.comp S₁.L₃) (R₀ y) = y) ∧
        ‖R₀‖ ≤ C₀ ∧
        (∀ t : unitInterval,
          ‖((F.transport.path t).1 - (F.transport.path 0).1).comp
            ((ContinuousLinearMap.snd ℝ (Aux (S₁.n₁ + S₁.n₂)) F.transport.W).comp R₀)‖ ≤ (1 / 4 : ℝ)) := by
  subst hF
  intro S₁ hM₁
  exact build_right_inv_at_L (renormTubeDeformFamily F₀ eW eY)
    splitW splitY glueY hglueY_comp hnorm_eW hnorm_eY
    R₁ hR₁ R₂ hR₂ Q₁_raw Q₂_raw
    hCQ1 hCQ2 hE1_nn hE2_nn hC₀_eq hQ1_norm hQ2_norm S₁ hM₁
    (hQ1_def S₁ hM₁) (hQ2_def S₁ hM₁)
    hE_small hδ_pert_nn hdiff_le hδ_small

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
            (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)])) ∈ G.V_iso)
        (hUq_t2 : tail2Stage m₁ Q₂ (L / 2 - 4)
          (max_le ((le_max_right _ _).trans ((le_max_left _ _).trans hL_tail))
            (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)])) ∈ G.V_iso)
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
             (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)]))).includeData,
           (G.hV_iso _ hUq_t1).choose⟩ - S_q.g.toTrivialization.pull S_q.D xsq‖ < ε_op ∧
         ‖S_q.g.toTrivialization.pull S_q.D ⟨(tail2Stage m₁ Q₂ (L / 2 - 4)
           (max_le ((le_max_right _ _).trans ((le_max_left _ _).trans hL_tail))
             (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)]))).includeData,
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
  have hNR_pos : 0 < N_R := by dsimp [N_R]; linarith only [norm_nonneg R₁, norm_nonneg R₂]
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
  let L_exp : ℝ := max 0 (Real.log (4 * C_cut) / δ + 1)
  let L_min : ℝ := max (2 * (R_stab + 8)) L_exp
  have hLmin_nn : 0 ≤ L_min := le_trans (le_max_left 0 _) (le_max_right _ _)
  refine ⟨C₀, ε_op, L_min, hC₀_pos, hε_pos, hLmin_nn, ?_⟩
  intro L hL_min hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf D hCdiff hsmall
  have hL_stab : R_stab + 4 ≤ L / 2 - 4 := by
    have h1 : 2 * (R_stab + 8) ≤ L := (le_max_left _ _).trans hL_min
    linarith only [h1]
  refine Exists.elim (hP1 L hL_nd hL_R hL_tail hL_stab hUq_def hUq_t1 hUq_t2 qf D) fun Q₁_raw hQ1_all => ?_
  have hQ1_norm := hQ1_all.1
  have hQ1_def := hQ1_all.2
  refine Exists.elim (hP2 L hL_nd hL_R hL_tail hL_stab hUq_def hUq_t1 hUq_t2 qf D) fun Q₂_raw hQ2_all => ?_
  have hQ2_norm := hQ2_all.1
  have hQ2_def := hQ2_all.2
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
  let ε_sum : ℝ :=
    ‖S_q.g.toTrivialization.pull S_q.D xq0 - S_q.g.toTrivialization.pull S_q.D xsq‖ +
    ‖S_q.g.toTrivialization.pull S_q.D xt1 - S_q.g.toTrivialization.pull S_q.D xsq‖ +
    ‖S_q.g.toTrivialization.pull S_q.D xt2 - S_q.g.toTrivialization.pull S_q.D xsq‖
  have hε_sum_nn : 0 ≤ ε_sum := by dsimp [ε_sum]; positivity
  have hε_sum_le : ε_sum ≤ 3 * ε_op := by
    have h1 := hsmall.1 0
    have h2 := hsmall.2.1
    have h3 := hsmall.2.2
    dsimp [ε_sum]; linarith only [h1, h2, h3]
  have hexp_le : C_cut * Real.exp (-δ * L) ≤ 1 / 4 := by
    have hL_exp : Real.log (4 * C_cut) / δ + 1 ≤ L :=
      (le_max_right 0 _).trans ((le_max_right _ _).trans hL_min)
    have h1 : Real.log (4 * C_cut) ≤ δ * L := by
      have := mul_le_mul_of_nonneg_left hL_exp hδ.le
      rw [mul_add, mul_div_cancel₀ _ hδ.ne'] at this
      linarith only [this, hδ]
    have h2 : 4 * C_cut ≤ Real.exp (δ * L) := by
      rw [← Real.exp_log (by positivity : 0 < 4 * C_cut)]
      exact Real.exp_le_exp.2 h1
    have h3 : Real.exp (-δ * L) = (Real.exp (δ * L))⁻¹ := by
      rw [show -δ * L = -(δ * L) by ring, Real.exp_neg]
    rw [h3]
    have h4 : 4 * C_cut * (Real.exp (δ * L))⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv]
      exact (div_le_one (Real.exp_pos _)).2 h2
    linarith only [h4]
  have hCerr_le : C_err * ε_sum ≤ 1 / 4 := by
    have h1 : ε_op ≤ 1 / (12 * C_err) := min_le_left _ _
    have h2 : C_err * (3 * ε_op) ≤ 1 / 4 := by
      have h3 := mul_le_mul_of_nonneg_left (show 3 * ε_op ≤ 3 * (1 / (12 * C_err)) by linarith only [h1]) hCerr_pos.le
      have heq : C_err * (3 * (1 / (12 * C_err))) = 1 / 4 := by field_simp [hCerr_pos.ne']; ring
      linarith only [h3, heq]
    exact (mul_le_mul_of_nonneg_left hε_sum_le hCerr_pos.le).trans h2
  let E₁ : ℝ := C_err1 * ε_sum + C_cut1 * Real.exp (-δ * L)
  let E₂ : ℝ := C_err2 * ε_sum + C_cut2 * Real.exp (-δ * L)
  have hE1_nn : 0 ≤ E₁ := by dsimp [E₁]; positivity
  have hE2_nn : 0 ≤ E₂ := by dsimp [E₂]; positivity
  have hE_small : (E₁ + E₂) * (‖R₁‖ + ‖R₂‖ + 1) ≤ 1 / 2 := by
    have heq : (E₁ + E₂) * (‖R₁‖ + ‖R₂‖ + 1) = C_err * ε_sum + C_cut * Real.exp (-δ * L) := by
      dsimp [E₁, E₂, C_err, C_cut, N_R]; ring
    rw [heq]; linarith only [hCerr_le, hexp_le]
  let δ_pert : ℝ := C_d * (2 * ε_op)
  have hδ_pert_nn : 0 ≤ δ_pert := by dsimp [δ_pert]; positivity
  have hδ_small : δ_pert * C₀ ≤ 1 / 4 := by
    have hε_pert : ε_op ≤ 1 / (8 * C_d * C₀) := min_le_right _ _
    have h1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (show 2 * ε_op ≤ 2 * (1 / (8 * C_d * C₀)) by linarith only [hε_pert]) hCd_pos.le)
      hC₀_pos.le
    have heq : C_d * (2 * (1 / (8 * C_d * C₀))) * C₀ = 1 / 4 := by
      field_simp [hCd_pos.ne', hC₀_pos.ne']; ring
    dsimp [δ_pert]; linarith only [h1, heq]
  have hdiff_F : ∀ t : unitInterval,
      ‖(D.F.transport.path t).1 - (D.F.transport.path 0).1‖ ≤ δ_pert := fun t => by
    have hdiff_t := D.op_diff_le t
    rw [hCdiff] at hdiff_t
    let xq_t : S_q.Uq := ⟨(neckDeformStage P L hL_nd t).includeData, (G.hV_iso _ (hUq_def t)).choose⟩
    have htri_pull : ‖S_q.g.toTrivialization.pull S_q.D xq_t - S_q.g.toTrivialization.pull S_q.D xq0‖ ≤ 2 * ε_op := by
      have hsub : S_q.g.toTrivialization.pull S_q.D xq_t - S_q.g.toTrivialization.pull S_q.D xq0 =
          (S_q.g.toTrivialization.pull S_q.D xq_t - S_q.g.toTrivialization.pull S_q.D xsq) -
          (S_q.g.toTrivialization.pull S_q.D xq0 - S_q.g.toTrivialization.pull S_q.D xsq) := by abel
      rw [hsub]
      have ht1 := hsmall.1 t
      have ht0 := hsmall.1 0
      exact (norm_sub_le _ _).trans (by linarith only [ht1, ht0])
    exact hdiff_t.trans (mul_le_mul (le_max_left _ _) htri_pull (norm_nonneg _) hCd_pos.le)
  exact build_right_inv_renorm qf.F₀ D.eW D.eY D.F D.F_eq
    D.splitW D.splitY D.glueY D.glueY_comp_splitY D.norm_eW D.norm_eY
    R₁ hR₁ R₂ hR₂ Q₁_raw Q₂_raw
    hCQ1 hCQ2 hE1_nn hE2_nn rfl hQ1_norm hQ2_norm
    (fun S₁ hM₁ y₀ a₁ w₁ hsolve => by
      obtain ⟨η₀, hη₀⟩ := qf.F₀.d₁.glued.tgt.isRealization.exists_rep y₀
      have hsy1 := (D.splitY_rep y₀ η₀ hη₀).1
      exact hQ1_def S₁ hM₁ (D.splitY y₀).1 _ hsy1
        (fun z hz => by simp [floerStep_zero_of_le_neg_one (by linarith only [hz] : z 1 + L ≤ -1)])
        a₁ w₁ hsolve)
    (fun S₁ hM₁ y₀ a₂ w₂ hsolve => by
      obtain ⟨η₀, hη₀⟩ := qf.F₀.d₁.glued.tgt.isRealization.exists_rep y₀
      have hsy2 := (D.splitY_rep y₀ η₀ hη₀).2
      exact hQ2_def S₁ hM₁ (D.splitY y₀).2 _ hsy2
        (fun z' hz' => by simp [floerStep_one_of_one_le (by linarith only [hz'] : 1 ≤ z' 1 - L)])
        a₂ w₂ hsolve)
    hE_small hδ_pert_nn hdiff_F hδ_small

end UniformRightInv

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal

end
