import ImplicitAtlas.Specs.Full.EL.FloerGluingTubeIndepCtrlSplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal.RightInvMain
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal.EndpointL2

/-!
# Analytic control for tube-coordinate deformation families (`Basic.lean`)

Proves `ImplicitAtlas.Full.EL.FloerTubeAnalyticControl` (Pardon §C.13.5; [FH93, Prop. 9 & Thm. 10]):
for matching Floer data `(m₁, m₂)`, tubes `(A₁, A₂)` around the intermediate orbit `q`, compactly
supported stabilizations `(C₁, C₂)`, and auxiliary inner product `I`, there exists `L₀` such that
for every `L ≥ L₀` there is a tube deformation family `F : FloerTubeDeformFamily m₁ m₂ A₁ A₂ L`
carrying a `FloerTubeAnalyticBound F S₁ S₂ κ₁ κ₂` (uniform contractive right inverse `R₀` with
`‖(P_t - P_0) ∘ snd ∘ R₀‖ ≤ 1/4` and endpoint `L²` kernel closeness) for every matching glued
stabilization `(S₁, κ₁)` and `(S₂, κ₂)`.

Dispatches:
- `Subsingleton T.E`: directly handled by `proved_subsingleton` (`LinearAlgebra.lean`).
- `Nontrivial T.E`: assembles `ConstOrbitSetup`, `FixedGluingConstants`, `GluedSplitData`,
  `exists_uniform_right_inv`, `exists_uniform_l2_bounds`, `exists_preglue_norm_bound`,
  `exists_preglue_defect_small`, `L3.proved`, `L2Lower.proved`, and `assemble_analytic_bound`.
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 250000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal

open Filter Topology
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Geom
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear

/-- Continuity of `a ↦ pull S_q.D a` at `constOrbitStage m₁ A₁` produces a `FloerStage.standard`
neighborhood `V ⊆ G.V_iso` on which `‖pull S_q.D x - pull S_q.D xsq‖ < r`. -/
private theorem exists_op_close_nhds
    {T : FloerTarget} {p q r_end : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r_end k δ}
    {A₁ : FloerTube q} (S_q : ConstOrbitSetup m₁ A₁)
    (G : FixedGluingConstants m₁ m₂ A₁ S_q) {r : ℝ} (hr : 0 < r) :
    ∃ (V : Set (FloerStage T q q k δ 0)) (hV_nhds : V ∈ @nhds _ (FloerStage.standard T q q k δ 0) (constOrbitStage m₁ A₁))
      (hsub : V ⊆ G.V_iso),
      ∀ (a : FloerStage T q q k δ 0) (ha : a ∈ V),
        ‖S_q.g.toTrivialization.pull S_q.D ⟨a.includeData, (G.hV_iso a (hsub ha)).choose⟩ -
          S_q.g.toTrivialization.pull S_q.D ⟨S_q.sq.includeData, S_q.hsq_Uq⟩‖ < r := by
  letI : TopologicalSpace (FloerParameterFiber T q q k δ) := FloerOperatorTopology T q q k δ
  letI : TopologicalSpace (FloerStage T q q k δ 0) := FloerStage.standard T q q k δ 0
  let xsq : S_q.Uq := ⟨S_q.sq.includeData, S_q.hsq_Uq⟩
  let W_op : Set S_q.Uq :=
    (fun x : S_q.Uq => S_q.g.toTrivialization.pull S_q.D x) ⁻¹'
      Metric.ball (S_q.g.toTrivialization.pull S_q.D xsq) r
  have hW_open : IsOpen W_op := Metric.isOpen_ball.preimage S_q.hcont
  have hxsq_W : xsq ∈ W_op := Metric.mem_ball_self hr
  obtain ⟨U_op, hU_open, hU_eq⟩ := isOpen_induced_iff.1 hW_open
  have hU_mem : S_q.sq.includeData ∈ U_op := by
    have : xsq ∈ Subtype.val ⁻¹' U_op := by rw [hU_eq]; exact hxsq_W
    exact this
  have hinc_cont : Continuous (fun a : FloerStage T q q k δ 0 => a.includeData) :=
    FloerStage.continuous_includeData
  let V : Set (FloerStage T q q k δ 0) := G.V_iso ∩ (fun a : FloerStage T q q k δ 0 => a.includeData) ⁻¹' U_op
  have hV_nhds : V ∈ 𝓝 (constOrbitStage m₁ A₁) := by
    rw [← S_q.sq_eq]
    exact Filter.inter_mem G.hV_iso_nhds ((hU_open.preimage hinc_cont).mem_nhds hU_mem)
  refine ⟨V, hV_nhds, Set.inter_subset_left, fun a ha => ?_⟩
  have hmem_W : (⟨a.includeData, (G.hV_iso a ha.1).choose⟩ : S_q.Uq) ∈ W_op := by
    rw [← hU_eq]; exact ha.2
  simpa [W_op, Metric.mem_ball, dist_eq_norm] using hmem_W

/-- Main theorem for card `XT3_FA2_HOFER_GLUE_INDEP_TUBE_CTRL_ANAL`:
existence of tube deformation families equipped with uniform contractive right inverses and
endpoint `L²` kernel closeness at all sufficiently large neck lengths. -/
theorem proved : FloerTubeAnalyticControl := by
  intro T p q r k δ m₁ m₂ hm A₁ A₂ C₁ C₂ I
  by_cases hE : Subsingleton T.E
  · exact proved_subsingleton hE m₁ m₂ hm A₁ A₂ C₁ C₂ I
  -- 1. Build fixed `L`-independent setups and constants
  obtain ⟨S_q⟩ := exists_constOrbitSetup m₁ A₁
  obtain ⟨G⟩ := exists_fixedGluingConstants m₁ m₂ A₁ S_q
  obtain ⟨P⟩ := exists_tubeDeformThreshold m₁ m₂ A₁ A₂
  obtain ⟨Q₁⟩ := exists_endTailThreshold m₁ A₁
  obtain ⟨Q₂⟩ := exists_posEndTailThreshold m₂ A₁
  obtain ⟨M_cut, hM_cut, hglued⟩ := exists_gluedSplitData m₁ m₂ hm A₁ A₂ S_q G P Q₁ Q₂
  obtain ⟨C₀, ε_op, L_inv, hC₀, hε_op, hL_inv_nn, hRinv⟩ :=
    exists_uniform_right_inv m₁ m₂ hm A₁ A₂ C₁ C₂ I S_q G P Q₁ Q₂ M_cut hM_cut
  obtain ⟨C_L2, L_met, hCL2, hL_met_min, hl2_bds⟩ :=
    exists_uniform_l2_bounds m₁ m₂ hm A₁ A₂ C₁ C₂ I S_q G P Q₁ Q₂ M_cut hM_cut
  obtain ⟨C_g, hCg, hpre_norm⟩ :=
    exists_preglue_norm_bound m₁ m₂ hm A₁ A₂ C₁ C₂ S_q G P Q₁ Q₂
  -- 2. Upstream thresholds from `L3.proved` and `L2Lower.proved` (for both `A₁` and `A₂`)
  obtain ⟨L_L3, hL_L3⟩ := L3.proved m₁ m₂ hm A₁ A₂ C₁ C₂ I
  obtain ⟨c₁, L_low1, hc₁, hlow1⟩ := L2Lower.proved m₁ m₂ hm A₁ C₁ C₂ I
  obtain ⟨c₂, L_low2, hc₂, hlow2⟩ := L2Lower.proved m₁ m₂ hm A₂ C₁ C₂ I
  let c₀ : ℝ := min (Real.sqrt c₁) (Real.sqrt c₂)
  have hc₀ : 0 < c₀ := lt_min (Real.sqrt_pos.2 hc₁) (Real.sqrt_pos.2 hc₂)
  -- 3. Choose fixed small analytic tolerances `η₀ > 0` and `δ_op > 0`
  have hCdiff_pos : 0 < opDiffConst G M_cut := by
    unfold opDiffConst axisMultConst
    have h00_k : (0, 0) ∈ chartMultiIndices k := by
      simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      have := m₁.stage.small.1; omega
    have h00_k1 : (0, 0) ∈ chartMultiIndices (k - 1) := by
      simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      have := m₁.stage.small.1; omega
    have hck : (0 : ℝ) < ((chartMultiIndices k).card : ℝ) := Nat.cast_pos.2 (Finset.card_pos.2 ⟨_, h00_k⟩)
    have hck1 : (0 : ℝ) < ((chartMultiIndices (k - 1)).card : ℝ) := Nat.cast_pos.2 (Finset.card_pos.2 ⟨_, h00_k1⟩)
    have hCeq : 0 < G.C_eq := by linarith only [G.hC_eq_pos]
    have hCa0 : 0 < G.C_a₀ := by linarith only [G.hC_a₀_pos]
    have hCiso : 0 < G.C_iso := G.hC_iso_pos
    positivity
  let η₀ : ℝ := min (1 / C₀) (c₀ / (24 * C_L2 * C₀))
  have hη₀_pos : 0 < η₀ := lt_min (div_pos one_pos hC₀) (div_pos hc₀ (by positivity))
  let δ_op : ℝ := min (c₀ / (24 * C_L2 * C₀ * (C_g + 1))) (c₀ / (32 * C_L2 * C₀ * (C_g + 1)))
  have hδop_pos : 0 < δ_op := lt_min (div_pos hc₀ (by positivity)) (div_pos hc₀ (by positivity))
  have hsmall1 : 2 * C_L2 * ((4 / 3 : ℝ) * C₀) * (η₀ + δ_op * C_g) ≤ c₀ / 4 := by
    have h1 : C_L2 * C₀ * η₀ ≤ c₀ / 24 := by
      have := mul_le_mul_of_nonneg_left (min_le_right (1 / C₀) (c₀ / (24 * C_L2 * C₀))) (mul_nonneg hCL2.le hC₀.le)
      have heq : C_L2 * C₀ * (c₀ / (24 * C_L2 * C₀)) = c₀ / 24 := by field_simp [hCL2.ne', hC₀.ne']; ring
      linarith
    have h2 : C_L2 * C₀ * (δ_op * C_g) ≤ c₀ / 24 := by
      have hle : δ_op * C_g ≤ c₀ / (24 * C_L2 * C₀ * (C_g + 1)) * (C_g + 1) :=
        mul_le_mul (min_le_left _ _) (by linarith) hCg.le (by positivity)
      have heq : C_L2 * C₀ * (c₀ / (24 * C_L2 * C₀ * (C_g + 1)) * (C_g + 1)) = c₀ / 24 := by
        field_simp [hCL2.ne', hC₀.ne', show C_g + 1 ≠ 0 by linarith]; ring
      have := mul_le_mul_of_nonneg_left hle (mul_nonneg hCL2.le hC₀.le)
      linarith
    have hmul : 2 * C_L2 * ((4 / 3 : ℝ) * C₀) * (η₀ + δ_op * C_g) =
        (8 / 3 : ℝ) * (C_L2 * C₀ * η₀) + (8 / 3 : ℝ) * (C_L2 * C₀ * (δ_op * C_g)) := by ring
    linarith
  have hsmall2 : (Real.sqrt 3 * C_L2 * C₀ * η₀) +
      (2 * C_L2 * ((4 / 3 : ℝ) * C₀) * (η₀ + δ_op * C_g)) +
      (2 * C_L2 * C₀ * ((4 / 3 : ℝ) * δ_op * (2 * (C_g + C₀ * η₀)))) < (3 / 4 : ℝ) * c₀ := by
    have h1 : C_L2 * C₀ * η₀ ≤ c₀ / 24 := by
      have := mul_le_mul_of_nonneg_left (min_le_right (1 / C₀) (c₀ / (24 * C_L2 * C₀))) (mul_nonneg hCL2.le hC₀.le)
      have heq : C_L2 * C₀ * (c₀ / (24 * C_L2 * C₀)) = c₀ / 24 := by field_simp [hCL2.ne', hC₀.ne']; ring
      linarith
    have hrt3 : Real.sqrt 3 ≤ 2 := by
      rw [Real.sqrt_le_iff]; norm_num
    have ht1 : Real.sqrt 3 * C_L2 * C₀ * η₀ ≤ c₀ / 12 := by
      have : Real.sqrt 3 * C_L2 * C₀ * η₀ = Real.sqrt 3 * (C_L2 * C₀ * η₀) := by ring
      rw [this]
      calc Real.sqrt 3 * (C_L2 * C₀ * η₀) ≤ 2 * (c₀ / 24) :=
            mul_le_mul hrt3 h1 (by positivity) (by norm_num)
        _ = c₀ / 12 := by ring
    have hC0η : C₀ * η₀ ≤ 1 := by
      have := mul_le_mul_of_nonneg_left (min_le_left (1 / C₀) (c₀ / (24 * C_L2 * C₀))) hC₀.le
      rwa [mul_one_div_cancel hC₀.ne'] at this
    have ht3 : 2 * C_L2 * C₀ * ((4 / 3 : ℝ) * δ_op * (2 * (C_g + C₀ * η₀))) ≤ c₀ / 6 := by
      have hδle : δ_op ≤ c₀ / (32 * C_L2 * C₀ * (C_g + 1)) := min_le_right _ _
      have hprod : δ_op * (C_g + C₀ * η₀) ≤ c₀ / (32 * C_L2 * C₀ * (C_g + 1)) * (C_g + 1) :=
        mul_le_mul hδle (by linarith) (by positivity) (by positivity)
      have heq : (16 / 3 : ℝ) * (C_L2 * C₀ * (c₀ / (32 * C_L2 * C₀ * (C_g + 1)) * (C_g + 1))) = c₀ / 6 := by
        field_simp [hCL2.ne', hC₀.ne', show C_g + 1 ≠ 0 by linarith]; ring
      have hrew : 2 * C_L2 * C₀ * ((4 / 3 : ℝ) * δ_op * (2 * (C_g + C₀ * η₀))) =
          (16 / 3 : ℝ) * (C_L2 * C₀ * (δ_op * (C_g + C₀ * η₀))) := by ring
      rw [hrew]
      have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod (mul_nonneg hCL2.le hC₀.le)) (by norm_num : (0 : ℝ) ≤ 16 / 3)
      linarith
    linarith
  -- 4. Neighborhood `V_small ⊆ G.V_iso` where `‖pull S_q.D x - pull S_q.D xsq‖ < r_op`
  let r_op : ℝ := min (ε_op / 3) (δ_op / (2 * opDiffConst G M_cut))
  have hr_op : 0 < r_op := lt_min (div_pos hε_op (by norm_num)) (div_pos hδop_pos (by positivity))
  obtain ⟨V_op, hV_op_nhds, hV_op_sub, hV_op_bd⟩ := exists_op_close_nhds S_q G hr_op
  obtain ⟨L_def, hL_def_min, hpre_def⟩ :=
    exists_preglue_defect_small m₁ m₂ hm A₁ A₂ C₁ C₂ I S_q G P Q₁ Q₂ hη₀_pos
  obtain ⟨L_nd_op, hL_nd_op_min, hL_nd_op⟩ := neckDeformStage_eventually_mem_nhds P hV_op_nhds
  obtain ⟨R_t1, hR_t1_min, hR_t1⟩ := tail1Stage_eventually_mem_nhds Q₁ hV_op_nhds
  obtain ⟨R_t2, hR_t2_min, hR_t2⟩ := tail2Stage_eventually_mem_nhds m₁ Q₂ hV_op_nhds
  -- 5. Combine all lower bounds into a single threshold `L₀`!
  let L_geom : ℝ := max (2 * ((max m₁.R m₂.R : ℝ) + 4))
    (2 * (max (max Q₁.N Q₂.N) (G.M_all + 8) + 4))
  let L_tails : ℝ := 2 * (max R_t1 R_t2 + 4)
  let L₀ : ℝ := max (max (max L_nd_op L_geom) (max L_tails L_inv))
    (max (max L_met L_def) (max L_L3 (max L_low1 L_low2)))
  refine ⟨L₀, fun L hL => ?_⟩
  have hL_nd_op_le : L_nd_op ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hL))
  have hL_nd : neckDeformMinL P ≤ L := hL_nd_op_min.trans hL_nd_op_le
  have hL_geom : L_geom ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans hL))
  have hL_R : (max m₁.R m₂.R : ℝ) ≤ L / 2 - 4 := by
    have := (le_max_left _ _).trans hL_geom; linarith
  have hL_tail : max (max Q₁.N Q₂.N) (G.M_all + 8) ≤ L / 2 - 4 := by
    have := (le_max_right _ _).trans hL_geom; linarith
  have hL_tails : L_tails ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hL))
  have hL_inv : L_inv ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hL))
  have hL_met : L_met ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hL))
  have hL_def : L_def ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hL))
  have hL_L3_le : L_L3 ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hL))
  have hL_low1 : L_low1 ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hL)))
  have hL_low2 : L_low2 ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hL)))
  have hRt1_le : R_t1 ≤ L / 2 - 4 := by dsimp [L_tails] at hL_tails; linarith only [hL_tails, le_max_left R_t1 R_t2]
  have hRt2_le : R_t2 ≤ L / 2 - 4 := by dsimp [L_tails] at hL_tails; linarith only [hL_tails, le_max_right R_t1 R_t2]
  have hR_t1_ok : max Q₁.N 1 ≤ L / 2 - 4 :=
    max_le ((le_max_left _ _).trans ((le_max_left _ _).trans hL_tail))
      (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)])
  have hR_t2_ok : max Q₂.N 1 ≤ L / 2 - 4 :=
    max_le ((le_max_right _ _).trans ((le_max_left _ _).trans hL_tail))
      (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)])
  have hV_def : ∀ τ : unitInterval, neckDeformStage P L hL_nd τ ∈ V_op :=
    fun τ => hL_nd_op L hL_nd hL_nd_op_le τ
  have hV_t1 : tail1Stage Q₁ (L / 2 - 4) hR_t1_ok ∈ V_op :=
    hR_t1 (L / 2 - 4) hR_t1_ok hRt1_le
  have hV_t2 : tail2Stage m₁ Q₂ (L / 2 - 4) hR_t2_ok ∈ V_op :=
    hR_t2 (L / 2 - 4) hR_t2_ok hRt2_le
  have hUq_def : ∀ τ : unitInterval, neckDeformStage P L hL_nd τ ∈ G.V_iso :=
    fun τ => hV_op_sub (hV_def τ)
  have hUq_t1 : tail1Stage Q₁ (L / 2 - 4) hR_t1_ok ∈ G.V_iso := hV_op_sub hV_t1
  have hUq_t2 : tail2Stage m₁ Q₂ (L / 2 - 4) hR_t2_ok ∈ G.V_iso := hV_op_sub hV_t2
  have hL_R2 : (max m₁.R m₂.R : ℝ) + 2 ≤ L := by
    have : (0 : ℝ) ≤ max m₁.R m₂.R := by positivity
    linarith
  refine Nonempty.elim (exists_qFactoredDeformFamily m₁ m₂ hm A₁ A₂ S_q P L hL_nd hL_R2
    (fun τ => (G.hV_iso _ (hUq_def τ)).choose)) fun qf => ?_
  refine Exists.elim (hglued L hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf) fun D hD_all => ?_
  have hD_diff := hD_all.1
  have hD_res := hD_all.2
  refine ⟨D.F, fun S₁ S₂ κ₁ κ₂ hM₁ hG₁ hM₂ hG₂ => ?_⟩
  -- Verify small operator-distance hypotheses for `hRinv` and `hδop_bd`!
  have hPull_small : ∀ τ : unitInterval,
      ‖S_q.g.toTrivialization.pull S_q.D ⟨(neckDeformStage P L hL_nd τ).includeData, (G.hV_iso _ (hUq_def τ)).choose⟩ -
        S_q.g.toTrivialization.pull S_q.D ⟨S_q.sq.includeData, S_q.hsq_Uq⟩‖ < r_op :=
    fun τ => hV_op_bd _ (hV_def τ)
  have hPull_t1 : ‖S_q.g.toTrivialization.pull S_q.D ⟨(tail1Stage Q₁ (L / 2 - 4) hR_t1_ok).includeData, (G.hV_iso _ hUq_t1).choose⟩ -
      S_q.g.toTrivialization.pull S_q.D ⟨S_q.sq.includeData, S_q.hsq_Uq⟩‖ < r_op :=
    hV_op_bd _ hV_t1
  have hPull_t2 : ‖S_q.g.toTrivialization.pull S_q.D ⟨(tail2Stage m₁ Q₂ (L / 2 - 4) hR_t2_ok).includeData, (G.hV_iso _ hUq_t2).choose⟩ -
      S_q.g.toTrivialization.pull S_q.D ⟨S_q.sq.includeData, S_q.hsq_Uq⟩‖ < r_op :=
    hV_op_bd _ hV_t2
  have hr_lt_ε : r_op < ε_op := by
    have hr3 : r_op ≤ ε_op / 3 := min_le_left _ _
    linarith
  have hε_tau : ∀ τ : unitInterval,
      ‖S_q.g.toTrivialization.pull S_q.D ⟨(neckDeformStage P L hL_nd τ).includeData, (G.hV_iso _ (hUq_def τ)).choose⟩ -
        S_q.g.toTrivialization.pull S_q.D ⟨(neckDeformStage P L hL_nd 0).includeData, (G.hV_iso _ (hUq_def 0)).choose⟩‖ ≤
      min ε_op (δ_op / opDiffConst G M_cut) := fun τ => by
    have htri : ‖S_q.g.toTrivialization.pull S_q.D ⟨(neckDeformStage P L hL_nd τ).includeData, (G.hV_iso _ (hUq_def τ)).choose⟩ -
        S_q.g.toTrivialization.pull S_q.D ⟨(neckDeformStage P L hL_nd 0).includeData, (G.hV_iso _ (hUq_def 0)).choose⟩‖ ≤
        ‖S_q.g.toTrivialization.pull S_q.D ⟨(neckDeformStage P L hL_nd τ).includeData, (G.hV_iso _ (hUq_def τ)).choose⟩ -
          S_q.g.toTrivialization.pull S_q.D ⟨S_q.sq.includeData, S_q.hsq_Uq⟩‖ +
        ‖S_q.g.toTrivialization.pull S_q.D ⟨(neckDeformStage P L hL_nd 0).includeData, (G.hV_iso _ (hUq_def 0)).choose⟩ -
          S_q.g.toTrivialization.pull S_q.D ⟨S_q.sq.includeData, S_q.hsq_Uq⟩‖ := by
      have heq := norm_sub_le
        (S_q.g.toTrivialization.pull S_q.D ⟨(neckDeformStage P L hL_nd τ).includeData, (G.hV_iso _ (hUq_def τ)).choose⟩ -
          S_q.g.toTrivialization.pull S_q.D ⟨S_q.sq.includeData, S_q.hsq_Uq⟩)
        (S_q.g.toTrivialization.pull S_q.D ⟨(neckDeformStage P L hL_nd 0).includeData, (G.hV_iso _ (hUq_def 0)).choose⟩ -
          S_q.g.toTrivialization.pull S_q.D ⟨S_q.sq.includeData, S_q.hsq_Uq⟩)
      simpa only [sub_sub_sub_cancel_right] using heq
    have hlt2r : _ < 2 * r_op :=
      (lt_of_le_of_lt htri (add_lt_add (hPull_small τ) (hPull_small 0))).trans_eq (by ring)
    refine le_min ?_ ?_
    · have := min_le_left (ε_op / 3) (δ_op / (2 * opDiffConst G M_cut)); linarith
    · have hle : r_op ≤ δ_op / (2 * opDiffConst G M_cut) := min_le_right _ _
      have heq : 2 * (δ_op / (2 * opDiffConst G M_cut)) = δ_op / opDiffConst G M_cut := by
        field_simp [hCdiff_pos.ne']; ring
      linarith
  refine Exists.elim
    (hRinv L hL_inv hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf D hD_diff
      ⟨fun τ => (hPull_small τ).trans hr_lt_ε, hPull_t1.trans hr_lt_ε, hPull_t2.trans hr_lt_ε⟩ S₁ hM₁)
    fun R₀ hR₀_all => ?_
  have hR₀_inv := hR₀_all.1
  have hR₀_norm := hR₀_all.2.1
  have hpert := hR₀_all.2.2
  have hδop_bd : ‖(D.F.transport.path 1).1 - (D.F.transport.path 0).1‖ ≤ δ_op := by
    have h1 := D.op_diff_le 1
    rw [hD_diff] at h1
    have h2 := (hε_tau 1).trans (min_le_right _ _)
    calc ‖(D.F.transport.path 1).1 - (D.F.transport.path 0).1‖
        ≤ opDiffConst G M_cut * (δ_op / opDiffConst G M_cut) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 hCdiff_pos.le)
      _ = δ_op := mul_div_cancel₀ δ_op hCdiff_pos.ne'
  have hL3 := hL_L3 L hL_L3_le D.F S₁ S₂ hM₁ hM₂
  have hl2 := hl2_bds L hL_met hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf D hD_res
  exact assemble_analytic_bound D.F S₁ S₂ κ₁ κ₂ hM₁ hG₁ hM₂ hG₂ hL3 R₀ hR₀_inv hpert
    hC₀ hCL2 hCg hc₀ hη₀_pos.le hδop_pos.le hR₀_norm hδop_bd
    (preglue_match D)
    (fun a w => (hl2 a w).1)
    (fun a w => (hl2 a w).2.1)
    (fun a w => (hl2 a w).2.2)
    (fun e he x => by
      have h1 := hlow1 L D.F.d₁ D.F.preglue₁ D.F.l2Full₁ hL_low1 e he x
      have hc : c₀ ^ 2 ≤ c₁ := by
        have hle : c₀ ≤ Real.sqrt c₁ := min_le_left _ _
        calc c₀ ^ 2 ≤ (Real.sqrt c₁) ^ 2 := pow_le_pow_left₀ hc₀.le hle 2
          _ = c₁ := Real.sq_sqrt hc₁.le
      calc (c₀ * ‖x‖) ^ 2 = c₀ ^ 2 * ‖x‖ ^ 2 := by ring
        _ ≤ c₁ * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
        _ ≤ gluedL2NormSq D.F.d₁ D.F.l2Full₁ I (D.F.d₁.preglueKernel e C₁.L C₂.L x) := h1)
    (fun e he x => by
      have h2 := hlow2 L D.F.d₂ D.F.preglue₂ D.F.l2Full₂ hL_low2 e he x
      have hc : c₀ ^ 2 ≤ c₂ := by
        have hle : c₀ ≤ Real.sqrt c₂ := min_le_right _ _
        calc c₀ ^ 2 ≤ (Real.sqrt c₂) ^ 2 := pow_le_pow_left₀ hc₀.le hle 2
          _ = c₂ := Real.sq_sqrt hc₂.le
      calc (c₀ * ‖x‖) ^ 2 = c₀ ^ 2 * ‖x‖ ^ 2 := by ring
        _ ≤ c₂ * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
        _ ≤ gluedL2NormSq D.F.d₂ D.F.l2Full₂ I (D.F.d₂.preglueKernel e C₁.L C₂.L x) := h2)
    (fun e he x => hpre_norm L hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf D e he x)
    (fun x => hpre_def L hL_def hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf D S₁ hM₁ x)
    hsmall1 hsmall2

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal

end
