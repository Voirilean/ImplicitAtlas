import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Embed
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Ambient
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal.RightInvMain
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Reference
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Couple
noncomputable section
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 300000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal
open MeasureTheory Set Filter Topology
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Geom
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Neck
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
open ImplicitAtlas.Full.EL.FamilyDet
open scoped ENNReal ContDiff Manifold
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear
variable {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {X : Branch m₁} {Y : Branch m₂}
    {a : unitInterval} {B : Band T} {R : FloerRealTransport T}

/-- All estimates are in the coordinates of one reference family. -/
def Prepared (B : Band T) (R : FloerRealTransport T) (A : FloerTube q) (a : unitInterval)
    (X : Branch m₁) (Y : Branch m₂) (I : AuxInnerProduct (X.C.n + Y.C.n)) (ε L : ℝ) : Prop :=
  ∃ (F : FloerTubeDeformFamily m₁ m₂ A A L) (S : FloerStabilization F.d₁)
    (h : S.Matches X.C Y.C I), ∃ Q c C U V ρ,
    Allows c C U V (max ‖X.Q‖ ‖Y.Q‖) ε ρ ∧ Reference X Y I F h Q c C U V ε ∧
      Follow B R X.toTrack Y.toTrack a ε ρ F

/-- Choose the closeness scale before the moving endpoints. The reference
estimates use the constant-tube case of the constructions in
ChoiceIndep.Tube.Ctrl.Anal.Basic. -/
theorem prepare (hlin : FloerGluingLinear) (hm : m₁.stage.path.matches m₂.stage.path)
    (H : Pair B R X.toTrack Y.toTrack a)
    (A : FloerTube q) (I : AuxInnerProduct (X.C.n + Y.C.n)) :
    ∃ ε : ℝ, 0 < ε ∧ X.Small ε ∧ Y.Small ε ∧
      ∀ᶠ L : ℝ in atTop, Prepared B R A a X Y I ε L := by
  let C₁ := X.C
  let C₂ := Y.C
  obtain ⟨S_q,hR⟩ := common_setup H.hR m₁ A
  obtain ⟨G⟩ := exists_fixedGluingConstants m₁ m₂ A S_q
  obtain ⟨P⟩ := exists_tubeDeformThreshold m₁ m₂ A A
  obtain ⟨Q₁⟩ := exists_endTailThreshold m₁ A
  obtain ⟨Q₂⟩ := exists_posEndTailThreshold m₂ A
  obtain ⟨M_cut, hM_cut, hglued⟩ := exists_gluedSplitData m₁ m₂ hm A A S_q G P Q₁ Q₂
  obtain ⟨C₀, ε_op, L_inv, hC₀, hε_op, _, hRinv⟩ :=
    exists_uniform_right_inv m₁ m₂ hm A A C₁ C₂ I S_q G P Q₁ Q₂ M_cut hM_cut
  obtain ⟨C_L2, L_met, hCL2, _, hl2_bds⟩ :=
    exists_uniform_l2_bounds m₁ m₂ hm A A C₁ C₂ I S_q G P Q₁ Q₂ M_cut hM_cut
  obtain ⟨C_g, hCg, hpre_norm⟩ :=
    exists_ambient_bound m₁ m₂ hm A A C₁ C₂ S_q G P Q₁ Q₂
  obtain ⟨M, hM, hembed⟩ := exists_embed_bound m₁ m₂ hm A A S_q G P Q₁ Q₂
  obtain ⟨M₁,hM₁,hp⟩ := outer_pos_bound m₁
  obtain ⟨M₂,hM₂,hn⟩ := outer_neg_bound m₂
  obtain ⟨c₁, L_low, hc₁, hlow⟩ := L2Lower.proved m₁ m₂ hm A C₁ C₂ I
  obtain ⟨L_lin,h_lin⟩ := hlin m₁ m₂ hm A C₁ C₂ I
  let c₀ := Real.sqrt c₁
  let K := 2 * G.C_a₀ * Real.exp (δ * G.a₀) * G.C_iso * G.C_eq * axisMultConst k M_cut
  let J := max M₁ M₂ + M * K
  obtain ⟨ε,ha⟩ := exists_allows (Real.sqrt_pos.2 hc₁) hCL2.le hCg.le hC₀.le (max ‖X.Q‖ ‖Y.Q‖) J
  have he := ha.hε
  refine ⟨ε,he,(mul_le_mul_of_nonneg_left (le_max_left _ _) he.le).trans ha.hb,
    (mul_le_mul_of_nonneg_left (le_max_right _ _) he.le).trans ha.hb,?_⟩
  obtain ⟨V₀,hV₀,hb⟩ := S_q.op_diff_small hε_op
  let V_op := G.V_iso ∩ V₀
  have hV_op_nhds : V_op ∈ @nhds _ (FloerStage.standard T q q k δ 0) (constOrbitStage m₁ A) := by
    rw [← S_q.sq_eq]
    exact Filter.inter_mem G.hV_iso_nhds hV₀
  obtain ⟨L_def, _, hpre_def⟩ :=
    exists_preglue_defect_small m₁ m₂ hm A A C₁ C₂ I S_q G P Q₁ Q₂ he
  obtain ⟨L_nd_op, hL_nd_op_min, hL_nd_op⟩ := neckDeformStage_eventually_mem_nhds P hV_op_nhds
  obtain ⟨R_t1, _, hR_t1⟩ := tail1Stage_eventually_mem_nhds Q₁ hV_op_nhds
  obtain ⟨R_t2, _, hR_t2⟩ := tail2Stage_eventually_mem_nhds m₁ Q₂ hV_op_nhds
  let L_geom : ℝ := max (2 * ((max m₁.R m₂.R : ℝ) + 4))
    (2 * (max (max Q₁.N Q₂.N) (G.M_all + 8) + 4))
  let L_tails : ℝ := 2 * (max R_t1 R_t2 + 4)
  filter_upwards [eventually_ge_atTop L_nd_op,eventually_ge_atTop L_geom,
    eventually_ge_atTop L_tails,eventually_ge_atTop L_inv,eventually_ge_atTop L_met,
    eventually_ge_atTop L_def,eventually_ge_atTop L_low,eventually_ge_atTop L_lin,
    H.short_stages S_q he] with L hL_nd_op_le hL_geom hL_tails hL_inv hL_met hL_def hL_low hL_lin hshort
  have hL_nd : neckDeformMinL P ≤ L := hL_nd_op_min.trans hL_nd_op_le
  have hL_R : (max m₁.R m₂.R : ℝ) ≤ L / 2 - 4 := by
    have := (le_max_left _ _).trans hL_geom; linarith
  have hL_tail : max (max Q₁.N Q₂.N) (G.M_all + 8) ≤ L / 2 - 4 := by
    have := (le_max_right _ _).trans hL_geom; linarith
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
    fun τ => (hV_def τ).1
  have hUq_t1 := hV_t1.1
  have hUq_t2 := hV_t2.1
  have hL_R2 : (max m₁.R m₂.R : ℝ) + 2 ≤ L := by
    have : (0 : ℝ) ≤ max m₁.R m₂.R := by positivity
    linarith
  refine Nonempty.elim (exists_qFactoredDeformFamily m₁ m₂ hm A A S_q P L hL_nd hL_R2
    (fun τ => (G.hV_iso _ (hUq_def τ)).choose)) fun qf => ?_
  refine Exists.elim (hglued L hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf) fun D hD_all => ?_
  have hD_diff := hD_all.1
  have hD_res := hD_all.2
  obtain ⟨S,_,hS,_⟩ := h_lin L D.F.d₁ D.F.preglue₁ D.F.l2Full₁ hL_lin
  obtain ⟨Q,hQ,hqn,_⟩ := hRinv L hL_inv hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf D hD_diff
    ⟨fun τ => (hb _ (hV_def τ).2).choose_spec,(hb _ hV_t1.2).choose_spec,
      (hb _ hV_t2.2).choose_spec⟩ S hS
  have hl2 := hl2_bds L hL_met hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf D hD_res
  let e := fixedJoin (F := D.F) (X := X) (Y := Y) hS
  have he' := fixedJoin_apply (F := D.F) (X := X) (Y := Y) hS
  have hlower : ∀ x : X.K × Y.K, (c₀ * ‖x‖)^2 ≤
      gluedL2NormSq D.F.d₁ D.F.l2Full₁ I (D.F.d₁.preglueKernel e C₁.L C₂.L x) := by
    intro x
    rw [mul_pow,show c₀ ^ 2 = c₁ from Real.sq_sqrt hc₁.le]
    exact hlow L D.F.d₁ D.F.preglue₁ D.F.l2Full₁ hL_low e he' x
  obtain ⟨Q',hr⟩ := reference_of_estimates (X := X) (Y := Y) (F := D.F) (U := C_g) (ε := ε)
    (C := C_L2) hS Q hQ hqn (fun a w => (hl2 a w).1) hlower
    (hpre_norm L hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf D e he')
    (hpre_def L hL_def hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf D S hS)
  refine ⟨D.F,S,hS,Q',c₀,C_L2,C_g,C₀,J*ε,ha,hr,?_⟩
  have hf := follow_of_split D H hR hM₁.le hM₂.le hM.le he.le hp hn
    (hembed L hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf D) hshort
  rw [hD_res] at hf
  exact hf

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform
end
