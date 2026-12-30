import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal.GluedSplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal.EndpointL2Stage
import ImplicitAtlas.Specs.Full.EL.FloerGluingLinearSplit

/-!
# Uniform `L²` upper bounds and endpoint metric comparison (`EndpointL2Metric.lean`)

Combines the fixed-stage bounds from `EndpointL2Stage.lean` with `GluedSplitData` to obtain
`L`-independent `C_L2 > 0` and `L_met` such that for `L ≥ L_met`,
`B₁ e e ≤ (C_L2 * ‖e‖)^2`, `B₂ e e ≤ 3 * B₁ e e`, and `B₂ e e ≤ (2 * C_L2 * ‖e‖)^2`.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 250000
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal

open MeasureTheory Set Filter Topology Metric
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Geom
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Neck
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open scoped ENNReal ContDiff Manifold

section EndpointL2MetricHelpers

variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}

private theorem dataFam_outside_ae {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {A₁ A₂ : FloerTube q} {L : ℝ} (F₀ : FloerTubeDeformFamily m₁ m₂ A₁ A₂ L)
    (w₀ : F₀.transport.W) (ξ₁ ξ₂ : PlaneCoord → T.E)
    (hξ₁ : F₀.d₁.glued.src.rel (F₀.transport.entry.symm w₀) ξ₁)
    (hξ₂ : F₀.d₂.glued.src.rel (F₀.transport.entry'.symm w₀) ξ₂) :
    ∀ᵐ y : PlaneCoord, 1 ≤ |y 1| → ξ₂ y = ξ₁ y := by
  letI := F₀.dataFam.normedWs
  letI := F₀.dataFam.spaceWs
  have htr : (F₀.dataFam.src 1).rel (F₀.dataFam.Φ 1 w₀) ξ₂ := by
    have h := F₀.dataFam.entry_rep' (F₀.transport.entry'.symm w₀) ξ₂ hξ₂
    rwa [F₀.transport.entry'.apply_symm_apply w₀] at h
  have htr0 : (F₀.dataFam.src 0).rel (F₀.dataFam.Φ 0 w₀) ξ₁ := by
    have h := F₀.dataFam.entry_rep (F₀.transport.entry.symm w₀) ξ₁ hξ₁
    rwa [F₀.transport.entry.apply_symm_apply w₀] at h
  have htr1 := F₀.dataFam.src_rep 1 w₀ ξ₁ htr0
  have hae := source_rel_ae_eq' (F₀.dataFam.src 1) htr htr1
  filter_upwards [hae] with y hy h1
  rw [hy, F₀.srcTransport_outside 1 y h1]; rfl

/-- Piece 1 (`y 1 ≥ 1`) `L²` bound on `periodStrip` by `C_m1 * ‖(splitW w₁_gl).1‖ ^ 2`. -/
private theorem uniform_l2_piece1
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {hm : m₁.stage.path.matches m₂.stage.path}
    {A₁ A₂ : FloerTube q} {S_q : ConstOrbitSetup m₁ A₁} {G : FixedGluingConstants m₁ m₂ A₁ S_q}
    {P : TubeDeformThreshold m₁ m₂ A₁ A₂}
    {Q₁ : EndTailThreshold m₁ A₁} {Q₂ : PosEndTailThreshold m₂ A₁}
    {C_m1 : ℝ} (hCm1 : 0 < C_m1)
    (hm1_l2 : ∀ (w : m₁.W) (ξ : PlaneCoord → T.E), m₁.src.rel w ξ →
      ∫⁻ y in periodStrip, ENNReal.ofReal (m₁.stage.includeData.1.raw.floerMetric (y 1) (floerPoint m₁.stage.map y) (ξ y) (ξ y)) ≤
        ENNReal.ofReal (C_m1 * ‖w‖ ^ 2))
    {L : ℝ} {hL_nd : neckDeformMinL P ≤ L} {hL_R : (max m₁.R m₂.R : ℝ) ≤ L / 2 - 4}
    {hL_tail : max (max Q₁.N Q₂.N) (G.M_all + 8) ≤ L / 2 - 4}
    {hUq_def : ∀ τ : unitInterval, neckDeformStage P L hL_nd τ ∈ G.V_iso}
    {hUq_t1 : tail1Stage Q₁ (L / 2 - 4)
      (max_le ((le_max_left _ _).trans ((le_max_left _ _).trans hL_tail))
        (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)])) ∈ G.V_iso}
    {hUq_t2 : tail2Stage m₁ Q₂ (L / 2 - 4)
      (max_le ((le_max_right _ _).trans ((le_max_left _ _).trans hL_tail))
        (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)])) ∈ G.V_iso}
    {qf : QFactoredDeformFamily m₁ m₂ hm A₁ A₂ S_q P L hL_nd
      (fun τ => (G.hV_iso _ (hUq_def τ)).choose)}
    (hcol : GluedCollarProps m₁ m₂ hm A₁ A₂ S_q G P Q₁ Q₂ L hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf)
    {u₁ : m₁.W} {ξ₁ : PlaneCoord → T.E} {B : ℝ} (hB : ‖u₁‖ ≤ B)
    (hsw1 : let xq0 : S_q.Uq := ⟨(neckDeformStage P L hL_nd 0).includeData, (G.hV_iso _ (hUq_def 0)).choose⟩
      let xt1 : S_q.Uq := ⟨(tail1Stage Q₁ (L / 2 - 4)
        (max_le ((le_max_left _ _).trans ((le_max_left _ _).trans hL_tail))
          (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)]))).includeData,
        (G.hV_iso _ hUq_t1).choose⟩
      m₁.src.rel u₁ (fun z => floerStep (z 1 + L) • (if |(z + L • planeDir 1) 1| < 3 / 2 then
        S_q.g.toTrivialization.srcTransport xt1 (z + L • planeDir 1 + (-L) • planeDir 1)
          ((S_q.g.toTrivialization.srcTransport xq0 (z + L • planeDir 1)).symm (ξ₁ (z + L • planeDir 1)))
      else ξ₁ (z + L • planeDir 1)))) :
    ∫⁻ y in periodStrip ∩ {y : PlaneCoord | 1 ≤ y 1},
      ENNReal.ofReal (qf.F₀.d₁.glued.stage.includeData.1.raw.floerMetric (y 1)
        (floerPoint qf.F₀.d₁.glued.stage.map y) (ξ₁ y) (ξ₁ y)) ≤
      ENNReal.ofReal (C_m1 * B ^ 2) := by
  let xq0 : S_q.Uq := ⟨(neckDeformStage P L hL_nd 0).includeData, (G.hV_iso _ (hUq_def 0)).choose⟩
  let xt1 : S_q.Uq := ⟨(tail1Stage Q₁ (L / 2 - 4)
    (max_le ((le_max_left _ _).trans ((le_max_left _ _).trans hL_tail))
      (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)]))).includeData,
    (G.hV_iso _ hUq_t1).choose⟩
  have hmp := measurePreserving_add_right volume ((-L) • planeDir 1)
  have hemb := (Homeomorph.addRight ((-L) • planeDir 1)).measurableEmbedding
  have hpre : (fun y => y + (-L) • planeDir 1) ⁻¹' periodStrip = periodStrip := by
    ext y; simp [periodStrip, planeDir]
  have hle_sh : ∫⁻ y in periodStrip ∩ {y : PlaneCoord | 1 ≤ y 1},
      ENNReal.ofReal (qf.F₀.d₁.glued.stage.includeData.1.raw.floerMetric (y 1)
        (floerPoint qf.F₀.d₁.glued.stage.map y) (ξ₁ y) (ξ₁ y)) ≤
      ∫⁻ z in periodStrip, ENNReal.ofReal (m₁.stage.includeData.1.raw.floerMetric (z 1)
        (floerPoint m₁.stage.map z)
        (floerStep (z 1 + L) • (if |(z + L • planeDir 1) 1| < 3 / 2 then
          S_q.g.toTrivialization.srcTransport xt1 (z + L • planeDir 1 + (-L) • planeDir 1)
            ((S_q.g.toTrivialization.srcTransport xq0 (z + L • planeDir 1)).symm (ξ₁ (z + L • planeDir 1)))
        else ξ₁ (z + L • planeDir 1)))
        (floerStep (z 1 + L) • (if |(z + L • planeDir 1) 1| < 3 / 2 then
          S_q.g.toTrivialization.srcTransport xt1 (z + L • planeDir 1 + (-L) • planeDir 1)
            ((S_q.g.toTrivialization.srcTransport xq0 (z + L • planeDir 1)).symm (ξ₁ (z + L • planeDir 1)))
        else ξ₁ (z + L • planeDir 1)))) := by
    rw [← hmp.setLIntegral_comp_preimage_emb hemb _ periodStrip, hpre]
    have hsub : periodStrip ∩ {y : PlaneCoord | 1 ≤ y 1} ⊆ periodStrip := Set.inter_subset_left
    refine (lintegral_mono_ae (ae_restrict_of_forall_mem
      ((measurableSet_periodStrip.inter (isClosed_le continuous_const
        (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet))
      fun y hy => ?_)).trans (lintegral_mono_set hsub)
    have hy1 : 1 ≤ y 1 := hy.2
    have hz1 : (y + (-L) • planeDir 1) 1 = y 1 - L := by simp [planeDir]; ring
    have hcancel : y + (-L) • planeDir 1 + L • planeDir 1 = y := by
      rw [add_assoc, ← add_smul, neg_add_cancel, zero_smul, add_zero]
    have hs1 : floerStep ((y + (-L) • planeDir 1) 1 + L) = 1 := by
      rw [hz1, sub_add_cancel]; exact floerStep_one_of_one_le hy1
    have hT1_id : (if |y 1| < 3 / 2 then
        S_q.g.toTrivialization.srcTransport xt1 (y + (-L) • planeDir 1)
          ((S_q.g.toTrivialization.srcTransport xq0 y).symm (ξ₁ y))
      else ξ₁ y) = ξ₁ y := by
      split_ifs with hlt
      · exact hcol.hT1_src_id y hy1 hlt (ξ₁ y)
      · rfl
    have hJeq : qf.F₀.d₁.glued.stage.path.J (y 1) = m₁.stage.path.J ((y + (-L) • planeDir 1) 1) := by
      rw [hz1]; exact (qf.F₀.preglue₁.2.2.2.1 (y 1) (by linarith)).2
    have hueq : floerPoint qf.F₀.d₁.glued.stage.map y = floerPoint m₁.stage.map (y + (-L) • planeDir 1) := by
      change qf.F₀.d₁.glued.stage.map.u ((y 0 : FloerTime), y 1) =
        m₁.stage.map.u (((y + (-L) • planeDir 1) 0 : FloerTime), (y + (-L) • planeDir 1) 1)
      have hc0 : (y + (-L) • planeDir 1) 0 = y 0 := by simp [planeDir]
      rw [hc0, hz1]; exact qf.F₀.preglue₁.2.2.2.2.2.1 (y 0 : FloerTime) (y 1) hy1
    refine le_of_eq (congrArg ENNReal.ofReal ?_)
    rw [hcancel, hs1, one_smul, hT1_id]
    unfold FloerCylinderInput.floerMetric
    rw [hueq]; change T.σ.omega _ _ ((qf.F₀.d₁.glued.stage.path.J (y 1)).endo _ _) = _; rw [hJeq]; rfl
  refine hle_sh.trans ((hm1_l2 u₁ _ hsw1).trans (ENNReal.ofReal_le_ofReal ?_))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hB 2) hCm1.le

/-- Piece 2 (`y 1 ≤ -1`) `L²` bound on `periodStrip` by `C_m2 * ‖(splitW w₁_gl).2‖ ^ 2`. -/
private theorem uniform_l2_piece2
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {hm : m₁.stage.path.matches m₂.stage.path}
    {A₁ A₂ : FloerTube q} {S_q : ConstOrbitSetup m₁ A₁} {G : FixedGluingConstants m₁ m₂ A₁ S_q}
    {P : TubeDeformThreshold m₁ m₂ A₁ A₂}
    {Q₁ : EndTailThreshold m₁ A₁} {Q₂ : PosEndTailThreshold m₂ A₁}
    {C_m2 : ℝ} (hCm2 : 0 < C_m2)
    (hm2_l2 : ∀ (w : m₂.W) (ξ : PlaneCoord → T.E), m₂.src.rel w ξ →
      ∫⁻ y in periodStrip, ENNReal.ofReal (m₂.stage.includeData.1.raw.floerMetric (y 1) (floerPoint m₂.stage.map y) (ξ y) (ξ y)) ≤
        ENNReal.ofReal (C_m2 * ‖w‖ ^ 2))
    {L : ℝ} {hL_nd : neckDeformMinL P ≤ L} {hL_R : (max m₁.R m₂.R : ℝ) ≤ L / 2 - 4}
    {hL_tail : max (max Q₁.N Q₂.N) (G.M_all + 8) ≤ L / 2 - 4}
    {hUq_def : ∀ τ : unitInterval, neckDeformStage P L hL_nd τ ∈ G.V_iso}
    {hUq_t1 : tail1Stage Q₁ (L / 2 - 4)
      (max_le ((le_max_left _ _).trans ((le_max_left _ _).trans hL_tail))
        (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)])) ∈ G.V_iso}
    {hUq_t2 : tail2Stage m₁ Q₂ (L / 2 - 4)
      (max_le ((le_max_right _ _).trans ((le_max_left _ _).trans hL_tail))
        (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)])) ∈ G.V_iso}
    {qf : QFactoredDeformFamily m₁ m₂ hm A₁ A₂ S_q P L hL_nd
      (fun τ => (G.hV_iso _ (hUq_def τ)).choose)}
    (hcol : GluedCollarProps m₁ m₂ hm A₁ A₂ S_q G P Q₁ Q₂ L hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf)
    {u₂ : m₂.W} {ξ₁ : PlaneCoord → T.E} {B : ℝ} (hB : ‖u₂‖ ≤ B)
    (hsw2 : let xq0 : S_q.Uq := ⟨(neckDeformStage P L hL_nd 0).includeData, (G.hV_iso _ (hUq_def 0)).choose⟩
      let xt2 : S_q.Uq := ⟨(tail2Stage m₁ Q₂ (L / 2 - 4)
        (max_le ((le_max_right _ _).trans ((le_max_left _ _).trans hL_tail))
          (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)]))).includeData,
        (G.hV_iso _ hUq_t2).choose⟩
      m₂.src.rel u₂ (fun z => (1 - floerStep (z 1 - L)) • (if |(z + (-L) • planeDir 1) 1| < 3 / 2 then
        S_q.g.toTrivialization.srcTransport xt2 (z + (-L) • planeDir 1 + L • planeDir 1)
          ((S_q.g.toTrivialization.srcTransport xq0 (z + (-L) • planeDir 1)).symm (ξ₁ (z + (-L) • planeDir 1)))
      else ξ₁ (z + (-L) • planeDir 1)))) :
    ∫⁻ y in periodStrip ∩ {y : PlaneCoord | y 1 ≤ -1},
      ENNReal.ofReal (qf.F₀.d₁.glued.stage.includeData.1.raw.floerMetric (y 1)
        (floerPoint qf.F₀.d₁.glued.stage.map y) (ξ₁ y) (ξ₁ y)) ≤
      ENNReal.ofReal (C_m2 * B ^ 2) := by
  let xq0 : S_q.Uq := ⟨(neckDeformStage P L hL_nd 0).includeData, (G.hV_iso _ (hUq_def 0)).choose⟩
  let xt2 : S_q.Uq := ⟨(tail2Stage m₁ Q₂ (L / 2 - 4)
    (max_le ((le_max_right _ _).trans ((le_max_left _ _).trans hL_tail))
      (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)]))).includeData,
    (G.hV_iso _ hUq_t2).choose⟩
  have hmp := measurePreserving_add_right volume (L • planeDir 1)
  have hemb := (Homeomorph.addRight (L • planeDir 1)).measurableEmbedding
  have hpre : (fun y => y + L • planeDir 1) ⁻¹' periodStrip = periodStrip := by
    ext y; simp [periodStrip, planeDir]
  have hle_sh : ∫⁻ y in periodStrip ∩ {y : PlaneCoord | y 1 ≤ -1},
      ENNReal.ofReal (qf.F₀.d₁.glued.stage.includeData.1.raw.floerMetric (y 1)
        (floerPoint qf.F₀.d₁.glued.stage.map y) (ξ₁ y) (ξ₁ y)) ≤
      ∫⁻ z in periodStrip, ENNReal.ofReal (m₂.stage.includeData.1.raw.floerMetric (z 1)
        (floerPoint m₂.stage.map z)
        ((1 - floerStep (z 1 - L)) • (if |(z + (-L) • planeDir 1) 1| < 3 / 2 then
          S_q.g.toTrivialization.srcTransport xt2 (z + (-L) • planeDir 1 + L • planeDir 1)
            ((S_q.g.toTrivialization.srcTransport xq0 (z + (-L) • planeDir 1)).symm (ξ₁ (z + (-L) • planeDir 1)))
        else ξ₁ (z + (-L) • planeDir 1)))
        ((1 - floerStep (z 1 - L)) • (if |(z + (-L) • planeDir 1) 1| < 3 / 2 then
          S_q.g.toTrivialization.srcTransport xt2 (z + (-L) • planeDir 1 + L • planeDir 1)
            ((S_q.g.toTrivialization.srcTransport xq0 (z + (-L) • planeDir 1)).symm (ξ₁ (z + (-L) • planeDir 1)))
        else ξ₁ (z + (-L) • planeDir 1)))) := by
    rw [← hmp.setLIntegral_comp_preimage_emb hemb _ periodStrip, hpre]
    have hsub : periodStrip ∩ {y : PlaneCoord | y 1 ≤ -1} ⊆ periodStrip := Set.inter_subset_left
    refine (lintegral_mono_ae (ae_restrict_of_forall_mem
      ((measurableSet_periodStrip.inter (isClosed_le
        (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous continuous_const).measurableSet))
      fun y hy => ?_)).trans (lintegral_mono_set hsub)
    have hy1 : y 1 ≤ -1 := hy.2
    have hz1 : (y + L • planeDir 1) 1 = y 1 + L := by simp [planeDir]
    have hcancel : y + L • planeDir 1 + (-L) • planeDir 1 = y := by
      rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
    have hs0 : 1 - floerStep ((y + L • planeDir 1) 1 - L) = 1 := by
      rw [hz1, add_sub_cancel_right, floerStep_zero_of_le_neg_one hy1, sub_zero]
    have hT2_id : (if |y 1| < 3 / 2 then
        S_q.g.toTrivialization.srcTransport xt2 (y + L • planeDir 1)
          ((S_q.g.toTrivialization.srcTransport xq0 y).symm (ξ₁ y))
      else ξ₁ y) = ξ₁ y := by
      split_ifs with hlt
      · exact hcol.hT2_src_id y hy1 hlt (ξ₁ y)
      · rfl
    have hJeq : qf.F₀.d₁.glued.stage.path.J (y 1) = m₂.stage.path.J ((y + L • planeDir 1) 1) := by
      rw [hz1]; exact (qf.F₀.preglue₁.2.2.2.2.1 (y 1) (by linarith)).2
    have hueq : floerPoint qf.F₀.d₁.glued.stage.map y = floerPoint m₂.stage.map (y + L • planeDir 1) := by
      change qf.F₀.d₁.glued.stage.map.u ((y 0 : FloerTime), y 1) =
        m₂.stage.map.u (((y + L • planeDir 1) 0 : FloerTime), (y + L • planeDir 1) 1)
      have hc0 : (y + L • planeDir 1) 0 = y 0 := by simp [planeDir]
      rw [hc0, hz1]; exact qf.F₀.preglue₁.2.2.2.2.2.2.1 (y 0 : FloerTime) (y 1) hy1
    refine le_of_eq (congrArg ENNReal.ofReal ?_)
    rw [hcancel, hs0, one_smul, hT2_id]
    unfold FloerCylinderInput.floerMetric
    rw [hueq]; change T.σ.omega _ _ ((qf.F₀.d₁.glued.stage.path.J (y 1)).endo _ _) = _; rw [hJeq]; rfl
  refine hle_sh.trans ((hm2_l2 u₂ _ hsw2).trans (ENNReal.ofReal_le_ofReal ?_))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hB 2) hCm2.le

/-- Two `FloerStage`s on the same target `T` have identical `floerMetric` whenever `J`, basepoint,
and tangent vector agree (avoids unfolding `includeData` / `constOrbitStage` in `whnf`). -/
private lemma stage_floerMetric_eq {p₁ q₁ p₂ q₂ : FloerEnd T} {R₁ R₂ : ℕ}
    (s₁ : FloerStage T p₁ q₁ k δ R₁) (s₂ : FloerStage T p₂ q₂ k δ R₂)
    {r₁ r₂ : ℝ} {x₁ x₂ : T.M} {v₁ v₂ : T.E}
    (hJ : s₁.path.J r₁ = s₂.path.J r₂) (hx : x₁ = x₂) (hv : v₁ = v₂) :
    s₁.includeData.1.raw.floerMetric r₁ x₁ v₁ v₁ =
      s₂.includeData.1.raw.floerMetric r₂ x₂ v₂ v₂ := by
  subst hx; subst hv
  change T.σ.omega x₁ v₁ ((s₁.path.J r₁).endo x₁ v₁) = T.σ.omega x₁ v₁ ((s₂.path.J r₂).endo x₁ v₁)
  rw [hJ]

/-- Neck metric comparison on `|y 1| < 1` and a.e. comparison `g₂ ≤ 3 * g₁` on `PlaneCoord`. -/
private theorem uniform_l2_neck_cmp
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {hm : m₁.stage.path.matches m₂.stage.path}
    {A₁ A₂ : FloerTube q} {S_q : ConstOrbitSetup m₁ A₁} {G : FixedGluingConstants m₁ m₂ A₁ S_q}
    {P : TubeDeformThreshold m₁ m₂ A₁ A₂}
    {O : Set (T.M × T.M)}
    (hO_bd : ∀ (x₀ x₁ : T.M), (x₀, x₁) ∈ O → ∀ v : T.E,
      let F := (constOrbitStage m₁ A₁).includeData.1.raw
      (1 / 2 : ℝ) * F.floerMetric 0 x₀ v v ≤ F.floerMetric 0 x₁ (S_q.g.transport.map x₀ x₁ v) (S_q.g.transport.map x₀ x₁ v) ∧
      F.floerMetric 0 x₁ (S_q.g.transport.map x₀ x₁ v) (S_q.g.transport.map x₀ x₁ v) ≤ (3 / 2 : ℝ) * F.floerMetric 0 x₀ v v)
    {L_O : ℝ}
    (hLO : ∀ (L : ℝ) (hL : neckDeformMinL P ≤ L), L_O ≤ L → ∀ (τ : unitInterval) (y : PlaneCoord),
      |y 1| < 1 → (q.loop (y 0 : FloerTime), floerPoint (neckDeformStage P L hL τ).map y) ∈ O)
    {L : ℝ} (hL_O : L_O ≤ L) (hL_nd : neckDeformMinL P ≤ L)
    (hL_R : (max m₁.R m₂.R : ℝ) ≤ L / 2 - 4)
    {hUq_def : ∀ τ : unitInterval, neckDeformStage P L hL_nd τ ∈ G.V_iso}
    (qf : QFactoredDeformFamily m₁ m₂ hm A₁ A₂ S_q P L hL_nd
      (fun τ => (G.hV_iso _ (hUq_def τ)).choose))
    (ξ₁ ξ₂ : PlaneCoord → T.E)
    (hξ2_ae : let xq0 : S_q.Uq := ⟨(neckDeformStage P L hL_nd 0).includeData, (G.hV_iso _ (hUq_def 0)).choose⟩
      let xq1 : S_q.Uq := ⟨(neckDeformStage P L hL_nd 1).includeData, (G.hV_iso _ (hUq_def 1)).choose⟩
      ∀ᵐ y : PlaneCoord,
        ξ₂ y = if |y 1| < 1 then
          S_q.g.toTrivialization.srcTransport xq1 y ((S_q.g.toTrivialization.srcTransport xq0 y).symm (ξ₁ y))
        else ξ₁ y) :
    let xq0 : S_q.Uq := ⟨(neckDeformStage P L hL_nd 0).includeData, (G.hV_iso _ (hUq_def 0)).choose⟩
    let Fq := (constOrbitStage m₁ A₁).includeData.1.raw
    let ζ_q : PlaneCoord → T.E := fun y => (S_q.g.toTrivialization.srcTransport xq0 y).symm (neckCut98 (y 1) • ξ₁ y)
    (∀ y : PlaneCoord, |y 1| < 1 →
      qf.F₀.d₁.glued.stage.includeData.1.raw.floerMetric (y 1) (floerPoint qf.F₀.d₁.glued.stage.map y) (ξ₁ y) (ξ₁ y) ≤
        (3 / 2 : ℝ) * Fq.floerMetric (y 1) (floerPoint (constOrbitStage m₁ A₁).map y) (ζ_q y) (ζ_q y)) ∧
    (∀ᵐ y : PlaneCoord,
      qf.F₀.d₂.glued.stage.includeData.1.raw.floerMetric (y 1) (floerPoint qf.F₀.d₂.glued.stage.map y) (ξ₂ y) (ξ₂ y) ≤
        3 * qf.F₀.d₁.glued.stage.includeData.1.raw.floerMetric (y 1) (floerPoint qf.F₀.d₁.glued.stage.map y) (ξ₁ y) (ξ₁ y)) := by
  let xq0 : S_q.Uq := ⟨(neckDeformStage P L hL_nd 0).includeData, (G.hV_iso _ (hUq_def 0)).choose⟩
  let xq1 : S_q.Uq := ⟨(neckDeformStage P L hL_nd 1).includeData, (G.hV_iso _ (hUq_def 1)).choose⟩
  let Fq := (constOrbitStage m₁ A₁).includeData.1.raw
  let ζ_q : PlaneCoord → T.E := fun y => (S_q.g.toTrivialization.srcTransport xq0 y).symm (neckCut98 (y 1) • ξ₁ y)
  have hpt_q : ∀ y : PlaneCoord, floerPoint (constOrbitStage m₁ A₁).map y = q.loop (y 0 : FloerTime) := fun _ => rfl
  have hFq_m : ∀ (s : ℝ) (x : T.M) (v : T.E),
      Fq.floerMetric s x v v = Fq.floerMetric 0 x v v := fun _ _ _ => rfl
  have hJ1 : ∀ y : PlaneCoord, |y 1| < 1 → qf.F₀.d₁.glued.stage.path.J (y 1) = m₁.stage.path.minus := fun y hy => by
    by_cases hp : 0 ≤ y 1
    · rw [(qf.F₀.preglue₁.2.2.2.1 (y 1) hp).2]
      exact (m₁.stage.left (y 1 - L) (by linarith [(abs_lt.1 hy).2, le_max_left (m₁.R : ℝ) (m₂.R : ℝ), hL_R])).2
    · rw [(qf.F₀.preglue₁.2.2.2.2.1 (y 1) (le_of_not_ge hp)).2]
      exact ((m₂.stage.right (y 1 + L) (by linarith [(abs_lt.1 hy).1, le_max_right (m₁.R : ℝ) (m₂.R : ℝ), hL_R])).2).trans hm.symm
  have hJ2 : ∀ y : PlaneCoord, |y 1| < 1 → qf.F₀.d₂.glued.stage.path.J (y 1) = m₁.stage.path.minus := fun y hy => by
    by_cases hp : 0 ≤ y 1
    · rw [(qf.F₀.preglue₂.2.2.2.1 (y 1) hp).2]
      exact (m₁.stage.left (y 1 - L) (by linarith [(abs_lt.1 hy).2, le_max_left (m₁.R : ℝ) (m₂.R : ℝ), hL_R])).2
    · rw [(qf.F₀.preglue₂.2.2.2.2.1 (y 1) (le_of_not_ge hp)).2]
      exact ((m₂.stage.right (y 1 + L) (by linarith [(abs_lt.1 hy).1, le_max_right (m₁.R : ℝ) (m₂.R : ℝ), hL_R])).2).trans hm.symm
  have hneck_cmp : ∀ y : PlaneCoord, |y 1| < 1 →
      (1 / 2 : ℝ) * Fq.floerMetric 0 (q.loop (y 0 : FloerTime)) (ζ_q y) (ζ_q y) ≤
        qf.F₀.d₁.glued.stage.includeData.1.raw.floerMetric (y 1) (floerPoint qf.F₀.d₁.glued.stage.map y) (ξ₁ y) (ξ₁ y) ∧
      qf.F₀.d₁.glued.stage.includeData.1.raw.floerMetric (y 1) (floerPoint qf.F₀.d₁.glued.stage.map y) (ξ₁ y) (ξ₁ y) ≤
        (3 / 2 : ℝ) * Fq.floerMetric 0 (q.loop (y 0 : FloerTime)) (ζ_q y) (ζ_q y) ∧
      Fq.floerMetric 0 (floerPoint qf.F₀.d₂.glued.stage.map y)
        (S_q.g.toTrivialization.srcTransport xq1 y (ζ_q y))
        (S_q.g.toTrivialization.srcTransport xq1 y (ζ_q y)) ≤
        (3 / 2 : ℝ) * Fq.floerMetric 0 (q.loop (y 0 : FloerTime)) (ζ_q y) (ζ_q y) := by
    intro y hy
    have h98 : neckCut98 (y 1) = 1 := neckCut98_eq_one (by linarith)
    have hζ_eq : S_q.g.toTrivialization.srcTransport xq0 y (ζ_q y) = ξ₁ y := by
      dsimp only [ζ_q]; rw [h98, one_smul, ContinuousLinearEquiv.apply_symm_apply]
    have hu1 : floerPoint qf.F₀.d₁.glued.stage.map y = floerPoint (neckDeformStage P L hL_nd 0).map y := by
      change qf.F₀.d₁.glued.stage.map.u ((y 0 : FloerTime), y 1) = (neckDeformStage P L hL_nd 0).map.u ((y 0 : FloerTime), y 1)
      rw [qf.d₁_map]
      exact (neckDeformStage_eq_deformMap_on_neck P L hL_nd 0 (y 0 : FloerTime) (by linarith)).symm
    have hu2 : floerPoint qf.F₀.d₂.glued.stage.map y = floerPoint (neckDeformStage P L hL_nd 1).map y := by
      change qf.F₀.d₂.glued.stage.map.u ((y 0 : FloerTime), y 1) = (neckDeformStage P L hL_nd 1).map.u ((y 0 : FloerTime), y 1)
      rw [qf.d₂_map]
      exact (neckDeformStage_eq_deformMap_on_neck P L hL_nd 1 (y 0 : FloerTime) (by linarith)).symm
    have hsq_pt : S_q.sq.map.outward true y = q.loop (y 0 : FloerTime) := by
      change S_q.sq.map.u _ = _; rw [S_q.sq_eq]; rfl
    have htr0 : S_q.g.toTrivialization.srcTransport xq0 y (ζ_q y) =
        S_q.g.transport.map (q.loop (y 0 : FloerTime)) (floerPoint (neckDeformStage P L hL_nd 0).map y) (ζ_q y) := by
      have h : S_q.g.toTrivialization.srcTransport xq0 y (ζ_q y) =
          S_q.g.transport.map (S_q.sq.map.outward true y) ((neckDeformStage P L hL_nd 0).map.outward true y) (ζ_q y) :=
        S_q.g.srcTransport_eq xq0 y (ζ_q y)
      rw [hsq_pt] at h; exact h
    have htr1 : S_q.g.toTrivialization.srcTransport xq1 y (ζ_q y) =
        S_q.g.transport.map (q.loop (y 0 : FloerTime)) (floerPoint (neckDeformStage P L hL_nd 1).map y) (ζ_q y) := by
      have h : S_q.g.toTrivialization.srcTransport xq1 y (ζ_q y) =
          S_q.g.transport.map (S_q.sq.map.outward true y) ((neckDeformStage P L hL_nd 1).map.outward true y) (ζ_q y) :=
        S_q.g.srcTransport_eq xq1 y (ζ_q y)
      rw [hsq_pt] at h; exact h
    have hO0 := hO_bd _ _ (hLO L hL_nd hL_O 0 y hy) (ζ_q y)
    have hO1 := hO_bd _ _ (hLO L hL_nd hL_O 1 y hy) (ζ_q y)
    have hg1_eq : qf.F₀.d₁.glued.stage.includeData.1.raw.floerMetric (y 1) (floerPoint qf.F₀.d₁.glued.stage.map y) (ξ₁ y) (ξ₁ y) =
        Fq.floerMetric 0 (floerPoint (neckDeformStage P L hL_nd 0).map y)
          (S_q.g.transport.map (q.loop (y 0 : FloerTime)) (floerPoint (neckDeformStage P L hL_nd 0).map y) (ζ_q y))
          (S_q.g.transport.map (q.loop (y 0 : FloerTime)) (floerPoint (neckDeformStage P L hL_nd 0).map y) (ζ_q y)) :=
      stage_floerMetric_eq qf.F₀.d₁.glued.stage (constOrbitStage m₁ A₁) (hJ1 y hy) hu1 (hζ_eq.symm.trans htr0)
    rw [hg1_eq, hu2, htr1]
    exact ⟨hO0.1, hO0.2, hO1.2⟩
  refine ⟨fun y hy => ?_, ?_⟩
  · rw [hFq_m, hpt_q]; exact (hneck_cmp y hy).2.1
  · filter_upwards [hξ2_ae] with y hy
    by_cases h1 : |y 1| < 1
    · rw [if_pos h1] at hy
      have h98 : neckCut98 (y 1) = 1 := neckCut98_eq_one (by linarith)
      have hζ_val : (S_q.g.toTrivialization.srcTransport xq0 y).symm (ξ₁ y) = ζ_q y := by
        dsimp only [ζ_q]; rw [h98, one_smul]
      rw [hζ_val] at hy
      have hg2_eq : qf.F₀.d₂.glued.stage.includeData.1.raw.floerMetric (y 1) (floerPoint qf.F₀.d₂.glued.stage.map y) (ξ₂ y) (ξ₂ y) =
          Fq.floerMetric 0 (floerPoint qf.F₀.d₂.glued.stage.map y)
            (S_q.g.toTrivialization.srcTransport xq1 y (ζ_q y))
            (S_q.g.toTrivialization.srcTransport xq1 y (ζ_q y)) :=
        stage_floerMetric_eq qf.F₀.d₂.glued.stage (constOrbitStage m₁ A₁) (hJ2 y h1) rfl hy
      rw [hg2_eq]
      obtain ⟨hlo, _, hhi2⟩ := hneck_cmp y h1
      linarith
    · rw [if_neg h1] at hy
      have hge1 : 1 ≤ |y 1| := not_lt.1 h1
      have hJeq : qf.F₀.d₂.glued.stage.path.J (y 1) = qf.F₀.d₁.glued.stage.path.J (y 1) := by
        by_cases hp : 0 ≤ y 1
        · rw [(qf.F₀.preglue₂.2.2.2.1 (y 1) hp).2, (qf.F₀.preglue₁.2.2.2.1 (y 1) hp).2]
        · rw [(qf.F₀.preglue₂.2.2.2.2.1 (y 1) (le_of_not_ge hp)).2, (qf.F₀.preglue₁.2.2.2.2.1 (y 1) (le_of_not_ge hp)).2]
      have hueq : floerPoint qf.F₀.d₂.glued.stage.map y = floerPoint qf.F₀.d₁.glued.stage.map y := by
        by_cases hp : 0 ≤ y 1
        · have hy1 : 1 ≤ y 1 := by rwa [abs_of_nonneg hp] at hge1
          change qf.F₀.d₂.glued.stage.map.u ((y 0 : FloerTime), y 1) = qf.F₀.d₁.glued.stage.map.u ((y 0 : FloerTime), y 1)
          rw [qf.F₀.preglue₂.2.2.2.2.2.1 _ _ hy1, qf.F₀.preglue₁.2.2.2.2.2.1 _ _ hy1]
        · have hy1 : y 1 ≤ -1 := by
            have := abs_of_neg (not_le.1 hp); linarith
          change qf.F₀.d₂.glued.stage.map.u ((y 0 : FloerTime), y 1) = qf.F₀.d₁.glued.stage.map.u ((y 0 : FloerTime), y 1)
          rw [qf.F₀.preglue₂.2.2.2.2.2.2.1 _ _ hy1, qf.F₀.preglue₁.2.2.2.2.2.2.1 _ _ hy1]
      have heq_g : qf.F₀.d₂.glued.stage.includeData.1.raw.floerMetric (y 1) (floerPoint qf.F₀.d₂.glued.stage.map y) (ξ₂ y) (ξ₂ y) =
          qf.F₀.d₁.glued.stage.includeData.1.raw.floerMetric (y 1) (floerPoint qf.F₀.d₁.glued.stage.map y) (ξ₁ y) (ξ₁ y) :=
        stage_floerMetric_eq qf.F₀.d₂.glued.stage qf.F₀.d₁.glued.stage hJeq hueq hy
      rw [heq_g]
      linarith [floerMetric_nonneg' qf.F₀.d₁.glued.stage.includeData.1.raw (y 1) (floerPoint qf.F₀.d₁.glued.stage.map y) (ξ₁ y)]

/-- Piece 3 (`|y 1| < 1`) `L²` bound on `periodStrip` via `S_q.g.toTrivialization.srcRef`. -/
private theorem uniform_l2_piece3
    {m₁ : FloerModelledDatum T p q k δ} {A₁ : FloerTube q} {S_q : ConstOrbitSetup m₁ A₁}
    {C_sq C_r W_norm : ℝ} (hCsq : 0 < C_sq)
    (hsq_l2 : ∀ (w : S_q.g.W) (ξ : PlaneCoord → T.E), S_q.g.toTrivialization.srcRef.rel w ξ →
      ∫⁻ y in periodStrip, ENNReal.ofReal (S_q.sq.includeData.1.raw.floerMetric (y 1) (floerPoint S_q.sq.map y) (ξ y) (ξ y)) ≤
        ENNReal.ofReal (C_sq * ‖w‖ ^ 2))
    {w_q : S_q.g.W} {ζ_q : PlaneCoord → T.E} {g₁_fn : PlaneCoord → ℝ}
    (hwq_rep : S_q.g.toTrivialization.srcRef.rel w_q ζ_q)
    (hwq_norm : ‖w_q‖ ≤ C_r * W_norm)
    (hneck_hi : ∀ y : PlaneCoord, |y 1| < 1 →
      g₁_fn y ≤ (3 / 2 : ℝ) * (constOrbitStage m₁ A₁).includeData.1.raw.floerMetric (y 1)
        (floerPoint (constOrbitStage m₁ A₁).map y) (ζ_q y) (ζ_q y)) :
    ∫⁻ y in periodStrip ∩ {y : PlaneCoord | |y 1| < 1}, ENNReal.ofReal (g₁_fn y) ≤
      ENNReal.ofReal ((3 / 2 : ℝ) * C_sq * C_r ^ 2 * W_norm ^ 2) := by
  have hle_q : ∫⁻ y in periodStrip ∩ {y : PlaneCoord | |y 1| < 1}, ENNReal.ofReal (g₁_fn y) ≤
      ENNReal.ofReal (3 / 2 : ℝ) * ∫⁻ y in periodStrip,
        ENNReal.ofReal (S_q.sq.includeData.1.raw.floerMetric (y 1) (floerPoint S_q.sq.map y) (ζ_q y) (ζ_q y)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (lintegral_mono_ae (ae_restrict_of_forall_mem
      (measurableSet_periodStrip.inter (isOpen_lt (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.abs
        continuous_const).measurableSet) fun y hy => ?_)).trans (lintegral_mono_set Set.inter_subset_left)
    rw [← ENNReal.ofReal_mul (by norm_num)]
    have hFq_sq : (constOrbitStage m₁ A₁).includeData.1.raw.floerMetric (y 1)
        (floerPoint (constOrbitStage m₁ A₁).map y) (ζ_q y) (ζ_q y) =
        S_q.sq.includeData.1.raw.floerMetric (y 1) (floerPoint S_q.sq.map y) (ζ_q y) (ζ_q y) :=
      stage_floerMetric_eq (constOrbitStage m₁ A₁) S_q.sq (by rw [S_q.sq_eq]) (by rw [S_q.sq_eq]) rfl
    rw [← hFq_sq]
    exact ENNReal.ofReal_le_ofReal (hneck_hi y hy.2)
  have hsq_int := hsq_l2 w_q ζ_q hwq_rep
  refine hle_q.trans ((mul_le_mul_left' hsq_int _).trans ?_)
  rw [← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsq : ‖w_q‖ ^ 2 ≤ (C_r * W_norm) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hwq_norm 2
  rw [mul_pow] at hsq
  nlinarith [hCsq]

/-- Pure real-algebra combination of the auxiliary and section `L²` bounds (no Floer types in context). -/
private theorem uniform_l2_combine_real
    {Ia d1 d2 na nw naw C_I C_m1 C_m2 C_sq C_r C_L2 : ℝ}
    (hIa_nn : 0 ≤ Ia) (hna_nn : 0 ≤ na) (hnw_nn : 0 ≤ nw)
    (hna_le : na ≤ naw) (hnw_le : nw ≤ naw)
    (hCI : 0 < C_I) (hCm1 : 0 < C_m1) (hCm2 : 0 < C_m2) (hCsq : 0 < C_sq)
    (hCL2_eq : C_L2 = Real.sqrt (C_I + C_m1 + C_m2 + (3 / 2 : ℝ) * C_sq * C_r ^ 2) + 1)
    (hIa_le : Ia ≤ C_I * na ^ 2)
    (hd1_le : d1 ≤ (C_m1 + C_m2 + (3 / 2 : ℝ) * C_sq * C_r ^ 2) * nw ^ 2)
    (hd2_le_3d1 : d2 ≤ 3 * d1) :
    Ia + d1 ≤ (C_L2 * naw) ^ 2 ∧
    Ia + d2 ≤ 3 * (Ia + d1) ∧
    Ia + d2 ≤ (2 * C_L2 * naw) ^ 2 := by
  have ha_sq : na ^ 2 ≤ naw ^ 2 := pow_le_pow_left₀ hna_nn hna_le 2
  have hw_sq : nw ^ 2 ≤ naw ^ 2 := pow_le_pow_left₀ hnw_nn hnw_le 2
  have hS_nn : 0 ≤ C_m1 + C_m2 + (3 / 2 : ℝ) * C_sq * C_r ^ 2 := by positivity
  have htot_nn : 0 ≤ C_I + C_m1 + C_m2 + (3 / 2 : ℝ) * C_sq * C_r ^ 2 := by positivity
  have hcoeff : C_I + (C_m1 + C_m2 + (3 / 2 : ℝ) * C_sq * C_r ^ 2) ≤ C_L2 ^ 2 := by
    have hsq : (Real.sqrt (C_I + C_m1 + C_m2 + (3 / 2 : ℝ) * C_sq * C_r ^ 2)) ^ 2 =
        C_I + C_m1 + C_m2 + (3 / 2 : ℝ) * C_sq * C_r ^ 2 := Real.sq_sqrt htot_nn
    rw [hCL2_eq]
    nlinarith [Real.sqrt_nonneg (C_I + C_m1 + C_m2 + (3 / 2 : ℝ) * C_sq * C_r ^ 2)]
  have h1 : Ia + d1 ≤ (C_L2 * naw) ^ 2 := by
    calc Ia + d1
        ≤ C_I * naw ^ 2 + (C_m1 + C_m2 + (3 / 2 : ℝ) * C_sq * C_r ^ 2) * naw ^ 2 :=
          add_le_add (hIa_le.trans (mul_le_mul_of_nonneg_left ha_sq hCI.le))
            (hd1_le.trans (mul_le_mul_of_nonneg_left hw_sq hS_nn))
      _ = (C_I + (C_m1 + C_m2 + (3 / 2 : ℝ) * C_sq * C_r ^ 2)) * naw ^ 2 := by ring
      _ ≤ C_L2 ^ 2 * naw ^ 2 := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
      _ = (C_L2 * naw) ^ 2 := by ring
  have h2 : Ia + d2 ≤ 3 * (Ia + d1) := by linarith
  have h3 : Ia + d2 ≤ (2 * C_L2 * naw) ^ 2 := by
    have := h2.trans (mul_le_mul_of_nonneg_left h1 (by norm_num))
    nlinarith [sq_nonneg (C_L2 * naw)]
  exact ⟨h1, h2, h3⟩

/-- Pointwise a.e. relation between `d₂`-representative `ξ₂` and `d₁`-representative `ξ₁`. -/
private theorem uniform_l2_xi2_ae
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {hm : m₁.stage.path.matches m₂.stage.path}
    {A₁ A₂ : FloerTube q} {S_q : ConstOrbitSetup m₁ A₁} {G : FixedGluingConstants m₁ m₂ A₁ S_q}
    {P : TubeDeformThreshold m₁ m₂ A₁ A₂}
    {L : ℝ} {hL_nd : neckDeformMinL P ≤ L}
    {hUq_def : ∀ τ : unitInterval, neckDeformStage P L hL_nd τ ∈ G.V_iso}
    (qf : QFactoredDeformFamily m₁ m₂ hm A₁ A₂ S_q P L hL_nd
      (fun τ => (G.hV_iso _ (hUq_def τ)).choose))
    (w₀ : qf.F₀.transport.W) (ξ₁ ξ₂ : PlaneCoord → T.E)
    (hξ₁ : qf.F₀.d₁.glued.src.rel (qf.F₀.transport.entry.symm w₀) ξ₁)
    (hξ₂ : qf.F₀.d₂.glued.src.rel (qf.F₀.transport.entry'.symm w₀) ξ₂) :
    let xq0 : S_q.Uq := ⟨(neckDeformStage P L hL_nd 0).includeData, (G.hV_iso _ (hUq_def 0)).choose⟩
    let xq1 : S_q.Uq := ⟨(neckDeformStage P L hL_nd 1).includeData, (G.hV_iso _ (hUq_def 1)).choose⟩
    ∀ᵐ y : PlaneCoord,
      ξ₂ y = if |y 1| < 1 then
        S_q.g.toTrivialization.srcTransport xq1 y ((S_q.g.toTrivialization.srcTransport xq0 y).symm (ξ₁ y))
      else ξ₁ y := by
  have hae_neck := source_rel_ae_eq' qf.F₀.d₂.glued.src hξ₂ (qf.entry_symm_rep w₀ ξ₁ hξ₁)
  have hae_out := dataFam_outside_ae qf.F₀ w₀ ξ₁ ξ₂ hξ₁ hξ₂
  filter_upwards [hae_neck, hae_out] with y hyn hyo
  by_cases h1 : |y 1| < 1
  · rw [if_pos h1]; exact hyn
  · rw [if_neg h1]; exact hyo (not_lt.1 h1)

/-- Combine the three `lintegral` bounds (`y 1 ≥ 1`, `y 1 ≤ -1`, `|y 1| < 1`) into the `periodStrip` integral bound. -/
private theorem uniform_l2_combine_lintegral
    {g₁_fn : PlaneCoord → ℝ} {C_m1 C_m2 C_sq C_r B : ℝ}
    (hCm1 : 0 < C_m1) (hCm2 : 0 < C_m2) (hCsq : 0 < C_sq)
    (hint₁ : IntegrableOn g₁_fn periodStrip volume)
    (hg1_nn : ∀ y, 0 ≤ g₁_fn y)
    (hP1 : ∫⁻ y in periodStrip ∩ {y : PlaneCoord | 1 ≤ y 1}, ENNReal.ofReal (g₁_fn y) ≤ ENNReal.ofReal (C_m1 * B ^ 2))
    (hP2 : ∫⁻ y in periodStrip ∩ {y : PlaneCoord | y 1 ≤ -1}, ENNReal.ofReal (g₁_fn y) ≤ ENNReal.ofReal (C_m2 * B ^ 2))
    (hP3 : ∫⁻ y in periodStrip ∩ {y : PlaneCoord | |y 1| < 1}, ENNReal.ofReal (g₁_fn y) ≤ ENNReal.ofReal ((3 / 2 : ℝ) * C_sq * C_r ^ 2 * B ^ 2)) :
    (∫ y in periodStrip, g₁_fn y) ≤ (C_m1 + C_m2 + (3 / 2 : ℝ) * C_sq * C_r ^ 2) * B ^ 2 := by
  have hofReal : ENNReal.ofReal (∫ y in periodStrip, g₁_fn y) = ∫⁻ y in periodStrip, ENNReal.ofReal (g₁_fn y) :=
    ofReal_integral_eq_lintegral_ofReal hint₁ (Eventually.of_forall hg1_nn)
  have hcov3 : periodStrip ⊆
      (periodStrip ∩ {y : PlaneCoord | 1 ≤ y 1}) ∪
      (periodStrip ∩ {y : PlaneCoord | y 1 ≤ -1}) ∪
      (periodStrip ∩ {y : PlaneCoord | |y 1| < 1}) := fun y hy => by
    by_cases h1 : 1 ≤ y 1
    · exact Or.inl (Or.inl ⟨hy, h1⟩)
    · by_cases h2 : y 1 ≤ -1
      · exact Or.inl (Or.inr ⟨hy, h2⟩)
      · exact Or.inr ⟨hy, abs_lt.2 ⟨not_le.1 h2, not_le.1 h1⟩⟩
  have h1_nn : 0 ≤ C_m1 * B ^ 2 := mul_nonneg hCm1.le (sq_nonneg B)
  have h2_nn : 0 ≤ C_m2 * B ^ 2 := mul_nonneg hCm2.le (sq_nonneg B)
  have h3_nn : 0 ≤ (3 / 2 : ℝ) * C_sq * C_r ^ 2 * B ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCsq.le) (sq_nonneg C_r)) (sq_nonneg B)
  have hsum_nn : 0 ≤ (C_m1 + C_m2 + (3 / 2 : ℝ) * C_sq * C_r ^ 2) * B ^ 2 := by
    have h : (C_m1 + C_m2 + (3 / 2 : ℝ) * C_sq * C_r ^ 2) * B ^ 2 =
        C_m1 * B ^ 2 + C_m2 * B ^ 2 + (3 / 2 : ℝ) * C_sq * C_r ^ 2 * B ^ 2 := by ring
    rw [h]; exact add_nonneg (add_nonneg h1_nn h2_nn) h3_nn
  have htot : ENNReal.ofReal (∫ y in periodStrip, g₁_fn y) ≤
      ENNReal.ofReal ((C_m1 + C_m2 + (3 / 2 : ℝ) * C_sq * C_r ^ 2) * B ^ 2) := by
    rw [hofReal]
    calc ∫⁻ y in periodStrip, ENNReal.ofReal (g₁_fn y)
        ≤ (∫⁻ y in periodStrip ∩ {y | 1 ≤ y 1}, ENNReal.ofReal (g₁_fn y)) +
          (∫⁻ y in periodStrip ∩ {y | y 1 ≤ -1}, ENNReal.ofReal (g₁_fn y)) +
          (∫⁻ y in periodStrip ∩ {y | |y 1| < 1}, ENNReal.ofReal (g₁_fn y)) :=
          (lintegral_mono_set hcov3).trans ((lintegral_union_le _ _ _).trans
            (add_le_add_right (lintegral_union_le _ _ _) _))
      _ ≤ ENNReal.ofReal (C_m1 * B ^ 2) + ENNReal.ofReal (C_m2 * B ^ 2) +
          ENNReal.ofReal ((3 / 2 : ℝ) * C_sq * C_r ^ 2 * B ^ 2) :=
          add_le_add (add_le_add hP1 hP2) hP3
      _ = ENNReal.ofReal ((C_m1 + C_m2 + (3 / 2 : ℝ) * C_sq * C_r ^ 2) * B ^ 2) := by
          rw [← ENNReal.ofReal_add h1_nn h2_nn, ← ENNReal.ofReal_add (add_nonneg h1_nn h2_nn) h3_nn]
          congr 1; ring
  exact (ENNReal.ofReal_le_ofReal_iff hsum_nn).1 htot

private lemma mem_l2Sub_of_eq_top {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {d : FloerGluingDiagram m₁ m₂} (h : d.L2Sub = ⊤) (w : d.glued.W) : w ∈ d.L2Sub := by
  rw [h]; trivial

private lemma exists_src_rep_TE {p' q' : FloerEnd T} (m : FloerModelledDatum T p' q' k δ) (w : m.W) :
    ∃ ξ : PlaneCoord → T.E, m.src.rel w ξ :=
  m.src.isRealization.exists_rep w

/-- Transport the three `L²` bounds across `F₁ = F₂` without destructuring `GluedSplitData`. -/
private theorem l2_bounds_congr
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {A₁ A₂ : FloerTube q} {C₁ : FloerCompactStabilization m₁} {C₂ : FloerCompactStabilization m₂}
    {I : AuxInnerProduct (C₁.n + C₂.n)} {L C_L2 : ℝ}
    {F₁ F₂ : FloerTubeDeformFamily m₁ m₂ A₁ A₂ L} (hF : F₁ = F₂)
    (h : ∀ (a : Aux (C₁.n + C₂.n)) (w : F₂.transport.W),
      let v₁ : Aux (C₁.n + C₂.n) × F₂.d₁.glued.W := (a, F₂.transport.entry.symm w)
      let v₂ : Aux (C₁.n + C₂.n) × F₂.d₂.glued.W := (a, F₂.transport.entry'.symm w)
      gluedL2NormSq F₂.d₁ F₂.l2Full₁ I v₁ ≤ (C_L2 * ‖(a, w)‖) ^ 2 ∧
      gluedL2NormSq F₂.d₂ F₂.l2Full₂ I v₂ ≤ 3 * gluedL2NormSq F₂.d₁ F₂.l2Full₁ I v₁ ∧
      gluedL2NormSq F₂.d₂ F₂.l2Full₂ I v₂ ≤ (2 * C_L2 * ‖(a, w)‖) ^ 2) :
    ∀ (a : Aux (C₁.n + C₂.n)) (w : F₁.transport.W),
      let v₁ : Aux (C₁.n + C₂.n) × F₁.d₁.glued.W := (a, F₁.transport.entry.symm w)
      let v₂ : Aux (C₁.n + C₂.n) × F₁.d₂.glued.W := (a, F₁.transport.entry'.symm w)
      gluedL2NormSq F₁.d₁ F₁.l2Full₁ I v₁ ≤ (C_L2 * ‖(a, w)‖) ^ 2 ∧
      gluedL2NormSq F₁.d₂ F₁.l2Full₂ I v₂ ≤ 3 * gluedL2NormSq F₁.d₁ F₁.l2Full₁ I v₁ ∧
      gluedL2NormSq F₁.d₂ F₁.l2Full₂ I v₂ ≤ (2 * C_L2 * ‖(a, w)‖) ^ 2 := by
  subst hF; exact h

/-- Core section `L²` inner-product bounds for `w₀ : qf.F₀.transport.W`. -/
private theorem uniform_l2_inner_bound
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {hm : m₁.stage.path.matches m₂.stage.path}
    {A₁ A₂ : FloerTube q} {S_q : ConstOrbitSetup m₁ A₁} {G : FixedGluingConstants m₁ m₂ A₁ S_q}
    {P : TubeDeformThreshold m₁ m₂ A₁ A₂}
    {Q₁ : EndTailThreshold m₁ A₁} {Q₂ : PosEndTailThreshold m₂ A₁}
    {O : Set (T.M × T.M)}
    (hO_bd : ∀ (x₀ x₁ : T.M), (x₀, x₁) ∈ O → ∀ v : T.E,
      let F := (constOrbitStage m₁ A₁).includeData.1.raw
      (1 / 2 : ℝ) * F.floerMetric 0 x₀ v v ≤ F.floerMetric 0 x₁ (S_q.g.transport.map x₀ x₁ v) (S_q.g.transport.map x₀ x₁ v) ∧
      F.floerMetric 0 x₁ (S_q.g.transport.map x₀ x₁ v) (S_q.g.transport.map x₀ x₁ v) ≤ (3 / 2 : ℝ) * F.floerMetric 0 x₀ v v)
    {L_O : ℝ}
    (hLO : ∀ (L : ℝ) (hL : neckDeformMinL P ≤ L), L_O ≤ L → ∀ (τ : unitInterval) (y : PlaneCoord),
      |y 1| < 1 → (q.loop (y 0 : FloerTime), floerPoint (neckDeformStage P L hL τ).map y) ∈ O)
    {C_m1 C_m2 C_sq C_r B : ℝ}
    (hCm1 : 0 < C_m1) (hCm2 : 0 < C_m2) (hCsq : 0 < C_sq)
    (hm1_l2 : ∀ (w : m₁.W) (ξ : PlaneCoord → T.E), m₁.src.rel w ξ →
      ∫⁻ y in periodStrip, ENNReal.ofReal (m₁.stage.includeData.1.raw.floerMetric (y 1) (floerPoint m₁.stage.map y) (ξ y) (ξ y)) ≤
        ENNReal.ofReal (C_m1 * ‖w‖ ^ 2))
    (hm2_l2 : ∀ (w : m₂.W) (ξ : PlaneCoord → T.E), m₂.src.rel w ξ →
      ∫⁻ y in periodStrip, ENNReal.ofReal (m₂.stage.includeData.1.raw.floerMetric (y 1) (floerPoint m₂.stage.map y) (ξ y) (ξ y)) ≤
        ENNReal.ofReal (C_m2 * ‖w‖ ^ 2))
    (hsq_l2 : ∀ (w : S_q.g.W) (ξ : PlaneCoord → T.E), S_q.g.toTrivialization.srcRef.rel w ξ →
      ∫⁻ y in periodStrip, ENNReal.ofReal (S_q.sq.includeData.1.raw.floerMetric (y 1) (floerPoint S_q.sq.map y) (ξ y) (ξ y)) ≤
        ENNReal.ofReal (C_sq * ‖w‖ ^ 2))
    {L : ℝ} (hL_O : L_O ≤ L) (hL_nd : neckDeformMinL P ≤ L)
    (hL_R : (max m₁.R m₂.R : ℝ) ≤ L / 2 - 4)
    (hL_tail : max (max Q₁.N Q₂.N) (G.M_all + 8) ≤ L / 2 - 4)
    {hUq_def : ∀ τ : unitInterval, neckDeformStage P L hL_nd τ ∈ G.V_iso}
    {hUq_t1 : tail1Stage Q₁ (L / 2 - 4)
      (max_le ((le_max_left _ _).trans ((le_max_left _ _).trans hL_tail))
        (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)])) ∈ G.V_iso}
    {hUq_t2 : tail2Stage m₁ Q₂ (L / 2 - 4)
      (max_le ((le_max_right _ _).trans ((le_max_left _ _).trans hL_tail))
        (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)])) ∈ G.V_iso}
    (qf : QFactoredDeformFamily m₁ m₂ hm A₁ A₂ S_q P L hL_nd
      (fun τ => (G.hV_iso _ (hUq_def τ)).choose))
    (D : GluedSplitData m₁ m₂ hm A₁ A₂ S_q G P Q₁ Q₂ L hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf)
    (w₀ : qf.F₀.transport.W)
    (hsw_le : ‖D.splitW (qf.F₀.transport.entry.symm w₀)‖ ≤ B)
    (hwq_norm : ‖qf.restrictW w₀‖ ≤ C_r * B) :
    qf.F₀.d₁.inner ⟨qf.F₀.transport.entry.symm w₀, mem_l2Sub_of_eq_top qf.F₀.l2Full₁ _⟩
        ⟨qf.F₀.transport.entry.symm w₀, mem_l2Sub_of_eq_top qf.F₀.l2Full₁ _⟩ ≤
      (C_m1 + C_m2 + (3 / 2 : ℝ) * C_sq * C_r ^ 2) * B ^ 2 ∧
    qf.F₀.d₂.inner ⟨qf.F₀.transport.entry'.symm w₀, mem_l2Sub_of_eq_top qf.F₀.l2Full₂ _⟩
        ⟨qf.F₀.transport.entry'.symm w₀, mem_l2Sub_of_eq_top qf.F₀.l2Full₂ _⟩ ≤
      3 * qf.F₀.d₁.inner ⟨qf.F₀.transport.entry.symm w₀, mem_l2Sub_of_eq_top qf.F₀.l2Full₁ _⟩
        ⟨qf.F₀.transport.entry.symm w₀, mem_l2Sub_of_eq_top qf.F₀.l2Full₁ _⟩ := by
  have hcol := mk_gluedCollarProps m₁ m₂ hm A₁ A₂ S_q G P Q₁ Q₂ L hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf
  let w₁_gl : qf.F₀.d₁.glued.W := qf.F₀.transport.entry.symm w₀
  let w₂_gl : qf.F₀.d₂.glued.W := qf.F₀.transport.entry'.symm w₀
  refine Exists.elim (exists_src_rep_TE qf.F₀.d₁.glued w₁_gl) fun ξ₁ hξ₁ => ?_
  refine Exists.elim (exists_src_rep_TE qf.F₀.d₂.glued w₂_gl) fun ξ₂ hξ₂ => ?_
  have hξ2_ae := uniform_l2_xi2_ae (G := G) (hUq_def := hUq_def) qf w₀ ξ₁ ξ₂ hξ₁ hξ₂
  have hwq_rep := qf.restrictW_rep w₀ ξ₁ hξ₁
  have hsw := D.splitW_rep w₁_gl ξ₁ hξ₁
  have hl2_1 := qf.F₀.d₁.inner_l2 w₁_gl w₁_gl ξ₁ ξ₁
    (mem_l2Sub_of_eq_top qf.F₀.l2Full₁ w₁_gl) (mem_l2Sub_of_eq_top qf.F₀.l2Full₁ w₁_gl) hξ₁ hξ₁
  have hl2_2 := qf.F₀.d₂.inner_l2 w₂_gl w₂_gl ξ₂ ξ₂
    (mem_l2Sub_of_eq_top qf.F₀.l2Full₂ w₂_gl) (mem_l2Sub_of_eq_top qf.F₀.l2Full₂ w₂_gl) hξ₂ hξ₂
  have hnc := uniform_l2_neck_cmp (G := G) (hUq_def := hUq_def) hO_bd hLO hL_O hL_nd hL_R qf ξ₁ ξ₂ hξ2_ae
  have hP1 := uniform_l2_piece1 hCm1 hm1_l2 hcol ((le_max_left _ _).trans hsw_le) hsw.1
  have hP2 := uniform_l2_piece2 hCm2 hm2_l2 hcol ((le_max_right _ _).trans hsw_le) hsw.2
  have hP3 := uniform_l2_piece3 hCsq hsq_l2 hwq_rep hwq_norm hnc.1
  have hB1_int_le := uniform_l2_combine_lintegral hCm1 hCm2 hCsq hl2_1.1
    (fun y => floerMetric_nonneg' qf.F₀.d₁.glued.stage.includeData.1.raw (y 1)
      (floerPoint qf.F₀.d₁.glued.stage.map y) (ξ₁ y)) hP1 hP2 hP3
  rw [hl2_1.2, hl2_2.2]
  refine ⟨hB1_int_le, ?_⟩
  rw [← integral_mul_left]
  exact integral_mono_ae hl2_2.1 (hl2_1.1.const_mul 3) (ae_restrict_of_ae hnc.2)

/-- Uniform `L`-independent `L²` upper bounds on `B₁` and `B₂` and metric comparison `B₂ ≤ 3 * B₁`
along `D : GluedSplitData`. -/
theorem exists_uniform_l2_bounds
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ)
    (hm : m₁.stage.path.matches m₂.stage.path)
    (A₁ A₂ : FloerTube q) (C₁ : FloerCompactStabilization m₁) (C₂ : FloerCompactStabilization m₂)
    (I : AuxInnerProduct (C₁.n + C₂.n))
    (S_q : ConstOrbitSetup m₁ A₁) (G : FixedGluingConstants m₁ m₂ A₁ S_q)
    (P : TubeDeformThreshold m₁ m₂ A₁ A₂)
    (Q₁ : EndTailThreshold m₁ A₁) (Q₂ : PosEndTailThreshold m₂ A₁) (M_cut : ℝ) (hM_cut : 0 < M_cut) :
    ∃ (C_L2 L_met : ℝ), 0 < C_L2 ∧ neckDeformMinL P ≤ L_met ∧
      ∀ (L : ℝ) (hL_met : L_met ≤ L) (hL_nd : neckDeformMinL P ≤ L)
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
        D.C_res = 2 * G.C_a₀ * Real.exp (δ * G.a₀) * G.C_iso * G.C_eq * axisMultConst k M_cut →
        ∀ (a : Aux (C₁.n + C₂.n)) (w : D.F.transport.W),
          let v₁ : Aux (C₁.n + C₂.n) × D.F.d₁.glued.W := (a, D.F.transport.entry.symm w)
          let v₂ : Aux (C₁.n + C₂.n) × D.F.d₂.glued.W := (a, D.F.transport.entry'.symm w)
          gluedL2NormSq D.F.d₁ D.F.l2Full₁ I v₁ ≤ (C_L2 * ‖(a, w)‖) ^ 2 ∧
          gluedL2NormSq D.F.d₂ D.F.l2Full₂ I v₂ ≤ 3 * gluedL2NormSq D.F.d₁ D.F.l2Full₁ I v₁ ∧
          gluedL2NormSq D.F.d₂ D.F.l2Full₂ I v₂ ≤ (2 * C_L2 * ‖(a, w)‖) ^ 2 := by
  obtain ⟨O, hO_open, hO_diag, hO_bd⟩ := exists_constOrbit_metric_close m₁ A₁ S_q.g.transport
  obtain ⟨L_O, hLO_min, hLO⟩ := exists_neck_unif_diag P hO_open hO_diag
  obtain ⟨C_m1, hCm1, hm1_l2⟩ := exists_fixed_stage_l2_bound m₁.stage m₁.src
  obtain ⟨C_m2, hCm2, hm2_l2⟩ := exists_fixed_stage_l2_bound m₂.stage m₂.src
  obtain ⟨C_sq, hCsq, hsq_l2⟩ := exists_fixed_stage_l2_bound S_q.sq S_q.g.toTrivialization.srcRef
  obtain ⟨C_I, hCI_pos, hI_all⟩ := auxInner_le_C_norm_sq I
  let C_r : ℝ := 2 * G.C_a₀ * Real.exp (δ * G.a₀) * G.C_iso * G.C_eq * axisMultConst k M_cut
  have hCr_nn : 0 ≤ C_r := by
    have h1 := G.hC_a₀_pos; have h2 := G.hC_iso_pos; have h3 := G.hC_eq_pos
    have h4 := axisMultConst_nonneg k hM_cut.le
    dsimp [C_r]; positivity
  let C_L2 : ℝ := Real.sqrt (C_I + C_m1 + C_m2 + (3 / 2 : ℝ) * C_sq * C_r ^ 2) + 1
  have hCL2_pos : 0 < C_L2 := by dsimp [C_L2]; linarith [Real.sqrt_nonneg (C_I + C_m1 + C_m2 + (3 / 2 : ℝ) * C_sq * C_r ^ 2)]
  refine ⟨C_L2, max L_O 0, hCL2_pos, hLO_min.trans (le_max_left _ _), ?_⟩
  intro L hL_met hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf D hD_res
  refine l2_bounds_congr D.F_eq fun a w => ?_
  let w_sb : SplitBanach D.splitW D.glueW D.glueW_comp_splitW := w
  let w₀ : qf.F₀.transport.W := D.eW.symm w_sb
  let w₁_gl : qf.F₀.d₁.glued.W := qf.F₀.transport.entry.symm w₀
  have hsplit_norm : ‖D.splitW w₁_gl‖ = ‖w_sb‖ := by
    have h1 := D.norm_eW w₁_gl
    have h2 : D.eW (qf.F₀.transport.entry w₁_gl) = w_sb :=
      (congrArg D.eW (qf.F₀.transport.entry.apply_symm_apply w₀)).trans (D.eW.apply_symm_apply w_sb)
    rw [h2] at h1; exact h1.symm
  have hwq_norm : ‖qf.restrictW w₀‖ ≤ C_r * ‖w_sb‖ := by
    have hL0 : 0 ≤ L := (le_max_right L_O 0).trans hL_met
    have h1 : ‖qf.restrictW w₀‖ ≤ C_r * Real.exp (-δ * L) * ‖w_sb‖ := by
      dsimp only [C_r]; rw [← hD_res]; exact D.restrictW_le w_sb
    have hneg : -δ * L ≤ 0 := by rw [neg_mul]; exact neg_nonpos.2 (mul_nonneg m₁.stage.small.2.1.le hL0)
    have hexp : Real.exp (-δ * L) ≤ 1 := Real.exp_le_one_iff.2 hneg
    calc ‖qf.restrictW w₀‖ ≤ C_r * Real.exp (-δ * L) * ‖w_sb‖ := h1
      _ ≤ C_r * 1 * ‖w_sb‖ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hCr_nn) (norm_nonneg w_sb)
      _ = C_r * ‖w_sb‖ := by rw [mul_one]
  have hinner := uniform_l2_inner_bound hO_bd hLO
    hCm1 hCm2 hCsq hm1_l2 hm2_l2 hsq_l2
    ((le_max_left _ _).trans hL_met) hL_nd hL_R hL_tail qf D w₀ hsplit_norm.le hwq_norm
  dsimp only [gluedL2NormSq, gluedL2Inner, renormTubeDeformFamily]
  exact uniform_l2_combine_real (I.nonneg a) (norm_nonneg a) (norm_nonneg w_sb)
    (le_max_left _ _) (le_max_right _ _) hCI_pos hCm1 hCm2 hCsq rfl (hI_all a) hinner.1 hinner.2

end EndpointL2MetricHelpers

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal

end
