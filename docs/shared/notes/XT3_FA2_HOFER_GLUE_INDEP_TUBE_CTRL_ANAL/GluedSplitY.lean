import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal.GluedSplitCollar

noncomputable section

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal

open Filter Topology Set MeasureTheory Metric
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Geom
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open scoped Manifold ContDiff ENNReal

section GluedSplitYSection

variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}

private lemma clm_smul_te (c : ℝ) (L : PlaneCoord →L[ℝ] T.E) (v : PlaneCoord) :
    (c • L) v = c • (L v) := rfl

private lemma clm_zero_te (v : PlaneCoord) : (0 : PlaneCoord →L[ℝ] T.E) v = 0 := rfl

private lemma add_eq_of_eq_left {a a' b c : T.E} (h1 : a = a') (h2 : a' + b = c) : a + b = c :=
  h1 ▸ h2

private lemma tgt_ae_rep_of_ae {x : FloerOperatorDatum} {Y : Type}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (mt : FloerTargetModel x Y) {u : Y} {f g : FloerForms x.raw}
    (hf : mt.rel u f) (hae : ∀ᵐ y : PlaneCoord, f y = g y) :
    mt.rel u g := by
  obtain ⟨hp, ha, hcc⟩ := (mem_targetCarrier_iff (x := x)).1 (mt.isRealization.rep_mem u f hf)
  refine mt.ae_rep u f g hf hae ((mem_targetCarrier_iff (x := x)).2 ⟨?_, ?_, fun d => ?_⟩)
  · have hmp := (measurePreserving_add_right volume (planeDir 0)).quasiMeasurePreserving.ae hae
    filter_upwards [hp, hae, hmp] with y hyp h1 h2
    exact h2.symm.trans (hyp.trans h1)
  · filter_upwards [ha, hae] with y hya h1 v
    rw [← h1]; exact hya v
  · exact (alongSet_congr (hcc d) (hae.mono fun y hy => congrArg (fun L => L (planeDir d)) hy.symm)).1

private lemma tgt_ae_rep_add_stage {p' q' : FloerEnd T} {R' : ℕ}
    {s : FloerStage T p' q' k δ R'} {Y : Type}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (mt : FloerTargetModel s.includeData.1 Y) {u : Y}
    {f₁ f₂ g : PlaneCoord → (PlaneCoord →L[ℝ] T.E)}
    (hf : mt.rel u (f₁ + f₂))
    (hae : ∀ y v : PlaneCoord, f₁ y v + f₂ y v = g y v) :
    mt.rel u g :=
  tgt_ae_rep_of_ae mt hf (Filter.Eventually.of_forall fun y => by
    ext v; exact hae y v)

/-- Target-space splitting/gluing CLM package. -/
structure GluedSplitYData
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ)
    (hm : m₁.stage.path.matches m₂.stage.path)
    (A₁ A₂ : FloerTube q) (S_q : ConstOrbitSetup m₁ A₁)
    (G : FixedGluingConstants m₁ m₂ A₁ S_q)
    (P : TubeDeformThreshold m₁ m₂ A₁ A₂)
    (Q₁ : EndTailThreshold m₁ A₁) (Q₂ : PosEndTailThreshold m₂ A₁)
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
      (fun τ => (G.hV_iso _ (hUq_def τ)).choose)) : Type 1 where
  splitY : qf.F₀.d₁.glued.Y →L[ℝ] m₁.Y × m₂.Y
  glueY : m₁.Y × m₂.Y →L[ℝ] qf.F₀.d₁.glued.Y
  glueY_comp_splitY : glueY.comp splitY = ContinuousLinearMap.id ℝ qf.F₀.d₁.glued.Y
  splitY_rep : ∀ (w : qf.F₀.d₁.glued.Y) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)),
    qf.F₀.d₁.glued.tgt.rel w η →
    let xq0 : S_q.Uq := ⟨(neckDeformStage P L hL_nd 0).includeData, (G.hV_iso _ (hUq_def 0)).choose⟩
    let xt1 : S_q.Uq := ⟨(tail1Stage Q₁ (L / 2 - 4)
      (max_le ((le_max_left _ _).trans ((le_max_left _ _).trans hL_tail))
        (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)]))).includeData,
      (G.hV_iso _ hUq_t1).choose⟩
    let xt2 : S_q.Uq := ⟨(tail2Stage m₁ Q₂ (L / 2 - 4)
      (max_le ((le_max_right _ _).trans ((le_max_left _ _).trans hL_tail))
        (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)]))).includeData,
      (G.hV_iso _ hUq_t2).choose⟩
    let T₁t (y : PlaneCoord) (L₀ : PlaneCoord →L[ℝ] T.E) : PlaneCoord →L[ℝ] T.E :=
      if |y 1| < 3 / 2 then
        ((S_q.g.toTrivialization.tgtTransport xt1 (y + (-L) • planeDir 1)).toContinuousLinearMap.comp
          ((S_q.g.toTrivialization.tgtTransport xq0 y).symm).toContinuousLinearMap).comp L₀
      else L₀
    let T₂t (y : PlaneCoord) (L₀ : PlaneCoord →L[ℝ] T.E) : PlaneCoord →L[ℝ] T.E :=
      if |y 1| < 3 / 2 then
        ((S_q.g.toTrivialization.tgtTransport xt2 (y + L • planeDir 1)).toContinuousLinearMap.comp
          ((S_q.g.toTrivialization.tgtTransport xq0 y).symm).toContinuousLinearMap).comp L₀
      else L₀
    m₁.tgt.rel (splitY w).1 (fun z => floerStep (z 1 + L) • T₁t (z + L • planeDir 1) (η (z + L • planeDir 1))) ∧
    m₂.tgt.rel (splitY w).2 (fun z => (1 - floerStep (z 1 - L)) • T₂t (z + (-L) • planeDir 1) (η (z + (-L) • planeDir 1)))
  glueY_rep : ∀ (u₁ : m₁.Y) (u₂ : m₂.Y) (ζ₁ ζ₂ : PlaneCoord → (PlaneCoord →L[ℝ] T.E)),
    m₁.tgt.rel u₁ ζ₁ → m₂.tgt.rel u₂ ζ₂ →
    (∀ z : PlaneCoord, z 1 ≤ -L - 1 → ζ₁ z = 0) →
    (∀ z : PlaneCoord, L + 1 ≤ z 1 → ζ₂ z = 0) →
    let xq0 : S_q.Uq := ⟨(neckDeformStage P L hL_nd 0).includeData, (G.hV_iso _ (hUq_def 0)).choose⟩
    let xt1 : S_q.Uq := ⟨(tail1Stage Q₁ (L / 2 - 4)
      (max_le ((le_max_left _ _).trans ((le_max_left _ _).trans hL_tail))
        (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)]))).includeData,
      (G.hV_iso _ hUq_t1).choose⟩
    let xt2 : S_q.Uq := ⟨(tail2Stage m₁ Q₂ (L / 2 - 4)
      (max_le ((le_max_right _ _).trans ((le_max_left _ _).trans hL_tail))
        (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)]))).includeData,
      (G.hV_iso _ hUq_t2).choose⟩
    qf.F₀.d₁.glued.tgt.rel (glueY (u₁, u₂)) (fun y =>
      (if |y 1| < 3 / 2 then
        ((S_q.g.toTrivialization.tgtTransport xq0 y).toContinuousLinearMap.comp
          ((S_q.g.toTrivialization.tgtTransport xt1 (y + (-L) • planeDir 1)).symm).toContinuousLinearMap).comp
          (ζ₁ (y + (-L) • planeDir 1))
      else ζ₁ (y + (-L) • planeDir 1)) +
      (if |y 1| < 3 / 2 then
        ((S_q.g.toTrivialization.tgtTransport xq0 y).toContinuousLinearMap.comp
          ((S_q.g.toTrivialization.tgtTransport xt2 (y + L • planeDir 1)).symm).toContinuousLinearMap).comp
          (ζ₂ (y + L • planeDir 1))
      else ζ₂ (y + L • planeDir 1)))

private structure SplitYCore
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ)
    (hm : m₁.stage.path.matches m₂.stage.path)
    (A₁ A₂ : FloerTube q) (S_q : ConstOrbitSetup m₁ A₁)
    (G : FixedGluingConstants m₁ m₂ A₁ S_q)
    (P : TubeDeformThreshold m₁ m₂ A₁ A₂)
    (Q₁ : EndTailThreshold m₁ A₁) (Q₂ : PosEndTailThreshold m₂ A₁)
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
      (fun τ => (G.hV_iso _ (hUq_def τ)).choose)) : Type 1 where
  to_xq0_t1 : qf.F₀.d₁.glued.Y →L[ℝ] S_q.g.toTrivialization.Ys
    ⟨(neckDeformStage P L hL_nd 0).includeData, (G.hV_iso _ (hUq_def 0)).choose⟩
  hto_xq0_t1 : ∀ (w : qf.F₀.d₁.glued.Y) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)), qf.F₀.d₁.glued.tgt.rel w η →
    (S_q.g.toTrivialization.tgtModel ⟨(neckDeformStage P L hL_nd 0).includeData, (G.hV_iso _ (hUq_def 0)).choose⟩).rel
      (to_xq0_t1 w) (fun y => (floerStep (y 1) * neckCut17 (y 1)) • η y)
  xt1_to_m1_t : S_q.g.toTrivialization.Ys
    ⟨(tail1Stage Q₁ (L / 2 - 4)
      (max_le ((le_max_left _ _).trans ((le_max_left _ _).trans hL_tail))
        (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)]))).includeData,
      (G.hV_iso _ hUq_t1).choose⟩ →L[ℝ] m₁.Y
  hxt1_to_m1_t : ∀ (w : S_q.g.toTrivialization.Ys
      ⟨(tail1Stage Q₁ (L / 2 - 4)
        (max_le ((le_max_left _ _).trans ((le_max_left _ _).trans hL_tail))
          (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)]))).includeData,
        (G.hV_iso _ hUq_t1).choose⟩) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)), (S_q.g.toTrivialization.tgtModel
      ⟨(tail1Stage Q₁ (L / 2 - 4)
        (max_le ((le_max_left _ _).trans ((le_max_left _ _).trans hL_tail))
          (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)]))).includeData,
        (G.hV_iso _ hUq_t1).choose⟩).rel w η →
    m₁.tgt.rel (xt1_to_m1_t w) (fun z => (1 - stepCutoff (-L + 2) (-L + 3) ((z + (0 : ℝ) • planeDir 1) 1)) •
      η (z + (0 : ℝ) • planeDir 1))
  splitY₁_ext : qf.F₀.d₁.glued.Y →L[ℝ] m₁.Y
  hsplitY₁_ext : ∀ (w : qf.F₀.d₁.glued.Y) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)), qf.F₀.d₁.glued.tgt.rel w η →
    m₁.tgt.rel (splitY₁_ext w) (fun z => (extCut17 ((z + L • planeDir 1) 1) * floerStep ((z + L • planeDir 1) 1)) •
      η (z + L • planeDir 1))
  to_xq0_t2 : qf.F₀.d₁.glued.Y →L[ℝ] S_q.g.toTrivialization.Ys
    ⟨(neckDeformStage P L hL_nd 0).includeData, (G.hV_iso _ (hUq_def 0)).choose⟩
  hto_xq0_t2 : ∀ (w : qf.F₀.d₁.glued.Y) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)), qf.F₀.d₁.glued.tgt.rel w η →
    (S_q.g.toTrivialization.tgtModel ⟨(neckDeformStage P L hL_nd 0).includeData, (G.hV_iso _ (hUq_def 0)).choose⟩).rel
      (to_xq0_t2 w) (fun y => ((1 - floerStep (y 1)) * neckCut17 (y 1)) • η y)
  xt2_to_m2_t : S_q.g.toTrivialization.Ys
    ⟨(tail2Stage m₁ Q₂ (L / 2 - 4)
      (max_le ((le_max_right _ _).trans ((le_max_left _ _).trans hL_tail))
        (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)]))).includeData,
      (G.hV_iso _ hUq_t2).choose⟩ →L[ℝ] m₂.Y
  hxt2_to_m2_t : ∀ (w : S_q.g.toTrivialization.Ys
      ⟨(tail2Stage m₁ Q₂ (L / 2 - 4)
        (max_le ((le_max_right _ _).trans ((le_max_left _ _).trans hL_tail))
          (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)]))).includeData,
        (G.hV_iso _ hUq_t2).choose⟩) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)), (S_q.g.toTrivialization.tgtModel
      ⟨(tail2Stage m₁ Q₂ (L / 2 - 4)
        (max_le ((le_max_right _ _).trans ((le_max_left _ _).trans hL_tail))
          (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)]))).includeData,
        (G.hV_iso _ hUq_t2).choose⟩).rel w η →
    m₂.tgt.rel (xt2_to_m2_t w) (fun z => stepCutoff (L - 3) (L - 2) ((z + (0 : ℝ) • planeDir 1) 1) •
      η (z + (0 : ℝ) • planeDir 1))
  splitY₂_ext : qf.F₀.d₁.glued.Y →L[ℝ] m₂.Y
  hsplitY₂_ext : ∀ (w : qf.F₀.d₁.glued.Y) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)), qf.F₀.d₁.glued.tgt.rel w η →
    m₂.tgt.rel (splitY₂_ext w) (fun z => (extCut17 ((z + (-L) • planeDir 1) 1) * (1 - floerStep ((z + (-L) • planeDir 1) 1))) •
      η (z + (-L) • planeDir 1))
  m1_to_xt1_t : m₁.Y →L[ℝ] S_q.g.toTrivialization.Ys
    ⟨(tail1Stage Q₁ (L / 2 - 4)
      (max_le ((le_max_left _ _).trans ((le_max_left _ _).trans hL_tail))
        (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)]))).includeData,
      (G.hV_iso _ hUq_t1).choose⟩
  hm1_to_xt1_t : ∀ (w : m₁.Y) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)), m₁.tgt.rel w η →
    (S_q.g.toTrivialization.tgtModel
      ⟨(tail1Stage Q₁ (L / 2 - 4)
        (max_le ((le_max_left _ _).trans ((le_max_left _ _).trans hL_tail))
          (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)]))).includeData,
        (G.hV_iso _ hUq_t1).choose⟩).rel (m1_to_xt1_t w)
      (fun z => (neckCut17 ((z + (0 : ℝ) • planeDir 1) 1 + L) * glueCutPos ((z + (0 : ℝ) • planeDir 1) 1 + L)) •
        η (z + (0 : ℝ) • planeDir 1))
  xq0_to_d1_t : S_q.g.toTrivialization.Ys
    ⟨(neckDeformStage P L hL_nd 0).includeData, (G.hV_iso _ (hUq_def 0)).choose⟩ →L[ℝ] qf.F₀.d₁.glued.Y
  hxq0_to_d1_t : ∀ (w : S_q.g.toTrivialization.Ys
      ⟨(neckDeformStage P L hL_nd 0).includeData, (G.hV_iso _ (hUq_def 0)).choose⟩) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)),
    (S_q.g.toTrivialization.tgtModel
      ⟨(neckDeformStage P L hL_nd 0).includeData, (G.hV_iso _ (hUq_def 0)).choose⟩).rel w η →
    qf.F₀.d₁.glued.tgt.rel (xq0_to_d1_t w) (fun y => neckCut98 (y 1) • η y)
  glueY₁_ext : m₁.Y →L[ℝ] qf.F₀.d₁.glued.Y
  hglueY₁_ext : ∀ (w : m₁.Y) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)), m₁.tgt.rel w η →
    qf.F₀.d₁.glued.tgt.rel (glueY₁_ext w)
      (fun y => (extCut17 ((y + (-L) • planeDir 1) 1 + L) * floerStep ((y + (-L) • planeDir 1) 1 + L)) •
        η (y + (-L) • planeDir 1))
  m2_to_xt2_t : m₂.Y →L[ℝ] S_q.g.toTrivialization.Ys
    ⟨(tail2Stage m₁ Q₂ (L / 2 - 4)
      (max_le ((le_max_right _ _).trans ((le_max_left _ _).trans hL_tail))
        (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)]))).includeData,
      (G.hV_iso _ hUq_t2).choose⟩
  hm2_to_xt2_t : ∀ (w : m₂.Y) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)), m₂.tgt.rel w η →
    (S_q.g.toTrivialization.tgtModel
      ⟨(tail2Stage m₁ Q₂ (L / 2 - 4)
        (max_le ((le_max_right _ _).trans ((le_max_left _ _).trans hL_tail))
          (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)]))).includeData,
        (G.hV_iso _ hUq_t2).choose⟩).rel (m2_to_xt2_t w)
      (fun z => (neckCut17 ((z + (0 : ℝ) • planeDir 1) 1 - L) * glueCutNeg ((z + (0 : ℝ) • planeDir 1) 1 - L)) •
        η (z + (0 : ℝ) • planeDir 1))
  glueY₂_ext : m₂.Y →L[ℝ] qf.F₀.d₁.glued.Y
  hglueY₂_ext : ∀ (w : m₂.Y) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)), m₂.tgt.rel w η →
    qf.F₀.d₁.glued.tgt.rel (glueY₂_ext w)
      (fun y => (extCut17 ((y + L • planeDir 1) 1 - L) * (1 - floerStep ((y + L • planeDir 1) 1 - L))) •
        η (y + L • planeDir 1))

private def SplitYCore.splitY₁ {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {hm : m₁.stage.path.matches m₂.stage.path} {A₁ A₂ : FloerTube q} {S_q : ConstOrbitSetup m₁ A₁}
    {G : FixedGluingConstants m₁ m₂ A₁ S_q} {P : TubeDeformThreshold m₁ m₂ A₁ A₂}
    {Q₁ : EndTailThreshold m₁ A₁} {Q₂ : PosEndTailThreshold m₂ A₁}
    {L : ℝ} {hL_nd : neckDeformMinL P ≤ L} {hL_R : (max m₁.R m₂.R : ℝ) ≤ L / 2 - 4}
    {hL_tail : max (max Q₁.N Q₂.N) (G.M_all + 8) ≤ L / 2 - 4}
    {hUq_def hUq_t1 hUq_t2 qf}
    (C : SplitYCore m₁ m₂ hm A₁ A₂ S_q G P Q₁ Q₂ L hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf) :
    qf.F₀.d₁.glued.Y →L[ℝ] m₁.Y :=
  C.xt1_to_m1_t.comp ((S_q.g.toTrivialization.tgtIso _).toContinuousLinearMap.comp
    ((sqShiftTgt S_q L).comp (((S_q.g.toTrivialization.tgtIso _).symm).toContinuousLinearMap.comp C.to_xq0_t1))) +
  C.splitY₁_ext

private def SplitYCore.splitY₂ {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {hm : m₁.stage.path.matches m₂.stage.path} {A₁ A₂ : FloerTube q} {S_q : ConstOrbitSetup m₁ A₁}
    {G : FixedGluingConstants m₁ m₂ A₁ S_q} {P : TubeDeformThreshold m₁ m₂ A₁ A₂}
    {Q₁ : EndTailThreshold m₁ A₁} {Q₂ : PosEndTailThreshold m₂ A₁}
    {L : ℝ} {hL_nd : neckDeformMinL P ≤ L} {hL_R : (max m₁.R m₂.R : ℝ) ≤ L / 2 - 4}
    {hL_tail : max (max Q₁.N Q₂.N) (G.M_all + 8) ≤ L / 2 - 4}
    {hUq_def hUq_t1 hUq_t2 qf}
    (C : SplitYCore m₁ m₂ hm A₁ A₂ S_q G P Q₁ Q₂ L hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf) :
    qf.F₀.d₁.glued.Y →L[ℝ] m₂.Y :=
  C.xt2_to_m2_t.comp ((S_q.g.toTrivialization.tgtIso _).toContinuousLinearMap.comp
    ((sqShiftTgt S_q (-L)).comp (((S_q.g.toTrivialization.tgtIso _).symm).toContinuousLinearMap.comp C.to_xq0_t2))) +
  C.splitY₂_ext

private def SplitYCore.glueY₁ {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {hm : m₁.stage.path.matches m₂.stage.path} {A₁ A₂ : FloerTube q} {S_q : ConstOrbitSetup m₁ A₁}
    {G : FixedGluingConstants m₁ m₂ A₁ S_q} {P : TubeDeformThreshold m₁ m₂ A₁ A₂}
    {Q₁ : EndTailThreshold m₁ A₁} {Q₂ : PosEndTailThreshold m₂ A₁}
    {L : ℝ} {hL_nd : neckDeformMinL P ≤ L} {hL_R : (max m₁.R m₂.R : ℝ) ≤ L / 2 - 4}
    {hL_tail : max (max Q₁.N Q₂.N) (G.M_all + 8) ≤ L / 2 - 4}
    {hUq_def hUq_t1 hUq_t2 qf}
    (C : SplitYCore m₁ m₂ hm A₁ A₂ S_q G P Q₁ Q₂ L hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf) :
    m₁.Y →L[ℝ] qf.F₀.d₁.glued.Y :=
  C.xq0_to_d1_t.comp ((S_q.g.toTrivialization.tgtIso _).toContinuousLinearMap.comp
    ((sqShiftTgt S_q (-L)).comp (((S_q.g.toTrivialization.tgtIso _).symm).toContinuousLinearMap.comp C.m1_to_xt1_t))) +
  C.glueY₁_ext

private def SplitYCore.glueY₂ {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {hm : m₁.stage.path.matches m₂.stage.path} {A₁ A₂ : FloerTube q} {S_q : ConstOrbitSetup m₁ A₁}
    {G : FixedGluingConstants m₁ m₂ A₁ S_q} {P : TubeDeformThreshold m₁ m₂ A₁ A₂}
    {Q₁ : EndTailThreshold m₁ A₁} {Q₂ : PosEndTailThreshold m₂ A₁}
    {L : ℝ} {hL_nd : neckDeformMinL P ≤ L} {hL_R : (max m₁.R m₂.R : ℝ) ≤ L / 2 - 4}
    {hL_tail : max (max Q₁.N Q₂.N) (G.M_all + 8) ≤ L / 2 - 4}
    {hUq_def hUq_t1 hUq_t2 qf}
    (C : SplitYCore m₁ m₂ hm A₁ A₂ S_q G P Q₁ Q₂ L hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf) :
    m₂.Y →L[ℝ] qf.F₀.d₁.glued.Y :=
  C.xq0_to_d1_t.comp ((S_q.g.toTrivialization.tgtIso _).toContinuousLinearMap.comp
    ((sqShiftTgt S_q L).comp (((S_q.g.toTrivialization.tgtIso _).symm).toContinuousLinearMap.comp C.m2_to_xt2_t))) +
  C.glueY₂_ext

private theorem splitY_rep_of_core
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {hm : m₁.stage.path.matches m₂.stage.path} {A₁ A₂ : FloerTube q} {S_q : ConstOrbitSetup m₁ A₁}
    {G : FixedGluingConstants m₁ m₂ A₁ S_q} {P : TubeDeformThreshold m₁ m₂ A₁ A₂}
    {Q₁ : EndTailThreshold m₁ A₁} {Q₂ : PosEndTailThreshold m₂ A₁}
    {L : ℝ} {hL_nd : neckDeformMinL P ≤ L} {hL_R : (max m₁.R m₂.R : ℝ) ≤ L / 2 - 4}
    {hL_tail : max (max Q₁.N Q₂.N) (G.M_all + 8) ≤ L / 2 - 4}
    {hUq_def hUq_t1 hUq_t2 qf}
    (hc : GluedCollarProps m₁ m₂ hm A₁ A₂ S_q G P Q₁ Q₂ L hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf)
    (C : SplitYCore m₁ m₂ hm A₁ A₂ S_q G P Q₁ Q₂ L hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf)
    (w : qf.F₀.d₁.glued.Y) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E)) (hη : qf.F₀.d₁.glued.tgt.rel w η) :
    let xq0 : S_q.Uq := ⟨(neckDeformStage P L hL_nd 0).includeData, (G.hV_iso _ (hUq_def 0)).choose⟩
    let xt1 : S_q.Uq := ⟨(tail1Stage Q₁ (L / 2 - 4)
      (max_le ((le_max_left _ _).trans ((le_max_left _ _).trans hL_tail))
        (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)]))).includeData,
      (G.hV_iso _ hUq_t1).choose⟩
    let xt2 : S_q.Uq := ⟨(tail2Stage m₁ Q₂ (L / 2 - 4)
      (max_le ((le_max_right _ _).trans ((le_max_left _ _).trans hL_tail))
        (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)]))).includeData,
      (G.hV_iso _ hUq_t2).choose⟩
    let T₁t (y : PlaneCoord) (L₀ : PlaneCoord →L[ℝ] T.E) : PlaneCoord →L[ℝ] T.E :=
      if |y 1| < 3 / 2 then
        ((S_q.g.toTrivialization.tgtTransport xt1 (y + (-L) • planeDir 1)).toContinuousLinearMap.comp
          ((S_q.g.toTrivialization.tgtTransport xq0 y).symm).toContinuousLinearMap).comp L₀
      else L₀
    let T₂t (y : PlaneCoord) (L₀ : PlaneCoord →L[ℝ] T.E) : PlaneCoord →L[ℝ] T.E :=
      if |y 1| < 3 / 2 then
        ((S_q.g.toTrivialization.tgtTransport xt2 (y + L • planeDir 1)).toContinuousLinearMap.comp
          ((S_q.g.toTrivialization.tgtTransport xq0 y).symm).toContinuousLinearMap).comp L₀
      else L₀
    m₁.tgt.rel (C.splitY₁ w) (fun z => floerStep (z 1 + L) • T₁t (z + L • planeDir 1) (η (z + L • planeDir 1))) ∧
    m₂.tgt.rel (C.splitY₂ w) (fun z => (1 - floerStep (z 1 - L)) • T₂t (z + (-L) • planeDir 1) (η (z + (-L) • planeDir 1))) := by
  let xq0 : S_q.Uq := ⟨(neckDeformStage P L hL_nd 0).includeData, (G.hV_iso _ (hUq_def 0)).choose⟩
  let xt1 : S_q.Uq := ⟨(tail1Stage Q₁ (L / 2 - 4)
    (max_le ((le_max_left _ _).trans ((le_max_left _ _).trans hL_tail))
      (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)]))).includeData,
    (G.hV_iso _ hUq_t1).choose⟩
  let xt2 : S_q.Uq := ⟨(tail2Stage m₁ Q₂ (L / 2 - 4)
    (max_le ((le_max_right _ _).trans ((le_max_left _ _).trans hL_tail))
      (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)]))).includeData,
    (G.hV_iso _ hUq_t2).choose⟩
  refine ⟨?_, ?_⟩
  · have h1 := C.hto_xq0_t1 w η hη
    have h2 := tgtIso_symm_rep_gs S_q (G.hV_iso _ (hUq_def 0)).choose _ _ h1
    have h3 := sqShiftTgt_rep S_q L _ _ h2
    have h4 := S_q.g.toTrivialization.tgt_rep xt1 _ _ h3
    have h5 := C.hxt1_to_m1_t _ _ h4
    have h6 := C.hsplitY₁_ext w η hη
    have hsum := m₁.tgt.isRealization.rel_add _ _ _ _ h5 h6
    refine tgt_ae_rep_add_stage m₁.tgt hsum fun z v => ?_
    dsimp only
    have hz1 : (z + L • planeDir 1) 1 = z 1 + L := by simp [planeDir]
    have hcancel : z + L • planeDir 1 + (-L) • planeDir 1 = z := by
      rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
    refine add_eq_of_eq_left
      (a' := (1 - stepCutoff (-L + 2) (-L + 3) ((z + (0 : ℝ) • planeDir 1) 1)) •
        S_q.g.toTrivialization.tgtTransport xt1 (z + (0 : ℝ) • planeDir 1)
          ((S_q.g.toTrivialization.tgtTransport xq0 (z + (0 : ℝ) • planeDir 1 + L • planeDir 1)).symm
            ((floerStep ((z + (0 : ℝ) • planeDir 1 + L • planeDir 1) 1) *
              neckCut17 ((z + (0 : ℝ) • planeDir 1 + L • planeDir 1) 1)) •
              η (z + (0 : ℝ) • planeDir 1 + L • planeDir 1) v))) rfl ?_
    rw [clm_smul_te, clm_smul_te,
      ContinuousLinearEquiv.map_smul, ContinuousLinearEquiv.map_smul]
    simp only [zero_smul, add_zero, hz1, hcancel]
    by_cases hlt : |z 1 + L| < 3 / 2
    · rw [if_pos hlt]
      change _ = floerStep (z 1 + L) • S_q.g.toTrivialization.tgtTransport xt1 z
        ((S_q.g.toTrivialization.tgtTransport xq0 (z + L • planeDir 1)).symm (η (z + L • planeDir 1) v))
      have hcut1 : 1 - stepCutoff (-L + 2) (-L + 3) (z 1) = 1 := by
        rw [stepCutoff_eq_zero (by linarith) (by linarith [(abs_lt.1 hlt).2])]; ring
      rw [hcut1, one_smul]
      by_cases hneg : z 1 + L ≤ -1
      · simp only [floerStep_zero_of_le_neg_one hneg, zero_mul, mul_zero, zero_smul, add_zero]
      · by_cases hge1 : 1 ≤ z 1 + L
        · have hid : S_q.g.toTrivialization.tgtTransport xt1 (z + L • planeDir 1 + (-L) • planeDir 1)
              ((S_q.g.toTrivialization.tgtTransport xq0 (z + L • planeDir 1)).symm (η (z + L • planeDir 1) v)) =
              η (z + L • planeDir 1) v :=
            hc.hT1_tgt_id (z + L • planeDir 1) (by rwa [hz1]) (by rwa [hz1]) (η (z + L • planeDir 1) v)
          rw [hcancel] at hid
          rw [hid, ← add_smul]
          congr 1; unfold extCut17; ring
        · have h17 : neckCut17 (z 1 + L) = 1 := neckCut17_eq_one (abs_le.2 ⟨by linarith [not_le.1 hneg], by linarith [not_le.1 hge1]⟩)
          have he17 : extCut17 (z 1 + L) = 0 := extCut17_eq_zero (abs_le.2 ⟨by linarith [not_le.1 hneg], by linarith [not_le.1 hge1]⟩)
          simp only [h17, he17, mul_one, zero_mul, zero_smul, add_zero]
    · rw [if_neg hlt]
      have h17 : neckCut17 (z 1 + L) = 0 := neckCut17_eq_zero (by linarith [not_lt.1 hlt])
      have he17 : extCut17 (z 1 + L) = 1 := extCut17_eq_one (by linarith [not_lt.1 hlt])
      simp only [h17, he17, mul_zero, zero_smul, smul_zero, zero_add, one_mul]
  · have h1 := C.hto_xq0_t2 w η hη
    have h2 := tgtIso_symm_rep_gs S_q (G.hV_iso _ (hUq_def 0)).choose _ _ h1
    have h3 := sqShiftTgt_rep S_q (-L) _ _ h2
    have h4 := S_q.g.toTrivialization.tgt_rep xt2 _ _ h3
    have h5 := C.hxt2_to_m2_t _ _ h4
    have h6 := C.hsplitY₂_ext w η hη
    have hsum := m₂.tgt.isRealization.rel_add _ _ _ _ h5 h6
    refine tgt_ae_rep_add_stage m₂.tgt hsum fun z v => ?_
    dsimp only
    have hz1 : (z + (-L) • planeDir 1) 1 = z 1 - L := by simp [planeDir]; ring
    have hcancel : z + (-L) • planeDir 1 + L • planeDir 1 = z := by
      rw [add_assoc, ← add_smul, neg_add_cancel, zero_smul, add_zero]
    refine add_eq_of_eq_left
      (a' := stepCutoff (L - 3) (L - 2) ((z + (0 : ℝ) • planeDir 1) 1) •
        S_q.g.toTrivialization.tgtTransport xt2 (z + (0 : ℝ) • planeDir 1)
          ((S_q.g.toTrivialization.tgtTransport xq0 (z + (0 : ℝ) • planeDir 1 + (-L) • planeDir 1)).symm
            (((1 - floerStep ((z + (0 : ℝ) • planeDir 1 + (-L) • planeDir 1) 1)) *
              neckCut17 ((z + (0 : ℝ) • planeDir 1 + (-L) • planeDir 1) 1)) •
              η (z + (0 : ℝ) • planeDir 1 + (-L) • planeDir 1) v))) rfl ?_
    rw [clm_smul_te, clm_smul_te,
      ContinuousLinearEquiv.map_smul, ContinuousLinearEquiv.map_smul]
    simp only [zero_smul, add_zero, hz1, hcancel]
    by_cases hlt : |z 1 - L| < 3 / 2
    · rw [if_pos hlt]
      change _ = (1 - floerStep (z 1 - L)) • S_q.g.toTrivialization.tgtTransport xt2 z
        ((S_q.g.toTrivialization.tgtTransport xq0 (z + (-L) • planeDir 1)).symm (η (z + (-L) • planeDir 1) v))
      have hcut1 : stepCutoff (L - 3) (L - 2) (z 1) = 1 :=
        stepCutoff_eq_one (by linarith) (by linarith [(abs_lt.1 hlt).1])
      rw [hcut1, one_smul]
      by_cases hpos : 1 ≤ z 1 - L
      · simp only [floerStep_one_of_one_le hpos, sub_self, zero_mul, mul_zero, zero_smul, add_zero]
      · by_cases hle1 : z 1 - L ≤ -1
        · have hid : S_q.g.toTrivialization.tgtTransport xt2 (z + (-L) • planeDir 1 + L • planeDir 1)
              ((S_q.g.toTrivialization.tgtTransport xq0 (z + (-L) • planeDir 1)).symm (η (z + (-L) • planeDir 1) v)) =
              η (z + (-L) • planeDir 1) v :=
            hc.hT2_tgt_id (z + (-L) • planeDir 1) (by rwa [hz1]) (by rwa [hz1]) (η (z + (-L) • planeDir 1) v)
          rw [hcancel] at hid
          rw [hid, ← add_smul]
          congr 1; unfold extCut17; ring
        · have h17 : neckCut17 (z 1 - L) = 1 := neckCut17_eq_one (abs_le.2 ⟨by linarith [not_le.1 hle1], by linarith [not_le.1 hpos]⟩)
          have he17 : extCut17 (z 1 - L) = 0 := extCut17_eq_zero (abs_le.2 ⟨by linarith [not_le.1 hle1], by linarith [not_le.1 hpos]⟩)
          simp only [h17, he17, mul_one, zero_mul, zero_smul, add_zero]
    · rw [if_neg hlt]
      have h17 : neckCut17 (z 1 - L) = 0 := neckCut17_eq_zero (by linarith [not_lt.1 hlt])
      have he17 : extCut17 (z 1 - L) = 1 := extCut17_eq_one (by linarith [not_lt.1 hlt])
      simp only [h17, he17, mul_zero, zero_smul, smul_zero, zero_add, one_mul]

private theorem glueY_comp_splitY_of_core
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {hm : m₁.stage.path.matches m₂.stage.path} {A₁ A₂ : FloerTube q} {S_q : ConstOrbitSetup m₁ A₁}
    {G : FixedGluingConstants m₁ m₂ A₁ S_q} {P : TubeDeformThreshold m₁ m₂ A₁ A₂}
    {Q₁ : EndTailThreshold m₁ A₁} {Q₂ : PosEndTailThreshold m₂ A₁}
    {L : ℝ} {hL_nd : neckDeformMinL P ≤ L} {hL_R : (max m₁.R m₂.R : ℝ) ≤ L / 2 - 4}
    {hL_tail : max (max Q₁.N Q₂.N) (G.M_all + 8) ≤ L / 2 - 4}
    {hUq_def hUq_t1 hUq_t2 qf}
    (hc : GluedCollarProps m₁ m₂ hm A₁ A₂ S_q G P Q₁ Q₂ L hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf)
    (C : SplitYCore m₁ m₂ hm A₁ A₂ S_q G P Q₁ Q₂ L hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf) :
    (C.glueY₁.comp (ContinuousLinearMap.fst ℝ m₁.Y m₂.Y) +
      C.glueY₂.comp (ContinuousLinearMap.snd ℝ m₁.Y m₂.Y)).comp (C.splitY₁.prod C.splitY₂) =
      ContinuousLinearMap.id ℝ qf.F₀.d₁.glued.Y := by
  let d₁ := qf.F₀.d₁
  let xq0 : S_q.Uq := ⟨(neckDeformStage P L hL_nd 0).includeData, (G.hV_iso _ (hUq_def 0)).choose⟩
  let xt1 : S_q.Uq := ⟨(tail1Stage Q₁ (L / 2 - 4)
    (max_le ((le_max_left _ _).trans ((le_max_left _ _).trans hL_tail))
      (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)]))).includeData,
    (G.hV_iso _ hUq_t1).choose⟩
  let xt2 : S_q.Uq := ⟨(tail2Stage m₁ Q₂ (L / 2 - 4)
    (max_le ((le_max_right _ _).trans ((le_max_left _ _).trans hL_tail))
      (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)]))).includeData,
    (G.hV_iso _ hUq_t2).choose⟩
  ext w
  obtain ⟨η0, hη0⟩ := d₁.glued.tgt.isRealization.exists_rep w
  let η : PlaneCoord → (PlaneCoord →L[ℝ] T.E) := η0
  have hη : d₁.glued.tgt.rel w η := hη0
  obtain ⟨hsy1, hsy2⟩ := splitY_rep_of_core hc C w η hη
  have hrel_g1 : d₁.glued.tgt.rel (C.glueY₁ (C.splitY₁ w)) (fun y => floerStep (y 1) • η y) := by
    have hm1 := C.hm1_to_xt1_t (C.splitY₁ w) _ hsy1
    have hinv1 := tgtIso_symm_rep_gs S_q (G.hV_iso _ hUq_t1).choose _ _ hm1
    have hsh := sqShiftTgt_rep S_q (-L) _ _ hinv1
    have hxq := S_q.g.toTrivialization.tgt_rep xq0 _ _ hsh
    have hint := C.hxq0_to_d1_t _ _ hxq
    have hext := C.hglueY₁_ext (C.splitY₁ w) _ hsy1
    have hsum := d₁.glued.tgt.isRealization.rel_add _ _ _ _ hint hext
    refine tgt_ae_rep_add_stage d₁.glued.tgt hsum fun y v => ?_
    dsimp only
    have h1 : (y + (-L) • planeDir 1) 1 + L = y 1 := by simp [planeDir]
    have hcn : y + (-L) • planeDir 1 + L • planeDir 1 = y := by
      rw [add_assoc, ← add_smul, neg_add_cancel, zero_smul, add_zero]
    refine add_eq_of_eq_left
      (a' := neckCut98 (y 1) •
        S_q.g.toTrivialization.tgtTransport xq0 y
          ((S_q.g.toTrivialization.tgtTransport xt1 (y + (-L) • planeDir 1)).symm
            ((neckCut17 ((y + (-L) • planeDir 1 + (0 : ℝ) • planeDir 1) 1 + L) *
              glueCutPos ((y + (-L) • planeDir 1 + (0 : ℝ) • planeDir 1) 1 + L)) •
              floerStep ((y + (-L) • planeDir 1 + (0 : ℝ) • planeDir 1) 1 + L) •
                (if |(y + (-L) • planeDir 1 + (0 : ℝ) • planeDir 1 + L • planeDir 1) 1| < 3 / 2 then
                  ((S_q.g.toTrivialization.tgtTransport xt1 (y + (-L) • planeDir 1 + (0 : ℝ) • planeDir 1 + L • planeDir 1 + (-L) • planeDir 1)).toContinuousLinearMap.comp
                    ((S_q.g.toTrivialization.tgtTransport xq0 (y + (-L) • planeDir 1 + (0 : ℝ) • planeDir 1 + L • planeDir 1)).symm).toContinuousLinearMap).comp
                    (η (y + (-L) • planeDir 1 + (0 : ℝ) • planeDir 1 + L • planeDir 1))
                else η (y + (-L) • planeDir 1 + (0 : ℝ) • planeDir 1 + L • planeDir 1)) v))) rfl ?_
    rw [clm_smul_te, clm_smul_te, clm_smul_te,
      ContinuousLinearEquiv.map_smul, ContinuousLinearEquiv.map_smul,
      ContinuousLinearEquiv.map_smul, ContinuousLinearEquiv.map_smul]
    simp only [zero_smul, add_zero, h1, hcn]
    by_cases hlt : |y 1| < 3 / 2
    · rw [if_pos hlt]
      change neckCut98 (y 1) • (neckCut17 (y 1) * glueCutPos (y 1)) • floerStep (y 1) •
          @id T.E (S_q.g.toTrivialization.tgtTransport xq0 y
            ((S_q.g.toTrivialization.tgtTransport xt1 (y + (-L) • planeDir 1)).symm
              (S_q.g.toTrivialization.tgtTransport xt1 (y + (-L) • planeDir 1)
                ((S_q.g.toTrivialization.tgtTransport xq0 y).symm (η y v))))) +
        (extCut17 (y 1) * floerStep (y 1)) • floerStep (y 1) •
          @id T.E (S_q.g.toTrivialization.tgtTransport xt1 (y + (-L) • planeDir 1)
            ((S_q.g.toTrivialization.tgtTransport xq0 y).symm (η y v))) = floerStep (y 1) • η y v
      simp only [id_eq]
      by_cases hneg : y 1 ≤ -1
      · simp only [floerStep_zero_of_le_neg_one hneg, zero_smul, smul_zero, add_zero]
      · by_cases hge1 : 1 ≤ y 1
        · have hs1 : floerStep (y 1) = 1 := floerStep_one_of_one_le hge1
          have hg1 : glueCutPos (y 1) = 1 := by unfold glueCutPos; exact floerStep_one_of_one_le (by linarith)
          have hid : S_q.g.toTrivialization.tgtTransport xt1 (y + (-L) • planeDir 1)
              ((S_q.g.toTrivialization.tgtTransport xq0 y).symm (η y v)) = η y v :=
            hc.hT1_tgt_id y hge1 hlt (η y v)
          have h98 : neckCut98 (y 1) * neckCut17 (y 1) = neckCut17 (y 1) := by
            by_cases h9 : |y 1| ≤ 9 / 8
            · rw [neckCut98_eq_one h9, one_mul]
            · rw [neckCut17_eq_zero (le_of_not_ge h9), mul_zero]
          simp only [hs1, hg1, one_smul, mul_one, smul_smul, h98]
          rw [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.apply_symm_apply, hid, ← add_smul]
          have : neckCut17 (y 1) + extCut17 (y 1) = 1 := by unfold extCut17; ring
          rw [this, one_smul]
        · have h17 : neckCut17 (y 1) = 1 := neckCut17_eq_one (abs_le.2 ⟨by linarith [not_le.1 hneg], by linarith [not_le.1 hge1]⟩)
          have h98 : neckCut98 (y 1) = 1 := neckCut98_eq_one (abs_le.2 ⟨by linarith [not_le.1 hneg], by linarith [not_le.1 hge1]⟩)
          have he17 : extCut17 (y 1) = 0 := extCut17_eq_zero (abs_le.2 ⟨by linarith [not_le.1 hneg], by linarith [not_le.1 hge1]⟩)
          have hg1 : glueCutPos (y 1) = 1 := by unfold glueCutPos; exact floerStep_one_of_one_le (by linarith [not_le.1 hneg])
          simp only [h17, h98, he17, hg1, one_mul, one_smul, zero_mul, zero_smul, add_zero,
            ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.apply_symm_apply]
    · rw [if_neg hlt]
      have h17 : neckCut17 (y 1) = 0 := neckCut17_eq_zero (by linarith [not_lt.1 hlt])
      have he17 : extCut17 (y 1) = 1 := extCut17_eq_one (by linarith [not_lt.1 hlt])
      simp only [h17, he17, zero_mul, zero_smul, smul_zero, zero_add, one_mul, smul_smul]
      by_cases hpos : 0 ≤ y 1
      · rw [floerStep_one_of_one_le (by linarith [abs_of_nonneg hpos, not_lt.1 hlt]), mul_one]
      · rw [floerStep_zero_of_le_neg_one (by linarith [abs_of_neg (not_le.1 hpos), not_lt.1 hlt]), mul_zero]
  have hrel_g2 : d₁.glued.tgt.rel (C.glueY₂ (C.splitY₂ w)) (fun y => (1 - floerStep (y 1)) • η y) := by
    have hm2 := C.hm2_to_xt2_t (C.splitY₂ w) _ hsy2
    have hinv2 := tgtIso_symm_rep_gs S_q (G.hV_iso _ hUq_t2).choose _ _ hm2
    have hsh := sqShiftTgt_rep S_q L _ _ hinv2
    have hxq := S_q.g.toTrivialization.tgt_rep xq0 _ _ hsh
    have hint := C.hxq0_to_d1_t _ _ hxq
    have hext := C.hglueY₂_ext (C.splitY₂ w) _ hsy2
    have hsum := d₁.glued.tgt.isRealization.rel_add _ _ _ _ hint hext
    refine tgt_ae_rep_add_stage d₁.glued.tgt hsum fun y v => ?_
    dsimp only
    have h1 : (y + L • planeDir 1) 1 - L = y 1 := by simp [planeDir]
    have hcn : y + L • planeDir 1 + (-L) • planeDir 1 = y := by
      rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
    refine add_eq_of_eq_left
      (a' := neckCut98 (y 1) •
        S_q.g.toTrivialization.tgtTransport xq0 y
          ((S_q.g.toTrivialization.tgtTransport xt2 (y + L • planeDir 1)).symm
            ((neckCut17 ((y + L • planeDir 1 + (0 : ℝ) • planeDir 1) 1 - L) *
              glueCutNeg ((y + L • planeDir 1 + (0 : ℝ) • planeDir 1) 1 - L)) •
              (1 - floerStep ((y + L • planeDir 1 + (0 : ℝ) • planeDir 1) 1 - L)) •
                (if |(y + L • planeDir 1 + (0 : ℝ) • planeDir 1 + (-L) • planeDir 1) 1| < 3 / 2 then
                  ((S_q.g.toTrivialization.tgtTransport xt2 (y + L • planeDir 1 + (0 : ℝ) • planeDir 1 + (-L) • planeDir 1 + L • planeDir 1)).toContinuousLinearMap.comp
                    ((S_q.g.toTrivialization.tgtTransport xq0 (y + L • planeDir 1 + (0 : ℝ) • planeDir 1 + (-L) • planeDir 1)).symm).toContinuousLinearMap).comp
                    (η (y + L • planeDir 1 + (0 : ℝ) • planeDir 1 + (-L) • planeDir 1))
                else η (y + L • planeDir 1 + (0 : ℝ) • planeDir 1 + (-L) • planeDir 1)) v))) rfl ?_
    rw [clm_smul_te, clm_smul_te, clm_smul_te,
      ContinuousLinearEquiv.map_smul, ContinuousLinearEquiv.map_smul,
      ContinuousLinearEquiv.map_smul, ContinuousLinearEquiv.map_smul]
    simp only [zero_smul, add_zero, h1, hcn]
    by_cases hlt : |y 1| < 3 / 2
    · rw [if_pos hlt]
      change neckCut98 (y 1) • (neckCut17 (y 1) * glueCutNeg (y 1)) • (1 - floerStep (y 1)) •
          @id T.E (S_q.g.toTrivialization.tgtTransport xq0 y
            ((S_q.g.toTrivialization.tgtTransport xt2 (y + L • planeDir 1)).symm
              (S_q.g.toTrivialization.tgtTransport xt2 (y + L • planeDir 1)
                ((S_q.g.toTrivialization.tgtTransport xq0 y).symm (η y v))))) +
        (extCut17 (y 1) * (1 - floerStep (y 1))) • (1 - floerStep (y 1)) •
          @id T.E (S_q.g.toTrivialization.tgtTransport xt2 (y + L • planeDir 1)
            ((S_q.g.toTrivialization.tgtTransport xq0 y).symm (η y v))) = (1 - floerStep (y 1)) • η y v
      simp only [id_eq]
      by_cases hpos : 1 ≤ y 1
      · simp only [floerStep_one_of_one_le hpos, sub_self, zero_smul, smul_zero, add_zero]
      · by_cases hle1 : y 1 ≤ -1
        · have hs0 : floerStep (y 1) = 0 := floerStep_zero_of_le_neg_one hle1
          have hg1 : glueCutNeg (y 1) = 1 := by
            unfold glueCutNeg; rw [floerStep_zero_of_le_neg_one (by linarith), sub_zero]
          have hid : S_q.g.toTrivialization.tgtTransport xt2 (y + L • planeDir 1)
              ((S_q.g.toTrivialization.tgtTransport xq0 y).symm (η y v)) = η y v :=
            hc.hT2_tgt_id y hle1 hlt (η y v)
          have h98 : neckCut98 (y 1) * neckCut17 (y 1) = neckCut17 (y 1) := by
            by_cases h9 : |y 1| ≤ 9 / 8
            · rw [neckCut98_eq_one h9, one_mul]
            · rw [neckCut17_eq_zero (le_of_not_ge h9), mul_zero]
          simp only [hs0, sub_zero, hg1, one_smul, mul_one, smul_smul, h98]
          rw [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.apply_symm_apply, hid, ← add_smul]
          have : neckCut17 (y 1) + extCut17 (y 1) = 1 := by unfold extCut17; ring
          rw [this, one_smul]
        · have h17 : neckCut17 (y 1) = 1 := neckCut17_eq_one (abs_le.2 ⟨by linarith [not_le.1 hle1], by linarith [not_le.1 hpos]⟩)
          have h98 : neckCut98 (y 1) = 1 := neckCut98_eq_one (abs_le.2 ⟨by linarith [not_le.1 hle1], by linarith [not_le.1 hpos]⟩)
          have he17 : extCut17 (y 1) = 0 := extCut17_eq_zero (abs_le.2 ⟨by linarith [not_le.1 hle1], by linarith [not_le.1 hpos]⟩)
          have hg1 : glueCutNeg (y 1) = 1 := by
            unfold glueCutNeg; rw [floerStep_zero_of_le_neg_one (by linarith [not_le.1 hpos]), sub_zero]
          simp only [h17, h98, he17, hg1, one_mul, one_smul, zero_mul, zero_smul, add_zero,
            ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.apply_symm_apply]
    · rw [if_neg hlt]
      have h17 : neckCut17 (y 1) = 0 := neckCut17_eq_zero (by linarith [not_lt.1 hlt])
      have he17 : extCut17 (y 1) = 1 := extCut17_eq_one (by linarith [not_lt.1 hlt])
      simp only [h17, he17, zero_mul, zero_smul, smul_zero, zero_add, one_mul, smul_smul]
      by_cases hpos : 0 ≤ y 1
      · rw [floerStep_one_of_one_le (by linarith [abs_of_nonneg hpos, not_lt.1 hlt]), sub_self, mul_zero]
      · rw [floerStep_zero_of_le_neg_one (by linarith [abs_of_neg (not_le.1 hpos), not_lt.1 hlt]), sub_zero, mul_one]
  have hsum_all := d₁.glued.tgt.isRealization.rel_add _ _ _ _ hrel_g1 hrel_g2
  exact tgt_eq_of_rep_ae d₁.glued.tgt hsum_all hη (Filter.Eventually.of_forall fun y => by
    ext v; simp only [Pi.add_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ← add_smul, add_sub_cancel, one_smul])

private theorem glueY_rep_of_core
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {hm : m₁.stage.path.matches m₂.stage.path} {A₁ A₂ : FloerTube q} {S_q : ConstOrbitSetup m₁ A₁}
    {G : FixedGluingConstants m₁ m₂ A₁ S_q} {P : TubeDeformThreshold m₁ m₂ A₁ A₂}
    {Q₁ : EndTailThreshold m₁ A₁} {Q₂ : PosEndTailThreshold m₂ A₁}
    {L : ℝ} {hL_nd : neckDeformMinL P ≤ L} {hL_R : (max m₁.R m₂.R : ℝ) ≤ L / 2 - 4}
    {hL_tail : max (max Q₁.N Q₂.N) (G.M_all + 8) ≤ L / 2 - 4}
    {hUq_def hUq_t1 hUq_t2 qf}
    (hc : GluedCollarProps m₁ m₂ hm A₁ A₂ S_q G P Q₁ Q₂ L hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf)
    (C : SplitYCore m₁ m₂ hm A₁ A₂ S_q G P Q₁ Q₂ L hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf)
    (u₁ : m₁.Y) (u₂ : m₂.Y) (ζ₁ ζ₂ : PlaneCoord → (PlaneCoord →L[ℝ] T.E))
    (hζ₁ : m₁.tgt.rel u₁ ζ₁) (hζ₂ : m₂.tgt.rel u₂ ζ₂)
    (hv₁ : ∀ z : PlaneCoord, z 1 ≤ -L - 1 → ζ₁ z = 0)
    (hv₂ : ∀ z : PlaneCoord, L + 1 ≤ z 1 → ζ₂ z = 0) :
    let xq0 : S_q.Uq := ⟨(neckDeformStage P L hL_nd 0).includeData, (G.hV_iso _ (hUq_def 0)).choose⟩
    let xt1 : S_q.Uq := ⟨(tail1Stage Q₁ (L / 2 - 4)
      (max_le ((le_max_left _ _).trans ((le_max_left _ _).trans hL_tail))
        (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)]))).includeData,
      (G.hV_iso _ hUq_t1).choose⟩
    let xt2 : S_q.Uq := ⟨(tail2Stage m₁ Q₂ (L / 2 - 4)
      (max_le ((le_max_right _ _).trans ((le_max_left _ _).trans hL_tail))
        (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)]))).includeData,
      (G.hV_iso _ hUq_t2).choose⟩
    qf.F₀.d₁.glued.tgt.rel (C.glueY₁ u₁ + C.glueY₂ u₂) (fun y =>
      (if |y 1| < 3 / 2 then
        ((S_q.g.toTrivialization.tgtTransport xq0 y).toContinuousLinearMap.comp
          ((S_q.g.toTrivialization.tgtTransport xt1 (y + (-L) • planeDir 1)).symm).toContinuousLinearMap).comp
          (ζ₁ (y + (-L) • planeDir 1))
      else ζ₁ (y + (-L) • planeDir 1)) +
      (if |y 1| < 3 / 2 then
        ((S_q.g.toTrivialization.tgtTransport xq0 y).toContinuousLinearMap.comp
          ((S_q.g.toTrivialization.tgtTransport xt2 (y + L • planeDir 1)).symm).toContinuousLinearMap).comp
          (ζ₂ (y + L • planeDir 1))
      else ζ₂ (y + L • planeDir 1))) := by
  let d₁ := qf.F₀.d₁
  let xq0 : S_q.Uq := ⟨(neckDeformStage P L hL_nd 0).includeData, (G.hV_iso _ (hUq_def 0)).choose⟩
  let xt1 : S_q.Uq := ⟨(tail1Stage Q₁ (L / 2 - 4)
    (max_le ((le_max_left _ _).trans ((le_max_left _ _).trans hL_tail))
      (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)]))).includeData,
    (G.hV_iso _ hUq_t1).choose⟩
  let xt2 : S_q.Uq := ⟨(tail2Stage m₁ Q₂ (L / 2 - 4)
    (max_le ((le_max_right _ _).trans ((le_max_left _ _).trans hL_tail))
      (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)]))).includeData,
    (G.hV_iso _ hUq_t2).choose⟩
  have hr1 : d₁.glued.tgt.rel (C.glueY₁ u₁) (fun y =>
      if |y 1| < 3 / 2 then
        ((S_q.g.toTrivialization.tgtTransport xq0 y).toContinuousLinearMap.comp
          ((S_q.g.toTrivialization.tgtTransport xt1 (y + (-L) • planeDir 1)).symm).toContinuousLinearMap).comp
          (ζ₁ (y + (-L) • planeDir 1))
      else ζ₁ (y + (-L) • planeDir 1)) := by
    have hm1 := C.hm1_to_xt1_t u₁ ζ₁ hζ₁
    have hinv1 := tgtIso_symm_rep_gs S_q (G.hV_iso _ hUq_t1).choose _ _ hm1
    have hsh := sqShiftTgt_rep S_q (-L) _ _ hinv1
    have hxq := S_q.g.toTrivialization.tgt_rep xq0 _ _ hsh
    have hint := C.hxq0_to_d1_t _ _ hxq
    have hext := C.hglueY₁_ext u₁ ζ₁ hζ₁
    have hsum := d₁.glued.tgt.isRealization.rel_add _ _ _ _ hint hext
    refine tgt_ae_rep_add_stage d₁.glued.tgt hsum fun y v => ?_
    dsimp only
    have h1 : (y + (-L) • planeDir 1) 1 + L = y 1 := by simp [planeDir]
    refine add_eq_of_eq_left
      (a' := neckCut98 (y 1) •
        S_q.g.toTrivialization.tgtTransport xq0 y
          ((S_q.g.toTrivialization.tgtTransport xt1 (y + (-L) • planeDir 1)).symm
            ((neckCut17 ((y + (-L) • planeDir 1 + (0 : ℝ) • planeDir 1) 1 + L) *
              glueCutPos ((y + (-L) • planeDir 1 + (0 : ℝ) • planeDir 1) 1 + L)) •
              ζ₁ (y + (-L) • planeDir 1 + (0 : ℝ) • planeDir 1) v))) rfl ?_
    rw [clm_smul_te, ContinuousLinearEquiv.map_smul, ContinuousLinearEquiv.map_smul]
    simp only [zero_smul, add_zero, h1]
    by_cases hneg : y 1 ≤ -1
    · have hz0 : ζ₁ (y + (-L) • planeDir 1) = 0 :=
        hv₁ _ (by
          have hy1 : (y + (-L) • planeDir 1) 1 = y 1 - L := by simp [planeDir]; ring
          linarith)
      rw [hz0]
      by_cases hlt : |y 1| < 3 / 2
      · rw [if_pos hlt]
        change _ = S_q.g.toTrivialization.tgtTransport xq0 y
          ((S_q.g.toTrivialization.tgtTransport xt1 (y + (-L) • planeDir 1)).symm ((0 : PlaneCoord →L[ℝ] T.E) v))
        rw [clm_zero_te]
        simp only [map_zero, smul_zero, add_zero]
      · rw [if_neg hlt, clm_zero_te]
        simp only [map_zero, smul_zero, add_zero]
    · push_neg at hneg
      have hg1 : glueCutPos (y 1) = 1 := by unfold glueCutPos; exact floerStep_one_of_one_le (by linarith)
      by_cases hlt : |y 1| < 3 / 2
      · rw [if_pos hlt]
        change _ = S_q.g.toTrivialization.tgtTransport xq0 y
          ((S_q.g.toTrivialization.tgtTransport xt1 (y + (-L) • planeDir 1)).symm (ζ₁ (y + (-L) • planeDir 1) v))
        by_cases hge1 : 1 ≤ y 1
        · have hs1 : floerStep (y 1) = 1 := floerStep_one_of_one_le hge1
          have hid := hc.hT1_tgt_id y hge1 hlt (ζ₁ (y + (-L) • planeDir 1) v)
          have hinv_id : S_q.g.toTrivialization.tgtTransport xq0 y
              ((S_q.g.toTrivialization.tgtTransport xt1 (y + (-L) • planeDir 1)).symm (ζ₁ (y + (-L) • planeDir 1) v)) =
              ζ₁ (y + (-L) • planeDir 1) v := by
            conv_lhs => rw [← hid]
            rw [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.apply_symm_apply]
          have h98 : neckCut98 (y 1) * neckCut17 (y 1) = neckCut17 (y 1) := by
            by_cases h9 : |y 1| ≤ 9 / 8
            · rw [neckCut98_eq_one h9, one_mul]
            · rw [neckCut17_eq_zero (le_of_not_ge h9), mul_zero]
          simp only [hg1, hs1, mul_one, smul_smul, h98]
          rw [hinv_id, ← add_smul]
          have : neckCut17 (y 1) + extCut17 (y 1) = 1 := by unfold extCut17; ring
          rw [this, one_smul]
        · have h17 : neckCut17 (y 1) = 1 := neckCut17_eq_one (abs_le.2 ⟨by linarith, by linarith [not_le.1 hge1]⟩)
          have h98 : neckCut98 (y 1) = 1 := neckCut98_eq_one (abs_le.2 ⟨by linarith, by linarith [not_le.1 hge1]⟩)
          have he17 : extCut17 (y 1) = 0 := extCut17_eq_zero (abs_le.2 ⟨by linarith, by linarith [not_le.1 hge1]⟩)
          simp only [hg1, h17, h98, he17, one_mul, one_smul, zero_mul, zero_smul, add_zero]
      · rw [if_neg hlt]
        have h17 : neckCut17 (y 1) = 0 := neckCut17_eq_zero (by linarith [not_lt.1 hlt])
        have he17 : extCut17 (y 1) = 1 := extCut17_eq_one (by linarith [not_lt.1 hlt])
        have hs1 : floerStep (y 1) = 1 := floerStep_one_of_one_le (by
          rcases le_abs.1 (not_lt.1 hlt) with h | h <;> linarith)
        simp only [h17, he17, hs1, zero_mul, zero_smul, smul_zero, zero_add, one_mul, one_smul]
  have hr2 : d₁.glued.tgt.rel (C.glueY₂ u₂) (fun y =>
      if |y 1| < 3 / 2 then
        ((S_q.g.toTrivialization.tgtTransport xq0 y).toContinuousLinearMap.comp
          ((S_q.g.toTrivialization.tgtTransport xt2 (y + L • planeDir 1)).symm).toContinuousLinearMap).comp
          (ζ₂ (y + L • planeDir 1))
      else ζ₂ (y + L • planeDir 1)) := by
    have hm2 := C.hm2_to_xt2_t u₂ ζ₂ hζ₂
    have hinv2 := tgtIso_symm_rep_gs S_q (G.hV_iso _ hUq_t2).choose _ _ hm2
    have hsh := sqShiftTgt_rep S_q L _ _ hinv2
    have hxq := S_q.g.toTrivialization.tgt_rep xq0 _ _ hsh
    have hint := C.hxq0_to_d1_t _ _ hxq
    have hext := C.hglueY₂_ext u₂ ζ₂ hζ₂
    have hsum := d₁.glued.tgt.isRealization.rel_add _ _ _ _ hint hext
    refine tgt_ae_rep_add_stage d₁.glued.tgt hsum fun y v => ?_
    dsimp only
    have h1 : (y + L • planeDir 1) 1 - L = y 1 := by simp [planeDir]
    refine add_eq_of_eq_left
      (a' := neckCut98 (y 1) •
        S_q.g.toTrivialization.tgtTransport xq0 y
          ((S_q.g.toTrivialization.tgtTransport xt2 (y + L • planeDir 1)).symm
            ((neckCut17 ((y + L • planeDir 1 + (0 : ℝ) • planeDir 1) 1 - L) *
              glueCutNeg ((y + L • planeDir 1 + (0 : ℝ) • planeDir 1) 1 - L)) •
              ζ₂ (y + L • planeDir 1 + (0 : ℝ) • planeDir 1) v))) rfl ?_
    rw [clm_smul_te, ContinuousLinearEquiv.map_smul, ContinuousLinearEquiv.map_smul]
    simp only [zero_smul, add_zero, h1]
    by_cases hpos : 1 ≤ y 1
    · have hz0 : ζ₂ (y + L • planeDir 1) = 0 :=
        hv₂ _ (by
          have hy1 : (y + L • planeDir 1) 1 = y 1 + L := by simp [planeDir]
          linarith)
      rw [hz0]
      by_cases hlt : |y 1| < 3 / 2
      · rw [if_pos hlt]
        change _ = S_q.g.toTrivialization.tgtTransport xq0 y
          ((S_q.g.toTrivialization.tgtTransport xt2 (y + L • planeDir 1)).symm ((0 : PlaneCoord →L[ℝ] T.E) v))
        rw [clm_zero_te]
        simp only [map_zero, smul_zero, add_zero]
      · rw [if_neg hlt, clm_zero_te]
        simp only [map_zero, smul_zero, add_zero]
    · push_neg at hpos
      have hg1 : glueCutNeg (y 1) = 1 := by
        unfold glueCutNeg; rw [floerStep_zero_of_le_neg_one (by linarith), sub_zero]
      by_cases hlt : |y 1| < 3 / 2
      · rw [if_pos hlt]
        change _ = S_q.g.toTrivialization.tgtTransport xq0 y
          ((S_q.g.toTrivialization.tgtTransport xt2 (y + L • planeDir 1)).symm (ζ₂ (y + L • planeDir 1) v))
        by_cases hle1 : y 1 ≤ -1
        · have hs0 : floerStep (y 1) = 0 := floerStep_zero_of_le_neg_one hle1
          have hid := hc.hT2_tgt_id y hle1 hlt (ζ₂ (y + L • planeDir 1) v)
          have hinv_id : S_q.g.toTrivialization.tgtTransport xq0 y
              ((S_q.g.toTrivialization.tgtTransport xt2 (y + L • planeDir 1)).symm (ζ₂ (y + L • planeDir 1) v)) =
              ζ₂ (y + L • planeDir 1) v := by
            conv_lhs => rw [← hid]
            rw [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.apply_symm_apply]
          have h98 : neckCut98 (y 1) * neckCut17 (y 1) = neckCut17 (y 1) := by
            by_cases h9 : |y 1| ≤ 9 / 8
            · rw [neckCut98_eq_one h9, one_mul]
            · rw [neckCut17_eq_zero (le_of_not_ge h9), mul_zero]
          simp only [hg1, hs0, sub_zero, mul_one, smul_smul, h98]
          rw [hinv_id, ← add_smul]
          have : neckCut17 (y 1) + extCut17 (y 1) = 1 := by unfold extCut17; ring
          rw [this, one_smul]
        · have h17 : neckCut17 (y 1) = 1 := neckCut17_eq_one (abs_le.2 ⟨by linarith [not_le.1 hle1], by linarith⟩)
          have h98 : neckCut98 (y 1) = 1 := neckCut98_eq_one (abs_le.2 ⟨by linarith [not_le.1 hle1], by linarith⟩)
          have he17 : extCut17 (y 1) = 0 := extCut17_eq_zero (abs_le.2 ⟨by linarith [not_le.1 hle1], by linarith⟩)
          simp only [hg1, h17, h98, he17, one_mul, one_smul, zero_mul, zero_smul, add_zero]
      · rw [if_neg hlt]
        have h17 : neckCut17 (y 1) = 0 := neckCut17_eq_zero (by linarith [not_lt.1 hlt])
        have he17 : extCut17 (y 1) = 1 := extCut17_eq_one (by linarith [not_lt.1 hlt])
        have hs0 : floerStep (y 1) = 0 := floerStep_zero_of_le_neg_one (by
          rcases le_abs.1 (not_lt.1 hlt) with h | h <;> linarith)
        simp only [h17, he17, hs0, sub_zero, zero_mul, zero_smul, smul_zero, zero_add, one_mul, one_smul]
  exact d₁.glued.tgt.isRealization.rel_add _ _ _ _ hr1 hr2

/-- Construct `GluedSplitYData` on target spaces. -/
theorem exists_gluedSplitYData
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ)
    (hm : m₁.stage.path.matches m₂.stage.path)
    (A₁ A₂ : FloerTube q) (S_q : ConstOrbitSetup m₁ A₁)
    (G : FixedGluingConstants m₁ m₂ A₁ S_q)
    (P : TubeDeformThreshold m₁ m₂ A₁ A₂)
    (Q₁ : EndTailThreshold m₁ A₁) (Q₂ : PosEndTailThreshold m₂ A₁)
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
      (fun τ => (G.hV_iso _ (hUq_def τ)).choose)) :
    Nonempty (GluedSplitYData m₁ m₂ hm A₁ A₂ S_q G P Q₁ Q₂ L hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf) := by
  have hc := mk_gluedCollarProps m₁ m₂ hm A₁ A₂ S_q G P Q₁ Q₂ L hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf
  have hL_20 := hc.hL_20
  let d₁ := qf.F₀.d₁
  let xq0 : S_q.Uq := ⟨(neckDeformStage P L hL_nd 0).includeData, (G.hV_iso _ (hUq_def 0)).choose⟩
  let xt1 : S_q.Uq := ⟨(tail1Stage Q₁ (L / 2 - 4)
    (max_le ((le_max_left _ _).trans ((le_max_left _ _).trans hL_tail))
      (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)]))).includeData,
    (G.hV_iso _ hUq_t1).choose⟩
  let xt2 : S_q.Uq := ⟨(tail2Stage m₁ Q₂ (L / 2 - 4)
    (max_le ((le_max_right _ _).trans ((le_max_left _ _).trans hL_tail))
      (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)]))).includeData,
    (G.hV_iso _ hUq_t2).choose⟩
  have hfn2 : ContDiff ℝ ∞ (fun s : ℝ => floerStep s * neckCut17 s) :=
    floerStep_contDiff.mul neckCut17_contDiff
  have hfn3 : ContDiff ℝ ∞ (fun s : ℝ => (1 - floerStep s) * neckCut17 s) :=
    (contDiff_const.sub floerStep_contDiff).mul neckCut17_contDiff
  obtain ⟨to_xq0_t1, hto_xq0_t1⟩ := exists_compact_clm_tgt d₁.glued.tgt (S_q.g.toTrivialization.tgtModel xq0)
    (B := 9 / 8) (B' := 3 / 2) (by norm_num) (by norm_num) hc.hJ_xq0 hc.hu_xq0 hfn2
    (fun s hs => by simp [neckCut17_eq_zero hs])
  obtain ⟨xt1_to_m1_t, hxt1_to_m1_t⟩ := exists_shift_neg_clm_tgt (S_q.g.toTrivialization.tgtModel xt1) m₁.tgt
    (a := 0) (B' := L / 2 - 2) (B := L / 2 - 1) (by linarith)
    (fun s hs => by simpa only [sub_zero] using (hc.hJ_xt1 s hs).symm)
    (fun y hy => by simpa only [neg_zero, zero_smul, add_zero] using (hc.hu_xt1 y hy).symm)
    (φ := fun s => 1 - stepCutoff (-L + 2) (-L + 3) s)
    (contDiff_const.sub (stepCutoff_contDiff _ _))
    (Rφ := L) (cNeg := 1)
    (fun s hs => by dsimp only; rw [stepCutoff_eq_zero (by linarith) (by linarith)]; ring)
    (fun s hs => by dsimp only; rw [stepCutoff_eq_one (by linarith) (by linarith [hL_20])]; ring)
  obtain ⟨splitY₁_ext, hsplitY₁_ext⟩ := exists_shift_pos_clm_tgt d₁.glued.tgt m₁.tgt
    (a := L) (B' := 1) (B := 17 / 16) (by norm_num) hc.hJ_d1_m1 hc.hu_d1_m1
    (φ := fun s => extCut17 s * floerStep s) (extCut17_contDiff.mul floerStep_contDiff)
    (Rφ := 2) (cPos := 1)
    (fun s hs => by dsimp only; rw [extCut17_eq_one (by rw [abs_of_nonneg (by linarith)]; linarith), floerStep_one_of_one_le (by linarith), one_mul])
    (fun s hs => by
      dsimp only
      by_cases hm : s ≤ -1
      · rw [floerStep_zero_of_le_neg_one hm, mul_zero]
      · rw [extCut17_eq_zero (abs_le.2 ⟨by linarith [not_le.1 hm], hs⟩), zero_mul])
  obtain ⟨to_xq0_t2, hto_xq0_t2⟩ := exists_compact_clm_tgt d₁.glued.tgt (S_q.g.toTrivialization.tgtModel xq0)
    (B := 9 / 8) (B' := 3 / 2) (by norm_num) (by norm_num) hc.hJ_xq0 hc.hu_xq0 hfn3
    (fun s hs => by simp [neckCut17_eq_zero hs])
  obtain ⟨xt2_to_m2_t, hxt2_to_m2_t⟩ := exists_shift_pos_clm_tgt (S_q.g.toTrivialization.tgtModel xt2) m₂.tgt
    (a := 0) (B' := L / 2 - 2) (B := L / 2 - 1) (by linarith)
    (fun s hs => by simpa only [sub_zero] using (hc.hJ_xt2 s hs).symm)
    (fun y hy => by simpa only [neg_zero, zero_smul, add_zero] using (hc.hu_xt2 y hy).symm)
    (φ := fun s => stepCutoff (L - 3) (L - 2) s) (stepCutoff_contDiff _ _)
    (Rφ := L) (cPos := 1)
    (fun s hs => stepCutoff_eq_one (by linarith) (by linarith))
    (fun s hs => stepCutoff_eq_zero (by linarith) (by linarith [hL_20]))
  obtain ⟨splitY₂_ext, hsplitY₂_ext⟩ := exists_shift_neg_clm_tgt d₁.glued.tgt m₂.tgt
    (a := -L) (B' := 1) (B := 17 / 16) (by norm_num)
    (fun s hs => by simpa only [sub_neg_eq_add] using hc.hJ_d1_m2 s hs)
    (fun y hy => by simpa only [neg_neg] using hc.hu_d1_m2 y hy)
    (φ := fun s => extCut17 s * (1 - floerStep s)) (extCut17_contDiff.mul (contDiff_const.sub floerStep_contDiff))
    (Rφ := 2) (cNeg := 1)
    (fun s hs => by dsimp only; rw [extCut17_eq_one (by rw [abs_of_nonpos (by linarith)]; linarith), floerStep_zero_of_le_neg_one (by linarith), sub_zero, mul_one])
    (fun s hs => by
      dsimp only
      by_cases hp : 1 ≤ s
      · rw [floerStep_one_of_one_le hp, sub_self, mul_zero]
      · rw [extCut17_eq_zero (abs_le.2 ⟨by linarith, by linarith [not_le.1 hp]⟩), zero_mul])
  obtain ⟨m1_to_xt1_t, hm1_to_xt1_t⟩ := exists_shift_neg_clm_tgt m₁.tgt (S_q.g.toTrivialization.tgtModel xt1)
    (a := 0) (B' := L / 2 - 2) (B := L / 2 - 1) (by linarith)
    (fun s hs => by simpa only [sub_zero] using hc.hJ_xt1 s hs)
    (fun y hy => by simpa only [neg_zero, zero_smul, add_zero] using hc.hu_xt1 y hy)
    (φ := fun s => neckCut17 (s + L) * glueCutPos (s + L))
    ((neckCut17_contDiff.comp (contDiff_id.add contDiff_const)).mul
      ((floerStep_contDiff.comp (contDiff_id.add contDiff_const)).comp (contDiff_id.add contDiff_const)))
    (Rφ := L + 4) (cNeg := 0)
    (fun s hs => by dsimp only; rw [neckCut17_eq_zero (by rw [abs_of_nonpos (by linarith)]; linarith), zero_mul])
    (fun s hs => by dsimp only; rw [neckCut17_eq_zero (by rw [abs_of_nonneg (by linarith [hL_20])]; linarith [hL_20]), zero_mul])
  obtain ⟨xq0_to_d1_t, hxq0_to_d1_t⟩ := exists_compact_clm_tgt (S_q.g.toTrivialization.tgtModel xq0) d₁.glued.tgt
    (B := 5 / 4) (B' := 3 / 2) (by norm_num) (by norm_num)
    (fun s hs => (hc.hJ_xq0 s hs).symm) (fun y hy => (hc.hu_xq0 y hy).symm)
    neckCut98_contDiff (fun s hs => neckCut98_eq_zero hs)
  obtain ⟨glueY₁_ext, hglueY₁_ext⟩ := exists_shift_pos_clm_tgt m₁.tgt d₁.glued.tgt
    (a := -L) (B' := 1 - L) (B := 17 / 16 - L) (by norm_num)
    (fun s hs => by simpa only [sub_neg_eq_add, add_sub_cancel_right] using (hc.hJ_d1_m1 (s + L) (by linarith)).symm)
    (fun z hz => by
      have h1 : 1 < (z + L • planeDir 1) 1 := by
        have : (z + L • planeDir 1) 1 = z 1 + L := by simp [planeDir]
        rw [this]; linarith
      have h2 := hc.hu_d1_m1 (z + L • planeDir 1) h1
      have hcancel : z + L • planeDir 1 + (-L) • planeDir 1 = z := by
        rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
      rw [hcancel] at h2
      simpa only [neg_neg] using h2.symm)
    (φ := fun s => extCut17 (s + L) * floerStep (s + L))
    ((extCut17_contDiff.comp (contDiff_id.add contDiff_const)).mul
      (floerStep_contDiff.comp (contDiff_id.add contDiff_const)))
    (Rφ := L + 4) (cPos := 1)
    (fun s hs => by
      dsimp only
      rw [extCut17_eq_one (by rw [abs_of_nonneg (by linarith [hL_20])]; linarith [hL_20]),
        floerStep_one_of_one_le (by linarith [hL_20]), one_mul])
    (fun s hs => by
      dsimp only
      by_cases hneg : s + L ≤ -1
      · rw [floerStep_zero_of_le_neg_one hneg, mul_zero]
      · rw [extCut17_eq_zero (abs_le.2 ⟨by linarith [not_le.1 hneg], by linarith⟩), zero_mul])
  obtain ⟨m2_to_xt2_t, hm2_to_xt2_t⟩ := exists_shift_pos_clm_tgt m₂.tgt (S_q.g.toTrivialization.tgtModel xt2)
    (a := 0) (B' := L / 2 - 2) (B := L / 2 - 1) (by linarith)
    (fun s hs => by simpa only [sub_zero] using hc.hJ_xt2 s hs)
    (fun y hy => by simpa only [neg_zero, zero_smul, add_zero] using hc.hu_xt2 y hy)
    (φ := fun s => neckCut17 (s - L) * glueCutNeg (s - L))
    ((neckCut17_contDiff.comp (contDiff_id.sub contDiff_const)).mul
      ((contDiff_const.sub (floerStep_contDiff.comp (contDiff_id.sub contDiff_const))).comp (contDiff_id.sub contDiff_const)))
    (Rφ := L + 4) (cPos := 0)
    (fun s hs => by dsimp only; rw [neckCut17_eq_zero (by rw [abs_of_nonneg (by linarith)]; linarith), zero_mul])
    (fun s hs => by dsimp only; rw [neckCut17_eq_zero (by rw [abs_of_nonpos (by linarith [hL_20])]; linarith [hL_20]), zero_mul])
  obtain ⟨glueY₂_ext, hglueY₂_ext⟩ := exists_shift_neg_clm_tgt m₂.tgt d₁.glued.tgt
    (a := L) (B' := 1 - L) (B := 17 / 16 - L) (by norm_num)
    (fun s hs => by simpa only [sub_add_cancel] using (hc.hJ_d1_m2 (s - L) (by linarith)).symm)
    (fun z hz => by
      have h1 : (z + (-L) • planeDir 1) 1 < -1 := by
        have : (z + (-L) • planeDir 1) 1 = z 1 - L := by simp [planeDir]; ring
        rw [this]; linarith
      have h2 := hc.hu_d1_m2 (z + (-L) • planeDir 1) h1
      have hcancel : z + (-L) • planeDir 1 + L • planeDir 1 = z := by
        rw [add_assoc, ← add_smul, neg_add_cancel, zero_smul, add_zero]
      rw [hcancel] at h2
      exact h2.symm)
    (φ := fun s => extCut17 (s - L) * (1 - floerStep (s - L)))
    ((extCut17_contDiff.comp (contDiff_id.sub contDiff_const)).mul
      (contDiff_const.sub (floerStep_contDiff.comp (contDiff_id.sub contDiff_const))))
    (Rφ := L + 4) (cNeg := 1)
    (fun s hs => by
      dsimp only
      rw [extCut17_eq_one (by rw [abs_of_nonpos (by linarith [hL_20])]; linarith [hL_20]),
        floerStep_zero_of_le_neg_one (by linarith [hL_20]), sub_zero, mul_one])
    (fun s hs => by
      dsimp only
      by_cases hpos : 1 ≤ s - L
      · rw [floerStep_one_of_one_le hpos, sub_self, mul_zero]
      · rw [extCut17_eq_zero (abs_le.2 ⟨by linarith, by linarith [not_le.1 hpos]⟩), zero_mul])
  let C : SplitYCore m₁ m₂ hm A₁ A₂ S_q G P Q₁ Q₂ L hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf :=
    { to_xq0_t1, hto_xq0_t1, xt1_to_m1_t, hxt1_to_m1_t, splitY₁_ext, hsplitY₁_ext,
      to_xq0_t2, hto_xq0_t2, xt2_to_m2_t, hxt2_to_m2_t, splitY₂_ext, hsplitY₂_ext,
      m1_to_xt1_t, hm1_to_xt1_t, xq0_to_d1_t, hxq0_to_d1_t, glueY₁_ext, hglueY₁_ext,
      m2_to_xt2_t, hm2_to_xt2_t, glueY₂_ext, hglueY₂_ext }
  exact ⟨{
    splitY := C.splitY₁.prod C.splitY₂
    glueY := C.glueY₁.comp (ContinuousLinearMap.fst ℝ m₁.Y m₂.Y) +
      C.glueY₂.comp (ContinuousLinearMap.snd ℝ m₁.Y m₂.Y)
    glueY_comp_splitY := glueY_comp_splitY_of_core hc C
    splitY_rep := splitY_rep_of_core hc C
    glueY_rep := glueY_rep_of_core hc C }⟩

end GluedSplitYSection

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal

end
