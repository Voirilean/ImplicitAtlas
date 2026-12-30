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

section GluedSplitWSection

variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}

/-- Source-space splitting/gluing CLM package. -/
structure GluedSplitWData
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
  splitW : qf.F₀.d₁.glued.W →L[ℝ] m₁.W × m₂.W
  glueW : m₁.W × m₂.W →L[ℝ] qf.F₀.d₁.glued.W
  glueW_comp_splitW : glueW.comp splitW = ContinuousLinearMap.id ℝ qf.F₀.d₁.glued.W
  splitW_rep : ∀ (w : qf.F₀.d₁.glued.W) (ξ : PlaneCoord → T.E), qf.F₀.d₁.glued.src.rel w ξ →
    let xq0 : S_q.Uq := ⟨(neckDeformStage P L hL_nd 0).includeData, (G.hV_iso _ (hUq_def 0)).choose⟩
    let xt1 : S_q.Uq := ⟨(tail1Stage Q₁ (L / 2 - 4)
      (max_le ((le_max_left _ _).trans ((le_max_left _ _).trans hL_tail))
        (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)]))).includeData,
      (G.hV_iso _ hUq_t1).choose⟩
    let xt2 : S_q.Uq := ⟨(tail2Stage m₁ Q₂ (L / 2 - 4)
      (max_le ((le_max_right _ _).trans ((le_max_left _ _).trans hL_tail))
        (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)]))).includeData,
      (G.hV_iso _ hUq_t2).choose⟩
    let T₁ (y : PlaneCoord) (v : T.E) : T.E :=
      if |y 1| < 3 / 2 then
        S_q.g.toTrivialization.srcTransport xt1 (y + (-L) • planeDir 1)
          ((S_q.g.toTrivialization.srcTransport xq0 y).symm v)
      else v
    let T₂ (y : PlaneCoord) (v : T.E) : T.E :=
      if |y 1| < 3 / 2 then
        S_q.g.toTrivialization.srcTransport xt2 (y + L • planeDir 1)
          ((S_q.g.toTrivialization.srcTransport xq0 y).symm v)
      else v
    m₁.src.rel (splitW w).1 (fun z => floerStep (z 1 + L) • T₁ (z + L • planeDir 1) (ξ (z + L • planeDir 1))) ∧
    m₂.src.rel (splitW w).2 (fun z => (1 - floerStep (z 1 - L)) • T₂ (z + (-L) • planeDir 1) (ξ (z + (-L) • planeDir 1)))
  glueW_rep : ∀ (u₁ : m₁.W) (u₂ : m₂.W) (ζ₁ ζ₂ : PlaneCoord → T.E),
    m₁.src.rel u₁ ζ₁ → m₂.src.rel u₂ ζ₂ →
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
    qf.F₀.d₁.glued.src.rel (glueW (u₁, u₂)) (fun y =>
      (if |y 1| < 3 / 2 then
        S_q.g.toTrivialization.srcTransport xq0 y
          ((S_q.g.toTrivialization.srcTransport xt1 (y + (-L) • planeDir 1)).symm (ζ₁ (y + (-L) • planeDir 1)))
      else ζ₁ (y + (-L) • planeDir 1)) +
      (if |y 1| < 3 / 2 then
        S_q.g.toTrivialization.srcTransport xq0 y
          ((S_q.g.toTrivialization.srcTransport xt2 (y + L • planeDir 1)).symm (ζ₂ (y + L • planeDir 1)))
      else ζ₂ (y + L • planeDir 1)))

private structure SplitWCore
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
  to_xq0_s1 : qf.F₀.d₁.glued.W →L[ℝ] S_q.g.toTrivialization.Ws
    ⟨(neckDeformStage P L hL_nd 0).includeData, (G.hV_iso _ (hUq_def 0)).choose⟩
  hto_xq0_s1 : ∀ (w : qf.F₀.d₁.glued.W) (ξ : PlaneCoord → T.E), qf.F₀.d₁.glued.src.rel w ξ →
    (S_q.g.toTrivialization.srcModel ⟨(neckDeformStage P L hL_nd 0).includeData, (G.hV_iso _ (hUq_def 0)).choose⟩).rel
      (to_xq0_s1 w) (fun y => (floerStep (y 1) * neckCut17 (y 1)) • ξ y)
  xt1_to_m1_s : S_q.g.toTrivialization.Ws
    ⟨(tail1Stage Q₁ (L / 2 - 4)
      (max_le ((le_max_left _ _).trans ((le_max_left _ _).trans hL_tail))
        (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)]))).includeData,
      (G.hV_iso _ hUq_t1).choose⟩ →L[ℝ] m₁.W
  hxt1_to_m1_s : ∀ (w : S_q.g.toTrivialization.Ws
      ⟨(tail1Stage Q₁ (L / 2 - 4)
        (max_le ((le_max_left _ _).trans ((le_max_left _ _).trans hL_tail))
          (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)]))).includeData,
        (G.hV_iso _ hUq_t1).choose⟩) (ξ : PlaneCoord → T.E), (S_q.g.toTrivialization.srcModel
      ⟨(tail1Stage Q₁ (L / 2 - 4)
        (max_le ((le_max_left _ _).trans ((le_max_left _ _).trans hL_tail))
          (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)]))).includeData,
        (G.hV_iso _ hUq_t1).choose⟩).rel w ξ →
    m₁.src.rel (xt1_to_m1_s w) (fun z => (1 - stepCutoff (-L + 2) (-L + 3) ((z + (0 : ℝ) • planeDir 1) 1)) •
      ξ (z + (0 : ℝ) • planeDir 1))
  splitW₁_ext : qf.F₀.d₁.glued.W →L[ℝ] m₁.W
  hsplitW₁_ext : ∀ (w : qf.F₀.d₁.glued.W) (ξ : PlaneCoord → T.E), qf.F₀.d₁.glued.src.rel w ξ →
    m₁.src.rel (splitW₁_ext w) (fun z => (extCut17 ((z + L • planeDir 1) 1) * floerStep ((z + L • planeDir 1) 1)) •
      ξ (z + L • planeDir 1))
  to_xq0_s2 : qf.F₀.d₁.glued.W →L[ℝ] S_q.g.toTrivialization.Ws
    ⟨(neckDeformStage P L hL_nd 0).includeData, (G.hV_iso _ (hUq_def 0)).choose⟩
  hto_xq0_s2 : ∀ (w : qf.F₀.d₁.glued.W) (ξ : PlaneCoord → T.E), qf.F₀.d₁.glued.src.rel w ξ →
    (S_q.g.toTrivialization.srcModel ⟨(neckDeformStage P L hL_nd 0).includeData, (G.hV_iso _ (hUq_def 0)).choose⟩).rel
      (to_xq0_s2 w) (fun y => ((1 - floerStep (y 1)) * neckCut17 (y 1)) • ξ y)
  xt2_to_m2_s : S_q.g.toTrivialization.Ws
    ⟨(tail2Stage m₁ Q₂ (L / 2 - 4)
      (max_le ((le_max_right _ _).trans ((le_max_left _ _).trans hL_tail))
        (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)]))).includeData,
      (G.hV_iso _ hUq_t2).choose⟩ →L[ℝ] m₂.W
  hxt2_to_m2_s : ∀ (w : S_q.g.toTrivialization.Ws
      ⟨(tail2Stage m₁ Q₂ (L / 2 - 4)
        (max_le ((le_max_right _ _).trans ((le_max_left _ _).trans hL_tail))
          (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)]))).includeData,
        (G.hV_iso _ hUq_t2).choose⟩) (ξ : PlaneCoord → T.E), (S_q.g.toTrivialization.srcModel
      ⟨(tail2Stage m₁ Q₂ (L / 2 - 4)
        (max_le ((le_max_right _ _).trans ((le_max_left _ _).trans hL_tail))
          (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)]))).includeData,
        (G.hV_iso _ hUq_t2).choose⟩).rel w ξ →
    m₂.src.rel (xt2_to_m2_s w) (fun z => stepCutoff (L - 3) (L - 2) ((z + (0 : ℝ) • planeDir 1) 1) •
      ξ (z + (0 : ℝ) • planeDir 1))
  splitW₂_ext : qf.F₀.d₁.glued.W →L[ℝ] m₂.W
  hsplitW₂_ext : ∀ (w : qf.F₀.d₁.glued.W) (ξ : PlaneCoord → T.E), qf.F₀.d₁.glued.src.rel w ξ →
    m₂.src.rel (splitW₂_ext w) (fun z => (extCut17 ((z + (-L) • planeDir 1) 1) * (1 - floerStep ((z + (-L) • planeDir 1) 1))) •
      ξ (z + (-L) • planeDir 1))
  m1_to_xt1_s : m₁.W →L[ℝ] S_q.g.toTrivialization.Ws
    ⟨(tail1Stage Q₁ (L / 2 - 4)
      (max_le ((le_max_left _ _).trans ((le_max_left _ _).trans hL_tail))
        (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)]))).includeData,
      (G.hV_iso _ hUq_t1).choose⟩
  hm1_to_xt1_s : ∀ (w : m₁.W) (ξ : PlaneCoord → T.E), m₁.src.rel w ξ →
    (S_q.g.toTrivialization.srcModel
      ⟨(tail1Stage Q₁ (L / 2 - 4)
        (max_le ((le_max_left _ _).trans ((le_max_left _ _).trans hL_tail))
          (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)]))).includeData,
        (G.hV_iso _ hUq_t1).choose⟩).rel (m1_to_xt1_s w)
      (fun z => (neckCut17 ((z + (0 : ℝ) • planeDir 1) 1 + L) * glueCutPos ((z + (0 : ℝ) • planeDir 1) 1 + L)) •
        ξ (z + (0 : ℝ) • planeDir 1))
  xq0_to_d1_s : S_q.g.toTrivialization.Ws
    ⟨(neckDeformStage P L hL_nd 0).includeData, (G.hV_iso _ (hUq_def 0)).choose⟩ →L[ℝ] qf.F₀.d₁.glued.W
  hxq0_to_d1_s : ∀ (w : S_q.g.toTrivialization.Ws
      ⟨(neckDeformStage P L hL_nd 0).includeData, (G.hV_iso _ (hUq_def 0)).choose⟩) (ξ : PlaneCoord → T.E),
    (S_q.g.toTrivialization.srcModel
      ⟨(neckDeformStage P L hL_nd 0).includeData, (G.hV_iso _ (hUq_def 0)).choose⟩).rel w ξ →
    qf.F₀.d₁.glued.src.rel (xq0_to_d1_s w) (fun y => neckCut98 (y 1) • ξ y)
  glueW₁_ext : m₁.W →L[ℝ] qf.F₀.d₁.glued.W
  hglueW₁_ext : ∀ (w : m₁.W) (ξ : PlaneCoord → T.E), m₁.src.rel w ξ →
    qf.F₀.d₁.glued.src.rel (glueW₁_ext w)
      (fun y => (extCut17 ((y + (-L) • planeDir 1) 1 + L) * floerStep ((y + (-L) • planeDir 1) 1 + L)) •
        ξ (y + (-L) • planeDir 1))
  m2_to_xt2_s : m₂.W →L[ℝ] S_q.g.toTrivialization.Ws
    ⟨(tail2Stage m₁ Q₂ (L / 2 - 4)
      (max_le ((le_max_right _ _).trans ((le_max_left _ _).trans hL_tail))
        (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)]))).includeData,
      (G.hV_iso _ hUq_t2).choose⟩
  hm2_to_xt2_s : ∀ (w : m₂.W) (ξ : PlaneCoord → T.E), m₂.src.rel w ξ →
    (S_q.g.toTrivialization.srcModel
      ⟨(tail2Stage m₁ Q₂ (L / 2 - 4)
        (max_le ((le_max_right _ _).trans ((le_max_left _ _).trans hL_tail))
          (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)]))).includeData,
        (G.hV_iso _ hUq_t2).choose⟩).rel (m2_to_xt2_s w)
      (fun z => (neckCut17 ((z + (0 : ℝ) • planeDir 1) 1 - L) * glueCutNeg ((z + (0 : ℝ) • planeDir 1) 1 - L)) •
        ξ (z + (0 : ℝ) • planeDir 1))
  glueW₂_ext : m₂.W →L[ℝ] qf.F₀.d₁.glued.W
  hglueW₂_ext : ∀ (w : m₂.W) (ξ : PlaneCoord → T.E), m₂.src.rel w ξ →
    qf.F₀.d₁.glued.src.rel (glueW₂_ext w)
      (fun y => (extCut17 ((y + L • planeDir 1) 1 - L) * (1 - floerStep ((y + L • planeDir 1) 1 - L))) •
        ξ (y + L • planeDir 1))

private def SplitWCore.splitW₁ {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {hm : m₁.stage.path.matches m₂.stage.path} {A₁ A₂ : FloerTube q} {S_q : ConstOrbitSetup m₁ A₁}
    {G : FixedGluingConstants m₁ m₂ A₁ S_q} {P : TubeDeformThreshold m₁ m₂ A₁ A₂}
    {Q₁ : EndTailThreshold m₁ A₁} {Q₂ : PosEndTailThreshold m₂ A₁}
    {L : ℝ} {hL_nd : neckDeformMinL P ≤ L} {hL_R : (max m₁.R m₂.R : ℝ) ≤ L / 2 - 4}
    {hL_tail : max (max Q₁.N Q₂.N) (G.M_all + 8) ≤ L / 2 - 4}
    {hUq_def hUq_t1 hUq_t2 qf}
    (C : SplitWCore m₁ m₂ hm A₁ A₂ S_q G P Q₁ Q₂ L hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf) :
    qf.F₀.d₁.glued.W →L[ℝ] m₁.W :=
  C.xt1_to_m1_s.comp ((S_q.g.toTrivialization.srcIso _).toContinuousLinearMap.comp
    ((sqShiftSrc S_q L).comp (((S_q.g.toTrivialization.srcIso _).symm).toContinuousLinearMap.comp C.to_xq0_s1))) +
  C.splitW₁_ext

private def SplitWCore.splitW₂ {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {hm : m₁.stage.path.matches m₂.stage.path} {A₁ A₂ : FloerTube q} {S_q : ConstOrbitSetup m₁ A₁}
    {G : FixedGluingConstants m₁ m₂ A₁ S_q} {P : TubeDeformThreshold m₁ m₂ A₁ A₂}
    {Q₁ : EndTailThreshold m₁ A₁} {Q₂ : PosEndTailThreshold m₂ A₁}
    {L : ℝ} {hL_nd : neckDeformMinL P ≤ L} {hL_R : (max m₁.R m₂.R : ℝ) ≤ L / 2 - 4}
    {hL_tail : max (max Q₁.N Q₂.N) (G.M_all + 8) ≤ L / 2 - 4}
    {hUq_def hUq_t1 hUq_t2 qf}
    (C : SplitWCore m₁ m₂ hm A₁ A₂ S_q G P Q₁ Q₂ L hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf) :
    qf.F₀.d₁.glued.W →L[ℝ] m₂.W :=
  C.xt2_to_m2_s.comp ((S_q.g.toTrivialization.srcIso _).toContinuousLinearMap.comp
    ((sqShiftSrc S_q (-L)).comp (((S_q.g.toTrivialization.srcIso _).symm).toContinuousLinearMap.comp C.to_xq0_s2))) +
  C.splitW₂_ext

private def SplitWCore.glueW₁ {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {hm : m₁.stage.path.matches m₂.stage.path} {A₁ A₂ : FloerTube q} {S_q : ConstOrbitSetup m₁ A₁}
    {G : FixedGluingConstants m₁ m₂ A₁ S_q} {P : TubeDeformThreshold m₁ m₂ A₁ A₂}
    {Q₁ : EndTailThreshold m₁ A₁} {Q₂ : PosEndTailThreshold m₂ A₁}
    {L : ℝ} {hL_nd : neckDeformMinL P ≤ L} {hL_R : (max m₁.R m₂.R : ℝ) ≤ L / 2 - 4}
    {hL_tail : max (max Q₁.N Q₂.N) (G.M_all + 8) ≤ L / 2 - 4}
    {hUq_def hUq_t1 hUq_t2 qf}
    (C : SplitWCore m₁ m₂ hm A₁ A₂ S_q G P Q₁ Q₂ L hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf) :
    m₁.W →L[ℝ] qf.F₀.d₁.glued.W :=
  C.xq0_to_d1_s.comp ((S_q.g.toTrivialization.srcIso _).toContinuousLinearMap.comp
    ((sqShiftSrc S_q (-L)).comp (((S_q.g.toTrivialization.srcIso _).symm).toContinuousLinearMap.comp C.m1_to_xt1_s))) +
  C.glueW₁_ext

private def SplitWCore.glueW₂ {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {hm : m₁.stage.path.matches m₂.stage.path} {A₁ A₂ : FloerTube q} {S_q : ConstOrbitSetup m₁ A₁}
    {G : FixedGluingConstants m₁ m₂ A₁ S_q} {P : TubeDeformThreshold m₁ m₂ A₁ A₂}
    {Q₁ : EndTailThreshold m₁ A₁} {Q₂ : PosEndTailThreshold m₂ A₁}
    {L : ℝ} {hL_nd : neckDeformMinL P ≤ L} {hL_R : (max m₁.R m₂.R : ℝ) ≤ L / 2 - 4}
    {hL_tail : max (max Q₁.N Q₂.N) (G.M_all + 8) ≤ L / 2 - 4}
    {hUq_def hUq_t1 hUq_t2 qf}
    (C : SplitWCore m₁ m₂ hm A₁ A₂ S_q G P Q₁ Q₂ L hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf) :
    m₂.W →L[ℝ] qf.F₀.d₁.glued.W :=
  C.xq0_to_d1_s.comp ((S_q.g.toTrivialization.srcIso _).toContinuousLinearMap.comp
    ((sqShiftSrc S_q L).comp (((S_q.g.toTrivialization.srcIso _).symm).toContinuousLinearMap.comp C.m2_to_xt2_s))) +
  C.glueW₂_ext

private theorem splitW_rep_of_core
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {hm : m₁.stage.path.matches m₂.stage.path} {A₁ A₂ : FloerTube q} {S_q : ConstOrbitSetup m₁ A₁}
    {G : FixedGluingConstants m₁ m₂ A₁ S_q} {P : TubeDeformThreshold m₁ m₂ A₁ A₂}
    {Q₁ : EndTailThreshold m₁ A₁} {Q₂ : PosEndTailThreshold m₂ A₁}
    {L : ℝ} {hL_nd : neckDeformMinL P ≤ L} {hL_R : (max m₁.R m₂.R : ℝ) ≤ L / 2 - 4}
    {hL_tail : max (max Q₁.N Q₂.N) (G.M_all + 8) ≤ L / 2 - 4}
    {hUq_def hUq_t1 hUq_t2 qf}
    (hc : GluedCollarProps m₁ m₂ hm A₁ A₂ S_q G P Q₁ Q₂ L hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf)
    (C : SplitWCore m₁ m₂ hm A₁ A₂ S_q G P Q₁ Q₂ L hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf)
    (w : qf.F₀.d₁.glued.W) (ξ : PlaneCoord → T.E) (hξ : qf.F₀.d₁.glued.src.rel w ξ) :
    let xq0 : S_q.Uq := ⟨(neckDeformStage P L hL_nd 0).includeData, (G.hV_iso _ (hUq_def 0)).choose⟩
    let xt1 : S_q.Uq := ⟨(tail1Stage Q₁ (L / 2 - 4)
      (max_le ((le_max_left _ _).trans ((le_max_left _ _).trans hL_tail))
        (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)]))).includeData,
      (G.hV_iso _ hUq_t1).choose⟩
    let xt2 : S_q.Uq := ⟨(tail2Stage m₁ Q₂ (L / 2 - 4)
      (max_le ((le_max_right _ _).trans ((le_max_left _ _).trans hL_tail))
        (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)]))).includeData,
      (G.hV_iso _ hUq_t2).choose⟩
    let T₁ (y : PlaneCoord) (v : T.E) : T.E :=
      if |y 1| < 3 / 2 then
        S_q.g.toTrivialization.srcTransport xt1 (y + (-L) • planeDir 1)
          ((S_q.g.toTrivialization.srcTransport xq0 y).symm v)
      else v
    let T₂ (y : PlaneCoord) (v : T.E) : T.E :=
      if |y 1| < 3 / 2 then
        S_q.g.toTrivialization.srcTransport xt2 (y + L • planeDir 1)
          ((S_q.g.toTrivialization.srcTransport xq0 y).symm v)
      else v
    m₁.src.rel (C.splitW₁ w) (fun z => floerStep (z 1 + L) • T₁ (z + L • planeDir 1) (ξ (z + L • planeDir 1))) ∧
    m₂.src.rel (C.splitW₂ w) (fun z => (1 - floerStep (z 1 - L)) • T₂ (z + (-L) • planeDir 1) (ξ (z + (-L) • planeDir 1))) := by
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
  · have h1 := C.hto_xq0_s1 w ξ hξ
    have h2 := srcIso_symm_rep_gs S_q xq0.2 _ _ h1
    have h3 := sqShiftSrc_rep S_q L _ _ h2
    have h4 := S_q.g.toTrivialization.src_rep xt1 _ _ h3
    have h5 := C.hxt1_to_m1_s _ _ h4
    have h6 := C.hsplitW₁_ext w ξ hξ
    have hsum := m₁.src.isRealization.rel_add _ _ _ _ h5 h6
    have hae : ∀ᵐ z : PlaneCoord,
        ((1 - stepCutoff (-L + 2) (-L + 3) ((z + (0 : ℝ) • planeDir 1) 1)) •
          @id T.E (S_q.g.toTrivialization.srcTransport xt1 (z + (0 : ℝ) • planeDir 1)
            ((S_q.g.toTrivialization.srcTransport xq0 (z + (0 : ℝ) • planeDir 1 + L • planeDir 1)).symm
              ((floerStep ((z + (0 : ℝ) • planeDir 1 + L • planeDir 1) 1) *
                neckCut17 ((z + (0 : ℝ) • planeDir 1 + L • planeDir 1) 1)) •
                ξ (z + (0 : ℝ) • planeDir 1 + L • planeDir 1))))) +
        (extCut17 ((z + L • planeDir 1) 1) * floerStep ((z + L • planeDir 1) 1)) • ξ (z + L • planeDir 1) =
        floerStep (z 1 + L) •
          (if |(z + L • planeDir 1) 1| < 3 / 2 then
            @id T.E (S_q.g.toTrivialization.srcTransport xt1 (z + L • planeDir 1 + (-L) • planeDir 1)
              ((S_q.g.toTrivialization.srcTransport xq0 (z + L • planeDir 1)).symm (ξ (z + L • planeDir 1))))
          else ξ (z + L • planeDir 1)) := Filter.Eventually.of_forall fun z => by
      simp only [id_eq, zero_smul, add_zero]
      have hz1 : (z + L • planeDir 1) 1 = z 1 + L := by simp [planeDir]
      have hcancel : z + L • planeDir 1 + (-L) • planeDir 1 = z := by
        rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
      rw [hz1, hcancel]
      by_cases hlt : |z 1 + L| < 3 / 2
      · rw [if_pos hlt]
        have hcut1 : 1 - stepCutoff (-L + 2) (-L + 3) (z 1) = 1 := by
          rw [stepCutoff_eq_zero (by linarith) (by linarith [(abs_lt.1 hlt).2])]; ring
        rw [hcut1, one_smul, _root_.map_smul, _root_.map_smul]
        by_cases hneg : z 1 + L ≤ -1
        · simp [floerStep_zero_of_le_neg_one hneg]
        · by_cases hge1 : 1 ≤ z 1 + L
          · have hid := hc.hT1_src_id (z + L • planeDir 1) (by rwa [hz1]) (by rwa [hz1]) (ξ (z + L • planeDir 1))
            rw [hcancel] at hid
            rw [hid, ← add_smul]
            congr 1; unfold extCut17; ring
          · have h17 : neckCut17 (z 1 + L) = 1 := neckCut17_eq_one (abs_le.2 ⟨by linarith [not_le.1 hneg], by linarith [not_le.1 hge1]⟩)
            have he17 : extCut17 (z 1 + L) = 0 := extCut17_eq_zero (abs_le.2 ⟨by linarith [not_le.1 hneg], by linarith [not_le.1 hge1]⟩)
            simp [h17, he17]
      · rw [if_neg hlt]
        have h17 : neckCut17 (z 1 + L) = 0 := neckCut17_eq_zero (by linarith [not_lt.1 hlt])
        have he17 : extCut17 (z 1 + L) = 1 := extCut17_eq_one (by linarith [not_lt.1 hlt])
        simp [h17, he17]
    exact m₁.src.ae_rep (C.splitW₁ w) _ _ hsum hae
      ((alongSet_congr (m₁.src.isRealization.rep_mem _ _ hsum) (hae.mono fun _ h => h.symm)).1)
  · have h1 := C.hto_xq0_s2 w ξ hξ
    have h2 := srcIso_symm_rep_gs S_q xq0.2 _ _ h1
    have h3 := sqShiftSrc_rep S_q (-L) _ _ h2
    have h4 := S_q.g.toTrivialization.src_rep xt2 _ _ h3
    have h5 := C.hxt2_to_m2_s _ _ h4
    have h6 := C.hsplitW₂_ext w ξ hξ
    have hsum := m₂.src.isRealization.rel_add _ _ _ _ h5 h6
    have hae : ∀ᵐ z : PlaneCoord,
        ((stepCutoff (L - 3) (L - 2) ((z + (0 : ℝ) • planeDir 1) 1)) •
          @id T.E (S_q.g.toTrivialization.srcTransport xt2 (z + (0 : ℝ) • planeDir 1)
            ((S_q.g.toTrivialization.srcTransport xq0 (z + (0 : ℝ) • planeDir 1 + (-L) • planeDir 1)).symm
              (((1 - floerStep ((z + (0 : ℝ) • planeDir 1 + (-L) • planeDir 1) 1)) *
                neckCut17 ((z + (0 : ℝ) • planeDir 1 + (-L) • planeDir 1) 1)) •
                ξ (z + (0 : ℝ) • planeDir 1 + (-L) • planeDir 1))))) +
        (extCut17 ((z + (-L) • planeDir 1) 1) * (1 - floerStep ((z + (-L) • planeDir 1) 1))) • ξ (z + (-L) • planeDir 1) =
        (1 - floerStep (z 1 - L)) •
          (if |(z + (-L) • planeDir 1) 1| < 3 / 2 then
            @id T.E (S_q.g.toTrivialization.srcTransport xt2 (z + (-L) • planeDir 1 + L • planeDir 1)
              ((S_q.g.toTrivialization.srcTransport xq0 (z + (-L) • planeDir 1)).symm (ξ (z + (-L) • planeDir 1))))
          else ξ (z + (-L) • planeDir 1)) := Filter.Eventually.of_forall fun z => by
      simp only [id_eq, zero_smul, add_zero]
      have hz1 : (z + (-L) • planeDir 1) 1 = z 1 - L := by simp [planeDir]; ring
      have hcancel : z + (-L) • planeDir 1 + L • planeDir 1 = z := by
        rw [add_assoc, ← add_smul, neg_add_cancel, zero_smul, add_zero]
      rw [hz1, hcancel]
      by_cases hlt : |z 1 - L| < 3 / 2
      · rw [if_pos hlt]
        have hcut1 : stepCutoff (L - 3) (L - 2) (z 1) = 1 :=
          stepCutoff_eq_one (by linarith) (by linarith [(abs_lt.1 hlt).1])
        rw [hcut1, one_smul, _root_.map_smul, _root_.map_smul]
        by_cases hpos : 1 ≤ z 1 - L
        · simp [floerStep_one_of_one_le hpos]
        · by_cases hle1 : z 1 - L ≤ -1
          · have hid := hc.hT2_src_id (z + (-L) • planeDir 1) (by rwa [hz1]) (by rwa [hz1]) (ξ (z + (-L) • planeDir 1))
            rw [hcancel] at hid
            rw [hid, ← add_smul]
            congr 1; unfold extCut17; ring
          · have h17 : neckCut17 (z 1 - L) = 1 := neckCut17_eq_one (abs_le.2 ⟨by linarith [not_le.1 hle1], by linarith [not_le.1 hpos]⟩)
            have he17 : extCut17 (z 1 - L) = 0 := extCut17_eq_zero (abs_le.2 ⟨by linarith [not_le.1 hle1], by linarith [not_le.1 hpos]⟩)
            simp [h17, he17]
      · rw [if_neg hlt]
        have h17 : neckCut17 (z 1 - L) = 0 := neckCut17_eq_zero (by linarith [not_lt.1 hlt])
        have he17 : extCut17 (z 1 - L) = 1 := extCut17_eq_one (by linarith [not_lt.1 hlt])
        simp [h17, he17]
    exact m₂.src.ae_rep (C.splitW₂ w) _ _ hsum hae
      ((alongSet_congr (m₂.src.isRealization.rep_mem _ _ hsum) (hae.mono fun _ h => h.symm)).1)

private theorem glueW_comp_splitW_of_core
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {hm : m₁.stage.path.matches m₂.stage.path} {A₁ A₂ : FloerTube q} {S_q : ConstOrbitSetup m₁ A₁}
    {G : FixedGluingConstants m₁ m₂ A₁ S_q} {P : TubeDeformThreshold m₁ m₂ A₁ A₂}
    {Q₁ : EndTailThreshold m₁ A₁} {Q₂ : PosEndTailThreshold m₂ A₁}
    {L : ℝ} {hL_nd : neckDeformMinL P ≤ L} {hL_R : (max m₁.R m₂.R : ℝ) ≤ L / 2 - 4}
    {hL_tail : max (max Q₁.N Q₂.N) (G.M_all + 8) ≤ L / 2 - 4}
    {hUq_def hUq_t1 hUq_t2 qf}
    (hc : GluedCollarProps m₁ m₂ hm A₁ A₂ S_q G P Q₁ Q₂ L hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf)
    (C : SplitWCore m₁ m₂ hm A₁ A₂ S_q G P Q₁ Q₂ L hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf) :
    (C.glueW₁.comp (ContinuousLinearMap.fst ℝ m₁.W m₂.W) +
      C.glueW₂.comp (ContinuousLinearMap.snd ℝ m₁.W m₂.W)).comp (C.splitW₁.prod C.splitW₂) =
      ContinuousLinearMap.id ℝ qf.F₀.d₁.glued.W := by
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
  obtain ⟨ξ, hξ⟩ := d₁.glued.src.isRealization.exists_rep w
  obtain ⟨hsw1, hsw2⟩ := splitW_rep_of_core hc C w ξ hξ
  have hrel_g1 : d₁.glued.src.rel (C.glueW₁ (C.splitW₁ w)) (fun y => floerStep (y 1) • ξ y) := by
    have hm1 := C.hm1_to_xt1_s (C.splitW₁ w) _ hsw1
    have hinv1 := srcIso_symm_rep_gs S_q xt1.2 _ _ hm1
    have hsh := sqShiftSrc_rep S_q (-L) _ _ hinv1
    have hxq := S_q.g.toTrivialization.src_rep xq0 _ _ hsh
    have hint := C.hxq0_to_d1_s _ _ hxq
    have hext := C.hglueW₁_ext (C.splitW₁ w) _ hsw1
    have hsum := d₁.glued.src.isRealization.rel_add _ _ _ _ hint hext
    have hae : ∀ᵐ y : PlaneCoord,
        (neckCut98 (y 1) • @id T.E (S_q.g.toTrivialization.srcTransport xq0 y
          ((S_q.g.toTrivialization.srcTransport xt1 (y + (-L) • planeDir 1)).symm
            ((neckCut17 ((y + (-L) • planeDir 1 + (0 : ℝ) • planeDir 1) 1 + L) *
              glueCutPos ((y + (-L) • planeDir 1 + (0 : ℝ) • planeDir 1) 1 + L)) •
              (floerStep ((y + (-L) • planeDir 1 + (0 : ℝ) • planeDir 1) 1 + L) •
                (if |(y + (-L) • planeDir 1 + (0 : ℝ) • planeDir 1 + L • planeDir 1) 1| < 3 / 2 then
                  @id T.E (S_q.g.toTrivialization.srcTransport xt1 (y + (-L) • planeDir 1 + (0 : ℝ) • planeDir 1 + L • planeDir 1 + (-L) • planeDir 1)
                    ((S_q.g.toTrivialization.srcTransport xq0 (y + (-L) • planeDir 1 + (0 : ℝ) • planeDir 1 + L • planeDir 1)).symm
                      (ξ (y + (-L) • planeDir 1 + (0 : ℝ) • planeDir 1 + L • planeDir 1))))
                else ξ (y + (-L) • planeDir 1 + (0 : ℝ) • planeDir 1 + L • planeDir 1))))))) +
          (extCut17 ((y + (-L) • planeDir 1) 1 + L) * floerStep ((y + (-L) • planeDir 1) 1 + L)) •
            (floerStep ((y + (-L) • planeDir 1) 1 + L) •
              (if |(y + (-L) • planeDir 1 + L • planeDir 1) 1| < 3 / 2 then
                @id T.E (S_q.g.toTrivialization.srcTransport xt1 (y + (-L) • planeDir 1 + L • planeDir 1 + (-L) • planeDir 1)
                  ((S_q.g.toTrivialization.srcTransport xq0 (y + (-L) • planeDir 1 + L • planeDir 1)).symm
                    (ξ (y + (-L) • planeDir 1 + L • planeDir 1))))
              else ξ (y + (-L) • planeDir 1 + L • planeDir 1))) =
        floerStep (y 1) • ξ y := Filter.Eventually.of_forall fun y => by
      have h1 : (y + (-L) • planeDir 1) 1 + L = y 1 := by simp [planeDir]
      have hcn : y + (-L) • planeDir 1 + L • planeDir 1 = y := by
        rw [add_assoc, ← add_smul, neg_add_cancel, zero_smul, add_zero]
      simp only [id_eq, zero_smul, add_zero, h1, hcn]
      by_cases hlt : |y 1| < 3 / 2
      · rw [if_pos hlt]
        by_cases hneg : y 1 ≤ -1
        · simp [floerStep_zero_of_le_neg_one hneg]
        · by_cases hge1 : 1 ≤ y 1
          · have hs1 : floerStep (y 1) = 1 := floerStep_one_of_one_le hge1
            have hg1 : glueCutPos (y 1) = 1 := by unfold glueCutPos; exact floerStep_one_of_one_le (by linarith)
            have hid : S_q.g.toTrivialization.srcTransport xt1 (y + (-L) • planeDir 1)
                ((S_q.g.toTrivialization.srcTransport xq0 y).symm (ξ y)) = ξ y := hc.hT1_src_id y hge1 hlt (ξ y)
            have h98 : neckCut98 (y 1) * neckCut17 (y 1) = neckCut17 (y 1) := by
              by_cases h9 : |y 1| ≤ 9 / 8
              · rw [neckCut98_eq_one h9, one_mul]
              · rw [neckCut17_eq_zero (le_of_not_ge h9), mul_zero]
            have hinv_id : S_q.g.toTrivialization.srcTransport xq0 y
                ((S_q.g.toTrivialization.srcTransport xt1 (y + (-L) • planeDir 1)).symm (ξ y)) = ξ y := by
              conv_lhs => rw [← hid]
              rw [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.apply_symm_apply]
            simp only [hs1, hg1, hid, _root_.map_smul, hinv_id,
              one_smul, mul_one, smul_smul, h98, ← add_smul]
            have : neckCut17 (y 1) + extCut17 (y 1) = 1 := by unfold extCut17; ring
            rw [this, one_smul]
          · have h17 : neckCut17 (y 1) = 1 := neckCut17_eq_one (abs_le.2 ⟨by linarith [not_le.1 hneg], by linarith [not_le.1 hge1]⟩)
            have h98 : neckCut98 (y 1) = 1 := neckCut98_eq_one (abs_le.2 ⟨by linarith [not_le.1 hneg], by linarith [not_le.1 hge1]⟩)
            have he17 : extCut17 (y 1) = 0 := extCut17_eq_zero (abs_le.2 ⟨by linarith [not_le.1 hneg], by linarith [not_le.1 hge1]⟩)
            have hg1 : glueCutPos (y 1) = 1 := by unfold glueCutPos; exact floerStep_one_of_one_le (by linarith [not_le.1 hneg])
            simp only [h17, h98, he17, hg1, one_mul, one_smul, zero_mul, zero_smul, add_zero,
              _root_.map_smul, ContinuousLinearEquiv.symm_apply_apply,
              ContinuousLinearEquiv.apply_symm_apply]
      · rw [if_neg hlt]
        have h17 : neckCut17 (y 1) = 0 := neckCut17_eq_zero (by linarith [not_lt.1 hlt])
        have he17 : extCut17 (y 1) = 1 := extCut17_eq_one (by linarith [not_lt.1 hlt])
        rw [h17, he17, zero_mul, zero_smul, map_zero, map_zero, smul_zero, zero_add, one_mul, smul_smul]
        by_cases hpos : 0 ≤ y 1
        · rw [floerStep_one_of_one_le (by linarith [abs_of_nonneg hpos, not_lt.1 hlt]), mul_one]
        · rw [floerStep_zero_of_le_neg_one (by linarith [abs_of_neg (not_le.1 hpos), not_lt.1 hlt]), mul_zero]
    exact d₁.glued.src.ae_rep _ _ _ hsum hae
      ((alongSet_congr (d₁.glued.src.isRealization.rep_mem _ _ hsum) (hae.mono fun _ h => h.symm)).1)
  have hrel_g2 : d₁.glued.src.rel (C.glueW₂ (C.splitW₂ w)) (fun y => (1 - floerStep (y 1)) • ξ y) := by
    have hm2 := C.hm2_to_xt2_s (C.splitW₂ w) _ hsw2
    have hinv2 := srcIso_symm_rep_gs S_q xt2.2 _ _ hm2
    have hsh := sqShiftSrc_rep S_q L _ _ hinv2
    have hxq := S_q.g.toTrivialization.src_rep xq0 _ _ hsh
    have hint := C.hxq0_to_d1_s _ _ hxq
    have hext := C.hglueW₂_ext (C.splitW₂ w) _ hsw2
    have hsum := d₁.glued.src.isRealization.rel_add _ _ _ _ hint hext
    have hae : ∀ᵐ y : PlaneCoord,
        (neckCut98 (y 1) • @id T.E (S_q.g.toTrivialization.srcTransport xq0 y
          ((S_q.g.toTrivialization.srcTransport xt2 (y + L • planeDir 1)).symm
            ((neckCut17 ((y + L • planeDir 1 + (0 : ℝ) • planeDir 1) 1 - L) *
              glueCutNeg ((y + L • planeDir 1 + (0 : ℝ) • planeDir 1) 1 - L)) •
              ((1 - floerStep ((y + L • planeDir 1 + (0 : ℝ) • planeDir 1) 1 - L)) •
                (if |(y + L • planeDir 1 + (0 : ℝ) • planeDir 1 + (-L) • planeDir 1) 1| < 3 / 2 then
                  @id T.E (S_q.g.toTrivialization.srcTransport xt2 (y + L • planeDir 1 + (0 : ℝ) • planeDir 1 + (-L) • planeDir 1 + L • planeDir 1)
                    ((S_q.g.toTrivialization.srcTransport xq0 (y + L • planeDir 1 + (0 : ℝ) • planeDir 1 + (-L) • planeDir 1)).symm
                      (ξ (y + L • planeDir 1 + (0 : ℝ) • planeDir 1 + (-L) • planeDir 1))))
                else ξ (y + L • planeDir 1 + (0 : ℝ) • planeDir 1 + (-L) • planeDir 1))))))) +
          (extCut17 ((y + L • planeDir 1) 1 - L) * (1 - floerStep ((y + L • planeDir 1) 1 - L))) •
            ((1 - floerStep ((y + L • planeDir 1) 1 - L)) •
              (if |(y + L • planeDir 1 + (-L) • planeDir 1) 1| < 3 / 2 then
                @id T.E (S_q.g.toTrivialization.srcTransport xt2 (y + L • planeDir 1 + (-L) • planeDir 1 + L • planeDir 1)
                  ((S_q.g.toTrivialization.srcTransport xq0 (y + L • planeDir 1 + (-L) • planeDir 1)).symm
                    (ξ (y + L • planeDir 1 + (-L) • planeDir 1))))
              else ξ (y + L • planeDir 1 + (-L) • planeDir 1))) =
        (1 - floerStep (y 1)) • ξ y := Filter.Eventually.of_forall fun y => by
      have h1 : (y + L • planeDir 1) 1 - L = y 1 := by simp [planeDir]
      have hcn : y + L • planeDir 1 + (-L) • planeDir 1 = y := by
        rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
      simp only [id_eq, zero_smul, add_zero, h1, hcn]
      by_cases hlt : |y 1| < 3 / 2
      · rw [if_pos hlt]
        by_cases hpos : 1 ≤ y 1
        · simp [floerStep_one_of_one_le hpos]
        · by_cases hle1 : y 1 ≤ -1
          · have hs0 : floerStep (y 1) = 0 := floerStep_zero_of_le_neg_one hle1
            have hg1 : glueCutNeg (y 1) = 1 := by
              unfold glueCutNeg; rw [floerStep_zero_of_le_neg_one (by linarith), sub_zero]
            have hid : S_q.g.toTrivialization.srcTransport xt2 (y + L • planeDir 1)
                ((S_q.g.toTrivialization.srcTransport xq0 y).symm (ξ y)) = ξ y := hc.hT2_src_id y hle1 hlt (ξ y)
            have h98 : neckCut98 (y 1) * neckCut17 (y 1) = neckCut17 (y 1) := by
              by_cases h9 : |y 1| ≤ 9 / 8
              · rw [neckCut98_eq_one h9, one_mul]
              · rw [neckCut17_eq_zero (le_of_not_ge h9), mul_zero]
            have hinv_id : S_q.g.toTrivialization.srcTransport xq0 y
                ((S_q.g.toTrivialization.srcTransport xt2 (y + L • planeDir 1)).symm (ξ y)) = ξ y := by
              conv_lhs => rw [← hid]
              rw [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.apply_symm_apply]
            simp only [hs0, sub_zero, hg1, hid, _root_.map_smul,
              hinv_id, one_smul, mul_one, smul_smul, h98, ← add_smul]
            have : neckCut17 (y 1) + extCut17 (y 1) = 1 := by unfold extCut17; ring
            rw [this, one_smul]
          · have h17 : neckCut17 (y 1) = 1 := neckCut17_eq_one (abs_le.2 ⟨by linarith [not_le.1 hle1], by linarith [not_le.1 hpos]⟩)
            have h98 : neckCut98 (y 1) = 1 := neckCut98_eq_one (abs_le.2 ⟨by linarith [not_le.1 hle1], by linarith [not_le.1 hpos]⟩)
            have he17 : extCut17 (y 1) = 0 := extCut17_eq_zero (abs_le.2 ⟨by linarith [not_le.1 hle1], by linarith [not_le.1 hpos]⟩)
            have hg1 : glueCutNeg (y 1) = 1 := by
              unfold glueCutNeg; rw [floerStep_zero_of_le_neg_one (by linarith [not_le.1 hpos]), sub_zero]
            simp only [h17, h98, he17, hg1, one_mul, one_smul, zero_mul, zero_smul, add_zero,
              _root_.map_smul, ContinuousLinearEquiv.symm_apply_apply,
              ContinuousLinearEquiv.apply_symm_apply]
      · rw [if_neg hlt]
        have h17 : neckCut17 (y 1) = 0 := neckCut17_eq_zero (by linarith [not_lt.1 hlt])
        have he17 : extCut17 (y 1) = 1 := extCut17_eq_one (by linarith [not_lt.1 hlt])
        rw [h17, he17, zero_mul, zero_smul, map_zero, map_zero, smul_zero, zero_add, one_mul, smul_smul]
        by_cases hpos : 0 ≤ y 1
        · rw [floerStep_one_of_one_le (by linarith [abs_of_nonneg hpos, not_lt.1 hlt]), sub_self, mul_zero]
        · rw [floerStep_zero_of_le_neg_one (by linarith [abs_of_neg (not_le.1 hpos), not_lt.1 hlt]), sub_zero, mul_one]
    exact d₁.glued.src.ae_rep _ _ _ hsum hae
      ((alongSet_congr (d₁.glued.src.isRealization.rep_mem _ _ hsum) (hae.mono fun _ h => h.symm)).1)
  have hsum_all := d₁.glued.src.isRealization.rel_add _ _ _ _ hrel_g1 hrel_g2
  exact src_eq_of_rep_ae d₁.glued.src hsum_all hξ (Filter.Eventually.of_forall fun y => by
    simp only [Pi.add_apply, ← add_smul, add_sub_cancel, one_smul])

private theorem glueW_rep_of_core
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {hm : m₁.stage.path.matches m₂.stage.path} {A₁ A₂ : FloerTube q} {S_q : ConstOrbitSetup m₁ A₁}
    {G : FixedGluingConstants m₁ m₂ A₁ S_q} {P : TubeDeformThreshold m₁ m₂ A₁ A₂}
    {Q₁ : EndTailThreshold m₁ A₁} {Q₂ : PosEndTailThreshold m₂ A₁}
    {L : ℝ} {hL_nd : neckDeformMinL P ≤ L} {hL_R : (max m₁.R m₂.R : ℝ) ≤ L / 2 - 4}
    {hL_tail : max (max Q₁.N Q₂.N) (G.M_all + 8) ≤ L / 2 - 4}
    {hUq_def hUq_t1 hUq_t2 qf}
    (hc : GluedCollarProps m₁ m₂ hm A₁ A₂ S_q G P Q₁ Q₂ L hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf)
    (C : SplitWCore m₁ m₂ hm A₁ A₂ S_q G P Q₁ Q₂ L hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf)
    (u₁ : m₁.W) (u₂ : m₂.W) (ζ₁ ζ₂ : PlaneCoord → T.E)
    (hζ₁ : m₁.src.rel u₁ ζ₁) (hζ₂ : m₂.src.rel u₂ ζ₂)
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
    qf.F₀.d₁.glued.src.rel (C.glueW₁ u₁ + C.glueW₂ u₂) (fun y =>
      (if |y 1| < 3 / 2 then
        S_q.g.toTrivialization.srcTransport xq0 y
          ((S_q.g.toTrivialization.srcTransport xt1 (y + (-L) • planeDir 1)).symm (ζ₁ (y + (-L) • planeDir 1)))
      else ζ₁ (y + (-L) • planeDir 1)) +
      (if |y 1| < 3 / 2 then
        S_q.g.toTrivialization.srcTransport xq0 y
          ((S_q.g.toTrivialization.srcTransport xt2 (y + L • planeDir 1)).symm (ζ₂ (y + L • planeDir 1)))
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
  have hr1 : d₁.glued.src.rel (C.glueW₁ u₁) (fun y =>
      if |y 1| < 3 / 2 then
        S_q.g.toTrivialization.srcTransport xq0 y
          ((S_q.g.toTrivialization.srcTransport xt1 (y + (-L) • planeDir 1)).symm (ζ₁ (y + (-L) • planeDir 1)))
      else ζ₁ (y + (-L) • planeDir 1)) := by
    have hm1 := C.hm1_to_xt1_s u₁ ζ₁ hζ₁
    have hinv1 := srcIso_symm_rep_gs S_q xt1.2 _ _ hm1
    have hsh := sqShiftSrc_rep S_q (-L) _ _ hinv1
    have hxq := S_q.g.toTrivialization.src_rep xq0 _ _ hsh
    have hint := C.hxq0_to_d1_s _ _ hxq
    have hext := C.hglueW₁_ext u₁ ζ₁ hζ₁
    have hsum := d₁.glued.src.isRealization.rel_add _ _ _ _ hint hext
    have hae : ∀ᵐ y : PlaneCoord,
        (neckCut98 (y 1) • @id T.E (S_q.g.toTrivialization.srcTransport xq0 y
          ((S_q.g.toTrivialization.srcTransport xt1 (y + (-L) • planeDir 1)).symm
            ((neckCut17 ((y + (-L) • planeDir 1 + (0 : ℝ) • planeDir 1) 1 + L) *
              glueCutPos ((y + (-L) • planeDir 1 + (0 : ℝ) • planeDir 1) 1 + L)) •
              ζ₁ (y + (-L) • planeDir 1 + (0 : ℝ) • planeDir 1))))) +
          (extCut17 ((y + (-L) • planeDir 1) 1 + L) * floerStep ((y + (-L) • planeDir 1) 1 + L)) •
            ζ₁ (y + (-L) • planeDir 1) =
        (if |y 1| < 3 / 2 then
          @id T.E (S_q.g.toTrivialization.srcTransport xq0 y
            ((S_q.g.toTrivialization.srcTransport xt1 (y + (-L) • planeDir 1)).symm (ζ₁ (y + (-L) • planeDir 1))))
        else ζ₁ (y + (-L) • planeDir 1)) := Filter.Eventually.of_forall fun y => by
      have h1 : (y + (-L) • planeDir 1) 1 + L = y 1 := by simp [planeDir]
      simp only [id_eq, zero_smul, add_zero, h1]
      by_cases hneg : y 1 ≤ -1
      · have hz0 : ζ₁ (y + (-L) • planeDir 1) = 0 :=
          hv₁ _ (by
            have hy1 : (y + (-L) • planeDir 1) 1 = y 1 - L := by simp [planeDir]; ring
            linarith)
        rw [hz0]; simp
      · push_neg at hneg
        have hg1 : glueCutPos (y 1) = 1 := by unfold glueCutPos; exact floerStep_one_of_one_le (by linarith)
        by_cases hlt : |y 1| < 3 / 2
        · rw [if_pos hlt]
          by_cases hge1 : 1 ≤ y 1
          · have hs1 : floerStep (y 1) = 1 := floerStep_one_of_one_le hge1
            have hid := hc.hT1_src_id y hge1 hlt (ζ₁ (y + (-L) • planeDir 1))
            have hinv_id : S_q.g.toTrivialization.srcTransport xq0 y
                ((S_q.g.toTrivialization.srcTransport xt1 (y + (-L) • planeDir 1)).symm (ζ₁ (y + (-L) • planeDir 1))) =
                ζ₁ (y + (-L) • planeDir 1) := by
              conv_lhs => rw [← hid]
              rw [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.apply_symm_apply]
            have h98 : neckCut98 (y 1) * neckCut17 (y 1) = neckCut17 (y 1) := by
              by_cases h9 : |y 1| ≤ 9 / 8
              · rw [neckCut98_eq_one h9, one_mul]
              · rw [neckCut17_eq_zero (le_of_not_ge h9), mul_zero]
            rw [hg1, hs1, mul_one, mul_one, _root_.map_smul, _root_.map_smul, hinv_id, smul_smul, h98, ← add_smul]
            have : neckCut17 (y 1) + extCut17 (y 1) = 1 := by unfold extCut17; ring
            rw [this, one_smul]
          · have h17 : neckCut17 (y 1) = 1 := neckCut17_eq_one (abs_le.2 ⟨by linarith, by linarith [not_le.1 hge1]⟩)
            have h98 : neckCut98 (y 1) = 1 := neckCut98_eq_one (abs_le.2 ⟨by linarith, by linarith [not_le.1 hge1]⟩)
            have he17 : extCut17 (y 1) = 0 := extCut17_eq_zero (abs_le.2 ⟨by linarith, by linarith [not_le.1 hge1]⟩)
            rw [hg1, h17, h98, he17, one_mul, one_smul, one_smul, zero_mul, zero_smul, add_zero]
        · rw [if_neg hlt]
          have h17 : neckCut17 (y 1) = 0 := neckCut17_eq_zero (by linarith [not_lt.1 hlt])
          have he17 : extCut17 (y 1) = 1 := extCut17_eq_one (by linarith [not_lt.1 hlt])
          have hs1 : floerStep (y 1) = 1 := floerStep_one_of_one_le (by
            rcases le_abs.1 (not_lt.1 hlt) with h | h <;> linarith)
          rw [h17, he17, hs1, zero_mul, zero_smul, map_zero, map_zero, smul_zero, zero_add, one_mul, one_smul]
    exact d₁.glued.src.ae_rep _ _ _ hsum hae
      ((alongSet_congr (d₁.glued.src.isRealization.rep_mem _ _ hsum) (hae.mono fun _ h => h.symm)).1)
  have hr2 : d₁.glued.src.rel (C.glueW₂ u₂) (fun y =>
      if |y 1| < 3 / 2 then
        S_q.g.toTrivialization.srcTransport xq0 y
          ((S_q.g.toTrivialization.srcTransport xt2 (y + L • planeDir 1)).symm (ζ₂ (y + L • planeDir 1)))
      else ζ₂ (y + L • planeDir 1)) := by
    have hm2 := C.hm2_to_xt2_s u₂ ζ₂ hζ₂
    have hinv2 := srcIso_symm_rep_gs S_q xt2.2 _ _ hm2
    have hsh := sqShiftSrc_rep S_q L _ _ hinv2
    have hxq := S_q.g.toTrivialization.src_rep xq0 _ _ hsh
    have hint := C.hxq0_to_d1_s _ _ hxq
    have hext := C.hglueW₂_ext u₂ ζ₂ hζ₂
    have hsum := d₁.glued.src.isRealization.rel_add _ _ _ _ hint hext
    have hae : ∀ᵐ y : PlaneCoord,
        (neckCut98 (y 1) • @id T.E (S_q.g.toTrivialization.srcTransport xq0 y
          ((S_q.g.toTrivialization.srcTransport xt2 (y + L • planeDir 1)).symm
            ((neckCut17 ((y + L • planeDir 1 + (0 : ℝ) • planeDir 1) 1 - L) *
              glueCutNeg ((y + L • planeDir 1 + (0 : ℝ) • planeDir 1) 1 - L)) •
              ζ₂ (y + L • planeDir 1 + (0 : ℝ) • planeDir 1))))) +
          (extCut17 ((y + L • planeDir 1) 1 - L) * (1 - floerStep ((y + L • planeDir 1) 1 - L))) •
            ζ₂ (y + L • planeDir 1) =
        (if |y 1| < 3 / 2 then
          @id T.E (S_q.g.toTrivialization.srcTransport xq0 y
            ((S_q.g.toTrivialization.srcTransport xt2 (y + L • planeDir 1)).symm (ζ₂ (y + L • planeDir 1))))
        else ζ₂ (y + L • planeDir 1)) := Filter.Eventually.of_forall fun y => by
      have h1 : (y + L • planeDir 1) 1 - L = y 1 := by simp [planeDir]
      simp only [id_eq, zero_smul, add_zero, h1]
      by_cases hpos : 1 ≤ y 1
      · have hz0 : ζ₂ (y + L • planeDir 1) = 0 :=
          hv₂ _ (by
            have hy1 : (y + L • planeDir 1) 1 = y 1 + L := by simp [planeDir]
            linarith)
        rw [hz0]; simp
      · push_neg at hpos
        have hg1 : glueCutNeg (y 1) = 1 := by
          unfold glueCutNeg; rw [floerStep_zero_of_le_neg_one (by linarith), sub_zero]
        by_cases hlt : |y 1| < 3 / 2
        · rw [if_pos hlt]
          by_cases hle1 : y 1 ≤ -1
          · have hs0 : floerStep (y 1) = 0 := floerStep_zero_of_le_neg_one hle1
            have hid := hc.hT2_src_id y hle1 hlt (ζ₂ (y + L • planeDir 1))
            have hinv_id : S_q.g.toTrivialization.srcTransport xq0 y
                ((S_q.g.toTrivialization.srcTransport xt2 (y + L • planeDir 1)).symm (ζ₂ (y + L • planeDir 1))) =
                ζ₂ (y + L • planeDir 1) := by
              conv_lhs => rw [← hid]
              rw [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.apply_symm_apply]
            have h98 : neckCut98 (y 1) * neckCut17 (y 1) = neckCut17 (y 1) := by
              by_cases h9 : |y 1| ≤ 9 / 8
              · rw [neckCut98_eq_one h9, one_mul]
              · rw [neckCut17_eq_zero (le_of_not_ge h9), mul_zero]
            rw [hg1, hs0, sub_zero, mul_one, mul_one, _root_.map_smul, _root_.map_smul, hinv_id, smul_smul, h98, ← add_smul]
            have : neckCut17 (y 1) + extCut17 (y 1) = 1 := by unfold extCut17; ring
            rw [this, one_smul]
          · have h17 : neckCut17 (y 1) = 1 := neckCut17_eq_one (abs_le.2 ⟨by linarith [not_le.1 hle1], by linarith⟩)
            have h98 : neckCut98 (y 1) = 1 := neckCut98_eq_one (abs_le.2 ⟨by linarith [not_le.1 hle1], by linarith⟩)
            have he17 : extCut17 (y 1) = 0 := extCut17_eq_zero (abs_le.2 ⟨by linarith [not_le.1 hle1], by linarith⟩)
            rw [hg1, h17, h98, he17, one_mul, one_smul, one_smul, zero_mul, zero_smul, add_zero]
        · rw [if_neg hlt]
          have h17 : neckCut17 (y 1) = 0 := neckCut17_eq_zero (by linarith [not_lt.1 hlt])
          have he17 : extCut17 (y 1) = 1 := extCut17_eq_one (by linarith [not_lt.1 hlt])
          have hs0 : floerStep (y 1) = 0 := floerStep_zero_of_le_neg_one (by
            rcases le_abs.1 (not_lt.1 hlt) with h | h <;> linarith)
          rw [h17, he17, hs0, sub_zero, zero_mul, zero_smul, map_zero, map_zero, smul_zero, zero_add, one_mul, one_smul]
    exact d₁.glued.src.ae_rep _ _ _ hsum hae
      ((alongSet_congr (d₁.glued.src.isRealization.rep_mem _ _ hsum) (hae.mono fun _ h => h.symm)).1)
  exact d₁.glued.src.isRealization.rel_add _ _ _ _ hr1 hr2

/-- Construct `GluedSplitWData` on source spaces. -/
theorem exists_gluedSplitWData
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
    Nonempty (GluedSplitWData m₁ m₂ hm A₁ A₂ S_q G P Q₁ Q₂ L hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf) := by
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
  obtain ⟨to_xq0_s1, hto_xq0_s1⟩ := exists_compact_clm_src d₁.glued.src (S_q.g.toTrivialization.srcModel xq0)
    (B := 9 / 8) (B' := 3 / 2) (by norm_num) (by norm_num) hc.hu_xq0 hfn2
    (fun s hs => by simp [neckCut17_eq_zero hs])
  obtain ⟨xt1_to_m1_s, hxt1_to_m1_s⟩ := exists_shift_neg_clm_src (S_q.g.toTrivialization.srcModel xt1) m₁.src
    (a := 0) (B' := L / 2 - 2) (B := L / 2 - 1) (by linarith)
    (fun y hy => by simpa only [neg_zero, zero_smul, add_zero] using (hc.hu_xt1 y hy).symm)
    (φ := fun s => 1 - stepCutoff (-L + 2) (-L + 3) s)
    (contDiff_const.sub (stepCutoff_contDiff _ _))
    (Rφ := L) (cNeg := 1)
    (fun s hs => by dsimp only; rw [stepCutoff_eq_zero (by linarith) (by linarith)]; ring)
    (fun s hs => by dsimp only; rw [stepCutoff_eq_one (by linarith) (by linarith [hL_20])]; ring)
  obtain ⟨splitW₁_ext, hsplitW₁_ext⟩ := exists_shift_pos_clm_src d₁.glued.src m₁.src
    (a := L) (B' := 1) (B := 17 / 16) (by norm_num) hc.hu_d1_m1
    (φ := fun s => extCut17 s * floerStep s) (extCut17_contDiff.mul floerStep_contDiff)
    (Rφ := 2) (cPos := 1)
    (fun s hs => by dsimp only; rw [extCut17_eq_one (by rw [abs_of_nonneg (by linarith)]; linarith), floerStep_one_of_one_le (by linarith), one_mul])
    (fun s hs => by
      dsimp only
      by_cases hm : s ≤ -1
      · rw [floerStep_zero_of_le_neg_one hm, mul_zero]
      · rw [extCut17_eq_zero (abs_le.2 ⟨by linarith [not_le.1 hm], hs⟩), zero_mul])
  obtain ⟨to_xq0_s2, hto_xq0_s2⟩ := exists_compact_clm_src d₁.glued.src (S_q.g.toTrivialization.srcModel xq0)
    (B := 9 / 8) (B' := 3 / 2) (by norm_num) (by norm_num) hc.hu_xq0 hfn3
    (fun s hs => by simp [neckCut17_eq_zero hs])
  obtain ⟨xt2_to_m2_s, hxt2_to_m2_s⟩ := exists_shift_pos_clm_src (S_q.g.toTrivialization.srcModel xt2) m₂.src
    (a := 0) (B' := L / 2 - 2) (B := L / 2 - 1) (by linarith)
    (fun y hy => by simpa only [neg_zero, zero_smul, add_zero] using (hc.hu_xt2 y hy).symm)
    (φ := fun s => stepCutoff (L - 3) (L - 2) s) (stepCutoff_contDiff _ _)
    (Rφ := L) (cPos := 1)
    (fun s hs => stepCutoff_eq_one (by linarith) (by linarith))
    (fun s hs => stepCutoff_eq_zero (by linarith) (by linarith [hL_20]))
  obtain ⟨splitW₂_ext, hsplitW₂_ext⟩ := exists_shift_neg_clm_src d₁.glued.src m₂.src
    (a := -L) (B' := 1) (B := 17 / 16) (by norm_num)
    (fun y hy => by simpa only [neg_neg] using hc.hu_d1_m2 y hy)
    (φ := fun s => extCut17 s * (1 - floerStep s)) (extCut17_contDiff.mul (contDiff_const.sub floerStep_contDiff))
    (Rφ := 2) (cNeg := 1)
    (fun s hs => by dsimp only; rw [extCut17_eq_one (by rw [abs_of_nonpos (by linarith)]; linarith), floerStep_zero_of_le_neg_one (by linarith), sub_zero, mul_one])
    (fun s hs => by
      dsimp only
      by_cases hp : 1 ≤ s
      · rw [floerStep_one_of_one_le hp, sub_self, mul_zero]
      · rw [extCut17_eq_zero (abs_le.2 ⟨by linarith, by linarith [not_le.1 hp]⟩), zero_mul])
  obtain ⟨m1_to_xt1_s, hm1_to_xt1_s⟩ := exists_shift_neg_clm_src m₁.src (S_q.g.toTrivialization.srcModel xt1)
    (a := 0) (B' := L / 2 - 2) (B := L / 2 - 1) (by linarith)
    (fun y hy => by simpa only [neg_zero, zero_smul, add_zero] using hc.hu_xt1 y hy)
    (φ := fun s => neckCut17 (s + L) * glueCutPos (s + L))
    ((neckCut17_contDiff.comp (contDiff_id.add contDiff_const)).mul
      ((floerStep_contDiff.comp (contDiff_id.add contDiff_const)).comp (contDiff_id.add contDiff_const)))
    (Rφ := L + 4) (cNeg := 0)
    (fun s hs => by dsimp only; rw [neckCut17_eq_zero (by rw [abs_of_nonpos (by linarith)]; linarith), zero_mul])
    (fun s hs => by dsimp only; rw [neckCut17_eq_zero (by rw [abs_of_nonneg (by linarith [hL_20])]; linarith [hL_20]), zero_mul])
  obtain ⟨xq0_to_d1_s, hxq0_to_d1_s⟩ := exists_compact_clm_src (S_q.g.toTrivialization.srcModel xq0) d₁.glued.src
    (B := 5 / 4) (B' := 3 / 2) (by norm_num) (by norm_num) (fun y hy => (hc.hu_xq0 y hy).symm)
    neckCut98_contDiff (fun s hs => neckCut98_eq_zero hs)
  obtain ⟨glueW₁_ext, hglueW₁_ext⟩ := exists_shift_pos_clm_src m₁.src d₁.glued.src
    (a := -L) (B' := 1 - L) (B := 17 / 16 - L) (by norm_num)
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
  obtain ⟨m2_to_xt2_s, hm2_to_xt2_s⟩ := exists_shift_pos_clm_src m₂.src (S_q.g.toTrivialization.srcModel xt2)
    (a := 0) (B' := L / 2 - 2) (B := L / 2 - 1) (by linarith)
    (fun y hy => by simpa only [neg_zero, zero_smul, add_zero] using hc.hu_xt2 y hy)
    (φ := fun s => neckCut17 (s - L) * glueCutNeg (s - L))
    ((neckCut17_contDiff.comp (contDiff_id.sub contDiff_const)).mul
      ((contDiff_const.sub (floerStep_contDiff.comp (contDiff_id.sub contDiff_const))).comp (contDiff_id.sub contDiff_const)))
    (Rφ := L + 4) (cPos := 0)
    (fun s hs => by dsimp only; rw [neckCut17_eq_zero (by rw [abs_of_nonneg (by linarith)]; linarith), zero_mul])
    (fun s hs => by dsimp only; rw [neckCut17_eq_zero (by rw [abs_of_nonpos (by linarith [hL_20])]; linarith [hL_20]), zero_mul])
  obtain ⟨glueW₂_ext, hglueW₂_ext⟩ := exists_shift_neg_clm_src m₂.src d₁.glued.src
    (a := L) (B' := 1 - L) (B := 17 / 16 - L) (by norm_num)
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
  let C : SplitWCore m₁ m₂ hm A₁ A₂ S_q G P Q₁ Q₂ L hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf :=
    { to_xq0_s1, hto_xq0_s1, xt1_to_m1_s, hxt1_to_m1_s, splitW₁_ext, hsplitW₁_ext,
      to_xq0_s2, hto_xq0_s2, xt2_to_m2_s, hxt2_to_m2_s, splitW₂_ext, hsplitW₂_ext,
      m1_to_xt1_s, hm1_to_xt1_s, xq0_to_d1_s, hxq0_to_d1_s, glueW₁_ext, hglueW₁_ext,
      m2_to_xt2_s, hm2_to_xt2_s, glueW₂_ext, hglueW₂_ext }
  exact ⟨{
    splitW := C.splitW₁.prod C.splitW₂
    glueW := C.glueW₁.comp (ContinuousLinearMap.fst ℝ m₁.W m₂.W) +
      C.glueW₂.comp (ContinuousLinearMap.snd ℝ m₁.W m₂.W)
    glueW_comp_splitW := glueW_comp_splitW_of_core hc C
    splitW_rep := splitW_rep_of_core hc C
    glueW_rep := glueW_rep_of_core hc C }⟩

end GluedSplitWSection

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal

end
