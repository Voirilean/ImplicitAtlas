import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal.GluedSplitW
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal.GluedSplitY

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

section GluedSplitSection

variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}

private lemma src_ae_rep_of_ae' {x : FloerOperatorDatum} {W : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ms : FloerSourceModel x W) {u : W} {f g : FloerAlong x.raw}
    (hf : ms.rel u f) (hae : ∀ᵐ y : PlaneCoord, f y = g y) :
    ms.rel u g :=
  ms.ae_rep u f g hf hae ((alongSet_congr (ms.isRealization.rep_mem u f hf) (hae.mono fun _ h => h.symm)).1)

private lemma tgt_ae_rep_of_ae' {x : FloerOperatorDatum} {Y : Type}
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

/-- Bundled gluing-adapted Banach spaces `(W_L, Y_L)`, splitting/gluing CLMs, renormalized
tube deformation family `F`, and exact `e^{±δ L}` operator-difference cancellation. -/
structure GluedSplitData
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
  splitY : qf.F₀.d₁.glued.Y →L[ℝ] m₁.Y × m₂.Y
  glueY : m₁.Y × m₂.Y →L[ℝ] qf.F₀.d₁.glued.Y
  glueY_comp_splitY : glueY.comp splitY = ContinuousLinearMap.id ℝ qf.F₀.d₁.glued.Y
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
  C_diff : ℝ
  hC_diff_pos : 0 < C_diff
  C_res : ℝ
  hC_res_nn : 0 ≤ C_res
  hC_diff_indep : ∀ (_L' : ℝ), True
  eW : qf.F₀.transport.W ≃L[ℝ] SplitBanach splitW glueW glueW_comp_splitW
  eY : qf.F₀.transport.Y ≃L[ℝ] SplitBanach splitY glueY glueY_comp_splitY
  norm_eW : ∀ w : qf.F₀.d₁.glued.W, ‖eW (qf.F₀.transport.entry w)‖ = ‖splitW w‖
  norm_eY : ∀ y : qf.F₀.d₁.glued.Y, ‖eY (qf.F₀.transport.exit y)‖ = ‖splitY y‖
  restrictW_le : ∀ w : SplitBanach splitW glueW glueW_comp_splitW,
    ‖qf.restrictW (eW.symm w)‖ ≤ C_res * Real.exp (-δ * L) * ‖w‖
  F : FloerTubeDeformFamily m₁ m₂ A₁ A₂ L
  F_eq : F = renormTubeDeformFamily qf.F₀ eW eY
  op_diff_le : ∀ τ : unitInterval,
    ‖(F.transport.path τ).1 - (F.transport.path 0).1‖ ≤
      C_diff * ‖S_q.g.toTrivialization.pull S_q.D ⟨(neckDeformStage P L hL_nd τ).includeData, (G.hV_iso _ (hUq_def τ)).choose⟩ -
        S_q.g.toTrivialization.pull S_q.D ⟨(neckDeformStage P L hL_nd 0).includeData, (G.hV_iso _ (hUq_def 0)).choose⟩‖

/-- Fixed `L`-independent constant for the `e^{±δ L}`-cancelled operator-difference bound. -/
def opDiffConst {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {A₁ : FloerTube q} {S_q : ConstOrbitSetup m₁ A₁}
    (G : FixedGluingConstants m₁ m₂ A₁ S_q) (M_cut : ℝ) : ℝ :=
  (G.C_eq * G.C_iso * G.C_a₀ * axisMultConst (k - 1) M_cut) *
    (2 * G.C_a₀ * Real.exp (δ * G.a₀) * G.C_iso * G.C_eq * axisMultConst k M_cut)

private lemma neckCut98_shift_deriv_bound {k : ℕ} {M_cut : ℝ}
    (hM1 : ∀ j ≤ k, ∀ s : ℝ, |iteratedDeriv j neckCut98 s| ≤ M_cut)
    (c : ℝ) (j : ℕ) (hj : j ≤ k) (s : ℝ) :
    |iteratedDeriv j (fun t => neckCut98 (t + c)) s| ≤ M_cut := by
  have heq : ∀ n : ℕ, ∀ x : ℝ, iteratedDeriv n (fun t => neckCut98 (t + c)) x = iteratedDeriv n neckCut98 (x + c) := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [iteratedDeriv_succ, show iteratedDeriv n (fun t => neckCut98 (t + c)) =
          fun t => iteratedDeriv n neckCut98 (t + c) from funext ih]
      have hd : HasDerivAt (fun t => iteratedDeriv n neckCut98 (t + c))
          (deriv (iteratedDeriv n neckCut98) (x + c)) x := by
        simpa only [mul_one] using
          ((contDiff_iteratedDeriv_axis neckCut98_contDiff n).differentiable (by norm_num) (x + c)).hasDerivAt.comp x
            ((hasDerivAt_id x).add_const c)
      rw [hd.deriv, iteratedDeriv_succ]
  rw [heq j s]; exact hM1 j hj (s + c)

private theorem restrictW_half1_exists
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {hm : m₁.stage.path.matches m₂.stage.path} {A₁ A₂ : FloerTube q} {S_q : ConstOrbitSetup m₁ A₁}
    {G : FixedGluingConstants m₁ m₂ A₁ S_q} {P : TubeDeformThreshold m₁ m₂ A₁ A₂}
    {Q₁ : EndTailThreshold m₁ A₁} {Q₂ : PosEndTailThreshold m₂ A₁}
    {L : ℝ} {hL_nd : neckDeformMinL P ≤ L} {hL_R : (max m₁.R m₂.R : ℝ) ≤ L / 2 - 4}
    {hL_tail : max (max Q₁.N Q₂.N) (G.M_all + 8) ≤ L / 2 - 4}
    {hUq_def hUq_t1 hUq_t2 qf}
    (hc : GluedCollarProps m₁ m₂ hm A₁ A₂ S_q G P Q₁ Q₂ L hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf)
    (DW : GluedSplitWData m₁ m₂ hm A₁ A₂ S_q G P Q₁ Q₂ L hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf)
    {M_cut : ℝ} (hMcut_pos : 0 < M_cut)
    (hM1 : ∀ j ≤ k, ∀ s : ℝ, |iteratedDeriv j neckCut98 s| ≤ M_cut)
    (w : SplitBanach DW.splitW DW.glueW DW.glueW_comp_splitW)
    (ξ : PlaneCoord → T.E) (hξ : qf.F₀.d₁.glued.src.rel w.val ξ) :
    let xq0 : S_q.Uq := ⟨(neckDeformStage P L hL_nd 0).includeData, (G.hV_iso _ (hUq_def 0)).choose⟩
    ∃ v₁ : S_q.g.W,
      S_q.g.toTrivialization.srcRef.rel v₁ (fun z => (neckCut98 (z 1 + L) * floerStep (z 1 + L)) •
        (S_q.g.toTrivialization.srcTransport xq0 (z + L • planeDir 1)).symm (ξ (z + L • planeDir 1))) ∧
      ‖sqShiftSrc S_q (-L) v₁‖ ≤
        G.C_a₀ * Real.exp (δ * G.a₀) * G.C_iso * G.C_eq * axisMultConst k M_cut * Real.exp (-δ * L) * ‖w‖ := by
  have hM_half : G.M_all + 8 ≤ L / 2 - 4 := (le_max_right _ _).trans hL_tail
  have hL_ge : G.a₀ + 8 ≤ L := by linarith [G.ha₀_eq, G.hM_all_ge, hM_half]
  have hL_20 := hc.hL_20
  let xq0 : S_q.Uq := ⟨(neckDeformStage P L hL_nd 0).includeData, (G.hV_iso _ (hUq_def 0)).choose⟩
  let xt1 : S_q.Uq := ⟨(tail1Stage Q₁ (L / 2 - 4)
    (max_le ((le_max_left _ _).trans ((le_max_left _ _).trans hL_tail))
      (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)]))).includeData,
    (G.hV_iso _ hUq_t1).choose⟩
  have hsw1 := (DW.splitW_rep w.val ξ hξ).1
  obtain ⟨mul98_1, hmul98_1_n, hmul98_1_rep⟩ := exists_axis_mul_src m₁.src hMcut_pos.le
    (neckCut98_contDiff.comp (contDiff_id.add contDiff_const))
    (R := L + 2) (cPos := 0) (cNeg := 0)
    (fun s hs => by change neckCut98 (s + L) = 0; exact neckCut98_eq_zero (by rw [abs_of_nonneg (by linarith)]; linarith))
    (fun s hs => by change neckCut98 (s + L) = 0; exact neckCut98_eq_zero (by rw [abs_of_nonpos (by linarith)]; linarith))
    (neckCut98_shift_deriv_bound hM1 L)
  obtain ⟨tr1, htr1⟩ := exists_shift_neg_clm_src m₁.src (S_q.g.toTrivialization.srcModel xt1)
    (a := 0) (B' := L / 2 - 2) (B := L / 2 - 1) (by linarith)
    (fun y hy => by simpa only [neg_zero, zero_smul, add_zero] using hc.hu_xt1 y hy)
    (φ := fun s => 1 - stepCutoff (-L + 2) (-L + 3) s)
    (contDiff_const.sub (stepCutoff_contDiff _ _))
    (Rφ := L) (cNeg := 1)
    (fun s hs => by dsimp only; rw [stepCutoff_eq_zero (by linarith) (by linarith)]; ring)
    (fun s hs => by dsimp only; rw [stepCutoff_eq_one (by linarith) (by linarith [hL_20])]; ring)
  let u₁ : m₁.W := mul98_1 (DW.splitW w.val).1
  let v₁ : S_q.g.W := (S_q.g.toTrivialization.srcIso xt1).symm (tr1 u₁)
  let f₁ : PlaneCoord → T.E := fun y =>
    neckCut98 (y 1 + L) • floerStep (y 1 + L) •
      (if |(y + L • planeDir 1) 1| < 3 / 2 then
        S_q.g.toTrivialization.srcTransport xt1 (y + L • planeDir 1 + (-L) • planeDir 1)
          ((S_q.g.toTrivialization.srcTransport xq0 (y + L • planeDir 1)).symm (ξ (y + L • planeDir 1)))
      else ξ (y + L • planeDir 1))
  have hu1_rep : m₁.src.rel u₁ f₁ := hmul98_1_rep (DW.splitW w.val).1 _ hsw1
  have htr1_rep : (S_q.g.toTrivialization.srcModel xt1).rel (tr1 u₁) f₁ := by
    refine src_ae_rep_of_ae' (S_q.g.toTrivialization.srcModel xt1) (htr1 u₁ f₁ hu1_rep)
      (Filter.Eventually.of_forall fun z => ?_)
    dsimp only [f₁]
    simp only [zero_smul, add_zero]
    by_cases hlt : |z 1 + L| < 3 / 2
    · have h1c : 1 - stepCutoff (-L + 2) (-L + 3) (z 1) = 1 := by
        rw [stepCutoff_eq_zero (by linarith) (by linarith [(abs_lt.1 hlt).2])]; ring
      rw [h1c, one_smul]
    · have h0 : neckCut98 (z 1 + L) = 0 := neckCut98_eq_zero (by linarith [not_lt.1 hlt])
      simp only [h0, zero_smul, smul_zero]
  have hv1_rep : S_q.g.toTrivialization.srcRef.rel v₁
      (fun z => (neckCut98 (z 1 + L) * floerStep (z 1 + L)) •
        (S_q.g.toTrivialization.srcTransport xq0 (z + L • planeDir 1)).symm (ξ (z + L • planeDir 1))) := by
    refine src_ae_rep_of_ae' S_q.g.toTrivialization.srcRef
      (srcIso_symm_rep_gs S_q xt1.2 _ f₁ htr1_rep) (Filter.Eventually.of_forall fun z => ?_)
    dsimp only [f₁]
    have hz1 : (z + L • planeDir 1) 1 = z 1 + L := by simp [planeDir]
    have hcn : z + L • planeDir 1 + (-L) • planeDir 1 = z := by
      rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
    by_cases hlt : |z 1 + L| < 3 / 2
    · rw [hz1, hcn, if_pos hlt]
      simp only [ContinuousLinearEquiv.map_smul, smul_smul]
      congr 1
      exact (S_q.g.toTrivialization.srcTransport xt1 z).symm_apply_apply _
    · have h098 : neckCut98 (z 1 + L) = 0 := neckCut98_eq_zero (by linarith [not_lt.1 hlt])
      simp only [h098, zero_smul, map_zero, zero_mul]
  have hsh1 := sqShiftSrc_neg_to_origin_le G (L := L) (by linarith) v₁ _ hv1_rep fun z hz => by
    have h098 : neckCut98 (z 1 + L) = 0 := neckCut98_eq_zero (by rw [abs_of_nonneg (by linarith)]; linarith)
    simp only [h098, zero_mul, zero_smul]
  have hv1_le : ‖v₁‖ ≤ G.C_iso * ‖tr1 u₁‖ := by
    have h1 := ((G.hV_iso _ hUq_t1).choose_spec.1 v₁).2
    dsimp only [v₁] at h1; rw [ContinuousLinearEquiv.apply_symm_apply] at h1; exact h1
  have htr1_le : ‖tr1 u₁‖ ≤ G.C_eq * ‖u₁‖ :=
    (norm_eq_m1_ws_neg_tail G xt1.2 (M_supp := L / 2 - 1) (by linarith)
      (fun z hz => hc.hu_xt1 z (by linarith)) u₁ (tr1 u₁) f₁ hu1_rep htr1_rep (fun z hz => by
        dsimp only [f₁]
        have h098 : neckCut98 (z 1 + L) = 0 := neckCut98_eq_zero (by rw [abs_of_nonneg (by linarith)]; linarith)
        simp only [h098, zero_smul])).1
  have hu1_le : ‖u₁‖ ≤ axisMultConst k M_cut * ‖w‖ :=
    ((mul98_1.le_opNorm (DW.splitW w.val).1).trans (mul_le_mul_of_nonneg_right hmul98_1_n (norm_nonneg _))).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (axisMultConst_nonneg k hMcut_pos.le))
  have hCiso_nn : 0 ≤ G.C_iso := G.hC_iso_pos.le
  have hCeq_nn : 0 ≤ G.C_eq := by linarith only [G.hC_eq_pos]
  have hCa0_nn : 0 ≤ G.C_a₀ := by linarith only [G.hC_a₀_pos]
  refine ⟨v₁, hv1_rep, ?_⟩
  have h1 : ‖v₁‖ ≤ G.C_iso * (G.C_eq * (axisMultConst k M_cut * ‖w‖)) :=
    hv1_le.trans (mul_le_mul_of_nonneg_left (htr1_le.trans (mul_le_mul_of_nonneg_left hu1_le hCeq_nn)) hCiso_nn)
  calc ‖sqShiftSrc S_q (-L) v₁‖
      ≤ G.C_a₀ * Real.exp (δ * G.a₀) * Real.exp (-δ * L) * ‖v₁‖ := hsh1
    _ ≤ G.C_a₀ * Real.exp (δ * G.a₀) * Real.exp (-δ * L) *
        (G.C_iso * (G.C_eq * (axisMultConst k M_cut * ‖w‖))) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = G.C_a₀ * Real.exp (δ * G.a₀) * G.C_iso * G.C_eq * axisMultConst k M_cut * Real.exp (-δ * L) * ‖w‖ := by ring

private theorem restrictW_half2_exists
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {hm : m₁.stage.path.matches m₂.stage.path} {A₁ A₂ : FloerTube q} {S_q : ConstOrbitSetup m₁ A₁}
    {G : FixedGluingConstants m₁ m₂ A₁ S_q} {P : TubeDeformThreshold m₁ m₂ A₁ A₂}
    {Q₁ : EndTailThreshold m₁ A₁} {Q₂ : PosEndTailThreshold m₂ A₁}
    {L : ℝ} {hL_nd : neckDeformMinL P ≤ L} {hL_R : (max m₁.R m₂.R : ℝ) ≤ L / 2 - 4}
    {hL_tail : max (max Q₁.N Q₂.N) (G.M_all + 8) ≤ L / 2 - 4}
    {hUq_def hUq_t1 hUq_t2 qf}
    (hc : GluedCollarProps m₁ m₂ hm A₁ A₂ S_q G P Q₁ Q₂ L hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf)
    (DW : GluedSplitWData m₁ m₂ hm A₁ A₂ S_q G P Q₁ Q₂ L hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf)
    {M_cut : ℝ} (hMcut_pos : 0 < M_cut)
    (hM1 : ∀ j ≤ k, ∀ s : ℝ, |iteratedDeriv j neckCut98 s| ≤ M_cut)
    (w : SplitBanach DW.splitW DW.glueW DW.glueW_comp_splitW)
    (ξ : PlaneCoord → T.E) (hξ : qf.F₀.d₁.glued.src.rel w.val ξ) :
    let xq0 : S_q.Uq := ⟨(neckDeformStage P L hL_nd 0).includeData, (G.hV_iso _ (hUq_def 0)).choose⟩
    ∃ v₂ : S_q.g.W,
      S_q.g.toTrivialization.srcRef.rel v₂ (fun z => (neckCut98 (z 1 - L) * (1 - floerStep (z 1 - L))) •
        (S_q.g.toTrivialization.srcTransport xq0 (z + (-L) • planeDir 1)).symm (ξ (z + (-L) • planeDir 1))) ∧
      ‖sqShiftSrc S_q L v₂‖ ≤
        G.C_a₀ * Real.exp (δ * G.a₀) * G.C_iso * G.C_eq * axisMultConst k M_cut * Real.exp (-δ * L) * ‖w‖ := by
  have hM_half : G.M_all + 8 ≤ L / 2 - 4 := (le_max_right _ _).trans hL_tail
  have hL_ge : G.a₀ + 8 ≤ L := by linarith [G.ha₀_eq, G.hM_all_ge, hM_half]
  have hL_20 := hc.hL_20
  let xq0 : S_q.Uq := ⟨(neckDeformStage P L hL_nd 0).includeData, (G.hV_iso _ (hUq_def 0)).choose⟩
  let xt2 : S_q.Uq := ⟨(tail2Stage m₁ Q₂ (L / 2 - 4)
    (max_le ((le_max_right _ _).trans ((le_max_left _ _).trans hL_tail))
      (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)]))).includeData,
    (G.hV_iso _ hUq_t2).choose⟩
  have hsw2 := (DW.splitW_rep w.val ξ hξ).2
  obtain ⟨mul98_2, hmul98_2_n, hmul98_2_rep⟩ := exists_axis_mul_src m₂.src hMcut_pos.le
    (neckCut98_contDiff.comp (contDiff_id.sub contDiff_const))
    (R := L + 2) (cPos := 0) (cNeg := 0)
    (fun s hs => by change neckCut98 (s - L) = 0; exact neckCut98_eq_zero (by rw [abs_of_nonneg (by linarith)]; linarith))
    (fun s hs => by change neckCut98 (s - L) = 0; exact neckCut98_eq_zero (by rw [abs_of_nonpos (by linarith)]; linarith))
    (fun j hj s => by simpa only [sub_eq_add_neg] using neckCut98_shift_deriv_bound hM1 (-L) j hj s)
  obtain ⟨tr2, htr2⟩ := exists_shift_pos_clm_src m₂.src (S_q.g.toTrivialization.srcModel xt2)
    (a := 0) (B' := L / 2 - 2) (B := L / 2 - 1) (by linarith)
    (fun y hy => by simpa only [neg_zero, zero_smul, add_zero] using hc.hu_xt2 y hy)
    (φ := fun s => stepCutoff (L - 3) (L - 2) s) (stepCutoff_contDiff _ _)
    (Rφ := L) (cPos := 1)
    (fun s hs => stepCutoff_eq_one (by linarith) (by linarith))
    (fun s hs => stepCutoff_eq_zero (by linarith) (by linarith [hL_20]))
  let u₂ : m₂.W := mul98_2 (DW.splitW w.val).2
  let v₂ : S_q.g.W := (S_q.g.toTrivialization.srcIso xt2).symm (tr2 u₂)
  let f₂ : PlaneCoord → T.E := fun y =>
    neckCut98 (y 1 - L) • (1 - floerStep (y 1 - L)) •
      (if |(y + (-L) • planeDir 1) 1| < 3 / 2 then
        S_q.g.toTrivialization.srcTransport xt2 (y + (-L) • planeDir 1 + L • planeDir 1)
          ((S_q.g.toTrivialization.srcTransport xq0 (y + (-L) • planeDir 1)).symm (ξ (y + (-L) • planeDir 1)))
      else ξ (y + (-L) • planeDir 1))
  have hu2_rep : m₂.src.rel u₂ f₂ := hmul98_2_rep (DW.splitW w.val).2 _ hsw2
  have htr2_rep : (S_q.g.toTrivialization.srcModel xt2).rel (tr2 u₂) f₂ := by
    refine src_ae_rep_of_ae' (S_q.g.toTrivialization.srcModel xt2) (htr2 u₂ f₂ hu2_rep)
      (Filter.Eventually.of_forall fun z => ?_)
    dsimp only [f₂]
    simp only [zero_smul, add_zero]
    by_cases hlt : |z 1 - L| < 3 / 2
    · have h1c : stepCutoff (L - 3) (L - 2) (z 1) = 1 :=
        stepCutoff_eq_one (by linarith) (by linarith [(abs_lt.1 hlt).1])
      rw [h1c, one_smul]
    · have h0 : neckCut98 (z 1 - L) = 0 := neckCut98_eq_zero (by linarith [not_lt.1 hlt])
      simp only [h0, zero_smul, smul_zero]
  have hv2_rep : S_q.g.toTrivialization.srcRef.rel v₂
      (fun z => (neckCut98 (z 1 - L) * (1 - floerStep (z 1 - L))) •
        (S_q.g.toTrivialization.srcTransport xq0 (z + (-L) • planeDir 1)).symm (ξ (z + (-L) • planeDir 1))) := by
    refine src_ae_rep_of_ae' S_q.g.toTrivialization.srcRef
      (srcIso_symm_rep_gs S_q xt2.2 _ f₂ htr2_rep) (Filter.Eventually.of_forall fun z => ?_)
    dsimp only [f₂]
    have hz1 : (z + (-L) • planeDir 1) 1 = z 1 - L := by simp [planeDir]; ring
    have hcn : z + (-L) • planeDir 1 + L • planeDir 1 = z := by
      rw [add_assoc, ← add_smul, neg_add_cancel, zero_smul, add_zero]
    by_cases hlt : |z 1 - L| < 3 / 2
    · rw [hz1, hcn, if_pos hlt]
      simp only [ContinuousLinearEquiv.map_smul, smul_smul]
      congr 1
      exact (S_q.g.toTrivialization.srcTransport xt2 z).symm_apply_apply _
    · have h098 : neckCut98 (z 1 - L) = 0 := neckCut98_eq_zero (by linarith [not_lt.1 hlt])
      simp only [h098, zero_smul, map_zero, zero_mul]
  have hsh2 := sqShiftSrc_pos_to_origin_le G (L := L) (by linarith) v₂ _ hv2_rep fun z hz => by
    have h098 : neckCut98 (z 1 - L) = 0 := neckCut98_eq_zero (by rw [abs_of_nonpos (by linarith)]; linarith)
    simp only [h098, zero_mul, zero_smul]
  have hv2_le : ‖v₂‖ ≤ G.C_iso * ‖tr2 u₂‖ := by
    have h1 := ((G.hV_iso _ hUq_t2).choose_spec.1 v₂).2
    dsimp only [v₂] at h1; rw [ContinuousLinearEquiv.apply_symm_apply] at h1; exact h1
  have htr2_le : ‖tr2 u₂‖ ≤ G.C_eq * ‖u₂‖ :=
    (norm_eq_m2_ws_pos_tail G xt2.2 (M_supp := L / 2 - 1) (by linarith)
      (fun z hz => hc.hu_xt2 z (by linarith)) u₂ (tr2 u₂) f₂ hu2_rep htr2_rep (fun z hz => by
        dsimp only [f₂]
        have h098 : neckCut98 (z 1 - L) = 0 := neckCut98_eq_zero (by rw [abs_of_nonpos (by linarith)]; linarith)
        simp only [h098, zero_smul])).1
  have hu2_le : ‖u₂‖ ≤ axisMultConst k M_cut * ‖w‖ :=
    ((mul98_2.le_opNorm (DW.splitW w.val).2).trans (mul_le_mul_of_nonneg_right hmul98_2_n (norm_nonneg _))).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (axisMultConst_nonneg k hMcut_pos.le))
  have hCiso_nn : 0 ≤ G.C_iso := G.hC_iso_pos.le
  have hCeq_nn : 0 ≤ G.C_eq := by linarith only [G.hC_eq_pos]
  have hCa0_nn : 0 ≤ G.C_a₀ := by linarith only [G.hC_a₀_pos]
  refine ⟨v₂, hv2_rep, ?_⟩
  have h1 : ‖v₂‖ ≤ G.C_iso * (G.C_eq * (axisMultConst k M_cut * ‖w‖)) :=
    hv2_le.trans (mul_le_mul_of_nonneg_left (htr2_le.trans (mul_le_mul_of_nonneg_left hu2_le hCeq_nn)) hCiso_nn)
  calc ‖sqShiftSrc S_q L v₂‖
      ≤ G.C_a₀ * Real.exp (δ * G.a₀) * Real.exp (-δ * L) * ‖v₂‖ := hsh2
    _ ≤ G.C_a₀ * Real.exp (δ * G.a₀) * Real.exp (-δ * L) *
        (G.C_iso * (G.C_eq * (axisMultConst k M_cut * ‖w‖))) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = G.C_a₀ * Real.exp (δ * G.a₀) * G.C_iso * G.C_eq * axisMultConst k M_cut * Real.exp (-δ * L) * ‖w‖ := by ring

private theorem restrictW_le_of_splitW
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {hm : m₁.stage.path.matches m₂.stage.path} {A₁ A₂ : FloerTube q} {S_q : ConstOrbitSetup m₁ A₁}
    {G : FixedGluingConstants m₁ m₂ A₁ S_q} {P : TubeDeformThreshold m₁ m₂ A₁ A₂}
    {Q₁ : EndTailThreshold m₁ A₁} {Q₂ : PosEndTailThreshold m₂ A₁}
    {L : ℝ} {hL_nd : neckDeformMinL P ≤ L} {hL_R : (max m₁.R m₂.R : ℝ) ≤ L / 2 - 4}
    {hL_tail : max (max Q₁.N Q₂.N) (G.M_all + 8) ≤ L / 2 - 4}
    {hUq_def hUq_t1 hUq_t2 qf}
    (hc : GluedCollarProps m₁ m₂ hm A₁ A₂ S_q G P Q₁ Q₂ L hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf)
    (DW : GluedSplitWData m₁ m₂ hm A₁ A₂ S_q G P Q₁ Q₂ L hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf)
    {M_cut : ℝ} (hMcut_pos : 0 < M_cut)
    (hM1 : ∀ j ≤ k, ∀ s : ℝ, |iteratedDeriv j neckCut98 s| ≤ M_cut)
    (w : SplitBanach DW.splitW DW.glueW DW.glueW_comp_splitW) :
    ‖qf.restrictW ((qf.F₀.transport.entry.symm.trans SplitBanach.equiv).symm w)‖ ≤
      (2 * G.C_a₀ * Real.exp (δ * G.a₀) * G.C_iso * G.C_eq * axisMultConst k M_cut) *
        Real.exp (-δ * L) * ‖w‖ := by
  let eW : qf.F₀.transport.W ≃L[ℝ] SplitBanach DW.splitW DW.glueW DW.glueW_comp_splitW :=
    qf.F₀.transport.entry.symm.trans SplitBanach.equiv
  obtain ⟨ξ0, hξ0⟩ := qf.F₀.d₁.glued.src.isRealization.exists_rep w.val
  let ξ : PlaneCoord → T.E := ξ0
  have hξ : qf.F₀.d₁.glued.src.rel w.val ξ := hξ0
  have heW_symm : qf.F₀.transport.entry.symm (eW.symm w) = w.val := by
    dsimp only [eW]
    rw [ContinuousLinearEquiv.symm_trans_apply, ContinuousLinearEquiv.symm_symm,
      ContinuousLinearEquiv.symm_apply_apply]
    rfl
  have hres_rep := qf.restrictW_rep (eW.symm w) ξ (by rwa [heW_symm])
  obtain ⟨v₁, hv1_rep, hterm1⟩ := restrictW_half1_exists hc DW hMcut_pos hM1 w ξ hξ
  obtain ⟨v₂, hv2_rep, hterm2⟩ := restrictW_half2_exists hc DW hMcut_pos hM1 w ξ hξ
  have hres_eq : qf.restrictW (eW.symm w) = sqShiftSrc S_q (-L) v₁ + sqShiftSrc S_q L v₂ := by
    have hs1 := sqShiftSrc_rep S_q (-L) v₁ _ hv1_rep
    have hs2 := sqShiftSrc_rep S_q L v₂ _ hv2_rep
    have hsum := S_q.g.toTrivialization.srcRef.isRealization.rel_add _ _ _ _ hs1 hs2
    exact src_eq_of_rep_ae S_q.g.toTrivialization.srcRef hres_rep hsum (Filter.Eventually.of_forall fun y => by
      have h1 : (y + (-L) • planeDir 1) 1 + L = y 1 := by simp [planeDir]
      have h2 : (y + L • planeDir 1) 1 - L = y 1 := by simp [planeDir]
      have hc1 : y + (-L) • planeDir 1 + L • planeDir 1 = y := by
        rw [add_assoc, ← add_smul, neg_add_cancel, zero_smul, add_zero]
      have hc2 : y + L • planeDir 1 + (-L) • planeDir 1 = y := by
        rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
      simp only [Pi.add_apply, h1, h2, hc1, hc2, ← add_smul, ContinuousLinearEquiv.map_smul]
      congr 1; ring)
  change ‖qf.restrictW (eW.symm w)‖ ≤ _
  rw [hres_eq]
  calc ‖sqShiftSrc S_q (-L) v₁ + sqShiftSrc S_q L v₂‖
      ≤ ‖sqShiftSrc S_q (-L) v₁‖ + ‖sqShiftSrc S_q L v₂‖ := norm_add_le _ _
    _ ≤ _ := add_le_add hterm1 hterm2
    _ = (2 * G.C_a₀ * Real.exp (δ * G.a₀) * G.C_iso * G.C_eq * axisMultConst k M_cut) *
          Real.exp (-δ * L) * ‖w‖ := by ring

private theorem embedY_le_of_splitY
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {hm : m₁.stage.path.matches m₂.stage.path} {A₁ A₂ : FloerTube q} {S_q : ConstOrbitSetup m₁ A₁}
    {G : FixedGluingConstants m₁ m₂ A₁ S_q} {P : TubeDeformThreshold m₁ m₂ A₁ A₂}
    {Q₁ : EndTailThreshold m₁ A₁} {Q₂ : PosEndTailThreshold m₂ A₁}
    {L : ℝ} {hL_nd : neckDeformMinL P ≤ L} {hL_R : (max m₁.R m₂.R : ℝ) ≤ L / 2 - 4}
    {hL_tail : max (max Q₁.N Q₂.N) (G.M_all + 8) ≤ L / 2 - 4}
    {hUq_def hUq_t1 hUq_t2 qf}
    (hc : GluedCollarProps m₁ m₂ hm A₁ A₂ S_q G P Q₁ Q₂ L hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf)
    (DY : GluedSplitYData m₁ m₂ hm A₁ A₂ S_q G P Q₁ Q₂ L hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf)
    {M_cut : ℝ} (hMcut_pos : 0 < M_cut)
    (hM2 : ∀ j ≤ k, ∀ s : ℝ, |iteratedDeriv j (fun t => floerStep t * neckCut17 t) s| ≤ M_cut)
    (hM3 : ∀ j ≤ k, ∀ s : ℝ, |iteratedDeriv j (fun t => (1 - floerStep t) * neckCut17 t) s| ≤ M_cut)
    (z : S_q.g.Y) :
    ‖(qf.F₀.transport.exit.symm.trans SplitBanach.equiv : qf.F₀.transport.Y ≃L[ℝ]
        SplitBanach DY.splitY DY.glueY DY.glueY_comp_splitY) (qf.embedY z)‖ ≤
      (G.C_eq * G.C_iso * G.C_a₀ * axisMultConst (k - 1) M_cut) * Real.exp (δ * L) * ‖z‖ := by
  have hM_half : G.M_all + 8 ≤ L / 2 - 4 := (le_max_right _ _).trans hL_tail
  have hL_ge : G.a₀ + 8 ≤ L := by linarith [G.ha₀_eq, G.hM_all_ge, hM_half]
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
  obtain ⟨η, hη⟩ := S_q.g.toTrivialization.tgtRef.isRealization.exists_rep z
  let y₀ : d₁.glued.Y := qf.F₀.transport.exit.symm (qf.embedY z)
  have hy0_rep := qf.embedY_rep z η hη
  have heY_norm : ‖(qf.F₀.transport.exit.symm.trans SplitBanach.equiv : qf.F₀.transport.Y ≃L[ℝ]
      SplitBanach DY.splitY DY.glueY DY.glueY_comp_splitY) (qf.embedY z)‖ = ‖DY.splitY y₀‖ := rfl
  rw [heY_norm]
  obtain ⟨hsy1, hsy2⟩ := DY.splitY_rep y₀ _ hy0_rep
  have hfn2 : ContDiff ℝ ∞ (fun s : ℝ => floerStep s * neckCut17 s) :=
    floerStep_contDiff.mul neckCut17_contDiff
  have hfn3 : ContDiff ℝ ∞ (fun s : ℝ => (1 - floerStep s) * neckCut17 s) :=
    (contDiff_const.sub floerStep_contDiff).mul neckCut17_contDiff
  obtain ⟨mul_pos, hmul_pos_n, hmul_pos_rep⟩ := exists_axis_mul_tgt S_q.g.toTrivialization.tgtRef
    hMcut_pos.le hfn2 (R := 2) (cPos := 0) (cNeg := 0)
    (fun s hs => by simp [neckCut17_eq_zero (by rw [abs_of_nonneg (by linarith)]; linarith)])
    (fun s hs => by simp [neckCut17_eq_zero (by rw [abs_of_nonpos (by linarith)]; linarith)])
    (fun j hj s => hM2 j (hj.trans (Nat.sub_le _ _)) s)
  obtain ⟨mul_neg, hmul_neg_n, hmul_neg_rep⟩ := exists_axis_mul_tgt S_q.g.toTrivialization.tgtRef
    hMcut_pos.le hfn3 (R := 2) (cPos := 0) (cNeg := 0)
    (fun s hs => by simp [neckCut17_eq_zero (by rw [abs_of_nonneg (by linarith)]; linarith)])
    (fun s hs => by simp [neckCut17_eq_zero (by rw [abs_of_nonpos (by linarith)]; linarith)])
    (fun j hj s => hM3 j (hj.trans (Nat.sub_le _ _)) s)
  let z₁ := mul_pos z; let z₂ := mul_neg z
  have hz1_rep := hmul_pos_rep z η hη
  have hz2_rep := hmul_neg_rep z η hη
  let zs1 := sqShiftTgt S_q L z₁; let zs2 := sqShiftTgt S_q (-L) z₂
  have hzs1_rep := sqShiftTgt_rep S_q L z₁ _ hz1_rep
  have hzs2_rep := sqShiftTgt_rep S_q (-L) z₂ _ hz2_rep
  let yt1 := S_q.g.toTrivialization.tgtIso xt1 zs1
  let yt2 := S_q.g.toTrivialization.tgtIso xt2 zs2
  have hyt1_rep := S_q.g.toTrivialization.tgt_rep xt1 zs1 _ hzs1_rep
  have hyt2_rep := S_q.g.toTrivialization.tgt_rep xt2 zs2 _ hzs2_rep
  have hrep1_eq : (S_q.g.toTrivialization.tgtModel xt1).rel yt1
      (fun z' => floerStep (z' 1 + L) •
        (if |(z' + L • planeDir 1) 1| < 3 / 2 then
          ((S_q.g.toTrivialization.tgtTransport xt1 (z' + L • planeDir 1 + (-L) • planeDir 1)).toContinuousLinearMap.comp
            ((S_q.g.toTrivialization.tgtTransport xq0 (z' + L • planeDir 1)).symm).toContinuousLinearMap).comp
            (neckCut17 ((z' + L • planeDir 1) 1) •
              (S_q.g.toTrivialization.tgtTransport xq0 (z' + L • planeDir 1)).toContinuousLinearMap.comp (η (z' + L • planeDir 1)))
        else neckCut17 ((z' + L • planeDir 1) 1) •
          (S_q.g.toTrivialization.tgtTransport xq0 (z' + L • planeDir 1)).toContinuousLinearMap.comp (η (z' + L • planeDir 1)))) := by
    have hae : ∀ᵐ z' : PlaneCoord,
        (S_q.g.toTrivialization.tgtTransport xt1 z').toContinuousLinearMap.comp
          ((floerStep ((z' + L • planeDir 1) 1) * neckCut17 ((z' + L • planeDir 1) 1)) • η (z' + L • planeDir 1)) =
        floerStep (z' 1 + L) •
          (if |(z' + L • planeDir 1) 1| < 3 / 2 then
            ((S_q.g.toTrivialization.tgtTransport xt1 (z' + L • planeDir 1 + (-L) • planeDir 1)).toContinuousLinearMap.comp
              ((S_q.g.toTrivialization.tgtTransport xq0 (z' + L • planeDir 1)).symm).toContinuousLinearMap).comp
              (neckCut17 ((z' + L • planeDir 1) 1) •
                (S_q.g.toTrivialization.tgtTransport xq0 (z' + L • planeDir 1)).toContinuousLinearMap.comp (η (z' + L • planeDir 1)))
          else neckCut17 ((z' + L • planeDir 1) 1) •
            (S_q.g.toTrivialization.tgtTransport xq0 (z' + L • planeDir 1)).toContinuousLinearMap.comp (η (z' + L • planeDir 1))) :=
      Filter.Eventually.of_forall fun z' => by
      ext v
      have hz1 : (z' + L • planeDir 1) 1 = z' 1 + L := by simp [planeDir]
      have hcn : z' + L • planeDir 1 + (-L) • planeDir 1 = z' := by
        rw [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero]
      change S_q.g.toTrivialization.tgtTransport xt1 z'
          ((floerStep ((z' + L • planeDir 1) 1) * neckCut17 ((z' + L • planeDir 1) 1)) • η (z' + L • planeDir 1) v) =
        floerStep (z' 1 + L) •
          (if |(z' + L • planeDir 1) 1| < 3 / 2 then
            ((S_q.g.toTrivialization.tgtTransport xt1 (z' + L • planeDir 1 + (-L) • planeDir 1)).toContinuousLinearMap.comp
              ((S_q.g.toTrivialization.tgtTransport xq0 (z' + L • planeDir 1)).symm).toContinuousLinearMap).comp
              (neckCut17 ((z' + L • planeDir 1) 1) •
                (S_q.g.toTrivialization.tgtTransport xq0 (z' + L • planeDir 1)).toContinuousLinearMap.comp (η (z' + L • planeDir 1)))
          else neckCut17 ((z' + L • planeDir 1) 1) •
            (S_q.g.toTrivialization.tgtTransport xq0 (z' + L • planeDir 1)).toContinuousLinearMap.comp (η (z' + L • planeDir 1))) v
      rw [hz1, hcn]
      by_cases hlt : |z' 1 + L| < 3 / 2
      · rw [if_pos hlt]
        change S_q.g.toTrivialization.tgtTransport xt1 z'
            ((floerStep (z' 1 + L) * neckCut17 (z' 1 + L)) • η (z' + L • planeDir 1) v) =
          floerStep (z' 1 + L) • S_q.g.toTrivialization.tgtTransport xt1 z'
            ((S_q.g.toTrivialization.tgtTransport xq0 (z' + L • planeDir 1)).symm
              (neckCut17 (z' 1 + L) • S_q.g.toTrivialization.tgtTransport xq0 (z' + L • planeDir 1) (η (z' + L • planeDir 1) v)))
        rw [ContinuousLinearEquiv.map_smul, ContinuousLinearEquiv.map_smul, ContinuousLinearEquiv.map_smul,
          ContinuousLinearEquiv.symm_apply_apply, smul_smul]
      · rw [if_neg hlt]
        change S_q.g.toTrivialization.tgtTransport xt1 z'
            ((floerStep (z' 1 + L) * neckCut17 (z' 1 + L)) • η (z' + L • planeDir 1) v) =
          floerStep (z' 1 + L) • neckCut17 (z' 1 + L) •
            S_q.g.toTrivialization.tgtTransport xq0 (z' + L • planeDir 1) (η (z' + L • planeDir 1) v)
        have h17 : neckCut17 (z' 1 + L) = 0 := neckCut17_eq_zero (by linarith [not_lt.1 hlt])
        simp only [h17, mul_zero, zero_smul, map_zero, smul_zero]
    exact tgt_ae_rep_of_ae' (S_q.g.toTrivialization.tgtModel xt1) hyt1_rep hae
  have hrep2_eq : (S_q.g.toTrivialization.tgtModel xt2).rel yt2
      (fun z' => (1 - floerStep (z' 1 - L)) •
        (if |(z' + (-L) • planeDir 1) 1| < 3 / 2 then
          ((S_q.g.toTrivialization.tgtTransport xt2 (z' + (-L) • planeDir 1 + L • planeDir 1)).toContinuousLinearMap.comp
            ((S_q.g.toTrivialization.tgtTransport xq0 (z' + (-L) • planeDir 1)).symm).toContinuousLinearMap).comp
            (neckCut17 ((z' + (-L) • planeDir 1) 1) •
              (S_q.g.toTrivialization.tgtTransport xq0 (z' + (-L) • planeDir 1)).toContinuousLinearMap.comp (η (z' + (-L) • planeDir 1)))
        else neckCut17 ((z' + (-L) • planeDir 1) 1) •
          (S_q.g.toTrivialization.tgtTransport xq0 (z' + (-L) • planeDir 1)).toContinuousLinearMap.comp (η (z' + (-L) • planeDir 1)))) := by
    have hae : ∀ᵐ z' : PlaneCoord,
        (S_q.g.toTrivialization.tgtTransport xt2 z').toContinuousLinearMap.comp
          (((1 - floerStep ((z' + (-L) • planeDir 1) 1)) * neckCut17 ((z' + (-L) • planeDir 1) 1)) • η (z' + (-L) • planeDir 1)) =
        (1 - floerStep (z' 1 - L)) •
          (if |(z' + (-L) • planeDir 1) 1| < 3 / 2 then
            ((S_q.g.toTrivialization.tgtTransport xt2 (z' + (-L) • planeDir 1 + L • planeDir 1)).toContinuousLinearMap.comp
              ((S_q.g.toTrivialization.tgtTransport xq0 (z' + (-L) • planeDir 1)).symm).toContinuousLinearMap).comp
              (neckCut17 ((z' + (-L) • planeDir 1) 1) •
                (S_q.g.toTrivialization.tgtTransport xq0 (z' + (-L) • planeDir 1)).toContinuousLinearMap.comp (η (z' + (-L) • planeDir 1)))
          else neckCut17 ((z' + (-L) • planeDir 1) 1) •
            (S_q.g.toTrivialization.tgtTransport xq0 (z' + (-L) • planeDir 1)).toContinuousLinearMap.comp (η (z' + (-L) • planeDir 1))) :=
      Filter.Eventually.of_forall fun z' => by
      ext v
      have hz1 : (z' + (-L) • planeDir 1) 1 = z' 1 - L := by simp [planeDir]; ring
      have hcn : z' + (-L) • planeDir 1 + L • planeDir 1 = z' := by
        rw [add_assoc, ← add_smul, neg_add_cancel, zero_smul, add_zero]
      change S_q.g.toTrivialization.tgtTransport xt2 z'
          (((1 - floerStep ((z' + (-L) • planeDir 1) 1)) * neckCut17 ((z' + (-L) • planeDir 1) 1)) • η (z' + (-L) • planeDir 1) v) =
        (1 - floerStep (z' 1 - L)) •
          (if |(z' + (-L) • planeDir 1) 1| < 3 / 2 then
            ((S_q.g.toTrivialization.tgtTransport xt2 (z' + (-L) • planeDir 1 + L • planeDir 1)).toContinuousLinearMap.comp
              ((S_q.g.toTrivialization.tgtTransport xq0 (z' + (-L) • planeDir 1)).symm).toContinuousLinearMap).comp
              (neckCut17 ((z' + (-L) • planeDir 1) 1) •
                (S_q.g.toTrivialization.tgtTransport xq0 (z' + (-L) • planeDir 1)).toContinuousLinearMap.comp (η (z' + (-L) • planeDir 1)))
          else neckCut17 ((z' + (-L) • planeDir 1) 1) •
            (S_q.g.toTrivialization.tgtTransport xq0 (z' + (-L) • planeDir 1)).toContinuousLinearMap.comp (η (z' + (-L) • planeDir 1))) v
      rw [hz1, hcn]
      by_cases hlt : |z' 1 - L| < 3 / 2
      · rw [if_pos hlt]
        change S_q.g.toTrivialization.tgtTransport xt2 z'
            (((1 - floerStep (z' 1 - L)) * neckCut17 (z' 1 - L)) • η (z' + (-L) • planeDir 1) v) =
          (1 - floerStep (z' 1 - L)) • S_q.g.toTrivialization.tgtTransport xt2 z'
            ((S_q.g.toTrivialization.tgtTransport xq0 (z' + (-L) • planeDir 1)).symm
              (neckCut17 (z' 1 - L) • S_q.g.toTrivialization.tgtTransport xq0 (z' + (-L) • planeDir 1) (η (z' + (-L) • planeDir 1) v)))
        rw [ContinuousLinearEquiv.map_smul, ContinuousLinearEquiv.map_smul, ContinuousLinearEquiv.map_smul,
          ContinuousLinearEquiv.symm_apply_apply, smul_smul]
      · rw [if_neg hlt]
        change S_q.g.toTrivialization.tgtTransport xt2 z'
            (((1 - floerStep (z' 1 - L)) * neckCut17 (z' 1 - L)) • η (z' + (-L) • planeDir 1) v) =
          (1 - floerStep (z' 1 - L)) • neckCut17 (z' 1 - L) •
            S_q.g.toTrivialization.tgtTransport xq0 (z' + (-L) • planeDir 1) (η (z' + (-L) • planeDir 1) v)
        have h17 : neckCut17 (z' 1 - L) = 0 := neckCut17_eq_zero (by linarith [not_lt.1 hlt])
        simp only [h17, mul_zero, zero_smul, map_zero, smul_zero]
    exact tgt_ae_rep_of_ae' (S_q.g.toTrivialization.tgtModel xt2) hyt2_rep hae
  have hCeq_nn : 0 ≤ G.C_eq := by linarith only [G.hC_eq_pos]
  have hCiso_nn : 0 ≤ G.C_iso := G.hC_iso_pos.le
  have hCa0_nn : 0 ≤ G.C_a₀ := by linarith only [G.hC_a₀_pos]
  have hnorm1 : ‖(DY.splitY y₀).1‖ ≤
      (G.C_eq * G.C_iso * G.C_a₀ * axisMultConst (k - 1) M_cut) * Real.exp (δ * L) * ‖z‖ := by
    have h1 := (norm_eq_m1_ys_neg_tail G xt1.2 (M_supp := L / 2 - 1) (by linarith)
      (fun z' hz' => hc.hu_xt1 z' (by linarith)) (DY.splitY y₀).1 yt1 _ hsy1 hrep1_eq (fun z' hz' => by
        have h17 : neckCut17 ((z' + L • planeDir 1) 1) = 0 := by
          have hz1 : (z' + L • planeDir 1) 1 = z' 1 + L := by simp [planeDir]
          rw [hz1]; exact neckCut17_eq_zero (by rw [abs_of_nonneg (by linarith)]; linarith)
        simp only [h17, zero_smul, ContinuousLinearMap.comp_zero, smul_zero, ite_self])).2
    have h2 : ‖yt1‖ ≤ G.C_iso * ‖zs1‖ := ((G.hV_iso _ hUq_t1).choose_spec.2 zs1).1
    have h3 : ‖zs1‖ ≤ G.C_a₀ * Real.exp (δ * L) * ‖z₁‖ :=
      sqShiftTgt_origin_to_neg_le G (by linarith) z₁ _ hz1_rep fun y hy => by
        have h17 : neckCut17 (y 1) = 0 := neckCut17_eq_zero (by linarith)
        simp [h17]
    have h4 : ‖z₁‖ ≤ axisMultConst (k - 1) M_cut * ‖z‖ :=
      (mul_pos.le_opNorm z).trans (mul_le_mul_of_nonneg_right hmul_pos_n (norm_nonneg z))
    calc ‖(DY.splitY y₀).1‖ ≤ G.C_eq * ‖yt1‖ := h1
      _ ≤ G.C_eq * (G.C_iso * ‖zs1‖) := mul_le_mul_of_nonneg_left h2 hCeq_nn
      _ ≤ G.C_eq * (G.C_iso * (G.C_a₀ * Real.exp (δ * L) * ‖z₁‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hCiso_nn) hCeq_nn
      _ ≤ G.C_eq * (G.C_iso * (G.C_a₀ * Real.exp (δ * L) * (axisMultConst (k - 1) M_cut * ‖z‖))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h4 (by positivity)) hCiso_nn) hCeq_nn
      _ = (G.C_eq * G.C_iso * G.C_a₀ * axisMultConst (k - 1) M_cut) * Real.exp (δ * L) * ‖z‖ := by ring
  have hnorm2 : ‖(DY.splitY y₀).2‖ ≤
      (G.C_eq * G.C_iso * G.C_a₀ * axisMultConst (k - 1) M_cut) * Real.exp (δ * L) * ‖z‖ := by
    have h1 := (norm_eq_m2_ys_pos_tail G xt2.2 (M_supp := L / 2 - 1) (by linarith)
      (fun z' hz' => hc.hu_xt2 z' (by linarith)) (DY.splitY y₀).2 yt2 _ hsy2 hrep2_eq (fun z' hz' => by
        have h17 : neckCut17 ((z' + (-L) • planeDir 1) 1) = 0 := by
          have hz1 : (z' + (-L) • planeDir 1) 1 = z' 1 - L := by simp [planeDir]; ring
          rw [hz1]; exact neckCut17_eq_zero (by rw [abs_of_nonpos (by linarith)]; linarith)
        simp only [h17, zero_smul, ContinuousLinearMap.comp_zero, smul_zero, ite_self])).2
    have h2 : ‖yt2‖ ≤ G.C_iso * ‖zs2‖ := ((G.hV_iso _ hUq_t2).choose_spec.2 zs2).1
    have h3 : ‖zs2‖ ≤ G.C_a₀ * Real.exp (δ * L) * ‖z₂‖ :=
      sqShiftTgt_origin_to_pos_le G (by linarith) z₂ _ hz2_rep fun y hy => by
        have h17 : neckCut17 (y 1) = 0 := neckCut17_eq_zero (by linarith)
        simp [h17]
    have h4 : ‖z₂‖ ≤ axisMultConst (k - 1) M_cut * ‖z‖ :=
      (mul_neg.le_opNorm z).trans (mul_le_mul_of_nonneg_right hmul_neg_n (norm_nonneg z))
    calc ‖(DY.splitY y₀).2‖ ≤ G.C_eq * ‖yt2‖ := h1
      _ ≤ G.C_eq * (G.C_iso * ‖zs2‖) := mul_le_mul_of_nonneg_left h2 hCeq_nn
      _ ≤ G.C_eq * (G.C_iso * (G.C_a₀ * Real.exp (δ * L) * ‖z₂‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hCiso_nn) hCeq_nn
      _ ≤ G.C_eq * (G.C_iso * (G.C_a₀ * Real.exp (δ * L) * (axisMultConst (k - 1) M_cut * ‖z‖))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h4 (by positivity)) hCiso_nn) hCeq_nn
      _ = (G.C_eq * G.C_iso * G.C_a₀ * axisMultConst (k - 1) M_cut) * Real.exp (δ * L) * ‖z‖ := by ring
  exact max_le hnorm1 hnorm2

/-- Construct `GluedSplitData` with the FIXED `L`-independent constant `opDiffConst G M_cut`. -/
theorem exists_gluedSplitData
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ)
    (hm : m₁.stage.path.matches m₂.stage.path)
    (A₁ A₂ : FloerTube q) (S_q : ConstOrbitSetup m₁ A₁)
    (G : FixedGluingConstants m₁ m₂ A₁ S_q)
    (P : TubeDeformThreshold m₁ m₂ A₁ A₂)
    (Q₁ : EndTailThreshold m₁ A₁) (Q₂ : PosEndTailThreshold m₂ A₁) :
    ∃ M_cut : ℝ, 0 < M_cut ∧
      ∀ (L : ℝ) (hL_nd : neckDeformMinL P ≤ L)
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
          (fun τ => (G.hV_iso _ (hUq_def τ)).choose)),
        ∃ D : GluedSplitData m₁ m₂ hm A₁ A₂ S_q G P Q₁ Q₂ L hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf,
          D.C_diff = opDiffConst G M_cut ∧
          D.C_res = 2 * G.C_a₀ * Real.exp (δ * G.a₀) * G.C_iso * G.C_eq * axisMultConst k M_cut := by
  obtain ⟨M1, _, hM1⟩ := exists_deriv_bound_of_const_outside neckCut98_contDiff
    (R := 2) (cPos := 0) (cNeg := 0)
    (fun s hs => neckCut98_eq_zero (by rw [abs_of_nonneg (by linarith)]; linarith))
    (fun s hs => neckCut98_eq_zero (by rw [abs_of_nonpos (by linarith)]; linarith)) k
  have hfn2 : ContDiff ℝ ∞ (fun s : ℝ => floerStep s * neckCut17 s) :=
    floerStep_contDiff.mul neckCut17_contDiff
  obtain ⟨M2, _, hM2⟩ := exists_deriv_bound_of_const_outside hfn2
    (R := 2) (cPos := 0) (cNeg := 0)
    (fun s hs => by simp [neckCut17_eq_zero (by rw [abs_of_nonneg (by linarith)]; linarith)])
    (fun s hs => by simp [neckCut17_eq_zero (by rw [abs_of_nonpos (by linarith)]; linarith)]) k
  have hfn3 : ContDiff ℝ ∞ (fun s : ℝ => (1 - floerStep s) * neckCut17 s) :=
    (contDiff_const.sub floerStep_contDiff).mul neckCut17_contDiff
  obtain ⟨M3, _, hM3⟩ := exists_deriv_bound_of_const_outside hfn3
    (R := 2) (cPos := 0) (cNeg := 0)
    (fun s hs => by simp [neckCut17_eq_zero (by rw [abs_of_nonneg (by linarith)]; linarith)])
    (fun s hs => by simp [neckCut17_eq_zero (by rw [abs_of_nonpos (by linarith)]; linarith)]) k
  let M_cut : ℝ := max 1 (max M1 (max M2 M3))
  have hMcut_pos : 0 < M_cut := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM1_le : M1 ≤ M_cut := le_trans (le_max_left _ _) (le_max_right _ _)
  have hM2_le : M2 ≤ M_cut := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hM3_le : M3 ≤ M_cut := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  refine ⟨M_cut, hMcut_pos, fun L hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf => ?_⟩
  have hc := mk_gluedCollarProps m₁ m₂ hm A₁ A₂ S_q G P Q₁ Q₂ L hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf
  obtain ⟨DW⟩ := exists_gluedSplitWData m₁ m₂ hm A₁ A₂ S_q G P Q₁ Q₂ L hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf
  obtain ⟨DY⟩ := exists_gluedSplitYData m₁ m₂ hm A₁ A₂ S_q G P Q₁ Q₂ L hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf
  let xq0 : S_q.Uq := ⟨(neckDeformStage P L hL_nd 0).includeData, (G.hV_iso _ (hUq_def 0)).choose⟩
  let eW : qf.F₀.transport.W ≃L[ℝ] SplitBanach DW.splitW DW.glueW DW.glueW_comp_splitW :=
    qf.F₀.transport.entry.symm.trans SplitBanach.equiv
  let eY : qf.F₀.transport.Y ≃L[ℝ] SplitBanach DY.splitY DY.glueY DY.glueY_comp_splitY :=
    qf.F₀.transport.exit.symm.trans SplitBanach.equiv
  let F := renormTubeDeformFamily qf.F₀ eW eY
  have hrestrict_le : ∀ w : SplitBanach DW.splitW DW.glueW DW.glueW_comp_splitW,
      ‖qf.restrictW (eW.symm w)‖ ≤
        (2 * G.C_a₀ * Real.exp (δ * G.a₀) * G.C_iso * G.C_eq * axisMultConst k M_cut) *
          Real.exp (-δ * L) * ‖w‖ :=
    restrictW_le_of_splitW hc DW hMcut_pos (fun j hj s => (hM1 j hj s).trans hM1_le)
  have hembed_le : ∀ z : S_q.g.Y,
      ‖eY (qf.embedY z)‖ ≤
        (G.C_eq * G.C_iso * G.C_a₀ * axisMultConst (k - 1) M_cut) * Real.exp (δ * L) * ‖z‖ :=
    embedY_le_of_splitY hc DY hMcut_pos (fun j hj s => (hM2 j hj s).trans hM2_le)
      (fun j hj s => (hM3 j hj s).trans hM3_le)
  have hop_diff_le : ∀ τ : unitInterval,
      ‖(F.transport.path τ).1 - (F.transport.path 0).1‖ ≤
        opDiffConst G M_cut *
          ‖S_q.g.toTrivialization.pull S_q.D ⟨(neckDeformStage P L hL_nd τ).includeData, (G.hV_iso _ (hUq_def τ)).choose⟩ -
            S_q.g.toTrivialization.pull S_q.D xq0‖ := by
    intro τ
    let Δ := S_q.g.toTrivialization.pull S_q.D ⟨(neckDeformStage P L hL_nd τ).includeData, (G.hV_iso _ (hUq_def τ)).choose⟩ -
      S_q.g.toTrivialization.pull S_q.D xq0
    have hfac : (F.transport.path τ).1 - (F.transport.path 0).1 =
        (eY.toContinuousLinearMap.comp qf.embedY).comp
          (Δ.comp (qf.restrictW.comp eW.symm.toContinuousLinearMap)) := by
      ext w
      change eY ((qf.F₀.transport.path τ).1 (eW.symm w)) - eY ((qf.F₀.transport.path 0).1 (eW.symm w)) = _
      rw [← map_sub]
      have h1 := congrArg (fun L => L (eW.symm w)) (qf.op_diff_factor τ)
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply] at h1 ⊢
      rw [h1]
      rfl
    have hCe_nn : 0 ≤ G.C_eq * G.C_iso * G.C_a₀ * axisMultConst (k - 1) M_cut :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [G.hC_eq_pos]) G.hC_iso_pos.le)
        (by linarith only [G.hC_a₀_pos])) (axisMultConst_nonneg (k - 1) hMcut_pos.le)
    have hCr_nn : 0 ≤ 2 * G.C_a₀ * Real.exp (δ * G.a₀) * G.C_iso * G.C_eq * axisMultConst k M_cut :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [G.hC_a₀_pos]))
        (Real.exp_nonneg _)) G.hC_iso_pos.le) (by linarith only [G.hC_eq_pos])) (axisMultConst_nonneg k hMcut_pos.le)
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (mul_nonneg hCe_nn hCr_nn) (norm_nonneg Δ)) fun w => ?_
    rw [hfac]
    change ‖eY (qf.embedY (Δ (qf.restrictW (eW.symm w))))‖ ≤ _
    have h1 := hembed_le (Δ (qf.restrictW (eW.symm w)))
    have h2 := Δ.le_opNorm (qf.restrictW (eW.symm w))
    have h3 := hrestrict_le w
    have hcancel : Real.exp (δ * L) * Real.exp (-δ * L) = 1 := by rw [← Real.exp_add]; simp
    calc ‖eY (qf.embedY (Δ (qf.restrictW (eW.symm w))))‖
        ≤ (G.C_eq * G.C_iso * G.C_a₀ * axisMultConst (k - 1) M_cut) * Real.exp (δ * L) *
            ‖Δ (qf.restrictW (eW.symm w))‖ := h1
      _ ≤ (G.C_eq * G.C_iso * G.C_a₀ * axisMultConst (k - 1) M_cut) * Real.exp (δ * L) *
            (‖Δ‖ * ‖qf.restrictW (eW.symm w)‖) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg hCe_nn (Real.exp_nonneg _))
      _ ≤ (G.C_eq * G.C_iso * G.C_a₀ * axisMultConst (k - 1) M_cut) * Real.exp (δ * L) *
            (‖Δ‖ * ((2 * G.C_a₀ * Real.exp (δ * G.a₀) * G.C_iso * G.C_eq * axisMultConst k M_cut) *
              Real.exp (-δ * L) * ‖w‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (norm_nonneg Δ))
            (mul_nonneg hCe_nn (Real.exp_nonneg _))
      _ = opDiffConst G M_cut * ‖Δ‖ * (Real.exp (δ * L) * Real.exp (-δ * L)) * ‖w‖ := by
          unfold opDiffConst; ring
      _ = opDiffConst G M_cut * ‖Δ‖ * ‖w‖ := by rw [hcancel, mul_one]
  have hCdiff_pos : 0 < opDiffConst G M_cut := by
    unfold opDiffConst axisMultConst
    have h00_k : (0, 0) ∈ chartMultiIndices k := by
      simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
    have h00_k1 : (0, 0) ∈ chartMultiIndices (k - 1) := by
      simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
    have hck : (0 : ℝ) < ((chartMultiIndices k).card : ℝ) := Nat.cast_pos.2 (Finset.card_pos.2 ⟨_, h00_k⟩)
    have hck1 : (0 : ℝ) < ((chartMultiIndices (k - 1)).card : ℝ) := Nat.cast_pos.2 (Finset.card_pos.2 ⟨_, h00_k1⟩)
    have hCeq : 0 < G.C_eq := by linarith only [G.hC_eq_pos]
    have hCa0 : 0 < G.C_a₀ := by linarith only [G.hC_a₀_pos]
    have hCiso : 0 < G.C_iso := G.hC_iso_pos
    positivity
  exact ⟨{
    splitW := DW.splitW
    glueW := DW.glueW
    glueW_comp_splitW := DW.glueW_comp_splitW
    splitY := DY.splitY
    glueY := DY.glueY
    glueY_comp_splitY := DY.glueY_comp_splitY
    splitW_rep := DW.splitW_rep
    splitY_rep := DY.splitY_rep
    glueW_rep := DW.glueW_rep
    glueY_rep := DY.glueY_rep
    C_diff := opDiffConst G M_cut
    hC_diff_pos := hCdiff_pos
    C_res := 2 * G.C_a₀ * Real.exp (δ * G.a₀) * G.C_iso * G.C_eq * axisMultConst k M_cut
    hC_res_nn := by
      have h1 := G.hC_a₀_pos; have h2 := G.hC_iso_pos; have h3 := G.hC_eq_pos
      have h4 := axisMultConst_nonneg k hMcut_pos.le
      positivity
    hC_diff_indep := fun _ => trivial
    eW := eW
    eY := eY
    norm_eW := fun w => by dsimp only [eW]; simp [SplitBanach.norm_equiv]
    norm_eY := fun y => by dsimp only [eY]; simp [SplitBanach.norm_equiv]
    restrictW_le := hrestrict_le
    F := F
    F_eq := rfl
    op_diff_le := hop_diff_le }, rfl, rfl⟩

end GluedSplitSection

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal

end
