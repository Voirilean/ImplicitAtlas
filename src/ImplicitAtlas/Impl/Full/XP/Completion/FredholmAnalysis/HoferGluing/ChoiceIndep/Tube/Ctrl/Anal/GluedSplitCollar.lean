import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal.GluedSplitTransfer
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal.DeformFamily
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal.TailCutStages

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

/-- Smooth bump `1 - neckCut17` (vanishes on `|s| ≤ 17 / 16`, equals `1` on `|s| ≥ 9 / 8`). -/
def extCut17 (s : ℝ) : ℝ := 1 - neckCut17 s

theorem extCut17_contDiff : ContDiff ℝ ∞ extCut17 :=
  contDiff_const.sub neckCut17_contDiff

theorem extCut17_eq_zero {s : ℝ} (hs : |s| ≤ 17 / 16) : extCut17 s = 0 := by
  simp [extCut17, neckCut17_eq_one hs]

theorem extCut17_eq_one {s : ℝ} (hs : 9 / 8 ≤ |s|) : extCut17 s = 1 := by
  simp [extCut17, neckCut17_eq_zero hs]

/-- Smooth gluing cutoff `β_g₊(s) := floerStep (s + 2)` (`= 1` on `s ≥ -1`, `= 0` on `s ≤ -3`). -/
def glueCutPos (s : ℝ) : ℝ := floerStep (s + 2)

/-- Smooth gluing cutoff `β_g₋(s) := 1 - floerStep (s - 2)` (`= 1` on `s ≤ 1`, `= 0` on `s ≥ 3`). -/
def glueCutNeg (s : ℝ) : ℝ := 1 - floerStep (s - 2)

theorem glueCutPos_mul_step (s : ℝ) : glueCutPos s * floerStep s = floerStep s := by
  by_cases h : s ≤ -1
  · have h0 : floerStep s = 0 := floerStep_zero_of_le_neg_one h
    simp [h0]
  · have h1 : glueCutPos s = 1 := floerStep_one_of_one_le (by linarith)
    simp [h1]

theorem glueCutNeg_mul_one_sub_step (s : ℝ) :
    glueCutNeg s * (1 - floerStep s) = 1 - floerStep s := by
  by_cases h : 1 ≤ s
  · have h1 : floerStep s = 1 := floerStep_one_of_one_le h
    simp [h1]
  · have h0 : floerStep (s - 2) = 0 := floerStep_zero_of_le_neg_one (by linarith)
    simp [glueCutNeg, h0]

/-- Inverse-source trivialization representative law for any stage in `S_q.Uq`. -/
theorem srcIso_symm_rep_gs {m₁ : FloerModelledDatum T p q k δ} {A₁ : FloerTube q}
    (S_q : ConstOrbitSetup m₁ A₁) {s : FloerStage T q q k δ 0} (hs : s.includeData ∈ S_q.Uq)
    (w : S_q.g.toTrivialization.Ws ⟨s.includeData, hs⟩) (ξ : PlaneCoord → T.E)
    (hξ : (S_q.g.toTrivialization.srcModel ⟨s.includeData, hs⟩).rel w ξ) :
    S_q.g.toTrivialization.srcRef.rel ((S_q.g.toTrivialization.srcIso ⟨s.includeData, hs⟩).symm w)
      (fun z => (S_q.g.toTrivialization.srcTransport ⟨s.includeData, hs⟩ z).symm (ξ z)) := by
  let x : S_q.Uq := ⟨s.includeData, hs⟩
  obtain ⟨ζ, hζ⟩ := S_q.g.toTrivialization.srcRef.isRealization.exists_rep _
  have htr := S_q.g.toTrivialization.src_rep x _ ζ hζ
  rw [ContinuousLinearEquiv.apply_symm_apply] at htr
  have hae : ∀ᵐ z : PlaneCoord, ζ z = (S_q.g.toTrivialization.srcTransport x z).symm (ξ z) := by
    have hsub := (S_q.g.toTrivialization.srcModel x).isRealization.rel_add _ _ _ _ htr
      ((S_q.g.toTrivialization.srcModel x).isRealization.rel_smul (-1) _ _ hξ)
    have hn := (S_q.g.toTrivialization.srcModel x).isRealization.norm_rep _ _ hsub
    rw [neg_one_smul, add_neg_cancel, norm_zero] at hn
    have h0 := sourceSpace_ae_zero_of_nrm_zero (S_q.g.toTrivialization.srcModel x).choice
      ((S_q.g.toTrivialization.srcModel x).isRealization.rep_mem _ _ hsub) hn.symm
    filter_upwards [h0] with z hz
    simp only [Pi.add_apply, Pi.smul_apply, neg_one_smul] at hz
    have heq : S_q.g.toTrivialization.srcTransport x z (ζ z) = ξ z :=
      eq_of_sub_eq_zero (by rwa [sub_eq_add_neg])
    rw [← heq, ContinuousLinearEquiv.symm_apply_apply]
  exact S_q.g.toTrivialization.srcRef.ae_rep _ _ _ hζ hae
    ((alongSet_congr (S_q.g.toTrivialization.srcRef.isRealization.rep_mem _ _ hζ) (hae.mono fun _ h => h.symm)).1)

/-- Inverse-target trivialization representative law for any stage in `S_q.Uq`. -/
theorem tgtIso_symm_rep_gs {m₁ : FloerModelledDatum T p q k δ} {A₁ : FloerTube q}
    (S_q : ConstOrbitSetup m₁ A₁) {s : FloerStage T q q k δ 0} (hs : s.includeData ∈ S_q.Uq)
    (w : S_q.g.toTrivialization.Ys ⟨s.includeData, hs⟩) (η : PlaneCoord → (PlaneCoord →L[ℝ] T.E))
    (hη : (S_q.g.toTrivialization.tgtModel ⟨s.includeData, hs⟩).rel w η) :
    S_q.g.toTrivialization.tgtRef.rel ((S_q.g.toTrivialization.tgtIso ⟨s.includeData, hs⟩).symm w)
      (fun y => ((S_q.g.toTrivialization.tgtTransport ⟨s.includeData, hs⟩ y).symm).toContinuousLinearMap.comp (η y)) := by
  let x : S_q.Uq := ⟨s.includeData, hs⟩
  obtain ⟨ζ, hζ⟩ := S_q.g.toTrivialization.tgtRef.isRealization.exists_rep ((S_q.g.toTrivialization.tgtIso x).symm w)
  have htr := S_q.g.toTrivialization.tgt_rep x _ ζ hζ
  rw [ContinuousLinearEquiv.apply_symm_apply] at htr
  have hae : ∀ᵐ y : PlaneCoord,
      ζ y = ((S_q.g.toTrivialization.tgtTransport x y).symm).toContinuousLinearMap.comp (η y) := by
    have hsub := (S_q.g.toTrivialization.tgtModel x).isRealization.rel_add _ _ _ _ htr
      ((S_q.g.toTrivialization.tgtModel x).isRealization.rel_smul (-1) _ _ hη)
    have hn := (S_q.g.toTrivialization.tgtModel x).isRealization.norm_rep _ _ hsub
    rw [neg_one_smul, add_neg_cancel, norm_zero] at hn
    have h0 := targetSpace_ae_zero_of_nrm_zero (S_q.g.toTrivialization.tgtModel x).choice
      ((S_q.g.toTrivialization.tgtModel x).isRealization.rep_mem _ _ hsub) hn.symm
    filter_upwards [h0] with y hy
    ext v
    have hv := congrArg (fun L => L v) hy
    simp only [Pi.add_apply, Pi.smul_apply, neg_one_smul, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.zero_apply] at hv
    have heq : S_q.g.toTrivialization.tgtTransport x y (ζ y v) = η y v :=
      eq_of_sub_eq_zero (by rwa [sub_eq_add_neg])
    change ζ y v = (S_q.g.toTrivialization.tgtTransport x y).symm (η y v)
    rw [← heq, ContinuousLinearEquiv.symm_apply_apply]
  have hmem : (fun y => ((S_q.g.toTrivialization.tgtTransport x y).symm).toContinuousLinearMap.comp (η y)) ∈
      (targetSpace (x := S_q.sq.includeData.1) S_q.g.toTrivialization.tgtRef.choice).sub := by
    obtain ⟨hp, ha, hc⟩ := (mem_targetCarrier_iff (x := S_q.sq.includeData.1)).1
      (S_q.g.toTrivialization.tgtRef.isRealization.rep_mem _ _ hζ)
    refine (mem_targetCarrier_iff (x := S_q.sq.includeData.1)).2 ⟨?_, ?_, fun d => ?_⟩
    · have hmp := (measurePreserving_add_right volume (planeDir 0)).quasiMeasurePreserving.ae hae
      filter_upwards [hp, hae, hmp] with y hyp h1 h2; rw [← h2, hyp, h1]
    · filter_upwards [ha, hae] with y hya h1 v; rw [← h1]; exact hya v
    · exact (alongSet_congr (hc d) (hae.mono fun y hy => congrArg (fun L => L (planeDir d)) hy.symm)).1
  exact S_q.g.toTrivialization.tgtRef.ae_rep _ _ _ hζ hae hmem

/-- Bundled collar map/path agreement and transport-identity facts shared by `W` and `Y` splits. -/
structure GluedCollarProps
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
      (fun τ => (G.hV_iso _ (hUq_def τ)).choose)) : Prop where
  hL_20 : 20 ≤ L
  hu_d1_m1 : ∀ y : PlaneCoord, 1 < y 1 →
      m₁.stage.map.outward true (y + (-L) • planeDir 1) = qf.F₀.d₁.glued.stage.map.outward true y
  hu_d1_m2 : ∀ y : PlaneCoord, y 1 < -1 →
      m₂.stage.map.outward true (y + L • planeDir 1) = qf.F₀.d₁.glued.stage.map.outward true y
  hJ_d1_m1 : ∀ s : ℝ, 1 < s → m₁.stage.path.J (s - L) = qf.F₀.d₁.glued.stage.path.J s
  hJ_d1_m2 : ∀ s : ℝ, s < -1 → m₂.stage.path.J (s + L) = qf.F₀.d₁.glued.stage.path.J s
  hu_xq0 : ∀ y : PlaneCoord, |y 1| < 3 / 2 →
      (neckDeformStage P L hL_nd 0).map.outward true y = qf.F₀.d₁.glued.stage.map.outward true y
  hJ_xq0 : ∀ s : ℝ, |s| < 3 / 2 →
      (neckDeformStage P L hL_nd 0).path.J s = qf.F₀.d₁.glued.stage.path.J s
  hu_xt1 : ∀ z : PlaneCoord, z 1 < -(L / 2 - 2) →
      (tail1Stage Q₁ (L / 2 - 4)
        (max_le ((le_max_left _ _).trans ((le_max_left _ _).trans hL_tail))
          (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)]))).map.outward true z =
        m₁.stage.map.outward true z
  hu_xt2 : ∀ z : PlaneCoord, L / 2 - 2 < z 1 →
      (tail2Stage m₁ Q₂ (L / 2 - 4)
        (max_le ((le_max_right _ _).trans ((le_max_left _ _).trans hL_tail))
          (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)]))).map.outward true z =
        m₂.stage.map.outward true z
  hJ_xt1 : ∀ s : ℝ, s < -(L / 2 - 2) →
      (tail1Stage Q₁ (L / 2 - 4)
        (max_le ((le_max_left _ _).trans ((le_max_left _ _).trans hL_tail))
          (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)]))).path.J s =
        m₁.stage.path.J s
  hJ_xt2 : ∀ s : ℝ, L / 2 - 2 < s →
      (tail2Stage m₁ Q₂ (L / 2 - 4)
        (max_le ((le_max_right _ _).trans ((le_max_left _ _).trans hL_tail))
          (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)]))).path.J s =
        m₂.stage.path.J s
  hT1_src_id : ∀ y : PlaneCoord, 1 ≤ y 1 → |y 1| < 3 / 2 → ∀ v : T.E,
      let xq0 : S_q.Uq := ⟨(neckDeformStage P L hL_nd 0).includeData, (G.hV_iso _ (hUq_def 0)).choose⟩
      let xt1 : S_q.Uq := ⟨(tail1Stage Q₁ (L / 2 - 4)
        (max_le ((le_max_left _ _).trans ((le_max_left _ _).trans hL_tail))
          (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)]))).includeData,
        (G.hV_iso _ hUq_t1).choose⟩
      S_q.g.toTrivialization.srcTransport xt1 (y + (-L) • planeDir 1)
        ((S_q.g.toTrivialization.srcTransport xq0 y).symm v) = v
  hT2_src_id : ∀ y : PlaneCoord, y 1 ≤ -1 → |y 1| < 3 / 2 → ∀ v : T.E,
      let xq0 : S_q.Uq := ⟨(neckDeformStage P L hL_nd 0).includeData, (G.hV_iso _ (hUq_def 0)).choose⟩
      let xt2 : S_q.Uq := ⟨(tail2Stage m₁ Q₂ (L / 2 - 4)
        (max_le ((le_max_right _ _).trans ((le_max_left _ _).trans hL_tail))
          (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)]))).includeData,
        (G.hV_iso _ hUq_t2).choose⟩
      S_q.g.toTrivialization.srcTransport xt2 (y + L • planeDir 1)
        ((S_q.g.toTrivialization.srcTransport xq0 y).symm v) = v
  hT1_tgt_id : ∀ y : PlaneCoord, 1 ≤ y 1 → |y 1| < 3 / 2 → ∀ v : T.E,
      let xq0 : S_q.Uq := ⟨(neckDeformStage P L hL_nd 0).includeData, (G.hV_iso _ (hUq_def 0)).choose⟩
      let xt1 : S_q.Uq := ⟨(tail1Stage Q₁ (L / 2 - 4)
        (max_le ((le_max_left _ _).trans ((le_max_left _ _).trans hL_tail))
          (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)]))).includeData,
        (G.hV_iso _ hUq_t1).choose⟩
      S_q.g.toTrivialization.tgtTransport xt1 (y + (-L) • planeDir 1)
        ((S_q.g.toTrivialization.tgtTransport xq0 y).symm v) = v
  hT2_tgt_id : ∀ y : PlaneCoord, y 1 ≤ -1 → |y 1| < 3 / 2 → ∀ v : T.E,
      let xq0 : S_q.Uq := ⟨(neckDeformStage P L hL_nd 0).includeData, (G.hV_iso _ (hUq_def 0)).choose⟩
      let xt2 : S_q.Uq := ⟨(tail2Stage m₁ Q₂ (L / 2 - 4)
        (max_le ((le_max_right _ _).trans ((le_max_left _ _).trans hL_tail))
          (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)]))).includeData,
        (G.hV_iso _ hUq_t2).choose⟩
      S_q.g.toTrivialization.tgtTransport xt2 (y + L • planeDir 1)
        ((S_q.g.toTrivialization.tgtTransport xq0 y).symm v) = v

theorem mk_gluedCollarProps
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
    GluedCollarProps m₁ m₂ hm A₁ A₂ S_q G P Q₁ Q₂ L hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf := by
  have hR_half_1 : max Q₁.N 1 ≤ L / 2 - 4 :=
    max_le ((le_max_left _ _).trans ((le_max_left _ _).trans hL_tail))
      (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)])
  have hR_half_2 : max Q₂.N 1 ≤ L / 2 - 4 :=
    max_le ((le_max_right _ _).trans ((le_max_left _ _).trans hL_tail))
      (by linarith only [hL_tail, G.hM_all_ge, le_max_right (max Q₁.N Q₂.N) (G.M_all + 8)])
  have hM_half : G.M_all + 8 ≤ L / 2 - 4 := (le_max_right _ _).trans hL_tail
  have hL_20 : 20 ≤ L := by linarith [hM_half, G.hM_all_ge]
  let d₁ := qf.F₀.d₁
  let xq0 : S_q.Uq := ⟨(neckDeformStage P L hL_nd 0).includeData, (G.hV_iso _ (hUq_def 0)).choose⟩
  let xt1 : S_q.Uq := ⟨(tail1Stage Q₁ (L / 2 - 4) hR_half_1).includeData, (G.hV_iso _ hUq_t1).choose⟩
  let xt2 : S_q.Uq := ⟨(tail2Stage m₁ Q₂ (L / 2 - 4) hR_half_2).includeData, (G.hV_iso _ hUq_t2).choose⟩
  have hpre := qf.F₀.preglue₁
  have hu_d1_m1_le : ∀ y : PlaneCoord, 1 ≤ y 1 →
      m₁.stage.map.outward true (y + (-L) • planeDir 1) = d₁.glued.stage.map.outward true y := fun y hy => by
    change m₁.stage.map.u (((y + (-L) • planeDir 1) 0 : FloerTime), (y + (-L) • planeDir 1) 1) =
      d₁.glued.stage.map.u ((y 0 : FloerTime), y 1)
    have h0 : (y + (-L) • planeDir 1) 0 = y 0 := by simp [planeDir]
    have h1 : (y + (-L) • planeDir 1) 1 = y 1 - L := by simp [planeDir]; ring
    rw [h0, h1]
    exact (hpre.2.2.2.2.2.1 (y 0 : FloerTime) (y 1) hy).symm
  have hu_d1_m2_le : ∀ y : PlaneCoord, y 1 ≤ -1 →
      m₂.stage.map.outward true (y + L • planeDir 1) = d₁.glued.stage.map.outward true y := fun y hy => by
    change m₂.stage.map.u (((y + L • planeDir 1) 0 : FloerTime), (y + L • planeDir 1) 1) =
      d₁.glued.stage.map.u ((y 0 : FloerTime), y 1)
    have h0 : (y + L • planeDir 1) 0 = y 0 := by simp [planeDir]
    have h1 : (y + L • planeDir 1) 1 = y 1 + L := by simp [planeDir]
    rw [h0, h1]
    exact (hpre.2.2.2.2.2.2.1 (y 0 : FloerTime) (y 1) hy).symm
  have hJ_d1_m1 : ∀ s : ℝ, 1 < s → m₁.stage.path.J (s - L) = d₁.glued.stage.path.J s := fun s hs =>
    (hpre.2.2.2.1 s (by linarith)).2.symm
  have hJ_d1_m2 : ∀ s : ℝ, s < -1 → m₂.stage.path.J (s + L) = d₁.glued.stage.path.J s := fun s hs =>
    (hpre.2.2.2.2.1 s (by linarith)).2.symm
  have hu_xq0 : ∀ y : PlaneCoord, |y 1| < 3 / 2 →
      (neckDeformStage P L hL_nd 0).map.outward true y = d₁.glued.stage.map.outward true y := fun y hy => by
    change (neckDeformStage P L hL_nd 0).map.u ((y 0 : FloerTime), y 1) = d₁.glued.stage.map.u ((y 0 : FloerTime), y 1)
    rw [neckDeformStage_eq_deformMap_on_neck P L hL_nd 0 (y 0 : FloerTime) hy.le, qf.d₁_map]; rfl
  have hJ_xq0 : ∀ s : ℝ, |s| < 3 / 2 →
      (neckDeformStage P L hL_nd 0).path.J s = d₁.glued.stage.path.J s := fun s hs => by
    have h1 : (neckDeformStage P L hL_nd 0).path.J s = m₁.stage.path.minus := rfl
    rw [h1]
    by_cases hs0 : 0 ≤ s
    · rw [(hpre.2.2.2.1 s hs0).2]
      exact (m₁.stage.left (s - L) (by linarith [(abs_lt.1 hs).2, le_max_left (m₁.R : ℝ) (m₂.R : ℝ)])).2.symm
    · rw [(hpre.2.2.2.2.1 s (le_of_not_ge hs0)).2, hm]
      exact (m₂.stage.right (s + L) (by linarith [(abs_lt.1 hs).1, le_max_right (m₁.R : ℝ) (m₂.R : ℝ)])).2.symm
  have hu_xt1 : ∀ z : PlaneCoord, z 1 < -(L / 2 - 2) →
      (tail1Stage Q₁ (L / 2 - 4) hR_half_1).map.outward true z = m₁.stage.map.outward true z := fun z hz =>
    tail1MapFun_eq_m₁ Q₁ ((le_max_left _ _).trans hR_half_1) (z 0 : FloerTime) (by rw [if_pos rfl]; linarith)
  have hu_xt2 : ∀ z : PlaneCoord, L / 2 - 2 < z 1 →
      (tail2Stage m₁ Q₂ (L / 2 - 4) hR_half_2).map.outward true z = m₂.stage.map.outward true z := fun z hz =>
    tail2MapFun_eq_m₂ Q₂ ((le_max_left _ _).trans hR_half_2) (z 0 : FloerTime) (by rw [if_pos rfl]; linarith)
  have hJ_xt1 : ∀ s : ℝ, s < -(L / 2 - 2) →
      (tail1Stage Q₁ (L / 2 - 4) hR_half_1).path.J s = m₁.stage.path.J s := fun s hs => by
    have h1 : (tail1Stage Q₁ (L / 2 - 4) hR_half_1).path.J s = m₁.stage.path.minus := rfl
    rw [h1]
    exact (m₁.stage.left s (by linarith [le_max_left (m₁.R : ℝ) (m₂.R : ℝ)])).2.symm
  have hJ_xt2 : ∀ s : ℝ, L / 2 - 2 < s →
      (tail2Stage m₁ Q₂ (L / 2 - 4) hR_half_2).path.J s = m₂.stage.path.J s := fun s hs => by
    have h1 : (tail2Stage m₁ Q₂ (L / 2 - 4) hR_half_2).path.J s = m₁.stage.path.minus := rfl
    rw [h1, hm]
    exact (m₂.stage.right s (by linarith [le_max_right (m₁.R : ℝ) (m₂.R : ℝ)])).2.symm
  refine ⟨hL_20, fun y hy => hu_d1_m1_le y hy.le, fun y hy => hu_d1_m2_le y hy.le,
    hJ_d1_m1, hJ_d1_m2, hu_xq0, hJ_xq0, hu_xt1, hu_xt2, hJ_xt1, hJ_xt2, ?_, ?_, ?_, ?_⟩
  · intro y hy1 hy3 v
    have hpt : (tail1Stage Q₁ (L / 2 - 4) hR_half_1).map.outward true (y + (-L) • planeDir 1) =
        (neckDeformStage P L hL_nd 0).map.outward true y := by
      have h1 : (y + (-L) • planeDir 1) 1 < -(L / 2 - 2) := by
        have : (y + (-L) • planeDir 1) 1 = y 1 - L := by simp [planeDir]; ring
        rw [this]; linarith [(abs_lt.1 hy3).2, G.hM_all_ge, hM_half]
      rw [hu_xt1 _ h1, hu_d1_m1_le y hy1, ← hu_xq0 y hy3]
    have h0 : (y + (-L) • planeDir 1) 0 = y 0 := by simp [planeDir]
    have hloop : S_q.sq.map.outward true (y + (-L) • planeDir 1) = S_q.sq.map.outward true y := by
      change S_q.sq.map.u _ = S_q.sq.map.u _; rw [S_q.sq_eq]
      change q.loop ((y + (-L) • planeDir 1) 0 : FloerTime) = q.loop (y 0 : FloerTime); rw [h0]
    have heq_tr : ∀ u : T.E, S_q.g.toTrivialization.srcTransport xt1 (y + (-L) • planeDir 1) u =
        S_q.g.toTrivialization.srcTransport xq0 y u := fun u => by
      have e1 := S_q.g.srcTransport_eq xt1 (y + (-L) • planeDir 1) u
      have e2 := S_q.g.srcTransport_eq xq0 y u
      change S_q.g.toTrivialization.srcTransport xt1 (y + (-L) • planeDir 1) u =
        S_q.g.transport.map (S_q.sq.map.outward true (y + (-L) • planeDir 1))
          ((tail1Stage Q₁ (L / 2 - 4) hR_half_1).map.outward true (y + (-L) • planeDir 1)) u at e1
      change S_q.g.toTrivialization.srcTransport xq0 y u =
        S_q.g.transport.map (S_q.sq.map.outward true y)
          ((neckDeformStage P L hL_nd 0).map.outward true y) u at e2
      exact e1.trans ((by rw [hloop, hpt] :
        S_q.g.transport.map (S_q.sq.map.outward true (y + (-L) • planeDir 1))
          ((tail1Stage Q₁ (L / 2 - 4) hR_half_1).map.outward true (y + (-L) • planeDir 1)) u =
        S_q.g.transport.map (S_q.sq.map.outward true y)
          ((neckDeformStage P L hL_nd 0).map.outward true y) u).trans e2.symm)
    exact (heq_tr _).trans ((S_q.g.toTrivialization.srcTransport xq0 y).apply_symm_apply v)
  · intro y hy1 hy3 v
    have hpt : (tail2Stage m₁ Q₂ (L / 2 - 4) hR_half_2).map.outward true (y + L • planeDir 1) =
        (neckDeformStage P L hL_nd 0).map.outward true y := by
      have h1 : L / 2 - 2 < (y + L • planeDir 1) 1 := by
        have : (y + L • planeDir 1) 1 = y 1 + L := by simp [planeDir]
        rw [this]; linarith [(abs_lt.1 hy3).1, G.hM_all_ge, hM_half]
      rw [hu_xt2 _ h1, hu_d1_m2_le y hy1, ← hu_xq0 y hy3]
    have h0 : (y + L • planeDir 1) 0 = y 0 := by simp [planeDir]
    have hloop : S_q.sq.map.outward true (y + L • planeDir 1) = S_q.sq.map.outward true y := by
      change S_q.sq.map.u _ = S_q.sq.map.u _; rw [S_q.sq_eq]
      change q.loop ((y + L • planeDir 1) 0 : FloerTime) = q.loop (y 0 : FloerTime); rw [h0]
    have heq_tr : ∀ u : T.E, S_q.g.toTrivialization.srcTransport xt2 (y + L • planeDir 1) u =
        S_q.g.toTrivialization.srcTransport xq0 y u := fun u => by
      have e1 := S_q.g.srcTransport_eq xt2 (y + L • planeDir 1) u
      have e2 := S_q.g.srcTransport_eq xq0 y u
      change S_q.g.toTrivialization.srcTransport xt2 (y + L • planeDir 1) u =
        S_q.g.transport.map (S_q.sq.map.outward true (y + L • planeDir 1))
          ((tail2Stage m₁ Q₂ (L / 2 - 4) hR_half_2).map.outward true (y + L • planeDir 1)) u at e1
      change S_q.g.toTrivialization.srcTransport xq0 y u =
        S_q.g.transport.map (S_q.sq.map.outward true y)
          ((neckDeformStage P L hL_nd 0).map.outward true y) u at e2
      exact e1.trans ((by rw [hloop, hpt] :
        S_q.g.transport.map (S_q.sq.map.outward true (y + L • planeDir 1))
          ((tail2Stage m₁ Q₂ (L / 2 - 4) hR_half_2).map.outward true (y + L • planeDir 1)) u =
        S_q.g.transport.map (S_q.sq.map.outward true y)
          ((neckDeformStage P L hL_nd 0).map.outward true y) u).trans e2.symm)
    exact (heq_tr _).trans ((S_q.g.toTrivialization.srcTransport xq0 y).apply_symm_apply v)
  · intro y hy1 hy3 v
    have hpt : (tail1Stage Q₁ (L / 2 - 4) hR_half_1).map.outward true (y + (-L) • planeDir 1) =
        (neckDeformStage P L hL_nd 0).map.outward true y := by
      have h1 : (y + (-L) • planeDir 1) 1 < -(L / 2 - 2) := by
        have : (y + (-L) • planeDir 1) 1 = y 1 - L := by simp [planeDir]; ring
        rw [this]; linarith [(abs_lt.1 hy3).2, G.hM_all_ge, hM_half]
      rw [hu_xt1 _ h1, hu_d1_m1_le y hy1, ← hu_xq0 y hy3]
    have h0 : (y + (-L) • planeDir 1) 0 = y 0 := by simp [planeDir]
    have hloop : S_q.sq.map.outward true (y + (-L) • planeDir 1) = S_q.sq.map.outward true y := by
      change S_q.sq.map.u _ = S_q.sq.map.u _; rw [S_q.sq_eq]
      change q.loop ((y + (-L) • planeDir 1) 0 : FloerTime) = q.loop (y 0 : FloerTime); rw [h0]
    have heq_tr : ∀ u : T.E, S_q.g.toTrivialization.tgtTransport xt1 (y + (-L) • planeDir 1) u =
        S_q.g.toTrivialization.tgtTransport xq0 y u := fun u => by
      have e1 := S_q.g.tgtTransport_eq xt1 (y + (-L) • planeDir 1) u
      have e2 := S_q.g.tgtTransport_eq xq0 y u
      change S_q.g.toTrivialization.tgtTransport xt1 (y + (-L) • planeDir 1) u =
        S_q.g.transport.complexMap (S_q.sq.path.J ((y + (-L) • planeDir 1) 1))
          ((tail1Stage Q₁ (L / 2 - 4) hR_half_1).path.J ((y + (-L) • planeDir 1) 1))
          (S_q.sq.map.outward true (y + (-L) • planeDir 1))
          ((tail1Stage Q₁ (L / 2 - 4) hR_half_1).map.outward true (y + (-L) • planeDir 1)) u at e1
      change S_q.g.toTrivialization.tgtTransport xq0 y u =
        S_q.g.transport.complexMap (S_q.sq.path.J (y 1))
          ((neckDeformStage P L hL_nd 0).path.J (y 1))
          (S_q.sq.map.outward true y)
          ((neckDeformStage P L hL_nd 0).map.outward true y) u at e2
      have hJsq : S_q.sq.path.J ((y + (-L) • planeDir 1) 1) = S_q.sq.path.J (y 1) := by rw [S_q.sq_eq]; rfl
      have hJeq : (tail1Stage Q₁ (L / 2 - 4) hR_half_1).path.J ((y + (-L) • planeDir 1) 1) =
          (neckDeformStage P L hL_nd 0).path.J (y 1) := rfl
      exact e1.trans ((by rw [hJsq, hJeq, hloop, hpt] :
        S_q.g.transport.complexMap (S_q.sq.path.J ((y + (-L) • planeDir 1) 1))
          ((tail1Stage Q₁ (L / 2 - 4) hR_half_1).path.J ((y + (-L) • planeDir 1) 1))
          (S_q.sq.map.outward true (y + (-L) • planeDir 1))
          ((tail1Stage Q₁ (L / 2 - 4) hR_half_1).map.outward true (y + (-L) • planeDir 1)) u =
        S_q.g.transport.complexMap (S_q.sq.path.J (y 1))
          ((neckDeformStage P L hL_nd 0).path.J (y 1))
          (S_q.sq.map.outward true y)
          ((neckDeformStage P L hL_nd 0).map.outward true y) u).trans e2.symm)
    exact (heq_tr _).trans ((S_q.g.toTrivialization.tgtTransport xq0 y).apply_symm_apply v)
  · intro y hy1 hy3 v
    have hpt : (tail2Stage m₁ Q₂ (L / 2 - 4) hR_half_2).map.outward true (y + L • planeDir 1) =
        (neckDeformStage P L hL_nd 0).map.outward true y := by
      have h1 : L / 2 - 2 < (y + L • planeDir 1) 1 := by
        have : (y + L • planeDir 1) 1 = y 1 + L := by simp [planeDir]
        rw [this]; linarith [(abs_lt.1 hy3).1, G.hM_all_ge, hM_half]
      rw [hu_xt2 _ h1, hu_d1_m2_le y hy1, ← hu_xq0 y hy3]
    have h0 : (y + L • planeDir 1) 0 = y 0 := by simp [planeDir]
    have hloop : S_q.sq.map.outward true (y + L • planeDir 1) = S_q.sq.map.outward true y := by
      change S_q.sq.map.u _ = S_q.sq.map.u _; rw [S_q.sq_eq]
      change q.loop ((y + L • planeDir 1) 0 : FloerTime) = q.loop (y 0 : FloerTime); rw [h0]
    have heq_tr : ∀ u : T.E, S_q.g.toTrivialization.tgtTransport xt2 (y + L • planeDir 1) u =
        S_q.g.toTrivialization.tgtTransport xq0 y u := fun u => by
      have e1 := S_q.g.tgtTransport_eq xt2 (y + L • planeDir 1) u
      have e2 := S_q.g.tgtTransport_eq xq0 y u
      change S_q.g.toTrivialization.tgtTransport xt2 (y + L • planeDir 1) u =
        S_q.g.transport.complexMap (S_q.sq.path.J ((y + L • planeDir 1) 1))
          ((tail2Stage m₁ Q₂ (L / 2 - 4) hR_half_2).path.J ((y + L • planeDir 1) 1))
          (S_q.sq.map.outward true (y + L • planeDir 1))
          ((tail2Stage m₁ Q₂ (L / 2 - 4) hR_half_2).map.outward true (y + L • planeDir 1)) u at e1
      change S_q.g.toTrivialization.tgtTransport xq0 y u =
        S_q.g.transport.complexMap (S_q.sq.path.J (y 1))
          ((neckDeformStage P L hL_nd 0).path.J (y 1))
          (S_q.sq.map.outward true y)
          ((neckDeformStage P L hL_nd 0).map.outward true y) u at e2
      have hJsq : S_q.sq.path.J ((y + L • planeDir 1) 1) = S_q.sq.path.J (y 1) := by rw [S_q.sq_eq]; rfl
      have hJeq : (tail2Stage m₁ Q₂ (L / 2 - 4) hR_half_2).path.J ((y + L • planeDir 1) 1) =
          (neckDeformStage P L hL_nd 0).path.J (y 1) := rfl
      exact e1.trans ((by rw [hJsq, hJeq, hloop, hpt] :
        S_q.g.transport.complexMap (S_q.sq.path.J ((y + L • planeDir 1) 1))
          ((tail2Stage m₁ Q₂ (L / 2 - 4) hR_half_2).path.J ((y + L • planeDir 1) 1))
          (S_q.sq.map.outward true (y + L • planeDir 1))
          ((tail2Stage m₁ Q₂ (L / 2 - 4) hR_half_2).map.outward true (y + L • planeDir 1)) u =
        S_q.g.transport.complexMap (S_q.sq.path.J (y 1))
          ((neckDeformStage P L hL_nd 0).path.J (y 1))
          (S_q.sq.map.outward true y)
          ((neckDeformStage P L hL_nd 0).map.outward true y) u).trans e2.symm)
    exact (heq_tr _).trans ((S_q.g.toTrivialization.tgtTransport xq0 y).apply_symm_apply v)


end GluedSplitWSection

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal

end
