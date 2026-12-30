import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal.EndpointL2
/-! # Extension bound for forms on the collar

Adapted from ChoiceIndep.Tube.Ctrl.Anal.GluedSplit.embedY_le_of_splitY.
We use the bound for the actual chosen GluedSplitData and arbitrary
short-stage forms, independently of the original tube deformation.
-/
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Ctrl.Anal
open Filter Topology Set MeasureTheory Metric
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Tube.Geom
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open scoped Manifold ContDiff ENNReal
variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}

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

private theorem embedY_le_of_splitY
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {hm : m₁.stage.path.matches m₂.stage.path} {A₁ A₂ : FloerTube q} {S_q : ConstOrbitSetup m₁ A₁}
    {G : FixedGluingConstants m₁ m₂ A₁ S_q} {P : TubeDeformThreshold m₁ m₂ A₁ A₂}
    {Q₁ : EndTailThreshold m₁ A₁} {Q₂ : PosEndTailThreshold m₂ A₁}
    {L : ℝ} {hL_nd : neckDeformMinL P ≤ L} {hL_R : (max m₁.R m₂.R : ℝ) ≤ L / 2 - 4}
    {hL_tail : max (max Q₁.N Q₂.N) (G.M_all + 8) ≤ L / 2 - 4}
    {hUq_def hUq_t1 hUq_t2 qf}
    (hc : GluedCollarProps m₁ m₂ hm A₁ A₂ S_q G P Q₁ Q₂ L hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf)
    (DY : GluedSplitData m₁ m₂ hm A₁ A₂ S_q G P Q₁ Q₂ L hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf)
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

theorem exists_embed_bound
    (m₁ : FloerModelledDatum T p q k δ) (m₂ : FloerModelledDatum T q r k δ)
    (hm : m₁.stage.path.matches m₂.stage.path)
    (A₁ A₂ : FloerTube q) (S_q : ConstOrbitSetup m₁ A₁)
    (G : FixedGluingConstants m₁ m₂ A₁ S_q)
    (P : TubeDeformThreshold m₁ m₂ A₁ A₂)
    (Q₁ : EndTailThreshold m₁ A₁) (Q₂ : PosEndTailThreshold m₂ A₁) :
    ∃ M > 0, ∀ (L : ℝ) (hL_nd : neckDeformMinL P ≤ L)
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
        (D : GluedSplitData m₁ m₂ hm A₁ A₂ S_q G P Q₁ Q₂ L hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf)
        (z : S_q.g.Y),
      ‖D.splitY (qf.F₀.transport.exit.symm (qf.embedY z))‖ ≤ M * Real.exp (δ * L) * ‖z‖ := by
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
  let M_cut := max 1 (max M2 M3)
  have hMcut_pos : 0 < M_cut := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM2_le : M2 ≤ M_cut := le_trans (le_max_left _ _) (le_max_right _ _)
  have hM3_le : M3 ≤ M_cut := le_trans (le_max_right _ _) (le_max_right _ _)
  let K := G.C_eq * G.C_iso * G.C_a₀ * axisMultConst (k - 1) M_cut
  refine ⟨max 1 K,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro L hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf D z
  have hc := mk_gluedCollarProps m₁ m₂ hm A₁ A₂ S_q G P Q₁ Q₂ L hL_nd hL_R hL_tail hUq_def hUq_t1 hUq_t2 qf
  have h := embedY_le_of_splitY hc D hMcut_pos (fun j hj s => (hM2 j hj s).trans hM2_le)
    (fun j hj s => (hM3 j hj s).trans hM3_le) z
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le) (norm_nonneg _))
end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform
end
