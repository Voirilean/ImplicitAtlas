import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.Assemble
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvGlue
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvTubeDecay
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvContractDiff
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvContractS1
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvContractS2

/-!
# Contraction Step & Neumann Assembly Helpers (`StabHom.RightInvContractStep`)

Factored helpers for `StabHom.RightInvContractMain`:
1. `tailNorm_g_bounds` and `combine_err_bounds`.
2. `contraction_estimate`: combines `s1_err_bound` and `s2_err_bound`.
3. `exists_cover_and_decay`: packages the axial cover, `TubeOpOnBall`, and half-neck decay.
4. `neumann_from_contraction`: applies `exists_neumann_rightInv` to `stabilizedOp d.glued.op L₃`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvContract

open Filter Topology Set MeasureTheory Metric
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
  (component componentSpace targetSpace targetSpace_sub mem_targetCarrier_iff
   sourceSpace sourceSpace_sub four_le_pred_order)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
  (contDiff_floerCut floerCut_zero_of_le_one floerCut_one_of_two_le)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtTail
  (Ex Dlog)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.NeckNorm
  (neckFormNorm)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.Assemble
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvBase
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvSplit
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvTarget
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvTube
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvTargetOps
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvTargetBound
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvGlueSec
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvGlue
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvTubeDecay
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvBallCover
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvDefect
open scoped Manifold ContDiff ENNReal

set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 40000

private lemma tailNorm_g_bounds {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {A : FloerTube q} {C₁ : FloerCompactStabilization m₁} {C₂ : FloerCompactStabilization m₂}
    {L : ℝ} {d : FloerGluingDiagram m₁ m₂}
    {L₃ : Aux (C₁.n + C₂.n) →ₗ[ℝ] d.glued.Y}
    {Q_L : d.glued.Y →L[ℝ] Aux (C₁.n + C₂.n) × d.glued.W}
    {ts : TargetSplitData d A L}
    {R₁ : m₁.Y →L[ℝ] Aux C₁.n × m₁.W} {R₂ : m₂.Y →L[ℝ] Aux C₂.n × m₂.W}
    {C_m1 : FloerConnectionData m₁.stage.includeData.1.raw}
    {C_m2 : FloerConnectionData m₂.stage.includeData.1.raw}
    {C_gl : FloerConnectionData d.glued.stage.includeData.1.raw}
    {y : d.glued.Y} (dd : DefectDecomp d A L L₃ Q_L ts R₁ R₂ C_m1 C_m2 C_gl y)
    (c₁ : FloerNormChoice m₁.stage.includeData.1.raw) (hc₁_tube : c₁.tube false = A)
    (c₂ : FloerNormChoice m₂.stage.includeData.1.raw) (hc₂_tube : c₂.tube true = A)
    {K_s1 K_s2 K_src : ℝ} (hKs1_pos : 0 < K_s1) (hKs2_pos : 0 < K_s2)
    (hs1_eq : ∀ (x : m₁.W) (ξ : FloerAlong m₁.stage.includeData.1.raw),
      m₁.src.rel x ξ → c₁.alongNorm k δ ξ ≤ K_s1 * ‖x‖)
    (hs2_eq : ∀ (x : m₂.W) (ξ : FloerAlong m₂.stage.includeData.1.raw),
      m₂.src.rel x ξ → c₂.alongNorm k δ ξ ≤ K_s2 * ‖x‖)
    (hKsrc1 : K_s1 * (‖R₁‖ + 1) ≤ K_src) (hKsrc2 : K_s2 * (‖R₂‖ + 1) ≤ K_src) :
    IsFloerTail k δ c₁.cut (m₁.stage.includeData.1.raw.tubeExpr false A dd.ξ₁) ∧
    IsFloerTail k δ c₂.cut (m₂.stage.includeData.1.raw.tubeExpr true A dd.ξ₂) ∧
    floerTailNorm k δ c₁.cut (m₁.stage.includeData.1.raw.tubeExpr false A dd.ξ₁) ≤ K_src * ‖ts.S₁ y‖ ∧
    floerTailNorm k δ c₂.cut (m₂.stage.includeData.1.raw.tubeExpr true A dd.ξ₂) ≤ K_src * ‖ts.S₂ y‖ := by
  have hg₁_mem := m₁.src.isRealization.rep_mem _ dd.ξ₁ dd.rel_ξ₁
  have hg₁_c1 : dd.ξ₁ ∈ (sourceSpace c₁).sub := by
    change dd.ξ₁ ∈ (sourceSpace m₁.src.choice).sub at hg₁_mem
    rwa [sourceSpace_sub (x := m₁.stage.includeData.1) m₁.src.choice c₁] at hg₁_mem
  have hg₁_tail : IsFloerTail k δ c₁.cut (m₁.stage.includeData.1.raw.tubeExpr false A dd.ξ₁) := by
    have h := hg₁_c1.2.2 false; rwa [hc₁_tube] at h
  have hg₂_mem := m₂.src.isRealization.rep_mem _ dd.ξ₂ dd.rel_ξ₂
  have hg₂_c2 : dd.ξ₂ ∈ (sourceSpace c₂).sub := by
    change dd.ξ₂ ∈ (sourceSpace m₂.src.choice).sub at hg₂_mem
    rwa [sourceSpace_sub (x := m₂.stage.includeData.1) m₂.src.choice c₂] at hg₂_mem
  have hg₂_tail : IsFloerTail k δ c₂.cut (m₂.stage.includeData.1.raw.tubeExpr true A dd.ξ₂) := by
    have h := hg₂_c2.2.2 true; rwa [hc₂_tube] at h
  have hnorm_g₁ : floerTailNorm k δ c₁.cut (m₁.stage.includeData.1.raw.tubeExpr false A dd.ξ₁) ≤
      K_src * ‖ts.S₁ y‖ := by
    have h1 : floerTailNorm k δ c₁.cut (m₁.stage.includeData.1.raw.tubeExpr false A dd.ξ₁) ≤
        c₁.alongNorm k δ dd.ξ₁ := by
      unfold FloerNormChoice.alongNorm
      have hp_nn : 0 ≤ ∑ j : Fin c₁.m,
          chartSobolevNormVec (c₁.patch j).region k 2 ((c₁.patch j).expr dd.ξ₁) :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
      have ht_nn : 0 ≤ floerTailNorm k δ c₁.cut
          (m₁.stage.includeData.1.raw.tubeExpr true (c₁.tube true) dd.ξ₁) := ENNReal.toReal_nonneg
      have hf_eq : floerTailNorm k δ c₁.cut
          (m₁.stage.includeData.1.raw.tubeExpr false (c₁.tube false) dd.ξ₁) =
          floerTailNorm k δ c₁.cut (m₁.stage.includeData.1.raw.tubeExpr false A dd.ξ₁) :=
        congrArg (fun B => floerTailNorm k δ c₁.cut
          (m₁.stage.includeData.1.raw.tubeExpr false B dd.ξ₁)) hc₁_tube
      rw [Fintype.sum_bool, hf_eq]; linarith
    have h2 := hs1_eq _ dd.ξ₁ dd.rel_ξ₁
    have h3 : ‖(R₁ (ts.S₁ y)).2‖ ≤ ‖R₁ (ts.S₁ y)‖ := le_max_right _ _
    have h4 : ‖R₁ (ts.S₁ y)‖ ≤ ‖R₁‖ * ‖ts.S₁ y‖ := R₁.le_opNorm _
    nlinarith [norm_nonneg (ts.S₁ y), norm_nonneg R₁]
  have hnorm_g₂ : floerTailNorm k δ c₂.cut (m₂.stage.includeData.1.raw.tubeExpr true A dd.ξ₂) ≤
      K_src * ‖ts.S₂ y‖ := by
    have h1 : floerTailNorm k δ c₂.cut (m₂.stage.includeData.1.raw.tubeExpr true A dd.ξ₂) ≤
        c₂.alongNorm k δ dd.ξ₂ := by
      unfold FloerNormChoice.alongNorm
      have hp_nn : 0 ≤ ∑ j : Fin c₂.m,
          chartSobolevNormVec (c₂.patch j).region k 2 ((c₂.patch j).expr dd.ξ₂) :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
      have hf_nn : 0 ≤ floerTailNorm k δ c₂.cut
          (m₂.stage.includeData.1.raw.tubeExpr false (c₂.tube false) dd.ξ₂) := ENNReal.toReal_nonneg
      have ht_eq : floerTailNorm k δ c₂.cut
          (m₂.stage.includeData.1.raw.tubeExpr true (c₂.tube true) dd.ξ₂) =
          floerTailNorm k δ c₂.cut (m₂.stage.includeData.1.raw.tubeExpr true A dd.ξ₂) :=
        congrArg (fun B => floerTailNorm k δ c₂.cut
          (m₂.stage.includeData.1.raw.tubeExpr true B dd.ξ₂)) hc₂_tube
      rw [Fintype.sum_bool, ht_eq]; linarith
    have h2 := hs2_eq _ dd.ξ₂ dd.rel_ξ₂
    have h3 : ‖(R₂ (ts.S₂ y)).2‖ ≤ ‖R₂ (ts.S₂ y)‖ := le_max_right _ _
    have h4 : ‖R₂ (ts.S₂ y)‖ ≤ ‖R₂‖ * ‖ts.S₂ y‖ := R₂.le_opNorm _
    nlinarith [norm_nonneg (ts.S₂ y), norm_nonneg R₂]
  exact ⟨hg₁_tail, hg₂_tail, hnorm_g₁, hnorm_g₂⟩

private lemma combine_err_bounds {s1 s2 g1 g2 y1 y2 Kt1 Kt2 Cuniv Ksrc Mcon eps ex : ℝ}
    (hKt1 : 0 < Kt1) (hKt2 : 0 < Kt2) (hCuniv : 0 ≤ Cuniv)
    (hg1_nn : 0 ≤ g1) (hg2_nn : 0 ≤ g2) (hy1_nn : 0 ≤ y1) (hy2_nn : 0 ≤ y2)
    (heps : 0 < eps) (hex : 0 ≤ ex)
    (hg1 : g1 ≤ Ksrc * y1) (hg2 : g2 ≤ Ksrc * y2)
    (hS1 : s1 ≤ Kt1 * Cuniv * (eps * g1 + (eps + ex) * g2))
    (hS2 : s2 ≤ Kt2 * Cuniv * (eps * g2 + (eps + ex) * g1))
    (hcoeff : (Kt1 + Kt2) * Cuniv * Ksrc ≤ Mcon)
    (hMcon_eps : Mcon * eps = 1 / 4)
    (hMcon_ex : Mcon * ex ≤ 1 / 4) :
    s1 + s2 ≤ (1 / 2 : ℝ) * (y1 + y2) := by
  have h1 : eps * g1 + (eps + ex) * g2 ≤ (eps + ex) * (Ksrc * (y1 + y2)) := by nlinarith
  have h2 : eps * g2 + (eps + ex) * g1 ≤ (eps + ex) * (Ksrc * (y1 + y2)) := by nlinarith
  have h1' := mul_le_mul_of_nonneg_left h1 (mul_nonneg hKt1.le hCuniv)
  have h2' := mul_le_mul_of_nonneg_left h2 (mul_nonneg hKt2.le hCuniv)
  have hnorm_nn : 0 ≤ (eps + ex) * (y1 + y2) := mul_nonneg (by linarith) (by linarith)
  calc
    s1 + s2 ≤ ((Kt1 + Kt2) * Cuniv * Ksrc) * ((eps + ex) * (y1 + y2)) := by linarith
    _ ≤ Mcon * ((eps + ex) * (y1 + y2)) := mul_le_mul_of_nonneg_right hcoeff hnorm_nn
    _ = (Mcon * eps + Mcon * ex) * (y1 + y2) := by ring
    _ ≤ (1 / 2 : ℝ) * (y1 + y2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)

theorem contraction_estimate {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {A : FloerTube q} {C₁ : FloerCompactStabilization m₁} {C₂ : FloerCompactStabilization m₂}
    {L ρ R_stab : ℝ} {d : FloerGluingDiagram m₁ m₂} (hd : d.IsPregluing A L)
    (hδ : 0 < δ) (hL10 : 10 ≤ L) (hR_stab_nn : 0 ≤ R_stab) (hL_stab : 2 * R_stab + 10 ≤ L)
    (htube : HalfNeckTubeProp d A L ρ)
    (htube3 : ∀ z : PlaneCoord, |z 1| ≤ 3 →
      m₁.stage.map.u ((z 0 : FloerTime), z 1 - L) ∈ A.image (z 0 : FloerTime) ∧
      m₂.stage.map.u ((z 0 : FloerTime), z 1 + L) ∈ A.image (z 0 : FloerTime) ∧
      d.glued.stage.map.u ((z 0 : FloerTime), z 1) ∈ A.image (z 0 : FloerTime))
    (hStab₁' : ∀ a : Aux C₁.n, ∃ η : FloerForms m₁.stage.includeData.1.raw,
      m₁.tgt.rel (C₁.L a) η ∧ ∀ z : PlaneCoord, R_stab ≤ |z 1| → η z = 0)
    (hStab₂' : ∀ a : Aux C₂.n, ∃ η : FloerForms m₂.stage.includeData.1.raw,
      m₂.tgt.rel (C₂.L a) η ∧ ∀ z : PlaneCoord, R_stab ≤ |z 1| → η z = 0)
    (L₃ : Aux (C₁.n + C₂.n) →ₗ[ℝ] d.glued.Y)
    (e : (Aux C₁.n × Aux C₂.n) ≃ₗ[ℝ] Aux (C₁.n + C₂.n))
    (hGS : IsGluedStab d C₁ C₂ L₃ e)
    (ts : TargetSplitData d A L)
    (R₁ : m₁.Y →L[ℝ] Aux C₁.n × m₁.W) (hR₁ : ∀ y₁, stabilizedValue m₁.op C₁.L (R₁ y₁) = y₁)
    (R₂ : m₂.Y →L[ℝ] Aux C₂.n × m₂.W) (hR₂ : ∀ y₂, stabilizedValue m₂.op C₂.L (R₂ y₂) = y₂)
    (Q_L : d.glued.Y →L[ℝ] Aux (C₁.n + C₂.n) × d.glued.W)
    (hQ₁ : ∀ y, (Q_L y).1 = e.toLinearMap ((R₁ (ts.S₁ y)).1, (R₂ (ts.S₂ y)).1))
    (hQ₂ : ∀ y ξ₁ ξ₂, m₁.src.rel (R₁ (ts.S₁ y)).2 ξ₁ → m₂.src.rel (R₂ (ts.S₂ y)).2 ξ₂ →
      d.glued.src.rel (Q_L y).2 (glueSecRep d A L ξ₁ ξ₂))
    (C_m1 : FloerConnectionData m₁.stage.includeData.1.raw)
    (C_m2 : FloerConnectionData m₂.stage.includeData.1.raw)
    (C_gl : FloerConnectionData d.glued.stage.includeData.1.raw)
    (c₁ : FloerNormChoice m₁.stage.includeData.1.raw) (hc₁_tube : c₁.tube false = A)
    (c₂ : FloerNormChoice m₂.stage.includeData.1.raw) (hc₂_tube : c₂.tube true = A)
    (K_t1 K_t2 K_s1 K_s2 K_src : ℝ)
    (hKt1_pos : 0 < K_t1) (hKt2_pos : 0 < K_t2) (hKs1_pos : 0 < K_s1) (hKs2_pos : 0 < K_s2)
    (hKt1 : ∀ (y₁ : m₁.Y) (η : FloerForms m₁.stage.includeData.1.raw),
      m₁.tgt.rel y₁ η → ‖y₁‖ ≤ K_t1 * c₁.alongNorm (k - 1) δ (fun z => η z (planeDir 1)))
    (hKt2 : ∀ (y₂ : m₂.Y) (η : FloerForms m₂.stage.includeData.1.raw),
      m₂.tgt.rel y₂ η → ‖y₂‖ ≤ K_t2 * c₂.alongNorm (k - 1) δ (fun z => η z (planeDir 1)))
    (hs1_eq : ∀ (x : m₁.W) (ξ : FloerAlong m₁.stage.includeData.1.raw),
      m₁.src.rel x ξ → c₁.alongNorm k δ ξ ≤ K_s1 * ‖x‖)
    (hs2_eq : ∀ (x : m₂.W) (ξ : FloerAlong m₂.stage.includeData.1.raw),
      m₂.src.rel x ξ → c₂.alongNorm k δ ξ ≤ K_s2 * ‖x‖)
    (hKsrc1 : K_s1 * (‖R₁‖ + 1) ≤ K_src) (hKsrc2 : K_s2 * (‖R₂‖ + 1) ≤ K_src)
    (B₁ B₂ : ℝ)
    (hB₁ : ∀ (j : Fin c₁.m) (z : PlaneCoord), z ∈ (c₁.patch j).region → |z 1| ≤ B₁)
    (hB₂ : ∀ (j : Fin c₂.m) (z : PlaneCoord), z ∈ (c₂.patch j).region → |z 1| ≤ B₂)
    (hL_B1 : 2 * B₁ + 10 ≤ L) (hL_B2 : 2 * B₂ + 10 ≤ L)
    (hL_c1 : 2 * c₁.cut + 10 ≤ L) (hL_c2 : 2 * c₂.cut + 10 ≤ L)
    (s_ref : ℝ) (hs_ref_eq : m₁.stage.path.H s_ref = q.H ∧ m₁.stage.path.J s_ref = m₁.stage.path.minus)
    (M_st M_st2 M_cut M_dcut : ℝ)
    (hMst_nn : 0 ≤ M_st) (hMst : ∀ j ≤ k - 1, ∀ s, |iteratedDeriv j floerStep s| ≤ M_st)
    (hMst2_nn : 0 ≤ M_st2) (hMst2 : ∀ j ≤ k - 1, ∀ s, |iteratedDeriv j (fun t => 1 - floerStep t) s| ≤ M_st2)
    (hMcut_nn : 0 ≤ M_cut) (hMcut : ∀ j ≤ k, ∀ s, |iteratedDeriv j floerCut s| ≤ M_cut)
    (hcd_dcut : ContDiff ℝ ∞ (fun s => (1 / 2 : ℝ) * deriv floerCut s))
    (hMdcut_nn : 0 ≤ M_dcut)
    (hMdcut : ∀ j ≤ k - 1, ∀ s, |iteratedDeriv j (fun t => (1 / 2 : ℝ) * deriv floerCut t) s| ≤ M_dcut)
    (C_m : ℝ) (hCm_pos : 0 < C_m)
    (hCm_def : C_m = (((k - 1 : ℕ) + 1 : ℝ) * (2 : ℝ) ^ (k - 1) * max M_st M_st2) *
      max (((k : ℝ) + 1) * (2 : ℝ) ^ k * M_cut) (((k - 1 : ℕ) + 1 : ℝ) * (2 : ℝ) ^ (k - 1) * M_dcut) + 1)
    (r_fn : ℝ → ℝ) (hr_Icc : ∀ τ ∈ Icc (0 : ℝ) 1, 0 < r_fn τ ∧ r_fn τ ≤ 1 / 4)
    (ac : AxialCoverData r_fn)
    (M_con ε η_min : ℝ) (hε_pos : 0 < ε)
    (η_fn : ℝ → ℝ) (h_op_ε : ∀ τ, TubeOpOnBall m₁ s_ref A τ (r_fn τ) ε (η_fn τ))
    (hη_min_le : ∀ τ ∈ ac.S_τ, η_min ≤ η_fn τ)
    (hdec : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s₀ : ℝ, |s₀| ≤ L / 2 → ∀ r_b : ℝ, 0 < r_b → r_b ≤ 1 / 4 →
      ∃ v₁ v₂ vL : PlaneCoord → Fin A.n → ℝ,
        (∀ z ∈ ball !₂[τ, s₀] (r_b / 2),
          (shiftInput m₁.stage.includeData.1.raw (-L)).liftMap z = Ex A (z 0) (v₁ z) ∧
          (shiftInput m₂.stage.includeData.1.raw L).liftMap z = Ex A (z 0) (v₂ z) ∧
          d.glued.stage.includeData.1.raw.liftMap z = Ex A (z 0) (vL z)) ∧
        ContinuousOn v₁ (ball !₂[τ, s₀] (r_b / 2)) ∧
        ContinuousOn v₂ (ball !₂[τ, s₀] (r_b / 2)) ∧
        ContinuousOn vL (ball !₂[τ, s₀] (r_b / 2)) ∧
        (∀ i, IsChartSobolev (ball !₂[τ, s₀] (r_b / 2)) k 2 (fun z => v₁ z i)) ∧
        (∀ i, IsChartSobolev (ball !₂[τ, s₀] (r_b / 2)) k 2 (fun z => v₂ z i)) ∧
        (∀ i, IsChartSobolev (ball !₂[τ, s₀] (r_b / 2)) k 2 (fun z => vL z i)) ∧
        (∑ i, chartSobolevENorm (ball !₂[τ, s₀] (r_b / 2)) k 2 (fun z => v₁ z i)) ≤ ENNReal.ofReal η_min ∧
        (∑ i, chartSobolevENorm (ball !₂[τ, s₀] (r_b / 2)) k 2 (fun z => v₂ z i)) ≤ ENNReal.ofReal η_min ∧
        (∑ i, chartSobolevENorm (ball !₂[τ, s₀] (r_b / 2)) k 2 (fun z => vL z i)) ≤ ENNReal.ofReal η_min)
    (hcoeff : (K_t1 + K_t2) *
      (C_m * Real.sqrt (3 * (ac.S_τ.card : ℝ) *
        (Real.exp (8 * δ) * (A.n : ℝ) * (ac.K_ov : ℝ) * 3 +
         ((Nat.ceil (2 / ac.h_step) + 2 : ℕ) : ℝ) * Real.exp (16 * δ) * ((A.n : ℝ) ^ 2 * 3)))) *
      K_src ≤ M_con)
    (hMcon_eps : M_con * ε = 1 / 4)
    (hexp_le_quarter : M_con * Real.exp (-(δ * L)) ≤ 1 / 4)
    (y : d.glued.Y) :
    ‖ts.S₁ (stabilizedValue d.glued.op L₃ (Q_L y) - y)‖ +
    ‖ts.S₂ (stabilizedValue d.glued.op L₃ (Q_L y) - y)‖ ≤
      (1 / 2 : ℝ) * (‖ts.S₁ y‖ + ‖ts.S₂ y‖) := by
  obtain ⟨dd⟩ := exists_defectDecomp d A L ρ R_stab hd hR_stab_nn hL_stab htube
    hStab₁' hStab₂' L₃ e hGS ts R₁ hR₁ R₂ hR₂ Q_L hQ₁ hQ₂ C_m1 C_m2 C_gl y
  obtain ⟨hg₁_tail, hg₂_tail, hnorm_g₁, hnorm_g₂⟩ :=
    tailNorm_g_bounds dd c₁ hc₁_tube c₂ hc₂_tube hKs1_pos hKs2_pos hs1_eq hs2_eq hKsrc1 hKsrc2
  have hdiffL_ball : ∀ τ ∈ ac.S_τ, ∀ s₀ : ℝ, |s₀| ≤ L / 2 - 1 →
      (∀ i, IsChartSobolev (ball !₂[τ, s₀] (r_fn τ / 4)) k 2
        (fun z => m₁.stage.includeData.1.raw.tubeExpr false A dd.ξ₁ !₂[z 0, L - z 1] i)) →
      (∑ j : Fin A.n, chartSobolevENorm (ball !₂[τ, s₀] (r_fn τ / 8)) (k - 1) 2 (fun z =>
        (Dlog A (z 0) (d.glued.stage.includeData.1.raw.liftMap z) (dd.η_opL z (planeDir 1)) -
         Dlog A (z 0) ((shiftInput m₁.stage.includeData.1.raw (-L)).liftMap z) (dd.η₁_cut z (planeDir 1))) j)) ≤
      ENNReal.ofReal ε * ENNReal.ofReal (((k : ℝ) + 1) * (2 : ℝ) ^ k * M_cut) *
        ∑ i : Fin A.n, chartSobolevENorm (ball !₂[τ, s₀] (r_fn τ / 4)) k 2
          (fun z => m₁.stage.includeData.1.raw.tubeExpr false A dd.ξ₁ !₂[z 0, L - z 1] i) := by
    intro τ hτ s₀ hs₀ hX_sob
    have hτ_Icc := ac.S_mem τ hτ
    have hr4 := hr_Icc τ hτ_Icc
    obtain ⟨v₁, v₂, vL, hEx, hcv₁, _, hcvL, hsv₁, _, hsvL, hnv₁, _, hnvL⟩ :=
      hdec τ hτ_Icc s₀ (by linarith) (r_fn τ) hr4.1 hr4.2
    exact diffL_ball_bound dd htube hs_ref_eq hMcut_nn hMcut hr4.1 hr4.2 hs₀ (h_op_ε τ)
      (fun z hz => ⟨(hEx z hz).1, (hEx z hz).2.2⟩) hcv₁ hcvL hsv₁ hsvL
      (hnv₁.trans (ENNReal.ofReal_le_ofReal (hη_min_le τ hτ)))
      (hnvL.trans (ENNReal.ofReal_le_ofReal (hη_min_le τ hτ)))
      hX_sob
  have hdiffR_ball : ∀ τ ∈ ac.S_τ, ∀ s₀ : ℝ, |s₀| ≤ L / 2 - 1 →
      (∀ i, IsChartSobolev (ball !₂[τ, s₀] (r_fn τ / 4)) k 2
        (fun z => m₂.stage.includeData.1.raw.tubeExpr true A dd.ξ₂ !₂[z 0, z 1 + L] i)) →
      (∑ j : Fin A.n, chartSobolevENorm (ball !₂[τ, s₀] (r_fn τ / 8)) (k - 1) 2 (fun z =>
        (Dlog A (z 0) (d.glued.stage.includeData.1.raw.liftMap z) (dd.η_opR z (planeDir 1)) -
         Dlog A (z 0) ((shiftInput m₂.stage.includeData.1.raw L).liftMap z) (dd.η₂_cut z (planeDir 1))) j)) ≤
      ENNReal.ofReal ε * ENNReal.ofReal (((k : ℝ) + 1) * (2 : ℝ) ^ k * M_cut) *
        ∑ i : Fin A.n, chartSobolevENorm (ball !₂[τ, s₀] (r_fn τ / 4)) k 2
          (fun z => m₂.stage.includeData.1.raw.tubeExpr true A dd.ξ₂ !₂[z 0, z 1 + L] i) := by
    intro τ hτ s₀ hs₀ hX_sob
    have hτ_Icc := ac.S_mem τ hτ
    have hr4 := hr_Icc τ hτ_Icc
    obtain ⟨v₁, v₂, vL, hEx, _, hcv₂, hcvL, _, hsv₂, hsvL, _, hnv₂, hnvL⟩ :=
      hdec τ hτ_Icc s₀ (by linarith) (r_fn τ) hr4.1 hr4.2
    exact diffR_ball_bound dd htube hs_ref_eq hMcut_nn hMcut hr4.1 hr4.2 hs₀ (h_op_ε τ)
      (fun z hz => ⟨(hEx z hz).2.1, (hEx z hz).2.2⟩) hcv₂ hcvL hsv₂ hsvL
      (hnv₂.trans (ENNReal.ofReal_le_ofReal (hη_min_le τ hτ)))
      (hnvL.trans (ENNReal.ofReal_le_ofReal (hη_min_le τ hτ)))
      hX_sob
  have hS1 := s1_err_bound hd dd hδ hL10 htube3 c₁ hc₁_tube c₂ K_t1 hKt1_pos hKt1 B₁ hB₁
    hL_B1 hL_c1 hL_c2 M_st M_st2 M_dcut hMst_nn hMst hcd_dcut hMdcut_nn hMdcut
    (((k : ℝ) + 1) * (2 : ℝ) ^ k * M_cut) C_m (by positivity) hCm_pos hCm_def
    r_fn hr_Icc ac ε hε_pos hg₁_tail hg₂_tail hdiffL_ball hdiffR_ball
  have hS2 := s2_err_bound hd dd hδ hL10 htube3 c₁ c₂ hc₂_tube K_t2 hKt2_pos hKt2 B₂ hB₂
    hL_B2 hL_c1 hL_c2 M_st M_st2 M_dcut hMst2_nn hMst2 hcd_dcut hMdcut_nn hMdcut
    (((k : ℝ) + 1) * (2 : ℝ) ^ k * M_cut) C_m (by positivity) hCm_pos hCm_def
    r_fn hr_Icc ac ε hε_pos hg₁_tail hg₂_tail hdiffL_ball hdiffR_ball
  exact combine_err_bounds hKt1_pos hKt2_pos (mul_nonneg hCm_pos.le (Real.sqrt_nonneg _))
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg (norm_nonneg _) (norm_nonneg _)
    hε_pos (Real.exp_pos _).le hnorm_g₁ hnorm_g₂ hS1 hS2 hcoeff hMcon_eps hexp_le_quarter

theorem exists_cover_and_decay {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    (A : FloerTube q)
    (C_m1 : FloerConnectionData m₁.stage.includeData.1.raw)
    (s_ref : ℝ) (K_t1 K_t2 K_src C_m : ℝ)
    (hKt1_pos : 0 < K_t1) (hKt2_pos : 0 < K_t2) (hKsrc_pos : 0 < K_src) (hCm_pos : 0 < C_m) :
    ∃ (r_fn : ℝ → ℝ) (ac : AxialCoverData r_fn) (M_con ε η_min L_dec : ℝ) (η_fn : ℝ → ℝ),
      (∀ τ ∈ Icc (0 : ℝ) 1, 0 < r_fn τ ∧ r_fn τ ≤ 1 / 4) ∧
      0 < M_con ∧ 0 < ε ∧ M_con * ε = 1 / 4 ∧
      (K_t1 + K_t2) *
        (C_m * Real.sqrt (3 * (ac.S_τ.card : ℝ) *
          (Real.exp (8 * δ) * (A.n : ℝ) * (ac.K_ov : ℝ) * 3 +
           ((Nat.ceil (2 / ac.h_step) + 2 : ℕ) : ℝ) * Real.exp (16 * δ) * ((A.n : ℝ) ^ 2 * 3)))) *
        K_src ≤ M_con ∧
      (∀ τ, TubeOpOnBall m₁ s_ref A τ (r_fn τ) ε (η_fn τ)) ∧
      (∀ τ ∈ ac.S_τ, η_min ≤ η_fn τ) ∧
      (10 ≤ L_dec ∧ ∀ (L : ℝ) (d : FloerGluingDiagram m₁ m₂), d.IsPregluing A L → L_dec ≤ L →
        ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s₀ : ℝ, |s₀| ≤ L / 2 → ∀ r_b : ℝ, 0 < r_b → r_b ≤ 1 / 4 →
          ∃ v₁ v₂ vL : PlaneCoord → Fin A.n → ℝ,
            (∀ z ∈ ball !₂[τ, s₀] (r_b / 2),
              (shiftInput m₁.stage.includeData.1.raw (-L)).liftMap z = Ex A (z 0) (v₁ z) ∧
              (shiftInput m₂.stage.includeData.1.raw L).liftMap z = Ex A (z 0) (v₂ z) ∧
              d.glued.stage.includeData.1.raw.liftMap z = Ex A (z 0) (vL z)) ∧
            ContinuousOn v₁ (ball !₂[τ, s₀] (r_b / 2)) ∧
            ContinuousOn v₂ (ball !₂[τ, s₀] (r_b / 2)) ∧
            ContinuousOn vL (ball !₂[τ, s₀] (r_b / 2)) ∧
            (∀ i, IsChartSobolev (ball !₂[τ, s₀] (r_b / 2)) k 2 (fun z => v₁ z i)) ∧
            (∀ i, IsChartSobolev (ball !₂[τ, s₀] (r_b / 2)) k 2 (fun z => v₂ z i)) ∧
            (∀ i, IsChartSobolev (ball !₂[τ, s₀] (r_b / 2)) k 2 (fun z => vL z i)) ∧
            (∑ i, chartSobolevENorm (ball !₂[τ, s₀] (r_b / 2)) k 2 (fun z => v₁ z i)) ≤ ENNReal.ofReal η_min ∧
            (∑ i, chartSobolevENorm (ball !₂[τ, s₀] (r_b / 2)) k 2 (fun z => v₂ z i)) ≤ ENNReal.ofReal η_min ∧
            (∑ i, chartSobolevENorm (ball !₂[τ, s₀] (r_b / 2)) k 2 (fun z => vL z i)) ≤ ENNReal.ofReal η_min) := by
  have hk6 : 6 ≤ k := m₁.stage.small.1
  choose r_fn hr_pos hr_le h_tubeOp using exists_tubeOp_radius hk6 C_m1 s_ref A
  have hr_Icc : ∀ τ ∈ Icc (0 : ℝ) 1, 0 < r_fn τ ∧ r_fn τ ≤ 1 / 4 := fun τ _ => ⟨hr_pos τ, hr_le τ⟩
  obtain ⟨ac⟩ := exists_axialCoverData r_fn hr_Icc
  let C_univ : ℝ :=
    C_m * Real.sqrt (3 * (ac.S_τ.card : ℝ) *
      (Real.exp (8 * δ) * (A.n : ℝ) * (ac.K_ov : ℝ) * 3 +
       ((Nat.ceil (2 / ac.h_step) + 2 : ℕ) : ℝ) * Real.exp (16 * δ) * ((A.n : ℝ) ^ 2 * 3)))
  let M_con : ℝ := (K_t1 + K_t2) * C_univ * K_src + 1
  have hCuniv_nn : 0 ≤ C_univ := mul_nonneg hCm_pos.le (Real.sqrt_nonneg _)
  have hMcon_pos : 0 < M_con := by positivity
  let ε : ℝ := 1 / (4 * M_con)
  have hε_pos : 0 < ε := by positivity
  have hMcon_eps : M_con * ε = 1 / 4 := by dsimp only [ε]; field_simp [hMcon_pos.ne']; ring
  have hcoeff : (K_t1 + K_t2) * C_univ * K_src ≤ M_con := by dsimp only [M_con]; linarith
  choose η_fn hη_pos h_op_ε using fun τ => h_tubeOp τ hε_pos
  have hS_ne : ac.S_τ.Nonempty := by
    obtain ⟨τ, hτ, _⟩ := mem_iUnion₂.1 (ac.cover_Icc ⟨le_rfl, zero_le_one⟩)
    exact ⟨τ, hτ⟩
  let η_min : ℝ := (ac.S_τ.image η_fn).min' (hS_ne.image η_fn)
  have hη_min_pos : 0 < η_min := by
    obtain ⟨τ, _, hτ_eq⟩ := Finset.mem_image.1 (Finset.min'_mem (ac.S_τ.image η_fn) (hS_ne.image η_fn))
    change 0 < (ac.S_τ.image η_fn).min' (hS_ne.image η_fn)
    rw [← hτ_eq]; exact hη_pos τ
  have hη_min_le : ∀ τ ∈ ac.S_τ, η_min ≤ η_fn τ := fun τ hτ =>
    Finset.min'_le _ _ (Finset.mem_image_of_mem η_fn hτ)
  obtain ⟨L_dec, hL_dec10, hL_dec⟩ := exists_halfNeck_v_decay m₁ m₂ A hη_min_pos
  exact ⟨r_fn, ac, M_con, ε, η_min, L_dec, η_fn, hr_Icc, hMcon_pos, hε_pos, hMcon_eps,
    hcoeff, h_op_ε, hη_min_le, hL_dec10, fun L d hd hL τ hτ s₀ hs₀ r_b hr_pos hr_le =>
      ⟨_, _, _, hL_dec L d hd hL τ hτ s₀ hs₀ r_b hr_pos hr_le⟩⟩

theorem neumann_from_contraction {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {A : FloerTube q} {C₁ : FloerCompactStabilization m₁} {C₂ : FloerCompactStabilization m₂}
    {L : ℝ} {d : FloerGluingDiagram m₁ m₂}
    (L₃ : Aux (C₁.n + C₂.n) →ₗ[ℝ] d.glued.Y)
    (ts : TargetSplitData d A L)
    (Q_L : d.glued.Y →L[ℝ] Aux (C₁.n + C₂.n) × d.glued.W)
    (hcontract : ∀ y : d.glued.Y,
      ‖ts.S₁ (stabilizedValue d.glued.op L₃ (Q_L y) - y)‖ +
      ‖ts.S₂ (stabilizedValue d.glued.op L₃ (Q_L y) - y)‖ ≤
        (1 / 2 : ℝ) * (‖ts.S₁ y‖ + ‖ts.S₂ y‖))
    (y : d.glued.Y) :
    ∃ z : d.glued.Y, stabilizedValue d.glued.op L₃ (Q_L z) = y ∧
      ‖ts.S₁ z‖ + ‖ts.S₂ z‖ ≤ 2 * (‖ts.S₁ y‖ + ‖ts.S₂ y‖) := by
  have hD_apply : ∀ w, augmented d.glued.op L₃ w = stabilizedValue d.glued.op L₃ w := fun _ => rfl
  let N : d.glued.Y → ℝ := fun y => ‖ts.S₁ y‖ + ‖ts.S₂ y‖
  obtain ⟨C₁_eq, C₂_eq, hC₁_eq, hC₂_eq, hN_low, hN_high⟩ := targetSplit_norm_equiv ts
  have hN_nn : ∀ y, 0 ≤ N y := fun y => add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hN_add : ∀ y₁ y₂, N (y₁ + y₂) ≤ N y₁ + N y₂ := fun y₁ y₂ => by
    dsimp only [N]; rw [map_add, map_add]
    linarith [norm_add_le (ts.S₁ y₁) (ts.S₁ y₂), norm_add_le (ts.S₂ y₁) (ts.S₂ y₂)]
  have hN_neg : ∀ y, N (-y) = N y := fun y => by
    dsimp only [N]; rw [map_neg, map_neg, norm_neg, norm_neg]
  have hcontract' : ∀ y, N ((augmented d.glued.op L₃) (Q_L y) - y) ≤ (1 / 2 : ℝ) * N y := by
    intro y'
    dsimp only [N]
    rw [hD_apply]
    exact hcontract y'
  obtain ⟨z, hz_eq, hz_N⟩ := exists_neumann_rightInv (augmented d.glued.op L₃) Q_L N
    hN_nn hN_add hN_neg C₁_eq C₂_eq hC₁_eq hC₂_eq hN_low hN_high hcontract' y
  rw [hD_apply] at hz_eq
  exact ⟨z, hz_eq, hz_N⟩

theorem exists_ge_ten (a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ : ℝ) :
    ∃ L₀ : ℝ, a₁ ≤ L₀ ∧ a₂ ≤ L₀ ∧ a₃ ≤ L₀ ∧ a₄ ≤ L₀ ∧ a₅ ≤ L₀ ∧
      a₆ ≤ L₀ ∧ a₇ ≤ L₀ ∧ a₈ ≤ L₀ ∧ a₉ ≤ L₀ ∧ a₁₀ ≤ L₀ := by
  refine ⟨max (max (max a₁ a₂) (max a₃ a₄))
    (max (max a₅ a₆) (max (max a₇ a₈) (max a₉ a₁₀))), ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  · exact ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  · exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  · exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  · exact ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  · exact ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  · exact (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  · exact (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  · exact (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  · exact (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvContract

end
