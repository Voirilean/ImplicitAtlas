import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvContractStep
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection.LeviCivita.Basic

/-!
# Scaled Right Inverse Assembly (`StabHom.RightInvContractMain`)

Combines `contraction_estimate`, `exists_cover_and_decay`, and `neumann_from_contraction` from
`StabHom.RightInvContractStep` to construct `scaledRightInv : Assemble.ScaledRightInv`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvContract

open Filter Topology Set MeasureTheory Metric
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
  (contDiff_floerCut floerCut_zero_of_le_one floerCut_one_of_two_le)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection
  (leviCivita_exists_unique)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.NeckNorm
  (neckFormNorm)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.Assemble
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvBase
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvSplit
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvTarget
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvTube
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvTargetOps
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvTargetBound
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvGlue
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvDefect
open scoped Manifold ContDiff ENNReal

set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 40000

theorem exists_stab_compact_radius {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m : FloerModelledDatum T p q k δ} (C : FloerCompactStabilization m) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ a : Aux C.n,
      ∃ η : FloerForms m.stage.includeData.1.raw,
        m.tgt.rel (C.L a) η ∧ ∀ z : PlaneCoord, R ≤ |z 1| → η z = 0 :=
  exists_uniform_stab_support m C

private lemma exp_le_quarter_of_log_le {δ M_con L : ℝ} (hδ : 0 < δ) (hMcon : 0 < M_con)
    (hL : (1 / δ) * Real.log (4 * M_con + 1) ≤ L) :
    M_con * Real.exp (-(δ * L)) ≤ 1 / 4 := by
  have hlog : Real.log (4 * M_con + 1) ≤ δ * L := by
    have h1 := mul_le_mul_of_nonneg_left hL hδ.le
    have h2 : δ * ((1 / δ) * Real.log (4 * M_con + 1)) = Real.log (4 * M_con + 1) := by
      field_simp [hδ.ne']
    linarith
  have h3 : 4 * M_con + 1 ≤ Real.exp (δ * L) := by
    rw [← Real.exp_log (by positivity : 0 < 4 * M_con + 1)]
    exact Real.exp_le_exp.2 hlog
  have h4 : 4 * M_con ≤ Real.exp (δ * L) := by linarith
  have h5 : (4 * M_con) * Real.exp (-(δ * L)) ≤ Real.exp (δ * L) * Real.exp (-(δ * L)) :=
    mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h5
  linarith

/-- `Assemble.ScaledRightInv` via the glued approximate right inverse `Q_L` and Neumann
contraction on the equivalent split target norm `‖ts.S₁ y‖ + ‖ts.S₂ y‖`. -/
theorem scaledRightInv : Assemble.ScaledRightInv := by
  intro T p q r k δ m₁ m₂ hmatch A C₁ C₂ I
  have hδ : 0 < δ := m₁.stage.small.2.1
  obtain ⟨R₁, R₂, C_Q, ρ, L_gl, hR₁, hR₂, hC_Q_pos, _, hL_gl10, _, hgl_main⟩ :=
    exists_approx_rightInv m₁ m₂ hmatch A C₁ C₂ I
  obtain ⟨L_tube, _, hL_tube⟩ := exists_neck_inTube m₁ m₂ A
  obtain ⟨C_nk, hC_nk_pos, L_nk, hL_nk⟩ := exists_neck_split_bound m₁ m₂ A
  obtain ⟨c₁, _, hc₁_tube⟩ := exists_tube_normChoice_left m₁ A
  obtain ⟨c₂, _, hc₂_tube⟩ := exists_tube_normChoice_right m₂ A
  obtain ⟨K_t1, hKt1_pos, hKt1⟩ := target_norm_le_dir1 m₁ c₁
  obtain ⟨K_t2, hKt2_pos, hKt2⟩ := target_norm_le_dir1 m₂ c₂
  obtain ⟨_, K_s1, _, hKs1_pos, hs1_eq⟩ := normChoice_equiv_source m₁ c₁
  obtain ⟨_, K_s2, _, hKs2_pos, hs2_eq⟩ := normChoice_equiv_source m₂ c₂
  obtain ⟨B₁, _, hB₁⟩ := exists_patch_s_bound c₁
  obtain ⟨B₂, _, hB₂⟩ := exists_patch_s_bound c₂
  obtain ⟨R_s1, hRs1_nn, hStab₁⟩ := exists_stab_compact_radius C₁
  obtain ⟨R_s2, _, hStab₂⟩ := exists_stab_compact_radius C₂
  have hR_stab_ex : ∃ R_stab : ℝ, 0 ≤ R_stab ∧ R_s1 ≤ R_stab ∧ R_s2 ≤ R_stab :=
    ⟨max R_s1 R_s2, le_trans hRs1_nn (le_max_left _ _), le_max_left _ _, le_max_right _ _⟩
  obtain ⟨R_stab, hR_stab_nn, hRs1_le, hRs2_le⟩ := hR_stab_ex
  have hStab₁' : ∀ a : Aux C₁.n, ∃ η : FloerForms m₁.stage.includeData.1.raw,
      m₁.tgt.rel (C₁.L a) η ∧ ∀ z : PlaneCoord, R_stab ≤ |z 1| → η z = 0 := fun a => by
    obtain ⟨η, h1, h2⟩ := hStab₁ a
    exact ⟨η, h1, fun z hz => h2 z (hRs1_le.trans hz)⟩
  have hStab₂' : ∀ a : Aux C₂.n, ∃ η : FloerForms m₂.stage.includeData.1.raw,
      m₂.tgt.rel (C₂.L a) η ∧ ∀ z : PlaneCoord, R_stab ≤ |z 1| → η z = 0 := fun a => by
    obtain ⟨η, h1, h2⟩ := hStab₂ a
    exact ⟨η, h1, fun z hz => h2 z (hRs2_le.trans hz)⟩
  obtain ⟨⟨C_m1⟩, _⟩ := leviCivita_exists_unique m₁.stage.includeData.1.raw
  obtain ⟨⟨C_m2⟩, _⟩ := leviCivita_exists_unique m₂.stage.includeData.1.raw
  obtain ⟨s_ref, hs_ref⟩ := Filter.eventually_atBot.mp m₁.stage.path.atMinus
  have hs_ref_eq : m₁.stage.path.H s_ref = q.H ∧ m₁.stage.path.J s_ref = m₁.stage.path.minus :=
    hs_ref s_ref le_rfl
  obtain ⟨M_st, hMst_nn, hMst⟩ := exists_iteratedDeriv_bound_of_const_outside (k - 1)
    contDiff_floerStep (A := -1) (B := 1) (c_lo := 0) (c_hi := 1)
    (fun s hs => floerStep_zero_of_le_neg_one hs.le)
    (fun s hs => floerStep_one_of_one_le hs.le)
  obtain ⟨M_st2, hMst2_nn, hMst2⟩ := exists_iteratedDeriv_bound_of_const_outside (k - 1)
    (show ContDiff ℝ ∞ (fun t => 1 - floerStep t) from contDiff_const.sub contDiff_floerStep)
    (A := -1) (B := 1) (c_lo := 1) (c_hi := 0)
    (fun s hs => by simp [floerStep_zero_of_le_neg_one hs.le])
    (fun s hs => by simp [floerStep_one_of_one_le hs.le])
  obtain ⟨M_cut, hMcut_nn, hMcut⟩ := exists_iteratedDeriv_bound_of_const_outside k
    contDiff_floerCut (A := 1) (B := 2) (c_lo := 0) (c_hi := 1)
    (fun s hs => floerCut_zero_of_le_one hs.le)
    (fun s hs => floerCut_one_of_two_le hs.le)
  have hcd_dcut : ContDiff ℝ ∞ (fun s => (1 / 2 : ℝ) * deriv floerCut s) :=
    contDiff_const.mul (contDiff_infty_iff_deriv.1 contDiff_floerCut).2
  obtain ⟨M_dcut, hMdcut_nn, hMdcut⟩ := exists_iteratedDeriv_bound_of_const_outside (k - 1)
    hcd_dcut (A := 1) (B := 2) (c_lo := 0) (c_hi := 0)
    (fun s hs => by
      have hev : floerCut =ᶠ[𝓝 s] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (Iio_mem_nhds hs) (fun t ht => floerCut_zero_of_le_one ht.le)
      rw [hev.deriv_eq, deriv_const, mul_zero])
    (fun s hs => by
      have hev : floerCut =ᶠ[𝓝 s] fun _ => (1 : ℝ) :=
        Filter.eventually_of_mem (Ioi_mem_nhds hs) (fun t ht => floerCut_one_of_two_le ht.le)
      rw [hev.deriv_eq, deriv_const, mul_zero])
  have hCm_ex : ∃ C_m : ℝ, 0 < C_m ∧
      C_m = (((k - 1 : ℕ) + 1 : ℝ) * (2 : ℝ) ^ (k - 1) * max M_st M_st2) *
        max (((k : ℝ) + 1) * (2 : ℝ) ^ k * M_cut) (((k - 1 : ℕ) + 1 : ℝ) * (2 : ℝ) ^ (k - 1) * M_dcut) + 1 :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨C_m, hCm_pos, hCm_def⟩ := hCm_ex
  have hKsrc_ex : ∃ K_src : ℝ, 0 < K_src ∧ K_s1 * (‖R₁‖ + 1) ≤ K_src ∧ K_s2 * (‖R₂‖ + 1) ≤ K_src :=
    ⟨max (K_s1 * (‖R₁‖ + 1)) (K_s2 * (‖R₂‖ + 1)) + 1, by positivity,
      (le_max_left _ _).trans (by linarith), (le_max_right _ _).trans (by linarith)⟩
  obtain ⟨K_src, hKsrc_pos, hKsrc1, hKsrc2⟩ := hKsrc_ex
  obtain ⟨r_fn, ac, M_con, ε, η_min, L_dec, η_fn, hr_Icc, hMcon_pos, hε_pos, hMcon_eps,
      hcoeff, h_op_ε, hη_min_le, _, hL_dec⟩ :=
    exists_cover_and_decay A C_m1 s_ref K_t1 K_t2 K_src C_m hKt1_pos hKt2_pos hKsrc_pos hCm_pos
  obtain ⟨L₀, hL0_gl, hL0_dec, hL0_tube, hL0_nk, hL0_stab, hL0_exp, hL0_B1, hL0_B2, hL0_c1, hL0_c2⟩ :=
    exists_ge_ten L_gl L_dec L_tube L_nk (2 * R_stab + 10)
      ((1 / δ) * Real.log (4 * M_con + 1))
      (2 * B₁ + 10) (2 * B₂ + 10) (2 * c₁.cut + 10) (2 * c₂.cut + 10)
  refine ⟨4 * C_Q * C_nk ^ 2, by positivity, L₀, ?_⟩
  intro L d hd hL2 hL_ge L₃ e hGS
  have hL_gl : L_gl ≤ L := hL0_gl.trans hL_ge
  have hL10 : 10 ≤ L := hL_gl10.trans hL_gl
  have htube3 := hL_tube L d hd (hL0_tube.trans hL_ge)
  obtain ⟨htube, hQ_ex⟩ := hgl_main L d hd hL_gl
  obtain ⟨ts⟩ := exists_targetSplitData d A L hd htube3
  obtain ⟨Q_L, hQ₁, hQ₂, hQ_L2⟩ := hQ_ex hL2 e hGS.2.1 ts
  obtain ⟨⟨C_gl⟩, _⟩ := leviCivita_exists_unique d.glued.stage.includeData.1.raw
  have hexp_le_quarter := exp_le_quarter_of_log_le hδ hMcon_pos (hL0_exp.trans hL_ge)
  have hcontract : ∀ y : d.glued.Y,
      ‖ts.S₁ (stabilizedValue d.glued.op L₃ (Q_L y) - y)‖ +
      ‖ts.S₂ (stabilizedValue d.glued.op L₃ (Q_L y) - y)‖ ≤
        (1 / 2 : ℝ) * (‖ts.S₁ y‖ + ‖ts.S₂ y‖) :=
    contraction_estimate hd hδ hL10 hR_stab_nn (hL0_stab.trans hL_ge) htube htube3 hStab₁' hStab₂'
      L₃ e hGS ts R₁ hR₁ R₂ hR₂ Q_L hQ₁ hQ₂ C_m1 C_m2 C_gl c₁ hc₁_tube c₂ hc₂_tube
      K_t1 K_t2 K_s1 K_s2 K_src hKt1_pos hKt2_pos hKs1_pos hKs2_pos
      hKt1 hKt2 (fun x ξ h => (hs1_eq x ξ h).2) (fun x ξ h => (hs2_eq x ξ h).2)
      hKsrc1 hKsrc2 B₁ B₂ hB₁ hB₂ (hL0_B1.trans hL_ge) (hL0_B2.trans hL_ge)
      (hL0_c1.trans hL_ge) (hL0_c2.trans hL_ge) s_ref hs_ref_eq
      M_st M_st2 M_cut M_dcut hMst_nn hMst hMst2_nn hMst2 hMcut_nn hMcut hcd_dcut hMdcut_nn hMdcut
      C_m hCm_pos hCm_def r_fn hr_Icc ac M_con ε η_min hε_pos η_fn h_op_ε hη_min_le
      (hL_dec L d hd (hL0_dec.trans hL_ge)) hcoeff hMcon_eps hexp_le_quarter
  refine ⟨fun y => ?_, fun y η hη hsupp => ?_⟩
  · obtain ⟨z, hz_eq, _⟩ := neumann_from_contraction L₃ ts Q_L hcontract y
    exact ⟨Q_L z, hz_eq⟩
  · obtain ⟨z, hz_eq, hz_N⟩ := neumann_from_contraction L₃ ts Q_L hcontract y
    have hnk := hL_nk L d hd htube3 ts (hL0_nk.trans hL_ge) y η hη hsupp
    refine ⟨Q_L z, hz_eq, ?_⟩
    have h1 := hQ_L2 z
    have hN_nn : 0 ≤ ‖ts.S₁ z‖ + ‖ts.S₂ z‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
    have h2 : ‖ts.S₁ z‖ + ‖ts.S₂ z‖ ≤ 2 * (C_nk * Real.exp (δ * L) * neckFormNorm d A η) :=
      hz_N.trans (mul_le_mul_of_nonneg_left hnk (by norm_num))
    have h3 : (‖ts.S₁ z‖ + ‖ts.S₂ z‖) ^ 2 ≤
        (2 * C_nk * Real.exp (δ * L) * neckFormNorm d A η) ^ 2 :=
      pow_le_pow_left₀ hN_nn (by linarith) 2
    calc
      gluedL2NormSq d hL2 I (Q_L z) ≤ C_Q * (‖ts.S₁ z‖ + ‖ts.S₂ z‖) ^ 2 := h1
      _ ≤ C_Q * (2 * C_nk * Real.exp (δ * L) * neckFormNorm d A η) ^ 2 :=
            mul_le_mul_of_nonneg_left h3 hC_Q_pos.le
      _ = 4 * C_Q * C_nk ^ 2 * (Real.exp (δ * L) * neckFormNorm d A η) ^ 2 := by ring

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.StabHom.RightInvContract

end
