import ImplicitAtlas.Specs.Full.EL.FloerGluingSurjDefectSplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjDefectDecay.TailDecay

/-!
# Proof of `XT3_FA2_HOFER_GLUE_LINEAR_SURJ_DEFECT_DECAY`

Assembles the neck a.e. Leibniz identity (`Leibniz.lean`) and the exponential `W^{k,2}` decay of
the two localized cutoff-derivative tail pieces (`TailDecay.lean`) to prove
`FloerGluingPreglueDefectDecay`.
-/

noncomputable section

open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open MeasureTheory Set

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjDefectDecay

/-- Open collar box `(-1/10, 11/10) × (-5/2, 5/2)` containing `gluingNeckBox` inside `neckOpenBox`
where `neckBumpT (y 0) = 1`. -/
private def neckCollarBox : Set PlaneCoord :=
  FloerEndMap.Tube.box (-1 / 10) (11 / 10) (-5 / 2) (5 / 2)

private theorem gluingNeckBox_subset_collar : gluingNeckBox ⊆ neckCollarBox := fun y hy =>
  ⟨⟨by linarith [hy.1], by linarith [hy.2.1]⟩,
    ⟨by linarith [(abs_le.1 hy.2.2).1], by linarith [(abs_le.1 hy.2.2).2]⟩⟩

private theorem collar_subset_neckOpenBox : neckCollarBox ⊆ neckOpenBox := fun y hy =>
  ⟨⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩, hy.2⟩

private theorem weakDeriv_restrict_local {U V : Set PlaneCoord} (hVU : V ⊆ U) {v : PlaneCoord}
    {f g : PlaneCoord → ℝ} (h : chartWeakDeriv U v f g) : chartWeakDeriv V v f g := by
  refine ⟨h.1.mono_set hVU, h.2.1.mono_set hVU, fun φ hφ => ?_⟩
  have hφU : IsChartTestFunction U φ := ⟨hφ.1, hφ.2.1, hφ.2.2.trans hVU⟩
  have h0 : ∀ x, x ∉ V → φ x = 0 := fun x hx =>
    image_eq_zero_of_nmem_tsupport fun hm => hx (hφ.2.2 hm)
  have h1 : ∀ x, x ∉ V → fderiv ℝ φ x = 0 := fun x hx => by
    by_contra hne
    exact hx (hφ.2.2 (support_fderiv_subset ℝ hne))
  have hV1 : ∀ x, x ∉ V → f x * (fderiv ℝ φ x) v = 0 := fun x hx => by simp [h1 x hx]
  have hV2 : ∀ x, x ∉ V → g x * φ x = 0 := fun x hx => by simp [h0 x hx]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hV1,
    setIntegral_eq_integral_of_forall_compl_eq_zero hV2,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) fun x hx => hV1 x fun hm => hx (hVU hm),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) fun x hx => hV2 x fun hm => hx (hVU hm)]
  exact h.2.2 φ hφU

private theorem weakWord_restrict_local {U V : Set PlaneCoord} (hVU : V ⊆ U) (w : List PlaneCoord)
    {f g : PlaneCoord → ℝ} (h : chartWeakDerivWord U w f g) : chartWeakDerivWord V w f g := by
  induction w generalizing g with
  | nil =>
    change f =ᵐ[volume.restrict U] g at h
    exact ae_restrict_of_ae_restrict_of_subset hVU h
  | cons v w ih =>
    obtain ⟨f', hw, hv⟩ := h
    exact ⟨f', ih hw, weakDeriv_restrict_local hVU hv⟩

private theorem isChartSobolevVec_restrict_local {ι : Type*} [Fintype ι] {U V : Set PlaneCoord}
    (hVU : V ⊆ U) {k : ℕ} {f : PlaneCoord → ι → ℝ}
    (hf : IsChartSobolevVec U k 2 f) : IsChartSobolevVec V k 2 f := fun i =>
  let ⟨G, hG⟩ := hf i
  ⟨G, fun ab hab => ⟨weakWord_restrict_local hVU _ (hG ab hab).1,
    (hG ab hab).2.mono_measure (Measure.restrict_mono hVU le_rfl)⟩⟩

/-- Main theorem for `XT3_FA2_HOFER_GLUE_LINEAR_SURJ_DEFECT_DECAY`. -/
theorem proved : FloerGluingPreglueDefectDecay := by
  intro T p q r k δ m₁ m₂ _ A C₁ C₂ x ε hε
  let w₁ : m₁.W := (x.1 : FamilyDet.Aux C₁.n × m₁.W).2
  let w₂ : m₂.W := (x.2 : FamilyDet.Aux C₂.n × m₂.W).2
  obtain ⟨ξ₁, hξ₁⟩ := m₁.src.isRealization.exists_rep w₁
  obtain ⟨ξ₂, hξ₂⟩ := m₂.src.isRealization.exists_rep w₂
  have hξ₁_tail : IsFloerTail k δ m₁.src.choice.cut
      (m₁.stage.includeData.1.raw.tubeExpr false (m₁.src.choice.tube false) ξ₁) :=
    (m₁.src.isRealization.rep_mem w₁ ξ₁ hξ₁).2.2 false
  have hξ₂_tail : IsFloerTail k δ m₂.src.choice.cut
      (m₂.stage.includeData.1.raw.tubeExpr true (m₂.src.choice.tube true) ξ₂) :=
    (m₂.src.isRealization.rep_mem w₂ ξ₂ hξ₂).2.2 true
  obtain ⟨R₁, _, htail₁⟩ := tubeExpr_isFloerTail_of_tube m₁.stage.includeData.1 m₁.src.choice
    false A hξ₁_tail
  obtain ⟨R₂, _, htail₂⟩ := tubeExpr_isFloerTail_of_tube m₂.stage.includeData.1 m₂.src.choice
    true A hξ₂_tail
  have hδ : 0 < δ := m₁.stage.includeData.1.raw.small.2.1
  obtain ⟨K₁, hK₁, hdec₁⟩ := posPiece_global_decay hδ htail₁
  obtain ⟨K₂, hK₂, hdec₂⟩ := negPiece_global_decay hδ htail₂
  let K : ℝ := K₁ + K₂ + 1
  have hKpos : 0 < K := by positivity
  refine ⟨max (max (R₁ + 4) (R₂ + 4)) (Real.log (K / ε) / δ), fun L d hd hL L₃ e hstab η hη => ?_⟩
  have hL1 : R₁ + 1 + 3 ≤ L := by
    have := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hL)
    linarith
  have hL2 : R₂ + 1 + 3 ≤ L := by
    have := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hL)
    linarith
  have hLexp : Real.log (K / ε) / δ ≤ L := le_trans (le_max_right _ _) hL
  obtain ⟨hsob₁, hnorm₁⟩ := hdec₁ L hL1
  obtain ⟨hsob₂, hnorm₂⟩ := hdec₂ L hL2
  let g₁ : PlaneCoord → Fin A.n → ℝ := fun y =>
    posCutoffMul y • m₁.stage.includeData.1.raw.tubeExpr false A ξ₁ (reflectAt false (y + !₂[0, -L]))
  let g₂ : PlaneCoord → Fin A.n → ℝ := fun y =>
    negCutoffMul y • m₂.stage.includeData.1.raw.tubeExpr true A ξ₂ (y + !₂[0, L])
  have hsob_sum : IsChartSobolevVec univ k 2 (g₁ + g₂) :=
    Bounded.sobolevVec_add isOpen_univ hsob₁ hsob₂
  have hnorm_sum : chartSobolevNormVec univ k 2 (g₁ + g₂) ≤ ε := by
    have hadd := Bounded.sobolevNormVec_add isOpen_univ hsob₁ hsob₂
    have hexp_le : Real.exp (-δ * L) ≤ ε / K := by
      have h1 : Real.log (K / ε) ≤ δ * L := by
        have h1' := (div_le_iff₀ hδ).1 hLexp
        linarith
      have h2 : -δ * L ≤ Real.log (ε / K) := by
        rw [Real.log_div hKpos.ne' hε.ne'] at h1
        rw [Real.log_div hε.ne' hKpos.ne']
        linarith
      calc Real.exp (-δ * L) ≤ Real.exp (Real.log (ε / K)) := Real.exp_le_exp.2 h2
        _ = ε / K := Real.exp_log (div_pos hε hKpos)
    calc chartSobolevNormVec univ k 2 (g₁ + g₂)
        ≤ chartSobolevNormVec univ k 2 g₁ + chartSobolevNormVec univ k 2 g₂ := hadd
      _ ≤ K₁ * Real.exp (-δ * L) + K₂ * Real.exp (-δ * L) := add_le_add hnorm₁ hnorm₂
      _ = (K₁ + K₂) * Real.exp (-δ * L) := by ring
      _ ≤ K * Real.exp (-δ * L) :=
          mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith) (Real.exp_pos _).le
      _ ≤ K * (ε / K) := mul_le_mul_of_nonneg_left hexp_le hKpos.le
      _ = ε := mul_div_cancel₀ ε hKpos.ne'
  have hsob_col_sum : IsChartSobolevVec neckCollarBox k 2 (g₁ + g₂) :=
    isChartSobolevVec_restrict univ neckCollarBox (FloerEndMap.Tube.isOpen_box _ _ _ _)
      (subset_univ _) k 2 hsob_sum
  have hnorm_col_sum : chartSobolevNormVec neckCollarBox k 2 (g₁ + g₂) ≤ ε := by
    have hle : chartSobolevNormVec neckCollarBox k 2 (g₁ + g₂) ≤
        chartSobolevNormVec univ k 2 (g₁ + g₂) :=
      Finset.sum_le_sum fun i _ => chartSobolevNorm_restrict (subset_univ _) (hsob_sum i)
    exact hle.trans hnorm_sum
  have hae_neck := neck_defect_ae_eq A hd C₁ C₂ hstab x hξ₁ hξ₂ hη
  have hae_col : gluingNeckTubeExpr d A η =ᵐ[volume.restrict neckCollarBox] g₁ + g₂ := by
    have h1 := ae_restrict_of_ae_restrict_of_subset collar_subset_neckOpenBox hae_neck
    filter_upwards [h1, ae_restrict_mem (FloerEndMap.Tube.isOpen_box _ _ _ _).measurableSet]
      with y hy hcol
    rw [hy]
    have hbump : neckBumpT (y 0) = 1 := neckBumpT_eq_one hcol.1.1.le hcol.1.2.le
    simp only [Pi.add_apply, g₁, g₂, posCutoffMul, negCutoffMul, hbump, one_mul]
  have hcongr := Cokernel.vec_congr (U := neckCollarBox) (m := k) hae_col
  have hsob_col : IsChartSobolevVec neckCollarBox k 2 (gluingNeckTubeExpr d A η) :=
    hcongr.2.2 hsob_col_sum
  have hnorm_col : chartSobolevNormVec neckCollarBox k 2 (gluingNeckTubeExpr d A η) ≤ ε := by
    rw [hcongr.1]
    exact hnorm_col_sum
  refine ⟨isChartSobolevVec_restrict_local gluingNeckBox_subset_collar hsob_col, ?_⟩
  unfold gluingNeckFormNorm
  exact (Finset.sum_le_sum fun i _ =>
    chartSobolevNorm_restrict gluingNeckBox_subset_collar (hsob_col i)).trans hnorm_col

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Linear.SurjDefectDecay

end
