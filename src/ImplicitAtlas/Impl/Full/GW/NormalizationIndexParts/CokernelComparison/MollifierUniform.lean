import Mathlib
import ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison.Mollifier

/-!
# Uniform `C^m` convergence of radial mollification on `PlaneCoord`
-/

noncomputable section
open MeasureTheory Filter Metric Set ImplicitAtlas.Full.EL
open scoped Topology ContDiff Convolution

namespace ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison

private lemma fderiv_radMoll_conv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {ε : ℝ} (hε : 0 < ε) {g : PlaneCoord → E}
    (hg : ContDiff ℝ 1 g) (hsupp : HasCompactSupport g) (x v : PlaneCoord) :
    fderiv ℝ (radMoll ε ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x v =
      ∫ t, radMoll ε t • fderiv ℝ g (x - t) v := by
  have hf := hsupp.hasFDerivAt_convolution_right (μ := volume)
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E)
    (radMoll_contDiff ε).continuous.locallyIntegrable hg x
  rw [hf.fderiv, convolution_def]
  have hint : Integrable (fun t =>
      (ContinuousLinearMap.precompR PlaneCoord (ContinuousLinearMap.lsmul ℝ ℝ))
        (radMoll ε t) (fderiv ℝ g (x - t))) := by
    refine (((ContinuousLinearMap.precompR PlaneCoord
      (ContinuousLinearMap.lsmul ℝ ℝ)).continuous.comp (radMoll_contDiff ε).continuous).clm_apply
      ((hg.continuous_fderiv le_rfl).comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport ?_
    exact HasCompactSupport.of_support_subset_isCompact (radMoll_hasCompactSupport hε)
      (fun t ht => subset_tsupport _ (fun h0 => ht (by simp [h0])))
  let ev := ContinuousLinearMap.apply ℝ E v
  change ev (∫ t, (ContinuousLinearMap.precompR PlaneCoord (ContinuousLinearMap.lsmul ℝ ℝ))
    (radMoll ε t) (fderiv ℝ g (x - t))) = _
  rw [← ev.integral_comp_comm hint]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp [ev, ContinuousLinearMap.precompR_apply]

lemma iteratedFDeriv_radMoll_conv {ε : ℝ} (hε : 0 < ε) {φ : PlaneCoord → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ) :
    ∀ j : ℕ, iteratedFDeriv ℝ j (radMoll ε ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) =
      (radMoll ε ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] iteratedFDeriv ℝ j φ) := by
  intro j
  induction j with
  | zero =>
    funext x; ext m
    rw [iteratedFDeriv_zero_apply, convolution_def, convolution_def]
    let evalM := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => PlaneCoord) ℂ m
    have hint : Integrable (fun t => radMoll ε t • iteratedFDeriv ℝ 0 φ (x - t)) :=
      ((radMoll_contDiff ε).continuous.smul
        ((hφ.continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp
          (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        ((radMoll_hasCompactSupport hε).smul_right)
    change ∫ t, radMoll ε t • φ (x - t) = evalM (∫ t, radMoll ε t • iteratedFDeriv ℝ 0 φ (x - t))
    rw [← evalM.integral_comp_comm hint]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp [evalM, iteratedFDeriv_zero_apply]
  | succ j ih =>
    funext x
    have hgj : ContDiff ℝ 1 (iteratedFDeriv ℝ j φ) :=
      hφ.iteratedFDeriv_right (by exact_mod_cast le_top)
    have hsuppj : HasCompactSupport (iteratedFDeriv ℝ j φ) := hsupp.iteratedFDeriv j
    ext m
    rw [iteratedFDeriv_succ_apply_left, ih, fderiv_radMoll_conv_apply hε hgj hsuppj x (m 0),
      convolution_def]
    let evalT := ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => PlaneCoord) ℂ (Fin.tail m)
    let evalM := ContinuousMultilinearMap.apply ℝ (fun _ : Fin (j + 1) => PlaneCoord) ℂ m
    have hint1 : Integrable (fun t => radMoll ε t • fderiv ℝ (iteratedFDeriv ℝ j φ) (x - t) (m 0)) :=
      ((radMoll_contDiff ε).continuous.smul
        ((ContinuousLinearMap.apply ℝ _ (m 0)).continuous.comp
          ((hgj.continuous_fderiv le_rfl).comp (continuous_const.sub continuous_id)))).integrable_of_hasCompactSupport
        ((radMoll_hasCompactSupport hε).smul_right)
    have hint2 : Integrable (fun t => radMoll ε t • iteratedFDeriv ℝ (j + 1) φ (x - t)) :=
      ((radMoll_contDiff ε).continuous.smul
        ((hφ.continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp
          (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        ((radMoll_hasCompactSupport hε).smul_right)
    change evalT (∫ t, radMoll ε t • fderiv ℝ (iteratedFDeriv ℝ j φ) (x - t) (m 0)) =
      evalM (∫ t, radMoll ε t • iteratedFDeriv ℝ (j + 1) φ (x - t))
    rw [← evalT.integral_comp_comm hint1, ← evalM.integral_comp_comm hint2]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [evalT, evalM, ContinuousMultilinearMap.apply_apply,
      ContinuousMultilinearMap.smul_apply, iteratedFDeriv_succ_apply_left]

theorem mollify_iteratedFDeriv_uniform {φ : PlaneCoord → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hsupp : HasCompactSupport φ) (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε < ε₀ → ∀ j ≤ m, ∀ x : PlaneCoord,
      ‖iteratedFDeriv ℝ j (fun y => ∫ z, φ z * (radMoll ε (z - y) : ℂ)) x -
        iteratedFDeriv ℝ j φ x‖ ≤ δ := by
  have hunif : ∀ j : ℕ, UniformContinuous (iteratedFDeriv ℝ j φ) := fun j =>
    (hsupp.iteratedFDeriv j).uniformContinuous_of_continuous
      (hφ.continuous_iteratedFDeriv (by exact_mod_cast le_top))
  have hex : ∀ j ∈ Finset.range (m + 1), ∃ η > 0, ∀ x y : PlaneCoord,
      dist x y < η → ‖iteratedFDeriv ℝ j φ x - iteratedFDeriv ℝ j φ y‖ ≤ δ := by
    intro j _; obtain ⟨η, hη, hdist⟩ := Metric.uniformContinuous_iff.mp (hunif j) δ hδ
    exact ⟨η, hη, fun x y hxy => (hdist hxy).le⟩
  choose η hη_pos hη_bd using hex
  let ε₀ : ℝ := (Finset.range (m + 1)).attach.inf' (by simp) (fun j => η j.1 j.2)
  have hε₀ : 0 < ε₀ := (Finset.lt_inf'_iff _).mpr fun j _ => hη_pos j.1 j.2
  refine ⟨ε₀, hε₀, fun ε hε hεlt j hj x => ?_⟩
  let L : ℝ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.lsmul ℝ ℝ
  have hconv_eq : (fun y => ∫ z, φ z * (radMoll ε (z - y) : ℂ)) = (radMoll ε ⋆[L, volume] φ) := by
    funext y
    rw [convolution_def, ← integral_sub_left_eq_self (fun t => L (radMoll ε t) (φ (y - t))) volume y]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [L, ContinuousLinearMap.lsmul_apply, Complex.real_smul, sub_sub_cancel]
    rw [← radMoll_symm ε (z - y), neg_sub]; ring
  rw [hconv_eq, iteratedFDeriv_radMoll_conv hε hφ hsupp j]
  change ‖(∫ t : PlaneCoord, radMoll ε t • iteratedFDeriv ℝ j φ (x - t)) - iteratedFDeriv ℝ j φ x‖ ≤ δ
  have hsub_int : (∫ t : PlaneCoord, radMoll ε t • iteratedFDeriv ℝ j φ (x - t)) -
      iteratedFDeriv ℝ j φ x =
      ∫ t : PlaneCoord, radMoll ε t • (iteratedFDeriv ℝ j φ (x - t) - iteratedFDeriv ℝ j φ x) := by
    have hint1 : Integrable (fun t => radMoll ε t • iteratedFDeriv ℝ j φ (x - t)) :=
      ((radMoll_contDiff ε).continuous.smul
        ((hφ.continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp
          (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        ((radMoll_hasCompactSupport hε).smul_right)
    have hint2 : Integrable (fun t => radMoll ε t • iteratedFDeriv ℝ j φ x) :=
      (radMoll_integrable hε).smul_const _
    conv_lhs => rw [← one_smul ℝ (iteratedFDeriv ℝ j φ x), ← radMoll_integral hε, ← integral_smul_const]
    rw [← integral_sub hint1 hint2]
    exact integral_congr_ae (Eventually.of_forall fun t => (smul_sub _ _ _).symm)
  rw [hsub_int]
  calc ‖∫ t : PlaneCoord, radMoll ε t • (iteratedFDeriv ℝ j φ (x - t) - iteratedFDeriv ℝ j φ x)‖
      ≤ ∫ t : PlaneCoord, ‖radMoll ε t • (iteratedFDeriv ℝ j φ (x - t) - iteratedFDeriv ℝ j φ x)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t : PlaneCoord, radMoll ε t * δ := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
          ((radMoll_integrable hε).mul_const δ) (Eventually.of_forall fun t => ?_)
        dsimp only
        rw [norm_smul, Real.norm_of_nonneg (radMoll_nonneg ε t)]
        by_cases ht : t ∈ tsupport (radMoll ε)
        · have htle : ‖t‖ ≤ ε := by simpa [mem_closedBall_zero_iff] using radMoll_tsupport hε ht
          have hmem : j ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
          have hleη : ε₀ ≤ η j hmem := Finset.inf'_le _ (Finset.mem_attach _ ⟨j, hmem⟩)
          have hdist : dist (x - t) x < η j hmem := by
            rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]; linarith
          exact mul_le_mul_of_nonneg_left (hη_bd j hmem (x - t) x hdist) (radMoll_nonneg ε t)
        · simp [image_eq_zero_of_nmem_tsupport ht]
    _ = δ := by rw [integral_mul_right, radMoll_integral hε, one_mul]

end ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison
end
