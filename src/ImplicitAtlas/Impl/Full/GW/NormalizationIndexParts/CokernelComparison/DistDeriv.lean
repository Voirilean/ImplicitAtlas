import Mathlib
import ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison.DistBasic

/-!
# Differentiating `z ↦ T (radMoll ε (z - ·))` under a distribution
-/

noncomputable section
open MeasureTheory Filter Metric Set ImplicitAtlas.Full.EL
open scoped Topology ContDiff BigOperators

namespace ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison

lemma tsupport_sub_subset {α β : Type*} [TopologicalSpace α] [AddGroup β] (f g : α → β) :
    tsupport (fun x => f x - g x) ⊆ tsupport f ∪ tsupport g := by
  have heq : (fun x => f x - g x) = fun x => f x + (-g) x := funext fun x => sub_eq_add_neg _ _
  have hneg : tsupport (-g) = tsupport g := by simp [tsupport, Function.support_neg]
  rw [heq]
  exact (tsupport_add (f := f) (g := -g)).trans (by rw [hneg])

lemma iteratedFDeriv_sub_apply' {f g : PlaneCoord → ℂ} {j : ℕ} {y : PlaneCoord}
    (hf : ContDiff ℝ j f) (hg : ContDiff ℝ j g) :
    iteratedFDeriv ℝ j (fun u => f u - g u) y =
      iteratedFDeriv ℝ j f y - iteratedFDeriv ℝ j g y := by
  have heq : (fun u => f u - g u) = f + fun u => -g u := funext fun u => sub_eq_add_neg _ _
  rw [heq, iteratedFDeriv_add_apply hf hg.neg]
  change iteratedFDeriv ℝ j f y + iteratedFDeriv ℝ j (-g) y = _
  rw [iteratedFDeriv_neg_apply, sub_eq_add_neg]

lemma tsupport_radMoll_sub {ε : ℝ} (hε : 0 < ε) (x : PlaneCoord) :
    tsupport (fun y => (radMoll ε (x - y) : ℂ)) ⊆ closedBall x ε := by
  refine closure_minimal (fun y hy => ?_) (isCompact_closedBall x ε).isClosed
  have hmem : x - y ∈ tsupport (radMoll ε) :=
    subset_tsupport (radMoll ε) (fun h0 => hy (by simp [h0]))
  have hle := radMoll_tsupport hε hmem
  simpa [mem_closedBall, dist_eq_norm, norm_sub_rev] using hle

lemma tsupport_fderiv_radMoll_sub {ε : ℝ} (hε : 0 < ε) (x v : PlaneCoord) :
    tsupport (fun y => fderiv ℝ (fun u => (radMoll ε u : ℂ)) (x - y) v) ⊆ closedBall x ε := by
  refine closure_minimal (fun y hy => ?_) (isCompact_closedBall x ε).isClosed
  by_contra hnot
  have hlt : ε < ‖x - y‖ := by
    rw [mem_closedBall, dist_eq_norm, norm_sub_rev] at hnot; linarith
  have hev : (fun u : PlaneCoord => (radMoll ε u : ℂ)) =ᶠ[𝓝 (x - y)] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hlt] with u hu
    have hnot_ts : u ∉ tsupport (radMoll ε) := fun h => by
      have := radMoll_tsupport hε h; rw [mem_closedBall_zero_iff] at this; linarith
    simp [image_eq_zero_of_nmem_tsupport hnot_ts]
  have h0 : fderiv ℝ (fun u : PlaneCoord => (radMoll ε u : ℂ)) (x - y) = 0 := by
    rw [hev.fderiv_eq]; simp
  exact hy (by simp [h0])

private lemma mvt_second_order_compact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : PlaneCoord → E} (hg : ContDiff ℝ ∞ g) (hsg : HasCompactSupport g) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z h : PlaneCoord,
      ‖g (z + h) - g z - fderiv ℝ g z h‖ ≤ M * ‖h‖ ^ 2 := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  have hG_cont : Continuous (fderiv ℝ (fderiv ℝ g)) := h1.continuous_fderiv (by simp)
  have hsub : tsupport (fderiv ℝ (fderiv ℝ g)) ⊆ tsupport g :=
    (tsupport_fderiv_subset ℝ).trans (tsupport_fderiv_subset ℝ)
  obtain ⟨M, hM⟩ := (hsg : IsCompact (tsupport g)).exists_bound_of_continuousOn
    (f := fderiv ℝ (fderiv ℝ g)) hG_cont.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun z h =>
    mvt_second_order (hg.of_le (WithTop.coe_le_coe.mpr le_top)) (le_max_right _ _) (fun u => ?_) z h⟩
  by_cases hu : u ∈ tsupport g
  · exact (hM u hu).trans (le_max_left _ _)
  · have h0 : fderiv ℝ (fderiv ℝ g) u = 0 :=
      image_eq_zero_of_nmem_tsupport (fun hm => hu (hsub hm))
    rw [h0]
    exact ContinuousLinearMap.opNorm_le_bound _ (le_max_right _ _) (fun v => by
      simp only [ContinuousLinearMap.zero_apply]
      exact ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg (le_max_right _ _) (norm_nonneg v)) (fun w => by
          simp only [ContinuousLinearMap.zero_apply, norm_zero]
          exact mul_nonneg (mul_nonneg (le_max_right _ _) (norm_nonneg v)) (norm_nonneg w)))

private lemma dist_sub_sub {Ω : Set PlaneCoord} (T : DistributionOn Ω) {K : Set PlaneCoord}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) {φ₁ φ₂ φ₃ : PlaneCoord → ℂ}
    (h1 : ContDiff ℝ ∞ φ₁) (ht1 : tsupport φ₁ ⊆ K)
    (h2 : ContDiff ℝ ∞ φ₂) (ht2 : tsupport φ₂ ⊆ K)
    (h3 : ContDiff ℝ ∞ φ₃) (ht3 : tsupport φ₃ ⊆ K) :
    T.toFun φ₁ - T.toFun φ₂ - T.toFun φ₃ = T.toFun (fun y => φ₁ y - φ₂ y - φ₃ y) := by
  have hcs1 : HasCompactSupport φ₁ :=
    HasCompactSupport.of_support_subset_isCompact hK ((subset_tsupport _).trans ht1)
  have hcs2 : HasCompactSupport φ₂ :=
    HasCompactSupport.of_support_subset_isCompact hK ((subset_tsupport _).trans ht2)
  have hcs3 : HasCompactSupport φ₃ :=
    HasCompactSupport.of_support_subset_isCompact hK ((subset_tsupport _).trans ht3)
  have ht12 : tsupport (fun y => φ₁ y - φ₂ y) ⊆ K :=
    (tsupport_sub_subset φ₁ φ₂).trans (union_subset ht1 ht2)
  have hcs12 : HasCompactSupport (fun y => φ₁ y - φ₂ y) :=
    HasCompactSupport.of_support_subset_isCompact hK ((subset_tsupport _).trans ht12)
  have h12 := T.map_sub h1 hcs1 (ht1.trans hKΩ) h2 hcs2 (ht2.trans hKΩ)
  have h123 := T.map_sub (h1.sub h2) hcs12 (ht12.trans hKΩ) h3 hcs3 (ht3.trans hKΩ)
  rw [h123, h12]

def distMollLin {Ω : Set PlaneCoord} (T : DistributionOn Ω)
    {ε : ℝ} (hε : 0 < ε) {x : PlaneCoord} (hsub : closedBall x ε ⊆ Ω) : PlaneCoord →ₗ[ℝ] ℂ :=
  let ρ : PlaneCoord → ℂ := fun u => (radMoll ε u : ℂ)
  have hρ : ContDiff ℝ ∞ ρ := Complex.ofRealCLM.contDiff.comp (radMoll_contDiff ε)
  have hcd : ∀ v, ContDiff ℝ ∞ (fun y => fderiv ℝ ρ (x - y) v) := fun v =>
    (ContinuousLinearMap.apply ℝ ℂ v).contDiff.comp
      ((hρ.fderiv_right (by exact_mod_cast le_top)).comp (contDiff_const.sub contDiff_id))
  have hcs : ∀ v, HasCompactSupport (fun y => fderiv ℝ ρ (x - y) v) := fun v =>
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x ε)
      ((subset_tsupport _).trans (tsupport_fderiv_radMoll_sub hε x v))
  have hΩ : ∀ v, tsupport (fun y => fderiv ℝ ρ (x - y) v) ⊆ Ω := fun v =>
    (tsupport_fderiv_radMoll_sub hε x v).trans hsub
  { toFun := fun h => T.toFun (fun y => fderiv ℝ ρ (x - y) h)
    map_add' := fun h₁ h₂ => by
      have heq : (fun y => fderiv ℝ ρ (x - y) (h₁ + h₂)) =
          fun y => fderiv ℝ ρ (x - y) h₁ + fderiv ℝ ρ (x - y) h₂ := funext fun y => map_add _ _ _
      change T.toFun (fun y => fderiv ℝ ρ (x - y) (h₁ + h₂)) = _
      rw [heq]; exact T.map_add _ _ (hcd h₁) (hcs h₁) (hΩ h₁) (hcd h₂) (hcs h₂) (hΩ h₂)
    map_smul' := fun r h => by
      have heq : (fun y => fderiv ℝ ρ (x - y) (r • h)) =
          fun y => (r : ℂ) * fderiv ℝ ρ (x - y) h := funext fun y => by
        rw [ContinuousLinearMap.map_smul, Complex.real_smul]
      change T.toFun (fun y => fderiv ℝ ρ (x - y) (r • h)) = r • _
      rw [heq, T.map_smul (r : ℂ) _ (hcd h) (hcs h) (hΩ h)]; simp [Complex.real_smul] }

set_option maxHeartbeats 400000 in
/-- Differentiating `z ↦ T (radMoll ε (z - ·))` under a distribution `T`. -/
theorem hasFDerivAt_dist_moll {Ω : Set PlaneCoord} (T : DistributionOn Ω)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) {x : PlaneCoord}
    (hball : closedBall x (ε + δ) ⊆ Ω) :
    HasFDerivAt (fun z => T.toFun (fun y => (radMoll ε (z - y) : ℂ)))
      (LinearMap.toContinuousLinearMap
        (distMollLin T hε ((closedBall_subset_closedBall (by linarith)).trans hball))) x := by
  let ρ : PlaneCoord → ℂ := fun u => (radMoll ε u : ℂ)
  have hρ : ContDiff ℝ ∞ ρ := Complex.ofRealCLM.contDiff.comp (radMoll_contDiff ε)
  have hsρ : HasCompactSupport ρ := (radMoll_hasCompactSupport hε).comp_left Complex.ofReal_zero
  obtain ⟨C, hC, hTbd⟩ := T.bound (closedBall x (ε + δ)) (isCompact_closedBall x (ε + δ)) hball
  have hexM : ∀ j ∈ Finset.range (T.order + 1), ∃ M : ℝ, 0 ≤ M ∧ ∀ z h : PlaneCoord,
      ‖iteratedFDeriv ℝ j ρ (z + h) - iteratedFDeriv ℝ j ρ z -
        fderiv ℝ (iteratedFDeriv ℝ j ρ) z h‖ ≤ M * ‖h‖ ^ 2 := fun j _ =>
    mvt_second_order_compact (hρ.iteratedFDeriv_right (by exact_mod_cast le_top))
      (hsρ.iteratedFDeriv j)
  choose M hM_nn hM_bd using hexM
  let Mmax : ℝ := ∑ j ∈ (Finset.range (T.order + 1)).attach, M j.1 j.2
  have hMmax_nn : 0 ≤ Mmax := Finset.sum_nonneg fun j _ => hM_nn j.1 j.2
  have hMmax_ge : ∀ j (hj : j ≤ T.order), M j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) ≤ Mmax := by
    intro j hj
    exact Finset.single_le_sum (fun i _ => hM_nn i.1 i.2)
      (Finset.mem_attach _ ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj)⟩)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.mpr fun c hc => ?_
  let Kconst : ℝ := C * (T.order + 1 : ℝ) * Mmax
  have hKconst : 0 ≤ Kconst := by positivity
  let η : ℝ := min δ (c / (Kconst + 1))
  have hη : 0 < η := lt_min hδ (div_pos hc (by linarith))
  filter_upwards [Metric.ball_mem_nhds (0 : PlaneCoord) hη] with h hh
  have hh_lt : ‖h‖ < η := by simpa [Metric.mem_ball, dist_eq_norm] using hh
  have hh_le_δ : ‖h‖ ≤ δ := (hh_lt.le).trans (min_le_left _ _)
  let φ₁ : PlaneCoord → ℂ := fun y => ρ (x + h - y)
  let φ₂ : PlaneCoord → ℂ := fun y => ρ (x - y)
  let φ₃ : PlaneCoord → ℂ := fun y => fderiv ℝ ρ (x - y) h
  let Δ : PlaneCoord → ℂ := fun y => φ₁ y - φ₂ y - φ₃ y
  have hcd₁ : ContDiff ℝ ∞ φ₁ := hρ.comp (contDiff_const.sub contDiff_id)
  have hcd₂ : ContDiff ℝ ∞ φ₂ := hρ.comp (contDiff_const.sub contDiff_id)
  have hcd₃ : ContDiff ℝ ∞ φ₃ :=
    (ContinuousLinearMap.apply ℝ ℂ h).contDiff.comp
      ((hρ.fderiv_right (by exact_mod_cast le_top)).comp (contDiff_const.sub contDiff_id))
  have hts₁ : tsupport φ₁ ⊆ closedBall x (ε + δ) :=
    (tsupport_radMoll_sub hε (x + h)).trans fun y hy => by
      rw [mem_closedBall, dist_eq_norm] at hy ⊢
      calc ‖y - x‖ = ‖(y - (x + h)) + h‖ := by abel_nf
        _ ≤ ‖y - (x + h)‖ + ‖h‖ := norm_add_le _ _
        _ ≤ ε + δ := add_le_add hy hh_le_δ
  have hts₂ : tsupport φ₂ ⊆ closedBall x (ε + δ) :=
    (tsupport_radMoll_sub hε x).trans (closedBall_subset_closedBall (by linarith))
  have hts₃ : tsupport φ₃ ⊆ closedBall x (ε + δ) :=
    (tsupport_fderiv_radMoll_sub hε x h).trans (closedBall_subset_closedBall (by linarith))
  have hcs₁ : HasCompactSupport φ₁ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x (ε + δ))
      ((subset_tsupport _).trans hts₁)
  have hcs₂ : HasCompactSupport φ₂ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x (ε + δ))
      ((subset_tsupport _).trans hts₂)
  have hcs₃ : HasCompactSupport φ₃ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x (ε + δ))
      ((subset_tsupport _).trans hts₃)
  have hts12_ball : tsupport (fun y => φ₁ y - φ₂ y) ⊆ closedBall x (ε + δ) :=
    (tsupport_sub_subset φ₁ φ₂).trans (union_subset hts₁ hts₂)
  have htsΔ : tsupport Δ ⊆ closedBall x (ε + δ) :=
    (tsupport_sub_subset (fun y => φ₁ y - φ₂ y) φ₃).trans (union_subset hts12_ball hts₃)
  have hcsΔ : HasCompactSupport Δ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x (ε + δ))
      ((subset_tsupport _).trans htsΔ)
  have hcdΔ : ContDiff ℝ ∞ Δ := (hcd₁.sub hcd₂).sub hcd₃
  have hTΔ : T.toFun φ₁ - T.toFun φ₂ - T.toFun φ₃ = T.toFun Δ :=
    dist_sub_sub T (isCompact_closedBall x (ε + δ)) hball hcd₁ hts₁ hcd₂ hts₂ hcd₃ hts₃
  have huni : ∀ j ≤ T.order, ∀ y : PlaneCoord, ‖iteratedFDeriv ℝ j Δ y‖ ≤ Mmax * ‖h‖ ^ 2 := by
    intro j hj y
    have hif1 : iteratedFDeriv ℝ j φ₁ y = (-1 : ℝ) ^ j • iteratedFDeriv ℝ j ρ (x + h - y) :=
      iteratedFDeriv_comp_const_sub hρ (x + h) j y
    have hif2 : iteratedFDeriv ℝ j φ₂ y = (-1 : ℝ) ^ j • iteratedFDeriv ℝ j ρ (x - y) :=
      iteratedFDeriv_comp_const_sub hρ x j y
    have hif3 : iteratedFDeriv ℝ j φ₃ y = (-1 : ℝ) ^ j • fderiv ℝ (iteratedFDeriv ℝ j ρ) (x - y) h := by
      have hcd_fd : ContDiff ℝ ∞ (fun u => fderiv ℝ ρ u h) :=
        (ContinuousLinearMap.apply ℝ ℂ h).contDiff.comp (hρ.fderiv_right (by exact_mod_cast le_top))
      rw [iteratedFDeriv_comp_const_sub hcd_fd x j y, iteratedFDeriv_fderiv_apply hρ h j (x - y)]
    have hifΔ : iteratedFDeriv ℝ j Δ y =
        (-1 : ℝ) ^ j • (iteratedFDeriv ℝ j ρ ((x - y) + h) - iteratedFDeriv ℝ j ρ (x - y) -
          fderiv ℝ (iteratedFDeriv ℝ j ρ) (x - y) h) := by
      have hsub1 : iteratedFDeriv ℝ j (fun w => φ₁ w - φ₂ w) y =
          iteratedFDeriv ℝ j φ₁ y - iteratedFDeriv ℝ j φ₂ y :=
        iteratedFDeriv_sub_apply' (hcd₁.of_le (by exact_mod_cast le_top))
          (hcd₂.of_le (by exact_mod_cast le_top))
      have hsub2 : iteratedFDeriv ℝ j Δ y =
          iteratedFDeriv ℝ j (fun w => φ₁ w - φ₂ w) y - iteratedFDeriv ℝ j φ₃ y :=
        iteratedFDeriv_sub_apply' ((hcd₁.sub hcd₂).of_le (by exact_mod_cast le_top))
          (hcd₃.of_le (by exact_mod_cast le_top))
      rw [hsub2, hsub1, hif1, hif2, hif3]
      have hxy : x + h - y = (x - y) + h := by abel
      rw [hxy, ← smul_sub, ← smul_sub]
    rw [hifΔ, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    have hmemj : j ∈ Finset.range (T.order + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
    calc ‖iteratedFDeriv ℝ j ρ ((x - y) + h) - iteratedFDeriv ℝ j ρ (x - y) -
            fderiv ℝ (iteratedFDeriv ℝ j ρ) (x - y) h‖
        ≤ M j hmemj * ‖h‖ ^ 2 := hM_bd j hmemj (x - y) h
      _ ≤ Mmax * ‖h‖ ^ 2 := mul_le_mul_of_nonneg_right (hMmax_ge j hj) (sq_nonneg _)
  have hnorm : ‖T.toFun Δ‖ ≤ Kconst * ‖h‖ ^ 2 := by
    have hle := T.norm_le_of_uniform hC (hTbd Δ hcdΔ hcsΔ htsΔ) huni
    calc ‖T.toFun Δ‖ ≤ C * (T.order + 1 : ℝ) * (Mmax * ‖h‖ ^ 2) := hle
      _ = Kconst * ‖h‖ ^ 2 := by simp only [Kconst]; ring
  change ‖T.toFun φ₁ - T.toFun φ₂ - T.toFun φ₃‖ ≤ c * ‖h‖
  rw [hTΔ]
  calc ‖T.toFun Δ‖ ≤ Kconst * ‖h‖ ^ 2 := hnorm
    _ = (Kconst * ‖h‖) * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := by
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg h)
      have hh_c : ‖h‖ ≤ c / (Kconst + 1) := (hh_lt.le).trans (min_le_right _ _)
      have hpos : (0 : ℝ) < Kconst + 1 := by linarith
      calc Kconst * ‖h‖ ≤ Kconst * (c / (Kconst + 1)) := mul_le_mul_of_nonneg_left hh_c hKconst
        _ ≤ (Kconst + 1) * (c / (Kconst + 1)) :=
          mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hc.le hpos.le)
        _ = c := mul_div_cancel₀ c hpos.ne'

end ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison
end
