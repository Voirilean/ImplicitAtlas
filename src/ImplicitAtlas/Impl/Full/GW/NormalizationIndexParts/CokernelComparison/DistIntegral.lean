import Mathlib
import ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison.Mollifier
import ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison.DistBasic
import ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison.DistDeriv
import ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison.RiemannGrid

/-!
# Commutation of distributions with parameter integrals against radial mollifiers
-/

noncomputable section
open MeasureTheory Filter Metric Set ImplicitAtlas.Full.EL
open scoped Topology ContDiff BigOperators Convolution Pointwise

namespace ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison

private lemma iteratedFDeriv_finset_sum_apply {ι : Type*} {s : Finset ι}
    {f : ι → PlaneCoord → ℂ} {j : ℕ} (hf : ∀ i ∈ s, ContDiff ℝ j (f i)) (y : PlaneCoord) :
    iteratedFDeriv ℝ j (fun u => ∑ i ∈ s, f i u) y = ∑ i ∈ s, iteratedFDeriv ℝ j (f i) y := by
  classical
  induction s using Finset.induction with
  | empty =>
    cases j with
    | zero => ext; simp [iteratedFDeriv_zero_apply]
    | succ k => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]
  | @insert a s ha ih =>
    have hfa : ContDiff ℝ j (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : ContDiff ℝ j (fun u => ∑ i ∈ s, f i u) :=
      ContDiff.sum fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfun : (fun u => ∑ i ∈ insert a s, f i u) = f a + fun u => ∑ i ∈ s, f i u := by
      funext u; exact Finset.sum_insert ha
    rw [hfun, iteratedFDeriv_add_apply hfa hfs, Finset.sum_insert ha,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma unif_cont_smul_iteratedFDeriv {g ρ : PlaneCoord → ℂ}
    (hg : Continuous g) (hgs : HasCompactSupport g)
    (hρ : ContDiff ℝ ∞ ρ) (hρs : HasCompactSupport ρ)
    (j : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ x₁ x₂ y : PlaneCoord, dist x₁ x₂ < δ →
      ‖g x₁ • iteratedFDeriv ℝ j ρ (y - x₁) - g x₂ • iteratedFDeriv ℝ j ρ (y - x₂)‖ ≤ η := by
  let D : PlaneCoord → ContinuousMultilinearMap ℝ (fun _ : Fin j => PlaneCoord) ℂ :=
    iteratedFDeriv ℝ j ρ
  have hD_cont : Continuous D := hρ.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)
  have hD_cs : HasCompactSupport D :=
    HasCompactSupport.of_support_subset_isCompact hρs
      ((subset_tsupport D).trans (tsupport_iteratedFDeriv_subset j))
  obtain ⟨Mg, hMg⟩ := (hgs : IsCompact (tsupport g)).exists_bound_of_continuousOn
    (f := g) hg.continuousOn
  obtain ⟨MD, hMD⟩ := (hD_cs : IsCompact (tsupport D)).exists_bound_of_continuousOn
    (f := D) hD_cont.continuousOn
  let Bg : ℝ := max Mg 0 + 1
  let BD : ℝ := max MD 0 + 1
  have hBg : 0 < Bg := by positivity
  have hBD : 0 < BD := by positivity
  have hg_bd : ∀ x, ‖g x‖ ≤ Bg := fun x => by
    by_cases hx : x ∈ tsupport g
    · exact (hMg x hx).trans (by simp [Bg]; linarith [le_max_left Mg 0])
    · rw [image_eq_zero_of_nmem_tsupport hx, norm_zero]; exact hBg.le
  have hD_bd : ∀ z, ‖D z‖ ≤ BD := fun z => by
    by_cases hz : z ∈ tsupport D
    · exact (hMD z hz).trans (by simp [BD]; linarith [le_max_left MD 0])
    · rw [image_eq_zero_of_nmem_tsupport hz]
      exact ContinuousMultilinearMap.opNorm_le_bound hBD.le fun m => by
        simp [mul_nonneg hBD.le (Finset.prod_nonneg fun i _ => norm_nonneg (m i))]
  have hsmul_le : ∀ (c : ℂ) (M : ContinuousMultilinearMap ℝ (fun _ : Fin j => PlaneCoord) ℂ),
      ‖c • M‖ ≤ ‖c‖ * ‖M‖ := fun c M =>
    ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg (norm_nonneg c) (norm_nonneg M)) fun m => by
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left (M.le_opNorm m) (norm_nonneg c)
  obtain ⟨δg, hδg, huc_g⟩ := Metric.uniformContinuous_iff.mp
    (hgs.uniformContinuous_of_continuous hg) (η / (2 * BD)) (by positivity)
  obtain ⟨δD, hδD, huc_D⟩ := Metric.uniformContinuous_iff.mp
    (hD_cs.uniformContinuous_of_continuous hD_cont) (η / (2 * Bg)) (by positivity)
  refine ⟨min δg δD, lt_min hδg hδD, fun x₁ x₂ y hdist => ?_⟩
  have hsplit : g x₁ • D (y - x₁) - g x₂ • D (y - x₂) =
      (g x₁ - g x₂) • D (y - x₁) + g x₂ • (D (y - x₁) - D (y - x₂)) := by
    ext m; simp only [ContinuousMultilinearMap.sub_apply, ContinuousMultilinearMap.add_apply,
      ContinuousMultilinearMap.smul_apply, smul_eq_mul]; ring
  have hdist_sub : dist (y - x₁) (y - x₂) < δD := by
    have : dist (y - x₁) (y - x₂) = dist x₁ x₂ := by
      simp only [dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev]
    rw [this]; exact hdist.trans_le (min_le_right _ _)
  have h1 : ‖(g x₁ - g x₂) • D (y - x₁)‖ ≤ η / 2 := by
    calc ‖(g x₁ - g x₂) • D (y - x₁)‖
        ≤ ‖g x₁ - g x₂‖ * ‖D (y - x₁)‖ := hsmul_le _ _
      _ ≤ (η / (2 * BD)) * BD := mul_le_mul
          (by simpa [dist_eq_norm] using (huc_g (hdist.trans_le (min_le_left _ _))).le)
          (hD_bd _) (norm_nonneg _) (by positivity)
      _ = η / 2 := by field_simp; ring
  have h2 : ‖g x₂ • (D (y - x₁) - D (y - x₂))‖ ≤ η / 2 := by
    calc ‖g x₂ • (D (y - x₁) - D (y - x₂))‖
        ≤ ‖g x₂‖ * ‖D (y - x₁) - D (y - x₂)‖ := hsmul_le _ _
      _ ≤ Bg * (η / (2 * Bg)) := mul_le_mul (hg_bd _)
          (by simpa [dist_eq_norm] using (huc_D hdist_sub).le)
          (norm_nonneg _) hBg.le
      _ = η / 2 := by field_simp; ring
  rw [hsplit]
  linarith [norm_add_le ((g x₁ - g x₂) • D (y - x₁)) (g x₂ • (D (y - x₁) - D (y - x₂)))]

private lemma closedBall_add_subset_open {Ω : Set PlaneCoord} (hΩ_open : IsOpen Ω)
    {x₀ : PlaneCoord} {ε : ℝ} (hε : 0 < ε) (hsub : closedBall x₀ ε ⊆ Ω) :
    ∃ δ > 0, closedBall x₀ (ε + δ) ⊆ Ω := by
  obtain ⟨δ, hδ, hthick⟩ := (isCompact_closedBall x₀ ε).exists_thickening_subset_open hΩ_open hsub
  refine ⟨δ / 2, by positivity, fun z hz => hthick ?_⟩
  rw [mem_thickening_iff]
  by_cases hle : dist z x₀ ≤ ε
  · exact ⟨z, hle, by simp [hδ]⟩
  · push_neg at hle
    have hpos : 0 < ‖z - x₀‖ := by rw [← dist_eq_norm]; linarith
    let w : PlaneCoord := x₀ + (ε / ‖z - x₀‖) • (z - x₀)
    refine ⟨w, ?_, ?_⟩
    · simp only [mem_closedBall, dist_eq_norm, w, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity : 0 ≤ ε / ‖z - x₀‖)]
      rw [div_mul_cancel₀ _ hpos.ne']
    · simp only [dist_eq_norm, w]
      have hzw : z - (x₀ + (ε / ‖z - x₀‖) • (z - x₀)) = (1 - ε / ‖z - x₀‖) • (z - x₀) := by
        rw [sub_smul, one_smul]; abel
      rw [hzw, norm_smul,
        Real.norm_of_nonneg (by rw [sub_nonneg, div_le_one hpos]; linarith [dist_eq_norm z x₀]),
        sub_mul, one_mul, div_mul_cancel₀ _ hpos.ne']
      have hzle : ‖z - x₀‖ ≤ ε + δ / 2 := by simpa [mem_closedBall, dist_eq_norm] using hz
      linarith

set_option maxHeartbeats 400000 in
/-- A distribution commutes with integration against a continuous compactly supported kernel. -/
theorem dist_integral_comm {Ω : Set PlaneCoord} (hΩ_open : IsOpen Ω) (T : DistributionOn Ω)
    {ε : ℝ} (hε : 0 < ε) {g : PlaneCoord → ℂ}
    (hg : Continuous g) (hgs : HasCompactSupport g)
    (hΩ : ∀ x ∈ tsupport g, closedBall x ε ⊆ Ω) :
    T.toFun (fun y => ∫ x : PlaneCoord, g x * (radMoll ε (x - y) : ℂ)) =
    ∫ x : PlaneCoord, g x * T.toFun (fun y => (radMoll ε (x - y) : ℂ)) := by
  classical
  let φ : PlaneCoord → ℂ := fun y => ∫ x : PlaneCoord, g x * (radMoll ε (x - y) : ℂ)
  let H : PlaneCoord → ℂ := fun x => T.toFun (fun y => (radMoll ε (x - y) : ℂ))
  let F : PlaneCoord → ℂ := fun x => g x * H x
  let ρ : PlaneCoord → ℂ := fun z => (radMoll ε z : ℂ)
  have hρ : ContDiff ℝ ∞ ρ := Complex.ofRealCLM.contDiff.comp (radMoll_contDiff ε)
  have hρs : HasCompactSupport ρ := (radMoll_hasCompactSupport hε).comp_left Complex.ofReal_zero
  obtain ⟨R₀, hR₀⟩ := hgs.isBounded.subset_closedBall 0
  let R : ℝ := max R₀ 0 + 1
  have hR : 0 < R := by positivity
  have htsupp_box : tsupport g ⊆ box2D R := by
    intro x hx
    have hnorm : ‖x‖ ≤ R₀ := by simpa [mem_closedBall_zero_iff] using hR₀ hx
    have hsq : (x 0) ^ 2 + (x 1) ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
      simp [Real.norm_eq_abs]
    have h0 : |x 0| ≤ R₀ := by
      rw [← Real.sqrt_sq_eq_abs]
      exact (Real.sqrt_le_sqrt (show (x 0) ^ 2 ≤ (x 0) ^ 2 + (x 1) ^ 2 by linarith [sq_nonneg (x 1)])).trans
        (by rw [hsq, Real.sqrt_sq (norm_nonneg x)]; exact hnorm)
    have h1 : |x 1| ≤ R₀ := by
      rw [← Real.sqrt_sq_eq_abs]
      exact (Real.sqrt_le_sqrt (show (x 1) ^ 2 ≤ (x 0) ^ 2 + (x 1) ^ 2 by linarith [sq_nonneg (x 0)])).trans
        (by rw [hsq, Real.sqrt_sq (norm_nonneg x)]; exact hnorm)
    have hlt : R₀ < R := by simp [R]; linarith [le_max_left R₀ 0]
    exact ⟨⟨by linarith [(abs_le.mp h0).1], by linarith [(abs_le.mp h0).2]⟩,
           ⟨by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h1).2]⟩⟩
  let K : Set PlaneCoord := tsupport g + closedBall (0 : PlaneCoord) ε
  have hK_comp : IsCompact K := IsCompact.add hgs (isCompact_closedBall (0 : PlaneCoord) ε)
  have hK_sub : K ⊆ Ω := by
    rintro y ⟨x, hx, z, hz, rfl⟩
    exact hΩ x hx (by simpa [mem_closedBall, dist_eq_norm] using hz)
  have hφ_cd : ContDiff ℝ ∞ φ := by
    have hconv : φ = g ⋆[ContinuousLinearMap.lsmul ℝ ℂ, volume] ρ := by
      funext y; rw [convolution_def]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, ρ]
      rw [← radMoll_symm ε (x - y), neg_sub]
    rw [hconv]
    exact hρs.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℂ) hg.locallyIntegrable hρ
  have hφ_supp : tsupport φ ⊆ K := by
    refine closure_minimal (fun y hy => ?_) hK_comp.isClosed
    by_contra hyK; apply hy
    change (∫ x, g x * (radMoll ε (x - y) : ℂ)) = 0
    refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
    by_cases hxg : x ∈ tsupport g
    · have hgt : ε < ‖x - y‖ := by
        by_contra hle; push_neg at hle
        exact hyK ⟨x, hxg, y - x, by simpa [mem_closedBall_zero_iff, norm_sub_rev] using hle,
          add_sub_cancel x y⟩
      have h0 : radMoll ε (x - y) = 0 := by
        by_contra hne
        have := radMoll_tsupport hε (subset_tsupport _ hne)
        simp only [mem_closedBall_zero_iff] at this; linarith
      simp [h0]
    · simp [image_eq_zero_of_nmem_tsupport hxg]
  have hφ_cs : HasCompactSupport φ := HasCompactSupport.of_support_subset_isCompact hK_comp
    ((subset_tsupport φ).trans hφ_supp)
  have hF_cont : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro x₀
    by_cases hx₀ : x₀ ∈ tsupport g
    · obtain ⟨δ, hδ, hball⟩ := closedBall_add_subset_open hΩ_open hε (hΩ x₀ hx₀)
      exact hg.continuousAt.mul (hasFDerivAt_dist_moll T hε hδ hball).continuousAt
    · have hEv : F =ᶠ[𝓝 x₀] 0 := by
        filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hx₀] with x hx
        simp [F, image_eq_zero_of_nmem_tsupport hx]
      exact continuousAt_const.congr hEv.symm
  have hF_cs : HasCompactSupport F := hgs.mul_right
  have hF_int : Integrable F := hF_cont.integrable_of_hasCompactSupport hF_cs
  have hF_unif : UniformContinuous F := hF_cs.uniformContinuous_of_continuous hF_cont
  have hF_box : ∀ x, x ∉ box2D R → F x = 0 := fun x hx => by
    simp [F, image_eq_zero_of_nmem_tsupport (fun h => hx (htsupp_box h))]
  obtain ⟨C, hC, hTbd⟩ := T.bound K hK_comp hK_sub
  refine eq_of_forall_dist_le fun τ hτ => ?_
  rw [dist_eq_norm]
  let C' : ℝ := C * (T.order + 1 : ℝ) * (2 * R) ^ 2 + (2 * R) ^ 2 + 1
  have hC' : 0 < C' := by positivity
  let η : ℝ := τ / C'
  have hη : 0 < η := by positivity
  obtain ⟨δF, hδF, hF_uc⟩ := Metric.uniformContinuous_iff.mp hF_unif η hη
  have hG_uc : ∀ j ∈ Finset.range (T.order + 1), ∃ δ > 0, ∀ x₁ x₂ y : PlaneCoord,
      dist x₁ x₂ < δ →
      ‖g x₁ • iteratedFDeriv ℝ j ρ (y - x₁) - g x₂ • iteratedFDeriv ℝ j ρ (y - x₂)‖ ≤ η :=
    fun j _ => unif_cont_smul_iteratedFDeriv hg hgs hρ hρs j hη
  choose δG hδG_pos hδG_bd using hG_uc
  let δ₀ : ℝ := min δF ((Finset.range (T.order + 1)).attach.inf' (by simp) fun j => δG j.1 j.2)
  have hδ₀ : 0 < δ₀ := lt_min hδF ((Finset.lt_inf'_iff _).mpr fun j _ => hδG_pos j.1 j.2)
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (Real.sqrt 2 * (2 * R) / δ₀)
  have hN : 0 < N := by
    by_contra h0; push_neg at h0
    have hN0 : N = 0 := Nat.eq_zero_of_le_zero h0
    rw [hN0, Nat.cast_zero] at hN_gt
    have : 0 < Real.sqrt 2 * (2 * R) / δ₀ := by positivity
    linarith
  have hstep : Real.sqrt 2 * (2 * R / N) < δ₀ := by
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    rw [mul_div_assoc', div_lt_iff₀ hNpos]
    linarith [(div_lt_iff₀ hδ₀).mp hN_gt]
  let h : ℝ := 2 * R / N
  let sN : Finset (Fin N × Fin N) := Finset.univ.filter (fun p => g (pt2D R N p.1 p.2) ≠ 0)
  let SN : PlaneCoord → ℂ := fun y =>
    ∑ p ∈ sN, ((h ^ 2 : ℂ) * g (pt2D R N p.1 p.2)) * (radMoll ε (pt2D R N p.1 p.2 - y) : ℂ)
  have hSN_cd : ContDiff ℝ ∞ SN := ContDiff.sum fun p _ =>
    contDiff_const.mul (hρ.comp (contDiff_const.sub contDiff_id))
  have hSN_term_supp : ∀ p ∈ sN,
      tsupport (fun y => ((h ^ 2 : ℂ) * g (pt2D R N p.1 p.2)) *
        (radMoll ε (pt2D R N p.1 p.2 - y) : ℂ)) ⊆ K := by
    intro p hp
    have hpg : pt2D R N p.1 p.2 ∈ tsupport g := subset_tsupport g (Finset.mem_filter.mp hp).2
    refine (tsupport_mul_subset_right.trans (tsupport_radMoll_sub hε (pt2D R N p.1 p.2))).trans ?_
    intro y hy
    exact ⟨pt2D R N p.1 p.2, hpg, y - pt2D R N p.1 p.2,
      by simpa [mem_closedBall, dist_eq_norm] using hy, add_sub_cancel _ y⟩
  have hSN_supp : tsupport SN ⊆ K := by
    refine closure_minimal (fun y hy => ?_) hK_comp.isClosed
    by_contra hyK; apply hy
    refine Finset.sum_eq_zero fun p hp =>
      image_eq_zero_of_nmem_tsupport
        (f := fun u => ((h ^ 2 : ℂ) * g (pt2D R N p.1 p.2)) * (radMoll ε (pt2D R N p.1 p.2 - u) : ℂ))
        (fun hmem => hyK (hSN_term_supp p hp hmem))
  have hSN_cs : HasCompactSupport SN :=
    HasCompactSupport.of_support_subset_isCompact hK_comp ((subset_tsupport SN).trans hSN_supp)
  have hT_SN : T.toFun SN = ∑ p : Fin N × Fin N, (h ^ 2 : ℝ) • F (pt2D R N p.1 p.2) := by
    rw [T.map_sum sN
      (fun p y => ((h ^ 2 : ℂ) * g (pt2D R N p.1 p.2)) * (radMoll ε (pt2D R N p.1 p.2 - y) : ℂ))
      (fun p _ => contDiff_const.mul (hρ.comp (contDiff_const.sub contDiff_id)))
      (fun p hp => HasCompactSupport.of_support_subset_isCompact hK_comp
        ((subset_tsupport _).trans (hSN_term_supp p hp)))
      (fun p hp => (hSN_term_supp p hp).trans hK_sub)]
    have hterm : ∀ p ∈ sN,
        T.toFun (fun y => ((h ^ 2 : ℂ) * g (pt2D R N p.1 p.2)) *
          (radMoll ε (pt2D R N p.1 p.2 - y) : ℂ)) = (h ^ 2 : ℝ) • F (pt2D R N p.1 p.2) := by
      intro p hp
      have hpg : pt2D R N p.1 p.2 ∈ tsupport g := subset_tsupport g (Finset.mem_filter.mp hp).2
      rw [T.map_smul ((h ^ 2 : ℂ) * g (pt2D R N p.1 p.2))
        (fun y => (radMoll ε (pt2D R N p.1 p.2 - y) : ℂ))
        (hρ.comp (contDiff_const.sub contDiff_id))
        (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ ε)
          ((subset_tsupport _).trans (tsupport_radMoll_sub hε _)))
        ((tsupport_radMoll_sub hε _).trans (hΩ _ hpg))]
      simp only [F, H, Complex.real_smul]; push_cast; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_subset (Finset.filter_subset _ _)]
    intro p _ hp
    have hg0 : g (pt2D R N p.1 p.2) = 0 := by
      by_contra hne; exact hp (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hne⟩)
    simp [F, hg0]
  have h1 : ‖T.toFun φ - T.toFun SN‖ ≤ C * (T.order + 1 : ℝ) * ((2 * R) ^ 2 * η) := by
    rw [← T.map_sub hφ_cd hφ_cs (hφ_supp.trans hK_sub) hSN_cd hSN_cs (hSN_supp.trans hK_sub)]
    have hsub_supp : tsupport (fun y => φ y - SN y) ⊆ K :=
      (tsupport_sub_subset φ SN).trans (union_subset hφ_supp hSN_supp)
    have hsub_cs : HasCompactSupport (fun y => φ y - SN y) :=
      HasCompactSupport.of_support_subset_isCompact hK_comp ((subset_tsupport _).trans hsub_supp)
    refine T.norm_le_of_uniform hC (hTbd _ (hφ_cd.sub hSN_cd) hsub_cs hsub_supp) fun j hj y => ?_
    have hiter_sub : iteratedFDeriv ℝ j (fun u => φ u - SN u) y =
        iteratedFDeriv ℝ j φ y - iteratedFDeriv ℝ j SN y :=
      iteratedFDeriv_sub_apply' (hφ_cd.of_le (WithTop.coe_le_coe.mpr le_top))
        (hSN_cd.of_le (WithTop.coe_le_coe.mpr le_top))
    rw [hiter_sub, iteratedFDeriv_moll_conv_left hε hg hgs j y]
    have hSN_iter : iteratedFDeriv ℝ j SN y =
        ∑ p : Fin N × Fin N, (h ^ 2 : ℝ) •
          (g (pt2D R N p.1 p.2) • iteratedFDeriv ℝ j ρ (y - pt2D R N p.1 p.2)) := by
      have hSN_eq : SN = fun u => ∑ p ∈ sN, ((h ^ 2 : ℂ) * g (pt2D R N p.1 p.2)) •
          ρ (u - pt2D R N p.1 p.2) := by
        funext u; refine Finset.sum_congr rfl fun p _ => ?_
        simp only [smul_eq_mul, ρ]; rw [← radMoll_symm ε (pt2D R N p.1 p.2 - u), neg_sub]
      rw [hSN_eq, iteratedFDeriv_finset_sum_apply (s := sN)
        (f := fun (p : Fin N × Fin N) u => ((h ^ 2 : ℂ) * g (pt2D R N p.1 p.2)) • ρ (u - pt2D R N p.1 p.2))
        (fun p _ => by
          dsimp only
          have hcd_p : ContDiff ℝ ∞ (fun u => ρ (u - pt2D R N p.1 p.2)) :=
            hρ.comp (contDiff_id.sub contDiff_const)
          exact ((contDiff_const (c := (h ^ 2 : ℂ) * g (pt2D R N p.1 p.2)) : ContDiff ℝ ∞ _).mul
            hcd_p).of_le (WithTop.coe_le_coe.mpr le_top))]
      have hterm' : ∀ p ∈ sN,
          iteratedFDeriv ℝ j (fun u => ((h ^ 2 : ℂ) * g (pt2D R N p.1 p.2)) •
            ρ (u - pt2D R N p.1 p.2)) y =
            (h ^ 2 : ℝ) • (g (pt2D R N p.1 p.2) • iteratedFDeriv ℝ j ρ (y - pt2D R N p.1 p.2)) := by
        intro p _
        have hcd_p : ContDiffAt ℝ j (fun u => ρ (u - pt2D R N p.1 p.2)) y :=
          ((hρ.comp (contDiff_id.sub contDiff_const) : ContDiff ℝ ∞ (fun u => ρ (u - pt2D R N p.1 p.2))).contDiffAt.of_le
            (WithTop.coe_le_coe.mpr le_top))
        change iteratedFDeriv ℝ j
          (((h ^ 2 : ℂ) * g (pt2D R N p.1 p.2)) • fun u => ρ (u - pt2D R N p.1 p.2)) y = _
        rw [iteratedFDeriv_const_smul_apply hcd_p, iteratedFDeriv_comp_sub, mul_smul,
          ← algebraMap_smul ℂ (h ^ 2)]
        norm_cast
      rw [Finset.sum_congr rfl hterm', Finset.sum_subset (Finset.filter_subset _ _)]
      intro p _ hp
      have hg0 : g (pt2D R N p.1 p.2) = 0 := by
        by_contra hne; exact hp (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hne⟩)
      simp [hg0]
    rw [hSN_iter]
    have hGj_int : Integrable (fun x => g x • iteratedFDeriv ℝ j ρ (y - x)) :=
      (hg.smul ((hρ.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)).comp
        (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport hgs.smul_right
    refine riemann_sum_error hR hN hGj_int
      (fun x hx => by simp [image_eq_zero_of_nmem_tsupport (fun hm => hx (htsupp_box hm))])
      hη.le fun p x hx => ?_
    have hmem : j ∈ Finset.range (T.order + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
    have hdist : dist x (pt2D R N p.1 p.2) < δG j hmem :=
      (dist_pt2D_le hR hN hx).trans_lt
        (hstep.trans_le ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_attach _ ⟨j, hmem⟩))))
    exact hδG_bd j hmem x (pt2D R N p.1 p.2) y hdist
  have h2 : ‖T.toFun SN - ∫ x, F x‖ ≤ (2 * R) ^ 2 * η := by
    rw [norm_sub_rev, hT_SN]
    refine riemann_sum_error hR hN hF_int hF_box hη.le fun p x hx =>
      (hF_uc ((dist_pt2D_le hR hN hx).trans_lt (hstep.trans_le (min_le_left _ _)))).le
  calc ‖T.toFun φ - ∫ x, F x‖
      = ‖(T.toFun φ - T.toFun SN) + (T.toFun SN - ∫ x, F x)‖ := by ring_nf
    _ ≤ ‖T.toFun φ - T.toFun SN‖ + ‖T.toFun SN - ∫ x, F x‖ := norm_add_le _ _
    _ ≤ C * (T.order + 1 : ℝ) * ((2 * R) ^ 2 * η) + (2 * R) ^ 2 * η := add_le_add h1 h2
    _ ≤ τ := by
        have hEq : C * (T.order + 1 : ℝ) * ((2 * R) ^ 2 * η) + (2 * R) ^ 2 * η =
            (C * (T.order + 1 : ℝ) * (2 * R) ^ 2 + (2 * R) ^ 2) * η := by ring
        rw [hEq]
        calc (C * (T.order + 1 : ℝ) * (2 * R) ^ 2 + (2 * R) ^ 2) * η
            ≤ C' * η := mul_le_mul_of_nonneg_right (by simp [C']) hη.le
          _ = τ := mul_div_cancel₀ τ hC'.ne'

end ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison
end
