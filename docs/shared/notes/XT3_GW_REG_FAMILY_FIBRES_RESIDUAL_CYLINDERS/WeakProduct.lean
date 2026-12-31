import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Return.WeakLeibniz
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small.WeakJetSmooth
import ImplicitAtlas.Impl.Full.EL.SobolevChartEmbedding.Mollifier

/-!
# `C¹` Weak Product Rule via Mollification

Proves `chartWeakDeriv_mul_c1`: weak product rule
`∂_d (α · f) = (∂_d α) · f + α · (∂_d f)`
for `α ∈ C¹(U)` and weakly differentiable `f` on an open set `U ⊆ PlaneCoord`.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter MeasureTheory Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.Mollifier
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Return
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Cylinders

set_option maxHeartbeats 1500000

private lemma mollify_uniform_on_compact {U K : Set PlaneCoord} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) {h : PlaneCoord → ℝ} (hh : ContinuousOn h U) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      (∀ ε ∈ Ioo 0 ε₀, ∀ x ∈ K, closedBall x (ε * molRadius) ⊆ goodSet U ε) ∧
      ∀ η : ℝ, 0 < η → ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ ≤ ε₀ ∧
        ∀ ε ∈ Ioo 0 ε₁, ∀ x ∈ K, |mollify U ε h x - h x| ≤ η := by
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨M, hM⟩ := hK.isBounded.subset_closedBall 0
  have hM' : ∀ x ∈ K, ‖x‖ ≤ max M 0 := fun x hx =>
    le_trans (by simpa using hM hx) (le_max_left _ _)
  have hR := molRadius_pos
  have hden : 0 < max M 0 + δ := add_pos_of_nonneg_of_pos (le_max_right _ _) hδ
  let ε₀ : ℝ := min (δ / (4 * molRadius)) (min (δ / 2) (max M 0 + δ)⁻¹)
  have hε₀ : 0 < ε₀ := lt_min (by positivity) (lt_min (by positivity) (inv_pos.2 hden))
  have hgood : ∀ ε ∈ Ioo 0 ε₀, ∀ x ∈ K, closedBall x (ε * molRadius) ⊆ goodSet U ε := by
    intro ε hε x hx y hy
    have h1 : ε < δ / (4 * molRadius) := lt_of_lt_of_le hε.2 (min_le_left _ _)
    have h2 : ε < δ / 2 := lt_of_lt_of_le hε.2 ((min_le_right _ _).trans (min_le_left _ _))
    have h3 : ε < (max M 0 + δ)⁻¹ :=
      lt_of_lt_of_le hε.2 ((min_le_right _ _).trans (min_le_right _ _))
    have h1' : ε * molRadius < δ / 4 := by
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * molRadius)] at h1
      linarith
    have hyx : dist y x ≤ ε * molRadius := mem_closedBall.mp hy
    refine ⟨?_, fun z hz => ?_⟩
    · have h4 : max M 0 + δ < ε⁻¹ := (lt_inv_comm₀ hε.1 hden).1 h3
      have h5 : ‖y‖ ≤ ‖x‖ + dist y x := by
        rw [dist_eq_norm]; exact norm_le_norm_add_norm_sub' y x
      have := hM' x hx
      linarith
    · have h4 : δ < dist z x := by
        by_contra hcon
        exact hz (hsub (mem_cthickening_of_dist_le z x _ _ hx (not_lt.1 hcon)))
      have := dist_triangle z y x
      rw [dist_comm z y] at this
      linarith
  refine ⟨ε₀, hε₀, hgood, fun η hη => ?_⟩
  let K' : Set PlaneCoord := cthickening (δ / 2) K
  have hK'_sub : K' ⊆ U := (cthickening_mono (by linarith : δ / 2 ≤ δ) K).trans hsub
  have hK'_cpt : IsCompact K' := by
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : PlaneCoord) (max M 0 + δ))
      isClosed_cthickening ?_
    intro y hy
    rw [mem_closedBall, dist_zero_right]
    have hth : y ∈ thickening δ K :=
      lt_of_le_of_lt (Metric.mem_cthickening_iff.mp hy)
        ((ENNReal.ofReal_lt_ofReal_iff hδ).mpr (by linarith))
    obtain ⟨x, hx, hxy⟩ := Metric.mem_thickening_iff.mp hth
    have h5 : ‖y‖ ≤ ‖x‖ + dist y x := by
      rw [dist_eq_norm]; exact norm_le_norm_add_norm_sub' y x
    have := hM' x hx
    linarith
  have huc := hK'_cpt.uniformContinuousOn_of_continuous (hh.mono hK'_sub)
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨ρ, hρ, huc'⟩ := huc η hη
  let ε₁ : ℝ := min ε₀ (min (ρ / (2 * molRadius)) (δ / (4 * molRadius)))
  have hε₁ : 0 < ε₁ := lt_min hε₀ (lt_min (by positivity) (by positivity))
  refine ⟨ε₁, hε₁, min_le_left _ _, fun ε hε x hx => ?_⟩
  have hε_in : ε ∈ Ioo 0 ε₀ := ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩
  have hε_ρ : ε * molRadius < ρ := by
    have hlt : ε < ρ / (2 * molRadius) :=
      lt_of_lt_of_le hε.2 ((min_le_right _ _).trans (min_le_left _ _))
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * molRadius)] at hlt
    linarith
  have hε_δ : ε * molRadius ≤ δ / 2 := by
    have hlt : ε < δ / (4 * molRadius) :=
      lt_of_lt_of_le hε.2 ((min_le_right _ _).trans (min_le_right _ _))
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * molRadius)] at hlt
    linarith
  have hli : LocallyIntegrableOn h U volume := hh.locallyIntegrableOn hU.measurableSet
  have hint1 : Integrable (fun t => (goodSet U ε).indicator h t * mollKer ε (x - t)) volume := by
    have hgi : Integrable ((goodSet U ε).indicator h) volume := integrable_good hε.1 hli
    obtain ⟨B, hB⟩ := (mollKer_compactSupport hε.1).exists_bound_of_continuous (mollKer_continuous ε)
    refine hgi.norm.const_mul B |>.mono' ?_ ?_
    · exact hgi.aestronglyMeasurable.mul
        ((mollKer_continuous ε).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    · exact Eventually.of_forall fun t => by
        rw [norm_mul]
        calc ‖(goodSet U ε).indicator h t‖ * ‖mollKer ε (x - t)‖
            ≤ ‖(goodSet U ε).indicator h t‖ * B :=
              mul_le_mul_of_nonneg_left (hB (x - t)) (norm_nonneg _)
          _ = B * ‖(goodSet U ε).indicator h t‖ := mul_comm _ _
  have hint2 : Integrable (fun t => h x * mollKer ε (x - t)) volume :=
    ((mollKer_integrable hε.1).comp_sub_left x).const_mul (h x)
  have heq : mollify U ε h x - h x =
      ∫ t, ((goodSet U ε).indicator h t - h x) * mollKer ε (x - t) := by
    rw [mollify]
    have hsub_int : (∫ t in goodSet U ε, h t * mollKer ε (x - t)) - h x =
        (∫ t, (goodSet U ε).indicator h t * mollKer ε (x - t)) -
          ∫ t, h x * mollKer ε (x - t) := by
      congr 1
      · rw [← integral_indicator (isClosed_goodSet U ε).measurableSet]
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        by_cases ht : t ∈ goodSet U ε <;> simp [ht]
      · rw [integral_mul_left, mollKer_integral_sub hε.1, mul_one]
    rw [hsub_int, ← integral_sub hint1 hint2]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    ring
  rw [heq, ← Real.norm_eq_abs]
  have hb : ‖∫ t, ((goodSet U ε).indicator h t - h x) * mollKer ε (x - t)‖ ≤
      ∫ t, η * mollKer ε (x - t) := by
    refine norm_integral_le_of_norm_le (((mollKer_integrable hε.1).comp_sub_left x).const_mul η)
      (Eventually.of_forall fun t => ?_)
    rw [norm_mul, Real.norm_of_nonneg (mollKer_nonneg _ _)]
    by_cases ht : ε * molRadius < ‖x - t‖
    · rw [image_eq_zero_of_nmem_tsupport (mollKer_eq_zero hε.1 ht), mul_zero, mul_zero]
    · refine mul_le_mul_of_nonneg_right ?_ (mollKer_nonneg _ _)
      have htx : dist t x ≤ ε * molRadius := by
        rw [dist_comm, dist_eq_norm]; exact not_lt.1 ht
      have ht_good : t ∈ goodSet U ε := hgood ε hε_in x hx (mem_closedBall.mpr htx)
      have ht_K' : t ∈ K' := mem_cthickening_of_dist_le t x _ _ hx (htx.trans hε_δ)
      have hx_K' : x ∈ K' := self_subset_cthickening _ hx
      rw [indicator_of_mem ht_good, Real.norm_eq_abs]
      exact (huc' t ht_K' x hx_K' (lt_of_le_of_lt htx hε_ρ)).le
  calc ‖∫ t, ((goodSet U ε).indicator h t - h x) * mollKer ε (x - t)‖
      ≤ ∫ t, η * mollKer ε (x - t) := hb
    _ = η := by rw [integral_mul_left, mollKer_integral_sub hε.1, mul_one]

/-- Weak product rule when the multiplier `α` is only `C¹` on an open set `U`. -/
theorem chartWeakDeriv_mul_c1 {U : Set PlaneCoord} (hU : IsOpen U) {d : Fin 2}
    {α f g : PlaneCoord → ℝ} (hα : ContDiffOn ℝ 1 α U)
    (hfg : chartWeakDeriv U (planeDir d) f g) :
    chartWeakDeriv U (planeDir d) (fun x => α x * f x)
      (fun x => fderiv ℝ α x (planeDir d) * f x + α x * g x) := by
  have hdα : ContinuousOn (fun x => fderiv ℝ α x (planeDir d)) U :=
    (hα.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  have hloc_mul : ∀ {β F : PlaneCoord → ℝ}, ContinuousOn β U →
      LocallyIntegrableOn F U volume → LocallyIntegrableOn (fun x => β x * F x) U volume := by
    intro β F hβ hF x hx
    obtain ⟨r, hr, hbr⟩ := Metric.isOpen_iff.mp hU x hx
    have hK : IsCompact (closedBall x (r / 2)) := isCompact_closedBall x (r / 2)
    have hKU : closedBall x (r / 2) ⊆ U := (closedBall_subset_ball (by linarith)).trans hbr
    refine ⟨closedBall x (r / 2), nhdsWithin_le_nhds (closedBall_mem_nhds x (by linarith)), ?_⟩
    have hFi : IntegrableOn F (closedBall x (r / 2)) volume :=
      (hF.mono_set hKU).integrableOn_isCompact hK
    simpa [mul_comm] using
      hFi.mul_continuousOn_of_subset (hβ.mono hKU) measurableSet_closedBall hK Subset.rfl
  refine ⟨hloc_mul hα.continuousOn hfg.1,
    (hloc_mul hdα hfg.1).add (hloc_mul hα.continuousOn hfg.2.1), fun φ hφ => ?_⟩
  let K : Set PlaneCoord := tsupport φ
  have hK : IsCompact K := hφ.2.1
  have hKU : K ⊆ U := hφ.2.2
  have hwdα : chartWeakDeriv U (planeDir d) α (fun x => fderiv ℝ α x (planeDir d)) :=
    chartWeakDeriv_of_contDiffOn hU hα d
  obtain ⟨ε₀, hε₀, hgood, hunif_α⟩ := mollify_uniform_on_compact hU hK hKU hα.continuousOn
  obtain ⟨_, _, _, hunif_dα⟩ := mollify_uniform_on_compact hU hK hKU hdα
  have hφc : Continuous φ := (hφ.1 0).continuous
  have hdφc : Continuous (fun x => fderiv ℝ φ x (planeDir d)) :=
    ((hφ.1 1).continuous_fderiv le_rfl).clm_apply continuous_const
  obtain ⟨Bφ, hBφ⟩ := hK.exists_bound_of_continuousOn hφc.continuousOn
  obtain ⟨Bdφ, hBdφ⟩ := hK.exists_bound_of_continuousOn hdφc.continuousOn
  have hBφ_nn : 0 ≤ max Bφ 0 := le_max_right _ _
  have hBdφ_nn : 0 ≤ max Bdφ 0 := le_max_right _ _
  have hfK : IntegrableOn f K volume := (hfg.1.mono_set hKU).integrableOn_isCompact hK
  have hgK : IntegrableOn g K volume := (hfg.2.1.mono_set hKU).integrableOn_isCompact hK
  have hts_dφ : tsupport (fun x => fderiv ℝ φ x (planeDir d)) ⊆ K := by
    refine closure_minimal (fun x hx => ?_) isClosed_closure
    by_contra hnot
    have hev : φ =ᶠ[𝓝 x] 0 := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnot] with y hy
      exact image_eq_zero_of_nmem_tsupport hy
    have : fderiv ℝ φ x = 0 := by rw [hev.fderiv_eq]; exact (hasFDerivAt_const (0 : ℝ) x).fderiv
    exact hx (by simp [this])
  have hzero_off : ∀ x ∉ K, φ x = 0 ∧ fderiv ℝ φ x (planeDir d) = 0 := fun x hx =>
    ⟨image_eq_zero_of_nmem_tsupport hx,
      image_eq_zero_of_nmem_tsupport (f := fun x => fderiv ℝ φ x (planeDir d))
        (fun h => hx (hts_dφ h))⟩
  have hset_eq : ∀ {F : PlaneCoord → ℝ}, (∀ x ∉ K, F x = 0) →
      (∫ x in U, F x) = ∫ x in K, F x := by
    intro F hF
    rw [← integral_indicator hU.measurableSet, ← integral_indicator hK.isClosed.measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ K
    · rw [indicator_of_mem (hKU hx), indicator_of_mem hx]
    · rw [indicator_of_not_mem hx]
      by_cases hxU : x ∈ U
      · rw [indicator_of_mem hxU, hF x hx]
      · rw [indicator_of_not_mem hxU]
  let LHS : ℝ := ∫ x in U, (α x * f x) * fderiv ℝ φ x (planeDir d)
  let RHS : ℝ := -(∫ x in U, (fderiv ℝ α x (planeDir d) * f x + α x * g x) * φ x)
  suffices hdiff : ∀ δ' : ℝ, 0 < δ' → |LHS - RHS| ≤ δ' by
    by_contra hne
    have hpos : 0 < |LHS - RHS| := abs_pos.mpr (sub_ne_zero.mpr hne)
    linarith [hdiff (|LHS - RHS| / 2) (half_pos hpos)]
  intro δ' hδ'
  let If : ℝ := ∫ x in K, |f x|
  let Ig : ℝ := ∫ x in K, |g x|
  have hIf_nn : 0 ≤ If := integral_nonneg fun _ => abs_nonneg _
  have hIg_nn : 0 ≤ Ig := integral_nonneg fun _ => abs_nonneg _
  let M : ℝ := (max Bdφ 0 * If + max Bφ 0 * If + max Bφ 0 * Ig) + 1
  have hM_pos : 0 < M := by positivity
  let η : ℝ := δ' / M
  have hη : 0 < η := div_pos hδ' hM_pos
  obtain ⟨ε₁, hε₁, hε₁_le, hα_unif⟩ := hunif_α η hη
  obtain ⟨ε₂, hε₂, _, hdα_unif⟩ := hunif_dα η hη
  let ε : ℝ := min ε₁ ε₂ / 2
  have hε_pos : 0 < ε := half_pos (lt_min hε₁ hε₂)
  have hε_in1 : ε ∈ Ioo 0 ε₁ :=
    ⟨hε_pos, lt_of_lt_of_le (half_lt_self (lt_min hε₁ hε₂)) (min_le_left _ _)⟩
  have hε_in2 : ε ∈ Ioo 0 ε₂ :=
    ⟨hε_pos, lt_of_lt_of_le (half_lt_self (lt_min hε₁ hε₂)) (min_le_right _ _)⟩
  have hε_in0 : ε ∈ Ioo 0 ε₀ := ⟨hε_pos, lt_of_lt_of_le hε_in1.2 hε₁_le⟩
  let αε : PlaneCoord → ℝ := mollify U ε α
  have hα_li : LocallyIntegrableOn α U volume := hα.continuousOn.locallyIntegrableOn hU.measurableSet
  have hsm := chartWeakDeriv_mul_smooth hU
    (contDiff_infty.mpr fun m => mollify_contDiff U hU ε hε_pos α hα_li m).contDiffOn hfg
  have hstep := hsm.2.2 φ hφ
  have hderiv_eq : ∀ x ∈ K, fderiv ℝ αε x (planeDir d) =
      mollify U ε (fun y => fderiv ℝ α y (planeDir d)) x := fun x hx =>
    mollify_deriv_step hU hε_pos hwdα (hgood ε hε_in0 x hx)
  have hL_diff : |LHS - ∫ x in U, (αε x * f x) * fderiv ℝ φ x (planeDir d)| ≤
      η * (max Bdφ 0 * If) := by
    rw [show LHS = ∫ x in K, (α x * f x) * fderiv ℝ φ x (planeDir d) from
      hset_eq fun x hx => by simp [(hzero_off x hx).2]]
    rw [hset_eq (F := fun x => (αε x * f x) * fderiv ℝ φ x (planeDir d)) fun x hx => by
      simp [(hzero_off x hx).2]]
    have hi1 : IntegrableOn (fun x => (α x * f x) * fderiv ℝ φ x (planeDir d)) K volume := by
      have hcont : ContinuousOn (fun x => α x * fderiv ℝ φ x (planeDir d)) K :=
        (hα.continuousOn.mono hKU).mul hdφc.continuousOn
      simpa [mul_comm, mul_assoc, mul_left_comm] using
        hfK.mul_continuousOn_of_subset hcont hK.isClosed.measurableSet hK Subset.rfl
    have hi2 : IntegrableOn (fun x => (αε x * f x) * fderiv ℝ φ x (planeDir d)) K volume := by
      have hαεc : Continuous αε := (mollify_contDiff U hU ε hε_pos α hα_li 0).continuous
      have hcont : ContinuousOn (fun x => αε x * fderiv ℝ φ x (planeDir d)) K :=
        hαεc.continuousOn.mul hdφc.continuousOn
      simpa [mul_comm, mul_assoc, mul_left_comm] using
        hfK.mul_continuousOn_of_subset hcont hK.isClosed.measurableSet hK Subset.rfl
    rw [← integral_sub hi1 hi2, ← Real.norm_eq_abs]
    have hdom : IntegrableOn (fun x => η * max Bdφ 0 * |f x|) K volume :=
      (hfK.norm.const_mul (η * max Bdφ 0)).congr
        (Eventually.of_forall fun x => by simp [Real.norm_eq_abs])
    calc ‖∫ x in K, ((α x * f x) * fderiv ℝ φ x (planeDir d) -
            (αε x * f x) * fderiv ℝ φ x (planeDir d))‖
        ≤ ∫ x in K, η * max Bdφ 0 * |f x| := by
          refine norm_integral_le_of_norm_le hdom ?_
          filter_upwards [ae_restrict_mem hK.isClosed.measurableSet] with x hx
          have hfact : (α x * f x) * fderiv ℝ φ x (planeDir d) -
              (αε x * f x) * fderiv ℝ φ x (planeDir d) =
              (α x - αε x) * fderiv ℝ φ x (planeDir d) * f x := by ring
          rw [hfact, Real.norm_eq_abs, abs_mul, abs_mul]
          have h1 : |α x - αε x| ≤ η := by
            rw [abs_sub_comm]; exact hα_unif ε hε_in1 x hx
          have h2 : |fderiv ℝ φ x (planeDir d)| ≤ max Bdφ 0 :=
            le_trans (by simpa [Real.norm_eq_abs] using hBdφ x hx) (le_max_left _ _)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul h1 h2 (abs_nonneg _) hη.le) (abs_nonneg _)
      _ = η * (max Bdφ 0 * If) := by
          rw [integral_mul_left]; dsimp only [If]; ring
  have hR_diff : |RHS - -(∫ x in U, (fderiv ℝ αε x (planeDir d) * f x + αε x * g x) * φ x)| ≤
      η * (max Bφ 0 * If + max Bφ 0 * Ig) := by
    rw [show RHS = -(∫ x in K, (fderiv ℝ α x (planeDir d) * f x + α x * g x) * φ x) from
      congrArg Neg.neg (hset_eq fun x hx => by simp [(hzero_off x hx).1])]
    rw [hset_eq (F := fun x => (fderiv ℝ αε x (planeDir d) * f x + αε x * g x) * φ x) fun x hx => by
      simp [(hzero_off x hx).1]]
    rw [sub_neg_eq_add, add_comm, ← sub_eq_add_neg, abs_sub_comm]
    have hαε_c1 : ContDiff ℝ 1 αε := mollify_contDiff U hU ε hε_pos α hα_li 1
    have hi1 : IntegrableOn (fun x => (fderiv ℝ α x (planeDir d) * f x + α x * g x) * φ x) K volume := by
      have ha : IntegrableOn (fun x => (fderiv ℝ α x (planeDir d) * φ x) * f x) K volume := by
        simpa [mul_comm, mul_assoc, mul_left_comm] using
          hfK.mul_continuousOn_of_subset ((hdα.mono hKU).mul hφc.continuousOn)
            hK.isClosed.measurableSet hK Subset.rfl
      have hb : IntegrableOn (fun x => (α x * φ x) * g x) K volume := by
        simpa [mul_comm, mul_assoc, mul_left_comm] using
          hgK.mul_continuousOn_of_subset ((hα.continuousOn.mono hKU).mul hφc.continuousOn)
            hK.isClosed.measurableSet hK Subset.rfl
      exact (ha.add hb).congr (Eventually.of_forall fun x => by dsimp only [Pi.add_apply]; ring)
    have hi2 : IntegrableOn (fun x => (fderiv ℝ αε x (planeDir d) * f x + αε x * g x) * φ x) K volume := by
      have hdαεc : Continuous (fun x => fderiv ℝ αε x (planeDir d)) :=
        (hαε_c1.continuous_fderiv le_rfl).clm_apply continuous_const
      have ha : IntegrableOn (fun x => (fderiv ℝ αε x (planeDir d) * φ x) * f x) K volume := by
        simpa [mul_comm, mul_assoc, mul_left_comm] using
          hfK.mul_continuousOn_of_subset (hdαεc.continuousOn.mul hφc.continuousOn)
            hK.isClosed.measurableSet hK Subset.rfl
      have hb : IntegrableOn (fun x => (αε x * φ x) * g x) K volume := by
        simpa [mul_comm, mul_assoc, mul_left_comm] using
          hgK.mul_continuousOn_of_subset (hαε_c1.continuous.continuousOn.mul hφc.continuousOn)
            hK.isClosed.measurableSet hK Subset.rfl
      exact (ha.add hb).congr (Eventually.of_forall fun x => by dsimp only [Pi.add_apply]; ring)
    rw [← integral_sub hi1 hi2, ← Real.norm_eq_abs]
    have hdom : IntegrableOn (fun x => η * max Bφ 0 * |f x| + η * max Bφ 0 * |g x|) K volume :=
      ((hfK.norm.const_mul (η * max Bφ 0)).congr
        (Eventually.of_forall fun x => by simp [Real.norm_eq_abs])).add
        ((hgK.norm.const_mul (η * max Bφ 0)).congr
          (Eventually.of_forall fun x => by simp [Real.norm_eq_abs]))
    calc ‖∫ x in K, ((fderiv ℝ α x (planeDir d) * f x + α x * g x) * φ x -
            (fderiv ℝ αε x (planeDir d) * f x + αε x * g x) * φ x)‖
        ≤ ∫ x in K, (η * max Bφ 0 * |f x| + η * max Bφ 0 * |g x|) := by
          refine norm_integral_le_of_norm_le hdom ?_
          filter_upwards [ae_restrict_mem hK.isClosed.measurableSet] with x hx
          have hfact : (fderiv ℝ α x (planeDir d) * f x + α x * g x) * φ x -
              (fderiv ℝ αε x (planeDir d) * f x + αε x * g x) * φ x =
              (fderiv ℝ α x (planeDir d) - fderiv ℝ αε x (planeDir d)) * φ x * f x +
              (α x - αε x) * φ x * g x := by ring
          rw [hfact, Real.norm_eq_abs]
          have h1 : |fderiv ℝ α x (planeDir d) - fderiv ℝ αε x (planeDir d)| ≤ η := by
            rw [hderiv_eq x hx, abs_sub_comm]; exact hdα_unif ε hε_in2 x hx
          have h2 : |α x - αε x| ≤ η := by
            rw [abs_sub_comm]; exact hα_unif ε hε_in1 x hx
          have h3 : |φ x| ≤ max Bφ 0 :=
            le_trans (by simpa [Real.norm_eq_abs] using hBφ x hx) (le_max_left _ _)
          calc |(fderiv ℝ α x (planeDir d) - fderiv ℝ αε x (planeDir d)) * φ x * f x +
                (α x - αε x) * φ x * g x|
              ≤ |(fderiv ℝ α x (planeDir d) - fderiv ℝ αε x (planeDir d)) * φ x * f x| +
                |(α x - αε x) * φ x * g x| := abs_add_le _ _
            _ = |fderiv ℝ α x (planeDir d) - fderiv ℝ αε x (planeDir d)| * |φ x| * |f x| +
                |α x - αε x| * |φ x| * |g x| := by simp only [abs_mul]
            _ ≤ η * max Bφ 0 * |f x| + η * max Bφ 0 * |g x| :=
                add_le_add
                  (mul_le_mul_of_nonneg_right (mul_le_mul h1 h3 (abs_nonneg _) hη.le) (abs_nonneg _))
                  (mul_le_mul_of_nonneg_right (mul_le_mul h2 h3 (abs_nonneg _) hη.le) (abs_nonneg _))
      _ = η * (max Bφ 0 * If + max Bφ 0 * Ig) := by
          have hi_f : IntegrableOn (fun x => η * max Bφ 0 * |f x|) K volume :=
            (hfK.norm.const_mul (η * max Bφ 0)).congr
              (Eventually.of_forall fun x => by simp [Real.norm_eq_abs])
          have hi_g : IntegrableOn (fun x => η * max Bφ 0 * |g x|) K volume :=
            (hgK.norm.const_mul (η * max Bφ 0)).congr
              (Eventually.of_forall fun x => by simp [Real.norm_eq_abs])
          rw [integral_add hi_f hi_g, integral_mul_left, integral_mul_left]
          dsimp only [If, Ig]; ring
  have htri : |LHS - RHS| ≤
      |LHS - ∫ x in U, (αε x * f x) * fderiv ℝ φ x (planeDir d)| +
      |RHS - -(∫ x in U, (fderiv ℝ αε x (planeDir d) * f x + αε x * g x) * φ x)| := by
    have hsplit : LHS - RHS =
        (LHS - ∫ x in U, (αε x * f x) * fderiv ℝ φ x (planeDir d)) -
        (RHS - -(∫ x in U, (fderiv ℝ αε x (planeDir d) * f x + αε x * g x) * φ x)) := by
      linarith
    rw [hsplit]
    exact abs_sub _ _
  have hsum : η * (max Bdφ 0 * If) + η * (max Bφ 0 * If + max Bφ 0 * Ig) ≤ δ' := by
    have hle : max Bdφ 0 * If + (max Bφ 0 * If + max Bφ 0 * Ig) ≤ M := by
      dsimp only [M]; linarith
    calc η * (max Bdφ 0 * If) + η * (max Bφ 0 * If + max Bφ 0 * Ig)
        = η * (max Bdφ 0 * If + (max Bφ 0 * If + max Bφ 0 * Ig)) := by ring
      _ ≤ η * M := mul_le_mul_of_nonneg_left hle hη.le
      _ = δ' := div_mul_cancel₀ δ' hM_pos.ne'
  linarith

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Cylinders
