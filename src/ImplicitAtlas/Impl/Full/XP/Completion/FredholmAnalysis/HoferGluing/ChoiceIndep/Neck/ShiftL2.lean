import ImplicitAtlas.Specs.Full.EL.FloerWeightedMaps
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels.Series
import ImplicitAtlas.Impl.Full.EL.SobolevChartEmbedding.Mollifier

/-!
# `L²`, local `W^{k,2}`, and weighted tail shift continuity

Provides the five shift-continuity theorems shared across `StageContinuity`, `StabContinuity`,
and `GramContinuity`:
1. `tendsto_eLpNorm_translate`: `eLpNorm (fun y => f (y + c) - f y) 2 volume → 0` as `c → 0` for
   `f ∈ L²(PlaneCoord, E)`.
2. `tendsto_eLpNorm_restrict_translate`: local `L²` shift continuity on a relatively compact
   open subset `V` of `U`.
3. `tendsto_chartSobolevENorm_translate`: local `W^{k,2}` shift continuity on a relatively compact
   open subset `V` of `U`.
4. `tendsto_weighted_tail_translate`: weighted `W^{k,2,δ}` tail shift continuity in the axial
   direction `s`.
5. `tendsto_strip_L2_translate`: axial shift continuity in `L²([0, 1) × ℝ; E)`.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 800000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Neck

open MeasureTheory Set Filter Topology Metric
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open scoped ENNReal NNReal

/-- The fundamental period strip `[0, 1) × ℝ` in `PlaneCoord`. -/
def periodStrip : Set PlaneCoord := {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 < 1}

theorem measurableSet_periodStrip : MeasurableSet periodStrip := by
  have h0 : Measurable (fun y : PlaneCoord => y 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.measurable
  have heq : periodStrip = (fun y : PlaneCoord => y 0) ⁻¹' Set.Ico 0 1 := by
    ext y; simp [periodStrip, Set.mem_Ico]
  rw [heq]
  exact measurableSet_Ico.preimage h0

theorem measurableSet_endPeriod' (N : ℝ) : MeasurableSet (endPeriod N) := by
  have h0 : Measurable (fun y : PlaneCoord => y 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.measurable
  have h1 : Measurable (fun y : PlaneCoord => y 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.measurable
  have heq : endPeriod N =
      ((fun y : PlaneCoord => y 0) ⁻¹' Set.Ico 0 1) ∩
      ((fun y : PlaneCoord => y 1) ⁻¹' Set.Ici N) := by
    ext y; simp [endPeriod, Set.mem_Ico, Set.mem_Ici, and_assoc]
  rw [heq]
  exact (measurableSet_Ico.preimage h0).inter (measurableSet_Ici.preimage h1)

/-! ### 1. Global `L²` translation continuity -/

private theorem mem_cthickening_of_add_mem {K : Set PlaneCoord} {y c : PlaneCoord}
    (hc : ‖c‖ < 1) (h : y + c ∈ K) : y ∈ cthickening (1 : ℝ) K := by
  rw [Metric.mem_cthickening_iff]
  have h1 : EMetric.infEdist y K ≤ edist y (y + c) := EMetric.infEdist_le_edist_of_mem h
  have h2 : edist y (y + c) = ENNReal.ofReal ‖c‖ := by
    rw [edist_dist, dist_eq_norm, show y - (y + c) = -c by abel, norm_neg]
  exact h1.trans (by rw [h2]; exact ENNReal.ofReal_le_ofReal hc.le)

theorem tendsto_eLpNorm_translate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : PlaneCoord → E} (hf : Memℒp f 2 volume) :
    Tendsto (fun c : PlaneCoord => eLpNorm (fun y => f (y + c) - f y) 2 volume) (𝓝 0) (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  have hη3 : η / 3 ≠ 0 := (ENNReal.div_pos hη.ne' (by norm_num)).ne'
  have h2top : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  obtain ⟨φ, hφc, hφf, hφ, hφL⟩ := hf.exists_hasCompactSupport_eLpNorm_sub_le h2top hη3
  set S : Set PlaneCoord := cthickening (1 : ℝ) (tsupport φ) with hS
  have hSc : IsCompact S := hφc.isCompact.cthickening
  have hSm : MeasurableSet S := isClosed_cthickening.measurableSet
  set cS : ℝ≥0∞ := (volume S) ^ (1 / (2 : ℝ)) with hcS
  have hcS_ne : cS ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) hSc.measure_lt_top.ne).ne
  obtain ⟨d, hd, hdc⟩ := ENNReal.exists_nnreal_pos_mul_lt hcS_ne hη3
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.1
    (hφc.uniformContinuous_of_continuous hφ) (d : ℝ) (by exact_mod_cast hd)
  have hmem : Metric.ball (0 : PlaneCoord) (min δ 1) ∈ 𝓝 (0 : PlaneCoord) :=
    Metric.ball_mem_nhds 0 (lt_min hδ one_pos)
  filter_upwards [hmem] with c hc
  rw [Metric.mem_ball, dist_zero_right] at hc
  have hcδ : ‖c‖ < δ := lt_of_lt_of_le hc (min_le_left _ _)
  have hc1 : ‖c‖ < 1 := lt_of_lt_of_le hc (min_le_right _ _)
  have hf_shift : AEStronglyMeasurable (fun y => f (y + c)) volume :=
    hf.1.comp_measurePreserving (measurePreserving_add_right volume c)
  have hφ_shift : AEStronglyMeasurable (fun y => φ (y + c)) volume :=
    hφL.1.comp_measurePreserving (measurePreserving_add_right volume c)
  have h1 : eLpNorm (fun y => f (y + c) - φ (y + c)) 2 volume ≤ η / 3 := by
    have hcomp : eLpNorm (fun y => (f - φ) (y + c)) 2 volume = eLpNorm (f - φ) 2 volume :=
      eLpNorm_comp_measurePreserving (hf.1.sub hφL.1) (measurePreserving_add_right volume c)
    change eLpNorm (fun y => (f - φ) (y + c)) 2 volume ≤ η / 3
    rw [hcomp]
    exact hφf
  have h3 : eLpNorm (fun y => φ y - f y) 2 volume ≤ η / 3 := by
    have hneg : eLpNorm (fun y => -(f y - φ y)) 2 volume = eLpNorm (f - φ) 2 volume :=
      eLpNorm_neg (f - φ) 2 volume
    have heq : (fun y => φ y - f y) = fun y => -(f y - φ y) := by
      funext y; abel
    rw [heq, hneg]
    exact hφf
  have h2 : eLpNorm (fun y => φ (y + c) - φ y) 2 volume ≤ η / 3 := by
    have hsupp : ∀ y, y ∉ S → φ (y + c) - φ y = 0 := by
      intro y hy
      have h1_not : y ∉ tsupport φ := fun h => hy (Metric.self_subset_cthickening (δ := (1 : ℝ)) _ h)
      have h2_not : y + c ∉ tsupport φ := fun h => hy (mem_cthickening_of_add_mem hc1 h)
      rw [image_eq_zero_of_nmem_tsupport h2_not, image_eq_zero_of_nmem_tsupport h1_not, sub_self]
    have hpw : ∀ y : PlaneCoord,
        ‖φ (y + c) - φ y‖ ≤ ‖S.indicator (fun _ : PlaneCoord => (d : ℝ)) y‖ := by
      intro y
      by_cases hy : y ∈ S
      · rw [Set.indicator_of_mem hy, Real.norm_of_nonneg (NNReal.coe_nonneg d)]
        have hd_lt : dist (y + c) y < δ := by
          rw [dist_eq_norm, add_sub_cancel_left]
          exact hcδ
        rw [← dist_eq_norm]
        exact (huc hd_lt).le
      · rw [Set.indicator_of_not_mem hy, hsupp y hy, norm_zero, norm_zero]
    have hind : eLpNorm (S.indicator (fun _ : PlaneCoord => (d : ℝ))) 2 volume =
        (d : ℝ≥0∞) * cS := by
      rw [eLpNorm_indicator_const hSm (by norm_num) h2top]
      simp [cS, enorm_eq_nnnorm]
    exact ((eLpNorm_mono_ae (Eventually.of_forall hpw)).trans_eq hind).trans hdc.le
  have hsplit : (fun y => f (y + c) - f y) =
      (fun y => (f (y + c) - φ (y + c)) + ((φ (y + c) - φ y) + (φ y - f y))) := by
    funext y; abel
  rw [hsplit]
  have htri1 := eLpNorm_add_le (hf_shift.sub hφ_shift)
    ((hφ_shift.sub hφL.1).add (hφL.1.sub hf.1)) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have htri2 := eLpNorm_add_le (hφ_shift.sub hφL.1) (hφL.1.sub hf.1) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have htot := htri1.trans (add_le_add h1 (htri2.trans (add_le_add h2 h3)))
  have hsum3 : η / 3 + (η / 3 + η / 3) = η := by
    rw [← add_assoc, ← ENNReal.add_div, ← ENNReal.add_div]
    have h3 : η + η + η = η * 3 := by ring
    rw [h3, ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)]
  exact htot.trans_eq hsum3

/-! ### 2. Local `L²` shift continuity on relatively compact subsets -/

theorem tendsto_eLpNorm_restrict_translate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U V : Set PlaneCoord} (hU : IsOpen U) (hV : IsOpen V)
    (hVc : IsCompact (closure V)) (hVU : closure V ⊆ U)
    {f : PlaneCoord → E} (hf : Memℒp f 2 (volume.restrict U)) :
    Tendsto (fun c : PlaneCoord => eLpNorm (fun y => f (y + c) - f y) 2 (volume.restrict V))
      (𝓝 0) (𝓝 0) := by
  have hG : Memℒp (U.indicator f) 2 volume :=
    (memℒp_indicator_iff_restrict hU.measurableSet).2 hf
  obtain ⟨r, hr, hshift_mem⟩ : ∃ r : ℝ, 0 < r ∧
      ∀ y ∈ closure V, ∀ c : PlaneCoord, ‖c‖ < r → y + c ∈ U := by
    obtain ⟨r, hr, hsub⟩ := hVc.exists_thickening_subset_open hU hVU
    refine ⟨r, hr, fun y hy c hc => hsub ?_⟩
    exact Metric.mem_thickening_iff.2 ⟨y, hy, by rwa [dist_eq_norm, add_sub_cancel_left]⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_eLpNorm_translate hG) (Eventually.of_forall fun _ => zero_le _) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : PlaneCoord) hr] with c hc
  rw [Metric.mem_ball, dist_zero_right] at hc
  have hae : ∀ᵐ y ∂(volume.restrict V),
      f (y + c) - f y = U.indicator f (y + c) - U.indicator f y := by
    filter_upwards [ae_restrict_mem hV.measurableSet] with y hy
    have hyU : y ∈ U := hVU (subset_closure hy)
    have hycU : y + c ∈ U := hshift_mem y (subset_closure hy) c hc
    rw [Set.indicator_of_mem hycU, Set.indicator_of_mem hyU]
  exact (eLpNorm_congr_ae hae).le.trans (eLpNorm_mono_measure _ Measure.restrict_le_self)

/-! ### 3. Weak-derivative translation and local `W^{k,2}` shift continuity -/

private theorem locallyIntegrableOn_translate' {U : Set PlaneCoord} (c : PlaneCoord)
    {f : PlaneCoord → ℝ} (hf : LocallyIntegrableOn f ((· + c) '' U) volume) :
    LocallyIntegrableOn (fun y => f (y + c)) U volume := by
  intro x hx
  obtain ⟨t, ht, hint⟩ := hf (x + c) ⟨x, hx, rfl⟩
  refine ⟨(· + c) ⁻¹' t, ?_, ?_⟩
  · exact (continuous_add_right c).continuousWithinAt.tendsto_nhdsWithin (mapsTo_image _ _) ht
  · exact (measurePreserving_add_right volume c).integrableOn_comp_preimage
      (measurableEmbedding_addRight c) |>.mpr hint

private theorem isChartTestFunction_sub' {U : Set PlaneCoord} (c : PlaneCoord)
    {φ : PlaneCoord → ℝ} (hφ : IsChartTestFunction U φ) :
    IsChartTestFunction ((· + c) '' U) (fun x => φ (x - c)) := by
  refine ⟨fun m => (hφ.1 m).comp (contDiff_id.sub contDiff_const),
    hφ.2.1.comp_homeomorph (Homeomorph.subRight c), fun x hx => ?_⟩
  have htsupp : tsupport (fun z => φ (z - c)) = (Homeomorph.subRight c) ⁻¹' tsupport φ := by
    simp only [tsupport, (Homeomorph.subRight c).preimage_closure]
    rfl
  rw [htsupp] at hx
  exact ⟨x - c, hφ.2.2 hx, sub_add_cancel x c⟩

private theorem fderiv_sub_right' (φ : PlaneCoord → ℝ) (c y : PlaneCoord) :
    fderiv ℝ (fun x => φ (x - c)) (y + c) = fderiv ℝ φ y := by
  by_cases hd : DifferentiableAt ℝ φ y
  · have hsub : HasFDerivAt (fun x : PlaneCoord => x - c)
        (ContinuousLinearMap.id ℝ PlaneCoord) (y + c) :=
      (hasFDerivAt_id (𝕜 := ℝ) (y + c)).sub_const c
    have hd' : HasFDerivAt φ (fderiv ℝ φ y) ((y + c) - c) := by
      simpa only [add_sub_cancel_right] using hd.hasFDerivAt
    simpa only [ContinuousLinearMap.comp_id] using (hd'.comp (y + c) hsub).fderiv
  · have hnd : ¬ DifferentiableAt ℝ (fun x => φ (x - c)) (y + c) := by
      intro h
      apply hd
      have hadd : DifferentiableAt ℝ (fun z : PlaneCoord => z + c) y :=
        (hasFDerivAt_id (𝕜 := ℝ) y |>.add_const c).differentiableAt
      have h2 : DifferentiableAt ℝ ((fun x => φ (x - c)) ∘ (fun z => z + c)) y :=
        h.comp y hadd
      have heq : ((fun x => φ (x - c)) ∘ (fun z => z + c)) = φ := by
        funext z; simp [Function.comp]
      rwa [heq] at h2
    rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hnd]

private theorem map_restrict_add_right' (U : Set PlaneCoord) (c : PlaneCoord) :
    Measure.map (· + c) (volume.restrict U) = volume.restrict ((· + c) '' U) := by
  ext s hs
  rw [Measure.map_apply (measurable_add_const c) hs,
    Measure.restrict_apply (measurable_add_const c hs),
    Measure.restrict_apply hs, ← measure_preimage_add_right volume c (s ∩ (· + c) '' U)]
  congr 1; ext y; simp

theorem chartWeakDeriv_translate' {U : Set PlaneCoord} (c v : PlaneCoord)
    {f g : PlaneCoord → ℝ} (h : chartWeakDeriv ((· + c) '' U) v f g) :
    chartWeakDeriv U v (fun y => f (y + c)) (fun y => g (y + c)) := by
  refine ⟨locallyIntegrableOn_translate' c h.1, locallyIntegrableOn_translate' c h.2.1, fun φ hφ => ?_⟩
  let ψ : PlaneCoord → ℝ := fun x => φ (x - c)
  have hψ : IsChartTestFunction ((· + c) '' U) ψ := isChartTestFunction_sub' c hφ
  have hmp := measurePreserving_add_right (volume : Measure PlaneCoord) c
  have hemb := measurableEmbedding_addRight c
  have hpre : (· + c) ⁻¹' ((· + c) '' U) = U := by ext y; simp
  have hL : (∫ y in U, f (y + c) * (fderiv ℝ φ y) v) =
      ∫ x in (· + c) '' U, f x * (fderiv ℝ ψ x) v := by
    rw [← hmp.setIntegral_preimage_emb hemb (fun x => f x * (fderiv ℝ ψ x) v) ((· + c) '' U), hpre]
    congr 1; funext y; simp only [ψ, fderiv_sub_right']
  have hR : (∫ y in U, g (y + c) * φ y) = ∫ x in (· + c) '' U, g x * ψ x := by
    rw [← hmp.setIntegral_preimage_emb hemb (fun x => g x * ψ x) ((· + c) '' U), hpre]
    congr 1; funext y; simp only [ψ, add_sub_cancel_right]
  rw [hL, hR]
  exact h.2.2 ψ hψ

theorem chartWeakDerivWord_translate' {U : Set PlaneCoord} (c : PlaneCoord) :
    ∀ (w : List PlaneCoord) {f g : PlaneCoord → ℝ},
      chartWeakDerivWord ((· + c) '' U) w f g →
      chartWeakDerivWord U w (fun y => f (y + c)) (fun y => g (y + c))
  | [], f, g, h => by
    have hemb := measurableEmbedding_addRight c
    have hmap := map_restrict_add_right' U c
    have h1 : ∀ᵐ x ∂(Measure.map (· + c) (volume.restrict U)), f x = g x := by
      rw [hmap]; exact h
    exact ae_of_ae_map hemb.measurable.aemeasurable h1
  | v :: w, _, _, ⟨hmid, hw, hv⟩ =>
    ⟨fun y => hmid (y + c), chartWeakDerivWord_translate' c w hw, chartWeakDeriv_translate' c v hv⟩

private theorem tsupport_fderiv_apply_subset' (φ : PlaneCoord → ℝ) (v : PlaneCoord) :
    tsupport (fun x => fderiv ℝ φ x v) ⊆ tsupport (fderiv ℝ φ) :=
  closure_minimal (fun _ hx => subset_closure fun h0 => hx (by simp [h0])) isClosed_closure

theorem chartWeakDeriv_sub' {U : Set PlaneCoord} (hU : IsOpen U) (v : PlaneCoord)
    {f₁ g₁ f₂ g₂ : PlaneCoord → ℝ}
    (h₁ : chartWeakDeriv U v f₁ g₁) (h₂ : chartWeakDeriv U v f₂ g₂) :
    chartWeakDeriv U v (fun y => f₁ y - f₂ y) (fun y => g₁ y - g₂ y) := by
  refine ⟨h₁.1.sub h₂.1, h₁.2.1.sub h₂.2.1, fun φ hφ => ?_⟩
  have hcont_φ : Continuous φ := (hφ.1 0).continuous
  have hcont_dφ : Continuous (fun y => fderiv ℝ φ y v) :=
    ((hφ.1 1).continuous_fderiv le_rfl).clm_apply continuous_const
  have hint_mul : ∀ {h ψ : PlaneCoord → ℝ}, LocallyIntegrableOn h U volume →
      Continuous ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      IntegrableOn (fun y => h y * ψ y) U volume := by
    intro h ψ hh hψ hsupp htsupp
    have hloc := hh.mul_continuousOn hψ.continuousOn hU.isLocallyClosed
    have hK := hloc.integrableOn_compact_subset htsupp hsupp.isCompact
    refine (hK.integrable_indicator hsupp.isCompact.measurableSet).integrableOn.congr_fun ?_
      hU.measurableSet
    intro y _
    by_cases hy : y ∈ tsupport ψ
    · simp [hy]
    · simp [hy, image_eq_zero_of_nmem_tsupport hy]
  have hsupp_dφ : HasCompactSupport (fun y => fderiv ℝ φ y v) :=
    (hφ.2.1.fderiv ℝ).comp_left (g := fun L : PlaneCoord →L[ℝ] ℝ => L v) rfl
  have htsupp_dφ : tsupport (fun y => fderiv ℝ φ y v) ⊆ U :=
    (tsupport_fderiv_apply_subset' φ v).trans ((tsupport_fderiv_subset ℝ).trans hφ.2.2)
  have hi1 := hint_mul h₁.1 hcont_dφ hsupp_dφ htsupp_dφ
  have hi2 := hint_mul h₂.1 hcont_dφ hsupp_dφ htsupp_dφ
  have hj1 := hint_mul h₁.2.1 hcont_φ hφ.2.1 hφ.2.2
  have hj2 := hint_mul h₂.2.1 hcont_φ hφ.2.1 hφ.2.2
  have hL : (∫ y in U, (f₁ y - f₂ y) * fderiv ℝ φ y v) =
      (∫ y in U, f₁ y * fderiv ℝ φ y v) - ∫ y in U, f₂ y * fderiv ℝ φ y v := by
    rw [← integral_sub hi1 hi2]
    exact integral_congr_ae (Eventually.of_forall fun y => by ring)
  have hR : (∫ y in U, (g₁ y - g₂ y) * φ y) =
      (∫ y in U, g₁ y * φ y) - ∫ y in U, g₂ y * φ y := by
    rw [← integral_sub hj1 hj2]
    exact integral_congr_ae (Eventually.of_forall fun y => by ring)
  rw [hL, hR, h₁.2.2 φ hφ, h₂.2.2 φ hφ]
  ring

theorem chartWeakDerivWord_sub' {U : Set PlaneCoord} (hU : IsOpen U) :
    ∀ (w : List PlaneCoord) {f₁ g₁ f₂ g₂ : PlaneCoord → ℝ},
      chartWeakDerivWord U w f₁ g₁ → chartWeakDerivWord U w f₂ g₂ →
      chartWeakDerivWord U w (fun y => f₁ y - f₂ y) (fun y => g₁ y - g₂ y)
  | [], _, _, _, _, h₁, h₂ => by
    filter_upwards [h₁, h₂] with y hy₁ hy₂
    simp [hy₁, hy₂]
  | v :: w, _, _, _, _, ⟨m₁, hw₁, hv₁⟩, ⟨m₂, hw₂, hv₂⟩ =>
    ⟨fun y => m₁ y - m₂ y, chartWeakDerivWord_sub' hU w hw₁ hw₂,
      chartWeakDeriv_sub' hU v hv₁ hv₂⟩

theorem chartWeakDeriv_restrict' {U V : Set PlaneCoord} (hVU : V ⊆ U) (v : PlaneCoord)
    {f g : PlaneCoord → ℝ} (h : chartWeakDeriv U v f g) :
    chartWeakDeriv V v f g :=
  ⟨h.1.mono_set hVU, h.2.1.mono_set hVU, fun φ hφ => by
    have hφU : IsChartTestFunction U φ := ⟨hφ.1, hφ.2.1, hφ.2.2.trans hVU⟩
    have htsupp_dφ : tsupport (fun y => fderiv ℝ φ y v) ⊆ V :=
      (tsupport_fderiv_apply_subset' φ v).trans ((tsupport_fderiv_subset ℝ).trans hφ.2.2)
    have hL : (∫ y in V, f y * fderiv ℝ φ y v) = ∫ y in U, f y * fderiv ℝ φ y v := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
            have h0 : fderiv ℝ φ y v = 0 :=
              image_eq_zero_of_nmem_tsupport (f := fun z => fderiv ℝ φ z v)
                (fun hm => hy (htsupp_dφ hm))
            simp [h0]),
        setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
            have h0 : fderiv ℝ φ y v = 0 :=
              image_eq_zero_of_nmem_tsupport (f := fun z => fderiv ℝ φ z v)
                (fun hm => hy (hVU (htsupp_dφ hm)))
            simp [h0])]
    have hR : (∫ y in V, g y * φ y) = ∫ y in U, g y * φ y := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
            have h0 : φ y = 0 := image_eq_zero_of_nmem_tsupport fun hm => hy (hφ.2.2 hm)
            simp [h0]),
        setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
            have h0 : φ y = 0 := image_eq_zero_of_nmem_tsupport fun hm => hy (hVU (hφ.2.2 hm))
            simp [h0])]
    rw [hL, hR]
    exact h.2.2 φ hφU⟩

theorem chartWeakDerivWord_restrict' {U V : Set PlaneCoord} (hVU : V ⊆ U) :
    ∀ (w : List PlaneCoord) {f g : PlaneCoord → ℝ},
      chartWeakDerivWord U w f g → chartWeakDerivWord V w f g
  | [], _, _, h => ae_restrict_of_ae_restrict_of_subset hVU h
  | v :: w, _, _, ⟨m, hw, hv⟩ =>
    ⟨m, chartWeakDerivWord_restrict' hVU w hw, chartWeakDeriv_restrict' hVU v hv⟩

theorem tendsto_chartSobolevENorm_translate
    {U V : Set PlaneCoord} (hU : IsOpen U) (hV : IsOpen V)
    (hVc : IsCompact (closure V)) (hVU : closure V ⊆ U)
    {k : ℕ} {f : PlaneCoord → ℝ} (hf : IsChartSobolev U k 2 f) :
    Tendsto (fun c : PlaneCoord => chartSobolevENorm V k 2 (fun y => f (y + c) - f y))
      (𝓝 0) (𝓝 0) := by
  obtain ⟨G, hG⟩ := hf
  obtain ⟨r, hr, hshift_sub⟩ : ∃ r : ℝ, 0 < r ∧ ∀ c : PlaneCoord, ‖c‖ < r → (· + c) '' V ⊆ U := by
    obtain ⟨r, hr, hsub⟩ := hVc.exists_thickening_subset_open hU hVU
    refine ⟨r, hr, fun c hc => ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hsub (Metric.mem_thickening_iff.2 ⟨y, subset_closure hy, by
      rwa [dist_eq_norm, add_sub_cancel_left]⟩)
  have hsum_zero : Tendsto (fun c : PlaneCoord =>
      ∑ ab ∈ chartMultiIndices k, eLpNorm (fun y => G ab (y + c) - G ab y) 2 (volume.restrict V))
      (𝓝 0) (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finset_sum (chartMultiIndices k) fun ab hab =>
        tendsto_eLpNorm_restrict_translate hU hV hVc hVU (hG ab hab).2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_zero
    (Eventually.of_forall fun _ => zero_le _) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : PlaneCoord) hr] with c hc
  rw [Metric.mem_ball, dist_zero_right] at hc
  have hsubU : (· + c) '' V ⊆ U := hshift_sub c hc
  have hVU' : V ⊆ U := subset_closure.trans hVU
  have hjet : ∀ ab ∈ chartMultiIndices k,
      chartWeakDerivMulti V ab (fun y => f (y + c) - f y) (fun y => G ab (y + c) - G ab y) ∧
      Memℒp (fun y => G ab (y + c) - G ab y) 2 (volume.restrict V) := by
    intro ab hab
    have h1 := chartWeakDerivWord_translate' c (chartDirectionWord ab)
      (chartWeakDerivWord_restrict' hsubU (chartDirectionWord ab) (hG ab hab).1)
    have h2 := chartWeakDerivWord_restrict' hVU' (chartDirectionWord ab) (hG ab hab).1
    refine ⟨chartWeakDerivWord_sub' hV (chartDirectionWord ab) h1 h2, ?_⟩
    have hmpV : MeasurePreserving (· + c) (volume.restrict V) (volume.restrict ((· + c) '' V)) :=
      ⟨(measurableEmbedding_addRight c).measurable, map_restrict_add_right' V c⟩
    have hm1 : Memℒp (fun y => G ab (y + c)) 2 (volume.restrict V) :=
      ((hG ab hab).2.mono_measure (Measure.restrict_mono hsubU le_rfl)).comp_measurePreserving hmpV
    have hm2 : Memℒp (G ab) 2 (volume.restrict V) :=
      (hG ab hab).2.mono_measure (Measure.restrict_mono hVU' le_rfl)
    exact hm1.sub hm2
  exact FloerModels.enorm_le_sum_eLpNorm hjet

/-! ### 4. Weighted tail axial shift continuity -/

private theorem restrict_endPeriod_le_endStrip' (N : ℝ) :
    volume.restrict (endPeriod N) ≤ volume.restrict (endStrip N) := by
  rw [Measure.le_iff']
  intro s
  have hsub : s ∩ endPeriod N ⊆ (s ∩ endStrip N) ∪ {y : PlaneCoord | y 1 = N} := by
    rintro y ⟨hys, _, _, hle⟩
    rcases lt_or_eq_of_le hle with hlt' | heq'
    · exact Or.inl ⟨hys, hlt'⟩
    · exact Or.inr heq'.symm
  have hnull : volume {y : PlaneCoord | y 1 = N} = 0 := by
    let S : Submodule ℝ PlaneCoord :=
      LinearMap.ker (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).toLinearMap
    have hSne : S ≠ ⊤ := fun htop => by
      have hmem : planeDir 1 ∈ S := by rw [htop]; trivial
      have h1 : (planeDir 1 : PlaneCoord) 1 = 0 := hmem
      simp [planeDir] at h1
    have heq : {y : PlaneCoord | y 1 = N} =
        (fun y : PlaneCoord => y + -(N • planeDir 1)) ⁻¹' (S : Set PlaneCoord) := by
      ext y; change y 1 = N ↔ (y + -(N • planeDir 1)) 1 = 0
      have h1 : (y + -(N • planeDir 1) : PlaneCoord) 1 = y 1 - N := by
        simp [planeDir, sub_eq_add_neg]
      rw [h1, sub_eq_zero]
    rw [heq, measure_preimage_add_right]
    exact Measure.addHaar_submodule volume S hSne
  have hSo : MeasurableSet (endStrip N) :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).measurableSet
  rw [Measure.restrict_apply' (measurableSet_endPeriod' N), Measure.restrict_apply' hSo]
  calc volume (s ∩ endPeriod N)
      ≤ volume ((s ∩ endStrip N) ∪ {y : PlaneCoord | y 1 = N}) := measure_mono hsub
    _ ≤ volume (s ∩ endStrip N) + volume {y : PlaneCoord | y 1 = N} := measure_union_le _ _
    _ = volume (s ∩ endStrip N) := by rw [hnull, add_zero]

private theorem memℒp_weighted_tail_piece {δ N : ℝ} {g : PlaneCoord → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (endStrip N)))
    (hg_fin : (∫⁻ y in endPeriod N, ENNReal.ofReal ((g y) ^ 2 * Real.exp (2 * δ * y 1))) < ⊤) :
    Memℒp ((endPeriod N).indicator (fun y => g y * Real.exp (δ * y 1))) 2 volume := by
  refine (memℒp_indicator_iff_restrict (measurableSet_endPeriod' N)).2 ?_
  have hmeas_exp : AEStronglyMeasurable (fun y : PlaneCoord => Real.exp (δ * y 1))
      (volume.restrict (endPeriod N)) :=
    (Real.continuous_exp.comp
      (continuous_const.mul (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous)).aestronglyMeasurable
  refine ⟨(hg_meas.mono_measure (restrict_endPeriod_le_endStrip' N)).mul hmeas_exp, ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
  have hEq : (∫⁻ y in endPeriod N, ‖g y * Real.exp (δ * y 1)‖ₑ ^ (2 : ℝ)) =
      ∫⁻ y in endPeriod N, ENNReal.ofReal ((g y) ^ 2 * Real.exp (2 * δ * y 1)) := by
    refine lintegral_congr fun y => ?_
    rw [enorm_eq_nnnorm, ENNReal.rpow_two, ← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal]
    congr 1
    simp only [NNReal.coe_pow, coe_nnnorm, Real.norm_eq_abs, sq_abs, mul_pow, ← Real.exp_nat_mul]
    congr 2; ring
  rw [hEq]
  exact hg_fin.ne

private theorem tendsto_weighted_tail_piece {δ N N' : ℝ} (hNN' : N + 1 < N') {g : PlaneCoord → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (endStrip N)))
    (hg_fin : (∫⁻ y in endPeriod N, ENNReal.ofReal ((g y) ^ 2 * Real.exp (2 * δ * y 1))) < ⊤) :
    Tendsto (fun t : ℝ =>
      ∫⁻ y in endPeriod N',
        ENNReal.ofReal ((g (y + !₂[0, t]) - g y) ^ 2 * Real.exp (2 * δ * y 1)))
      (𝓝 0) (𝓝 0) := by
  let H : PlaneCoord → ℝ := (endPeriod N).indicator (fun y => g y * Real.exp (δ * y 1))
  have hH2 : Memℒp H 2 volume := memℒp_weighted_tail_piece hg_meas hg_fin
  have hcont_vec : Continuous (fun t : ℝ => (!₂[0, t] : PlaneCoord)) := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun j => ?_)
    fin_cases j
    · exact continuous_const
    · exact continuous_id
  have htr : Tendsto (fun t : ℝ => eLpNorm (fun y => H (y + !₂[0, t]) - H y) 2 volume)
      (𝓝 0) (𝓝 0) :=
    (tendsto_eLpNorm_translate hH2).comp (by
      have h0 : (!₂[(0 : ℝ), 0] : PlaneCoord) = 0 := by ext j; fin_cases j <;> simp
      rw [← h0]; exact hcont_vec.continuousAt)
  have h1 : Tendsto (fun t : ℝ => ENNReal.ofReal (Real.exp (-δ * t))) (𝓝 0) (𝓝 1) := by
    have hcont : Continuous (fun t : ℝ => ENNReal.ofReal (Real.exp (-δ * t))) :=
      ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    have h0 : ENNReal.ofReal (Real.exp (-δ * (0 : ℝ))) = 1 := by simp
    rw [← h0]
    exact hcont.continuousAt
  have h2 : Tendsto (fun t : ℝ => ENNReal.ofReal |Real.exp (-δ * t) - 1|) (𝓝 0) (𝓝 0) := by
    have hcont : Continuous (fun t : ℝ => ENNReal.ofReal |Real.exp (-δ * t) - 1|) :=
      ENNReal.continuous_ofReal.comp
        (continuous_abs.comp ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
          continuous_const))
    have h0 : ENNReal.ofReal |Real.exp (-δ * (0 : ℝ)) - 1| = 0 := by simp
    rw [← h0]
    exact hcont.continuousAt
  have hm1 : Tendsto (fun t : ℝ => ENNReal.ofReal (Real.exp (-δ * t)) *
      eLpNorm (fun y => H (y + !₂[0, t]) - H y) 2 volume) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.mul h1 (Or.inl one_ne_zero) htr
      (Or.inr ENNReal.one_ne_top)
  have hm2 : Tendsto (fun t : ℝ => ENNReal.ofReal |Real.exp (-δ * t) - 1| * eLpNorm H 2 volume)
      (𝓝 0) (𝓝 0) := by
    simpa only [zero_mul] using ENNReal.Tendsto.mul h2 (Or.inr hH2.2.ne) tendsto_const_nhds
      (Or.inr ENNReal.zero_ne_top)
  have hscale : Tendsto (fun t : ℝ =>
      ENNReal.ofReal (Real.exp (-δ * t)) * eLpNorm (fun y => H (y + !₂[0, t]) - H y) 2 volume +
      ENNReal.ofReal |Real.exp (-δ * t) - 1| * eLpNorm H 2 volume) (𝓝 0) (𝓝 0) := by
    simpa only [add_zero] using hm1.add hm2
  have hsq : Tendsto (fun t : ℝ =>
      (ENNReal.ofReal (Real.exp (-δ * t)) * eLpNorm (fun y => H (y + !₂[0, t]) - H y) 2 volume +
      ENNReal.ofReal |Real.exp (-δ * t) - 1| * eLpNorm H 2 volume) ^ (2 : ℝ)) (𝓝 0) (𝓝 0) := by
    simpa [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)] using
      hscale.ennrpow_const (2 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsq
    (Eventually.of_forall fun _ => zero_le _) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with t ht
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
  have hbound : eLpNorm (fun y => (g (y + !₂[0, t]) - g y) * Real.exp (δ * y 1))
      2 (volume.restrict (endPeriod N')) ≤
      ENNReal.ofReal (Real.exp (-δ * t)) * eLpNorm (fun y => H (y + !₂[0, t]) - H y) 2 volume +
      ENNReal.ofReal |Real.exp (-δ * t) - 1| * eLpNorm H 2 volume := by
    have hae_eq : ∀ᵐ y ∂(volume.restrict (endPeriod N')),
        (g (y + !₂[0, t]) - g y) * Real.exp (δ * y 1) =
        Real.exp (-δ * t) • (H (y + !₂[0, t]) - H y) +
          (Real.exp (-δ * t) - 1) • H y := by
      filter_upwards [ae_restrict_mem (measurableSet_endPeriod' N')] with y hy
      have hyN : y ∈ endPeriod N := ⟨hy.1, hy.2.1, by linarith [hy.2.2]⟩
      have hytN : y + !₂[0, t] ∈ endPeriod N := by
        have hc0 : (y + !₂[0, t]) 0 = y 0 := by simp
        have hc1 : (y + !₂[0, t]) 1 = y 1 + t := by simp
        refine ⟨by rw [hc0]; exact hy.1, by rw [hc0]; exact hy.2.1, ?_⟩
        rw [hc1]
        linarith [hy.2.2, (abs_lt.1 ht).1]
      have hc1 : (y + !₂[0, t]) 1 = y 1 + t := by simp
      simp only [H, Set.indicator_of_mem hyN, Set.indicator_of_mem hytN, hc1, smul_eq_mul]
      have hexp : Real.exp (-δ * t) * Real.exp (δ * (y 1 + t)) = Real.exp (δ * y 1) := by
        rw [← Real.exp_add]; congr 1; ring
      calc (g (y + !₂[0, t]) - g y) * Real.exp (δ * y 1)
          = g (y + !₂[0, t]) * (Real.exp (-δ * t) * Real.exp (δ * (y 1 + t))) -
            g y * Real.exp (δ * y 1) := by rw [hexp]; ring
        _ = Real.exp (-δ * t) *
              (g (y + !₂[0, t]) * Real.exp (δ * (y 1 + t)) - g y * Real.exp (δ * y 1)) +
            (Real.exp (-δ * t) - 1) * (g y * Real.exp (δ * y 1)) := by ring
    rw [eLpNorm_congr_ae hae_eq]
    refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
    have hm1' : AEStronglyMeasurable
        (fun y => Real.exp (-δ * t) • (H (y + !₂[0, t]) - H y)) volume :=
      ((hH2.1.comp_measurePreserving (measurePreserving_add_right volume !₂[0, t])).sub
        hH2.1).const_smul (Real.exp (-δ * t))
    have hm2' : AEStronglyMeasurable (fun y => (Real.exp (-δ * t) - 1) • H y) volume :=
      hH2.1.const_smul (Real.exp (-δ * t) - 1)
    refine (eLpNorm_add_le hm1' hm2' (by norm_num)).trans ?_
    change eLpNorm (Real.exp (-δ * t) • (fun y => H (y + !₂[0, t]) - H y)) 2 volume +
      eLpNorm ((Real.exp (-δ * t) - 1) • H) 2 volume ≤ _
    rw [eLpNorm_const_smul, eLpNorm_const_smul]
    refine add_le_add (mul_le_mul_right' ?_ _) (mul_le_mul_right' ?_ _)
    · rw [enorm_eq_nnnorm, ENNReal.ofReal_eq_coe_nnreal (Real.exp_pos _).le]
      exact le_of_eq (congrArg ENNReal.ofNNReal (Real.nnnorm_of_nonneg (Real.exp_pos _).le))
    · rw [enorm_eq_nnnorm, ← Real.norm_eq_abs, ENNReal.ofReal_eq_coe_nnreal (norm_nonneg _)]
      rfl
  have hpow := ENNReal.rpow_le_rpow hbound (by norm_num : (0 : ℝ) ≤ 2)
  rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) ENNReal.ofNat_ne_top] at hpow
  simp only [ENNReal.toReal_ofNat] at hpow
  rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one] at hpow
  have hEq : (∫⁻ y in endPeriod N',
        ENNReal.ofReal ((g (y + !₂[0, t]) - g y) ^ 2 * Real.exp (2 * δ * y 1))) =
      ∫⁻ y in endPeriod N',
        ‖(g (y + !₂[0, t]) - g y) * Real.exp (δ * y 1)‖ₑ ^ (2 : ℝ) := by
    refine lintegral_congr fun y => ?_
    rw [enorm_eq_nnnorm, ENNReal.rpow_two, ← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal]
    congr 1
    simp only [NNReal.coe_pow, coe_nnnorm, Real.norm_eq_abs, sq_abs, mul_pow, ← Real.exp_nat_mul]
    congr 2; ring
  rw [hEq]
  exact hpow

theorem tendsto_weighted_tail_translate {n k : ℕ} {δ N N' : ℝ} (hNN' : N + 1 < N')
    {f : PlaneCoord → Fin n → ℝ} (hf : FloerTailBound k δ N f ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ t : ℝ, |t| < min η 1 →
      FloerTailBound k δ N' (fun y => f (y + !₂[0, t]) - f y) (ENNReal.ofReal (ε ^ 2)) := by
  obtain ⟨G, hG, hlt⟩ := hf
  have hfin : ∀ i ab, ab ∈ chartMultiIndices k →
      (∫⁻ y in endPeriod N, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1))) < ⊤ := by
    intro i ab hab
    have h1 : (∫⁻ y in endPeriod N, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1))) ≤
        ∑ ab' ∈ chartMultiIndices k,
          ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i ab' y) ^ 2 * Real.exp (2 * δ * y 1)) :=
      Finset.single_le_sum
        (f := fun ab' => ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i ab' y) ^ 2 * Real.exp (2 * δ * y 1)))
        (fun _ _ => zero_le _) hab
    have h2 : (∑ ab' ∈ chartMultiIndices k,
          ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i ab' y) ^ 2 * Real.exp (2 * δ * y 1))) ≤
        ∑ i', ∑ ab' ∈ chartMultiIndices k,
          ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i' ab' y) ^ 2 * Real.exp (2 * δ * y 1)) :=
      Finset.single_le_sum
        (f := fun i' => ∑ ab' ∈ chartMultiIndices k,
          ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i' ab' y) ^ 2 * Real.exp (2 * δ * y 1)))
        (fun _ _ => zero_le _) (Finset.mem_univ i)
    exact lt_of_le_of_lt (h1.trans h2) hlt
  have hsum_tend : Tendsto (fun t : ℝ =>
      ∑ i : Fin n, ∑ ab ∈ chartMultiIndices k,
        ∫⁻ y in endPeriod N',
          ENNReal.ofReal ((G i ab (y + !₂[0, t]) - G i ab y) ^ 2 * Real.exp (2 * δ * y 1)))
      (𝓝 0) (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finset_sum Finset.univ fun i _ =>
        tendsto_finset_sum (chartMultiIndices k) fun ab hab =>
          tendsto_weighted_tail_piece hNN' (hG i ab hab).2.2 (hfin i ab hab)
  have hev : ∀ᶠ t : ℝ in 𝓝 0,
      (∑ i : Fin n, ∑ ab ∈ chartMultiIndices k,
        ∫⁻ y in endPeriod N',
          ENNReal.ofReal ((G i ab (y + !₂[0, t]) - G i ab y) ^ 2 * Real.exp (2 * δ * y 1))) <
        ENNReal.ofReal (ε ^ 2) :=
    hsum_tend.eventually (isOpen_Iio.mem_nhds (ENNReal.ofReal_pos.2 (sq_pos_of_pos hε)))
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨η, hη, fun t ht => ?_⟩
  have htη : |t| < η := lt_of_lt_of_le ht (min_le_left _ _)
  have ht1 : |t| < 1 := lt_of_lt_of_le ht (min_le_right _ _)
  have hlt_t := hball (by rwa [Real.dist_eq, sub_zero])
  have hsub_shift : (· + !₂[0, t]) '' endStrip N' ⊆ endStrip N := by
    rintro _ ⟨y, hy, rfl⟩
    change N < (y + !₂[0, t]) 1
    have hc1 : (y + !₂[0, t]) 1 = y 1 + t := by simp
    rw [hc1]
    change N' < y 1 at hy
    linarith [(abs_lt.1 ht1).1]
  have hsub_id : endStrip N' ⊆ endStrip N := fun y hy => lt_trans (show N < N' by linarith) hy
  have hO' : IsOpen (endStrip N') :=
    isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
  refine ⟨fun i ab y => G i ab (y + !₂[0, t]) - G i ab y, fun i ab hab => ?_, hlt_t⟩
  have h1 := chartWeakDerivWord_translate' !₂[0, t] (chartDirectionWord ab)
    (chartWeakDerivWord_restrict' hsub_shift (chartDirectionWord ab) (hG i ab hab).1)
  have h2 := chartWeakDerivWord_restrict' hsub_id (chartDirectionWord ab) (hG i ab hab).1
  refine ⟨chartWeakDerivWord_sub' hO' (chartDirectionWord ab) h1 h2, fun y => ?_, ?_⟩
  · change G i ab (y + planeDir 0 + !₂[0, t]) - G i ab (y + planeDir 0) =
      G i ab (y + !₂[0, t]) - G i ab y
    rw [add_right_comm, (hG i ab hab).2.1, (hG i ab hab).2.1]
  · have hmp : MeasurePreserving (· + !₂[0, t])
        (volume.restrict (endStrip N')) (volume.restrict ((· + !₂[0, t]) '' endStrip N')) :=
      ⟨(measurableEmbedding_addRight _).measurable, map_restrict_add_right' _ _⟩
    have hm1 := ((hG i ab hab).2.2.mono_measure (Measure.restrict_mono hsub_shift le_rfl)).comp_measurePreserving hmp
    have hm2 := (hG i ab hab).2.2.mono_measure (Measure.restrict_mono hsub_id le_rfl)
    exact hm1.sub hm2

/-! ### 5. Axial `L²` shift continuity on the period strip `[0, 1) × ℝ` -/

theorem tendsto_strip_L2_translate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ξ : PlaneCoord → E} (hξ : Memℒp ξ 2 (volume.restrict periodStrip)) :
    Tendsto (fun t : ℝ =>
      eLpNorm (fun y => ξ (y + !₂[0, t]) - ξ y) 2 (volume.restrict periodStrip))
      (𝓝 0) (𝓝 0) := by
  have hG : Memℒp (periodStrip.indicator ξ) 2 volume :=
    (memℒp_indicator_iff_restrict measurableSet_periodStrip).2 hξ
  have hcont_vec : Continuous (fun t : ℝ => (!₂[0, t] : PlaneCoord)) := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun j => ?_)
    fin_cases j
    · exact continuous_const
    · exact continuous_id
  have htr : Tendsto (fun t : ℝ =>
      eLpNorm (fun y => periodStrip.indicator ξ (y + !₂[0, t]) - periodStrip.indicator ξ y)
        2 volume) (𝓝 0) (𝓝 0) :=
    (tendsto_eLpNorm_translate hG).comp (by
      have h0 : (!₂[(0 : ℝ), 0] : PlaneCoord) = 0 := by ext j; fin_cases j <;> simp
      rw [← h0]; exact hcont_vec.continuousAt)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htr
    (Eventually.of_forall fun _ => zero_le _) (Eventually.of_forall fun t => ?_)
  have hae : ∀ᵐ y ∂(volume.restrict periodStrip),
      ξ (y + !₂[0, t]) - ξ y =
        periodStrip.indicator ξ (y + !₂[0, t]) - periodStrip.indicator ξ y := by
    filter_upwards [ae_restrict_mem measurableSet_periodStrip] with y hy
    have hyt : y + !₂[0, t] ∈ periodStrip := by
      have hc0 : (y + !₂[0, t]) 0 = y 0 := by simp
      exact ⟨by rw [hc0]; exact hy.1, by rw [hc0]; exact hy.2⟩
    rw [Set.indicator_of_mem hyt, Set.indicator_of_mem hy]
  exact (eLpNorm_congr_ae hae).le.trans (eLpNorm_mono_measure _ Measure.restrict_le_self)

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Neck

end
