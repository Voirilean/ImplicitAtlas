import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small.WeakLeibniz
import ImplicitAtlas.Impl.Full.EL.SobolevChartEmbedding.Mollifier

/-!
# Weak product rule with a `C¹` coefficient

The integrated product rule asks for a smooth coefficient.  Here the coefficient is only `C¹`:
it is mollified, the smooth rule is applied and one passes to the limit on the support of the
test function.
-/

noncomputable section
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Disks

open MeasureTheory Filter Metric Set
open scoped Topology ContDiff
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.Mollifier
  (mollify mollify_contDiff mollify_chartWordDeriv)
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Small
  (chartWeakDeriv_mul_smooth locallyIntegrableOn_mul_continuousOn)

private lemma tendsto_of_uniform {K : Set PlaneCoord} {a : ℝ → PlaneCoord → ℝ}
    {c : PlaneCoord → ℝ} (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ K, |a ε x - c x| < δ)
    {x : PlaneCoord} (hx : x ∈ K) : Tendsto (fun ε => a ε x) (𝓝[>] (0 : ℝ)) (𝓝 (c x)) := by
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  filter_upwards [h δ hδ] with ε hε
  rw [Real.dist_eq]; exact hε x hx

/-- Dominated passage to the limit for `∫_U a_ε f`, with `f` integrable on `U` and vanishing
outside a set `K` on which `a_ε → c` uniformly and `c` is bounded. -/
private lemma tendsto_setIntegral_mul {U K : Set PlaneCoord} (hU : IsOpen U)
    {a : ℝ → PlaneCoord → ℝ} {c f : PlaneCoord → ℝ} {M : ℝ}
    (hcM : ∀ x ∈ K, |c x| ≤ M)
    (hunif : ∀ δ : ℝ, 0 < δ → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ K, |a ε x - c x| < δ)
    (ham : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ContinuousOn (a ε) U)
    (hf : IntegrableOn f U volume) (hf0 : ∀ x ∉ K, f x = 0) :
    Tendsto (fun ε => ∫ x in U, a ε x * f x) (𝓝[>] (0 : ℝ)) (𝓝 (∫ x in U, c x * f x)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun x => (|M| + 1) * ‖f x‖) ?_ ?_
    (hf.norm.const_mul _) ?_
  · filter_upwards [ham] with ε hε
    exact (hε.aestronglyMeasurable hU.measurableSet).mul hf.aestronglyMeasurable
  · filter_upwards [hunif 1 one_pos] with ε hε
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ K
    · rw [norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [Real.norm_eq_abs]
      have h1 := hε x hx
      have h2 := hcM x hx
      have h3 : |a ε x| ≤ |a ε x - c x| + |c x| := by
        have := abs_add (a ε x - c x) (c x)
        rwa [sub_add_cancel] at this
      have h4 : M ≤ |M| := le_abs_self M
      linarith
    · simp [hf0 x hx]
  · refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ K
    · exact (tendsto_of_uniform hunif hx).mul_const _
    · simp [hf0 x hx]

private lemma integrableOn_mul_of_supp {U K : Set PlaneCoord} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) {g b : PlaneCoord → ℝ} (hg : LocallyIntegrableOn g U volume)
    (hb : Continuous b) (hb0 : ∀ x ∉ K, b x = 0) :
    IntegrableOn (fun x => g x * b x) U volume := by
  have h1 : IntegrableOn (fun x => g x * b x) K volume :=
    (hg.integrableOn_compact_subset hKU hK).mul_continuousOn hb.continuousOn hK
  rw [← integrable_indicator_iff hU.measurableSet]
  rw [← integrable_indicator_iff hK.isClosed.measurableSet] at h1
  refine h1.congr (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ K
  · simp [hx, hKU hx]
  · by_cases hxU : x ∈ U <;> simp [hx, hxU, hb0 x hx]

/-- Weak product rule with a `C¹` coefficient. -/
theorem chartWeakDeriv_mul_contDiffOn {U : Set PlaneCoord} (hU : IsOpen U)
    {c : PlaneCoord → ℝ} (hc : ContDiffOn ℝ 1 c U) (v : PlaneCoord) {g g' : PlaneCoord → ℝ}
    (h : chartWeakDeriv U v g g') :
    chartWeakDeriv U v (fun x => c x * g x) (fun x => fderiv ℝ c x v * g x + c x * g' x) := by
  have hcc : ContinuousOn c U := hc.continuousOn
  have hdc : ContinuousOn (fun x => fderiv ℝ c x v) U :=
    (hc.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  refine ⟨locallyIntegrableOn_mul_continuousOn hU hcc h.1,
    (locallyIntegrableOn_mul_continuousOn hU hdc h.1).add
      (locallyIntegrableOn_mul_continuousOn hU hcc h.2.1), fun φ hφ => ?_⟩
  set K := tsupport φ with hKdef
  have hK : IsCompact K := hφ.2.1
  have hKU : K ⊆ U := hφ.2.2
  obtain ⟨V, hV, hKV, hVU, hVc⟩ := exists_open_between_and_isCompact_closure hK hU hKU
  have hVU' : IsChartRelCompact V U := ⟨hVc, hVU⟩
  obtain ⟨ε₀, hε₀, -, hu⟩ := mollify_chartWordDeriv U hU 1 c (by exact_mod_cast hc) V hV hVU'
  have hKcl : K ⊆ closure V := hKV.trans subset_closure
  have hu0 : ∀ δ : ℝ, 0 < δ → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ K, |mollify U ε c x - c x| < δ := by
    intro δ hδ
    filter_upwards [hu [] (by simp) δ hδ] with ε hε x hx
    exact hε x (hKcl hx)
  have hu1 : ∀ δ : ℝ, 0 < δ → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ K,
      |fderiv ℝ (mollify U ε c) x v - fderiv ℝ c x v| < δ := by
    intro δ hδ
    filter_upwards [hu [v] (by simp) δ hδ] with ε hε x hx
    exact hε x (hKcl hx)
  have hsm : ∀ ε ∈ Set.Ioi (0 : ℝ), ContDiff ℝ ∞ (mollify U ε c) := fun ε hε =>
    contDiff_infty.mpr fun m =>
      mollify_contDiff U hU ε hε c (hcc.locallyIntegrableOn hU.measurableSet) m
  obtain ⟨M0, hM0⟩ := hK.exists_bound_of_continuousOn (hcc.mono hKU)
  obtain ⟨M1, hM1⟩ := hK.exists_bound_of_continuousOn (hdc.mono hKU)
  have hφ' : ContDiff ℝ ∞ φ := contDiff_infty.mpr hφ.1
  have hφ0 : ∀ x ∉ K, φ x = 0 := fun x hx => image_eq_zero_of_nmem_tsupport hx
  have hdφ0 : ∀ x ∉ K, fderiv ℝ φ x v = 0 := by
    intro x hx
    have : fderiv ℝ φ x = 0 := by
      by_contra hne
      exact hx (support_fderiv_subset ℝ hne)
    rw [this]; rfl
  have hcdφ : Continuous fun x => fderiv ℝ φ x v :=
    (hφ'.continuous_fderiv (by simp)).clm_apply continuous_const
  have i1 : IntegrableOn (fun x => g x * fderiv ℝ φ x v) U volume :=
    integrableOn_mul_of_supp hU hK hKU h.1 hcdφ hdφ0
  have i2 : IntegrableOn (fun x => g x * φ x) U volume :=
    integrableOn_mul_of_supp hU hK hKU h.1 hφ'.continuous hφ0
  have i3 : IntegrableOn (fun x => g' x * φ x) U volume :=
    integrableOn_mul_of_supp hU hK hKU h.2.1 hφ'.continuous hφ0
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioi (0 : ℝ) := self_mem_nhdsWithin
  have hcont : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ContinuousOn (mollify U ε c) U := by
    filter_upwards [hpos] with ε hε
    exact (hsm ε hε).continuous.continuousOn
  have hcont' : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ContinuousOn (fun x => fderiv ℝ (mollify U ε c) x v) U := by
    filter_upwards [hpos] with ε hε
    exact (((hsm ε hε).continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn
  have t1 := tendsto_setIntegral_mul (K := K) hU (c := c) (M := M0)
    (fun x hx => by simpa using hM0 x hx) hu0 hcont i1 (fun x hx => by simp [hdφ0 x hx])
  have t2 := tendsto_setIntegral_mul (K := K) hU (c := fun x => fderiv ℝ c x v) (M := M1)
    (fun x hx => by simpa using hM1 x hx) hu1 hcont' i2 (fun x hx => by simp [hφ0 x hx])
  have t3 := tendsto_setIntegral_mul (K := K) hU (c := c) (M := M0)
    (fun x hx => by simpa using hM0 x hx) hu0 hcont i3 (fun x hx => by simp [hφ0 x hx])
  have key : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∫ x in U, mollify U ε c x * (g x * fderiv ℝ φ x v)) =
        -((∫ x in U, fderiv ℝ (mollify U ε c) x v * (g x * φ x))
          + ∫ x in U, mollify U ε c x * (g' x * φ x)) := by
    filter_upwards [hpos] with ε hε
    have hs := hsm ε hε
    have hw := chartWeakDeriv_mul_smooth hU v hs.contDiffOn h
    have he := hw.2.2 φ hφ
    have e1 : (∫ x in U, mollify U ε c x * (g x * fderiv ℝ φ x v)) =
        ∫ x in U, (mollify U ε c x * g x) * fderiv ℝ φ x v :=
      setIntegral_congr_fun hU.measurableSet fun x _ => by ring
    have j1 : IntegrableOn (fun x => fderiv ℝ (mollify U ε c) x v * (g x * φ x)) U volume := by
      have := integrableOn_mul_of_supp hU hK hKU h.1
        (b := fun x => fderiv ℝ (mollify U ε c) x v * φ x)
        (((hs.continuous_fderiv (by simp)).clm_apply continuous_const).mul hφ'.continuous)
        (fun x hx => by simp [hφ0 x hx])
      refine this.congr_fun (fun x _ => by ring) hU.measurableSet
    have j2 : IntegrableOn (fun x => mollify U ε c x * (g' x * φ x)) U volume := by
      have := integrableOn_mul_of_supp hU hK hKU h.2.1
        (b := fun x => mollify U ε c x * φ x) (hs.continuous.mul hφ'.continuous)
        (fun x hx => by simp [hφ0 x hx])
      refine this.congr_fun (fun x _ => by ring) hU.measurableSet
    rw [e1, he, ← integral_add j1 j2]
    congr 1
    exact setIntegral_congr_fun hU.measurableSet fun x _ => by ring
  have lim := tendsto_nhds_unique (t1.congr' key) ((t2.add t3).neg)
  have e1 : (∫ x in U, (c x * g x) * fderiv ℝ φ x v) =
      ∫ x in U, c x * (g x * fderiv ℝ φ x v) :=
    setIntegral_congr_fun hU.measurableSet fun x _ => by ring
  have k1 : IntegrableOn (fun x => fderiv ℝ c x v * (g x * φ x)) U volume := by
    have h1 : IntegrableOn (fun x => fderiv ℝ c x v * (g x * φ x)) K volume := by
      have := ((h.1.integrableOn_compact_subset hKU hK).mul_continuousOn
        hφ'.continuous.continuousOn hK).continuousOn_mul (hdc.mono hKU) hK
      exact this
    rw [← integrable_indicator_iff hU.measurableSet]
    rw [← integrable_indicator_iff hK.isClosed.measurableSet] at h1
    refine h1.congr (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ K
    · simp [hx, hKU hx]
    · by_cases hxU : x ∈ U <;> simp [hx, hxU, hφ0 x hx]
  have k2 : IntegrableOn (fun x => c x * (g' x * φ x)) U volume := by
    have h1 : IntegrableOn (fun x => c x * (g' x * φ x)) K volume := by
      have := ((h.2.1.integrableOn_compact_subset hKU hK).mul_continuousOn
        hφ'.continuous.continuousOn hK).continuousOn_mul (hcc.mono hKU) hK
      exact this
    rw [← integrable_indicator_iff hU.measurableSet]
    rw [← integrable_indicator_iff hK.isClosed.measurableSet] at h1
    refine h1.congr (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ K
    · simp [hx, hKU hx]
    · by_cases hxU : x ∈ U <;> simp [hx, hxU, hφ0 x hx]
  have e2 : (∫ x in U, (fderiv ℝ c x v * g x + c x * g' x) * φ x) =
      (∫ x in U, fderiv ℝ c x v * (g x * φ x)) + ∫ x in U, c x * (g' x * φ x) := by
    rw [← integral_add k1 k2]
    exact setIntegral_congr_fun hU.measurableSet fun x _ => by ring
  rw [e1, e2]; exact lim

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Disks
end
