import Mathlib
import ImplicitAtlas.Specs.Full.EL.WeakDerivatives
import ImplicitAtlas.Impl.Full.EL.SobolevChartEmbedding.Mollifier
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich.Translate

/-!
# Quantitative mollification error and equicontinuity of mollified families

For `h ∈ W^{1,p}(U)` vanishing outside a fixed compact `K ⊆ U`:

* `mollify_error_le`: `‖h_ε - h‖_{L^p(U)} ≤ C ε ‖h‖_{1,p}`;
* `mollify_lipschitz`: for each fixed small `ε`, the mollifications are bounded and Lipschitz with
  constants proportional to `‖h‖_{1,p}`.

(Evans, §5.7, proof of the Rellich–Kondrachov theorem; Gilbarg–Trudinger §7.10.)
-/

noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Topology Convolution
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.Mollifier
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel (chartWordDeriv)

private theorem exists_data {U K : Set PlaneCoord} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) : ∃ d : ℝ, 0 < d ∧ cthickening d K ⊆ U ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε ∈ Set.Ioo 0 ε₀, K ⊆ goodSet U ε ∧ ε * molRadius < d / 4 := by
  obtain ⟨d, hd, hsub⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨M, hM⟩ := hK.isBounded.subset_closedBall 0
  have hR := molRadius_pos
  have hden : 0 < max M 0 + 1 := add_pos_of_nonneg_of_pos (le_max_right _ _) one_pos
  refine ⟨d, hd, hsub, min (d / (4 * molRadius)) (min d (max M 0 + 1)⁻¹),
    lt_min (by positivity) (lt_min hd (inv_pos.2 hden)),
    fun ε hε => ⟨fun y hy => ⟨?_, fun z hz => ?_⟩, ?_⟩⟩
  · have h3 : ε < (max M 0 + 1)⁻¹ :=
      lt_of_lt_of_le hε.2 ((min_le_right _ _).trans (min_le_right _ _))
    have h4 : max M 0 + 1 < ε⁻¹ := (lt_inv_comm₀ hε.1 hden).1 h3
    have h5 : ‖y‖ ≤ M := by simpa using hM hy
    have := le_max_left M 0
    linarith
  · have h2 : ε < d := lt_of_lt_of_le hε.2 ((min_le_right _ _).trans (min_le_left _ _))
    by_contra hcon
    refine hz (hsub (mem_cthickening_of_dist_le z y d K hy ?_))
    rw [dist_comm]
    linarith [not_le.1 hcon]
  · have h1 : ε < d / (4 * molRadius) := lt_of_lt_of_le hε.2 (min_le_left _ _)
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * molRadius)] at h1
    linarith

private theorem toReal_pos_of {p : ℝ≥0∞} (hp : IsSobolevExponent p) :
    p ≠ 0 ∧ p ≠ ∞ ∧ 1 ≤ p.toReal ∧ 0 < p.toReal := by
  have hp0 : p ≠ 0 := (lt_trans one_pos hp.1).ne'
  have hpt : p ≠ ∞ := hp.2.ne
  have hq : 1 ≤ p.toReal := by
    have := ENNReal.toReal_mono hpt hp.1.le
    rwa [ENNReal.one_toReal] at this
  exact ⟨hp0, hpt, hq, lt_of_lt_of_le one_pos hq⟩

private theorem mem00 : ((0, 0) : ℕ × ℕ) ∈ chartMultiIndices 1 := by decide
private theorem mem10 : ((1, 0) : ℕ × ℕ) ∈ chartMultiIndices 1 := by decide
private theorem mem01 : ((0, 1) : ℕ × ℕ) ∈ chartMultiIndices 1 := by decide

private theorem jet_le {U : Set PlaneCoord} {p : ℝ≥0∞} (hp : IsSobolevExponent p)
    (G : ℕ × ℕ → PlaneCoord → ℝ) {ab : ℕ × ℕ} (hab : ab ∈ chartMultiIndices 1) :
    eLpNorm (G ab) p (volume.restrict U) ≤ chartJetNormPow U 1 p G ^ (1 / p.toReal) := by
  obtain ⟨hp0, hpt, _, hq0⟩ := toReal_pos_of hp
  rw [eLpNorm_eq_lintegral_rpow_enorm hp0 hpt]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  exact Finset.single_le_sum
    (f := fun cd : ℕ × ℕ => ∫⁻ x in U, (‖G cd x‖₊ : ℝ≥0∞) ^ p.toReal)
    (fun _ _ => zero_le _) hab

private theorem le_mul_norm {U : Set PlaneCoord} {p : ℝ≥0∞} (hp : IsSobolevExponent p)
    {h : PlaneCoord → ℝ} (hs : IsChartSobolev U 1 p h) {X c : ℝ≥0∞} (hc : c ≠ ∞)
    (H : ∀ G, HasChartWeakJet U 1 p h G → X ≤ c * chartJetNormPow U 1 p G ^ (1 / p.toReal)) :
    X ≤ c * ENNReal.ofReal (chartSobolevNorm U 1 p h) := by
  obtain ⟨hp0, hpt, _, hq0⟩ := toReal_pos_of hp
  obtain ⟨G0, hG0⟩ := hs
  have hfin : chartJetNormPow U 1 p G0 ≠ ∞ := by
    refine (ENNReal.sum_lt_top.2 fun ab hab => ?_).ne
    have h1 := (hG0 ab hab).2.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_enorm hp0 hpt] at h1
    refine lt_top_iff_ne_top.2 fun htop => ?_
    have htop' : ∫⁻ x in U, ‖G0 ab x‖ₑ ^ p.toReal = ⊤ := htop
    rw [htop', ENNReal.top_rpow_of_pos (by positivity)] at h1
    exact lt_irrefl _ h1
  set N := chartSobolevNormPow U 1 p h with hN
  have hNt : N ≠ ∞ := by
    refine ne_top_of_le_ne_top hfin ?_
    rw [hN, chartSobolevNormPow]
    exact iInf_le_of_le G0 (iInf_le _ hG0)
  have hnorm : ENNReal.ofReal (chartSobolevNorm U 1 p h) = N ^ (1 / p.toReal) := by
    unfold chartSobolevNorm chartSobolevENorm
    rw [ENNReal.ofReal_toReal]
    exact ENNReal.rpow_ne_top_of_nonneg (by positivity) hNt
  rw [hnorm]
  by_cases hc0 : c = 0
  · have := H G0 hG0
    rw [hc0, zero_mul] at this ⊢
    exact this
  have e : ∀ y : ℝ≥0∞, (y ^ (1 / p.toReal)) ^ p.toReal = y := fun y => by
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
  have e' : ∀ y : ℝ≥0∞, (y ^ p.toReal) ^ (1 / p.toReal) = y := fun y => by
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]
  have hcq0 : c ^ p.toReal ≠ 0 := by
    rw [Ne, ENNReal.rpow_eq_zero_iff]
    rintro (⟨h1, _⟩ | ⟨h1, _⟩)
    · exact hc0 h1
    · exact hc h1
  have hcqt : c ^ p.toReal ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hq0.le hc
  have key : X ^ p.toReal ≤ c ^ p.toReal * N := by
    have each : ∀ G, HasChartWeakJet U 1 p h G →
        X ^ p.toReal ≤ c ^ p.toReal * chartJetNormPow U 1 p G := fun G hG => by
      have h1 := ENNReal.rpow_le_rpow (H G hG) hq0.le
      rwa [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, e] at h1
    rw [hN, chartSobolevNormPow, ENNReal.mul_iInf_of_ne hcq0 hcqt]
    refine le_iInf fun G => ?_
    rw [ENNReal.mul_iInf_of_ne hcq0 hcqt]
    exact le_iInf fun hG => each G hG
  have h2 := ENNReal.rpow_le_rpow key (show 0 ≤ 1 / p.toReal by positivity)
  rwa [e', ENNReal.mul_rpow_of_nonneg _ _ (show 0 ≤ 1 / p.toReal by positivity), e'] at h2

private theorem memLp_of_jet {U K : Set PlaneCoord} (hU : IsOpen U) (hKU : K ⊆ U) {p : ℝ≥0∞}
    {h : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ} (hG : HasChartWeakJet U 1 p h G)
    (hh0 : ∀ x ∉ K, h x = 0) :
    Memℒp h p volume ∧ eLpNorm h p volume = eLpNorm (G (0, 0)) p (volume.restrict U) := by
  have hae : h =ᵐ[volume.restrict U] G (0, 0) := (hG _ mem00).1
  have hi : U.indicator h = h :=
    indicator_eq_self.2 fun x hx => by_contra fun hxU => hx (hh0 x fun hxK => hxU (hKU hxK))
  have hr : Memℒp h p (volume.restrict U) := (hG _ mem00).2.ae_eq hae.symm
  refine ⟨?_, ?_⟩
  · rw [← hi]
    exact (memℒp_indicator_iff_restrict hU.measurableSet).2 hr
  · conv_lhs => rw [← hi]
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hU.measurableSet]
    exact eLpNorm_congr_ae hae

private theorem translate_approx {p : ℝ≥0∞} (hp : IsSobolevExponent p) {h φ : PlaneCoord → ℝ}
    (hm : AEStronglyMeasurable h volume) (hC : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (a : PlaneCoord) {N0 N1 e : ℝ≥0∞}
    (h0 : eLpNorm (fun x => fderiv ℝ φ x (planeDir 0)) p volume ≤ N0)
    (h1 : eLpNorm (fun x => fderiv ℝ φ x (planeDir 1)) p volume ≤ N1)
    (he : eLpNorm (fun x => φ x - h x) p volume ≤ e) :
    eLpNorm (fun x => h (x - a) - h x) p volume ≤
      e + ENNReal.ofReal ‖a‖ * (N0 + N1) + e := by
  have hm1 : AEStronglyMeasurable (fun x => φ x - h x) volume :=
    hC.continuous.aestronglyMeasurable.sub hm
  have hmp := measurePreserving_sub_right (volume : Measure PlaneCoord) a
  have hm2 : AEStronglyMeasurable (fun x => φ (x - a) - h (x - a)) volume :=
    hm1.comp_measurePreserving hmp
  have hm3 : AEStronglyMeasurable (fun x => φ (x - a) - φ x) volume :=
    ((hC.continuous.comp (continuous_id.sub continuous_const)).sub
      hC.continuous).aestronglyMeasurable
  have h2 : eLpNorm (fun x => φ (x - a) - h (x - a)) p volume ≤ e := by
    have := eLpNorm_comp_measurePreserving (p := p) hm1 hmp
    rw [Function.comp_def] at this
    rw [this]
    exact he
  have htr : eLpNorm (fun x => φ (x - a) - φ x) p volume ≤ ENNReal.ofReal ‖a‖ * (N0 + N1) :=
    (eLpNorm_translate_smooth_le hp hC hc a).trans (mul_le_mul_left' (add_le_add h0 h1) _)
  have edec : (fun x => h (x - a) - h x) =
      (-(fun x => φ (x - a) - h (x - a)) + fun x => φ (x - a) - φ x) + fun x => φ x - h x := by
    funext x
    simp only [Pi.add_apply, Pi.neg_apply]
    ring
  rw [edec]
  refine (eLpNorm_add_le (hm2.neg.add hm3) hm1 hp.1.le).trans (add_le_add ?_ he)
  refine (eLpNorm_add_le hm2.neg hm3 hp.1.le).trans (add_le_add ?_ htr)
  rw [eLpNorm_neg]
  exact h2

private theorem translate_le {U K : Set PlaneCoord} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) {p : ℝ≥0∞} (hp : IsSobolevExponent p) {h : PlaneCoord → ℝ}
    {G : ℕ × ℕ → PlaneCoord → ℝ} (hG : HasChartWeakJet U 1 p h G) (hh0 : ∀ x ∉ K, h x = 0)
    (a : PlaneCoord) :
    eLpNorm (fun x => h (x - a) - h x) p volume ≤
      ENNReal.ofReal ‖a‖ * (eLpNorm (G (1, 0)) p (volume.restrict U) +
        eLpNorm (G (0, 1)) p (volume.restrict U)) := by
  obtain ⟨d, hd, hsub, ε₀, hε₀, hdata⟩ := exists_data hU hK hKU
  set V := thickening (d / 2) K with hV
  have hcl : closure V ⊆ cthickening (d / 2) K := closure_thickening_subset_cthickening _ _
  have hVU : IsChartRelCompact V U :=
    ⟨(hK.cthickening (r := d / 2)).of_isClosed_subset isClosed_closure hcl,
      hcl.trans ((cthickening_mono (by linarith) K).trans hsub)⟩
  obtain ⟨ε₁, hε₁, hjet⟩ := mollify_chartWeakJet U hU 1 p hp h G hG V isOpen_thickening hVU
  obtain ⟨hmem, _⟩ := memLp_of_jet hU hKU hG hh0
  have hloc : LocallyIntegrableOn h U volume := (hmem.locallyIntegrable hp.1.le).locallyIntegrableOn U
  have htend : Tendsto (fun δ => eLpNorm (fun x => mollify U δ h x - h x) p (volume.restrict U))
      (𝓝[>] 0) (𝓝 0) := mollify_tendsto_eLpNorm U hU p hp h (hmem.restrict U)
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), eLpNorm (fun x => h (x - a) - h x) p volume ≤
      eLpNorm (fun x => mollify U δ h x - h x) p (volume.restrict U) +
        ENNReal.ofReal ‖a‖ * (eLpNorm (G (1, 0)) p (volume.restrict U) +
          eLpNorm (G (0, 1)) p (volume.restrict U)) +
        eLpNorm (fun x => mollify U δ h x - h x) p (volume.restrict U) := by
    have hI : Set.Ioo 0 (min ε₀ ε₁) ∈ 𝓝[>] (0 : ℝ) :=
      Ioo_mem_nhdsWithin_Ioi ⟨le_rfl, lt_min hε₀ hε₁⟩
    filter_upwards [hI] with δ hδ
    have hδ0 : 0 < δ := hδ.1
    obtain ⟨_, hsmall⟩ := hdata δ ⟨hδ0, lt_of_lt_of_le hδ.2 (min_le_left _ _)⟩
    obtain ⟨φ, hφ⟩ : ∃ φ : PlaneCoord → ℝ, φ = mollify U δ h := ⟨_, rfl⟩
    have hvan : ∀ x, (∀ y ∈ K, d / 4 ≤ dist x y) → φ x = 0 := by
      intro x hx
      rw [hφ]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
      show h y * mollKer δ (x - y) = 0
      by_cases hy : y ∈ K
      · have h1 : δ * molRadius < ‖x - y‖ := by
          rw [← dist_eq_norm]
          exact lt_of_lt_of_le hsmall (hx y hy)
        rw [image_eq_zero_of_nmem_tsupport (mollKer_eq_zero hδ0 h1), mul_zero]
      · rw [hh0 y hy, zero_mul]
    have hC : ContDiff ℝ 1 φ := by
      rw [hφ]
      exact mollify_contDiff U hU δ hδ0 h hloc 1
    have hcs : HasCompactSupport φ := by
      refine HasCompactSupport.intro (hK.cthickening (r := d / 4)) fun x hx => hvan x fun y hy => ?_
      by_contra hcon
      exact hx (mem_cthickening_of_dist_le x y _ K hy (le_of_lt (not_le.1 hcon)))
    have hder : ∀ (v : PlaneCoord) (ab : ℕ × ℕ), ab ∈ chartMultiIndices 1 →
        chartDirectionWord ab = [v] →
        eLpNorm (fun x => fderiv ℝ φ x v) p volume ≤ eLpNorm (G ab) p (volume.restrict U) := by
      intro v ab hab hw
      have e : (fun x => fderiv ℝ φ x v) = V.indicator (mollify U δ (G ab)) := by
        funext x
        by_cases hx : x ∈ V
        · rw [indicator_of_mem hx]
          have h1 := hjet δ ⟨hδ0, lt_of_lt_of_le hδ.2 (min_le_right _ _)⟩ ab hab x hx
          rw [hw, ← hφ] at h1
          exact h1
        · rw [indicator_of_not_mem hx]
          have h0 : φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
            filter_upwards [ball_mem_nhds x (show (0 : ℝ) < d / 4 by positivity)] with x' hx'
            refine hvan x' fun y hy => ?_
            have h2 : d / 2 ≤ dist x y := by
              by_contra hcon
              exact hx (mem_thickening_iff.2 ⟨y, hy, not_le.1 hcon⟩)
            have h3 := dist_triangle x x' y
            rw [mem_ball, dist_comm] at hx'
            linarith
          rw [h0.fderiv_eq]
          simp
      rw [e]
      exact (eLpNorm_indicator_le _).trans
        (mollify_eLpNorm_le U hU δ hδ0 p hp.1.le (G ab) (hG ab hab).2)
    have herr : eLpNorm (fun x => φ x - h x) p volume =
        eLpNorm (fun x => mollify U δ h x - h x) p (volume.restrict U) := by
      have hi : U.indicator (fun x => φ x - h x) = fun x => φ x - h x := by
        refine indicator_eq_self.2 fun x hx => by_contra fun hxU => hx ?_
        have h1 : φ x = 0 := by
          refine hvan x fun y hy => ?_
          by_contra hcon
          exact hxU (hsub (mem_cthickening_of_dist_le x y d K hy (by linarith [not_le.1 hcon])))
        have h2 : h x = 0 := hh0 x fun hxK => hxU (hKU hxK)
        show φ x - h x = 0
        rw [h1, h2, sub_zero]
      conv_lhs => rw [← hi]
      rw [eLpNorm_indicator_eq_eLpNorm_restrict hU.measurableSet, hφ]
    exact translate_approx hp hmem.1 hC hcs a
      (hder (planeDir 0) (1, 0) mem10 (by simp [chartDirectionWord]))
      (hder (planeDir 1) (0, 1) mem01 (by simp [chartDirectionWord])) herr.le
  have hlim := (htend.add (tendsto_const_nhds (x := ENNReal.ofReal ‖a‖ *
    (eLpNorm (G (1, 0)) p (volume.restrict U) +
      eLpNorm (G (0, 1)) p (volume.restrict U))))).add htend
  have := ge_of_tendsto hlim hev
  rwa [zero_add, add_zero] at this

/-- The quantitative mollification error in `L^p`. -/
theorem mollify_error_le : ∀ {U : Set PlaneCoord} (_hU : IsOpen U) {K : Set PlaneCoord}
    (_hK : IsCompact K) (_hKU : K ⊆ U) {p : ℝ≥0∞} (_hp : IsSobolevExponent p),
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ C : ℝ, 0 < C ∧ ∀ (h : PlaneCoord → ℝ),
      IsChartSobolev U 1 p h → (∀ x ∉ K, h x = 0) → ∀ ε ∈ Set.Ioo 0 ε₀,
        eLpNorm (fun x => mollify U ε h x - h x) p (volume.restrict U) ≤
          ENNReal.ofReal (C * ε) * ENNReal.ofReal (chartSobolevNorm U 1 p h) := by
  intro U hU K hK hKU p hp
  obtain ⟨hp0, hpt, hq, hq0⟩ := toReal_pos_of hp
  obtain ⟨d, hd, hsub, ε₀, hε₀, hdata⟩ := exists_data hU hK hKU
  have hR := molRadius_pos
  refine ⟨ε₀, hε₀, 2 * molRadius, by positivity, fun h hs hh0 ε hε => ?_⟩
  have hε0 : 0 < ε := hε.1
  refine le_mul_norm hp hs ENNReal.ofReal_ne_top fun G hG => ?_
  obtain ⟨hmem, _⟩ := memLp_of_jet hU hKU hG hh0
  obtain ⟨hgood, _⟩ := hdata ε hε
  have hint : Integrable h volume := by
    have h1 : Integrable h (volume.restrict K) := by
      have : IsFiniteMeasure (volume.restrict K) := ⟨by
        rw [Measure.restrict_apply_univ]
        exact hK.measure_lt_top⟩
      exact (hmem.restrict K).integrable hp.1.le
    have hi : K.indicator h = h :=
      indicator_eq_self.2 fun x hx => by_contra fun hxK => hx (hh0 x hxK)
    rw [← hi]
    exact (integrable_indicator_iff hK.measurableSet).2 h1
  set g := hmem.1.mk h with hg
  have hae : h =ᵐ[volume] g := hmem.1.ae_eq_mk
  have hgm : Measurable g := hmem.1.stronglyMeasurable_mk.measurable
  have hgint : Integrable g volume := hint.congr hae
  have hmol : ∀ x, mollify U ε h x = ∫ t, g t * mollKer ε (x - t) := by
    intro x
    have h1 : mollify U ε h x = ∫ t, h t * mollKer ε (x - t) := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
      rw [hh0 y fun hyK => hy (hgood hyK), zero_mul]
    rw [h1]
    exact integral_congr_ae (hae.mono fun t ht => by show h t * _ = g t * _; rw [ht])
  set D : PlaneCoord → ℝ := fun x => (∫ t, g t * mollKer ε (x - t)) - g x with hD
  have hDae : (fun x => mollify U ε h x - h x) =ᵐ[volume] D :=
    hae.mono fun x hx => by
      show mollify U ε h x - h x = D x
      rw [hmol, hx]
  set S := eLpNorm (G (1, 0)) p (volume.restrict U) + eLpNorm (G (0, 1)) p (volume.restrict U)
    with hS
  set T := ENNReal.ofReal (ε * molRadius) * S with hT
  have hker : ∫⁻ z, ENNReal.ofReal (mollKer ε z) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal (mollKer_integrable hε0)
      (Eventually.of_forall fun x => mollKer_nonneg _ _), mollKer_integral hε0, ENNReal.ofReal_one]
  have hpt' : ∀ x, ‖D x‖ₑ ^ p.toReal ≤
      ∫⁻ z, ‖g (x - z) - g x‖ₑ ^ p.toReal * ENNReal.ofReal (mollKer ε z) := by
    intro x
    have hi1 : Integrable (fun t => g t * mollKer ε (x - t)) volume := by
      obtain ⟨Bk, hBk⟩ := (mollKer_continuous ε).bounded_above_of_compact_support
        (mollKer_compactSupport hε0)
      have hkm : AEStronglyMeasurable (fun t => mollKer ε (x - t)) volume :=
        ((mollKer_continuous ε).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      exact (hgint.bdd_mul' (c := Bk) hkm (Eventually.of_forall fun t => hBk _)).congr
        (Eventually.of_forall fun t => mul_comm _ _)
    have hi2 : Integrable (fun t => g x * mollKer ε (x - t)) volume :=
      ((mollKer_integrable hε0).comp_sub_left x).const_mul _
    have e : D x = ((fun t => g t - g x) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] mollKer ε) x := by
      show (∫ t, g t * mollKer ε (x - t)) - g x = ∫ t, (g t - g x) * mollKer ε (x - t)
      have e1 : (fun t => (g t - g x) * mollKer ε (x - t)) =
          fun t => g t * mollKer ε (x - t) - g x * mollKer ε (x - t) := by
        funext t
        rw [sub_mul]
      rw [e1, integral_sub hi1 hi2, integral_mul_left, mollKer_integral_sub hε0, mul_one]
    have h1 := nnnorm_conv_le (ε := ε) x (fun t => g t - g x)
    have h2 := jensen_kernel hε0 x (h := fun t => g t - g x)
      (hgm.sub measurable_const).aestronglyMeasurable hq
    rw [e]
    refine (ENNReal.rpow_le_rpow h1 hq0.le).trans (h2.trans (le_of_eq ?_))
    have hm' : Measurable fun z : PlaneCoord =>
        ‖g (x - z) - g x‖ₑ ^ p.toReal * ENNReal.ofReal (mollKer ε z) :=
      ((((hgm.comp (measurable_const.sub measurable_id)).sub
        measurable_const).nnnorm.coe_nnreal_ennreal).pow_const _).mul
        (mollKer_continuous ε).measurable.ennreal_ofReal
    rw [← (Measure.measurePreserving_sub_left (volume : Measure PlaneCoord) x).lintegral_comp hm']
    simp only [sub_sub_cancel]
  have htrans : ∀ z, mollKer ε z ≠ 0 → ∫⁻ x, ‖g (x - z) - g x‖ₑ ^ p.toReal ≤ T ^ p.toReal := by
    intro z hz
    have hzR : ‖z‖ ≤ ε * molRadius := by
      by_contra hcon
      exact hz (image_eq_zero_of_nmem_tsupport (mollKer_eq_zero hε0 (not_le.1 hcon)))
    have hae' : (fun x => g (x - z) - g x) =ᵐ[volume] fun x => h (x - z) - h x :=
      ((measurePreserving_sub_right volume z).quasiMeasurePreserving.ae_eq_comp hae.symm).sub
        hae.symm
    have h1 : eLpNorm (fun x => g (x - z) - g x) p volume ≤ T := by
      rw [eLpNorm_congr_ae hae']
      refine (translate_le hU hK hKU hp hG hh0 z).trans ?_
      exact mul_le_mul_right' (ENNReal.ofReal_le_ofReal hzR) _
    have h2 := ENNReal.rpow_le_rpow h1 hq0.le
    rw [eLpNorm_eq_lintegral_rpow_enorm hp0 hpt, ← ENNReal.rpow_mul,
      one_div_mul_cancel hq0.ne', ENNReal.rpow_one] at h2
    exact h2
  have hFm : AEMeasurable (Function.uncurry fun (x z : PlaneCoord) =>
      ‖g (x - z) - g x‖ₑ ^ p.toReal * ENNReal.ofReal (mollKer ε z)) (volume.prod volume) := by
    refine Measurable.aemeasurable ?_
    refine Measurable.mul ?_ ?_
    · exact (((hgm.comp (measurable_fst.sub measurable_snd)).sub
        (hgm.comp measurable_fst)).nnnorm.coe_nnreal_ennreal).pow_const _
    · exact ((mollKer_continuous ε).measurable.comp measurable_snd).ennreal_ofReal
  have htot : ∫⁻ x, ‖D x‖ₑ ^ p.toReal ≤ T ^ p.toReal := by
    refine (lintegral_mono hpt').trans ?_
    rw [lintegral_lintegral_swap hFm]
    calc ∫⁻ z, ∫⁻ x, ‖g (x - z) - g x‖ₑ ^ p.toReal * ENNReal.ofReal (mollKer ε z)
        ≤ ∫⁻ z, T ^ p.toReal * ENNReal.ofReal (mollKer ε z) := by
          refine lintegral_mono fun z => ?_
          rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
          by_cases hz : mollKer ε z = 0
          · rw [hz, ENNReal.ofReal_zero, mul_zero, mul_zero]
          · exact mul_le_mul_right' (htrans z hz) _
      _ = T ^ p.toReal := by
          rw [lintegral_const_mul _ (mollKer_continuous ε).measurable.ennreal_ofReal, hker,
            mul_one]
  have hDT : eLpNorm D p volume ≤ T := by
    rw [eLpNorm_eq_lintegral_rpow_enorm hp0 hpt]
    refine (ENNReal.rpow_le_rpow htot (by positivity)).trans (le_of_eq ?_)
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]
  have hSJ : S ≤ 2 * chartJetNormPow U 1 p G ^ (1 / p.toReal) := by
    rw [two_mul]
    exact add_le_add (jet_le hp G mem10) (jet_le hp G mem01)
  calc eLpNorm (fun x => mollify U ε h x - h x) p (volume.restrict U)
      ≤ eLpNorm (fun x => mollify U ε h x - h x) p volume :=
        eLpNorm_mono_measure _ Measure.restrict_le_self
    _ = eLpNorm D p volume := eLpNorm_congr_ae hDae
    _ ≤ T := hDT
    _ ≤ ENNReal.ofReal (ε * molRadius) * (2 * chartJetNormPow U 1 p G ^ (1 / p.toReal)) :=
        mul_le_mul_left' hSJ _
    _ = ENNReal.ofReal (2 * molRadius * ε) * chartJetNormPow U 1 p G ^ (1 / p.toReal) := by
        rw [← mul_assoc]
        congr 1
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

/-- Mollifications at a fixed scale are uniformly bounded and Lipschitz. -/
theorem mollify_lipschitz : ∀ {U : Set PlaneCoord} (_hU : IsOpen U) {K : Set PlaneCoord}
    (_hK : IsCompact K) (_hKU : K ⊆ U) {p : ℝ≥0∞} (_hp : IsSobolevExponent p),
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Set.Ioo 0 ε₀, ∃ L : ℝ, 0 < L ∧
      ∀ (h : PlaneCoord → ℝ), IsChartSobolev U 1 p h → (∀ x ∉ K, h x = 0) →
        (∀ x, |mollify U ε h x| ≤ L * chartSobolevNorm U 1 p h) ∧
        (∀ x y, |mollify U ε h x - mollify U ε h y| ≤
          L * chartSobolevNorm U 1 p h * ‖x - y‖) := by
  intro U hU K hK hKU p hp
  obtain ⟨hp0, hpt, hq, hq0⟩ := toReal_pos_of hp
  obtain ⟨d, hd, hsub, ε₀, hε₀, hdata⟩ := exists_data hU hK hKU
  refine ⟨ε₀, hε₀, fun ε hε => ?_⟩
  have hε0 : 0 < ε := hε.1
  obtain ⟨Bk, hBk⟩ := (mollKer_continuous ε).bounded_above_of_compact_support
    (mollKer_compactSupport hε0)
  have hK1 : ContDiff ℝ 1 (mollKer ε) := by
    have := mollKer_contDiff ε 1
    simpa using this
  obtain ⟨Lk, hLk⟩ := (hK1.continuous_fderiv le_rfl).bounded_above_of_compact_support
    ((mollKer_compactSupport hε0).fderiv ℝ)
  have hBk0 : 0 ≤ Bk := (norm_nonneg _).trans (hBk 0)
  have hLk0 : 0 ≤ Lk := (norm_nonneg _).trans (hLk 0)
  have hlip : ∀ a b : PlaneCoord, |mollKer ε a - mollKer ε b| ≤ Lk * ‖a - b‖ := by
    intro a b
    have := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := mollKer ε)
      (fun x _ => hK1.differentiable le_rfl x) (fun x _ => hLk x) (mem_univ b) (mem_univ a)
    simpa [Real.norm_eq_abs] using this
  set Vc : ℝ≥0∞ := volume K ^ (1 - 1 / p.toReal) with hVc
  have hex : 0 ≤ 1 - 1 / p.toReal := by
    have : 1 / p.toReal ≤ 1 := by
      rw [div_le_one hq0]
      exact hq
    linarith
  have hVct : Vc ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hex hK.measure_lt_top.ne
  refine ⟨(Bk + Lk + 1) * (Vc.toReal + 1), mul_pos (by linarith) (by
    have := ENNReal.toReal_nonneg (a := Vc)
    linarith), fun h hs hh0 => ?_⟩
  have hN0 : 0 ≤ chartSobolevNorm U 1 p h := ENNReal.toReal_nonneg
  obtain ⟨G0, hG0⟩ := id hs
  obtain ⟨hmem, _⟩ := memLp_of_jet hU hKU hG0 hh0
  have hi : K.indicator h = h :=
    indicator_eq_self.2 fun x hx => by_contra fun hxK => hx (hh0 x hxK)
  have hL1 : eLpNorm h 1 volume ≤ Vc * ENNReal.ofReal (chartSobolevNorm U 1 p h) := by
    refine le_mul_norm hp hs hVct fun G hG => ?_
    obtain ⟨_, hnorm⟩ := memLp_of_jet hU hKU hG hh0
    have h1 : eLpNorm h 1 volume = eLpNorm h 1 (volume.restrict K) := by
      conv_lhs => rw [← hi]
      exact eLpNorm_indicator_eq_eLpNorm_restrict hK.measurableSet
    have h2 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict K) (f := h)
      hp.1.le hmem.1.restrict
    rw [ENNReal.one_toReal, one_div_one, Measure.restrict_apply_univ] at h2
    rw [h1, mul_comm]
    refine h2.trans (mul_le_mul_right' ?_ _)
    refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
    rw [hnorm]
    exact jet_le hp G mem00
  have hint : Integrable h volume :=
    memℒp_one_iff_integrable.1 ⟨hmem.1,
      lt_of_le_of_lt hL1 (ENNReal.mul_lt_top hVct.lt_top ENNReal.ofReal_lt_top)⟩
  have hI : ∫ t, ‖h t‖ ≤ Vc.toReal * chartSobolevNorm U 1 p h := by
    rw [integral_norm_eq_lintegral_nnnorm hmem.1]
    have h1 : ∫⁻ t, ‖h t‖ₑ = eLpNorm h 1 volume := by
      rw [eLpNorm_one_eq_lintegral_enorm]
    show (∫⁻ t, ‖h t‖ₑ).toReal ≤ _
    rw [h1]
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top hVct ENNReal.ofReal_ne_top) hL1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hN0] at h2
  have hmol : ∀ x, mollify U ε h x = ∫ t, h t * mollKer ε (x - t) := by
    intro x
    obtain ⟨hgood, _⟩ := hdata ε hε
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
    rw [hh0 y fun hyK => hy (hgood hyK), zero_mul]
  have hii : ∀ x, Integrable (fun t => h t * mollKer ε (x - t)) volume := by
    intro x
    have hkm : AEStronglyMeasurable (fun t => mollKer ε (x - t)) volume :=
      ((mollKer_continuous ε).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    exact (hint.bdd_mul' (c := Bk) hkm (Eventually.of_forall fun t => hBk _)).congr
      (Eventually.of_forall fun t => mul_comm _ _)
  have hVt : 0 ≤ Vc.toReal := ENNReal.toReal_nonneg
  have hI0 : 0 ≤ ∫ t, ‖h t‖ := integral_nonneg fun _ => norm_nonneg _
  refine ⟨fun x => ?_, fun x y => ?_⟩
  · have h1 : ‖∫ t, h t * mollKer ε (x - t)‖ ≤ ∫ t, Bk * ‖h t‖ := by
      refine norm_integral_le_of_norm_le (hint.norm.const_mul _) (Eventually.of_forall fun t => ?_)
      rw [norm_mul, mul_comm Bk]
      exact mul_le_mul_of_nonneg_left (hBk _) (norm_nonneg _)
    rw [integral_mul_left, Real.norm_eq_abs] at h1
    rw [hmol]
    refine h1.trans ?_
    calc Bk * ∫ t, ‖h t‖ ≤ (Bk + Lk + 1) * (Vc.toReal * chartSobolevNorm U 1 p h) :=
          mul_le_mul (by linarith) hI hI0 (by linarith)
      _ ≤ (Bk + Lk + 1) * ((Vc.toReal + 1) * chartSobolevNorm U 1 p h) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hN0)
            (by linarith)
      _ = (Bk + Lk + 1) * (Vc.toReal + 1) * chartSobolevNorm U 1 p h := by ring
  · have h1 : ‖∫ t, (h t * mollKer ε (x - t) - h t * mollKer ε (y - t))‖ ≤
        ∫ t, (Lk * ‖x - y‖) * ‖h t‖ := by
      refine norm_integral_le_of_norm_le (hint.norm.const_mul _) (Eventually.of_forall fun t => ?_)
      rw [← mul_sub, norm_mul, mul_comm (Lk * ‖x - y‖)]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [Real.norm_eq_abs]
      have := hlip (x - t) (y - t)
      rwa [sub_sub_sub_cancel_right] at this
    rw [integral_sub (hii x) (hii y), integral_mul_left, Real.norm_eq_abs] at h1
    rw [hmol, hmol]
    refine h1.trans ?_
    have hxy := norm_nonneg (x - y)
    calc Lk * ‖x - y‖ * ∫ t, ‖h t‖
        ≤ (Bk + Lk + 1) * ‖x - y‖ * (Vc.toReal * chartSobolevNorm U 1 p h) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hxy) hI hI0
            (mul_nonneg (by linarith) hxy)
      _ ≤ (Bk + Lk + 1) * ‖x - y‖ * ((Vc.toReal + 1) * chartSobolevNorm U 1 p h) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hN0)
            (mul_nonneg (by linarith) hxy)
      _ = (Bk + Lk + 1) * (Vc.toReal + 1) * chartSobolevNorm U 1 p h * ‖x - y‖ := by ring

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich

end
