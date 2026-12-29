import Mathlib
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue.SobolevHelpers
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Family.MultiplierCont
import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel.Transport
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Base.Basic

/-!
# Translation continuity in `L²`, local `W^{m,2}`, and weighted Floer tail norms

Provides the three elementary continuity lemmas needed for moving compactly supported
stabilizations `M(τ)` and triple-preglued sections `G(τ)` continuously in `W^{k,2}_δ` / `W^{k-1,2}_δ`:
1. `tendsto_eLpNorm_comp_sub`: strong continuity of translation `v ↦ f (· - v)` in `L²(PlaneCoord)`;
2. `tendsto_chartSobolevNorm_translate`: continuity of translation `v ↦ f (· - v)` in `chartSobolevNorm`
   on a relatively compact open subset `W ⊂⊂ U`;
3. `tendsto_floerTailNorm_translate`: continuity of axial translation `c ↦ f (· - !₂[0, c])` in the
   exponentially weighted tail norm `floerTailNorm`.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleGeom

open Filter Topology Set MeasureTheory Metric
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
  (chartWeakDerivWord_comp_add_right)
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel (cnorm_le_sum)
open scoped ENNReal BigOperators

section WeakDerivHelpers

theorem measurePreserving_add_restrict (U : Set PlaneCoord) (v : PlaneCoord) :
    MeasurePreserving (fun y : PlaneCoord => y + v) (volume.restrict U)
      (volume.restrict ((fun y : PlaneCoord => y + v) '' U)) := by
  have hmp : MeasurePreserving (fun y : PlaneCoord => y + v) volume volume :=
    measurePreserving_add_right volume v
  have hme : MeasurableEmbedding (fun y : PlaneCoord => y + v) :=
    (Homeomorph.addRight v).measurableEmbedding
  have hpre : (fun y : PlaneCoord => y + v) ⁻¹' ((fun y : PlaneCoord => y + v) '' U) = U :=
    Set.preimage_image_eq U (add_left_injective v)
  have hres := hmp.restrict_preimage_emb hme ((fun y : PlaneCoord => y + v) '' U)
  rwa [hpre] at hres

theorem chartWeakDerivWord_mono {U V : Set PlaneCoord} (hVU : V ⊆ U)
    {w : List PlaneCoord} {f g : PlaneCoord → ℝ}
    (h : chartWeakDerivWord U w f g) : chartWeakDerivWord V w f g :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Base.weakWord_mono
    hVU w f g h

theorem chartWeakDerivWord_ae_zero (U : Set PlaneCoord) :
    ∀ (w : List PlaneCoord) {f : PlaneCoord → ℝ},
      f =ᵐ[volume.restrict U] (fun _ => (0 : ℝ)) → chartWeakDerivWord U w f (fun _ => 0)
  | [], _, h => h
  | _ :: w, _, h =>
    ⟨fun _ => 0, chartWeakDerivWord_ae_zero U w h,
      locallyIntegrableOn_const 0, locallyIntegrableOn_const 0, fun _ _ => by simp⟩

theorem chartWeakDeriv_neg (U : Set PlaneCoord) (d : PlaneCoord)
    {f g : PlaneCoord → ℝ} (h : chartWeakDeriv U d f g) :
    chartWeakDeriv U d (fun y => -f y) (fun y => -g y) := by
  refine ⟨h.1.neg, h.2.1.neg, fun φ hφ => ?_⟩
  have h1 : (fun y => -f y * fderiv ℝ φ y d) = fun y => -(f y * fderiv ℝ φ y d) := by ext y; ring
  have h2 : (fun y => -g y * φ y) = fun y => -(g y * φ y) := by ext y; ring
  rw [h1, h2, integral_neg, integral_neg, h.2.2 φ hφ]

theorem chartWeakDerivWord_neg (U : Set PlaneCoord) :
    ∀ (w : List PlaneCoord) {f g : PlaneCoord → ℝ},
      chartWeakDerivWord U w f g → chartWeakDerivWord U w (fun y => -f y) (fun y => -g y)
  | [], _, _, h => h.neg
  | d :: w, _, _, ⟨h0, hw, hd⟩ => ⟨fun y => -h0 y, chartWeakDerivWord_neg U w hw, chartWeakDeriv_neg U d hd⟩

private theorem chartWeakDeriv_add {U : Set PlaneCoord} (hU : IsOpen U) {d : PlaneCoord}
    {f₁ g₁ f₂ g₂ : PlaneCoord → ℝ}
    (h₁ : chartWeakDeriv U d f₁ g₁) (h₂ : chartWeakDeriv U d f₂ g₂) :
    chartWeakDeriv U d (fun y => f₁ y + f₂ y) (fun y => g₁ y + g₂ y) := by
  refine ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, fun φ hφ => ?_⟩
  have hK : IsCompact (tsupport φ) := hφ.2.1
  have hsubd : tsupport (fun x => fderiv ℝ φ x d) ⊆ tsupport φ := by
    refine closure_minimal (fun x hx => ?_) isClosed_closure
    by_contra hnot
    have h0 : φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with y hy
      exact image_eq_zero_of_nmem_tsupport hy
    have hd0 : fderiv ℝ φ x = 0 := by rw [h0.fderiv_eq, fderiv_const]; rfl
    exact hx (by simp [hd0])
  have hKd : IsCompact (tsupport (fun x => fderiv ℝ φ x d)) :=
    hK.of_isClosed_subset isClosed_closure hsubd
  have hint : ∀ (u : PlaneCoord → ℝ), LocallyIntegrableOn u U volume →
      ∀ (χ : PlaneCoord → ℝ), Continuous χ → IsCompact (tsupport χ) → tsupport χ ⊆ U →
      IntegrableOn (fun x => u x * χ x) U volume := by
    intro u hu χ hχ hKχ hsubχ
    have hnorm : Continuous (fun x => ‖χ x‖) := hχ.norm
    obtain ⟨C, hC⟩ := hKχ.exists_bound_of_continuousOn hnorm.continuousOn
    have huK : IntegrableOn u (tsupport χ) volume :=
      hu.integrableOn_compact_subset hsubχ hKχ
    have hintK : Integrable (fun x => u x * χ x) (volume.restrict (tsupport χ)) := by
      refine (huK.norm.const_mul (max C 0)).mono'
        (huK.aestronglyMeasurable.mul hχ.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem (isClosed_tsupport χ).measurableSet] with x hx
      rw [norm_mul, mul_comm]
      have hCx : ‖χ x‖ ≤ C := by simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hC x hx
      exact mul_le_mul_of_nonneg_right (hCx.trans (le_max_left _ _)) (norm_nonneg _)
    have hind_int : Integrable ((tsupport χ).indicator (fun x => u x * χ x)) volume :=
      (integrable_indicator_iff (isClosed_tsupport χ).measurableSet).2 hintK
    refine hind_int.integrableOn.congr_fun ?_ hU.measurableSet
    intro x _
    by_cases hx : x ∈ tsupport χ
    · simp [hx]
    · simp [hx, image_eq_zero_of_nmem_tsupport hx]
  have hd_cont : Continuous (fun x => fderiv ℝ φ x d) :=
    ((hφ.1 1).continuous_fderiv le_rfl).clm_apply continuous_const
  have hi1 := hint f₁ h₁.1 _ hd_cont hKd (hsubd.trans hφ.2.2)
  have hi2 := hint f₂ h₂.1 _ hd_cont hKd (hsubd.trans hφ.2.2)
  have hj1 := hint g₁ h₁.2.1 φ (hφ.1 0).continuous hK hφ.2.2
  have hj2 := hint g₂ h₂.2.1 φ (hφ.1 0).continuous hK hφ.2.2
  have hlhs : (fun x => (f₁ x + f₂ x) * fderiv ℝ φ x d) =
      fun x => f₁ x * fderiv ℝ φ x d + f₂ x * fderiv ℝ φ x d := by ext x; ring
  have hrhs : (fun x => (g₁ x + g₂ x) * φ x) = fun x => g₁ x * φ x + g₂ x * φ x := by ext x; ring
  rw [hlhs, hrhs, integral_add hi1 hi2, integral_add hj1 hj2, h₁.2.2 φ hφ, h₂.2.2 φ hφ]
  ring

theorem chartWeakDerivWord_add {U : Set PlaneCoord} (hU : IsOpen U) :
    ∀ (w : List PlaneCoord) {f₁ g₁ f₂ g₂ : PlaneCoord → ℝ},
      chartWeakDerivWord U w f₁ g₁ → chartWeakDerivWord U w f₂ g₂ →
      chartWeakDerivWord U w (fun y => f₁ y + f₂ y) (fun y => g₁ y + g₂ y)
  | [], _, _, _, _, h₁, h₂ => h₁.add h₂
  | _ :: rest, _, _, _, _, ⟨m₁, hm₁, hg₁⟩, ⟨m₂, hm₂, hg₂⟩ =>
    ⟨fun y => m₁ y + m₂ y, chartWeakDerivWord_add hU rest hm₁ hm₂, chartWeakDeriv_add hU hg₁ hg₂⟩

theorem isChartSobolev_mono {U V : Set PlaneCoord} (hVU : V ⊆ U) {m : ℕ} {f : PlaneCoord → ℝ}
    (hf : IsChartSobolev U m 2 f) : IsChartSobolev V m 2 f := by
  obtain ⟨G, hG⟩ := hf
  exact ⟨G, fun ab hab => ⟨chartWeakDerivWord_mono hVU (hG ab hab).1,
    (hG ab hab).2.mono_measure (Measure.restrict_mono hVU le_rfl)⟩⟩

end WeakDerivHelpers

section L2Translation

/-- Strong continuity of translation `v ↦ f (· - v)` in `L²(PlaneCoord, volume)`. -/
theorem tendsto_eLpNorm_comp_sub {f : PlaneCoord → ℝ} (hf : Memℒp f 2 volume) :
    Tendsto (fun v : PlaneCoord => eLpNorm (fun y => f (y - v) - f y) 2 volume) (𝓝 0) (𝓝 0) := by
  have h20 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2t : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have h2le : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  have hη3 : η / 3 ≠ 0 := (ENNReal.div_pos hη.ne' (by norm_num)).ne'
  obtain ⟨φ, hφc, hφ_sub, hφ, hφL⟩ := hf.exists_hasCompactSupport_eLpNorm_sub_le h2t hη3
  set S : Set PlaneCoord := cthickening 1 (tsupport φ)
  have hSc : IsCompact S := hφc.isCompact.cthickening
  have hSm : MeasurableSet S := isClosed_cthickening.measurableSet
  set volS : ℝ≥0∞ := (volume S) ^ (1 / (2 : ℝ≥0∞).toReal)
  have hvolS_ne : volS ≠ ∞ :=
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) hSc.measure_lt_top.ne).ne
  obtain ⟨d, hd_pos, hdc⟩ := ENNReal.exists_nnreal_pos_mul_lt hvolS_ne hη3
  have huc : UniformContinuous φ := hφc.uniformContinuous_of_continuous hφ
  rw [Metric.uniformContinuous_iff] at huc
  obtain ⟨r, hr_pos, hr⟩ := huc (d : ℝ) (by exact_mod_cast hd_pos)
  filter_upwards [Metric.ball_mem_nhds (0 : PlaneCoord) (lt_min one_pos hr_pos)] with v hv
  have hv_norm : ‖v‖ < min 1 r := by simpa [Metric.mem_ball, dist_zero_right] using hv
  have hv1 : ‖v‖ < 1 := lt_of_lt_of_le hv_norm (min_le_left _ _)
  have hvr : ‖v‖ < r := lt_of_lt_of_le hv_norm (min_le_right _ _)
  have hmp : MeasurePreserving (fun y : PlaneCoord => y - v) volume volume :=
    measurePreserving_sub_right volume v
  let g0 : PlaneCoord → ℝ := fun y => f y - φ y
  let g1 : PlaneCoord → ℝ := g0 ∘ (fun y => y - v)
  let g2 : PlaneCoord → ℝ := fun y => φ (y - v) - φ y
  let g3 : PlaneCoord → ℝ := fun y => φ y - f y
  have hsplit : (fun y : PlaneCoord => f (y - v) - f y) = g1 + (g2 + g3) := by
    ext y; simp only [Pi.add_apply, Function.comp_apply, g1, g0, g2, g3]; ring
  have hg0_aesm : AEStronglyMeasurable g0 volume :=
    hf.aestronglyMeasurable.sub hφL.aestronglyMeasurable
  have hg1_aesm : AEStronglyMeasurable g1 volume := hg0_aesm.comp_measurePreserving hmp
  have hg2_aesm : AEStronglyMeasurable g2 volume :=
    ((hφ.comp (continuous_id.sub continuous_const)).sub hφ).aestronglyMeasurable
  have hg3_aesm : AEStronglyMeasurable g3 volume :=
    hφL.aestronglyMeasurable.sub hf.aestronglyMeasurable
  have htri1 : eLpNorm (g1 + (g2 + g3)) 2 volume ≤
      eLpNorm g1 2 volume + eLpNorm (g2 + g3) 2 volume :=
    eLpNorm_add_le hg1_aesm (hg2_aesm.add hg3_aesm) h2le
  have htri2 : eLpNorm (g2 + g3) 2 volume ≤ eLpNorm g2 2 volume + eLpNorm g3 2 volume :=
    eLpNorm_add_le hg2_aesm hg3_aesm h2le
  have hterm1 : eLpNorm g1 2 volume ≤ η / 3 := by
    have heq : eLpNorm g1 2 volume = eLpNorm g0 2 volume :=
      eLpNorm_comp_measurePreserving hg0_aesm hmp
    rw [heq]
    exact hφ_sub
  have hterm3 : eLpNorm g3 2 volume ≤ η / 3 := by
    have hneg : g3 = -(f - φ) := by ext y; simp only [Pi.neg_apply, Pi.sub_apply, g3]; ring
    rw [hneg, eLpNorm_neg]
    exact hφ_sub
  have hterm2 : eLpNorm g2 2 volume ≤ η / 3 := by
    have hbd : ∀ y : PlaneCoord, ‖g2 y‖ ≤ S.indicator (fun _ => (d : ℝ)) y := by
      intro y
      by_cases hyS : y ∈ S
      · rw [indicator_of_mem hyS]
        have hdist : dist (y - v) y < r := by
          rw [dist_eq_norm, show y - v - y = -v by abel, norm_neg]
          exact hvr
        exact (hr hdist).le
      · rw [indicator_of_not_mem hyS]
        have hy_not : y ∉ tsupport φ := fun h =>
          hyS (Metric.mem_cthickening_iff.2 (by rw [EMetric.infEdist_zero_of_mem h]; exact zero_le _))
        have hyv_not : y - v ∉ tsupport φ := fun h =>
          hyS (Metric.mem_cthickening_iff.2 ((EMetric.infEdist_le_edist_of_mem h).trans
            (by rw [edist_dist, dist_eq_norm, show y - (y - v) = v by abel]
                exact ENNReal.ofReal_le_ofReal hv1.le)))
        have h1 : φ y = 0 := image_eq_zero_of_nmem_tsupport hy_not
        have h2 : φ (y - v) = 0 := image_eq_zero_of_nmem_tsupport hyv_not
        simp [g2, h1, h2]
    have hle : eLpNorm g2 2 volume ≤ eLpNorm (S.indicator (fun _ : PlaneCoord => (d : ℝ))) 2 volume :=
      eLpNorm_mono_real hbd
    have hind : eLpNorm (S.indicator (fun _ : PlaneCoord => (d : ℝ))) 2 volume =
        (d : ℝ≥0∞) * volS := by
      rw [eLpNorm_indicator_const hSm h20 h2t]
      simp [volS, Real.enorm_eq_ofReal (NNReal.coe_nonneg d)]
    exact hle.trans (by rw [hind]; exact hdc.le)
  rw [hsplit]
  calc eLpNorm (g1 + (g2 + g3)) 2 volume
      ≤ eLpNorm g1 2 volume + eLpNorm (g2 + g3) 2 volume := htri1
    _ ≤ eLpNorm g1 2 volume + (eLpNorm g2 2 volume + eLpNorm g3 2 volume) :=
        add_le_add_left htri2 _
    _ ≤ η / 3 + (η / 3 + η / 3) := add_le_add hterm1 (add_le_add hterm2 hterm3)
    _ = η := by rw [← add_assoc, ENNReal.add_thirds]

end L2Translation

section ChartSobolevTranslation

/-- Translation continuity in `chartSobolevNorm` on a relatively compact open subset `W ⊂⊂ U`. -/
theorem tendsto_chartSobolevNorm_translate {U W : Set PlaneCoord} (hU : IsOpen U) (hW : IsOpen W)
    (hK : IsCompact (closure W)) (hWU : closure W ⊆ U) {m : ℕ} {f : PlaneCoord → ℝ}
    (hf : IsChartSobolev U m 2 f) :
    Tendsto (fun v : PlaneCoord => chartSobolevNorm W m 2 (fun y => f (y - v) - f y))
      (𝓝 0) (𝓝 0) := by
  obtain ⟨G, hG⟩ := hf
  have hsub_open : IsOpen {z : PlaneCoord × PlaneCoord | z.2 - z.1 ∈ U} :=
    hU.preimage (continuous_snd.sub continuous_fst)
  have hsub_mem : ({(0 : PlaneCoord)} : Set PlaneCoord) ×ˢ closure W ⊆
      {z : PlaneCoord × PlaneCoord | z.2 - z.1 ∈ U} := by
    rintro ⟨v, y⟩ ⟨hv, hy⟩
    rw [Set.mem_singleton_iff] at hv; subst hv
    simpa using hWU hy
  obtain ⟨V₀, _, hV₀o, _, h0V, hWV, hprod⟩ :=
    generalized_tube_lemma isCompact_singleton hK hsub_open hsub_mem
  have hV₀_nhds : V₀ ∈ 𝓝 (0 : PlaneCoord) := hV₀o.mem_nhds (h0V rfl)
  let G0 : ℕ × ℕ → PlaneCoord → ℝ := fun ab => U.indicator (G ab)
  have hG0_mem : ∀ ab ∈ chartMultiIndices m, Memℒp (G0 ab) 2 volume := fun ab hab =>
    (memℒp_indicator_iff_restrict hU.measurableSet).2 (hG ab hab).2
  have hG0_tend : ∀ ab ∈ chartMultiIndices m,
      Tendsto (fun v : PlaneCoord => (eLpNorm (fun y => G0 ab (y - v) - G0 ab y) 2 volume).toReal)
        (𝓝 0) (𝓝 0) := fun ab hab => by
    have h1 := tendsto_eLpNorm_comp_sub (hG0_mem ab hab)
    have h2 := (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp h1
    simpa using h2
  have hsum_tend : Tendsto (fun v : PlaneCoord =>
      ∑ ab ∈ chartMultiIndices m, (eLpNorm (fun y => G0 ab (y - v) - G0 ab y) 2 volume).toReal)
      (𝓝 0) (𝓝 0) := by
    simpa using tendsto_finset_sum (chartMultiIndices m) hG0_tend
  refine squeeze_zero_norm' ?_ hsum_tend
  filter_upwards [hV₀_nhds] with v hv
  have hW_sub_U : W ⊆ U := subset_closure.trans hWU
  have hWv_sub_U : (fun y => y + (-v)) '' W ⊆ U := by
    rintro _ ⟨y, hy, rfl⟩
    have hmem := hprod (Set.mk_mem_prod hv (hWV (subset_closure hy)))
    simpa [sub_eq_add_neg] using hmem
  have hjet : HasChartWeakJet W m 2 (fun y => f (y - v) - f y)
      (fun ab y => G ab (y - v) - G ab y) := by
    intro ab hab
    have hweak1 : chartWeakDerivWord W (chartDirectionWord ab) (fun y => f (y - v))
        (fun y => G ab (y - v)) := by
      have hw := chartWeakDerivWord_comp_add_right (U := W) (v := -v) (chartDirectionWord ab)
        (chartWeakDerivWord_mono hWv_sub_U (hG ab hab).1)
      simpa only [sub_eq_add_neg] using hw
    have hweak2 : chartWeakDerivWord W (chartDirectionWord ab) f (G ab) :=
      chartWeakDerivWord_mono hW_sub_U (hG ab hab).1
    have hweak_sub : chartWeakDerivWord W (chartDirectionWord ab) (fun y => f (y - v) - f y)
        (fun y => G ab (y - v) - G ab y) := by
      simpa only [sub_eq_add_neg] using
        chartWeakDerivWord_add hW (chartDirectionWord ab) hweak1
          (chartWeakDerivWord_neg W (chartDirectionWord ab) hweak2)
    have hmem1 : Memℒp (fun y => G ab (y - v)) 2 (volume.restrict W) := by
      have hmp := measurePreserving_add_restrict W (-v)
      have h1 := ((hG ab hab).2.mono_measure (Measure.restrict_mono hWv_sub_U le_rfl)).comp_measurePreserving hmp
      simpa only [sub_eq_add_neg] using h1
    have hmem2 : Memℒp (G ab) 2 (volume.restrict W) :=
      (hG ab hab).2.mono_measure (Measure.restrict_mono hW_sub_U le_rfl)
    exact ⟨hweak_sub, hmem1.sub hmem2⟩
  have hcnorm_nonneg : 0 ≤ chartSobolevNorm W m 2 (fun y => f (y - v) - f y) :=
    ENNReal.toReal_nonneg
  rw [Real.norm_of_nonneg hcnorm_nonneg]
  refine (cnorm_le_sum hW hjet).trans (Finset.sum_le_sum fun ab hab => ?_)
  have hle_enorm : eLpNorm (fun y => G ab (y - v) - G ab y) 2 (volume.restrict W) ≤
      eLpNorm (fun y => G0 ab (y - v) - G0 ab y) 2 volume := by
    have hae : (fun y => G ab (y - v) - G ab y) =ᵐ[volume.restrict W]
        (fun y => G0 ab (y - v) - G0 ab y) := by
      filter_upwards [ae_restrict_mem hW.measurableSet] with y hy
      have hyU : y ∈ U := hW_sub_U hy
      have hyvU : y - v ∈ U := by
        have := hWv_sub_U ⟨y, hy, rfl⟩
        simpa [sub_eq_add_neg] using this
      simp [G0, indicator_of_mem hyU, indicator_of_mem hyvU]
    rw [eLpNorm_congr_ae hae]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  have hfin : eLpNorm (fun y => G0 ab (y - v) - G0 ab y) 2 volume ≠ ⊤ := by
    have hmp : MeasurePreserving (fun y : PlaneCoord => y - v) volume volume :=
      measurePreserving_sub_right volume v
    exact (((hG0_mem ab hab).comp_measurePreserving hmp).sub (hG0_mem ab hab)).eLpNorm_lt_top.ne
  exact ENNReal.toReal_mono hfin hle_enorm

end ChartSobolevTranslation

section TailTranslation

private lemma measurableSet_endPeriod (N : ℝ) : MeasurableSet (endPeriod N) := by
  have heq : endPeriod N =
      {y : PlaneCoord | (0 : ℝ) ≤ y 0} ∩ ({y : PlaneCoord | y 0 < (1 : ℝ)} ∩
        {y : PlaneCoord | N ≤ y 1}) := by
    ext y; simp [endPeriod]
  rw [heq]
  exact (measurableSet_le measurable_const (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable).inter
    ((measurableSet_lt (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable measurable_const).inter
      (measurableSet_le measurable_const (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable))

/-- Translation continuity in the exponentially weighted Floer tail norm `floerTailNorm`. -/
theorem tendsto_floerTailNorm_translate {n m : ℕ} {δ N M c₀ : ℝ}
    (hNM : N + c₀ + 1 ≤ M) {f : PlaneCoord → Fin n → ℝ}
    (hf : IsFloerTail m δ N f) :
    Tendsto (fun c : ℝ => floerTailNorm m δ M
      (fun y => f (y - !₂[0, c]) - f (y - !₂[0, c₀]))) (𝓝 c₀) (𝓝 0) := by
  obtain ⟨G, hG, hfin⟩ := hf
  have hOpenM : IsOpen (endStrip M) :=
    isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous
  let N₁ : ℝ := N + 1 / 4
  have hN₁_sub_strip : endPeriod N₁ ⊆ endStrip N := fun y hy => by
    change N < y 1; dsimp only [N₁] at hy; linarith [hy.2.2]
  have hN₁_sub_period : endPeriod N₁ ⊆ endPeriod N := fun y hy =>
    ⟨hy.1, hy.2.1, by dsimp only [N₁] at hy; linarith [hy.2.2]⟩
  -- Weighted `L²(volume)` functions `H i ab z = 1_{endPeriod N₁}(z) * G i ab z * exp (δ * z 1)`.
  let H : Fin n → ℕ × ℕ → PlaneCoord → ℝ := fun i ab =>
    (endPeriod N₁).indicator (fun z => G i ab z * Real.exp (δ * z 1))
  have hH_mem : ∀ i (ab : ℕ × ℕ), ab ∈ chartMultiIndices m → Memℒp (H i ab) 2 volume := by
    intro i ab hab
    rw [memℒp_indicator_iff_restrict (measurableSet_endPeriod N₁)]
    have hlt_i : ∫⁻ y in endPeriod N₁, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1)) < ⊤ := by
      unfold floerTailJetPow at hfin
      have h1 : (∑ ab' ∈ chartMultiIndices m,
          ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i ab' y) ^ 2 * Real.exp (2 * δ * y 1))) < ⊤ :=
        lt_of_le_of_lt
          (Finset.single_le_sum (f := fun j => ∑ ab' ∈ chartMultiIndices m,
            ∫⁻ y in endPeriod N, ENNReal.ofReal ((G j ab' y) ^ 2 * Real.exp (2 * δ * y 1)))
            (fun _ _ => zero_le _) (Finset.mem_univ i)) hfin
      have h2 : ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i ab y) ^ 2 * Real.exp (2 * δ * y 1)) < ⊤ :=
        lt_of_le_of_lt
          (Finset.single_le_sum (f := fun ab' =>
            ∫⁻ y in endPeriod N, ENNReal.ofReal ((G i ab' y) ^ 2 * Real.exp (2 * δ * y 1)))
            (fun _ _ => zero_le _) hab) h1
      exact lt_of_le_of_lt (lintegral_mono_set hN₁_sub_period) h2
    have haesm : AEStronglyMeasurable (fun z : PlaneCoord => G i ab z * Real.exp (δ * z 1))
        (volume.restrict (endPeriod N₁)) :=
      ((hG i ab hab).2.2.mono_measure (Measure.restrict_mono hN₁_sub_strip le_rfl)).mul
        ((Real.continuous_exp.comp ((continuous_const (y := δ)).mul
          (EuclideanSpace.proj (1 : Fin 2)).continuous)).aestronglyMeasurable)
    refine ⟨haesm, ?_⟩
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
    refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
    have heq : (∫⁻ z in endPeriod N₁, ‖G i ab z * Real.exp (δ * z 1)‖ₑ ^ (2 : ℝ)) =
        ∫⁻ z in endPeriod N₁, ENNReal.ofReal ((G i ab z) ^ 2 * Real.exp (2 * δ * z 1)) := by
      refine lintegral_congr fun z => ?_
      rw [ENNReal.rpow_two, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
        sq_abs, mul_pow, ← Real.exp_nat_mul]
      congr 2; ring
    have h2r : ((2 : ℝ≥0∞).toReal) = (2 : ℝ) := by norm_num
    rw [h2r, heq]
    exact hlt_i.ne
  let shiftVec : ℝ → PlaneCoord := fun c => !₂[0, c]
  have hshift_cont : Continuous shiftVec := by
    have : shiftVec = fun c : ℝ => c • planeDir 1 := by
      ext c j; fin_cases j <;> simp [shiftVec, planeDir]
    rw [this]; exact continuous_id.smul continuous_const
  let termBound : Fin n → ℕ × ℕ → ℝ → ℝ := fun i ab c =>
    (|Real.exp (δ * c) - Real.exp (δ * c₀)| * (eLpNorm (H i ab) 2 volume).toReal +
      Real.exp (δ * c₀) *
        (eLpNorm (fun y => H i ab (y - shiftVec (c - c₀)) - H i ab y) 2 volume).toReal) ^ 2
  have hterm_tend : ∀ i (ab : ℕ × ℕ), ab ∈ chartMultiIndices m →
      Tendsto (termBound i ab) (𝓝 c₀) (𝓝 0) := by
    intro i ab hab
    have hexp_tend : Tendsto (fun c : ℝ => |Real.exp (δ * c) - Real.exp (δ * c₀)|) (𝓝 c₀) (𝓝 0) := by
      have h1 : Tendsto (fun c : ℝ => Real.exp (δ * c) - Real.exp (δ * c₀)) (𝓝 c₀) (𝓝 0) := by
        have hc_exp : Continuous (fun c : ℝ => Real.exp (δ * c)) :=
          Real.continuous_exp.comp ((continuous_const (y := δ)).mul continuous_id)
        simpa using (hc_exp.tendsto c₀).sub_const (Real.exp (δ * c₀))
      simpa using h1.abs
    have htr_tend : Tendsto (fun c : ℝ =>
        (eLpNorm (fun y => H i ab (y - shiftVec (c - c₀)) - H i ab y) 2 volume).toReal)
        (𝓝 c₀) (𝓝 0) := by
      have h0 : Tendsto (fun c : ℝ => shiftVec (c - c₀)) (𝓝 c₀) (𝓝 0) := by
        have h1 : shiftVec (c₀ - c₀) = 0 := by ext j; fin_cases j <;> simp [shiftVec]
        rw [← h1]
        exact (hshift_cont.comp (continuous_id.sub continuous_const)).tendsto c₀
      have h2 := (tendsto_eLpNorm_comp_sub (hH_mem i ab hab)).comp h0
      have h3 := (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp h2
      simpa using h3
    have hsum : Tendsto (fun c : ℝ =>
        |Real.exp (δ * c) - Real.exp (δ * c₀)| * (eLpNorm (H i ab) 2 volume).toReal +
          Real.exp (δ * c₀) *
            (eLpNorm (fun y => H i ab (y - shiftVec (c - c₀)) - H i ab y) 2 volume).toReal)
        (𝓝 c₀) (𝓝 0) := by
      simpa using (hexp_tend.mul_const _).add (htr_tend.const_mul _)
    simpa [termBound] using hsum.pow 2
  have htot_tend : Tendsto (fun c : ℝ =>
      Real.sqrt (∑ i : Fin n, ∑ ab ∈ chartMultiIndices m, termBound i ab c)) (𝓝 c₀) (𝓝 0) := by
    have hsum : Tendsto (fun c : ℝ => ∑ i : Fin n, ∑ ab ∈ chartMultiIndices m, termBound i ab c)
        (𝓝 c₀) (𝓝 0) := by
      have h := tendsto_finset_sum Finset.univ fun i _ =>
        tendsto_finset_sum (chartMultiIndices m) fun ab hab => hterm_tend i ab hab
      simpa using h
    simpa using hsum.sqrt
  refine squeeze_zero_norm' ?_ htot_tend
  filter_upwards [Metric.ball_mem_nhds c₀ (by norm_num : (0 : ℝ) < 1 / 2)] with c hc
  have hc_abs : |c - c₀| < 1 / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hc
  have hshift_sub : ∀ c' : ℝ, |c' - c₀| < 1 / 2 →
      (fun y : PlaneCoord => y + (-shiftVec c')) '' endStrip M ⊆ endStrip N := by
    rintro c' hc' _ ⟨y, hy, rfl⟩
    have hyM : M < y 1 := hy
    have h1 : (y + (-shiftVec c')) 1 = y 1 - c' := by simp [shiftVec, sub_eq_add_neg]
    change N < (y + (-shiftVec c')) 1
    rw [h1]; linarith [abs_lt.1 hc']
  have hjet : FloerTailJet m M (fun y => f (y - shiftVec c) - f (y - shiftVec c₀))
      (fun i ab y => G i ab (y - shiftVec c) - G i ab (y - shiftVec c₀)) := by
    intro i ab hab
    have hw1 : chartWeakDerivWord (endStrip M) (chartDirectionWord ab)
        (fun y => f (y - shiftVec c) i) (fun y => G i ab (y - shiftVec c)) := by
      have hw := chartWeakDerivWord_comp_add_right (U := endStrip M) (v := -shiftVec c)
        (chartDirectionWord ab) (chartWeakDerivWord_mono (hshift_sub c hc_abs) (hG i ab hab).1)
      simpa only [sub_eq_add_neg] using hw
    have hw2 : chartWeakDerivWord (endStrip M) (chartDirectionWord ab)
        (fun y => f (y - shiftVec c₀) i) (fun y => G i ab (y - shiftVec c₀)) := by
      have hw := chartWeakDerivWord_comp_add_right (U := endStrip M) (v := -shiftVec c₀)
        (chartDirectionWord ab)
        (chartWeakDerivWord_mono (hshift_sub c₀ (by simp)) (hG i ab hab).1)
      simpa only [sub_eq_add_neg] using hw
    have hw_sub : chartWeakDerivWord (endStrip M) (chartDirectionWord ab)
        (fun y => (f (y - shiftVec c) - f (y - shiftVec c₀)) i)
        (fun y => G i ab (y - shiftVec c) - G i ab (y - shiftVec c₀)) := by
      simpa only [Pi.sub_apply, sub_eq_add_neg] using
        chartWeakDerivWord_add hOpenM (chartDirectionWord ab) hw1
          (chartWeakDerivWord_neg (endStrip M) (chartDirectionWord ab) hw2)
    have hper : Function.Periodic
        (fun y => G i ab (y - shiftVec c) - G i ab (y - shiftVec c₀)) (planeDir 0) := fun y => by
      dsimp only
      have heq1 : y + planeDir 0 - shiftVec c = (y - shiftVec c) + planeDir 0 := by abel
      have heq2 : y + planeDir 0 - shiftVec c₀ = (y - shiftVec c₀) + planeDir 0 := by abel
      rw [heq1, heq2, (hG i ab hab).2.1, (hG i ab hab).2.1]
    have haesm1 : AEStronglyMeasurable (fun y => G i ab (y - shiftVec c))
        (volume.restrict (endStrip M)) := by
      have hmp := measurePreserving_add_restrict (endStrip M) (-shiftVec c)
      simpa only [sub_eq_add_neg] using
        ((hG i ab hab).2.2.mono_measure (Measure.restrict_mono (hshift_sub c hc_abs) le_rfl)).comp_measurePreserving hmp
    have haesm2 : AEStronglyMeasurable (fun y => G i ab (y - shiftVec c₀))
        (volume.restrict (endStrip M)) := by
      have hmp := measurePreserving_add_restrict (endStrip M) (-shiftVec c₀)
      simpa only [sub_eq_add_neg] using
        ((hG i ab hab).2.2.mono_measure (Measure.restrict_mono (hshift_sub c₀ (by simp)) le_rfl)).comp_measurePreserving hmp
    exact ⟨hw_sub, hper, haesm1.sub haesm2⟩
  have hpow_le : floerTailJetPow m δ M
      (fun i ab y => G i ab (y - shiftVec c) - G i ab (y - shiftVec c₀)) ≤
      ENNReal.ofReal (∑ i : Fin n, ∑ ab ∈ chartMultiIndices m, termBound i ab c) := by
    unfold floerTailJetPow
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    refine Finset.sum_le_sum fun ab hab => ?_
    have hHmem := hH_mem i ab hab
    have hmp_c : MeasurePreserving (fun y : PlaneCoord => y - shiftVec c) volume volume :=
      measurePreserving_sub_right volume (shiftVec c)
    have hmp_c0 : MeasurePreserving (fun y : PlaneCoord => y - shiftVec c₀) volume volume :=
      measurePreserving_sub_right volume (shiftVec c₀)
    have hid : ∀ y ∈ endPeriod M,
        (G i ab (y - shiftVec c) - G i ab (y - shiftVec c₀)) * Real.exp (δ * y 1) =
          (Real.exp (δ * c) - Real.exp (δ * c₀)) * H i ab (y - shiftVec c) +
            Real.exp (δ * c₀) * (H i ab (y - shiftVec c) - H i ab (y - shiftVec c₀)) := by
      intro y hy
      have hyc : y - shiftVec c ∈ endPeriod N₁ := by
        refine ⟨?_, ?_, ?_⟩
        · simpa [shiftVec] using hy.1
        · simpa [shiftVec] using hy.2.1
        · change N₁ ≤ (y - shiftVec c) 1
          have h1 : (y - shiftVec c) 1 = y 1 - c := by simp [shiftVec]
          rw [h1]; dsimp only [N₁]; linarith [hy.2.2, abs_lt.1 hc_abs]
      have hyc0 : y - shiftVec c₀ ∈ endPeriod N₁ := by
        refine ⟨?_, ?_, ?_⟩
        · simpa [shiftVec] using hy.1
        · simpa [shiftVec] using hy.2.1
        · change N₁ ≤ (y - shiftVec c₀) 1
          have h1 : (y - shiftVec c₀) 1 = y 1 - c₀ := by simp [shiftVec]
          rw [h1]; dsimp only [N₁]; linarith [hy.2.2]
      have h1 : H i ab (y - shiftVec c) = G i ab (y - shiftVec c) * Real.exp (δ * (y 1 - c)) := by
        simp [H, indicator_of_mem hyc, shiftVec]
      have h2 : H i ab (y - shiftVec c₀) = G i ab (y - shiftVec c₀) * Real.exp (δ * (y 1 - c₀)) := by
        simp [H, indicator_of_mem hyc0, shiftVec]
      rw [h1, h2]
      have he1 : Real.exp (δ * c) * Real.exp (δ * (y 1 - c)) = Real.exp (δ * y 1) := by
        rw [← Real.exp_add]; congr 1; ring
      have he2 : Real.exp (δ * c₀) * Real.exp (δ * (y 1 - c₀)) = Real.exp (δ * y 1) := by
        rw [← Real.exp_add]; congr 1; ring
      calc (G i ab (y - shiftVec c) - G i ab (y - shiftVec c₀)) * Real.exp (δ * y 1)
          = G i ab (y - shiftVec c) * (Real.exp (δ * c) * Real.exp (δ * (y 1 - c))) -
            G i ab (y - shiftVec c₀) * (Real.exp (δ * c₀) * Real.exp (δ * (y 1 - c₀))) := by
            rw [he1, he2]; ring
        _ = (Real.exp (δ * c) - Real.exp (δ * c₀)) * (G i ab (y - shiftVec c) * Real.exp (δ * (y 1 - c))) +
            Real.exp (δ * c₀) * (G i ab (y - shiftVec c) * Real.exp (δ * (y 1 - c)) -
              G i ab (y - shiftVec c₀) * Real.exp (δ * (y 1 - c₀))) := by ring
    let rhs1 : PlaneCoord → ℝ := fun y => (Real.exp (δ * c) - Real.exp (δ * c₀)) * H i ab (y - shiftVec c)
    let rhs2 : PlaneCoord → ℝ := fun y => Real.exp (δ * c₀) * (H i ab (y - shiftVec c) - H i ab (y - shiftVec c₀))
    let rhsFn : PlaneCoord → ℝ := rhs1 + rhs2
    have hlint_eq : ∫⁻ y in endPeriod M,
        ENNReal.ofReal ((G i ab (y - shiftVec c) - G i ab (y - shiftVec c₀)) ^ 2 *
          Real.exp (2 * δ * y 1)) =
        ∫⁻ y in endPeriod M, ‖rhsFn y‖ₑ ^ (2 : ℝ) := by
      refine setLIntegral_congr_fun (measurableSet_endPeriod M) (Eventually.of_forall fun y hy => ?_)
      rw [ENNReal.rpow_two, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      congr 1
      change (G i ab (y - shiftVec c) - G i ab (y - shiftVec c₀)) ^ 2 * Real.exp (2 * δ * y 1) =
        (rhs1 y + rhs2 y) ^ 2
      rw [← hid y hy, mul_pow, ← Real.exp_nat_mul]
      congr 2; ring
    rw [hlint_eq]
    have hle_vol : ∫⁻ y in endPeriod M, ‖rhsFn y‖ₑ ^ (2 : ℝ) ≤
        eLpNorm rhsFn 2 volume ^ (2 : ℝ) := by
      rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num),
        ← ENNReal.rpow_mul, show (1 / (2 : ℝ≥0∞).toReal) * 2 = 1 by norm_num, ENNReal.rpow_one]
      have h2r : ((2 : ℝ≥0∞).toReal) = (2 : ℝ) := by norm_num
      rw [h2r]
      exact setLIntegral_le_lintegral (endPeriod M) _
    have h1_aesm : AEStronglyMeasurable rhs1 volume :=
      (hHmem.aestronglyMeasurable.comp_measurePreserving hmp_c).const_mul _
    have h2_aesm : AEStronglyMeasurable rhs2 volume :=
      ((hHmem.aestronglyMeasurable.comp_measurePreserving hmp_c).sub
        (hHmem.aestronglyMeasurable.comp_measurePreserving hmp_c0)).const_mul _
    have hrhs_le : eLpNorm rhsFn 2 volume ≤
        ENNReal.ofReal (|Real.exp (δ * c) - Real.exp (δ * c₀)| * (eLpNorm (H i ab) 2 volume).toReal +
          Real.exp (δ * c₀) *
            (eLpNorm (fun y => H i ab (y - shiftVec (c - c₀)) - H i ab y) 2 volume).toReal) := by
      have htri : eLpNorm rhsFn 2 volume ≤ eLpNorm rhs1 2 volume + eLpNorm rhs2 2 volume :=
        eLpNorm_add_le h1_aesm h2_aesm (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      have ha : eLpNorm rhs1 2 volume =
          ENNReal.ofReal |Real.exp (δ * c) - Real.exp (δ * c₀)| * eLpNorm (H i ab) 2 volume := by
        have hsmul : rhs1 = (Real.exp (δ * c) - Real.exp (δ * c₀)) • (H i ab ∘ fun y => y - shiftVec c) := by
          ext y; rfl
        rw [hsmul, eLpNorm_const_smul, eLpNorm_comp_measurePreserving hHmem.aestronglyMeasurable hmp_c,
          Real.enorm_eq_ofReal_abs]
      have hb : eLpNorm rhs2 2 volume = ENNReal.ofReal (Real.exp (δ * c₀)) *
            eLpNorm (fun y => H i ab (y - shiftVec (c - c₀)) - H i ab y) 2 volume := by
        let dH : PlaneCoord → ℝ := fun z => H i ab (z - shiftVec (c - c₀)) - H i ab z
        have hsmul : rhs2 = Real.exp (δ * c₀) • (dH ∘ fun y => y - shiftVec c₀) := by
          ext y
          have hsub : (y - shiftVec c₀) - shiftVec (c - c₀) = y - shiftVec c := by
            ext j; fin_cases j <;> simp [shiftVec]
          simp only [rhs2, dH, Pi.smul_apply, smul_eq_mul, Function.comp_apply, hsub]
        have hdH_aesm : AEStronglyMeasurable dH volume :=
          (hHmem.aestronglyMeasurable.comp_measurePreserving
            (measurePreserving_sub_right volume (shiftVec (c - c₀)))).sub hHmem.aestronglyMeasurable
        rw [hsmul, eLpNorm_const_smul, eLpNorm_comp_measurePreserving hdH_aesm hmp_c0,
          Real.enorm_eq_ofReal (Real.exp_pos _).le]
      have hfin1 : eLpNorm (H i ab) 2 volume ≠ ⊤ := hHmem.eLpNorm_lt_top.ne
      have hfin2 : eLpNorm (fun y => H i ab (y - shiftVec (c - c₀)) - H i ab y) 2 volume ≠ ⊤ :=
        ((hHmem.comp_measurePreserving (measurePreserving_sub_right volume (shiftVec (c - c₀)))).sub
          hHmem).eLpNorm_lt_top.ne
      refine htri.trans ?_
      conv_lhs =>
        rw [ha, hb, ← ENNReal.ofReal_toReal hfin1, ← ENNReal.ofReal_toReal hfin2,
          ← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← ENNReal.ofReal_add (mul_nonneg (abs_nonneg _) ENNReal.toReal_nonneg)
            (mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg)]
    refine hle_vol.trans ((ENNReal.rpow_le_rpow hrhs_le (by norm_num)).trans ?_)
    rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow
      (add_nonneg (mul_nonneg (abs_nonneg _) ENNReal.toReal_nonneg)
        (mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg))]
  have hnn : 0 ≤ floerTailNorm m δ M (fun y => f (y - shiftVec c) - f (y - shiftVec c₀)) :=
    ENNReal.toReal_nonneg
  rw [Real.norm_of_nonneg hnn]
  have hsum_nn : 0 ≤ ∑ i : Fin n, ∑ ab ∈ chartMultiIndices m, termBound i ab c :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold floerTailNorm
  have hinf_le : (⨅ (G' : Fin n → ℕ × ℕ → PlaneCoord → ℝ)
      (_ : FloerTailJet m M (fun y => f (y - shiftVec c) - f (y - shiftVec c₀)) G'),
      floerTailJetPow m δ M G') ≤
      ENNReal.ofReal (∑ i : Fin n, ∑ ab ∈ chartMultiIndices m, termBound i ab c) :=
    (iInf₂_le (fun i ab y => G i ab (y - shiftVec c) - G i ab (y - shiftVec c₀)) hjet).trans hpow_le
  have hrpow : (⨅ (G' : Fin n → ℕ × ℕ → PlaneCoord → ℝ)
      (_ : FloerTailJet m M (fun y => f (y - shiftVec c) - f (y - shiftVec c₀)) G'),
      floerTailJetPow m δ M G') ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (Real.sqrt (∑ i : Fin n, ∑ ab ∈ chartMultiIndices m, termBound i ab c)) := by
    refine (ENNReal.rpow_le_rpow hinf_le (by norm_num)).trans ?_
    rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg hsum_nn (by norm_num)]
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hrpow
  rwa [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at htoReal

end TailTranslation

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleGeom

end
