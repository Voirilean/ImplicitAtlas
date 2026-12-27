import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Pullback.Disc

/-!
# Smooth approximation up to the boundary of the unit disc

A member of `W^{k,2}(D)` is approximated in `W^{k,2}(D)` by functions smooth on the whole plane:
dilate the function to the disc of radius `t⁻¹ > 1` and mollify there.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Pullback

open MeasureTheory Set Filter Metric Topology
open scoped ENNReal NNReal Pointwise
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.Mollifier

theorem isOpen_bubbleDisc : IsOpen bubbleDisc := isOpen_ball

theorem measurableSet_bubbleDisc : MeasurableSet bubbleDisc := measurableSet_ball

theorem smul_mem_disc_iff {t : ℝ} (ht : 0 < t) (z : PlaneCoord) :
    t • z ∈ bubbleDisc ↔ z ∈ ball (0 : PlaneCoord) t⁻¹ := by
  rw [bubbleDisc, mem_ball_zero_iff, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.le,
    ← mul_one t⁻¹, lt_inv_mul_iff₀ ht]

theorem map_smul_plane {t : ℝ} (ht : 0 < t) :
    Measure.map (fun z : PlaneCoord => t • z) volume
      = ENNReal.ofReal ((t ^ 2)⁻¹) • volume := by
  rw [Measure.map_addHaar_smul volume ht.ne', finrank_euclideanSpace_fin,
    abs_of_nonneg (by positivity)]

theorem qmp_smul {t : ℝ} (ht : 0 < t) :
    Measure.QuasiMeasurePreserving (fun z : PlaneCoord => t • z) volume volume := by
  refine ⟨measurable_const_smul t, ?_⟩
  rw [map_smul_plane ht]
  exact Measure.smul_absolutelyContinuous

theorem ae_dilate {t : ℝ} (ht : 0 < t) {f g : PlaneCoord → ℝ}
    (h : f =ᵐ[volume.restrict bubbleDisc] g) :
    (fun z => f (t • z)) =ᵐ[volume.restrict (ball (0 : PlaneCoord) t⁻¹)] fun z => g (t • z) := by
  rw [EventuallyEq, ae_restrict_iff' measurableSet_ball]
  rw [EventuallyEq, ae_restrict_iff' measurableSet_bubbleDisc] at h
  filter_upwards [(qmp_smul ht).ae h] with z hz hzm
  exact hz ((smul_mem_disc_iff ht z).2 hzm)

theorem locallyIntegrableOn_const_mul {U : Set PlaneCoord} {f : PlaneCoord → ℝ}
    (hf : LocallyIntegrableOn f U volume) (c : ℝ) :
    LocallyIntegrableOn (fun x => c * f x) U volume := by
  intro x hx
  obtain ⟨s, hs, hi⟩ := hf x hx
  exact ⟨s, hs, Integrable.const_mul hi c⟩

theorem weakDeriv_const_mul {U : Set PlaneCoord} {v : PlaneCoord} {f g : PlaneCoord → ℝ}
    (h : chartWeakDeriv U v f g) (c : ℝ) :
    chartWeakDeriv U v (fun x => c * f x) (fun x => c * g x) := by
  refine ⟨locallyIntegrableOn_const_mul h.1 c, locallyIntegrableOn_const_mul h.2.1 c,
    fun φ hφ => ?_⟩
  simp only [mul_assoc, integral_mul_left]
  rw [h.2.2 φ hφ]
  ring

theorem locallyIntegrableOn_dilate {t : ℝ} (ht : 0 < t) {f : PlaneCoord → ℝ}
    (hf : LocallyIntegrableOn f bubbleDisc volume) :
    LocallyIntegrableOn (fun z => f (t • z)) (ball (0 : PlaneCoord) t⁻¹) volume := by
  rw [locallyIntegrableOn_iff isOpen_ball.isLocallyClosed]
  intro K hK hKc
  have himc : IsCompact ((fun z : PlaneCoord => t • z) '' K) :=
    hKc.image (continuous_const_smul t)
  have hsub : (fun z : PlaneCoord => t • z) '' K ⊆ bubbleDisc := by
    rintro _ ⟨z, hz, rfl⟩
    exact (smul_mem_disc_iff ht z).2 (hK hz)
  have hint : Integrable (((fun z : PlaneCoord => t • z) '' K).indicator f) volume :=
    (hf.integrableOn_compact_subset hsub himc).integrable_indicator himc.measurableSet
  rw [← integrable_indicator_iff hKc.measurableSet]
  refine (hint.comp_smul ht.ne').congr (Eventually.of_forall fun z => ?_)
  have hiff : t • z ∈ (fun z : PlaneCoord => t • z) '' K ↔ z ∈ K :=
    (smul_right_injective PlaneCoord ht.ne').mem_set_image
  by_cases hz : z ∈ K
  · simp only [indicator_of_mem hz, indicator_of_mem (hiff.2 hz)]
  · simp only [indicator_of_not_mem hz, indicator_of_not_mem (fun h => hz (hiff.1 h))]

theorem integral_dilate {t : ℝ} (ht : 0 < t) (F : PlaneCoord → ℝ) :
    ∫ z in ball (0 : PlaneCoord) t⁻¹, F (t • z) = (t ^ 2)⁻¹ * ∫ w in bubbleDisc, F w := by
  rw [Measure.setIntegral_comp_smul volume F _ ht.ne', finrank_euclideanSpace_fin,
    abs_of_nonneg (by positivity), smul_eq_mul]
  congr 2
  rw [_root_.smul_ball ht.ne', smul_zero, Real.norm_of_nonneg ht.le, mul_inv_cancel₀ ht.ne']
  rfl

theorem weakDeriv_dilate {t : ℝ} (ht : 0 < t) {v : PlaneCoord} {f g : PlaneCoord → ℝ}
    (h : chartWeakDeriv bubbleDisc v f g) :
    chartWeakDeriv (ball (0 : PlaneCoord) t⁻¹) v (fun z => f (t • z))
      (fun z => t * g (t • z)) := by
  refine ⟨locallyIntegrableOn_dilate ht h.1,
    locallyIntegrableOn_const_mul (locallyIntegrableOn_dilate ht h.2.1) t, fun φ hφ => ?_⟩
  set ψ : PlaneCoord → ℝ := fun w => φ (t⁻¹ • w) with hψ
  have hψt : IsChartTestFunction bubbleDisc ψ := by
    refine ⟨fun m => (hφ.1 m).comp (contDiff_const_smul _), ?_, ?_⟩
    · exact hφ.2.1.comp_homeomorph (Homeomorph.smulOfNeZero t⁻¹ (inv_ne_zero ht.ne'))
    · intro w hw
      have hsub : Function.support ψ ⊆ (fun w : PlaneCoord => t⁻¹ • w) ⁻¹' tsupport φ := by
        intro y hy
        have : t⁻¹ • y ∈ Function.support φ := hy
        exact subset_closure this
      have h1 : t⁻¹ • w ∈ tsupport φ :=
        closure_minimal hsub ((isClosed_tsupport φ).preimage (continuous_const_smul t⁻¹)) hw
      have h2 := hφ.2.2 h1
      have h3 := (smul_mem_disc_iff ht (t⁻¹ • w)).2 h2
      rwa [smul_inv_smul₀ ht.ne'] at h3
  have key := h.2.2 ψ hψt
  have hd : ∀ z, fderiv ℝ ψ (t • z) v = t⁻¹ * fderiv ℝ φ z v := by
    intro z
    have hφd : DifferentiableAt ℝ φ (t⁻¹ • (t • z)) := ((hφ.1 1).differentiable le_rfl) _
    have := hφd.hasFDerivAt.comp (t • z)
      ((hasFDerivAt_id (𝕜 := ℝ) (t • z)).const_smul t⁻¹)
    have h2 : fderiv ℝ ψ (t • z) = (fderiv ℝ φ (t⁻¹ • (t • z))).comp
        (t⁻¹ • ContinuousLinearMap.id ℝ PlaneCoord) := this.fderiv
    rw [h2, inv_smul_smul₀ ht.ne']
    simp
  have hL : ∫ z in ball (0 : PlaneCoord) t⁻¹, f (t • z) * fderiv ℝ φ z v
      = (t ^ 2)⁻¹ * (t * ∫ w in bubbleDisc, f w * fderiv ℝ ψ w v) := by
    rw [← integral_mul_left, ← integral_dilate ht]
    refine setIntegral_congr_fun measurableSet_ball fun z _ => ?_
    simp only [hd z]
    field_simp
  have hR : ∫ z in ball (0 : PlaneCoord) t⁻¹, t * g (t • z) * φ z
      = (t ^ 2)⁻¹ * (t * ∫ w in bubbleDisc, g w * ψ w) := by
    rw [← integral_mul_left, ← integral_dilate ht]
    refine setIntegral_congr_fun measurableSet_ball fun z _ => ?_
    simp only [hψ, inv_smul_smul₀ ht.ne']
    ring
  rw [hL, hR, key]
  ring

theorem word_dilate {t : ℝ} (ht : 0 < t) {F : PlaneCoord → ℝ} :
    ∀ (w : List PlaneCoord) (g : PlaneCoord → ℝ), chartWeakDerivWord bubbleDisc w F g →
      chartWeakDerivWord (ball (0 : PlaneCoord) t⁻¹) w (fun z => F (t • z))
        (fun z => t ^ w.length * g (t • z))
  | [], g, h => by
    show (fun z => F (t • z)) =ᵐ[_] fun z => t ^ 0 * g (t • z)
    simpa only [pow_zero, one_mul] using ae_dilate ht h
  | v :: w, g, h => by
    obtain ⟨g', h1, h2⟩ := h
    refine ⟨_, word_dilate ht w g' h1, ?_⟩
    have := weakDeriv_const_mul (weakDeriv_dilate ht h2) (t ^ w.length)
    simpa only [List.length_cons, pow_succ, mul_assoc] using this

theorem memLp_dilate {t : ℝ} (ht : 0 < t) {g : PlaneCoord → ℝ}
    (hg : Memℒp g 2 (volume.restrict bubbleDisc)) :
    Memℒp (fun z => g (t • z)) 2 (volume.restrict (ball (0 : PlaneCoord) t⁻¹)) := by
  have hmap : Measure.map (fun z : PlaneCoord => t • z)
      (volume.restrict (ball (0 : PlaneCoord) t⁻¹))
      = ENNReal.ofReal ((t ^ 2)⁻¹) • volume.restrict bubbleDisc := by
    have hpre : (fun z : PlaneCoord => t • z) ⁻¹' bubbleDisc = ball (0 : PlaneCoord) t⁻¹ := by
      ext z
      exact smul_mem_disc_iff ht z
    rw [← hpre, ← Measure.restrict_map (measurable_const_smul t) measurableSet_bubbleDisc,
      map_smul_plane ht, Measure.restrict_smul]
  have h1 : Memℒp g 2 (Measure.map (fun z : PlaneCoord => t • z)
      (volume.restrict (ball (0 : PlaneCoord) t⁻¹))) := by
    rw [hmap]
    exact hg.smul_measure ENNReal.ofReal_ne_top
  exact (memℒp_map_measure_iff h1.aestronglyMeasurable
    (measurable_const_smul t).aemeasurable).1 h1

theorem length_dirWord (ab : ℕ × ℕ) : (chartDirectionWord ab).length = ab.1 + ab.2 := by
  simp [chartDirectionWord]

theorem jet_dilate {t : ℝ} (ht : 0 < t) {k : ℕ} {F : PlaneCoord → ℝ}
    {G : ℕ × ℕ → PlaneCoord → ℝ} (hG : HasChartWeakJet bubbleDisc k 2 F G) :
    HasChartWeakJet (ball (0 : PlaneCoord) t⁻¹) k 2 (fun z => F (t • z))
      (fun ab z => t ^ (ab.1 + ab.2) * G ab (t • z)) := by
  intro ab hab
  refine ⟨?_, (memLp_dilate ht (hG ab hab).2).const_mul _⟩
  have := word_dilate ht _ _ (hG ab hab).1
  rwa [length_dirWord] at this

/-- The dilated jet converges in `L²(D)` to the jet itself. -/
theorem tendsto_dilate {g : PlaneCoord → ℝ} (hg : Memℒp g 2 (volume.restrict bubbleDisc))
    (m : ℕ) : ∀ η : ℝ, 0 < η → ∀ᶠ t in 𝓝[<] (1 : ℝ),
      eLpNorm (fun x => t ^ m * g (t • x) - g x) 2 (volume.restrict bubbleDisc)
        ≤ ENNReal.ofReal η := by
  intro η hη
  set gi := bubbleDisc.indicator g with hgi
  have hgim : Memℒp gi 2 volume :=
    (memℒp_indicator_iff_restrict measurableSet_bubbleDisc).2 hg
  obtain ⟨c, hcs, hcg, hcc, hcm⟩ := hgim.exists_hasCompactSupport_eLpNorm_sub_le
    (by norm_num) (ε := ENNReal.ofReal (η / 4)) (by simpa using by positivity)
  obtain ⟨M, hM⟩ := hcc.bounded_above_of_compact_support hcs
  have huc := hcs.uniformContinuous_of_continuous hcc
  set V : ℝ≥0∞ := (volume.restrict bubbleDisc) univ ^ (2 : ℝ≥0∞).toReal⁻¹ with hV
  have hVt : V ≠ ⊤ := by
    refine ENNReal.rpow_ne_top_of_nonneg (by norm_num) ?_
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top.ne
  set d : ℝ := η / (4 * (V.toReal + 1)) with hd
  have hd0 : 0 < d := by
    have := ENNReal.toReal_nonneg (a := V)
    positivity
  obtain ⟨e, he, hue⟩ := Metric.uniformContinuous_iff.1 huc (d / 2) (half_pos hd0)
  have hpow : ∀ᶠ t in 𝓝[<] (1 : ℝ), |t ^ m - 1| * (M + 1) < d / 2 := by
    have ht : Tendsto (fun t : ℝ => |t ^ m - 1| * (M + 1)) (𝓝 1) (𝓝 0) := by
      have : Continuous fun t : ℝ => |t ^ m - 1| * (M + 1) :=
        (((continuous_pow m).sub continuous_const).abs).mul continuous_const
      simpa using this.tendsto 1
    exact mem_nhdsWithin_of_mem_nhds (ht.eventually (gt_mem_nhds (half_pos hd0)))
  have h1 : ∀ᶠ t in 𝓝[<] (1 : ℝ), 1 - e < t ∧ 1 / 2 < t :=
    mem_nhdsWithin_of_mem_nhds ((lt_mem_nhds (by linarith : 1 - e < 1)).and
      (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
  filter_upwards [hpow, h1, self_mem_nhdsWithin] with t htp ht htlt
  have ht1 : t < 1 := htlt
  have ht0 : 0 < t := by linarith [ht.2]
  set A : PlaneCoord → ℝ := fun x => t ^ m * (gi (t • x) - c (t • x)) with hA
  set B : PlaneCoord → ℝ := fun x => t ^ m * c (t • x) - c x with hB
  set C : PlaneCoord → ℝ := fun x => c x - gi x with hC
  have hsub : AEStronglyMeasurable (gi - c) volume :=
    hgim.aestronglyMeasurable.sub hcm.aestronglyMeasurable
  have hsubt : AEStronglyMeasurable (gi - c)
      (Measure.map (fun z : PlaneCoord => t • z) volume) := by
    rw [map_smul_plane ht0]
    exact hsub.smul_measure _
  have hcomp : AEStronglyMeasurable (fun x => (gi - c) (t • x)) volume :=
    hsubt.comp_measurable (measurable_const_smul t)
  have hAm : AEStronglyMeasurable A (volume.restrict bubbleDisc) :=
    (hcomp.const_mul (t ^ m)).restrict
  have hBm : AEStronglyMeasurable B (volume.restrict bubbleDisc) :=
    ((continuous_const.mul (hcc.comp (continuous_const_smul t))).sub hcc).aestronglyMeasurable
  have hCm : AEStronglyMeasurable C (volume.restrict bubbleDisc) :=
    (hcm.aestronglyMeasurable.sub hgim.aestronglyMeasurable).restrict
  have heq : (fun x => t ^ m * g (t • x) - g x)
      =ᵐ[volume.restrict bubbleDisc] fun x => A x + B x + C x := by
    filter_upwards [ae_restrict_mem measurableSet_bubbleDisc] with x hx
    have htx : t • x ∈ bubbleDisc := by
      refine (smul_mem_disc_iff ht0 x).2 (ball_subset_ball ?_ hx)
      exact (one_le_inv₀ ht0).2 ht1.le
    simp only [hA, hB, hC, hgi, indicator_of_mem htx, indicator_of_mem hx]
    ring
  have hAle : eLpNorm A 2 (volume.restrict bubbleDisc) ≤ ENNReal.ofReal (η / 2) := by
    have h2 : eLpNorm (fun x => (gi - c) (t • x)) 2 volume
        ≤ 2 * ENNReal.ofReal (η / 4) := by
      have e1 : eLpNorm (fun x => (gi - c) (t • x)) 2 volume
          = eLpNorm (gi - c) 2 (Measure.map (fun z : PlaneCoord => t • z) volume) :=
        (eLpNorm_map_measure hsubt (measurable_const_smul t).aemeasurable).symm
      rw [e1, map_smul_plane ht0, eLpNorm_smul_measure_of_ne_top (by norm_num), smul_eq_mul]
      refine mul_le_mul' ?_ hcg
      have h4 : ENNReal.ofReal ((t ^ 2)⁻¹) ≤ 4 := by
        rw [← ENNReal.ofReal_ofNat]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [inv_le_comm₀ (by positivity) (by norm_num)]
        nlinarith [ht.2]
      refine (ENNReal.rpow_le_rpow h4 (by positivity)).trans (le_of_eq ?_)
      rw [show (4 : ℝ≥0∞) = 2 ^ (2 : ℝ) by rw [ENNReal.rpow_two]; norm_num,
        ← ENNReal.rpow_mul]
      norm_num
    have h3 : eLpNorm A 2 (volume.restrict bubbleDisc)
        ≤ eLpNorm (fun x => (gi - c) (t • x)) 2 volume := by
      refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
      refine eLpNorm_mono fun x => ?_
      simp only [hA, Pi.sub_apply, norm_mul, norm_pow, Real.norm_of_nonneg ht0.le]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ht0.le ht1.le)
    refine h3.trans (h2.trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  have hCle : eLpNorm C 2 (volume.restrict bubbleDisc) ≤ ENNReal.ofReal (η / 4) := by
    refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
    have : C = -(gi - c) := by
      funext x
      simp [hC]
    rw [this, eLpNorm_neg]
    exact hcg
  have hBle : eLpNorm B 2 (volume.restrict bubbleDisc) ≤ ENNReal.ofReal (η / 4) := by
    have hb : ∀ᵐ x ∂(volume.restrict bubbleDisc), ‖B x‖ ≤ d := by
      filter_upwards [ae_restrict_mem measurableSet_bubbleDisc] with x hx
      have hx1 : ‖x‖ < 1 := by simpa [bubbleDisc] using hx
      have hdist : dist (t • x) x < e := by
        have : t • x - x = (t - 1) • x := by rw [sub_smul, one_smul]
        rw [dist_eq_norm, this, norm_smul, Real.norm_eq_abs, abs_sub_comm,
          abs_of_nonneg (by linarith)]
        refine lt_of_le_of_lt ?_ (by linarith [ht.1] : 1 - t < e)
        exact mul_le_of_le_one_right (by linarith) hx1.le
      have h2 := hue hdist
      rw [Real.dist_eq] at h2
      have h3 : |c (t • x)| ≤ M := by simpa only [Real.norm_eq_abs] using hM (t • x)
      have h4 : |(t ^ m - 1) * c (t • x)| ≤ |t ^ m - 1| * (M + 1) := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      have e2 : B x = (t ^ m - 1) * c (t • x) + (c (t • x) - c x) := by
        simp only [hB]
        ring
      rw [Real.norm_eq_abs, e2]
      exact (abs_add _ _).trans (by linarith)
    refine (eLpNorm_le_of_ae_bound hb).trans ?_
    rw [← hV]
    calc V * ENNReal.ofReal d = ENNReal.ofReal (V.toReal * d) := by
          rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hVt]
      _ ≤ ENNReal.ofReal (η / 4) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hv := ENNReal.toReal_nonneg (a := V)
          rw [hd, ← mul_div_assoc, div_le_iff₀ (by positivity)]
          nlinarith
  rw [eLpNorm_congr_ae heq]
  have hsum := (eLpNorm_add_le (hAm.add hBm) hCm (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans
    (add_le_add_right (eLpNorm_add_le hAm hBm (by norm_num : (1 : ℝ≥0∞) ≤ 2)) _)
  refine hsum.trans ((add_le_add (add_le_add hAle hBle) hCle).trans (le_of_eq ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- **Smooth approximation up to the boundary**. -/
theorem smooth_approx {k : ℕ} {F : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ}
    (hG : HasChartWeakJet bubbleDisc k 2 F G) (η : ℝ) (hη : 0 < η) :
    ∃ F' : PlaneCoord → ℝ, Smooth F' ∧ ∀ ab ∈ chartMultiIndices k,
      eLpNorm (fun x => mD ab.1 ab.2 F' x - G ab x) 2 (volume.restrict bubbleDisc)
        ≤ ENNReal.ofReal η := by
  have hp : IsSobolevExponent 2 := ⟨by norm_num, by norm_num⟩
  have hev : ∀ᶠ t in 𝓝[<] (1 : ℝ), ∀ ab ∈ chartMultiIndices k,
      eLpNorm (fun x => t ^ (ab.1 + ab.2) * G ab (t • x) - G ab x) 2
        (volume.restrict bubbleDisc) ≤ ENNReal.ofReal (η / 2) :=
    (eventually_all_finset _).2 fun ab hab =>
      tendsto_dilate (hG ab hab).2 _ (η / 2) (half_pos hη)
  have h0 : ∀ᶠ t in 𝓝[<] (1 : ℝ), 0 < t :=
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)
  obtain ⟨t, ⟨hdil, ht0⟩, ht1⟩ := ((hev.and h0).and self_mem_nhdsWithin).exists
  have ht1' : t < 1 := ht1
  set U : Set PlaneCoord := ball (0 : PlaneCoord) t⁻¹ with hU
  have hUo : IsOpen U := isOpen_ball
  set Gt : ℕ × ℕ → PlaneCoord → ℝ := fun ab z => t ^ (ab.1 + ab.2) * G ab (t • z) with hGt
  set Ft : PlaneCoord → ℝ := fun z => F (t • z) with hFt
  have hjet : HasChartWeakJet U k 2 Ft Gt := jet_dilate ht0 hG
  have hVU : IsChartRelCompact bubbleDisc U := by
    refine ⟨?_, ?_⟩
    · exact (isCompact_closedBall (0 : PlaneCoord) 1).of_isClosed_subset isClosed_closure
        closure_ball_subset_closedBall
    · refine closure_ball_subset_closedBall.trans (closedBall_subset_ball ?_)
      exact (one_lt_inv₀ ht0).2 ht1'
  have hDU : bubbleDisc ⊆ U := subset_closure.trans hVU.2
  obtain ⟨ε₀, hε₀, hmw⟩ := mollify_chartWeakJet U hUo k 2 hp Ft Gt hjet bubbleDisc
    isOpen_bubbleDisc hVU
  have hmol : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ ab ∈ chartMultiIndices k,
      eLpNorm (fun x => mollify U ε (Gt ab) x - Gt ab x) 2 (volume.restrict U)
        ≤ ENNReal.ofReal (η / 2) := by
    refine (eventually_all_finset _).2 fun ab hab => ?_
    have h := mollify_tendsto_eLpNorm U hUo 2 hp (Gt ab) (hjet ab hab).2
    exact (ENNReal.tendsto_nhds_zero.1 h) _ (by simpa using half_pos hη)
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < ε₀ := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hε₀)
  obtain ⟨ε, ⟨hmol', hεlt⟩, hε0⟩ := ((hmol.and h1).and self_mem_nhdsWithin).exists
  have hε : 0 < ε := hε0
  have h00 : ((0, 0) : ℕ × ℕ) ∈ chartMultiIndices k := by
    simp [chartMultiIndices]
  have hFtm : Memℒp Ft 2 (volume.restrict U) := by
    have hw : Ft =ᵐ[volume.restrict U] Gt (0, 0) := (hjet (0, 0) h00).1
    exact (hjet (0, 0) h00).2.ae_eq hw.symm
  have hFtl : LocallyIntegrableOn Ft U volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict (hFtm.locallyIntegrable (by norm_num))
  refine ⟨mollify U ε Ft, fun m => mollify_contDiff U hUo ε hε Ft hFtl m, fun ab hab => ?_⟩
  have he : (fun x => mD ab.1 ab.2 (mollify U ε Ft) x - G ab x)
      =ᵐ[volume.restrict bubbleDisc]
        fun x => (mollify U ε (Gt ab) x - Gt ab x) + (Gt ab x - G ab x) := by
    filter_upwards [ae_restrict_mem measurableSet_bubbleDisc] with x hx
    have := hmw ε ⟨hε, hεlt⟩ ab hab x hx
    rw [chartWordDeriv_multi] at this
    rw [this]
    ring
  have hGtm : AEStronglyMeasurable (Gt ab) (volume.restrict bubbleDisc) :=
    (hjet ab hab).2.aestronglyMeasurable.mono_measure (Measure.restrict_mono hDU le_rfl)
  have hMm : AEStronglyMeasurable (mollify U ε (Gt ab)) (volume.restrict bubbleDisc) := by
    have hl : LocallyIntegrableOn (Gt ab) U volume :=
      locallyIntegrableOn_of_locallyIntegrable_restrict
        ((hjet ab hab).2.locallyIntegrable (by norm_num))
    exact (mollify_contDiff U hUo ε hε _ hl 0).continuous.aestronglyMeasurable
  rw [eLpNorm_congr_ae he]
  have hsplit := eLpNorm_add_le (μ := volume.restrict bubbleDisc) (p := 2)
    (f := fun x => mollify U ε (Gt ab) x - Gt ab x) (g := fun x => Gt ab x - G ab x)
    (hMm.sub hGtm) (hGtm.sub (hG ab hab).2.aestronglyMeasurable) (by norm_num)
  refine hsplit.trans ?_
  have hη2 : ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) = ENNReal.ofReal η := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  refine (add_le_add ?_ (hdil ab hab)).trans hη2.le
  exact (eLpNorm_mono_measure _ (Measure.restrict_mono hDU le_rfl)).trans (hmol' ab hab)

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.Rows.Pullback
end
