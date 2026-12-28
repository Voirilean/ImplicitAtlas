import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.Smooth.Gluing
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Index.SmoothHomotopy
import ImplicitAtlas.Impl.Full.EL.SobolevChartEmbedding.Mollifier
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp.Smooth
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp.General
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Glue
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.Locality.Basic

/-!
# Stage 2: Smooth mollification path for constant-end Floer cylinders

Given `s₁ : FloerStage T p q k δ R` whose cylinder map agrees with the asymptotic orbits
`p.loop`, `q.loop` for `|s| ≥ S₁`, we embed `T.M` smoothly into `ℝ^N` with a smooth tubular
retraction `r`, mollify `F = e ∘ u₁` componentwise in the core `|s| ≤ S₁ + 2` using a smooth
axial cutoff `ψ`, and retract back to `T.M` via `r`.

At `τ = 0` we recover `s₁`; at `τ = 1` the resulting cylinder map `U` is globally `C^∞`
(mollified on `|s| < S₁ + 1` and equal to the smooth asymptotic orbits on `|s| > S₁`) and
still constant-end for `|s| ≥ S₁ + 2`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.Smooth

open Set Filter Topology MeasureTheory Metric
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel (chartWordDeriv)
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.Mollifier
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open scoped Manifold ContDiff ENNReal Convolution

/-! ### Smooth axial cutoff `ψ(r) = 1` for `|r| ≤ S + 1`, `ψ(r) = 0` for `|r| ≥ S + 2` -/

private def coreBump (S r : ℝ) : ℝ :=
  Real.smoothTransition (S + 2 - r) * Real.smoothTransition (S + 2 + r)

private theorem coreBump_contDiff (S : ℝ) : ContDiff ℝ ∞ (coreBump S) := by
  unfold coreBump
  exact (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.add contDiff_id))

private theorem coreBump_nonneg (S r : ℝ) : 0 ≤ coreBump S r :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

private theorem coreBump_le_one (S r : ℝ) : coreBump S r ≤ 1 := by
  have h1 := Real.smoothTransition.le_one (S + 2 - r)
  have h2 := Real.smoothTransition.le_one (S + 2 + r)
  have h3 := Real.smoothTransition.nonneg (S + 2 - r)
  have h4 := Real.smoothTransition.nonneg (S + 2 + r)
  unfold coreBump
  nlinarith

private theorem coreBump_eq_one {S r : ℝ} (hr : |r| ≤ S + 1) : coreBump S r = 1 := by
  have ⟨h1, h2⟩ := abs_le.1 hr
  unfold coreBump
  rw [Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), mul_one]

private theorem coreBump_eq_zero {S r : ℝ} (hr : S + 2 ≤ |r|) : coreBump S r = 0 := by
  unfold coreBump
  rcases le_abs.1 hr with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith : S + 2 + r ≤ 0), mul_zero]

/-! ### Plane convolution with `mollKer` -/

private def planeConv (η : ℝ) (f : PlaneCoord → ℝ) (y : PlaneCoord) : ℝ :=
  if 0 < η then ∫ z, f z * mollKer η (y - z) ∂volume else f y

private theorem planeConv_eq_mollify {U : Set PlaneCoord} {η : ℝ} (hη : 0 < η)
    {f : PlaneCoord → ℝ} {y : PlaneCoord}
    (hball : closedBall y (η * molRadius) ⊆ goodSet U η) :
    planeConv η f y = mollify U η f y := by
  rw [planeConv, if_pos hη, mollify, ← integral_indicator (isClosed_goodSet U η).measurableSet]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ closedBall y (η * molRadius)
  · rw [indicator_of_mem (hball hz)]
  · have h0 : mollKer η (y - z) = 0 := by
      refine image_eq_zero_of_nmem_tsupport (mollKer_eq_zero hη ?_)
      rw [mem_closedBall, dist_comm, dist_eq_norm] at hz
      exact not_le.1 hz
    by_cases hg : z ∈ goodSet U η
    · rw [indicator_of_mem hg]
    · simp [indicator_of_not_mem hg, h0]

private theorem planeConv_periodic {η : ℝ} {f : PlaneCoord → ℝ}
    (hf : Function.Periodic f (planeDir 0)) :
    Function.Periodic (planeConv η f) (planeDir 0) := by
  intro y
  unfold planeConv
  split_ifs with hη
  · have hshift := integral_add_right_eq_self (μ := (volume : Measure PlaneCoord))
      (fun z : PlaneCoord => f z * mollKer η (y + planeDir 0 - z)) (planeDir 0)
    rw [← hshift]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    have hsub : y + planeDir 0 - (z + planeDir 0) = y - z := by abel
    rw [hf z, hsub]
  · exact hf y

private theorem planeConv_contDiffAt {η : ℝ} (hη : 0 < η)
    {f : PlaneCoord → ℝ} (hf : Continuous f) (y : PlaneCoord) :
    ContDiffAt ℝ ∞ (planeConv η f) y := by
  set r : ℝ := ‖y‖ + η * molRadius + 2
  have hK_disj : Disjoint (ball (0 : PlaneCoord) (r + 1))ᶜ (closedBall (0 : PlaneCoord) r) := by
    rw [disjoint_compl_left_iff_subset]
    exact closedBall_subset_ball (by linarith)
  obtain ⟨χ, hχ0, hχ1, _⟩ := exists_smooth_zero_one_of_isClosed 𝓘(ℝ, PlaneCoord)
    (M := PlaneCoord) isOpen_ball.isClosed_compl isClosed_ball hK_disj
  have hχc : Continuous (χ : PlaneCoord → ℝ) := χ.contMDiff.continuous
  set F : PlaneCoord → ℝ := fun z => χ z * f z
  have hFc : Continuous F := hχc.mul hf
  have hFsupp : HasCompactSupport F := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (r + 1)) fun z hz => ?_
    by_contra hnot
    have hzb : z ∈ (ball 0 (r + 1))ᶜ := fun hb => hnot (ball_subset_closedBall hb)
    exact hz (by simp [F, hχ0 hzb])
  have hFint : Integrable F volume := hFc.integrable_of_hasCompactSupport hFsupp
  have hEq : planeConv η f =ᶠ[𝓝 y] fun x => ∫ z, F z * mollKer η (x - z) ∂volume := by
    filter_upwards [ball_mem_nhds y zero_lt_one] with x hx
    rw [planeConv, if_pos hη]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ closedBall x (η * molRadius)
    · have hzx : ‖z‖ ≤ r := by
        have h1 : ‖z - x‖ ≤ η * molRadius := by simpa [mem_closedBall, dist_eq_norm] using hz
        have h2 : ‖x - y‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hx
        have h3 : ‖z - y‖ ≤ η * molRadius + 1 := by
          calc ‖z - y‖ = ‖(z - x) + (x - y)‖ := by congr 1; abel
            _ ≤ ‖z - x‖ + ‖x - y‖ := norm_add_le _ _
            _ ≤ η * molRadius + 1 := by linarith
        calc ‖z‖ = ‖(z - y) + y‖ := by congr 1; abel
          _ ≤ ‖z - y‖ + ‖y‖ := norm_add_le _ _
          _ ≤ r := by dsimp [r]; linarith
      have hχz : χ z = 1 := hχ1 (mem_closedBall_zero_iff.2 hzx)
      simp [F, hχz]
    · have h0 : mollKer η (x - z) = 0 := by
        refine image_eq_zero_of_nmem_tsupport (mollKer_eq_zero hη ?_)
        rw [mem_closedBall, dist_comm, dist_eq_norm] at hz
        exact not_le.1 hz
      simp [h0]
  have hconv_sm : ContDiff ℝ ∞ (fun x => ∫ z, F z * mollKer η (x - z) ∂volume) := by
    have hKsm : ContDiff ℝ ∞ (mollKer η) :=
      contDiff_infty.2 fun m => mollKer_contDiff η m
    exact (mollKer_compactSupport hη).contDiff_convolution_right
      (L := ContinuousLinearMap.mul ℝ ℝ) hFint.locallyIntegrable hKsm
  exact hconv_sm.contDiffAt.congr_of_eventuallyEq hEq

/-! ### `L^∞` approximation of continuous functions by `planeConv` -/

private theorem planeConv_dist_le {η : ℝ} (hη : 0 < η) {f : PlaneCoord → ℝ}
    (hf : Continuous f) {y : PlaneCoord} {δ : ℝ} (_hδ : 0 ≤ δ)
    (hclose : ∀ z ∈ closedBall y (η * molRadius), |f z - f y| ≤ δ) :
    |planeConv η f y - f y| ≤ δ := by
  rw [planeConv, if_pos hη]
  have hint_sub : Integrable (fun z => mollKer η (y - z)) volume :=
    (mollKer_integrable hη).comp_sub_left y
  have hint_f : Integrable (fun z => f z * mollKer η (y - z)) volume := by
    refine Continuous.integrable_of_hasCompactSupport
      (hf.mul ((mollKer_continuous η).comp (continuous_const.sub continuous_id))) ?_
    exact ((mollKer_compactSupport hη).comp_homeomorph (Homeomorph.subLeft y)).mul_left
  have heq : (∫ z, f z * mollKer η (y - z) ∂volume) - f y =
      ∫ z, (f z - f y) * mollKer η (y - z) ∂volume := by
    calc (∫ z, f z * mollKer η (y - z) ∂volume) - f y
        = (∫ z, f z * mollKer η (y - z) ∂volume) - f y * ∫ z, mollKer η (y - z) ∂volume := by
          rw [mollKer_integral_sub hη y, mul_one]
      _ = (∫ z, f z * mollKer η (y - z) ∂volume) - ∫ z, f y * mollKer η (y - z) ∂volume := by
          rw [integral_mul_left]
      _ = ∫ z, (f z - f y) * mollKer η (y - z) ∂volume := by
          rw [← integral_sub hint_f (hint_sub.const_mul (f y))]
          refine integral_congr_ae (Eventually.of_forall fun z => by ring)
  rw [heq]
  calc |∫ z, (f z - f y) * mollKer η (y - z) ∂volume|
      ≤ ∫ z, |(f z - f y) * mollKer η (y - z)| ∂volume := abs_integral_le_integral_abs
    _ ≤ ∫ z, δ * mollKer η (y - z) ∂volume := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
          (hint_sub.const_mul δ) (Eventually.of_forall fun z => ?_)
        dsimp only
        rw [abs_mul, abs_of_nonneg (mollKer_nonneg η _)]
        by_cases hz : z ∈ closedBall y (η * molRadius)
        · exact mul_le_mul_of_nonneg_right (hclose z hz) (mollKer_nonneg η _)
        · have h0 : mollKer η (y - z) = 0 := by
            refine image_eq_zero_of_nmem_tsupport (mollKer_eq_zero hη ?_)
            rw [mem_closedBall, dist_comm, dist_eq_norm] at hz
            exact not_le.1 hz
          simp [h0]
    _ = δ * ∫ z, mollKer η (y - z) ∂volume := integral_mul_left _ _
    _ = δ := by rw [mollKer_integral_sub hη y, mul_one]

/-! ### `W^{k,2}` convergence of `planeConv` to `f` on relatively compact sets -/

private theorem chartSobolevENorm_congr_ae_mp {U : Set PlaneCoord} {k : ℕ}
    {f g : PlaneCoord → ℝ} (hfg : f =ᵐ[volume.restrict U] g) :
    chartSobolevENorm U k 2 f = chartSobolevENorm U k 2 g := by
  simp only [chartSobolevENorm, chartSobolevNormPow]
  congr 1
  refine iInf_congr fun G => iInf_congr_Prop ?_ (fun _ => rfl)
  exact ⟨fun h ab hab => ⟨(chartWeakDerivWord_congr U _ hfg _).1 (h ab hab).1, (h ab hab).2⟩,
    fun h ab hab => ⟨(chartWeakDerivWord_congr U _ hfg _).2 (h ab hab).1, (h ab hab).2⟩⟩

private theorem planeConv_enorm_sub_tendsto {U V : Set PlaneCoord} (hU : IsOpen U)
    (hV : IsOpen V) (hVU : IsChartRelCompact V U) {k : ℕ}
    {f : PlaneCoord → ℝ} (hf : IsChartSobolev U k 2 f) :
    Tendsto (fun η => chartSobolevENorm V k 2 (fun y => planeConv η f y - f y))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨G, hG⟩ := hf
  obtain ⟨δ, hδ, _, ε₀, hε₀, hb⟩ := exists_radius hU hVU
  have hp : IsSobolevExponent (2 : ℝ≥0∞) := ⟨by norm_num, ENNReal.ofNat_lt_top⟩
  have hsum_tendsto : Tendsto (fun η => ∑ ab ∈ chartMultiIndices k,
      eLpNorm (fun y => mollify U η (G ab) y - G ab y) 2 (volume.restrict U))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h0 : (0 : ℝ≥0∞) = ∑ _ab ∈ chartMultiIndices k, (0 : ℝ≥0∞) := by simp
    rw [h0]
    exact tendsto_finset_sum _ fun ab hab =>
      mollify_tendsto_eLpNorm U hU 2 hp (G ab) (hG ab hab).2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_tendsto
    (Eventually.of_forall fun _ => zero_le _) ?_
  have hIoo : Set.Ioo 0 ε₀ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hε₀
  filter_upwards [hIoo] with η hη
  have hballV : ∀ y ∈ V, closedBall y (η * molRadius) ⊆ goodSet U η := fun y hy =>
    (hb η hη y (self_subset_thickening (by positivity) _ (subset_closure hy))).trans inter_subset_left
  have hae_eq : (fun y => planeConv η f y - f y) =ᵐ[volume.restrict V]
      (fun y => mollify U η f y - f y) := by
    filter_upwards [ae_restrict_mem hV.measurableSet] with y hy
    rw [planeConv_eq_mollify hη.1 (hballV y hy)]
  rw [chartSobolevENorm_congr_ae_mp hae_eq]
  have h00 : (0, 0) ∈ chartMultiIndices k := by
    simp [chartMultiIndices]
  have hf_loc : LocallyIntegrableOn f U volume := fun x hx => by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU x hx
    have hsub : closedBall x (r / 2) ⊆ U :=
      (closedBall_subset_ball (half_lt_self hr)).trans hball
    refine ⟨closedBall x (r / 2), nhdsWithin_le_nhds (closedBall_mem_nhds x (half_pos hr)), ?_⟩
    haveI : IsFiniteMeasure (volume.restrict (closedBall x (r / 2))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall x (r / 2)).measure_lt_top⟩
    have hf_Lp : Memℒp f 2 (volume.restrict U) :=
      (hG (0, 0) h00).2.ae_eq (hG (0, 0) h00).1.symm
    exact (hf_Lp.mono_measure (Measure.restrict_mono hsub le_rfl)).integrable (by norm_num)
  have hm_sm : ContDiff ℝ ∞ (mollify U η f) :=
    contDiff_infty.2 fun m => mollify_contDiff U hU η hη.1 f hf_loc m
  have hword_eq : ∀ ab ∈ chartMultiIndices k, ∀ y ∈ V,
      chartWordDeriv (chartDirectionWord ab) (mollify U η f) y = mollify U η (G ab) y := by
    intro ab hab y hy
    exact mollify_word hU hη.1 (W := thickening (δ / 4) (closure V)) isOpen_thickening
      (fun z hz => (hb η hη z hz).trans inter_subset_left) _ _ _ (hG ab hab).1 y
      (self_subset_thickening (by positivity) _ (subset_closure hy))
  let H : ℕ × ℕ → PlaneCoord → ℝ := fun ab y =>
    chartWordDeriv (chartDirectionWord ab) (mollify U η f) y - G ab y
  have hH_jet : HasChartWeakJet V k 2 (fun y => mollify U η f y - f y) H := by
    intro ab hab
    have hsm_w := (ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp.smoothWordWeak
      hV hm_sm (chartDirectionWord ab)).2
    have hf_w := ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Bootstrap.word_restrict
      hV hU (subset_closure.trans hVU.2) (chartDirectionWord ab) _ _ (hG ab hab).1
    refine ⟨ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Topo.word_sub
      hV (chartDirectionWord ab) _ _ _ _ hsm_w hf_w, ?_⟩
    have hH_ae : H ab =ᵐ[volume.restrict V] fun y => mollify U η (G ab) y - G ab y := by
      filter_upwards [ae_restrict_mem hV.measurableSet] with y hy
      simp only [H, hword_eq ab hab y hy]
    have hGab_loc : LocallyIntegrableOn (G ab) U volume := fun x hx => by
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU x hx
      have hsub : closedBall x (r / 2) ⊆ U :=
        (closedBall_subset_ball (half_lt_self hr)).trans hball
      refine ⟨closedBall x (r / 2), nhdsWithin_le_nhds (closedBall_mem_nhds x (half_pos hr)), ?_⟩
      haveI : IsFiniteMeasure (volume.restrict (closedBall x (r / 2))) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall x (r / 2)).measure_lt_top⟩
      exact ((hG ab hab).2.mono_measure (Measure.restrict_mono hsub le_rfl)).integrable (by norm_num)
    have hm_Lp : Memℒp (mollify U η (G ab)) 2 (volume.restrict V) := by
      have hm_cont : Continuous (mollify U η (G ab)) :=
        (mollify_contDiff U hU η hη.1 (G ab) hGab_loc 0).continuous
      have hbd := mollify_eLpNorm_le U hU η hη.1 2 (by norm_num) (G ab) (hG ab hab).2
      refine ⟨hm_cont.aestronglyMeasurable, ?_⟩
      exact lt_of_le_of_lt ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans hbd) (hG ab hab).2.2
    have hG_Lp : Memℒp (G ab) 2 (volume.restrict V) :=
      (hG ab hab).2.mono_measure (Measure.restrict_mono (subset_closure.trans hVU.2) le_rfl)
    exact (hm_Lp.sub hG_Lp).ae_eq hH_ae.symm
  refine (FloerModels.enorm_le_sum_eLpNorm hH_jet).trans ?_
  refine Finset.sum_le_sum fun ab hab => ?_
  have hH_ae : H ab =ᵐ[volume.restrict V] fun y => mollify U η (G ab) y - G ab y := by
    filter_upwards [ae_restrict_mem hV.measurableSet] with y hy
    simp only [H, hword_eq ab hab y hy]
  rw [eLpNorm_congr_ae hH_ae]
  exact eLpNorm_mono_measure _ (Measure.restrict_mono (subset_closure.trans hVU.2) le_rfl)

/-! ### `W^{k,2}` and joint continuity of `planeConv` at `η₀ > 0` and `η = 0` -/

private theorem tsupport_chartWordDeriv_subset (g : PlaneCoord → ℝ) :
    ∀ w : List PlaneCoord, tsupport (chartWordDeriv w g) ⊆ tsupport g
  | [] => subset_rfl
  | v :: w => by
      have h1 : tsupport (fun x => fderiv ℝ (chartWordDeriv w g) x v) ⊆
          tsupport (chartWordDeriv w g) :=
        closure_minimal (fun x hx => by
          by_contra h0
          have : fderiv ℝ (chartWordDeriv w g) x = 0 := by
            by_contra hc
            exact h0 (support_fderiv_subset ℝ hc)
          exact hx (by simp [this])) isClosed_closure
      exact h1.trans (tsupport_chartWordDeriv_subset g w)

private theorem chartWordDeriv_conv_mollKer {F : PlaneCoord → ℝ} (hF : Integrable F volume)
    {η : ℝ} (hη : 0 < η) :
    ∀ (w : List PlaneCoord) (y : PlaneCoord),
      chartWordDeriv w (fun x => (F ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] mollKer η) x) y =
        (F ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] chartWordDeriv w (mollKer η)) y
  | [], _ => rfl
  | v :: w, y => by
      have hK_sm : ContDiff ℝ ∞ (chartWordDeriv w (mollKer η)) :=
        (ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp.smoothWordWeak
          isOpen_univ (contDiff_infty.2 fun m => mollKer_contDiff η m) w).1
      have hK_supp : HasCompactSupport (chartWordDeriv w (mollKer η)) :=
        HasCompactSupport.of_support_subset_isCompact (mollKer_compactSupport hη).isCompact
          ((subset_tsupport _).trans (tsupport_chartWordDeriv_subset (mollKer η) w))
      have hK1 : ContDiff ℝ 1 (chartWordDeriv w (mollKer η)) := hK_sm.of_le (by simp)
      have hfun : chartWordDeriv w (fun x => (F ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] mollKer η) x) =
          F ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] chartWordDeriv w (mollKer η) :=
        funext (chartWordDeriv_conv_mollKer hF hη w)
      show fderiv ℝ (chartWordDeriv w (fun x => (F ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] mollKer η) x)) y v = _
      rw [hfun]
      have hd := hK_supp.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
        hF.locallyIntegrable hK1 y
      rw [hd.fderiv, convolution_precompR_apply (ContinuousLinearMap.mul ℝ ℝ)
        hF.locallyIntegrable (hK_supp.fderiv ℝ) (hK1.continuous_fderiv le_rfl)]
      rfl

private theorem chartWordDeriv_mollKer {η : ℝ} (hη : 0 < η) :
    ∀ (w : List PlaneCoord) (x : PlaneCoord),
      chartWordDeriv w (mollKer η) x =
        η⁻¹ ^ (2 + w.length) * chartWordDeriv w planeMollifier (η⁻¹ • x)
  | [], x => by simp [chartWordDeriv, mollKer]
  | v :: w, x => by
      have hfun : chartWordDeriv w (mollKer η) =
          fun z => η⁻¹ ^ (2 + w.length) * chartWordDeriv w planeMollifier (η⁻¹ • z) :=
        funext (chartWordDeriv_mollKer hη w)
      have hsm : ContDiff ℝ ∞ (chartWordDeriv w planeMollifier) :=
        (ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp.smoothWordWeak
          isOpen_univ (contDiff_infty.2 fun m => planeMollifier_contDiff m) w).1
      show fderiv ℝ (chartWordDeriv w (mollKer η)) x v = _
      rw [hfun]
      have h1 : HasFDerivAt (fun z : PlaneCoord => chartWordDeriv w planeMollifier (η⁻¹ • z))
          ((fderiv ℝ (chartWordDeriv w planeMollifier) (η⁻¹ • x)).comp
            (η⁻¹ • ContinuousLinearMap.id ℝ PlaneCoord)) x :=
        HasFDerivAt.comp x (hsm.differentiable (by simp) (η⁻¹ • x)).hasFDerivAt
          ((hasFDerivAt_id x).const_smul η⁻¹)
      have h2 := h1.const_mul (η⁻¹ ^ (2 + w.length))
      rw [h2.fderiv]
      simp only [chartWordDeriv, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.map_smul, smul_eq_mul, List.length_cons,
        pow_succ]
      ring

private theorem planeConv_enorm_tendsto_pos {V : Set PlaneCoord} (hV : IsOpen V)
    (hVc : IsCompact (closure V)) {k : ℕ}
    {f : PlaneCoord → ℝ} (hf : Continuous f) {η₀ : ℝ} (hη₀ : 0 < η₀) :
    Tendsto (fun η => chartSobolevENorm V k 2 (fun y => planeConv η f y - planeConv η₀ f y))
      (𝓝 η₀) (𝓝 0) := by
  obtain ⟨R₀, hR₀⟩ := hVc.isBounded.subset_closedBall (0 : PlaneCoord)
  set R : ℝ := max R₀ 0 + 2 * η₀ * molRadius + 2
  have hK_disj : Disjoint (ball (0 : PlaneCoord) (R + 1))ᶜ (closedBall (0 : PlaneCoord) R) := by
    rw [disjoint_compl_left_iff_subset]
    exact closedBall_subset_ball (by linarith)
  obtain ⟨χ, hχ0, hχ1, _⟩ := exists_smooth_zero_one_of_isClosed 𝓘(ℝ, PlaneCoord)
    (M := PlaneCoord) isOpen_ball.isClosed_compl isClosed_ball hK_disj
  set F : PlaneCoord → ℝ := fun z => χ z * f z
  have hFc : Continuous F := χ.contMDiff.continuous.mul hf
  have hFsupp : HasCompactSupport F := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (R + 1)) fun z hz => ?_
    by_contra hnot
    exact hz (by simp [F, hχ0 fun hb => hnot (ball_subset_closedBall hb)])
  have hFint : Integrable F volume := hFc.integrable_of_hasCompactSupport hFsupp
  have hFzero : ∀ z, z ∉ closedBall (0 : PlaneCoord) (R + 1) → F z = 0 := fun z hz => by
    simp [F, hχ0 fun hb => hz (ball_subset_closedBall hb)]
  have hEq_on_V : ∀ η ∈ Set.Icc (η₀ / 2) (2 * η₀), ∀ y ∈ V,
      planeConv η f y = (F ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] mollKer η) y := by
    intro η hη y hy
    have hη_pos : 0 < η := lt_of_lt_of_le (half_pos hη₀) hη.1
    rw [planeConv, if_pos hη_pos, convolution_def]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only [ContinuousLinearMap.mul_apply']
    by_cases hz : z ∈ closedBall y (η * molRadius)
    · have hyR0 : ‖y‖ ≤ max R₀ 0 :=
        (mem_closedBall_zero_iff.1 (hR₀ (subset_closure hy))).trans (le_max_left _ _)
      have hzy : ‖z - y‖ ≤ η * molRadius := by simpa [mem_closedBall, dist_eq_norm] using hz
      have hzR : ‖z‖ ≤ R := by
        calc ‖z‖ = ‖(z - y) + y‖ := by congr 1; abel
          _ ≤ ‖z - y‖ + ‖y‖ := norm_add_le _ _
          _ ≤ η * molRadius + max R₀ 0 := add_le_add hzy hyR0
          _ ≤ 2 * η₀ * molRadius + max R₀ 0 := by
              nlinarith [hη.2, molRadius_pos]
          _ ≤ R := by dsimp [R]; linarith
      simp [F, hχ1 (mem_closedBall_zero_iff.2 hzR)]
    · have h0 : mollKer η (y - z) = 0 := by
        refine image_eq_zero_of_nmem_tsupport (mollKer_eq_zero hη_pos ?_)
        rw [mem_closedBall, dist_comm, dist_eq_norm] at hz
        exact not_le.1 hz
      simp [h0]
  -- Show each multi-index derivative converges in `L^2(V)` as `η → η₀`.
  have hV_fin : volume V < ⊤ :=
    lt_of_le_of_lt (measure_mono subset_closure) hVc.measure_lt_top
  have hword_tendsto : ∀ ab ∈ chartMultiIndices k,
      Tendsto (fun η => eLpNorm (fun y =>
        chartWordDeriv (chartDirectionWord ab) (fun x => (F ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] mollKer η) x) y -
        chartWordDeriv (chartDirectionWord ab) (fun x => (F ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] mollKer η₀) x) y)
        2 (volume.restrict V)) (𝓝 η₀) (𝓝 0) := by
    intro ab _
    set w := chartDirectionWord ab
    set gw : PlaneCoord → ℝ := chartWordDeriv w planeMollifier
    have hgw_cont : Continuous gw :=
      (ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp.smoothWordWeak
        isOpen_univ (contDiff_infty.2 fun m => planeMollifier_contDiff m) w).1.continuous
    let Ψ : (ℝ × PlaneCoord × PlaneCoord) → ℝ := fun p =>
      F p.2.2 * (p.1⁻¹ ^ (2 + w.length) * gw (p.1⁻¹ • (p.2.1 - p.2.2)))
    let K_all : Set (ℝ × PlaneCoord × PlaneCoord) :=
      Set.Icc (η₀ / 2) (2 * η₀) ×ˢ (closure V ×ˢ closedBall (0 : PlaneCoord) (R + 1))
    have hK_comp : IsCompact K_all :=
      isCompact_Icc.prod (hVc.prod (isCompact_closedBall 0 (R + 1)))
    have hΨ_cont : ContinuousOn Ψ K_all := by
      have h1 : ContinuousOn (fun p : ℝ × PlaneCoord × PlaneCoord => p.1⁻¹) K_all :=
        continuousOn_fst.inv₀ fun p hp => (lt_of_lt_of_le (half_pos hη₀) hp.1.1).ne'
      have h2 : ContinuousOn (fun p : ℝ × PlaneCoord × PlaneCoord => F p.2.2) K_all :=
        (hFc.comp (continuous_snd.comp continuous_snd)).continuousOn
      have h3 : ContinuousOn (fun p : ℝ × PlaneCoord × PlaneCoord => p.2.1 - p.2.2) K_all :=
        ((continuous_fst.comp continuous_snd).sub (continuous_snd.comp continuous_snd)).continuousOn
      exact h2.mul ((h1.pow _).mul (hgw_cont.comp_continuousOn (h1.smul h3)))
    have hΨ_uc := hK_comp.uniformContinuousOn_of_continuous hΨ_cont
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    have hV_nonneg : 0 ≤ (volume V).toReal := ENNReal.toReal_nonneg
    have hball_fin : volume (closedBall (0 : PlaneCoord) (R + 1)) < ⊤ :=
      (isCompact_closedBall (0 : PlaneCoord) (R + 1)).measure_lt_top
    set M_meas : ℝ := ((volume (closedBall (0 : PlaneCoord) (R + 1))).toReal + 1) *
      (((volume V).toReal) ^ ((1 : ℝ) / 2) + 1)
    have hM_pos : 0 < M_meas := by
      dsimp [M_meas]
      have : 0 ≤ ((volume V).toReal) ^ ((1 : ℝ) / 2) := Real.rpow_nonneg ENNReal.toReal_nonneg _
      positivity
    obtain ⟨εr, hεr_pos, hεr_le⟩ : ∃ εr : ℝ, 0 < εr ∧ ENNReal.ofReal εr ≤ ε := by
      by_cases htop : ε = ⊤
      · exact ⟨1, one_pos, by simp [htop]⟩
      · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' htop, by simp [ENNReal.ofReal_toReal htop]⟩
    obtain ⟨δu, hδu_pos, hδu⟩ := Metric.uniformContinuousOn_iff.1 hΨ_uc (εr / M_meas) (div_pos hεr_pos hM_pos)
    have hnhds : Set.Ioo (η₀ / 2) (2 * η₀) ∩ ball η₀ δu ∈ 𝓝 η₀ :=
      Filter.inter_mem (Ioo_mem_nhds (by linarith) (by linarith)) (ball_mem_nhds η₀ hδu_pos)
    filter_upwards [hnhds] with η ⟨hη_Ioo, hη_ball⟩
    have hη_Icc : η ∈ Set.Icc (η₀ / 2) (2 * η₀) := ⟨hη_Ioo.1.le, hη_Ioo.2.le⟩
    have hη₀_Icc : η₀ ∈ Set.Icc (η₀ / 2) (2 * η₀) := ⟨by linarith, by linarith⟩
    have hη_pos : 0 < η := lt_of_lt_of_le (half_pos hη₀) hη_Icc.1
    have hpt_bd : ∀ y ∈ V,
        ‖chartWordDeriv w (fun x => (F ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] mollKer η) x) y -
         chartWordDeriv w (fun x => (F ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] mollKer η₀) x) y‖ ≤
          (εr / M_meas) * (volume (closedBall (0 : PlaneCoord) (R + 1))).toReal := by
      intro y hy
      rw [chartWordDeriv_conv_mollKer hFint hη_pos w y,
          chartWordDeriv_conv_mollKer hFint hη₀ w y, convolution_def, convolution_def]
      have hint1 : Integrable (fun z => F z * chartWordDeriv w (mollKer η) (y - z)) volume := by
        refine (hFc.mul ?_).integrable_of_hasCompactSupport hFsupp.mul_right
        exact (ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp.smoothWordWeak
          isOpen_univ (contDiff_infty.2 fun m => mollKer_contDiff η m) w).1.continuous.comp
          (continuous_const.sub continuous_id)
      have hint2 : Integrable (fun z => F z * chartWordDeriv w (mollKer η₀) (y - z)) volume := by
        refine (hFc.mul ?_).integrable_of_hasCompactSupport hFsupp.mul_right
        exact (ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp.smoothWordWeak
          isOpen_univ (contDiff_infty.2 fun m => mollKer_contDiff η₀ m) w).1.continuous.comp
          (continuous_const.sub continuous_id)
      change ‖(∫ z, F z * chartWordDeriv w (mollKer η) (y - z) ∂volume) -
          ∫ z, F z * chartWordDeriv w (mollKer η₀) (y - z) ∂volume‖ ≤ _
      rw [← integral_sub hint1 hint2]
      have hsub_eq : (fun z => F z * chartWordDeriv w (mollKer η) (y - z) -
          F z * chartWordDeriv w (mollKer η₀) (y - z)) =
          (closedBall (0 : PlaneCoord) (R + 1)).indicator
            (fun z => Ψ (η, y, z) - Ψ (η₀, y, z)) := by
        ext z
        by_cases hz : z ∈ closedBall (0 : PlaneCoord) (R + 1)
        · rw [indicator_of_mem hz]
          simp only [Ψ, gw, chartWordDeriv_mollKer hη_pos w, chartWordDeriv_mollKer hη₀ w]
        · rw [indicator_of_not_mem hz, hFzero z hz, zero_mul, zero_mul, sub_self]
      rw [hsub_eq, integral_indicator (isClosed_ball.measurableSet)]
      calc ‖∫ z in closedBall (0 : PlaneCoord) (R + 1), (Ψ (η, y, z) - Ψ (η₀, y, z)) ∂volume‖
          ≤ ∫ z in closedBall (0 : PlaneCoord) (R + 1), ‖Ψ (η, y, z) - Ψ (η₀, y, z)‖ ∂volume :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _z in closedBall (0 : PlaneCoord) (R + 1), (εr / M_meas) ∂volume := by
            refine setIntegral_mono_on ?_ (integrableOn_const.2 (Or.inr hball_fin))
              isClosed_ball.measurableSet fun z hz => ?_
            · have hcont_z : ContinuousOn (fun z => ‖Ψ (η, y, z) - Ψ (η₀, y, z)‖)
                  (closedBall (0 : PlaneCoord) (R + 1)) := by
                refine ContinuousOn.norm (ContinuousOn.sub ?_ ?_)
                · exact hΨ_cont.comp (continuous_const.prod_mk (continuous_const.prod_mk continuous_id)).continuousOn
                    fun z hz => ⟨hη_Icc, subset_closure hy, hz⟩
                · exact hΨ_cont.comp (continuous_const.prod_mk (continuous_const.prod_mk continuous_id)).continuousOn
                    fun z hz => ⟨hη₀_Icc, subset_closure hy, hz⟩
              exact hcont_z.integrableOn_compact (isCompact_closedBall 0 (R + 1))
            · have hdist : dist (η, y, z) (η₀, y, z) < δu := by
                rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_self, max_self,
                  max_eq_left dist_nonneg]
                exact mem_ball.1 hη_ball
              have hlt := hδu (η, y, z) ⟨hη_Icc, subset_closure hy, hz⟩
                (η₀, y, z) ⟨hη₀_Icc, subset_closure hy, hz⟩ hdist
              rw [Real.dist_eq] at hlt
              exact hlt.le
        _ = (εr / M_meas) * (volume (closedBall (0 : PlaneCoord) (R + 1))).toReal := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
    have hbound : eLpNorm (fun y =>
        chartWordDeriv w (fun x => (F ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] mollKer η) x) y -
        chartWordDeriv w (fun x => (F ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] mollKer η₀) x) y)
        2 (volume.restrict V) ≤
        ENNReal.ofReal ((εr / M_meas) * (volume (closedBall (0 : PlaneCoord) (R + 1))).toReal) *
          (volume V) ^ ((1 : ℝ) / 2) := by
      have hae_bd : ∀ᵐ y ∂(volume.restrict V),
          ‖chartWordDeriv w (fun x => (F ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] mollKer η) x) y -
           chartWordDeriv w (fun x => (F ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] mollKer η₀) x) y‖ ≤
            (εr / M_meas) * (volume (closedBall (0 : PlaneCoord) (R + 1))).toReal := by
        filter_upwards [ae_restrict_mem hV.measurableSet] with y hy
        exact hpt_bd y hy
      simpa [Measure.restrict_apply_univ, ENNReal.toReal_ofNat, mul_comm] using
        eLpNorm_le_of_ae_bound (p := (2 : ℝ≥0∞)) hae_bd
    refine hbound.trans ?_
    have hle_er : ENNReal.ofReal ((εr / M_meas) * (volume (closedBall (0 : PlaneCoord) (R + 1))).toReal) *
        (volume V) ^ ((1 : ℝ) / 2) ≤ ENNReal.ofReal εr := by
      have hrp : ENNReal.ofReal (volume V).toReal ^ ((1 : ℝ) / 2) =
          ENNReal.ofReal ((volume V).toReal ^ ((1 : ℝ) / 2)) :=
        ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num)
      rw [← ENNReal.ofReal_toReal hV_fin.ne, hrp, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : (volume (closedBall (0 : PlaneCoord) (R + 1))).toReal * ((volume V).toReal) ^ ((1 : ℝ) / 2) ≤ M_meas := by
        dsimp [M_meas]
        have ha : 0 ≤ (volume (closedBall (0 : PlaneCoord) (R + 1))).toReal := ENNReal.toReal_nonneg
        have hb' : 0 ≤ ((volume V).toReal) ^ ((1 : ℝ) / 2) := Real.rpow_nonneg ENNReal.toReal_nonneg _
        nlinarith
      calc (εr / M_meas) * (volume (closedBall (0 : PlaneCoord) (R + 1))).toReal * ((volume V).toReal) ^ ((1 : ℝ) / 2)
          = (εr / M_meas) * ((volume (closedBall (0 : PlaneCoord) (R + 1))).toReal * ((volume V).toReal) ^ ((1 : ℝ) / 2)) := by ring
        _ ≤ (εr / M_meas) * M_meas := mul_le_mul_of_nonneg_left h1 (div_nonneg hεr_pos.le hM_pos.le)
        _ = εr := div_mul_cancel₀ εr hM_pos.ne'
    exact hle_er.trans hεr_le
  have hsum_tendsto : Tendsto (fun η => ∑ ab ∈ chartMultiIndices k,
      eLpNorm (fun y =>
        chartWordDeriv (chartDirectionWord ab) (fun x => (F ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] mollKer η) x) y -
        chartWordDeriv (chartDirectionWord ab) (fun x => (F ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] mollKer η₀) x) y)
        2 (volume.restrict V)) (𝓝 η₀) (𝓝 0) := by
    have h0 : (0 : ℝ≥0∞) = ∑ _ab ∈ chartMultiIndices k, (0 : ℝ≥0∞) := by simp
    rw [h0]
    exact tendsto_finset_sum _ hword_tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_tendsto
    (Eventually.of_forall fun _ => zero_le _) ?_
  filter_upwards [Ioo_mem_nhds (by linarith : η₀ / 2 < η₀) (by linarith : η₀ < 2 * η₀)] with η hη
  have hη_Icc : η ∈ Set.Icc (η₀ / 2) (2 * η₀) := ⟨hη.1.le, hη.2.le⟩
  have hη₀_Icc : η₀ ∈ Set.Icc (η₀ / 2) (2 * η₀) := ⟨by linarith, by linarith⟩
  have hη_pos : 0 < η := lt_of_lt_of_le (half_pos hη₀) hη_Icc.1
  have hae_eq : (fun y => planeConv η f y - planeConv η₀ f y) =ᵐ[volume.restrict V]
      fun y => (F ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] mollKer η) y -
        (F ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] mollKer η₀) y := by
    filter_upwards [ae_restrict_mem hV.measurableSet] with y hy
    rw [hEq_on_V η hη_Icc y hy, hEq_on_V η₀ hη₀_Icc y hy]
  rw [chartSobolevENorm_congr_ae_mp hae_eq]
  have hsm1 : ContDiff ℝ ∞ (fun x => (F ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] mollKer η) x) :=
    (mollKer_compactSupport hη_pos).contDiff_convolution_right
      (L := ContinuousLinearMap.mul ℝ ℝ) hFint.locallyIntegrable
      (contDiff_infty.2 fun m => mollKer_contDiff η m)
  have hsm2 : ContDiff ℝ ∞ (fun x => (F ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] mollKer η₀) x) :=
    (mollKer_compactSupport hη₀).contDiff_convolution_right
      (L := ContinuousLinearMap.mul ℝ ℝ) hFint.locallyIntegrable
      (contDiff_infty.2 fun m => mollKer_contDiff η₀ m)
  let H : ℕ × ℕ → PlaneCoord → ℝ := fun ab y =>
    chartWordDeriv (chartDirectionWord ab) (fun x => (F ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] mollKer η) x) y -
    chartWordDeriv (chartDirectionWord ab) (fun x => (F ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] mollKer η₀) x) y
  have hH_jet : HasChartWeakJet V k 2
      (fun y => (F ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] mollKer η) y -
        (F ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] mollKer η₀) y) H := by
    intro ab _
    have h1 := ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp.smoothWordWeak
      hV hsm1 (chartDirectionWord ab)
    have h2 := ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp.smoothWordWeak
      hV hsm2 (chartDirectionWord ab)
    refine ⟨ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Topo.word_sub
      hV (chartDirectionWord ab) _ _ _ _ h1.2 h2.2, ?_⟩
    have hHc : Continuous (H ab) := h1.1.continuous.sub h2.1.continuous
    obtain ⟨C, hC⟩ := hVc.exists_bound_of_continuousOn hHc.continuousOn
    haveI : IsFiniteMeasure (volume.restrict V) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hV_fin⟩
    refine Memℒp.of_bound hHc.aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_mem hV.measurableSet] with y hy
    exact hC y (subset_closure hy)
  exact FloerModels.enorm_le_sum_eLpNorm hH_jet

private theorem planeConv_continuous_joint {f : PlaneCoord → ℝ} (hf : Continuous f) :
    ContinuousOn (fun p : ℝ × PlaneCoord => planeConv p.1 f p.2) (Set.Ici (0 : ℝ) ×ˢ Set.univ) := by
  intro ⟨η₀, y₀⟩ ⟨hη₀_ge, _⟩
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ η₀ from hη₀_ge) with rfl | hη₀
  · -- Continuity at `(0, y₀)`
    rw [ContinuousWithinAt, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.1 hf.continuousAt (ε / 4) (by positivity)
    have hball_mem : Set.Iio (r / (2 * molRadius)) ×ˢ ball y₀ (r / 2) ∈ 𝓝 ((0 : ℝ), y₀) :=
      prod_mem_nhds (Iio_mem_nhds (div_pos hr_pos (mul_pos two_pos molRadius_pos)))
        (ball_mem_nhds y₀ (half_pos hr_pos))
    filter_upwards [nhdsWithin_le_nhds hball_mem, self_mem_nhdsWithin] with ⟨η, y⟩ ⟨hη_lt, hy_ball⟩ ⟨hη_ge, _⟩
    have hη_nonneg : 0 ≤ η := hη_ge
    have hy_dist : dist y y₀ < r / 2 := mem_ball.1 hy_ball
    have hfy : |f y - f y₀| < ε / 4 := by
      simpa [Real.dist_eq] using hr (lt_trans hy_dist (half_lt_self hr_pos))
    rcases eq_or_lt_of_le hη_nonneg with rfl | hη_pos
    · simp only [planeConv, lt_irrefl, ↓reduceIte, Real.dist_eq]
      linarith
    · have hconv_bd : |planeConv η f y - f y| ≤ ε / 2 := by
        refine planeConv_dist_le hη_pos hf (by linarith) fun z hz => ?_
        have hzy : dist z y ≤ η * molRadius := mem_closedBall.1 hz
        have hηR : η * molRadius < r / 2 := by
          have := (lt_div_iff₀ (mul_pos two_pos molRadius_pos)).1 hη_lt
          linarith
        have hzy0 : dist z y₀ < r := by
          calc dist z y₀ ≤ dist z y + dist y y₀ := dist_triangle _ _ _
            _ < r / 2 + r / 2 := add_lt_add (lt_of_le_of_lt hzy hηR) hy_dist
            _ = r := add_halves r
        have hfz : |f z - f y₀| < ε / 4 := by simpa [Real.dist_eq] using hr hzy0
        calc |f z - f y| = |(f z - f y₀) - (f y - f y₀)| := by ring_nf
          _ ≤ |f z - f y₀| + |f y - f y₀| := abs_sub _ _
          _ ≤ ε / 2 := by linarith
      have hplane0 : planeConv 0 f y₀ = f y₀ := by simp [planeConv]
      rw [Real.dist_eq, hplane0]
      calc |planeConv η f y - f y₀|
          = |(planeConv η f y - f y) + (f y - f y₀)| := by ring_nf
        _ ≤ |planeConv η f y - f y| + |f y - f y₀| := abs_add_le _ _
        _ < ε := by linarith
  · -- Continuity at `(η₀, y₀)` with `η₀ > 0`
    refine ContinuousAt.continuousWithinAt ?_
    set R : ℝ := ‖y₀‖ + 1 + 2 * η₀ * molRadius + 2
    have hK_disj : Disjoint (ball (0 : PlaneCoord) (R + 1))ᶜ (closedBall (0 : PlaneCoord) R) := by
      rw [disjoint_compl_left_iff_subset]
      exact closedBall_subset_ball (by linarith)
    obtain ⟨χ, hχ0, hχ1, _⟩ := exists_smooth_zero_one_of_isClosed 𝓘(ℝ, PlaneCoord)
      (M := PlaneCoord) isOpen_ball.isClosed_compl isClosed_ball hK_disj
    set F : PlaneCoord → ℝ := fun z => χ z * f z
    have hFc : Continuous F := χ.contMDiff.continuous.mul hf
    have hFzero : ∀ z, z ∉ closedBall (0 : PlaneCoord) (R + 1) → F z = 0 := fun z hz => by
      simp [F, hχ0 fun hb => hz (ball_subset_closedBall hb)]
    let Ψ : (ℝ × PlaneCoord) × PlaneCoord → ℝ := fun p =>
      F p.2 * (p.1.1⁻¹ ^ 2 * planeMollifier (p.1.1⁻¹ • (p.1.2 - p.2)))
    let K_all : Set ((ℝ × PlaneCoord) × PlaneCoord) :=
      (Set.Icc (η₀ / 2) (2 * η₀) ×ˢ closedBall y₀ 1) ×ˢ closedBall (0 : PlaneCoord) (R + 1)
    have hK_comp : IsCompact K_all :=
      (isCompact_Icc.prod (isCompact_closedBall y₀ 1)).prod (isCompact_closedBall 0 (R + 1))
    have hΨ_cont : ContinuousOn Ψ K_all := by
      have h1 : ContinuousOn (fun p : (ℝ × PlaneCoord) × PlaneCoord => p.1.1⁻¹) K_all :=
        (continuous_fst.comp continuous_fst).continuousOn.inv₀ fun p hp =>
          (lt_of_lt_of_le (half_pos hη₀) hp.1.1.1).ne'
      have h2 : ContinuousOn (fun p : (ℝ × PlaneCoord) × PlaneCoord => F p.2) K_all :=
        (hFc.comp continuous_snd).continuousOn
      have h3 : ContinuousOn (fun p : (ℝ × PlaneCoord) × PlaneCoord => p.1.2 - p.2) K_all :=
        ((continuous_snd.comp continuous_fst).sub continuous_snd).continuousOn
      exact h2.mul ((h1.pow 2).mul ((planeMollifier_contDiff 0).continuous.comp_continuousOn (h1.smul h3)))
    have hΨ_uc := hK_comp.uniformContinuousOn_of_continuous hΨ_cont
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have hball_fin : volume (closedBall (0 : PlaneCoord) (R + 1)) < ⊤ :=
      (isCompact_closedBall (0 : PlaneCoord) (R + 1)).measure_lt_top
    set M_meas : ℝ := (volume (closedBall (0 : PlaneCoord) (R + 1))).toReal + 1
    have hM_pos : 0 < M_meas := by dsimp [M_meas]; positivity
    obtain ⟨δu, hδu_pos, hδu⟩ := Metric.uniformContinuousOn_iff.1 hΨ_uc (ε / M_meas) (div_pos hε hM_pos)
    have hnhds : (Set.Ioo (η₀ / 2) (2 * η₀) ×ˢ ball y₀ 1) ∩ ball (η₀, y₀) δu ∈ 𝓝 (η₀, y₀) :=
      Filter.inter_mem
        (prod_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith)) (ball_mem_nhds y₀ one_pos))
        (ball_mem_nhds (η₀, y₀) hδu_pos)
    filter_upwards [hnhds] with ⟨η, y⟩ ⟨⟨hη_Ioo, hy_ball⟩, hp_ball⟩
    have hη_Icc : η ∈ Set.Icc (η₀ / 2) (2 * η₀) := ⟨hη_Ioo.1.le, hη_Ioo.2.le⟩
    have hη₀_Icc : η₀ ∈ Set.Icc (η₀ / 2) (2 * η₀) := ⟨by linarith, by linarith⟩
    have hη_pos : 0 < η := lt_of_lt_of_le (half_pos hη₀) hη_Icc.1
    have hEq_pt : ∀ (η' : ℝ) (y' : PlaneCoord), η' ∈ Set.Icc (η₀ / 2) (2 * η₀) →
        y' ∈ closedBall y₀ 1 →
        planeConv η' f y' = ∫ z in closedBall (0 : PlaneCoord) (R + 1), Ψ ((η', y'), z) ∂volume := by
      intro η' y' hη' hy'
      have hη'_pos : 0 < η' := lt_of_lt_of_le (half_pos hη₀) hη'.1
      rw [planeConv, if_pos hη'_pos, ← integral_indicator isClosed_ball.measurableSet]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      by_cases hz : z ∈ closedBall y' (η' * molRadius)
      · have hy'n : ‖y'‖ ≤ ‖y₀‖ + 1 := by
          have h1 : ‖y' - y₀‖ ≤ 1 := by simpa [mem_closedBall, dist_eq_norm] using hy'
          calc ‖y'‖ = ‖(y' - y₀) + y₀‖ := by congr 1; abel
            _ ≤ ‖y' - y₀‖ + ‖y₀‖ := norm_add_le _ _
            _ ≤ ‖y₀‖ + 1 := by linarith
        have hzn : ‖z‖ ≤ R := by
          have h1 : ‖z - y'‖ ≤ η' * molRadius := by simpa [mem_closedBall, dist_eq_norm] using hz
          calc ‖z‖ = ‖(z - y') + y'‖ := by congr 1; abel
            _ ≤ ‖z - y'‖ + ‖y'‖ := norm_add_le _ _
            _ ≤ η' * molRadius + (‖y₀‖ + 1) := add_le_add h1 hy'n
            _ ≤ 2 * η₀ * molRadius + (‖y₀‖ + 1) := by nlinarith [hη'.2, molRadius_pos]
            _ ≤ R := by dsimp [R]; linarith
        rw [indicator_of_mem (mem_closedBall_zero_iff.2 (by linarith))]
        simp [Ψ, F, mollKer, hχ1 (mem_closedBall_zero_iff.2 hzn)]
      · have h0 : mollKer η' (y' - z) = 0 := by
          refine image_eq_zero_of_nmem_tsupport (mollKer_eq_zero hη'_pos ?_)
          rw [mem_closedBall, dist_comm, dist_eq_norm] at hz
          exact not_le.1 hz
        dsimp only
        rw [h0, mul_zero]
        by_cases hzb : z ∈ closedBall (0 : PlaneCoord) (R + 1)
        · rw [indicator_of_mem hzb]
          have h0' : η'⁻¹ ^ 2 * planeMollifier (η'⁻¹ • (y' - z)) = 0 := h0
          dsimp only [Ψ]
          rw [h0', mul_zero]
        · rw [indicator_of_not_mem hzb]
    rw [Real.dist_eq, hEq_pt η y hη_Icc (ball_subset_closedBall hy_ball),
      hEq_pt η₀ y₀ hη₀_Icc (mem_closedBall_self zero_le_one)]
    have hint1 : IntegrableOn (fun z => Ψ ((η, y), z)) (closedBall (0 : PlaneCoord) (R + 1)) volume :=
      (hΨ_cont.comp (continuous_const.prod_mk continuous_id).continuousOn
        fun z hz => ⟨⟨hη_Icc, ball_subset_closedBall hy_ball⟩, hz⟩).integrableOn_compact
        (isCompact_closedBall 0 (R + 1))
    have hint2 : IntegrableOn (fun z => Ψ ((η₀, y₀), z)) (closedBall (0 : PlaneCoord) (R + 1)) volume :=
      (hΨ_cont.comp (continuous_const.prod_mk continuous_id).continuousOn
        fun z hz => ⟨⟨hη₀_Icc, mem_closedBall_self zero_le_one⟩, hz⟩).integrableOn_compact
        (isCompact_closedBall 0 (R + 1))
    rw [← integral_sub hint1 hint2]
    calc |∫ z in closedBall (0 : PlaneCoord) (R + 1), (Ψ ((η, y), z) - Ψ ((η₀, y₀), z)) ∂volume|
        ≤ ∫ z in closedBall (0 : PlaneCoord) (R + 1), |Ψ ((η, y), z) - Ψ ((η₀, y₀), z)| ∂volume :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _z in closedBall (0 : PlaneCoord) (R + 1), (ε / M_meas) ∂volume := by
          refine setIntegral_mono_on (hint1.sub hint2).abs
            (integrableOn_const.2 (Or.inr hball_fin)) isClosed_ball.measurableSet fun z hz => ?_
          have hdist : dist ((η, y), z) ((η₀, y₀), z) < δu := by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
            exact mem_ball.1 hp_ball
          have hlt := hδu ((η, y), z) ⟨⟨hη_Icc, ball_subset_closedBall hy_ball⟩, hz⟩
            ((η₀, y₀), z) ⟨⟨hη₀_Icc, mem_closedBall_self zero_le_one⟩, hz⟩ hdist
          rw [Real.dist_eq] at hlt
          exact hlt.le
      _ = (ε / M_meas) * (volume (closedBall (0 : PlaneCoord) (R + 1))).toReal := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ < ε := by
          have hlt : (volume (closedBall (0 : PlaneCoord) (R + 1))).toReal < M_meas := by
            dsimp [M_meas]; linarith
          calc (ε / M_meas) * (volume (closedBall (0 : PlaneCoord) (R + 1))).toReal
              < (ε / M_meas) * M_meas := mul_lt_mul_of_pos_left hlt (div_pos hε hM_pos)
            _ = ε := div_mul_cancel₀ ε hM_pos.ne'

/-! ### Main Stage 2 theorem: smooth mollification path -/

private lemma isCompact_closure_ball_mp (x : PlaneCoord) (r : ℝ) :
    IsCompact (closure (ball x r)) :=
  (isCompact_closedBall x r).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall

private theorem chartSobolevENorm_zero_mp {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ} :
    chartSobolevENorm U k 2 (fun _ => (0 : ℝ)) = 0 := by
  have hzero : ∀ w : List PlaneCoord, chartWordDeriv w (fun _ : PlaneCoord => (0 : ℝ)) = fun _ => 0 := by
    intro w
    induction w with
    | nil => rfl
    | cons v w ih =>
      ext x
      show fderiv ℝ (chartWordDeriv w (fun _ : PlaneCoord => (0 : ℝ))) x v = 0
      rw [ih]; simp
  have hjet : HasChartWeakJet U k 2 (fun _ : PlaneCoord => (0 : ℝ)) (fun _ _ => (0 : ℝ)) := by
    intro ab _
    have hsm := (ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp.smoothWordWeak
      hU (contDiff_const : ContDiff ℝ ∞ (fun _ : PlaneCoord => (0 : ℝ)))
      (chartDirectionWord ab)).2
    rw [hzero] at hsm
    exact ⟨hsm, Memℒp.zero⟩
  have hle := FloerModels.enorm_le_sum_eLpNorm hjet
  have hle0 : chartSobolevENorm U k 2 (fun _ : PlaneCoord => (0 : ℝ)) ≤ 0 := by
    simpa [show (fun _ : PlaneCoord => (0 : ℝ)) = 0 from rfl, eLpNorm_zero] using hle
  exact le_antisymm hle0 (zero_le _)

private def mkPlane (t s : ℝ) : PlaneCoord :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![t, s]

private theorem mkPlane_apply_zero (t s : ℝ) : mkPlane t s 0 = t := by
  simp [mkPlane]

private theorem mkPlane_apply_one (t s : ℝ) : mkPlane t s 1 = s := by
  simp [mkPlane]

private theorem mkPlane_eta (y : PlaneCoord) : mkPlane (y 0) (y 1) = y := by
  ext i
  fin_cases i
  · exact mkPlane_apply_zero _ _
  · exact mkPlane_apply_one _ _

private theorem compact_closure_thickening_mp {V : Set PlaneCoord} (hVc : IsCompact (closure V))
    {δ_V : ℝ} (hδ_V : 0 < δ_V) :
    IsCompact (closure (thickening (δ_V / 2) (closure V))) := by
  have hcl : closure (thickening (δ_V / 2) (closure V)) ⊆ cthickening δ_V (closure V) :=
    (closure_thickening_subset_cthickening _ _).trans (cthickening_mono (by linarith) _)
  obtain ⟨R_V, hR_V⟩ := hVc.isBounded.subset_closedBall (0 : PlaneCoord)
  refine (isCompact_closedBall (0 : PlaneCoord) (R_V + δ_V)).of_isClosed_subset isClosed_closure ?_
  intro y hy
  have hyc : y ∈ cthickening δ_V (closure V) := hcl hy
  obtain ⟨c, hc, hdc⟩ := hVc.exists_infDist_eq_dist (by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    simp [hne] at hy) y
  rw [mem_cthickening_iff] at hyc
  rw [mem_closedBall_zero_iff]
  have hcn : ‖c‖ ≤ R_V := mem_closedBall_zero_iff.1 (hR_V hc)
  have hdyc : dist y c ≤ δ_V := by
    rw [← hdc, Metric.infDist]
    exact ENNReal.toReal_le_of_le_ofReal hδ_V.le hyc
  calc ‖y‖ = ‖(y - c) + c‖ := by congr 1; abel
    _ ≤ ‖y - c‖ + ‖c‖ := norm_add_le _ _
    _ ≤ δ_V + R_V := add_le_add (by simpa [dist_eq_norm] using hdyc) hcn
    _ = R_V + δ_V := add_comm _ _

private theorem emb_coord_isChartSobolev
    (T : FloerTarget) (p q : FloerEnd T) (k : ℕ) (δ : ℝ) (hk4 : 4 ≤ k)
    (u : FloerCylinderMap T p q) (hu_w : u.weighted k δ)
    (N : ℕ) (e : T.M → EuclideanSpace ℝ (Fin N))
    (he_sm : letI := T.σ.manifold; ContMDiff T.I (𝓡 N) ∞ e)
    (U : Set PlaneCoord) (hU : IsOpen U) (hUc : IsCompact (closure U)) (i : Fin N) :
    IsChartSobolev U k 2 (fun y => e (u.outward true y) i) := by
  letI := T.σ.manifold
  letI := T.σ.finite
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  have hu_out_cont : Continuous (u.outward true) :=
    u.u.continuous.comp ((QuotientAddGroup.continuous_mk.comp
      (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).prod_mk
      (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous)
  let n := Module.finrank ℝ T.E
  let e' : T.E ≃L[ℝ] (Fin n → ℝ) := (Module.finBasis ℝ T.E).equivFunL
  have hloc : ∀ z ∈ closure U, ∃ B : Set PlaneCoord, IsOpen B ∧ z ∈ B ∧
      ∀ j : Fin N, IsChartSobolev B k 2 (fun y => e (u.outward true y) j) := by
    intro z _
    set x : T.M := u.outward true z
    have hopen_pre : IsOpen ((u.outward true) ⁻¹' (extChartAt T.I x).source) :=
      (isOpen_extChartAt_source (I := T.I) x).preimage hu_out_cont
    have hz_mem : z ∈ (u.outward true) ⁻¹' (extChartAt T.I x).source :=
      mem_extChartAt_source (I := T.I) x
    obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.1 hopen_pre z hz_mem
    set U₀ : Set PlaneCoord := ball z (r₀ / 2)
    set B₀ : Set PlaneCoord := ball z (r₀ / 4)
    have hclU₀ : closure U₀ ⊆ (u.outward true) ⁻¹' (extChartAt T.I x).source := fun y hy => by
      rw [closure_ball z (by positivity)] at hy
      exact hball (mem_ball.2 ((mem_closedBall.1 hy).trans_lt (by linarith)))
    have hpatch : u.inPatch x U₀ := hclU₀
    have hBU : IsChartRelCompact B₀ U₀ :=
      ⟨isCompact_closure_ball_mp z (r₀ / 4), fun y hy => by
        rw [closure_ball z (by positivity)] at hy
        exact mem_ball.2 ((mem_closedBall.1 hy).trans_lt (by linarith))⟩
    have hcoord_sob : ∀ j : Fin n, IsChartSobolev U₀ k 2 (fun y => u.coord x e' y j) :=
      hu_w.1 x U₀ isOpen_ball (isCompact_closure_ball_mp z (r₀ / 2)) hpatch n e'
    let W : Set (ℝ × (Fin n → ℝ)) :=
      Set.univ ×ˢ (e'.symm ⁻¹' (extChartAt T.I x).target)
    have hW_open : IsOpen W :=
      isOpen_univ.prod ((isOpen_extChartAt_target (I := T.I) x).preimage e'.symm.continuous)
    let Φ : ℝ × (Fin n → ℝ) → Fin N → ℝ := fun p j =>
      e ((extChartAt T.I x).symm (e'.symm p.2)) j
    have hΦ_sm : ContDiffOn ℝ ∞ Φ W := by
      have hcomp_m : ContMDiffOn 𝓘(ℝ, ℝ × (Fin n → ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞
          (fun p : ℝ × (Fin n → ℝ) => e ((extChartAt T.I x).symm (e'.symm p.2))) W := by
        have h1 : ContMDiffOn 𝓘(ℝ, ℝ × (Fin n → ℝ)) T.I ∞
            (fun p : ℝ × (Fin n → ℝ) => (extChartAt T.I x).symm (e'.symm p.2)) W :=
          (contMDiffOn_extChartAt_symm (I := T.I) x).comp
            (e'.symm.contDiff.comp contDiff_snd).contMDiff.contMDiffOn
            (fun p hp => hp.2)
        exact he_sm.comp_contMDiffOn h1
      rw [contMDiffOn_iff_contDiffOn] at hcomp_m
      exact (EuclideanSpace.equiv (Fin N) ℝ).toContinuousLinearEquiv.contDiff.comp_contDiffOn hcomp_m
    have hcoord_cont : ContinuousOn (u.coord x e') (closure U₀) :=
      e'.continuous.comp_continuousOn
        ((continuousOn_extChartAt (I := T.I) x).comp hu_out_cont.continuousOn hclU₀)
    let K : Set (ℝ × (Fin n → ℝ)) :=
      (fun y : PlaneCoord => (y 0, u.coord x e' y)) '' closure U₀
    have hK_comp : IsCompact K :=
      (isCompact_closure_ball_mp z (r₀ / 2)).image_of_continuousOn
        ((EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.continuousOn.prod hcoord_cont)
    have hKW : K ⊆ W := by
      rintro _ ⟨y, hy, rfl⟩
      refine ⟨trivial, ?_⟩
      show e'.symm (e' (extChartAt T.I x (u.outward true y))) ∈ (extChartAt T.I x).target
      rw [e'.symm_apply_apply]
      exact (extChartAt T.I x).map_source (hclU₀ hy)
    have hRne : (∑ j : Fin n, chartSobolevENorm U₀ k 2 (fun y => u.coord x e' y j)) ≠ ⊤ :=
      ENNReal.sum_ne_top.2 fun j _ =>
        FloerLinearization.Continuity.Norms.TgtPatch.enorm_ne isOpen_ball (hcoord_sob j)
    obtain ⟨_, _, hcomp⟩ :=
      ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp.compositionGeneralBound
        n N k hk4 U₀ B₀ isOpen_ball isOpen_ball hBU W K hW_open hK_comp hKW Φ hΦ_sm _ hRne
    have hres := (hcomp (u.coord x e') (hcoord_cont.mono subset_closure)
      (fun y hy => Set.mem_image_of_mem _ (subset_closure hy)) le_rfl).1
    refine ⟨B₀, isOpen_ball, mem_ball_self (by positivity), fun j => ?_⟩
    obtain ⟨G, hG⟩ := hres j
    refine ⟨G, fun ab hab => ⟨(chartWeakDerivWord_congr _ _ ?_ _).2 (hG ab hab).1, (hG ab hab).2⟩⟩
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
    have hy_src : u.outward true y ∈ (extChartAt T.I x).source :=
      hclU₀ (subset_closure (hBU.2 (subset_closure hy)))
    show e (u.outward true y) j = Φ (y 0, u.coord x e' y) j
    simp only [Φ, FloerCylinderMap.coord, e'.symm_apply_apply,
      (extChartAt T.I x).left_inv hy_src]
  choose B hBopen hzB hBsob using hloc
  obtain ⟨FinCov, hFcov⟩ := hUc.elim_finite_subcover (fun p : closure U => B p.1 p.2)
    (fun p => hBopen p.1 p.2) (fun y hy => Set.mem_iUnion.2 ⟨⟨y, hy⟩, hzB y hy⟩)
  have hUcov : U ⊆ ⋃ p : FinCov, B p.1.1 p.1.2 := fun y hy => by
    obtain ⟨p, hpF, hyp⟩ := Set.mem_iUnion₂.1 (hFcov (subset_closure hy))
    exact Set.mem_iUnion.2 ⟨⟨p, hpF⟩, hyp⟩
  exact (ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.finiteCover (↥FinCov) U hU
    (fun p : FinCov => B p.1.1 p.1.2) (fun p => hBopen p.1.1 p.1.2) hUcov
    k 2 FloerLinearization.Continuity.Norms.TgtPatch.two_exp
    (fun _ => fun y => e (u.outward true y) i) (fun p => hBsob p.1.1 p.1.2 i)
    (fun y => e (u.outward true y) i) (fun _ => EventuallyEq.rfl)).1

private def mollConvVec (N : ℕ) (F : PlaneCoord → Fin N → ℝ) (η : ℝ) (y : PlaneCoord) :
    EuclideanSpace ℝ (Fin N) :=
  (EuclideanSpace.equiv (Fin N) ℝ).symm fun i => planeConv η (fun z => F z i) y

private def mollBlend (N : ℕ) (S₁ : ℝ) (F : PlaneCoord → Fin N → ℝ)
    (eOut : PlaneCoord → EuclideanSpace ℝ (Fin N)) (η : ℝ) (y : PlaneCoord) :
    EuclideanSpace ℝ (Fin N) :=
  coreBump S₁ (y 1) • mollConvVec N F η y + (1 - coreBump S₁ (y 1)) • eOut y

private def mollVec (N : ℕ) (S₁ η₀ : ℝ) (F : PlaneCoord → Fin N → ℝ)
    (τ : unitInterval) (y : PlaneCoord) (m : Fin (N + N + 1)) : ℝ :=
  if h1 : m.1 < N then planeConv ((τ : ℝ) * η₀) (fun z => F z ⟨m.1, h1⟩) y
  else if h2 : m.1 < N + N then F y ⟨m.1 - N, by omega⟩
  else coreBump S₁ (y 1)

private def mollGFromVec (N : ℕ) (v : Fin (N + N + 1) → ℝ) : EuclideanSpace ℝ (Fin N) :=
  v ⟨N + N, by omega⟩ •
    (EuclideanSpace.equiv (Fin N) ℝ).symm (fun i => v ⟨i.1, by omega⟩) +
  (1 - v ⟨N + N, by omega⟩) •
    (EuclideanSpace.equiv (Fin N) ℝ).symm (fun i => v ⟨N + i.1, by omega⟩)

private theorem mollGFromVec_contDiff (N : ℕ) : ContDiff ℝ ∞ (mollGFromVec N) := by
  have hproj : ∀ m : Fin (N + N + 1), ContDiff ℝ ∞ (fun v : Fin (N + N + 1) → ℝ => v m) := fun m =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (N + N + 1) => ℝ) m).contDiff
  have h1 : ContDiff ℝ ∞ (fun v : Fin (N + N + 1) → ℝ =>
      (EuclideanSpace.equiv (Fin N) ℝ).symm (fun i => v ⟨i.1, by omega⟩)) :=
    (EuclideanSpace.equiv (Fin N) ℝ).symm.contDiff.comp (contDiff_pi.2 fun i => hproj _)
  have h2 : ContDiff ℝ ∞ (fun v : Fin (N + N + 1) → ℝ =>
      (EuclideanSpace.equiv (Fin N) ℝ).symm (fun i => v ⟨N + i.1, by omega⟩)) :=
    (EuclideanSpace.equiv (Fin N) ℝ).symm.contDiff.comp (contDiff_pi.2 fun i => hproj _)
  exact ((hproj _).smul h1).add ((contDiff_const.sub (hproj _)).smul h2)

private theorem mollGFromVec_mollVec (N : ℕ) (S₁ η₀ : ℝ)
    (eOut : PlaneCoord → EuclideanSpace ℝ (Fin N)) (τ : unitInterval) (y : PlaneCoord) :
    mollGFromVec N (mollVec N S₁ η₀ (fun z i => eOut z i) τ y) =
      mollBlend N S₁ (fun z i => eOut z i) eOut ((τ : ℝ) * η₀) y := by
  unfold mollGFromVec mollBlend mollConvVec
  have hcb : mollVec N S₁ η₀ (fun z i => eOut z i) τ y ⟨N + N, by omega⟩ = coreBump S₁ (y 1) := by
    simp only [mollVec, Nat.lt_irrefl, ↓reduceDIte, show ¬(N + N < N) by omega]
  rw [hcb]
  congr 1
  · congr 1
    congr 1
    funext i
    simp only [mollVec, i.2, ↓reduceDIte]
  · congr 1
    ext i
    change mollVec N S₁ η₀ (fun z i => eOut z i) τ y ⟨N + i.1, by omega⟩ = eOut y i
    simp only [mollVec, show ¬(N + i.1 < N) by omega, show N + i.1 < N + N by omega, ↓reduceDIte]
    have hidx : (⟨N + i.1 - N, by omega⟩ : Fin N) = i := Fin.ext (by dsimp; omega)
    rw [hidx]

private def mollHraw {T : FloerTarget} {N : ℕ} (r : EuclideanSpace ℝ (Fin N) → T.M)
    (η₀ : ℝ) (G : ℝ → PlaneCoord → EuclideanSpace ℝ (Fin N))
    (hG_per : ∀ η, Function.Periodic (G η) (planeDir 0))
    (τ : unitInterval) (z : FloerTime × ℝ) : T.M :=
  Quotient.liftOn z.1 (fun t => r (G ((τ : ℝ) * η₀) (mkPlane t z.2))) fun t₁ t₂ hrel => by
    have hdiff : ∃ m : ℤ, (m : ℝ) = -t₁ + t₂ := by
      have hmem : -t₁ + t₂ ∈ AddSubgroup.zmultiples (1 : ℝ) := QuotientAddGroup.leftRel_apply.1 hrel
      rw [AddSubgroup.mem_zmultiples_iff] at hmem
      obtain ⟨m, hm⟩ := hmem
      exact ⟨m, by simpa using hm⟩
    obtain ⟨m, hm⟩ := hdiff
    have hmk : mkPlane t₂ z.2 = mkPlane t₁ z.2 + (m : ℝ) • planeDir 0 := by
      ext i; fin_cases i
      · simp [mkPlane, planeDir]; linarith
      · simp [mkPlane, planeDir]
    have hper := (hG_per ((τ : ℝ) * η₀)).zsmul m (mkPlane t₁ z.2)
    rw [← Int.cast_smul_eq_zsmul ℝ m (planeDir 0), ← hmk] at hper
    dsimp only
    rw [hper]

private theorem mollHraw_out {T : FloerTarget} {N : ℕ} (r : EuclideanSpace ℝ (Fin N) → T.M)
    (η₀ : ℝ) (G : ℝ → PlaneCoord → EuclideanSpace ℝ (Fin N))
    (hG_per : ∀ η, Function.Periodic (G η) (planeDir 0))
    (τ : unitInterval) (y : PlaneCoord) :
    mollHraw r η₀ G hG_per τ ((y 0 : FloerTime), y 1) = r (G ((τ : ℝ) * η₀) y) := by
  change r (G ((τ : ℝ) * η₀) (mkPlane (y 0) (y 1))) = _
  rw [mkPlane_eta]

private def mollCylMap {T : FloerTarget} {p q : FloerEnd T} {N : ℕ}
    (S₁ : ℝ) (hS₁ : 0 ≤ S₁) (r : EuclideanSpace ℝ (Fin N) → T.M)
    (η₀ : ℝ) (G : ℝ → PlaneCoord → EuclideanSpace ℝ (Fin N))
    (hG_per : ∀ η, Function.Periodic (G η) (planeDir 0))
    (hH_plane_cont : Continuous (fun p : unitInterval × PlaneCoord => r (G ((p.1 : ℝ) * η₀) p.2)))
    (hEnd : ∀ (τ : unitInterval) (y : PlaneCoord), S₁ + 2 ≤ |y 1| →
      r (G ((τ : ℝ) * η₀) y) = if 0 ≤ y 1 then p.loop (y 0 : FloerTime) else q.loop (y 0 : FloerTime))
    (τ : unitInterval) : FloerCylinderMap T p q :=
  { u := ⟨mollHraw r η₀ G hG_per τ, by
      have hmkPlane_cont : Continuous (fun p : ℝ × ℝ => mkPlane p.1 p.2) := by
        refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
        fin_cases i
        · simpa using continuous_fst
        · simpa using continuous_snd
      have hq : IsQuotientMap (fun x : ℝ × ℝ => ((x.1 : FloerTime), x.2)) := by
        have hopen : IsOpenMap (fun x : ℝ × ℝ => ((x.1 : FloerTime), x.2)) :=
          QuotientAddGroup.isOpenMap_coe.prodMap IsOpenMap.id
        have hcont : Continuous (fun x : ℝ × ℝ => ((x.1 : FloerTime), x.2)) :=
          (QuotientAddGroup.continuous_mk.comp continuous_fst).prod_mk continuous_snd
        have hsurj : Function.Surjective (fun x : ℝ × ℝ => ((x.1 : FloerTime), x.2)) := by
          rintro ⟨t, s⟩
          obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective t
          exact ⟨(x, s), rfl⟩
        exact hopen.isQuotientMap hcont hsurj
      rw [hq.continuous_iff]
      exact (hH_plane_cont.comp (continuous_const.prod_mk continuous_id)).comp hmkPlane_cont⟩
    positive := by
      intro W _ hWdiag
      rw [Filter.eventually_atTop]
      refine ⟨S₁ + 2, fun s hs t => ?_⟩
      obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (unitCircleToAngle.symm t)
      have heq : mollHraw r η₀ G hG_per τ (unitCircleToAngle.symm t, s) =
          p.loop (unitCircleToAngle.symm t) := by
        rw [← hx]
        have h1 := mollHraw_out r η₀ G hG_per τ (mkPlane x s)
        rw [mkPlane_apply_zero, mkPlane_apply_one] at h1
        rw [h1, hEnd τ (mkPlane x s) (by rw [mkPlane_apply_one, abs_of_nonneg (by linarith)]; exact hs)]
        rw [mkPlane_apply_zero, mkPlane_apply_one, if_pos (by linarith)]
      dsimp only [ContinuousMap.coe_mk]
      rw [heq]; exact hWdiag t
    negative := by
      intro W _ hWdiag
      rw [Filter.eventually_atBot]
      refine ⟨-(S₁ + 2), fun s hs t => ?_⟩
      obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (unitCircleToAngle.symm t)
      have heq : mollHraw r η₀ G hG_per τ (unitCircleToAngle.symm t, s) =
          q.loop (unitCircleToAngle.symm t) := by
        rw [← hx]
        have h1 := mollHraw_out r η₀ G hG_per τ (mkPlane x s)
        rw [mkPlane_apply_zero, mkPlane_apply_one] at h1
        rw [h1, hEnd τ (mkPlane x s) (by rw [mkPlane_apply_one, abs_of_neg (by linarith)]; linarith)]
        rw [mkPlane_apply_zero, mkPlane_apply_one, if_neg (by linarith)]
      dsimp only [ContinuousMap.coe_mk]
      rw [heq]; exact hWdiag t }

private lemma tube_open_neighborhood {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {x₀ : X} {K : Set Y} (hK : IsCompact K) {N : Set (X × Y)} (hN : IsOpen N)
    (hsub : ∀ y ∈ K, (x₀, y) ∈ N) :
    ∃ δ₁ > 0, ∃ δ₂ > 0, ∀ x ∈ closedBall x₀ (δ₁ / 2), ∀ y ∈ cthickening δ₂ K, (x, y) ∈ N := by
  have hsub' : ({x₀} : Set X) ×ˢ K ⊆ N := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    dsimp only at hx hy ⊢
    rw [Set.mem_singleton_iff] at hx
    rw [hx]
    exact hsub y hy
  obtain ⟨U₁, U₂, hU₁, hU₂, hx₀U₁, hKU₂, hprod⟩ :=
    generalized_tube_lemma isCompact_singleton hK hN hsub'
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.isOpen_iff.1 hU₁ x₀ (hx₀U₁ rfl)
  obtain ⟨δ₂, hδ₂, hcthick⟩ := hK.exists_cthickening_subset_open hU₂ hKU₂
  refine ⟨δ₁, hδ₁, δ₂, hδ₂, fun x hx y hy => hprod ⟨?_, hcthick hy⟩⟩
  exact hball₁ (mem_ball.2 ((mem_closedBall.1 hx).trans_lt (half_lt_self hδ₁)))

private theorem mollify_stage_continuous
    (T : FloerTarget) (p q : FloerEnd T) (k : ℕ) (δ : ℝ) (R : ℕ)
    (s₁ : FloerStage T p q k δ R) (S₁ : ℝ) (hS₁ : 0 ≤ S₁) (hk4 : 4 ≤ k)
    (N : ℕ) (e : T.M → EuclideanSpace ℝ (Fin N)) (ε_r : ℝ) (r : EuclideanSpace ℝ (Fin N) → T.M)
    (hr_sm : letI := T.σ.manifold; ContMDiffOn (𝓡 N) T.I ∞ r (thickening ε_r (range e)))
    (hr_cont : ContinuousOn r (thickening ε_r (range e)))
    (A : (b : Bool) → FloerTube (floerOrbitAt p q b))
    (η₀ : ℝ) (hη₀_pos : 0 < η₀)
    (G : ℝ → PlaneCoord → EuclideanSpace ℝ (Fin N))
    (hG_joint_cont : Continuous (fun p : unitInterval × PlaneCoord => G ((p.1 : ℝ) * η₀) p.2))
    (hG_tube : ∀ η ∈ Set.Icc (0 : ℝ) η₀, ∀ y : PlaneCoord,
      G η y ∈ thickening ε_r (range e) ∧
      dist (e (r (G η y))) (e (s₁.map.outward true y)) < ε_r)
    (u₂ : unitInterval → FloerCylinderMap T p q)
    (hu₂_weighted : ∀ τ : unitInterval, (u₂ τ).weighted k δ)
    (hu₂_out : ∀ (τ : unitInterval) (y : PlaneCoord),
      (u₂ τ).outward true y = r (G ((τ : ℝ) * η₀) y))
    (hu₂_inTube : ∀ (b : Bool) (τ : unitInterval), (u₂ τ).inTube b (A b) (S₁ + 2))
    (hu₂_logAt_zero : ∀ (b : Bool) (τ : unitInterval) (y : PlaneCoord), S₁ + 2 ≤ y 1 →
      (u₂ τ).logAt b (A b) y = 0)
    (M_dim : ℕ) (vec : unitInterval → PlaneCoord → Fin M_dim → ℝ)
    (G_from_vec : (Fin M_dim → ℝ) → EuclideanSpace ℝ (Fin N))
    (hG_from_vec_sm : ContDiff ℝ ∞ G_from_vec)
    (hG_from_vec_eq : ∀ τ y, G_from_vec (vec τ y) = G ((τ : ℝ) * η₀) y)
    (hvec_cont : Continuous (fun p : unitInterval × PlaneCoord => vec p.1 p.2))
    (hvec_sob : ∀ (τ : unitInterval) (U₀ : Set PlaneCoord), IsOpen U₀ → IsCompact (closure U₀) →
      ∀ m : Fin M_dim, IsChartSobolev U₀ k 2 (fun y => vec τ y m))
    (hvec_diff_tendsto : ∀ (τ₀ : unitInterval) (U₀ : Set PlaneCoord), IsOpen U₀ →
      IsCompact (closure U₀) →
      Tendsto (fun τ : unitInterval =>
        ∑ m : Fin M_dim, chartSobolevENorm U₀ k 2 (fun y => vec τ y m - vec τ₀ y m))
        (𝓝 τ₀) (𝓝 0)) :
    @Continuous unitInterval (FloerStage T p q k δ R) inferInstance
      (FloerStage.standard T p q k δ R)
      (fun τ => ⟨s₁.path, s₁.small, u₂ τ, hu₂_weighted τ, s₁.left, s₁.right⟩) := by
  letI := T.σ.manifold
  letI := T.σ.finite
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  rw [← FloerEndMap.Topo.stage_topology_eq A (S₁ + 2) (by linarith)]
  unfold FloerStage.topology
  letI : TopologicalSpace (FloerPair T p q) :=
    TopologicalSpace.generateFrom {S | FloerBasic k δ (fun b => {A b}) (S₁ + 2) S}
  rw [continuous_induced_rng, continuous_generateFrom_iff]
  rintro S hS
  cases hS with
  | h a x j K hc hv ε hε =>
    change IsOpen {τ : unitInterval | ∀ y ∈ K,
      ‖iteratedFDeriv ℝ j (s₁.path.hCoord x) y - iteratedFDeriv ℝ j (a.hCoord x) y‖ < ε}
    by_cases hp : ∀ y ∈ K,
        ‖iteratedFDeriv ℝ j (s₁.path.hCoord x) y - iteratedFDeriv ℝ j (a.hCoord x) y‖ < ε
    · convert isOpen_univ; ext τ; exact iff_true_intro hp
    · convert isOpen_empty; ext τ; exact iff_false_intro hp
  | j a x v j K hc hv ε hε =>
    change IsOpen {τ : unitInterval | ∀ y ∈ K,
      ‖iteratedFDeriv ℝ j (s₁.path.jCoord x v) y - iteratedFDeriv ℝ j (a.jCoord x v) y‖ < ε}
    by_cases hp : ∀ y ∈ K,
        ‖iteratedFDeriv ℝ j (s₁.path.jCoord x v) y - iteratedFDeriv ℝ j (a.jCoord x v) y‖ < ε
    · convert isOpen_univ; ext τ; exact iff_true_intro hp
    · convert isOpen_empty; ext τ; exact iff_false_intro hp
  | tail a ha b A' hA' N_t hSN ha_end ε hε =>
    rw [Set.mem_singleton_iff] at hA'; subst hA'
    rw [Metric.isOpen_iff]
    intro τ₀ ⟨_, htail₀⟩
    refine ⟨1, one_pos, fun τ _ => ?_⟩
    refine ⟨fun y hy => hu₂_inTube b τ y (by linarith), ?_⟩
    obtain ⟨G_t, hG_t, hG_lt⟩ := htail₀
    refine ⟨G_t, fun i ab hab => ⟨?_, (hG_t i ab hab).2.1, (hG_t i ab hab).2.2⟩, hG_lt⟩
    refine (chartWeakDerivWord_congr (endStrip N_t) (chartDirectionWord ab) ?_ _).2 (hG_t i ab hab).1
    filter_upwards [ae_restrict_mem (isOpen_lt continuous_const
      (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).measurableSet] with y hy
    have hyS : S₁ + 2 ≤ y 1 := by linarith [show N_t < y 1 from hy]
    show (u₂ τ).logAt b (A b) y i - a.logAt b (A b) y i =
      (u₂ τ₀).logAt b (A b) y i - a.logAt b (A b) y i
    rw [hu₂_logAt_zero b τ y hyS, hu₂_logAt_zero b τ₀ y hyS]
  | core a ha x V hV hVc ha_patch n e' ε hε =>
    rw [Metric.isOpen_iff]
    intro τ₀ ⟨hpatch₀, hnorm₀⟩
    let W_src : Set (EuclideanSpace ℝ (Fin N)) :=
      thickening ε_r (range e) ∩ r ⁻¹' (extChartAt T.I x).source
    have hW_src_open : IsOpen W_src :=
      hr_cont.isOpen_inter_preimage isOpen_thickening (isOpen_extChartAt_source (I := T.I) x)
    have hopen_prod : IsOpen {p : unitInterval × PlaneCoord | G ((p.1 : ℝ) * η₀) p.2 ∈ W_src} :=
      hW_src_open.preimage hG_joint_cont
    obtain ⟨δ₁, hδ₁, δ_V, hδ_V, hprod_mem⟩ :=
      tube_open_neighborhood hVc hopen_prod fun y hy =>
        ⟨(hG_tube ((τ₀ : ℝ) * η₀) ⟨mul_nonneg τ₀.2.1 hη₀_pos.le,
          mul_le_of_le_one_left hη₀_pos.le τ₀.2.2⟩ y).1,
          by simpa [FloerStage.view, hu₂_out τ₀ y] using hpatch₀ hy⟩
    set U₀ : Set PlaneCoord := thickening (δ_V / 2) (closure V)
    have hU₀_open : IsOpen U₀ := isOpen_thickening
    have hU₀_cl_sub : closure U₀ ⊆ cthickening δ_V (closure V) :=
      (closure_thickening_subset_cthickening _ _).trans (cthickening_mono (by linarith) _)
    have hU₀c : IsCompact (closure U₀) := compact_closure_thickening_mp hVc hδ_V
    have hVU : IsChartRelCompact V U₀ :=
      ⟨hVc, self_subset_thickening (half_pos hδ_V) (closure V)⟩
    have hmargin : ∃ ε' > 0, ∀ j : Fin n,
        chartSobolevENorm V k 2 (fun y => (u₂ τ₀).coord x e' y j - a.coord x e' y j) +
          ENNReal.ofReal ε' < ENNReal.ofReal ε := by
      have hlt_real : ∀ j : Fin n,
          (chartSobolevENorm V k 2 (fun y => (u₂ τ₀).coord x e' y j - a.coord x e' y j)).toReal < ε := by
        intro j
        have hne : chartSobolevENorm V k 2 (fun y => (u₂ τ₀).coord x e' y j - a.coord x e' y j) ≠ ⊤ :=
          ((hnorm₀ j).trans ENNReal.ofReal_lt_top).ne
        exact (ENNReal.ofReal_lt_ofReal_iff hε).1 (by rw [ENNReal.ofReal_toReal hne]; exact hnorm₀ j)
      by_cases hn : Nonempty (Fin n)
      · obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image Finset.univ
          (fun j : Fin n => (chartSobolevENorm V k 2
            (fun y => (u₂ τ₀).coord x e' y j - a.coord x e' y j)).toReal) Finset.univ_nonempty
        set M := (chartSobolevENorm V k 2 (fun y => (u₂ τ₀).coord x e' y j₀ - a.coord x e' y j₀)).toReal
        refine ⟨(ε - M) / 2, by linarith [hlt_real j₀], fun j => ?_⟩
        have hne : chartSobolevENorm V k 2 (fun y => (u₂ τ₀).coord x e' y j - a.coord x e' y j) ≠ ⊤ :=
          ((hnorm₀ j).trans ENNReal.ofReal_lt_top).ne
        rw [← ENNReal.ofReal_toReal hne, ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by linarith [hlt_real j₀])]
        refine (ENNReal.ofReal_lt_ofReal_iff hε).2 ?_
        linarith [hj₀ j (Finset.mem_univ j), hlt_real j₀]
      · exact ⟨1, one_pos, fun j => (hn ⟨j⟩).elim⟩
    obtain ⟨ε', hε', hmargin_lt⟩ := hmargin
    let W_Φ : Set (ℝ × (Fin M_dim → ℝ)) := Set.univ ×ˢ (G_from_vec ⁻¹' W_src)
    have hW_Φ_open : IsOpen W_Φ :=
      isOpen_univ.prod (hW_src_open.preimage hG_from_vec_sm.continuous)
    let Φ : ℝ × (Fin M_dim → ℝ) → Fin n → ℝ := fun p =>
      e' (extChartAt T.I x (r (G_from_vec p.2)))
    have hΦ_sm : ContDiffOn ℝ ∞ Φ W_Φ := by
      have h1 : ContMDiffOn 𝓘(ℝ, ℝ × (Fin M_dim → ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞
          (fun p : ℝ × (Fin M_dim → ℝ) => G_from_vec p.2) W_Φ :=
        (hG_from_vec_sm.comp contDiff_snd).contMDiff.contMDiffOn
      have h2 : ContMDiffOn 𝓘(ℝ, ℝ × (Fin M_dim → ℝ)) T.I ∞
          (fun p : ℝ × (Fin M_dim → ℝ) => r (G_from_vec p.2)) W_Φ :=
        hr_sm.comp h1 fun p hp => hp.2.1
      have h3 : ContMDiffOn 𝓘(ℝ, ℝ × (Fin M_dim → ℝ)) 𝓘(ℝ, T.E) ∞
          (fun p : ℝ × (Fin M_dim → ℝ) => extChartAt T.I x (r (G_from_vec p.2))) W_Φ :=
        (contMDiffOn_extChartAt (I := T.I) (x := x)).comp h2 fun p hp => by
          simpa [extChartAt_source] using hp.2.2
      rw [contMDiffOn_iff_contDiffOn] at h3
      exact e'.contDiff.comp_contDiffOn h3
    let K_Φ : Set (ℝ × (Fin M_dim → ℝ)) :=
      (fun p : unitInterval × PlaneCoord => (p.2 0, vec p.1 p.2)) ''
        (closedBall τ₀ (δ₁ / 2) ×ˢ closure U₀)
    have hK_Φ_comp : IsCompact K_Φ :=
      ((isCompact_closedBall τ₀ (δ₁ / 2)).prod hU₀c).image
        (((EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.comp continuous_snd).prod_mk
          hvec_cont)
    have hK_Φ_sub : K_Φ ⊆ W_Φ := by
      rintro _ ⟨⟨τ, y⟩, ⟨hτ, hy⟩, rfl⟩
      refine ⟨trivial, ?_⟩
      show G_from_vec (vec τ y) ∈ W_src
      rw [hG_from_vec_eq]
      exact hprod_mem τ hτ y (hU₀_cl_sub hy)
    obtain ⟨η_c, hη_c, hcomp⟩ := @comp_enorm_tendsto M_dim n k hk4 U₀ V hU₀_open hU₀c hV hVU
      W_Φ K_Φ hW_Φ_open hK_Φ_comp hK_Φ_sub Φ hΦ_sm (vec τ₀)
      (hvec_cont.comp (continuous_const.prod_mk continuous_id)).continuousOn
      (fun y hy => ⟨(τ₀, y), ⟨mem_closedBall_self (by positivity), subset_closure hy⟩, rfl⟩)
      (hvec_sob τ₀ U₀ hU₀_open hU₀c) ε' hε'
    have ht_vec := (ENNReal.tendsto_nhds_zero.1 (hvec_diff_tendsto τ₀ U₀ hU₀_open hU₀c))
      (ENNReal.ofReal η_c) (ENNReal.ofReal_pos.2 hη_c)
    obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.mem_nhds_iff.1 ht_vec
    refine ⟨min (δ₁ / 2) δ₂, lt_min (half_pos hδ₁) hδ₂, fun τ hτ => ?_⟩
    have hτ_cb : τ ∈ closedBall τ₀ (δ₁ / 2) :=
      mem_closedBall.2 ((mem_ball.1 hτ).le.trans (min_le_left _ _))
    have hpatch_τ : (u₂ τ).inPatch x V := fun y hy => by
      have hm := hprod_mem τ hτ_cb y (hU₀_cl_sub (subset_closure (hVU.2 hy)))
      simpa [hu₂_out τ y] using hm.2
    refine ⟨hpatch_τ, fun j => ?_⟩
    have hdiff_le : (∑ m : Fin M_dim, chartSobolevENorm U₀ k 2 (fun y => vec τ y m - vec τ₀ y m)) ≤
        ENNReal.ofReal η_c :=
      hball₂ (mem_ball.2 ((mem_ball.1 hτ).trans_le (min_le_right _ _)))
    have hcomp_res := hcomp (vec τ)
      (hvec_cont.comp (continuous_const.prod_mk continuous_id)).continuousOn
      (fun y hy => ⟨(τ, y), ⟨hτ_cb, subset_closure hy⟩, rfl⟩) hdiff_le
    have hdiff_j : chartSobolevENorm V k 2 (fun y => (u₂ τ).coord x e' y j - (u₂ τ₀).coord x e' y j) <
        ENNReal.ofReal ε' := by
      have heq_j : (fun y => (u₂ τ).coord x e' y j - (u₂ τ₀).coord x e' y j) =
          fun y => Φ (y 0, vec τ y) j - Φ (y 0, vec τ₀ y) j := by
        ext y; simp only [FloerCylinderMap.coord, Φ, hu₂_out, hG_from_vec_eq]
      rw [heq_j]
      exact lt_of_le_of_lt
        (Finset.single_le_sum (f := fun j' : Fin n =>
          chartSobolevENorm V k 2 (fun y => Φ (y 0, vec τ y) j' - Φ (y 0, vec τ₀ y) j'))
          (fun _ _ => zero_le _) (Finset.mem_univ j)) hcomp_res.2
    have hsob_diff1 : IsChartSobolev V k 2
        (fun y => (u₂ τ).coord x e' y j - (u₂ τ₀).coord x e' y j) :=
      FloerLinearization.Continuity.Norms.TgtPatch.sob_sub hV
        ((hu₂_weighted τ).1 x V hV hVc hpatch_τ n e' j)
        ((hu₂_weighted τ₀).1 x V hV hVc hpatch₀ n e' j)
    have hsob_diff2 : IsChartSobolev V k 2
        (fun y => (u₂ τ₀).coord x e' y j - a.coord x e' y j) :=
      FloerLinearization.Continuity.Norms.TgtPatch.sob_sub hV
        ((hu₂_weighted τ₀).1 x V hV hVc hpatch₀ n e' j) (ha.1 x V hV hVc ha_patch n e' j)
    have hsplit : (fun y => (u₂ τ).coord x e' y j - a.coord x e' y j) =
        fun y => ((u₂ τ₀).coord x e' y j - a.coord x e' y j) +
          ((u₂ τ).coord x e' y j - (u₂ τ₀).coord x e' y j) := by
      ext y; ring
    change chartSobolevENorm V k 2 (fun y => (u₂ τ).coord x e' y j - a.coord x e' y j) < ENNReal.ofReal ε
    rw [hsplit]
    calc chartSobolevENorm V k 2
          (fun y => ((u₂ τ₀).coord x e' y j - a.coord x e' y j) +
            ((u₂ τ).coord x e' y j - (u₂ τ₀).coord x e' y j))
        ≤ chartSobolevENorm V k 2 (fun y => (u₂ τ₀).coord x e' y j - a.coord x e' y j) +
            chartSobolevENorm V k 2 (fun y => (u₂ τ).coord x e' y j - (u₂ τ₀).coord x e' y j) :=
          FloerLinearization.Continuity.Norms.TgtPatch.enorm_add hV hsob_diff2 hsob_diff1
      _ ≤ chartSobolevENorm V k 2 (fun y => (u₂ τ₀).coord x e' y j - a.coord x e' y j) +
            ENNReal.ofReal ε' := add_le_add_left hdiff_j.le _
      _ < ENNReal.ofReal ε := hmargin_lt j

set_option maxHeartbeats 4000000 in
theorem exists_mollify_path
    (T : FloerTarget) (p q : FloerEnd T) (k : ℕ) (δ : ℝ) (R : ℕ)
    (s₁ : FloerStage T p q k δ R) (S₁ : ℝ) (hS₁ : 0 ≤ S₁)
    (hconst : ∀ y : PlaneCoord, S₁ ≤ |y 1| →
      s₁.map.outward true y =
        if 0 ≤ y 1 then p.loop (y 0 : FloerTime) else q.loop (y 0 : FloerTime)) :
    ∃ (U : FloerCylinderMap T p q) (_ : U.weighted k δ)
      (γ : unitInterval → FloerStage T p q k δ R),
      @Continuous unitInterval (FloerStage T p q k δ R) inferInstance
        (FloerStage.standard T p q k δ R) γ ∧
      (γ 0).path = s₁.path ∧ (γ 0).map = s₁.map ∧
      (γ 1).path = s₁.path ∧ (γ 1).map = U ∧
      floerRelativeClass U = floerRelativeClass s₁.map ∧
      (letI := T.σ.manifold; ContMDiff 𝓘(ℝ, PlaneCoord) T.I ∞ (U.outward true)) ∧
      (∃ S : ℝ, ∀ y : PlaneCoord, S ≤ |y 1| →
        U.outward true y = if 0 ≤ y 1 then p.loop (y 0 : FloerTime) else q.loop (y 0 : FloerTime)) := by
  letI := T.σ.manifold
  letI := T.σ.finite
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  haveI : Nonempty T.M := ⟨p.loop 0⟩
  have hk4 : 4 ≤ k := by have := s₁.small.1; omega
  have hδ0 : 0 ≤ δ := s₁.small.2.1.le
  -- 1. Smooth embedding `e : T.M → ℝ^N` and tubular retraction `r`.
  obtain ⟨N, e, ε_r, r, hε_r, he_sm, hr_left, hr_sm⟩ :=
    FloerLinearization.Index.exists_smooth_retraction_mdiff (I := T.I) (M := T.M) T.boundaryless
  have he_cont : Continuous e := he_sm.continuous
  have hr_cont : ContinuousOn r (thickening ε_r (range e)) := hr_sm.continuousOn
  choose A _ _ _ using s₁.weighted.2
  -- 2. Coordinate map `F : PlaneCoord → Fin N → ℝ` of `e ∘ s₁.map.outward true`.
  have hs₁_out_cont : Continuous (s₁.map.outward true) :=
    s₁.map.u.continuous.comp ((QuotientAddGroup.continuous_mk.comp
      (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).prod_mk
      (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous)
  have hs₁_out_per : Function.Periodic (s₁.map.outward true) (planeDir 0) := by
    intro y
    change s₁.map.u (((y + planeDir 0) 0 : FloerTime), (y + planeDir 0) 1) =
      s₁.map.u ((y 0 : FloerTime), y 1)
    have h0 : ((y + planeDir 0) 0 : FloerTime) = (y 0 : FloerTime) := by
      have hval : (y + planeDir 0) 0 = y 0 + 1 := by simp [planeDir]
      rw [hval]
      exact QuotientAddGroup.eq.2 (by simp [AddSubgroup.mem_zmultiples_iff])
    have h1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir]
    rw [h0, h1]
  let F : PlaneCoord → Fin N → ℝ := fun y i => e (s₁.map.outward true y) i
  have hF_cont : ∀ i : Fin N, Continuous (fun y => F y i) := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).continuous.comp
      (he_cont.comp hs₁_out_cont)
  have hF_per : ∀ i : Fin N, Function.Periodic (fun y => F y i) (planeDir 0) := fun i y => by
    simp only [F, hs₁_out_per y]
  -- Local `W^{k,2}` regularity of `F · i` on every bounded open set `U`.
  have hF_sob : ∀ (U : Set PlaneCoord), IsOpen U → IsCompact (closure U) →
      ∀ i : Fin N, IsChartSobolev U k 2 (fun y => F y i) := fun U hU hUc i =>
    emb_coord_isChartSobolev T p q k δ hk4 s₁.map s₁.weighted N e he_sm U hU hUc i
  -- 3. Choose `δ_e ∈ (0, ε_r)` and `η₀ ∈ (0, 1]` so mollified convex combinations stay in the tube.
  let K_core : Set PlaneCoord :=
    (fun p : ℝ × ℝ => mkPlane p.1 p.2) '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-(S₁ + 2)) (S₁ + 2))
  have hmkPlane_cont : Continuous (fun p : ℝ × ℝ => mkPlane p.1 p.2) := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · simpa using continuous_fst
    · simpa using continuous_snd
  have hK_core_comp : IsCompact K_core :=
    (isCompact_Icc.prod isCompact_Icc).image hmkPlane_cont
  let K_img : Set (EuclideanSpace ℝ (Fin N)) := (fun y => e (s₁.map.outward true y)) '' K_core
  have hK_img_comp : IsCompact K_img := hK_core_comp.image (he_cont.comp hs₁_out_cont)
  have hδe_ex : ∃ δ_e : ℝ, 0 < δ_e ∧ δ_e < ε_r ∧
      ∀ w₀ ∈ K_img, ∀ w : EuclideanSpace ℝ (Fin N), dist w w₀ < δ_e →
        w ∈ thickening ε_r (range e) ∧ dist (e (r w)) w₀ < ε_r := by
    have hloc_w : ∀ w₀ ∈ K_img, ∃ ρ > 0, ρ < ε_r / 2 ∧
        ∀ w, dist w w₀ < ρ → w ∈ thickening ε_r (range e) ∧ dist (e (r w)) w₀ < ε_r / 2 := by
      rintro w₀ ⟨y, _, rfl⟩
      have hmem : e (s₁.map.outward true y) ∈ thickening ε_r (range e) :=
        self_subset_thickening hε_r (range e) ⟨s₁.map.outward true y, rfl⟩
      have hcont_at : ContinuousAt (fun w => e (r w)) (e (s₁.map.outward true y)) :=
        he_cont.continuousAt.comp (hr_cont.continuousAt (isOpen_thickening.mem_nhds hmem))
      have heq_w : e (r (e (s₁.map.outward true y))) = e (s₁.map.outward true y) := by
        rw [hr_left]
      obtain ⟨ρ₁, hρ₁, hρ₁_sub⟩ := Metric.isOpen_iff.1 isOpen_thickening _ hmem
      obtain ⟨ρ₂, hρ₂, hρ₂_lt⟩ := Metric.continuousAt_iff.1 hcont_at (ε_r / 2) (half_pos hε_r)
      refine ⟨min (min ρ₁ ρ₂) (ε_r / 4), lt_min (lt_min hρ₁ hρ₂) (by positivity),
        lt_of_le_of_lt (min_le_right _ _) (by linarith), fun w hw => ?_⟩
      refine ⟨hρ₁_sub (mem_ball.2 (lt_of_lt_of_le hw ((min_le_left _ _).trans (min_le_left _ _)))), ?_⟩
      simpa [heq_w] using hρ₂_lt (lt_of_lt_of_le hw ((min_le_left _ _).trans (min_le_right _ _)))
    choose ρ hρ_pos hρ_lt hρ_good using hloc_w
    obtain ⟨FinW, hFinW⟩ := hK_img_comp.elim_finite_subcover
      (fun p : K_img => ball p.1 (ρ p.1 p.2 / 2))
      (fun _ => isOpen_ball)
      (fun w hw => Set.mem_iUnion.2 ⟨⟨w, hw⟩, mem_ball_self (half_pos (hρ_pos w hw))⟩)
    by_cases hne : FinW.Nonempty
    · obtain ⟨p₀, hp₀, hmin⟩ := Finset.exists_min_image FinW (fun p : K_img => ρ p.1 p.2 / 2) hne
      set δ_e : ℝ := ρ p₀.1 p₀.2 / 2
      have hδe_pos : 0 < δ_e := half_pos (hρ_pos p₀.1 p₀.2)
      have hδe_lt : δ_e < ε_r := lt_trans (half_lt_self (hρ_pos p₀.1 p₀.2))
        ((hρ_lt p₀.1 p₀.2).trans (half_lt_self hε_r))
      refine ⟨δ_e, hδe_pos, hδe_lt, fun w₀ hw₀ w hw => ?_⟩
      obtain ⟨p, hpF, hwp⟩ := Set.mem_iUnion₂.1 (hFinW hw₀)
      have hδle : δ_e ≤ ρ p.1 p.2 / 2 := hmin p hpF
      have hdist_wp : dist w p.1 < ρ p.1 p.2 := by
        calc dist w p.1 ≤ dist w w₀ + dist w₀ p.1 := dist_triangle _ _ _
          _ < δ_e + ρ p.1 p.2 / 2 := add_lt_add hw (mem_ball.1 hwp)
          _ ≤ ρ p.1 p.2 / 2 + ρ p.1 p.2 / 2 := add_le_add_right hδle _
          _ = ρ p.1 p.2 := add_halves _
      have hg := hρ_good p.1 p.2 w hdist_wp
      refine ⟨hg.1, ?_⟩
      have hdist_w0p : dist p.1 w₀ < ε_r / 2 := by
        rw [dist_comm]
        exact (mem_ball.1 hwp).trans ((half_lt_self (hρ_pos p.1 p.2)).trans (hρ_lt p.1 p.2))
      calc dist (e (r w)) w₀ ≤ dist (e (r w)) p.1 + dist p.1 w₀ := dist_triangle _ _ _
        _ < ε_r / 2 + ε_r / 2 := add_lt_add hg.2 hdist_w0p
        _ = ε_r := add_halves ε_r
    · exact ⟨ε_r / 2, half_pos hε_r, half_lt_self hε_r, fun w₀ hw₀ => by
        obtain ⟨p, hpF, _⟩ := Set.mem_iUnion₂.1 (hFinW hw₀)
        exact (hne ⟨p, hpF⟩).elim⟩
  obtain ⟨δ_e, hδe_pos, hδe_lt, hδe_good⟩ := hδe_ex
  -- Uniform continuity of `e ∘ s₁.map.outward true` on the padded core `[-1, 2] × [-(S₁+3), S₁+3]`.
  let K_pad : Set PlaneCoord :=
    (fun p : ℝ × ℝ => mkPlane p.1 p.2) '' (Set.Icc (-1 : ℝ) 2 ×ˢ Set.Icc (-(S₁ + 3)) (S₁ + 3))
  have hK_pad_comp : IsCompact K_pad :=
    (isCompact_Icc.prod isCompact_Icc).image hmkPlane_cont
  have hF_uc := hK_pad_comp.uniformContinuousOn_of_continuous (he_cont.comp hs₁_out_cont).continuousOn
  obtain ⟨r_u, hr_u_pos, hr_u⟩ :=
    Metric.uniformContinuousOn_iff.1 hF_uc (δ_e / (2 * ((N : ℝ) + 1))) (by positivity)
  set η₀ : ℝ := min 1 (min (r_u / (2 * molRadius)) (1 / (2 * molRadius)))
  have hη₀_pos : 0 < η₀ := lt_min one_pos (lt_min (div_pos hr_u_pos (mul_pos two_pos molRadius_pos))
    (div_pos one_pos (mul_pos two_pos molRadius_pos)))
  have hη₀_R_ru : η₀ * molRadius < r_u := by
    have h1 : η₀ ≤ r_u / (2 * molRadius) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : η₀ * (2 * molRadius) ≤ r_u := (le_div_iff₀ (mul_pos two_pos molRadius_pos)).1 h1
    nlinarith [molRadius_pos]
  have hη₀_R_one : η₀ * molRadius ≤ 1 / 2 := by
    have h1 : η₀ ≤ 1 / (2 * molRadius) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : η₀ * (2 * molRadius) ≤ 1 := (le_div_iff₀ (mul_pos two_pos molRadius_pos)).1 h1
    linarith
  -- Define `convF` and `G` in `EuclideanSpace ℝ (Fin N)`.
  let convF : ℝ → PlaneCoord → EuclideanSpace ℝ (Fin N) := mollConvVec N F
  let G : ℝ → PlaneCoord → EuclideanSpace ℝ (Fin N) :=
    mollBlend N S₁ F (fun z => e (s₁.map.outward true z))
  have hG_per : ∀ η, Function.Periodic (G η) (planeDir 0) := by
    intro η y
    have h1 : (y + planeDir 0) 1 = y 1 := by simp [planeDir]
    have hc : mollConvVec N F η (y + planeDir 0) = mollConvVec N F η y := by
      ext i
      exact planeConv_periodic (hF_per i) y
    simp only [G, mollBlend, h1, hc, hs₁_out_per y]
  have hG_zero : ∀ y, G 0 y = e (s₁.map.outward true y) := fun y => by
    have hc : mollConvVec N F 0 y = e (s₁.map.outward true y) := by
      ext i; simp [mollConvVec, planeConv, F]
    simp only [G, mollBlend, hc, ← add_smul, add_sub_cancel, one_smul]
  have hG_end : ∀ η y, S₁ + 2 ≤ |y 1| → G η y = e (s₁.map.outward true y) := fun η y hy => by
    simp only [G, mollBlend, coreBump_eq_zero hy, zero_smul, sub_zero, one_smul, zero_add]
  -- Key tube membership & retraction bound for `G η y`, `η ∈ [0, η₀]`.
  have hG_tube : ∀ η ∈ Set.Icc (0 : ℝ) η₀, ∀ y : PlaneCoord,
      G η y ∈ thickening ε_r (range e) ∧
      dist (e (r (G η y))) (e (s₁.map.outward true y)) < ε_r := by
    intro η hη y
    by_cases hy : S₁ + 2 ≤ |y 1|
    · rw [hG_end η y hy, hr_left, dist_self]
      exact ⟨self_subset_thickening hε_r (range e) ⟨s₁.map.outward true y, rfl⟩, hε_r⟩
    · have hy_abs : |y 1| ≤ S₁ + 2 := (not_le.1 hy).le
      -- Shift `y` by `-⌊y 0⌋ • planeDir 0` into `K_core`.
      set m : ℤ := ⌊y 0⌋
      set y' : PlaneCoord := y + (-(m : ℝ)) • planeDir 0
      have hy'_eq : G η y' = G η y ∧ e (s₁.map.outward true y') = e (s₁.map.outward true y) := by
        have h1 : G η y = G η y' := by
          have := (hG_per η).zsmul m y'
          rw [← Int.cast_smul_eq_zsmul ℝ m (planeDir 0)] at this
          have hadd : y' + (m : ℝ) • planeDir 0 = y := by
            dsimp [y']; simp [add_assoc, ← add_smul]
          rwa [hadd] at this
        have h2 : s₁.map.outward true y = s₁.map.outward true y' := by
          have := hs₁_out_per.zsmul m y'
          rw [← Int.cast_smul_eq_zsmul ℝ m (planeDir 0)] at this
          have hadd : y' + (m : ℝ) • planeDir 0 = y := by
            dsimp [y']; simp [add_assoc, ← add_smul]
          rwa [hadd] at this
        exact ⟨h1.symm, by rw [h2]⟩
      rw [← hy'_eq.1, ← hy'_eq.2]
      have hy'_0 : y' 0 ∈ Set.Icc (0 : ℝ) 1 := by
        have h0 : y' 0 = y 0 - (m : ℝ) := by simp [y', planeDir]; ring
        rw [h0]
        exact ⟨sub_nonneg.2 (Int.floor_le (y 0)), by linarith [Int.lt_floor_add_one (y 0)]⟩
      have hy'_1 : y' 1 ∈ Set.Icc (-(S₁ + 2)) (S₁ + 2) := by
        have h1 : y' 1 = y 1 := by simp [y', planeDir]
        rw [h1]; exact abs_le.1 hy_abs
      have hy'_K : y' ∈ K_core := ⟨(y' 0, y' 1), ⟨hy'_0, hy'_1⟩, mkPlane_eta y'⟩
      have hw0_K : e (s₁.map.outward true y') ∈ K_img := ⟨y', hy'_K, rfl⟩
      refine hδe_good _ hw0_K (G η y') ?_
      have hdist_conv : dist (convF η y') (e (s₁.map.outward true y')) < δ_e := by
        rcases eq_or_lt_of_le hη.1 with rfl | hη_pos
        · have hc : convF 0 y' = e (s₁.map.outward true y') := by
            ext i; simp [convF, mollConvVec, planeConv, F]
          rw [hc, dist_self]; exact hδe_pos
        · have hcomp_bd : ∀ i : Fin N, |planeConv η (fun z => F z i) y' - F y' i| ≤
              δ_e / (2 * ((N : ℝ) + 1)) := by
            intro i
            refine planeConv_dist_le hη_pos (hF_cont i) (by positivity) fun z hz => ?_
            have hzy_norm : ‖z - y'‖ ≤ η * molRadius := by
              simpa [mem_closedBall, dist_eq_norm] using hz
            have hzy_0 : |z 0 - y' 0| ≤ 1 / 2 := by
              have h1 := abs_real_inner_le_norm (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (z - y')
              have h2 : |z 0 - y' 0| ≤ ‖z - y'‖ := by
                simpa [EuclideanSpace.inner_single_left] using h1
              exact h2.trans (hzy_norm.trans ((mul_le_mul_of_nonneg_right hη.2 molRadius_pos.le).trans hη₀_R_one))
            have hzy_1 : |z 1 - y' 1| ≤ 1 / 2 := by
              have h1 := abs_real_inner_le_norm (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) (z - y')
              have h2 : |z 1 - y' 1| ≤ ‖z - y'‖ := by
                simpa [EuclideanSpace.inner_single_left] using h1
              exact h2.trans (hzy_norm.trans ((mul_le_mul_of_nonneg_right hη.2 molRadius_pos.le).trans hη₀_R_one))
            have hz_pad : z ∈ K_pad := by
              refine ⟨(z 0, z 1), ⟨?_, ?_⟩, mkPlane_eta z⟩
              · constructor <;> linarith [(abs_le.1 hzy_0).1, (abs_le.1 hzy_0).2, hy'_0.1, hy'_0.2]
              · constructor <;> linarith [(abs_le.1 hzy_1).1, (abs_le.1 hzy_1).2, hy'_1.1, hy'_1.2]
            have hy'_pad : y' ∈ K_pad :=
              ⟨(y' 0, y' 1), ⟨⟨by linarith [hy'_0.1], by linarith [hy'_0.2]⟩,
                ⟨by linarith [hy'_1.1], by linarith [hy'_1.2]⟩⟩, mkPlane_eta y'⟩
            have hzy_lt : dist z y' < r_u :=
              (mem_closedBall.1 hz).trans_lt
                ((mul_le_mul_of_nonneg_right hη.2 molRadius_pos.le).trans_lt hη₀_R_ru)
            have hlt := hr_u z hz_pad y' hy'_pad hzy_lt
            have hcoord : |F z i - F y' i| ≤ dist (e (s₁.map.outward true z)) (e (s₁.map.outward true y')) := by
              rw [dist_eq_norm]
              have h1 := abs_real_inner_le_norm (EuclideanSpace.single i (1 : ℝ))
                (e (s₁.map.outward true z) - e (s₁.map.outward true y'))
              simpa [EuclideanSpace.inner_single_left, F] using h1
            exact hcoord.trans hlt.le
          have hnorm_le : ‖convF η y' - e (s₁.map.outward true y')‖ ≤
              ∑ i : Fin N, |planeConv η (fun z => F z i) y' - F y' i| := by
            set v : EuclideanSpace ℝ (Fin N) := convF η y' - e (s₁.map.outward true y')
            have hsq : ∑ i : Fin N, |v i| ^ 2 ≤ (∑ i : Fin N, |v i|) ^ 2 := by
              rw [sq, Finset.sum_mul]
              refine Finset.sum_le_sum fun i _ => ?_
              rw [sq]
              exact mul_le_mul_of_nonneg_left
                (Finset.single_le_sum (fun j _ => abs_nonneg (v j)) (Finset.mem_univ i)) (abs_nonneg (v i))
            calc ‖v‖ = √(∑ i : Fin N, ‖v i‖ ^ 2) := EuclideanSpace.norm_eq v
              _ = √(∑ i : Fin N, |v i| ^ 2) := by simp [Real.norm_eq_abs]
              _ ≤ √((∑ i : Fin N, |v i|) ^ 2) := Real.sqrt_le_sqrt hsq
              _ = ∑ i : Fin N, |v i| := Real.sqrt_sq (Finset.sum_nonneg fun _ _ => abs_nonneg _)
              _ = ∑ i : Fin N, |planeConv η (fun z => F z i) y' - F y' i| := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  simp [v, convF, mollConvVec, F]
          rw [dist_eq_norm]
          calc ‖convF η y' - e (s₁.map.outward true y')‖
              ≤ ∑ _i : Fin N, (δ_e / (2 * ((N : ℝ) + 1))) :=
                hnorm_le.trans (Finset.sum_le_sum fun i _ => hcomp_bd i)
            _ = (N : ℝ) * (δ_e / (2 * ((N : ℝ) + 1))) := by simp
            _ < δ_e := by
                have hpos : (0 : ℝ) < 2 * ((N : ℝ) + 1) := by positivity
                rw [mul_div_assoc', div_lt_iff₀ hpos]
                nlinarith [hδe_pos]
      have hsub : G η y' - e (s₁.map.outward true y') =
          coreBump S₁ (y' 1) • (convF η y' - e (s₁.map.outward true y')) := by
        dsimp only [G, mollBlend, convF]; module
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (coreBump_nonneg _ _), ← dist_eq_norm]
      calc coreBump S₁ (y' 1) * dist (convF η y') (e (s₁.map.outward true y'))
          ≤ 1 * dist (convF η y') (e (s₁.map.outward true y')) :=
            mul_le_mul_of_nonneg_right (coreBump_le_one _ _) dist_nonneg
        _ = dist (convF η y') (e (s₁.map.outward true y')) := one_mul _
        _ < δ_e := hdist_conv
  -- 4. Build the cylinder map family `u₂ : unitInterval → FloerCylinderMap T p q`.
  have hG_joint_cont : Continuous (fun p : unitInterval × PlaneCoord => G ((p.1 : ℝ) * η₀) p.2) := by
    have hconv_cont : Continuous (fun p : unitInterval × PlaneCoord => convF ((p.1 : ℝ) * η₀) p.2) := by
      refine (EuclideanSpace.equiv (Fin N) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
      refine (planeConv_continuous_joint (hF_cont i)).comp_continuous
        (((continuous_subtype_val.comp continuous_fst).mul continuous_const).prod_mk continuous_snd)
        fun p => ⟨mul_nonneg p.1.2.1 hη₀_pos.le, trivial⟩
    have hcb_cont : Continuous (fun p : unitInterval × PlaneCoord => coreBump S₁ (p.2 1)) :=
      (coreBump_contDiff S₁).continuous.comp
        ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.comp continuous_snd)
    exact (hcb_cont.smul hconv_cont).add
      ((continuous_const.sub hcb_cont).smul (he_cont.comp (hs₁_out_cont.comp continuous_snd)))
  have hH_plane_cont : Continuous (fun p : unitInterval × PlaneCoord => r (G ((p.1 : ℝ) * η₀) p.2)) :=
    hr_cont.comp_continuous hG_joint_cont fun p =>
      (hG_tube ((p.1 : ℝ) * η₀) ⟨mul_nonneg p.1.2.1 hη₀_pos.le,
        mul_le_of_le_one_left hη₀_pos.le p.1.2.2⟩ p.2).1
  have hH_plane_end : ∀ (τ : unitInterval) (y : PlaneCoord), S₁ + 2 ≤ |y 1| →
      r (G ((τ : ℝ) * η₀) y) =
        if 0 ≤ y 1 then p.loop (y 0 : FloerTime) else q.loop (y 0 : FloerTime) := by
    intro τ y hy
    rw [hG_end _ y hy, hr_left]
    exact hconst y (by linarith)
  let u₂ : unitInterval → FloerCylinderMap T p q :=
    mollCylMap S₁ hS₁ r η₀ G hG_per hH_plane_cont hH_plane_end
  have hu₂_out : ∀ (τ : unitInterval) (y : PlaneCoord),
      (u₂ τ).outward true y = r (G ((τ : ℝ) * η₀) y) := fun τ y =>
    mollHraw_out r η₀ G hG_per τ y
  have hHraw_end : ∀ (τ : unitInterval) (y : PlaneCoord), S₁ + 2 ≤ |y 1| →
      (u₂ τ).outward true y =
        if 0 ≤ y 1 then p.loop (y 0 : FloerTime) else q.loop (y 0 : FloerTime) := fun τ y hy => by
    rw [hu₂_out τ y]
    exact hH_plane_end τ y hy
  have hu₂_zero : u₂ 0 = s₁.map := by
    cases hs : s₁.map with
    | mk su sneg spos =>
      have heq : (u₂ 0).u = su := by
        ext ⟨t, s⟩
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective t
        have h1 := hu₂_out 0 (mkPlane x s)
        rw [Set.Icc.coe_zero, zero_mul, hG_zero, hr_left] at h1
        have h2 : (u₂ 0).outward true (mkPlane x s) = (u₂ 0).u ((x : FloerTime), s) := by
          simp [FloerCylinderMap.outward, mkPlane_apply_zero, mkPlane_apply_one]
        have h3 : s₁.map.outward true (mkPlane x s) = su ((x : FloerTime), s) := by
          simp [FloerCylinderMap.outward, mkPlane_apply_zero, mkPlane_apply_one, hs]
        rw [← h2, h1, h3]
      cases hu0 : u₂ 0 with
      | mk u0u _ _ =>
        have : u0u = su := by simpa [hu0] using heq
        subst this; rfl
  have hrel : floerRelativeClass (u₂ 1) = floerRelativeClass s₁.map := by
    refine (floerRelativeClass_eq_of_retraction hε_r he_cont hr_left hr_cont fun y => ?_).symm
    rw [hu₂_out 1 y, Set.Icc.coe_one, one_mul, dist_comm]
    exact (hG_tube η₀ ⟨hη₀_pos.le, le_rfl⟩ y).2
  have hu₂_one_const : ∀ y : PlaneCoord, S₁ + 2 ≤ |y 1| →
      (u₂ 1).outward true y =
        if 0 ≤ y 1 then p.loop (y 0 : FloerTime) else q.loop (y 0 : FloerTime) := fun y hy =>
    hHraw_end 1 y hy
  -- 5. Global `C^∞` smoothness of `(u₂ 1).outward true`.
  have hu₂_one_smooth : ContMDiff 𝓘(ℝ, PlaneCoord) T.I ∞ ((u₂ 1).outward true) := by
    intro y
    have heq_all : (u₂ 1).outward true = fun z => r (G η₀ z) := by
      ext z; rw [hu₂_out 1 z, Set.Icc.coe_one, one_mul]
    rw [heq_all]
    have hmem_tube : G η₀ y ∈ thickening ε_r (range e) :=
      (hG_tube η₀ ⟨hη₀_pos.le, le_rfl⟩ y).1
    have hr_at : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) T.I ∞ r (G η₀ y) :=
      hr_sm.contMDiffAt (isOpen_thickening.mem_nhds hmem_tube)
    refine hr_at.comp y ?_
    rw [contMDiffAt_iff_contDiffAt]
    have hconv_at : ContDiffAt ℝ ∞ (convF η₀) y := by
      refine (EuclideanSpace.equiv (Fin N) ℝ).symm.contDiff.contDiffAt.comp y ?_
      exact contDiffAt_pi.2 fun i => planeConv_contDiffAt hη₀_pos (hF_cont i) y
    have hcb_at : ContDiffAt ℝ ∞ (fun z : PlaneCoord => coreBump S₁ (z 1)) y :=
      ((coreBump_contDiff S₁).comp (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff).contDiffAt
    by_cases hy1 : |y 1| < S₁ + 1
    · have hopen : IsOpen {z : PlaneCoord | |z 1| < S₁ + 1} :=
        isOpen_lt (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.abs continuous_const
      have hev : G η₀ =ᶠ[𝓝 y] convF η₀ := by
        filter_upwards [hopen.mem_nhds hy1] with z hz
        simp only [G, mollBlend, convF, coreBump_eq_one hz.le, one_smul, sub_self, zero_smul, add_zero]
      exact hconv_at.congr_of_eventuallyEq hev
    · have hy_gt : S₁ < |y 1| := by linarith [not_lt.1 hy1]
      have hF_at : ContDiffAt ℝ ∞ (fun z : PlaneCoord => e (s₁.map.outward true z)) y := by
        rcases lt_abs.1 hy_gt with hpos | hneg
        · have hopen : IsOpen {z : PlaneCoord | S₁ < z 1} :=
            isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
          have hev : (fun z : PlaneCoord => e (s₁.map.outward true z)) =ᶠ[𝓝 y]
              fun z => e (p.loop (z 0 : FloerTime)) := by
            filter_upwards [hopen.mem_nhds hpos] with z hz
            have hz_abs : S₁ ≤ |z 1| := by rw [abs_of_nonneg (by linarith)]; exact hz.le
            rw [hconst z hz_abs, if_pos (by linarith)]
          refine ContDiffAt.congr_of_eventuallyEq ?_ hev
          rw [← contMDiffAt_iff_contDiffAt]
          exact (he_sm.comp (p.smooth.comp
            (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff.contMDiff)).contMDiffAt
        · have hopen : IsOpen {z : PlaneCoord | z 1 < -S₁} :=
            isOpen_lt (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous continuous_const
          have hev : (fun z : PlaneCoord => e (s₁.map.outward true z)) =ᶠ[𝓝 y]
              fun z => e (q.loop (z 0 : FloerTime)) := by
            filter_upwards [hopen.mem_nhds (by linarith : y 1 < -S₁)] with z hz
            have hz_abs : S₁ ≤ |z 1| := by rw [abs_of_neg (by linarith)]; linarith
            rw [hconst z hz_abs, if_neg (by linarith)]
          refine ContDiffAt.congr_of_eventuallyEq ?_ hev
          rw [← contMDiffAt_iff_contDiffAt]
          exact (he_sm.comp (q.smooth.comp
            (EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff.contMDiff)).contMDiffAt
      exact (hcb_at.smul hconv_at).add ((contDiffAt_const.sub hcb_at).smul hF_at)
  -- 6. Tail membership & vanishing of `logAt` for `y 1 ≥ S₁ + 2`.
  have hu₂_end_b : ∀ (b : Bool) (τ : unitInterval) (y : PlaneCoord), S₁ + 2 ≤ y 1 →
      (u₂ τ).outward b y = (floerOrbitAt p q b).loop (y 0 : FloerTime) := by
    intro b τ y hy
    cases b with
    | true =>
      have h1 := hHraw_end τ y (by rw [abs_of_nonneg (by linarith)]; exact hy)
      rw [if_pos (by linarith)] at h1
      exact h1
    | false =>
      have h1 := hHraw_end τ (mkPlane (y 0) (-(y 1)))
        (by rw [mkPlane_apply_one, abs_neg, abs_of_nonneg (by linarith)]; exact hy)
      rw [mkPlane_apply_zero, mkPlane_apply_one, if_neg (by linarith)] at h1
      exact h1
  have hu₂_inTube : ∀ (b : Bool) (τ : unitInterval), (u₂ τ).inTube b (A b) (S₁ + 2) := by
    intro b τ y hy
    change (u₂ τ).outward b y ∈ (A b).image (y 0 : FloerTime)
    rw [hu₂_end_b b τ y hy]
    simpa [(A b).center] using ((A b).log_exp (y 0 : FloerTime) 0 ((A b).zero _)).1
  have hu₂_logAt_zero : ∀ (b : Bool) (τ : unitInterval) (y : PlaneCoord), S₁ + 2 ≤ y 1 →
      (u₂ τ).logAt b (A b) y = 0 := by
    intro b τ y hy
    change (A b).log (y 0 : FloerTime) ((u₂ τ).outward b y) = 0
    rw [hu₂_end_b b τ y hy, (A b).log_center]
  have hu₂_tail : ∀ (b : Bool) (τ : unitInterval),
      FloerTailBound k δ (S₁ + 2) ((u₂ τ).logAt b (A b)) ⊤ := by
    intro b τ
    have hO : IsOpen (endStrip (S₁ + 2)) :=
      isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
    have hzero_word : ∀ w : List PlaneCoord, chartWordDeriv w (fun _ : PlaneCoord => (0 : ℝ)) = fun _ => 0 := by
      intro w; induction w with
      | nil => rfl
      | cons v w ih => ext x; show fderiv ℝ (chartWordDeriv w (fun _ : PlaneCoord => (0 : ℝ))) x v = 0; rw [ih]; simp
    refine ⟨fun _ _ _ => (0 : ℝ), fun i ab _ => ?_, by simp⟩
    have hsm := (ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp.smoothWordWeak
      hO (contDiff_const : ContDiff ℝ ∞ (fun _ : PlaneCoord => (0 : ℝ))) (chartDirectionWord ab)).2
    rw [hzero_word] at hsm
    refine ⟨(chartWeakDerivWord_congr _ _ ?_ _).2 hsm, fun _ => rfl, aestronglyMeasurable_const⟩
    filter_upwards [ae_restrict_mem hO.measurableSet] with y hy
    have h0 := hu₂_logAt_zero b τ y hy.le
    simp [h0]
  -- 7. Vectorized input `vec τ y : Fin M_dim → ℝ` for local `W^{k,2}` and core continuity.
  let M_dim := N + N + 1
  let vec : unitInterval → PlaneCoord → Fin M_dim → ℝ := mollVec N S₁ η₀ F
  let G_from_vec : (Fin M_dim → ℝ) → EuclideanSpace ℝ (Fin N) := mollGFromVec N
  have hG_from_vec_sm : ContDiff ℝ ∞ G_from_vec := mollGFromVec_contDiff N
  have hG_from_vec_eq : ∀ τ y, G_from_vec (vec τ y) = G ((τ : ℝ) * η₀) y := fun τ y =>
    mollGFromVec_mollVec N S₁ η₀ (fun z => e (s₁.map.outward true z)) τ y
  have hvec_cont : Continuous (fun p : unitInterval × PlaneCoord => vec p.1 p.2) := by
    refine continuous_pi fun m => ?_
    unfold vec mollVec
    split_ifs with h1 h2
    · exact (planeConv_continuous_joint (hF_cont ⟨m.1, h1⟩)).comp_continuous
        (((continuous_subtype_val.comp continuous_fst).mul continuous_const).prod_mk continuous_snd)
        fun p => ⟨mul_nonneg p.1.2.1 hη₀_pos.le, trivial⟩
    · exact (hF_cont ⟨m.1 - N, by omega⟩).comp continuous_snd
    · exact (coreBump_contDiff S₁).continuous.comp
        ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.comp continuous_snd)
  have hvec_sob : ∀ (τ : unitInterval) (U₀ : Set PlaneCoord), IsOpen U₀ → IsCompact (closure U₀) →
      ∀ m : Fin M_dim, IsChartSobolev U₀ k 2 (fun y => vec τ y m) := by
    intro τ U₀ hU₀ hU₀c m
    unfold vec mollVec
    split_ifs with h1 h2
    · rcases eq_or_lt_of_le τ.2.1 with h0 | hpos
      · have heq : (fun y => planeConv ((τ : ℝ) * η₀) (fun z => F z ⟨m.1, h1⟩) y) =
            fun y => F y ⟨m.1, h1⟩ := by
          ext y; rw [← h0, zero_mul]; simp [planeConv]
        rw [heq]; exact hF_sob U₀ hU₀ hU₀c ⟨m.1, h1⟩
      · have hsm : ContDiff ℝ ∞ (planeConv ((τ : ℝ) * η₀) (fun z => F z ⟨m.1, h1⟩)) :=
          contDiff_iff_contDiffAt.2 fun y => planeConv_contDiffAt (mul_pos hpos hη₀_pos) (hF_cont ⟨m.1, h1⟩) y
        exact Rows.Evaluations.isChartSobolev_of_smoothOn hU₀ isOpen_univ hU₀c subset_closure
          (subset_univ _) (fun n => (hsm.of_le (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))).contDiffOn) k
    · exact hF_sob U₀ hU₀ hU₀c ⟨m.1 - N, by omega⟩
    · have hsm : ContDiff ℝ ∞ (fun y : PlaneCoord => coreBump S₁ (y 1)) :=
        (coreBump_contDiff S₁).comp (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff
      exact Rows.Evaluations.isChartSobolev_of_smoothOn hU₀ isOpen_univ hU₀c subset_closure
        (subset_univ _) (fun n => (hsm.of_le (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))).contDiffOn) k
  have hvec_diff_tendsto : ∀ (τ₀ : unitInterval) (U₀ : Set PlaneCoord), IsOpen U₀ →
      IsCompact (closure U₀) →
      Tendsto (fun τ : unitInterval =>
        ∑ m : Fin M_dim, chartSobolevENorm U₀ k 2 (fun y => vec τ y m - vec τ₀ y m))
        (𝓝 τ₀) (𝓝 0) := by
    intro τ₀ U₀ hU₀ hU₀c
    have h0 : (0 : ℝ≥0∞) = ∑ _m : Fin M_dim, (0 : ℝ≥0∞) := by simp
    rw [h0]
    refine tendsto_finset_sum _ fun m _ => ?_
    unfold vec mollVec
    split_ifs with h1 h2
    · rcases eq_or_lt_of_le τ₀.2.1 with h0 | hpos
      · have hτ0 : (τ₀ : ℝ) = 0 := h0.symm
        obtain ⟨R_U, hR_U⟩ := hU₀c.isBounded.subset_closedBall (0 : PlaneCoord)
        set U_big : Set PlaneCoord := ball 0 (max R_U 0 + 1)
        have hU0_big : IsChartRelCompact U₀ U_big :=
          ⟨hU₀c, fun y hy => mem_ball_zero_iff.2
            ((mem_closedBall_zero_iff.1 (hR_U hy)).trans_lt (by linarith [le_max_left R_U 0]))⟩
        have ht_gt := planeConv_enorm_sub_tendsto isOpen_ball hU₀ hU0_big
          (hF_sob U_big isOpen_ball (isCompact_closure_ball_mp 0 _) ⟨m.1, h1⟩)
        rw [ENNReal.tendsto_nhds_zero] at ht_gt ⊢
        intro ε hε
        obtain ⟨δ_gt, hδ_gt_pos, hδ_gt⟩ := Metric.mem_nhdsWithin_iff.1 (ht_gt ε hε)
        have hnhds : ball τ₀ (δ_gt / η₀) ∈ 𝓝 τ₀ := ball_mem_nhds τ₀ (div_pos hδ_gt_pos hη₀_pos)
        filter_upwards [hnhds] with τ hτ
        have hτ_lt : (τ : ℝ) * η₀ < δ_gt := by
          have hd : |(τ : ℝ)| < δ_gt / η₀ := by
            simpa [Subtype.dist_eq, Real.dist_eq, hτ0] using mem_ball.1 hτ
          rw [abs_of_nonneg τ.2.1, lt_div_iff₀ hη₀_pos] at hd
          exact hd
        rcases eq_or_lt_of_le τ.2.1 with hτ_zero | hτ_pos
        · have heq : (fun y => planeConv ((τ : ℝ) * η₀) (fun z => F z ⟨m.1, h1⟩) y -
              planeConv ((τ₀ : ℝ) * η₀) (fun z => F z ⟨m.1, h1⟩) y) = fun _ => (0 : ℝ) := by
            ext y; rw [← hτ_zero, hτ0, sub_self]
          rw [heq, chartSobolevENorm_zero_mp hU₀]
          exact zero_le _
        · have heq : (fun y => planeConv ((τ : ℝ) * η₀) (fun z => F z ⟨m.1, h1⟩) y -
              planeConv ((τ₀ : ℝ) * η₀) (fun z => F z ⟨m.1, h1⟩) y) =
              fun y => planeConv ((τ : ℝ) * η₀) (fun z => F z ⟨m.1, h1⟩) y - F y ⟨m.1, h1⟩ := by
            ext y; rw [hτ0, zero_mul]; simp [planeConv]
          rw [heq]
          exact hδ_gt ⟨mem_ball_zero_iff.2 (by rw [Real.norm_of_nonneg (mul_pos hτ_pos hη₀_pos).le]; exact hτ_lt),
            mul_pos hτ_pos hη₀_pos⟩
      · have ht_pos := planeConv_enorm_tendsto_pos (k := k) hU₀ hU₀c (hF_cont ⟨m.1, h1⟩) (mul_pos hpos hη₀_pos)
        have hmul_cont : Continuous (fun τ : unitInterval => (τ : ℝ) * η₀) :=
          continuous_subtype_val.mul continuous_const
        exact ht_pos.comp hmul_cont.continuousAt
    · have heq : (fun _ : unitInterval => chartSobolevENorm U₀ k 2
          (fun y => F y ⟨m.1 - N, by omega⟩ - F y ⟨m.1 - N, by omega⟩)) = fun _ => 0 := by
        ext _; simp_rw [sub_self]; exact chartSobolevENorm_zero_mp hU₀
      rw [heq]; exact tendsto_const_nhds
    · have heq : (fun _ : unitInterval => chartSobolevENorm U₀ k 2
          (fun y => coreBump S₁ (y 1) - coreBump S₁ (y 1))) = fun _ => 0 := by
        ext _; simp_rw [sub_self]; exact chartSobolevENorm_zero_mp hU₀
      rw [heq]; exact tendsto_const_nhds
  -- Local `W^{k,2}` regularity of `u₂ τ`.
  have hu₂_localW : ∀ (τ : unitInterval) (x : T.M) (V : Set PlaneCoord),
      IsOpen V → IsCompact (closure V) → (u₂ τ).inPatch x V →
      ∀ (n : ℕ) (e' : T.E ≃L[ℝ] (Fin n → ℝ)) (j : Fin n),
        IsChartSobolev V k 2 (fun y => (u₂ τ).coord x e' y j) := by
    intro τ x V hV hVc hpatch n e' j
    let W_src : Set (EuclideanSpace ℝ (Fin N)) :=
      thickening ε_r (range e) ∩ r ⁻¹' (extChartAt T.I x).source
    have hW_src_open : IsOpen W_src :=
      hr_cont.isOpen_inter_preimage isOpen_thickening (isOpen_extChartAt_source (I := T.I) x)
    have hopen_pre : IsOpen ((fun y => G ((τ : ℝ) * η₀) y) ⁻¹' W_src) :=
      hW_src_open.preimage (hG_joint_cont.comp (continuous_const.prod_mk continuous_id))
    have hcl_sub : closure V ⊆ (fun y => G ((τ : ℝ) * η₀) y) ⁻¹' W_src := fun y hy =>
      ⟨(hG_tube ((τ : ℝ) * η₀) ⟨mul_nonneg τ.2.1 hη₀_pos.le,
        mul_le_of_le_one_left hη₀_pos.le τ.2.2⟩ y).1,
       by simpa [hu₂_out τ y] using hpatch hy⟩
    obtain ⟨δ_V, hδ_V_pos, hcthick⟩ := hVc.exists_cthickening_subset_open hopen_pre hcl_sub
    set U₀ : Set PlaneCoord := thickening (δ_V / 2) (closure V)
    have hU₀_open : IsOpen U₀ := isOpen_thickening
    have hU₀_cl_sub : closure U₀ ⊆ cthickening δ_V (closure V) :=
      (closure_thickening_subset_cthickening _ _).trans (cthickening_mono (by linarith) _)
    have hU₀c : IsCompact (closure U₀) := compact_closure_thickening_mp hVc hδ_V_pos
    have hVU : IsChartRelCompact V U₀ :=
      ⟨hVc, self_subset_thickening (half_pos hδ_V_pos) (closure V)⟩
    let W_Φ : Set (ℝ × (Fin M_dim → ℝ)) := Set.univ ×ˢ (G_from_vec ⁻¹' W_src)
    have hW_Φ_open : IsOpen W_Φ :=
      isOpen_univ.prod (hW_src_open.preimage hG_from_vec_sm.continuous)
    let Φ : ℝ × (Fin M_dim → ℝ) → Fin n → ℝ := fun p =>
      e' (extChartAt T.I x (r (G_from_vec p.2)))
    have hΦ_sm : ContDiffOn ℝ ∞ Φ W_Φ := by
      have h1 : ContMDiffOn 𝓘(ℝ, ℝ × (Fin M_dim → ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞
          (fun p : ℝ × (Fin M_dim → ℝ) => G_from_vec p.2) W_Φ :=
        (hG_from_vec_sm.comp contDiff_snd).contMDiff.contMDiffOn
      have h2 : ContMDiffOn 𝓘(ℝ, ℝ × (Fin M_dim → ℝ)) T.I ∞
          (fun p : ℝ × (Fin M_dim → ℝ) => r (G_from_vec p.2)) W_Φ :=
        hr_sm.comp h1 fun p hp => hp.2.1
      have h3 : ContMDiffOn 𝓘(ℝ, ℝ × (Fin M_dim → ℝ)) 𝓘(ℝ, T.E) ∞
          (fun p : ℝ × (Fin M_dim → ℝ) => extChartAt T.I x (r (G_from_vec p.2))) W_Φ :=
        (contMDiffOn_extChartAt (I := T.I) (x := x)).comp h2 fun p hp => by
          simpa [extChartAt_source] using hp.2.2
      rw [contMDiffOn_iff_contDiffOn] at h3
      exact e'.contDiff.comp_contDiffOn h3
    let K_Φ : Set (ℝ × (Fin M_dim → ℝ)) :=
      (fun y : PlaneCoord => (y 0, vec τ y)) '' closure U₀
    have hK_Φ_comp : IsCompact K_Φ :=
      hU₀c.image (((EuclideanSpace.proj (0 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous).prod_mk
        (hvec_cont.comp (continuous_const.prod_mk continuous_id)))
    have hK_Φ_sub : K_Φ ⊆ W_Φ := by
      rintro _ ⟨y, hy, rfl⟩
      refine ⟨trivial, ?_⟩
      show G_from_vec (vec τ y) ∈ W_src
      rw [hG_from_vec_eq]
      exact hcthick (hU₀_cl_sub hy)
    have hRne : (∑ m : Fin M_dim, chartSobolevENorm U₀ k 2 (fun y => vec τ y m)) ≠ ⊤ :=
      ENNReal.sum_ne_top.2 fun m _ =>
        FloerLinearization.Continuity.Norms.TgtPatch.enorm_ne hU₀_open (hvec_sob τ U₀ hU₀_open hU₀c m)
    obtain ⟨_, _, hcomp⟩ :=
      ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Comp.compositionGeneralBound
        M_dim n k hk4 U₀ V hU₀_open hV hVU W_Φ K_Φ hW_Φ_open hK_Φ_comp hK_Φ_sub Φ hΦ_sm _ hRne
    have hres := (hcomp (vec τ)
      (hvec_cont.comp (continuous_const.prod_mk continuous_id)).continuousOn
      (fun y hy => Set.mem_image_of_mem _ (subset_closure hy)) le_rfl).1 j
    have heq : (fun y => (u₂ τ).coord x e' y j) = fun y => Φ (y 0, vec τ y) j := by
      ext y; simp only [FloerCylinderMap.coord, Φ, hu₂_out, hG_from_vec_eq]
    rwa [heq]
  have hu₂_weighted : ∀ τ : unitInterval, (u₂ τ).weighted k δ := fun τ =>
    ⟨hu₂_localW τ, fun b => ⟨A b, S₁ + 2, by linarith, hu₂_inTube b τ, hu₂_tail b τ⟩⟩
  -- 8. Build `γ₂` and prove continuity in `FloerStage.standard`.
  have hγ₂_cont : @Continuous unitInterval (FloerStage T p q k δ R) inferInstance
      (FloerStage.standard T p q k δ R)
      (fun τ => ⟨s₁.path, s₁.small, u₂ τ, hu₂_weighted τ, s₁.left, s₁.right⟩) :=
    mollify_stage_continuous T p q k δ R s₁ S₁ hS₁ hk4 N e ε_r r hr_sm hr_cont A η₀ hη₀_pos
      G hG_joint_cont hG_tube u₂ hu₂_weighted hu₂_out hu₂_inTube hu₂_logAt_zero
      M_dim vec G_from_vec hG_from_vec_sm hG_from_vec_eq hvec_cont hvec_sob hvec_diff_tendsto
  exact ⟨u₂ 1, hu₂_weighted 1,
    fun τ => ⟨s₁.path, s₁.small, u₂ τ, hu₂_weighted τ, s₁.left, s₁.right⟩,
    hγ₂_cont, rfl, hu₂_zero, rfl, rfl, hrel, hu₂_one_smooth, ⟨S₁ + 2, hu₂_one_const⟩⟩

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.Smooth
