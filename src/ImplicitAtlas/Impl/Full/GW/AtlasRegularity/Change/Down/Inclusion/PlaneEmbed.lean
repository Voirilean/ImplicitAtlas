import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion.PlaneSobolev
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion.PlaneCauchy
import ImplicitAtlas.Impl.Full.EL.SobolevChartEmbedding.SmoothEstimate

/-!
Sobolev-to-`C^k` interior regularity on plane domains: a continuous `W^{k₀, 2}(U)` function with
`k + 2 ≤ k₀` is `ContDiffOn ℝ k f U`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion

set_option maxHeartbeats 800000

open MeasureTheory Filter Metric Set
open scoped ENNReal Topology
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.Mollifier
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.SmoothEstimate

private theorem iteratedFDeriv_sub_of_smooth {f g : PlaneCoord → ℝ}
    (hf : ∀ m : ℕ, ContDiff ℝ m f) (hg : ∀ m : ℕ, ContDiff ℝ m g) :
    ∀ (j : ℕ) (y : PlaneCoord),
      iteratedFDeriv ℝ j (fun z => f z - g z) y =
        iteratedFDeriv ℝ j f y - iteratedFDeriv ℝ j g y
  | 0, y => by ext; simp [iteratedFDeriv_zero_apply]
  | j + 1, y => by
      have he : iteratedFDeriv ℝ j (fun z => f z - g z) =
          fun z => iteratedFDeriv ℝ j f z - iteratedFDeriv ℝ j g z :=
        funext (iteratedFDeriv_sub_of_smooth hf hg j)
      have hfd : fderiv ℝ (iteratedFDeriv ℝ j (fun z => f z - g z)) y =
          fderiv ℝ (iteratedFDeriv ℝ j f) y - fderiv ℝ (iteratedFDeriv ℝ j g) y := by
        rw [he]
        exact fderiv_sub
          (((hf (j + 1)).iteratedFDeriv_right (by norm_cast; omega)).differentiable le_rfl y)
          (((hg (j + 1)).iteratedFDeriv_right (by norm_cast; omega)).differentiable le_rfl y)
      ext m
      simp [iteratedFDeriv_succ_apply_left, hfd]

private theorem chartWordDeriv_smooth {f : PlaneCoord → ℝ}
    (hf : ∀ m : ℕ, ContDiff ℝ m f) :
    ∀ (w : List PlaneCoord) (m : ℕ), ContDiff ℝ m (chartWordDeriv w f)
  | [], m => hf m
  | _ :: w, m =>
      ((chartWordDeriv_smooth hf w (m + 1)).fderiv_right le_rfl).clm_apply contDiff_const

private theorem chartWordDeriv_sub_of_smooth {f g : PlaneCoord → ℝ}
    (hf : ∀ m : ℕ, ContDiff ℝ m f) (hg : ∀ m : ℕ, ContDiff ℝ m g) :
    ∀ (w : List PlaneCoord) (x : PlaneCoord),
      chartWordDeriv w (fun y => f y - g y) x = chartWordDeriv w f x - chartWordDeriv w g x
  | [], _ => rfl
  | v :: w, x => by
      have he : chartWordDeriv w (fun y => f y - g y) =
          fun y => chartWordDeriv w f y - chartWordDeriv w g y :=
        funext (chartWordDeriv_sub_of_smooth hf hg w)
      show fderiv ℝ (chartWordDeriv w (fun y => f y - g y)) x v =
        fderiv ℝ (chartWordDeriv w f) x v - fderiv ℝ (chartWordDeriv w g) x v
      rw [he, fderiv_sub ((chartWordDeriv_smooth hf w 1).differentiable le_rfl x)
        ((chartWordDeriv_smooth hg w 1).differentiable le_rfl x)]
      rfl

theorem contDiffOn_of_isChartSobolev_two {U : Set PlaneCoord} (hU : IsOpen U) {k k₀ : ℕ}
    (hk : k + 2 ≤ k₀) {f : PlaneCoord → ℝ} (hf : IsChartSobolev U k₀ 2 f)
    (hfc : ContinuousOn f U) :
    ContDiffOn ℝ k f U := by
  have hp : IsSobolevExponent (2 : ℝ≥0∞) := ⟨by norm_num, by norm_num⟩
  have hp1 : (1 : ℝ≥0∞) ≤ 2 := hp.1.le
  have hkℓ : ChartSobolevPointwiseCondition k₀ k 2 := by
    show (2 : ℝ) < ((k₀ : ℝ) - k) * (2 : ℝ≥0∞).toReal
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    have hle : (k : ℝ) + 2 ≤ k₀ := by exact_mod_cast hk
    rw [h2]
    linarith
  obtain ⟨G, hG⟩ := hf
  have hFli : LocallyIntegrableOn f U volume := hfc.locallyIntegrableOn hU.measurableSet
  have hGli : ∀ ab ∈ chartMultiIndices k₀, LocallyIntegrableOn (G ab) U volume := fun ab hab =>
    locallyIntegrableOn_of_locallyIntegrable_restrict ((hG ab hab).2.locallyIntegrable hp1)
  intro x hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU x hx
  set V : Set PlaneCoord := ball x (r / 2)
  have hV : IsOpen V := isOpen_ball
  have hVU : IsChartRelCompact V U :=
    ⟨(isCompact_closedBall x (r / 2)).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall,
      closure_ball_subset_closedBall.trans
        ((closedBall_subset_ball (half_lt_self hr)).trans hball)⟩
  obtain ⟨δ, hδ, hsub⟩ := hVU.1.exists_cthickening_subset_open hU hVU.2
  set V₁ : Set PlaneCoord := thickening (δ / 2) (closure V)
  have hV₁open : IsOpen V₁ := isOpen_thickening
  have hVV₁ : IsChartRelCompact V V₁ := ⟨hVU.1, self_subset_thickening (half_pos hδ) _⟩
  have hclV₁ : closure V₁ ⊆ cthickening (δ / 2) (closure V) :=
    closure_thickening_subset_cthickening _ _
  have hV₁U : IsChartRelCompact V₁ U :=
    ⟨(hVU.1.cthickening (r := δ / 2)).of_isClosed_subset isClosed_closure hclV₁,
      hclV₁.trans ((cthickening_mono (by linarith) _).trans hsub)⟩
  obtain ⟨C, hC, hest⟩ := smoothInteriorEstimate V₁ V hV₁open hV hVV₁ k₀ k 2 hp hkℓ
  obtain ⟨ε₁, hε₁, hjet⟩ := mollify_chartWeakJet U hU k₀ 2 hp f G hG V₁ hV₁open hV₁U
  obtain ⟨_, _, _, hconv0⟩ := mollify_chartWordDeriv U hU 0 f (contDiffOn_zero.2 hfc) V hV hVU
  let seq : ℕ → ℝ := fun n => ε₁ / (n + 2 : ℝ)
  have hseq_pos : ∀ n, 0 < seq n := fun n => div_pos hε₁ (by positivity)
  have hseq_lt : ∀ n, seq n < ε₁ := fun n => by
    dsimp [seq]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hseq_tend : Tendsto seq atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall hseq_pos)
    have hden : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop hden
  let u : ℕ → PlaneCoord → ℝ := fun n => mollify U (seq n) f
  have hu_sm : ∀ (n m : ℕ), ContDiff ℝ m (u n) := fun n m =>
    mollify_contDiff U hU (seq n) (hseq_pos n) f hFli m
  have hu_pt : ∀ y ∈ V, Tendsto (fun n => u n y) atTop (𝓝 (f y)) := by
    intro y hy
    refine Metric.tendsto_nhds.2 fun η hη => ?_
    have h1 := hconv0 [] (by simp) η hη
    filter_upwards [hseq_tend.eventually h1] with n hn
    rw [Real.dist_eq]
    exact hn y (subset_closure hy)
  have hC_unif : ∀ j ≤ k, ∀ η > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ y ∈ V,
      ‖iteratedFDeriv ℝ j (u m) y - iteratedFDeriv ℝ j (u n) y‖ < η := by
    intro j hj η hη
    have hNcard : (0 : ℝ) < ((chartMultiIndices k₀).card : ℝ) := by
      have h00 : (0, 0) ∈ chartMultiIndices k₀ := by simp [chartMultiIndices]
      exact Nat.cast_pos.2 (Finset.card_pos.2 ⟨(0, 0), h00⟩)
    set τ : ℝ := η / (4 * C * Real.sqrt ((chartMultiIndices k₀).card : ℝ))
    have hτ : 0 < τ := div_pos hη (by positivity)
    have hlp : ∀ ab ∈ chartMultiIndices k₀, ∃ N : ℕ, ∀ n ≥ N,
        eLpNorm (fun y => mollify U (seq n) (G ab) y - G ab y) 2 (volume.restrict U) <
          ENNReal.ofReal τ := by
      intro ab hab
      have ht := (mollify_tendsto_eLpNorm U hU 2 hp (G ab) (hG ab hab).2).comp hseq_tend
      have hmem : Set.Iio (ENNReal.ofReal τ) ∈ 𝓝 (0 : ℝ≥0∞) :=
        Iio_mem_nhds (ENNReal.ofReal_pos.2 hτ)
      exact Filter.eventually_atTop.1 (ht.eventually hmem)
    choose N_ab hN_ab using hlp
    let N : ℕ := (chartMultiIndices k₀).sup (fun ab => if h : ab ∈ chartMultiIndices k₀ then N_ab ab h else 0)
    refine ⟨N, fun m hm n hn y hy => ?_⟩
    have hdiff_sm : ∀ r : ℕ, ContDiff ℝ r (fun z => u m z - u n z) := fun r =>
      (hu_sm m r).sub (hu_sm n r)
    have hae : ∀ ab ∈ chartMultiIndices k₀,
        chartWordDeriv (chartDirectionWord ab) (fun z => u m z - u n z)
          =ᵐ[volume.restrict V₁] fun z => mollify U (seq m) (G ab) z - mollify U (seq n) (G ab) z := by
      intro ab hab
      refine (ae_restrict_iff' hV₁open.measurableSet).2 (Eventually.of_forall fun z hz => ?_)
      rw [chartWordDeriv_sub_of_smooth (hu_sm m) (hu_sm n),
        hjet (seq m) ⟨hseq_pos m, hseq_lt m⟩ ab hab z hz,
        hjet (seq n) ⟨hseq_pos n, hseq_lt n⟩ ab hab z hz]
    have hLp_ab : ∀ ab ∈ chartMultiIndices k₀,
        eLpNorm (chartWordDeriv (chartDirectionWord ab) (fun z => u m z - u n z)) 2 (volume.restrict V₁)
          ≤ ENNReal.ofReal (2 * τ) := by
      intro ab hab
      rw [eLpNorm_congr_ae (hae ab hab)]
      have hsub1 : (fun z => mollify U (seq m) (G ab) z - mollify U (seq n) (G ab) z) =
          (fun z => mollify U (seq m) (G ab) z - G ab z) -
          (fun z => mollify U (seq n) (G ab) z - G ab z) := by
        funext z; dsimp only [Pi.sub_apply]; ring
      rw [hsub1]
      have hm1 : AEStronglyMeasurable (fun z => mollify U (seq m) (G ab) z - G ab z)
          (volume.restrict V₁) :=
        ((mollify_contDiff U hU (seq m) (hseq_pos m) (G ab) (hGli ab hab) 0).continuous.aestronglyMeasurable).sub
          ((hG ab hab).2.1.mono_measure (Measure.restrict_mono (subset_closure.trans hV₁U.2) le_rfl))
      have hm2 : AEStronglyMeasurable (fun z => mollify U (seq n) (G ab) z - G ab z)
          (volume.restrict V₁) :=
        ((mollify_contDiff U hU (seq n) (hseq_pos n) (G ab) (hGli ab hab) 0).continuous.aestronglyMeasurable).sub
          ((hG ab hab).2.1.mono_measure (Measure.restrict_mono (subset_closure.trans hV₁U.2) le_rfl))
      have hle_m : N_ab ab hab ≤ m := le_trans (by
        have h := Finset.le_sup (f := fun ab => if h : ab ∈ chartMultiIndices k₀ then N_ab ab h else 0) hab
        simpa [hab] using h) hm
      have hle_n : N_ab ab hab ≤ n := le_trans (by
        have h := Finset.le_sup (f := fun ab => if h : ab ∈ chartMultiIndices k₀ then N_ab ab h else 0) hab
        simpa [hab] using h) hn
      refine (eLpNorm_sub_le hm1 hm2 hp1).trans ?_
      have hb1 : eLpNorm (fun z => mollify U (seq m) (G ab) z - G ab z) 2 (volume.restrict V₁) ≤
          ENNReal.ofReal τ :=
        (eLpNorm_mono_measure _ (Measure.restrict_mono (subset_closure.trans hV₁U.2) le_rfl)).trans
          (hN_ab ab hab m hle_m).le
      have hb2 : eLpNorm (fun z => mollify U (seq n) (G ab) z - G ab z) 2 (volume.restrict V₁) ≤
          ENNReal.ofReal τ :=
        (eLpNorm_mono_measure _ (Measure.restrict_mono (subset_closure.trans hV₁U.2) le_rfl)).trans
          (hN_ab ab hab n hle_n).le
      calc eLpNorm _ 2 (volume.restrict V₁) + eLpNorm _ 2 (volume.restrict V₁)
          ≤ ENNReal.ofReal τ + ENNReal.ofReal τ := add_le_add hb1 hb2
        _ = ENNReal.ofReal (2 * τ) := by rw [← ENNReal.ofReal_add hτ.le hτ.le]; ring_nf
    have hmem : ∀ ab ∈ chartMultiIndices k₀,
        Memℒp (chartWordDeriv (chartDirectionWord ab) (fun z => u m z - u n z)) 2 (volume.restrict V₁) :=
      fun ab hab => ⟨(chartWordDeriv_smooth hdiff_sm _ 0).continuous.aestronglyMeasurable,
        (hLp_ab ab hab).trans_lt ENNReal.ofReal_lt_top⟩
    have hb := hest (fun z => u m z - u n z) (fun r => (hdiff_sm r).contDiffOn) hmem y (subset_closure hy) j hj
    have hsub_ifd : iteratedFDeriv ℝ j (fun z => u m z - u n z) y =
        iteratedFDeriv ℝ j (u m) y - iteratedFDeriv ℝ j (u n) y :=
      iteratedFDeriv_sub_of_smooth (hu_sm m) (hu_sm n) j y
    rw [hsub_ifd] at hb
    have hJ : (chartJetNormPow V₁ k₀ 2 (fun ab =>
        chartWordDeriv (chartDirectionWord ab) (fun z => u m z - u n z)) ^ (1 / (2 : ℝ≥0∞).toReal)).toReal
        ≤ 2 * τ * Real.sqrt ((chartMultiIndices k₀).card : ℝ) := by
      have h2r : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      rw [h2r]
      have hpow : chartJetNormPow V₁ k₀ 2 (fun ab =>
          chartWordDeriv (chartDirectionWord ab) (fun z => u m z - u n z)) ≤
          ENNReal.ofReal (((chartMultiIndices k₀).card : ℝ) * (2 * τ) ^ 2) := by
        unfold chartJetNormPow
        calc ∑ ab ∈ chartMultiIndices k₀,
              ∫⁻ z in V₁, (‖chartWordDeriv (chartDirectionWord ab) (fun z => u m z - u n z) z‖₊ : ℝ≥0∞) ^ (2 : ℝ≥0∞).toReal
            ≤ ∑ _ab ∈ chartMultiIndices k₀, ENNReal.ofReal ((2 * τ) ^ 2) := by
              refine Finset.sum_le_sum fun ab hab => ?_
              rw [lintegral_nnnorm_rpow_eq _ hp, h2r]
              have h1 := ENNReal.rpow_le_rpow (hLp_ab ab hab) (by norm_num : (0 : ℝ) ≤ 2)
              rwa [ENNReal.ofReal_rpow_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * τ)
                (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two] at h1
          _ = ENNReal.ofReal (((chartMultiIndices k₀).card : ℝ) * (2 * τ) ^ 2) := by
              rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
                ENNReal.ofReal_natCast]
      have h1 := ENNReal.rpow_le_rpow hpow (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h1
      have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
      rw [ENNReal.toReal_ofReal (by positivity)] at h2
      refine h2.trans_eq ?_
      rw [Real.mul_rpow (Nat.cast_nonneg _) (by positivity),
        ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
        Real.sqrt_sq (by positivity)]
      ring
    calc ‖iteratedFDeriv ℝ j (u m) y - iteratedFDeriv ℝ j (u n) y‖
        ≤ C * (2 * τ * Real.sqrt ((chartMultiIndices k₀).card : ℝ)) :=
          hb.trans (mul_le_mul_of_nonneg_left hJ hC.le)
      _ = η / 2 := by
          dsimp [τ]
          field_simp [hC.ne', (Real.sqrt_pos.2 hNcard).ne']
          ring
      _ < η := half_lt_self hη
  have hcdV : ContDiffOn ℝ k f V :=
    contDiffOn_of_uniform_cauchy hV k u f (fun n => (hu_sm n k).contDiffOn) hu_pt hC_unif
  exact (hcdV.contDiffAt (hV.mem_nhds (mem_ball_self (half_pos hr)))).contDiffWithinAt

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion
end
