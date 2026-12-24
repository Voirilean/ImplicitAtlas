import ImplicitAtlas.Specs.Full.EL.SobolevLegality
import ImplicitAtlas.Impl.Full.EL.SobolevChartBanach.JetNorm
import ImplicitAtlas.Impl.Full.EL.SobolevChartEmbedding.Mollifier
import ImplicitAtlas.Impl.Full.EL.SobolevChartEmbedding.SmoothEstimate

/-!
Pardon, arXiv:1309.2370, Appendix B.1 (B.1.7), C.1.6 (C.1.10) and C.4: the interior estimate of
the embedding `W^{k,p} ↪ C^ℓ` for `(k - ℓ) p > 2` on plane domains, for functions which are
already of class `C^ℓ`.  The function is mollified, the estimate for smooth functions is applied
to the mollifications on an intermediate open set, and the mollification parameter tends to zero.
-/

noncomputable section

namespace ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.InteriorEstimate

open MeasureTheory Filter Metric Set
open scoped ENNReal Topology
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.Mollifier
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.SmoothEstimate
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach

/-- For a function of class `C^ℓ` on an open set, the word derivative along `n ≤ ℓ` directions
is the iterated derivative evaluated at these directions. -/
private theorem wordDeriv_ofFn_contDiffOn {U : Set PlaneCoord} (hU : IsOpen U) {ℓ : ℕ}
    {f : PlaneCoord → ℝ} (hf : ContDiffOn ℝ ℓ f U) :
    ∀ n : ℕ, n ≤ ℓ → ∀ (m : Fin n → PlaneCoord) (x : PlaneCoord), x ∈ U →
      chartWordDeriv (List.ofFn m) f x = iteratedFDeriv ℝ n f x m
  | 0, _, m, x, _ => by simp [chartWordDeriv]
  | n + 1, hn, m, x, hx => by
      have h : chartWordDeriv (List.ofFn fun i => m i.succ) f
          =ᶠ[𝓝 x] fun y => iteratedFDeriv ℝ n f y (fun i => m i.succ) := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact wordDeriv_ofFn_contDiffOn hU hf n (by omega) _ y hy
      have h1 : DifferentiableOn ℝ (iteratedFDerivWithin ℝ n f U) U :=
        hf.differentiableOn_iteratedFDerivWithin (by exact_mod_cast (by omega : n < ℓ))
          hU.uniqueDiffOn
      have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ n f) x := by
        refine ((h1 x hx).differentiableAt (hU.mem_nhds hx)).congr_of_eventuallyEq ?_
        filter_upwards [hU.mem_nhds hx] with y hy
        exact (iteratedFDerivWithin_of_isOpen n hU hy).symm
      rw [List.ofFn_succ, iteratedFDeriv_succ_apply_left]
      show fderiv ℝ (chartWordDeriv (List.ofFn fun i => m i.succ) f) x (m 0) = _
      rw [h.fderiv_eq, fderiv_continuousMultilinear_apply_const_apply hd]
      rfl

/-- **Interior chart estimate** (Pardon B.1.7, C.4): for `(k - ℓ) p > 2`, all derivatives of
order at most `ℓ` of a `C^ℓ` member of `W^{k,p}(U)` are bounded on `closure V`, for `V`
relatively compact in `U`, by a constant times its chart norm. -/
theorem interiorChartEstimate (U : Set PlaneCoord) (hU : IsOpen U) (k ℓ : ℕ) (p : ℝ≥0∞)
    (hp : IsSobolevExponent p) (hkℓ : ChartSobolevPointwiseCondition k ℓ p) :
    InteriorChartEstimate U k ℓ p := by
  intro V hV hVU
  have hp1 : 1 ≤ p := hp.1.le
  obtain ⟨δ, hδ, hsub⟩ := hVU.1.exists_cthickening_subset_open hU hVU.2
  set V₁ : Set PlaneCoord := thickening (δ / 2) (closure V) with hV₁
  have hV₁open : IsOpen V₁ := isOpen_thickening
  have hVV₁ : IsChartRelCompact V V₁ := ⟨hVU.1, self_subset_thickening (half_pos hδ) _⟩
  have hclV₁ : closure V₁ ⊆ cthickening (δ / 2) (closure V) :=
    closure_thickening_subset_cthickening _ _
  have hV₁U : IsChartRelCompact V₁ U :=
    ⟨(hVU.1.cthickening (r := δ / 2)).of_isClosed_subset isClosed_closure hclV₁,
      hclV₁.trans ((cthickening_mono (by linarith) _).trans hsub)⟩
  obtain ⟨C, hC, hest⟩ := smoothInteriorEstimate V₁ V hV₁open hV hVV₁ k ℓ p hp hkℓ
  refine ⟨C, hC, fun F hF hFc x hx => ?_⟩
  obtain ⟨G, hG⟩ := hF
  have hN : chartSobolevNorm U k p F = (chartJetNormPow U k p G ^ (1 / p.toReal)).toReal := by
    unfold chartSobolevNorm chartSobolevENorm
    rw [weakJetNormAgreement_ae U hU k p F G hG]
  have hfin : chartJetNormPow U k p G ^ (1 / p.toReal) ≠ ⊤ := by
    refine ENNReal.rpow_ne_top_of_nonneg (by positivity) ?_
    unfold chartJetNormPow
    refine (ENNReal.sum_lt_top.mpr fun ab hab => ?_).ne
    rw [lintegral_nnnorm_rpow_eq _ hp]
    exact ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg (hG ab hab).2.eLpNorm_ne_top
  have hFli : LocallyIntegrableOn F U volume :=
    hFc.continuousOn.locallyIntegrableOn hU.measurableSet
  have hGli : ∀ ab ∈ chartMultiIndices k, LocallyIntegrableOn (G ab) U volume := fun ab hab =>
    locallyIntegrableOn_of_locallyIntegrable_restrict ((hG ab hab).2.locallyIntegrable hp1)
  have hxU : x ∈ U := hVU.2 hx
  have main : ∀ j : ℕ, j ≤ ℓ →
      ‖iteratedFDeriv ℝ j F x‖ ≤ C * chartSobolevNorm U k p F := by
    intro j hj
    have hM : 0 ≤ C * chartSobolevNorm U k p F := mul_nonneg hC.le ENNReal.toReal_nonneg
    refine ContinuousMultilinearMap.opNorm_le_bound hM fun m => ?_
    obtain ⟨ε₁, hε₁, hjet⟩ := mollify_chartWeakJet U hU k p hp F G hG V₁ hV₁open hV₁U
    obtain ⟨_, _, _, hconv⟩ := mollify_chartWordDeriv U hU ℓ F hFc V hV hVU
    have hlen : (List.ofFn m).length ≤ ℓ := by simpa using hj
    have htend : Tendsto (fun ε => chartWordDeriv (List.ofFn m) (mollify U ε F) x) (𝓝[>] 0)
        (𝓝 (chartWordDeriv (List.ofFn m) F x)) := by
      refine Metric.tendsto_nhds.2 fun η hη => ?_
      filter_upwards [hconv (List.ofFn m) hlen η hη] with ε hε
      rw [Real.dist_eq]
      exact hε x hx
    rw [← wordDeriv_ofFn_contDiffOn hU hFc j hj m x hxU]
    refine le_of_tendsto htend.norm ?_
    have hIoo : Ioo (0 : ℝ) ε₁ ∈ 𝓝[>] (0 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hε₁)]
        with ε h0 h1
      exact ⟨h0, h1⟩
    filter_upwards [hIoo] with ε hε
    have hε0 : 0 < ε := hε.1
    have hsm : ∀ n : ℕ, ContDiff ℝ n (mollify U ε F) := mollify_contDiff U hU ε hε0 F hFli
    have hae : ∀ ab ∈ chartMultiIndices k,
        chartWordDeriv (chartDirectionWord ab) (mollify U ε F)
          =ᵐ[volume.restrict V₁] mollify U ε (G ab) := by
      intro ab hab
      exact (ae_restrict_iff' hV₁open.measurableSet).2
        (ae_of_all _ fun y hy => hjet ε hε ab hab y hy)
    have hLp : ∀ ab ∈ chartMultiIndices k,
        eLpNorm (chartWordDeriv (chartDirectionWord ab) (mollify U ε F)) p (volume.restrict V₁) ≤
          eLpNorm (G ab) p (volume.restrict U) := by
      intro ab hab
      rw [eLpNorm_congr_ae (hae ab hab)]
      exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
        (mollify_eLpNorm_le U hU ε hε0 p hp1 _ (hG ab hab).2)
    have hmem : ∀ ab ∈ chartMultiIndices k,
        Memℒp (chartWordDeriv (chartDirectionWord ab) (mollify U ε F)) p
          (volume.restrict V₁) := by
      intro ab hab
      refine ⟨?_, (hLp ab hab).trans_lt (hG ab hab).2.eLpNorm_lt_top⟩
      exact ((mollify_contDiff U hU ε hε0 (G ab) (hGli ab hab)
        0).continuous.aestronglyMeasurable).congr (hae ab hab).symm
    have hmono : (chartJetNormPow V₁ k p (fun ab =>
          chartWordDeriv (chartDirectionWord ab) (mollify U ε F)) ^ (1 / p.toReal)).toReal
        ≤ chartSobolevNorm U k p F := by
      rw [hN]
      refine ENNReal.toReal_mono hfin (ENNReal.rpow_le_rpow ?_ (by positivity))
      refine Finset.sum_le_sum fun ab hab => ?_
      rw [lintegral_nnnorm_rpow_eq _ hp, lintegral_nnnorm_rpow_eq _ hp]
      exact ENNReal.rpow_le_rpow (hLp ab hab) ENNReal.toReal_nonneg
    have hb := hest (mollify U ε F) (fun n => (hsm n).contDiffOn) hmem x hx j hj
    rw [chartWordDeriv_ofFn _ hsm]
    refine (ContinuousMultilinearMap.le_opNorm _ m).trans ?_
    exact mul_le_mul_of_nonneg_right (hb.trans (mul_le_mul_of_nonneg_left hmono hC.le))
      (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  refine ⟨?_, main⟩
  have h0 := main 0 (Nat.zero_le _)
  rwa [norm_iteratedFDeriv_zero] at h0

end ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.InteriorEstimate
end
