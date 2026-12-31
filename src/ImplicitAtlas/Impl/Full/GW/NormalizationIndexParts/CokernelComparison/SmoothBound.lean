import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up.SmoothSobolev

/-!
# Sobolev norm bounds for compactly supported smooth plane functions

Connects `iterDirDeriv` on `PlaneCoord` to `iteratedFDeriv`, proving that compactly supported
`ContDiff ℝ m` functions lie in `W^{m,2}(V)` with an explicit `C^m`-seminorm bound.
-/

noncomputable section

open MeasureTheory Filter Metric Set
open scoped Topology ContDiff BigOperators ENNReal
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up

namespace ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison

private lemma norm_planeDir (d : Fin 2) : ‖planeDir d‖ = 1 := by
  simp [planeDir]

lemma iterDirDeriv_eq_iteratedFDeriv {f : PlaneCoord → ℝ} {m : ℕ} (hf : ContDiff ℝ m f) :
    ∀ (w : List PlaneCoord), w.length ≤ m → ∀ x : PlaneCoord,
      iterDirDeriv w f x = iteratedFDeriv ℝ w.length f x (fun i => w.get i)
  | [], _, x => by simp [iterDirDeriv, iteratedFDeriv_zero_apply]
  | v :: w, hw, x => by
    have hw' : w.length ≤ m := le_trans (Nat.le_succ _) hw
    have ih : iterDirDeriv w f = fun y => iteratedFDeriv ℝ w.length f y (fun i => w.get i) :=
      funext (iterDirDeriv_eq_iteratedFDeriv hf w hw')
    have hlt : (w.length : WithTop ℕ∞) < m := by
      simp only [List.length_cons] at hw
      exact_mod_cast Nat.lt_of_succ_le hw
    have hdiff : Differentiable ℝ (iteratedFDeriv ℝ w.length f) :=
      hf.differentiable_iteratedFDeriv hlt
    let L : ContinuousMultilinearMap ℝ (fun _ : Fin w.length => PlaneCoord) ℝ →L[ℝ] ℝ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin w.length => PlaneCoord) ℝ (fun i => w.get i)
    have hfd : HasFDerivAt (fun y => iteratedFDeriv ℝ w.length f y (fun i => w.get i))
        (L.comp (fderiv ℝ (iteratedFDeriv ℝ w.length f) x)) x :=
      L.hasFDerivAt.comp x (hdiff x).hasFDerivAt
    change fderiv ℝ (iterDirDeriv w f) x v = _
    rw [ih, hfd.fderiv]
    simp only [ContinuousLinearMap.comp_apply, L, ContinuousMultilinearMap.apply_apply,
      List.length_cons]
    rw [iteratedFDeriv_succ_apply_left]
    rfl

lemma iterDirDeriv_eventuallyEq_zero {f : PlaneCoord → ℝ} {x : PlaneCoord}
    (hf : f =ᶠ[𝓝 x] 0) : ∀ w : List PlaneCoord, iterDirDeriv w f =ᶠ[𝓝 x] 0
  | [] => hf
  | v :: w => by
    have ih := (iterDirDeriv_eventuallyEq_zero hf w).eventually_nhds
    filter_upwards [ih] with y hy
    have hy' : iterDirDeriv w f =ᶠ[𝓝 y] fun _ => (0 : ℝ) := hy
    change fderiv ℝ (iterDirDeriv w f) y v = 0
    rw [hy'.fderiv_eq, fderiv_const_apply]
    rfl

private lemma iteratedFDeriv_eventuallyEq_zero {f : PlaneCoord → ℝ} {x : PlaneCoord}
    (hf : f =ᶠ[𝓝 x] 0) : ∀ n : ℕ, iteratedFDeriv ℝ n f =ᶠ[𝓝 x] 0
  | 0 => by
    filter_upwards [hf] with y hy
    ext v; simp [iteratedFDeriv_zero_apply, hy]
  | n + 1 => by
    have ih := (iteratedFDeriv_eventuallyEq_zero hf n).eventually_nhds
    filter_upwards [ih] with y hy
    have hy' : iteratedFDeriv ℝ n f =ᶠ[𝓝 y] fun _ => 0 := hy
    ext v
    rw [iteratedFDeriv_succ_apply_left, hy'.fderiv_eq, fderiv_const_apply]
    rfl

lemma norm_iterDirDeriv_chartDirectionWord_le {f : PlaneCoord → ℝ} {m : ℕ}
    (hf : ContDiff ℝ m f) {ab : ℕ × ℕ} (hab : ab ∈ chartMultiIndices m) (x : PlaneCoord) :
    ‖iterDirDeriv (chartDirectionWord ab) f x‖ ≤ ‖iteratedFDeriv ℝ (ab.1 + ab.2) f x‖ := by
  have hlen : (chartDirectionWord ab).length = ab.1 + ab.2 := by
    simp [chartDirectionWord]
  have hle : (chartDirectionWord ab).length ≤ m := by
    rw [hlen]; exact (Finset.mem_filter.mp hab).2
  rw [iterDirDeriv_eq_iteratedFDeriv hf _ hle x]
  have hbound := (iteratedFDeriv ℝ (chartDirectionWord ab).length f x).le_opNorm
    (fun i => (chartDirectionWord ab).get i)
  have hprod : ∏ i : Fin (chartDirectionWord ab).length,
      ‖(chartDirectionWord ab).get i‖ = 1 := by
    refine Finset.prod_eq_one fun i _ => ?_
    have hmem : (chartDirectionWord ab).get i ∈ chartDirectionWord ab := List.get_mem _ i
    simp only [chartDirectionWord, List.mem_append, List.mem_replicate] at hmem
    change ‖(List.replicate ab.1 (planeDir 0) ++ List.replicate ab.2 (planeDir 1)).get i‖ = 1
    rcases hmem with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> exact norm_planeDir _
  rw [hprod, mul_one] at hbound
  exact hbound.trans_eq (by rw [hlen])

lemma isChartSobolev_and_norm_le_of_contDiff {K V : Set PlaneCoord}
    (hK : IsCompact K) (hV : IsOpen V) (_hKV : K ⊆ V) (m : ℕ)
    {f : PlaneCoord → ℝ} (hf : ContDiff ℝ m f) (hsupp : ∀ z ∉ K, f z = 0) :
    IsChartSobolev V m 2 f ∧
      chartSobolevNorm V m 2 f ≤
        (((chartMultiIndices m).card : ℝ) * (volume K).toReal) ^ (1 / 2 : ℝ) *
          ∑ j ∈ Finset.range (m + 1),
            sSup (Set.range fun x : PlaneCoord => ‖iteratedFDeriv ℝ j f x‖) := by
  let G : ℕ × ℕ → PlaneCoord → ℝ := fun ab => iterDirDeriv (chartDirectionWord ab) f
  let M : ℝ := ∑ j ∈ Finset.range (m + 1),
    sSup (Set.range fun x : PlaneCoord => ‖iteratedFDeriv ℝ j f x‖)
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun j _ =>
    Real.sSup_nonneg fun _ hy => by rcases hy with ⟨x, rfl⟩; exact norm_nonneg _
  have hG0 : ∀ ab, ∀ x ∉ K, G ab x = 0 := fun ab x hx => by
    have h0 : f =ᶠ[𝓝 x] 0 := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
      exact hsupp y hy
    exact (iterDirDeriv_eventuallyEq_zero h0 _).self_of_nhds
  have hG_le : ∀ ab ∈ chartMultiIndices m, ∀ x, ‖G ab x‖ ≤ M := by
    intro ab hab x
    have h1 := norm_iterDirDeriv_chartDirectionWord_le hf hab x
    have hj_mem : ab.1 + ab.2 ∈ Finset.range (m + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hab).2)
    have hbdd : BddAbove (Set.range fun y : PlaneCoord => ‖iteratedFDeriv ℝ (ab.1 + ab.2) f y‖) := by
      have hcont : Continuous (fun y : PlaneCoord => ‖iteratedFDeriv ℝ (ab.1 + ab.2) f y‖) :=
        (hf.continuous_iteratedFDeriv (by exact_mod_cast (Finset.mem_filter.mp hab).2)).norm
      obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
      refine ⟨max C 0, ?_⟩
      rintro _ ⟨y, rfl⟩
      by_cases hy : y ∈ K
      · exact le_trans (by simpa using hC y hy) (le_max_left _ _)
      · have h0 : f =ᶠ[𝓝 y] 0 := by
          filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hy] with z hz
          exact hsupp z hz
        have hzero : iteratedFDeriv ℝ (ab.1 + ab.2) f y = 0 :=
          (iteratedFDeriv_eventuallyEq_zero h0 (ab.1 + ab.2)).self_of_nhds
        simp [hzero]
    have h2 : ‖iteratedFDeriv ℝ (ab.1 + ab.2) f x‖ ≤
        sSup (Set.range fun y : PlaneCoord => ‖iteratedFDeriv ℝ (ab.1 + ab.2) f y‖) :=
      le_csSup hbdd ⟨x, rfl⟩
    exact h1.trans (h2.trans (Finset.single_le_sum
      (f := fun j => sSup (Set.range fun y : PlaneCoord => ‖iteratedFDeriv ℝ j f y‖))
      (fun j _ => Real.sSup_nonneg fun _ hy => by rcases hy with ⟨y, rfl⟩; exact norm_nonneg _)
      hj_mem))
  have hint_ab : ∀ ab ∈ chartMultiIndices m,
      ∫⁻ x in V, (‖G ab x‖₊ : ℝ≥0∞) ^ (2 : ℝ) ≤ ENNReal.ofReal M ^ (2 : ℝ) * volume K := by
    intro ab hab
    have hle : ∫⁻ x in V, (‖G ab x‖₊ : ℝ≥0∞) ^ (2 : ℝ) ≤
        ∫⁻ x in K, ENNReal.ofReal M ^ (2 : ℝ) := by
      calc ∫⁻ x in V, (‖G ab x‖₊ : ℝ≥0∞) ^ (2 : ℝ)
          ≤ ∫⁻ x, (‖G ab x‖₊ : ℝ≥0∞) ^ (2 : ℝ) := setLIntegral_le_lintegral V _
        _ = ∫⁻ x in K, (‖G ab x‖₊ : ℝ≥0∞) ^ (2 : ℝ) := by
            rw [← lintegral_indicator hK.measurableSet]
            refine lintegral_congr fun x => ?_
            by_cases hx : x ∈ K
            · simp [Set.indicator_of_mem hx]
            · simp [Set.indicator_of_not_mem hx, hG0 ab x hx]
        _ ≤ ∫⁻ x in K, ENNReal.ofReal M ^ (2 : ℝ) := by
            refine setLIntegral_mono' hK.measurableSet fun x _ => ?_
            refine ENNReal.rpow_le_rpow ?_ (by norm_num)
            rw [ENNReal.ofReal_eq_coe_nnreal hM_nonneg]
            exact_mod_cast hG_le ab hab x
    simpa [setLIntegral_const] using hle
  have hjet : HasChartWeakJet V m 2 f G := by
    intro ab hab
    have hlen : (chartDirectionWord ab).length ≤ m := by
      simp only [chartDirectionWord, List.length_append, List.length_replicate]
      exact (Finset.mem_filter.mp hab).2
    refine ⟨chartWeakDerivWord_of_contDiffOn hV isOpen_univ (subset_univ V)
      hf.contDiffOn _ hlen, ?_⟩
    have hcont : Continuous (G ab) :=
      continuous_iff_continuousOn_univ.mpr
        (iterDirDeriv_contDiffOn isOpen_univ hf.contDiffOn _ hlen).continuousOn
    refine ⟨hcont.aestronglyMeasurable, ?_⟩
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat]
    refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
    exact ne_of_lt (lt_of_le_of_lt (hint_ab ab hab) (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top) hK.measure_lt_top))
  refine ⟨⟨G, hjet⟩, ?_⟩
  have hpow : chartSobolevNormPow V m 2 f ≤
      ((chartMultiIndices m).card : ℝ≥0∞) * (ENNReal.ofReal M ^ (2 : ℝ) * volume K) := by
    refine le_trans (iInf₂_le G hjet) ?_
    calc ∑ ab ∈ chartMultiIndices m, ∫⁻ x in V, (‖G ab x‖₊ : ℝ≥0∞) ^ (2 : ℝ)
        ≤ ∑ _ab ∈ chartMultiIndices m, (ENNReal.ofReal M ^ (2 : ℝ) * volume K) :=
          Finset.sum_le_sum hint_ab
      _ = ((chartMultiIndices m).card : ℝ≥0∞) * (ENNReal.ofReal M ^ (2 : ℝ) * volume K) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hrhs_ne : ((chartMultiIndices m).card : ℝ≥0∞) * (ENNReal.ofReal M ^ (2 : ℝ) * volume K) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
        hK.measure_lt_top.ne)
  have henorm : chartSobolevENorm V m 2 f ≤
      (((chartMultiIndices m).card : ℝ≥0∞) * (ENNReal.ofReal M ^ (2 : ℝ) * volume K)) ^ (1 / 2 : ℝ) := by
    unfold chartSobolevENorm
    simpa only [ENNReal.toReal_ofNat] using ENNReal.rpow_le_rpow hpow (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hreal : chartSobolevNorm V m 2 f ≤
      ((((chartMultiIndices m).card : ℝ≥0∞) * (ENNReal.ofReal M ^ (2 : ℝ) * volume K)) ^
        (1 / 2 : ℝ)).toReal :=
    ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hrhs_ne) henorm
  refine le_trans hreal (le_of_eq ?_)
  rw [← ENNReal.toReal_rpow, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_nat,
    ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hM_nonneg]
  have h1 : ((chartMultiIndices m).card : ℝ) * (M ^ (2 : ℝ) * (volume K).toReal) =
      (((chartMultiIndices m).card : ℝ) * (volume K).toReal) * M ^ (2 : ℝ) := by ring
  rw [h1, Real.mul_rpow (mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg)
    (Real.rpow_nonneg hM_nonneg _), ← Real.rpow_mul hM_nonneg]
  norm_num
  left; rfl

end ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.CokernelComparison
