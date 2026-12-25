import ImplicitAtlas.Specs.Full.EL.WeakDerivatives

/-!
Monotonicity in the order of the chart Sobolev spaces `W^{k,p}` of Pardon B.1.

Every jet of order `k` is a jet of order `m ≤ k`, and the jet norm of order `m` is a partial sum
of the jet norm of order `k`.  Both facts hold for every domain, so the infimum defining the
chart norm is monotone without any uniqueness statement for weak derivatives.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich

open MeasureTheory
open scoped ENNReal
open ImplicitAtlas.Full.EL

theorem chartMultiIndices_subset_of_le {m k : ℕ} (hmk : m ≤ k) :
    chartMultiIndices m ⊆ chartMultiIndices k := by
  intro ab hab
  simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab ⊢
  omega

theorem hasChartWeakJet_mono_order {U : Set PlaneCoord} {m k : ℕ} {p : ℝ≥0∞} (hmk : m ≤ k)
    {f : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ} (h : HasChartWeakJet U k p f G) :
    HasChartWeakJet U m p f G :=
  fun ab hab => h ab (chartMultiIndices_subset_of_le hmk hab)

theorem isChartSobolev_mono_order {U : Set PlaneCoord} {m k : ℕ} {p : ℝ≥0∞} (hmk : m ≤ k)
    {f : PlaneCoord → ℝ} (hf : IsChartSobolev U k p f) : IsChartSobolev U m p f :=
  let ⟨G, hG⟩ := hf
  ⟨G, hasChartWeakJet_mono_order hmk hG⟩

theorem chartSobolevNormPow_mono_order {U : Set PlaneCoord} {m k : ℕ} {p : ℝ≥0∞} (hmk : m ≤ k)
    {f : PlaneCoord → ℝ} : chartSobolevNormPow U m p f ≤ chartSobolevNormPow U k p f := by
  unfold chartSobolevNormPow
  refine le_iInf₂ fun G hG => ?_
  refine (iInf₂_le G (hasChartWeakJet_mono_order hmk hG)).trans ?_
  exact Finset.sum_le_sum_of_subset (chartMultiIndices_subset_of_le hmk)

theorem chartSobolevNormPow_ne_top_of_isChartSobolev {U : Set PlaneCoord} {k : ℕ} {p : ℝ≥0∞}
    (hp : IsSobolevExponent p) {f : PlaneCoord → ℝ} (hf : IsChartSobolev U k p f) :
    chartSobolevNormPow U k p f ≠ ⊤ := by
  obtain ⟨G, hG⟩ := hf
  refine ne_top_of_le_ne_top ?_ (iInf₂_le G hG)
  refine (ENNReal.sum_lt_top.2 fun ab hab => ?_).ne
  exact (eLpNorm_lt_top_iff_lintegral_rpow_nnnorm_lt_top (zero_lt_one.trans hp.1).ne' hp.2.ne).1
    (hG ab hab).2.2

theorem chartSobolevNorm_mono_order {U : Set PlaneCoord} (_hU : IsOpen U) {m k : ℕ}
    (hmk : m ≤ k) {p : ℝ≥0∞} (hp : IsSobolevExponent p) {f : PlaneCoord → ℝ}
    (hf : IsChartSobolev U k p f) :
    IsChartSobolev U m p f ∧ chartSobolevNorm U m p f ≤ chartSobolevNorm U k p f := by
  refine ⟨isChartSobolev_mono_order hmk hf, ?_⟩
  unfold chartSobolevNorm chartSobolevENorm
  refine ENNReal.toReal_mono ?_
    (ENNReal.rpow_le_rpow (chartSobolevNormPow_mono_order hmk) (by positivity))
  exact ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (chartSobolevNormPow_ne_top_of_isChartSobolev hp hf)

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich

end
