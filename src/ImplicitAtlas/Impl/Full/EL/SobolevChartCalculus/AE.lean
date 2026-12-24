import ImplicitAtlas.Specs.Full.EL.SobolevLegality
import ImplicitAtlas.Impl.Full.EL.SobolevChartBanach.JetNorm

/-! Pardon, arXiv:1309.2370, Appendix B.4 (with Remark C.4.2 and B.1.6): the chart Sobolev space
and its norm depend on a function only through its almost-everywhere class, and the norm of a
member of `W^{k,p}` is finite. -/

noncomputable section

namespace ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus

open MeasureTheory
open scoped ENNReal

/-- Almost-everywhere invariance of chart Sobolev membership and norm, and finiteness of the
norm. -/
theorem aeInvariant : ∀ U : Set PlaneCoord, IsOpen U → ∀ k : ℕ, ∀ p : ℝ≥0∞,
    IsSobolevExponent p → ∀ f g : PlaneCoord → ℝ, f =ᵐ[volume.restrict U] g →
      IsChartSobolev U k p f →
        IsChartSobolev U k p g ∧ chartSobolevENorm U k p f ≠ ⊤ ∧
        chartSobolevNorm U k p f = chartSobolevNorm U k p g := by
  intro U hU k p hp f g h ⟨G, hG⟩
  refine ⟨⟨G, (hasChartWeakJet_congr h G).mp hG⟩, ?_, chartSobolevNorm_congr_ae h⟩
  unfold chartSobolevENorm
  rw [weakJetNormAgreement_ae U hU k p f G hG]
  refine ENNReal.rpow_ne_top_of_nonneg (by positivity) ?_
  unfold chartJetNormPow
  refine (ENNReal.sum_lt_top.mpr fun ab hab => ?_).ne
  rw [SobolevChartBanach.lintegral_nnnorm_rpow_eq _ hp]
  exact (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg (hG ab hab).2.eLpNorm_ne_top).lt_top

end ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
