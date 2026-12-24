import Mathlib
import ImplicitAtlas.Impl.Full.EL.SobolevChartEmbedding.Mollifier

/-!
# Friedrichs mollification of a local Sobolev function

First step of the proof of `W^{k,p} ↪ C^ℓ` in Pardon, arXiv:1309.2370v6, (B.1.7): for
`f ∈ W^{k,p}(U)` with weak jet `G` and an open `W` relatively compact in `U`, the
mollifications `f_ε` of all small radii are smooth, their word derivatives on `W` are the
mollifications of the weak derivatives, and the `L^p` norms and jet norm on `W` are bounded
by those of `G` on `U`.
-/

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Mollified

open MeasureTheory Filter Metric Set
open scoped ENNReal NNReal Topology
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel (chartWordDeriv)
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.Mollifier

/-- The mollifications `mollify U ε f` with small `ε` are smooth, their word derivatives on `W`
are the mollifications of the weak derivatives `G`, and both the separate `L^p` norms and the
jet norm on `W` are bounded by those of `G` on `U`.

Reconstructed definition: the original stub of split 67b69ff8 is unreadable (404, check job
5e40f4d0), so this is written from the card description and the use made of it by
`PR_ANALYSIS_EL2-LC-AE`. Reviewers should check it against the intended statement. -/
def MollifiedApproximants (U W : Set PlaneCoord) (k : ℕ) (p : ℝ≥0∞) (f : PlaneCoord → ℝ)
    (G : ℕ × ℕ → PlaneCoord → ℝ) : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Set.Ioo 0 ε₀,
    (∀ m : ℕ, ContDiff ℝ m (mollify U ε f)) ∧
    (∀ ab ∈ chartMultiIndices k, ∀ x ∈ W,
      chartWordDeriv (chartDirectionWord ab) (mollify U ε f) x = mollify U ε (G ab) x) ∧
    (∀ ab ∈ chartMultiIndices k,
      eLpNorm (chartWordDeriv (chartDirectionWord ab) (mollify U ε f)) p (volume.restrict W) ≤
        eLpNorm (G ab) p (volume.restrict U)) ∧
    chartJetNormPow W k p (fun ab => chartWordDeriv (chartDirectionWord ab) (mollify U ε f)) ≤
      chartJetNormPow U k p G

/-- Pardon (B.1.7), step 1: the mollifications of a function with a weak jet in `L^p(U)` are
smooth approximants with controlled derivatives on every relatively compact open set. -/
theorem mollifiedApproximants (U W : Set PlaneCoord) (hU : IsOpen U) (hW : IsOpen W)
    (hWU : IsChartRelCompact W U) (k : ℕ) (p : ℝ≥0∞) (hp : IsSobolevExponent p)
    (f : PlaneCoord → ℝ) (G : ℕ × ℕ → PlaneCoord → ℝ) (hG : HasChartWeakJet U k p f G) :
    MollifiedApproximants U W k p f G := by
  have h00 : ((0, 0) : ℕ × ℕ) ∈ chartMultiIndices k := by simp [chartMultiIndices]
  have hfG : f =ᵐ[volume.restrict U] G (0, 0) := (hG _ h00).1
  have hloc : LocallyIntegrableOn (G (0, 0)) U volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict ((hG _ h00).2.locallyIntegrable hp.1.le)
  obtain ⟨ε₀, hε₀, hword⟩ := mollify_chartWeakJet U hU k p hp f G hG W hW hWU
  refine ⟨ε₀, hε₀, fun ε hε => ?_⟩
  have hf : mollify U ε f = mollify U ε (G (0, 0)) := by
    funext x
    refine integral_congr_ae ?_
    filter_upwards [ae_mono (Measure.restrict_mono (goodSet_subset (U := U) hε.1) le_rfl) hfG]
      with y hy
    rw [hy]
  have hLp : ∀ ab ∈ chartMultiIndices k,
      eLpNorm (chartWordDeriv (chartDirectionWord ab) (mollify U ε f)) p (volume.restrict W) ≤
        eLpNorm (G ab) p (volume.restrict U) := by
    intro ab hab
    have hcongr : chartWordDeriv (chartDirectionWord ab) (mollify U ε f) =ᵐ[volume.restrict W]
        mollify U ε (G ab) :=
      ae_restrict_of_forall_mem hW.measurableSet fun x hx => hword ε hε ab hab x hx
    rw [eLpNorm_congr_ae hcongr]
    exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      (mollify_eLpNorm_le U hU ε hε.1 p hp.1.le (G ab) (hG ab hab).2)
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp.1).ne'
  have hpt : p ≠ ∞ := hp.2.ne
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  have key : ∀ (μ : Measure PlaneCoord) (g : PlaneCoord → ℝ),
      ∫⁻ x, (‖g x‖₊ : ℝ≥0∞) ^ p.toReal ∂μ = eLpNorm g p μ ^ p.toReal := by
    intro μ g
    rw [eLpNorm_eq_lintegral_rpow_enorm hp0 hpt, ← ENNReal.rpow_mul, one_div,
      inv_mul_cancel₀ hpr.ne', ENNReal.rpow_one]
    rfl
  refine ⟨fun m => ?_, hword ε hε, hLp, ?_⟩
  · rw [hf]
    exact mollify_contDiff U hU ε hε.1 _ hloc m
  · unfold chartJetNormPow
    refine Finset.sum_le_sum fun ab hab => ?_
    rw [key, key]
    exact ENNReal.rpow_le_rpow (hLp ab hab) hpr.le

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Mollified
