import ImplicitAtlas.Impl.Full.EL.SobolevChartEmbedding.SmoothEstimate

open MeasureTheory
open scoped ENNReal Topology
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel (chartWordDeriv)
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.SmoothEstimate

theorem verify_PRA01_LC_SIE (W V : Set PlaneCoord) (hW : IsOpen W) (hV : IsOpen V)
    (hVW : IsChartRelCompact V W) (k ℓ : ℕ) (p : ℝ≥0∞) (hp : IsSobolevExponent p)
    (hkℓ : ChartSobolevPointwiseCondition k ℓ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : PlaneCoord → ℝ, (∀ m : ℕ, ContDiffOn ℝ m u W) →
      (∀ ab ∈ chartMultiIndices k,
        Memℒp (chartWordDeriv (chartDirectionWord ab) u) p (volume.restrict W)) →
      ∀ x ∈ closure V, ∀ j : ℕ, j ≤ ℓ →
        ‖iteratedFDeriv ℝ j u x‖ ≤
          C * (chartJetNormPow W k p (fun ab => chartWordDeriv (chartDirectionWord ab) u) ^
            (1 / p.toReal)).toReal :=
  smoothInteriorEstimate W V hW hV hVW k ℓ p hp hkℓ
