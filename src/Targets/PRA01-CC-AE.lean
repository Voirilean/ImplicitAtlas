import ImplicitAtlas.Specs.Full.EL.SobolevLegality
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.ChartChange
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.AE

open MeasureTheory
open scoped ENNReal
open ImplicitAtlas.Full.EL

theorem verify_PRA01_CC_AE :
    ∀ U : Set PlaneCoord, IsOpen U → ∀ k : ℕ, ∀ p : ℝ≥0∞, IsSobolevExponent p →
      ∀ f g : PlaneCoord → ℝ, f =ᵐ[volume.restrict U] g → IsChartSobolev U k p f →
        IsChartSobolev U k p g ∧ chartSobolevENorm U k p f ≠ ⊤ ∧
        chartSobolevNorm U k p f = chartSobolevNorm U k p g :=
  ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.aeInvariant
