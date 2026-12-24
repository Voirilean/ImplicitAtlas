import ImplicitAtlas.Specs.Full.EL.SobolevLegality
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.ChartChange
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.Pullback.Basic

open MeasureTheory
open scoped ENNReal
open ImplicitAtlas.Full.EL

theorem verify_PRA01_CC_PULL :
    ∀ (ι : Type) [Fintype ι] (U V : Set PlaneCoord), IsOpen U → IsOpen V →
      ∀ Φ : PlaneCoord → PlaneCoord, (∀ r : ℕ, ContDiffOn ℝ r Φ U) → Set.MapsTo Φ U V →
      ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.HasSmoothChartInverse U Φ →
      ∀ k : ℕ, ∀ p : ℝ≥0∞, IsSobolevExponent p →
      ∀ W : Set PlaneCoord, IsOpen W → IsChartRelCompact W U →
      ∃ C : ℝ, 0 < C ∧ ∃ V' : Set PlaneCoord, IsOpen V' ∧ IsChartRelCompact V' V ∧
        Set.MapsTo Φ (closure W) V' ∧
        ∀ f : PlaneCoord → ι → ℝ, IsChartSobolevVec V' k p f →
          IsChartSobolevVec W k p (fun x => f (Φ x)) ∧
          chartSobolevNormVec W k p (fun x => f (Φ x)) ≤ C * chartSobolevNormVec V' k p f :=
  ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.pullback
