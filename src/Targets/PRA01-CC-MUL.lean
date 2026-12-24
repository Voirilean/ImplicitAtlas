import ImplicitAtlas.Specs.Full.EL.SobolevLegality
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.ChartChange
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.MatrixMultiplier.Basic

open MeasureTheory
open scoped ENNReal
open ImplicitAtlas.Full.EL

theorem verify_PRA01_CC_MUL :
    ∀ (ι : Type) [Fintype ι] (U : Set PlaneCoord), IsOpen U →
      ∀ M : PlaneCoord → Matrix ι ι ℝ, (∀ r : ℕ, ContDiffOn ℝ r (fun x i j => M x i j) U) →
      ∀ k : ℕ, ∀ p : ℝ≥0∞, IsSobolevExponent p →
      ∀ W : Set PlaneCoord, IsOpen W → IsChartRelCompact W U →
      ∃ C : ℝ, 0 < C ∧ ∀ f : PlaneCoord → ι → ℝ, IsChartSobolevVec W k p f →
        IsChartSobolevVec W k p (fun x => (M x).mulVec (f x)) ∧
        chartSobolevNormVec W k p (fun x => (M x).mulVec (f x)) ≤
          C * chartSobolevNormVec W k p f :=
  ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.matrixMultiplier
