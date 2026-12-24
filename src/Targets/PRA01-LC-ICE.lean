import ImplicitAtlas.Impl.Full.EL.SobolevChartEmbedding.InteriorEstimate

open MeasureTheory
open scoped ENNReal Topology
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.InteriorEstimate

theorem verify_PRA01_LC_ICE (U : Set PlaneCoord) (hU : IsOpen U) (k ℓ : ℕ) (p : ℝ≥0∞)
    (hp : IsSobolevExponent p) (hkℓ : ChartSobolevPointwiseCondition k ℓ p) :
    InteriorChartEstimate U k ℓ p :=
  interiorChartEstimate U hU k ℓ p hp hkℓ
