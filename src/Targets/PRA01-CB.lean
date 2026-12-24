import ImplicitAtlas.Specs.Full.EL.NormalizedSobolev
import ImplicitAtlas.Specs.Full.EL.SectionBanach
import ImplicitAtlas.Specs.Full.EL.SectionAtlasComparison
import ImplicitAtlas.Specs.Full.EL.SectionPointValues
import ImplicitAtlas.Specs.Full.EL.SectionExpTransport
import ImplicitAtlas.Specs.Full.EL.SectionMovingIntersection
import ImplicitAtlas.Specs.Full.EL.SobolevLegality
import ImplicitAtlas.Impl.Full.EL.SobolevChartBanach.Basic

open MeasureTheory
open scoped ENNReal
open ImplicitAtlas.Full.EL


/-- Pardon (B.1.6): `W^{k,p}(U)` is a Banach space for every open `U ⊆ ℝ²`, every `k : ℕ` and
every `1 < p < ∞` (`ChartClassBanach`: linear norm on actual a.e. classes, complete). -/
theorem verify_PRA01_CB (U : Set PlaneCoord) (hU : IsOpen U) (k : ℕ) (p : ℝ≥0∞)
    (hp : IsSobolevExponent p) : ChartClassBanach U k p :=
  ImplicitAtlas.Full.EL.Impl.SobolevChartBanach.chartClassBanach U hU k p hp
