import ImplicitAtlas.Specs.Full.EL.SobolevLegality
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.ChartChange
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.WeakMultiplier.Basic

open MeasureTheory
open scoped ENNReal
open ImplicitAtlas.Full.EL

theorem verify_PRA01_CC_WMUL :
    ∀ U : Set PlaneCoord, IsOpen U → ∀ v : PlaneCoord,
      ∀ a f g : PlaneCoord → ℝ,
      (∀ r : ℕ, ContDiffOn ℝ r a U) → chartWeakDeriv U v f g →
      chartWeakDeriv U v (fun x => a x * f x)
        (fun x => a x * g x + f x * (fderiv ℝ a x) v) :=
  ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.weakMultiplier
