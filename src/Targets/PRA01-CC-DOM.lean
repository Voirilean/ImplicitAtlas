import ImplicitAtlas.Specs.Full.EL.SobolevLegality
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.ChartChange
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.Domain

open MeasureTheory
open scoped ENNReal
open ImplicitAtlas.Full.EL

theorem verify_PRA01_CC_DOM :
    ∀ U V : Set PlaneCoord, IsOpen V →
      ∀ Φ : PlaneCoord → PlaneCoord, ContinuousOn Φ U → Set.MapsTo Φ U V →
      ∀ W : Set PlaneCoord, IsChartRelCompact W U →
      ∃ V' : Set PlaneCoord, IsOpen V' ∧ IsChartRelCompact V' V ∧
        Set.MapsTo Φ (closure W) V' :=
  ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.pullbackDomain
