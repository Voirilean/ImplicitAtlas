import ImplicitAtlas.Specs.Full.EL.SobolevLegality
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.ChartChange
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.PullbackMeasure.Basic

open MeasureTheory
open scoped ENNReal
open ImplicitAtlas.Full.EL

theorem verify_PRA01_CC_LP :
    ∀ U V : Set PlaneCoord, IsOpen U → IsOpen V →
      ∀ Φ : PlaneCoord → PlaneCoord, (∀ r : ℕ, ContDiffOn ℝ r Φ U) → Set.MapsTo Φ U V →
      ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.HasSmoothChartInverse U Φ →
      ∀ W : Set PlaneCoord, IsOpen W → IsChartRelCompact W U →
      ∀ V' : Set PlaneCoord, IsOpen V' → IsChartRelCompact V' V →
      Set.MapsTo Φ (closure W) V' →
      ∀ p : ℝ≥0∞, IsSobolevExponent p →
      ∃ C : ℝ, 0 < C ∧ ∀ f : PlaneCoord → ℝ, Memℒp f p (volume.restrict V') →
        Memℒp (fun x => f (Φ x)) p (volume.restrict W) ∧
        eLpNorm (fun x => f (Φ x)) p (volume.restrict W) ≤
          ENNReal.ofReal C * eLpNorm f p (volume.restrict V') :=
  ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.pullbackLpBound
