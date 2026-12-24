import ImplicitAtlas.Specs.Full.EL.SobolevLegality
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.ChartChange
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.WeakPullback.Basic

open MeasureTheory
open scoped ENNReal
open ImplicitAtlas.Full.EL

theorem verify_PRA01_CC_WPULL :
    ∀ U V : Set PlaneCoord, IsOpen U → IsOpen V →
      ∀ Φ : PlaneCoord → PlaneCoord, (∀ r : ℕ, ContDiffOn ℝ r Φ U) → Set.MapsTo Φ U V →
      ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.HasSmoothChartInverse U Φ →
      ∀ W : Set PlaneCoord, IsOpen W → IsChartRelCompact W U →
      ∀ V' : Set PlaneCoord, IsOpen V' → IsChartRelCompact V' V →
      Set.MapsTo Φ (closure W) V' →
      ∀ p : ℝ≥0∞, IsSobolevExponent p →
      ∀ (f : PlaneCoord → ℝ) (g : Fin 2 → PlaneCoord → ℝ),
        Memℒp f p (volume.restrict V') →
        (∀ i, chartWeakDeriv V' (planeDir i) f (g i) ∧
          Memℒp (g i) p (volume.restrict V')) →
        ∀ v : PlaneCoord,
          chartWeakDeriv W v (fun x => f (Φ x))
            (fun x => ∑ i : Fin 2, ((fderiv ℝ Φ x) v) i * g i (Φ x)) :=
  ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.weakPullback
