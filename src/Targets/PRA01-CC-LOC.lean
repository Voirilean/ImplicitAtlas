import ImplicitAtlas.Specs.Full.EL.SobolevLegality
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.ChartChange
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.Locality.Basic

open MeasureTheory
open scoped ENNReal
open ImplicitAtlas.Full.EL

theorem verify_PRA01_CC_LOC :
    ∀ (ι : Type) [Fintype ι] (U : Set PlaneCoord), IsOpen U →
      ∀ W : ι → Set PlaneCoord, (∀ i, IsOpen (W i)) → U ⊆ ⋃ i, W i →
      ∀ k : ℕ, ∀ p : ℝ≥0∞, IsSobolevExponent p →
      ∀ g : ι → PlaneCoord → ℝ, (∀ i, IsChartSobolev (W i) k p (g i)) →
      ∀ f : PlaneCoord → ℝ, (∀ i, f =ᵐ[volume.restrict (W i)] g i) →
        IsChartSobolev U k p f ∧ ∃ C : ι → ℝ, (∀ i, 0 < C i) ∧
          chartSobolevNorm U k p f ≤ ∑ i, C i * chartSobolevNorm (W i) k p (g i) :=
  ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.finiteCover
