import ImplicitAtlas.Specs.Full.EL.NormalizedSobolev
import ImplicitAtlas.Specs.Full.EL.SectionBanach
import ImplicitAtlas.Specs.Full.EL.SectionAtlasComparison
import ImplicitAtlas.Specs.Full.EL.SectionPointValues
import ImplicitAtlas.Specs.Full.EL.SectionExpTransport
import ImplicitAtlas.Specs.Full.EL.SectionMovingIntersection
import ImplicitAtlas.Specs.Full.EL.SobolevLegality
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.ChartChange
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.Basic

open MeasureTheory
open scoped ENNReal
open ImplicitAtlas.Full.EL


/-- Calculus of `W^{k,p}` functions on plane domains (Pardon §B.4 p. 142, Remark C.4.2):
a.e. invariance, smooth change of variables by a diffeomorphism onto an open image,
Leibniz rule, locality under finite open covers. -/
theorem verify_PRA01_CC :
    (∀ U : Set PlaneCoord, IsOpen U → ∀ k : ℕ, ∀ p : ℝ≥0∞, IsSobolevExponent p →
      ∀ f g : PlaneCoord → ℝ, f =ᵐ[volume.restrict U] g → IsChartSobolev U k p f →
        IsChartSobolev U k p g ∧ chartSobolevENorm U k p f ≠ ⊤ ∧
        chartSobolevNorm U k p f = chartSobolevNorm U k p g) ∧
    (∀ (ι : Type) [Fintype ι] (U V : Set PlaneCoord), IsOpen U → IsOpen V →
      ∀ Φ : PlaneCoord → PlaneCoord, (∀ r : ℕ, ContDiffOn ℝ r Φ U) → Set.MapsTo Φ U V →
      ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.HasSmoothChartInverse U Φ →
      ∀ k : ℕ, ∀ p : ℝ≥0∞, IsSobolevExponent p →
      ∀ W : Set PlaneCoord, IsOpen W → IsChartRelCompact W U →
      ∃ C : ℝ, 0 < C ∧ ∃ V' : Set PlaneCoord, IsOpen V' ∧ IsChartRelCompact V' V ∧
        Set.MapsTo Φ (closure W) V' ∧
        ∀ f : PlaneCoord → ι → ℝ, IsChartSobolevVec V' k p f →
          IsChartSobolevVec W k p (fun x => f (Φ x)) ∧
          chartSobolevNormVec W k p (fun x => f (Φ x)) ≤ C * chartSobolevNormVec V' k p f) ∧
    (∀ (ι : Type) [Fintype ι] (U : Set PlaneCoord), IsOpen U →
      ∀ M : PlaneCoord → Matrix ι ι ℝ, (∀ r : ℕ, ContDiffOn ℝ r (fun x i j => M x i j) U) →
      ∀ k : ℕ, ∀ p : ℝ≥0∞, IsSobolevExponent p →
      ∀ W : Set PlaneCoord, IsOpen W → IsChartRelCompact W U →
      ∃ C : ℝ, 0 < C ∧ ∀ f : PlaneCoord → ι → ℝ, IsChartSobolevVec W k p f →
        IsChartSobolevVec W k p (fun x => (M x).mulVec (f x)) ∧
        chartSobolevNormVec W k p (fun x => (M x).mulVec (f x)) ≤
          C * chartSobolevNormVec W k p f) ∧
    (∀ (ι : Type) [Fintype ι] (U : Set PlaneCoord), IsOpen U →
      ∀ W : ι → Set PlaneCoord, (∀ i, IsOpen (W i)) → U ⊆ ⋃ i, W i →
      ∀ k : ℕ, ∀ p : ℝ≥0∞, IsSobolevExponent p →
      ∀ g : ι → PlaneCoord → ℝ, (∀ i, IsChartSobolev (W i) k p (g i)) →
      ∀ f : PlaneCoord → ℝ, (∀ i, f =ᵐ[volume.restrict (W i)] g i) →
        IsChartSobolev U k p f ∧ ∃ C : ι → ℝ, (∀ i, 0 < C i) ∧
          chartSobolevNorm U k p f ≤ ∑ i, C i * chartSobolevNorm (W i) k p (g i)) :=
  ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.chartCalculus
