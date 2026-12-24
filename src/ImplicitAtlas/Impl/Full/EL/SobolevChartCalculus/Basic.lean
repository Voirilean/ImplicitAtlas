import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.AE
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.Pullback.Basic
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.MatrixMultiplier.Basic
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.Locality.Basic

/-! Pardon, arXiv:1309.2370v6, Appendix B.4 p. 142 and Remark C.4.2: calculus of chart Sobolev
functions on plane domains, assembled from the four completed constituents: almost-everywhere
invariance, smooth change of variables by a diffeomorphism onto an open image, the Leibniz rule
with smooth matrix coefficients and locality under finite open covers. -/

noncomputable section

namespace ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus

open MeasureTheory
open scoped ENNReal
open ImplicitAtlas.Full.EL

/-- The chart calculus of `W^{k,p}` functions on plane domains. -/
theorem chartCalculus :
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
  ⟨aeInvariant, pullback, matrixMultiplier, finiteCover⟩

end ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
end
