import ImplicitAtlas.Specs.Full.EL.EllipticLocal
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Coefficient.Basic

open MeasureTheory
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Coefficient

/-- **PR_ANALYSIS_EL2-ELL-LOC-REG-CONST** · Pardon B.5.2 (p. 146): constant-coefficient and
frozen-coefficient a priori estimates. -/
theorem verify_PR_ANALYSIS_EL2_ELL_LOC_REG_CONST {ι : Type} [Fintype ι] (A : Fin 2 → Matrix ι ι ℝ)
    (hA : ∀ ξ : PlaneCoord, ξ ≠ 0 → Function.Bijective (∑ d, ξ d • A d).mulVec)
    (D : ChartFirstOrder ι) {U : Set PlaneCoord} (hU : IsOpen U) (hD : D.SmoothEllipticOn U)
    {K : Set PlaneCoord} (hK : IsCompact K) (hKU : K ⊆ U) :
    (∃ C : ℝ, 0 < C ∧ ∀ v : PlaneCoord → ι → ℝ, (∀ m : ℕ, ContDiff ℝ m v) → HasCompactSupport v →
      ∫ x, ∑ d : Fin 2, ∑ i, |fderiv ℝ v x (planeDir d) i| ^ 2 ∂volume ≤
        C * ∫ x, ∑ i, ((∑ d : Fin 2, (A d).mulVec (fderiv ℝ v x (planeDir d))) i) ^ 2 ∂volume) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ v : PlaneCoord → ι → ℝ, (∀ m : ℕ, ContDiff ℝ m v) → tsupport v ⊆ K →
      ∫ x, ∑ d : Fin 2, ∑ i, |fderiv ℝ v x (planeDir d) i| ^ 2 ∂volume ≤
        C * (∫ x, ∑ i, (D.applySmooth v x i) ^ 2 ∂volume +
          ∫ x, ∑ i, v x i ^ 2 ∂volume)) :=
  ⟨constantCoeffEstimate A hA, frozenEstimate D hU hD hK hKU⟩
