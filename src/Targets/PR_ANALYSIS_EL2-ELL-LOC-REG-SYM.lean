import ImplicitAtlas.Specs.Full.EL.EllipticLocal
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Symbol.Basic

open MeasureTheory
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Symbol

/-- **PR_ANALYSIS_EL2-ELL-LOC-REG-SYM** · Pardon B.5.2 (B.5.8): uniform symbol bound. -/
theorem verify_PR_ANALYSIS_EL2_ELL_LOC_REG_SYM {ι : Type} [Fintype ι] (D : ChartFirstOrder ι)
    {U : Set PlaneCoord} (hU : IsOpen U) (hD : D.SmoothEllipticOn U) {K : Set PlaneCoord}
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, ∀ ξ : PlaneCoord, ∀ w : ι → ℝ,
      c * ‖ξ‖ ^ 2 * ∑ i, w i ^ 2 ≤ ∑ i, ((D.symbol x ξ).mulVec w i) ^ 2 :=
  symbolUniformLowerBound D hU hD hK hKU
