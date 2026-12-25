import ImplicitAtlas.Specs.Full.EL.EllipticLocal
import ImplicitAtlas.Impl.Full.EL.SobolevChartEmbedding.Mollifier
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Mollified.Basic

open MeasureTheory
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.Mollifier (mollify)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Mollified

/-- **PR_ANALYSIS_EL2-ELL-LOC-REG-MOLLY** · Pardon B.5.2 (B.5.8): uniform gradient bound for the
mollified cut-off of a weak solution. -/
theorem verify_PR_ANALYSIS_EL2_ELL_LOC_REG_MOLLY {ι : Type} [Fintype ι] (D : ChartFirstOrder ι)
    {U : Set PlaneCoord} (hU : IsOpen U) (hD : D.SmoothEllipticOn U) {u η : PlaneCoord → ι → ℝ}
    (heq : D.WeakEquation U u η) (hu : IsChartSobolevLocVec U 0 2 u)
    (hη : IsChartSobolevLocVec U 0 2 η) {χ : PlaneCoord → ℝ} (hχ : IsChartTestFunction U χ) :
    ∃ C : ℝ, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Set.Ioo 0 ε₀,
      ∫ x, ∑ d : Fin 2, ∑ i, |fderiv ℝ (mollify Set.univ ε (fun y => χ y * u y i)) x (planeDir d)| ^ 2 ∂volume ≤ C :=
  mollifiedCutoffBound D hU hD heq hu hη hχ
