import ImplicitAtlas.Specs.Full.EL.EllipticLocal
import ImplicitAtlas.Impl.Full.EL.SobolevChartEmbedding.Mollifier
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Extraction.Basic

open MeasureTheory
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.Mollifier (mollify)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Local.Regularity.Extraction

/-- **PR_ANALYSIS_EL2-ELL-LOC-REG-EXTR** · Pardon B.5.2 (B.5.8): weak derivative from bounded
mollified gradients. -/
theorem verify_PR_ANALYSIS_EL2_ELL_LOC_REG_EXTR {g : PlaneCoord → ℝ} (hg : Memℒp g 2 volume)
    {v : PlaneCoord} (h : ∃ C : ℝ, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Set.Ioo 0 ε₀,
      ∫ x, (fderiv ℝ (mollify Set.univ ε g) x v) ^ 2 ∂volume ≤ C) :
    ∃ h : PlaneCoord → ℝ, chartWeakDeriv Set.univ v g h ∧ Memℒp h 2 (volume.restrict Set.univ) :=
  weakDerivOfBoundedMollified hg h
