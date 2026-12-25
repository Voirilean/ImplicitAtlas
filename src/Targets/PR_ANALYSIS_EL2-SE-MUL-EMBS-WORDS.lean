import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Embedding.Subcritical.Words

noncomputable section
open MeasureTheory
open scoped ENNReal
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel (chartWordDeriv)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Embedding.Subcritical
theorem verify_words :
∀ (u : PlaneCoord → ℝ), (∀ m : ℕ, ContDiff ℝ m u) → ∀ a b : ℕ,
  ContDiff ℝ 1 (chartWordDeriv (chartDirectionWord (a,b)) u) ∧
  (fun x => fderiv ℝ (chartWordDeriv (chartDirectionWord (a,b)) u) x (planeDir 0)) =
    chartWordDeriv (chartDirectionWord (a+1,b)) u ∧
  (fun x => fderiv ℝ (chartWordDeriv (chartDirectionWord (a,b)) u) x (planeDir 1)) =
    chartWordDeriv (chartDirectionWord (a,b+1)) u := wordDerivativeStep
