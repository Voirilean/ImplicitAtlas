import Mathlib
import ImplicitAtlas.Specs.Full.EL.NormalizedSobolev
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Leibniz.Smooth
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
open ImplicitAtlas.Full.EL
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Leibniz
theorem verify_LBZ_SMOOTH (m : ℕ) (g : Fin m → PlaneCoord → ℝ)
    (hg : ∀ i (n : ℕ), ContDiff ℝ n (g i)) (α : ℕ × ℕ) :
    ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel.chartWordDeriv (chartDirectionWord α) (fun y => ∏ i, g i y) =
      multiLeibnizJet m (fun i β => ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.RieszKernel.chartWordDeriv (chartDirectionWord β) (g i)) α :=
  smoothLeibniz m g hg α

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Leibniz
