import Mathlib
import ImplicitAtlas.Specs.Full.EL.NormalizedSobolev
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Leibniz.Convergence
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
open ImplicitAtlas.Full.EL
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Leibniz
theorem verify_LBZ_CONV (V : Set PlaneCoord) (hV : IsOpen V) (m : ℕ) (p : ℝ≥0∞) (hp : IsSobolevExponent p)
    (q : Fin m → ℝ≥0∞) (hq : ∀ i : Fin m, p ≤ q i)
    (hs : ∑ i, 1 / (q i).toReal = 1 / p.toReal)
    (h : Fin m → PlaneCoord → ℝ)
    (hpMem : ∀ i, Memℒp (h i) p (volume.restrict V))
    (hqMem : ∀ i, Memℒp (h i) (q i) (volume.restrict V)) :
    Tendsto (fun ε : ℝ => eLpNorm (fun y => (∏ i, ImplicitAtlas.Full.EL.Impl.SobolevChartEmbedding.Mollifier.mollify V ε (h i) y) - ∏ i, h i y) p
      (volume.restrict V)) (𝓝[>] 0) (𝓝 0) :=
  mollifiedProductTendsto V hV m p hp q hq hs h hpMem hqMem

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Leibniz
