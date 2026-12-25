import Mathlib
import ImplicitAtlas.Specs.Full.EL.NormalizedSobolev
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Leibniz.Weak
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
open ImplicitAtlas.Full.EL
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Leibniz
theorem verify_LBZ_WEAK (U V : Set PlaneCoord) (hU : IsOpen U) (hV : IsOpen V) (hVU : IsChartRelCompact V U)
    (m : ℕ) (hm : 0 < m) (p : ℝ≥0∞) (hp : IsSobolevExponent p)
    (s : Fin m → ℕ) (g : Fin m → PlaneCoord → ℝ) (G : Fin m → (ℕ × ℕ → PlaneCoord → ℝ))
    (hG : ∀ i : Fin m, HasChartWeakJet U (s i) p (g i) (G i)) (α : ℕ × ℕ)
    (hα : ∀ i : Fin m, α.1 + α.2 ≤ s i)
    (q : (Fin m → ℕ × ℕ) → Fin m → ℝ≥0∞) (hq : AllocatedHolder V m p G α q) : chartWeakDerivMulti V α (fun y => ∏ i, g i y) (multiLeibnizJet m G α) :=
  allocatedWeakDerivative U V hU hV hVU m hm p hp s g G hG α hα q hq

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Leibniz
