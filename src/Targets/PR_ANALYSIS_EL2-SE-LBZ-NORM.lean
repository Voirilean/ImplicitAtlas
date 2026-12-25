import Mathlib
import ImplicitAtlas.Specs.Full.EL.NormalizedSobolev
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Leibniz.Norm
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
open ImplicitAtlas.Full.EL
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Leibniz
theorem verify_LBZ_NORM (V : Set PlaneCoord) (m : ℕ) (p : ℝ≥0∞) (hp : IsSobolevExponent p)
    (G : Fin m → (ℕ × ℕ → PlaneCoord → ℝ)) (α : ℕ × ℕ)
    (q : (Fin m → ℕ × ℕ) → Fin m → ℝ≥0∞) (hq : AllocatedHolder V m p G α q) :
    Memℒp (multiLeibnizJet m G α) p (volume.restrict V) ∧
    ∀ M : Fin m → ℝ≥0∞,
      (∀ ω : Fin m → ℕ × ℕ, (∑ i, (ω i).1) ≤ α.1 → (∑ i, (ω i).2) ≤ α.2 →
        ∀ i : Fin m, eLpNorm (G i (ω i)) (q ω i) (volume.restrict V) ≤ M i) →
      eLpNorm (multiLeibnizJet m G α) p (volume.restrict V) ≤
        ENNReal.ofReal ((m : ℝ) ^ (α.1 + α.2)) * ∏ i, M i :=
  allocatedJetNorm V m p hp G α q hq

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Leibniz
