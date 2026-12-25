import Mathlib
import ImplicitAtlas.Specs.Full.EL.NormalizedSobolev
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Leibniz.Terms
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
open ImplicitAtlas.Full.EL
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Leibniz
theorem verify_LBZ_TERMS (m : ℕ) (a b : ℕ) :
    (leibnizAllocations m a b).length = m ^ (a+b) ∧
    ∀ ω ∈ leibnizAllocations m a b,
      (∑ i, (ω i).1) = a ∧ (∑ i, (ω i).2) = b :=
  allocationFacts m a b

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.SectionExp.Product.Leibniz
