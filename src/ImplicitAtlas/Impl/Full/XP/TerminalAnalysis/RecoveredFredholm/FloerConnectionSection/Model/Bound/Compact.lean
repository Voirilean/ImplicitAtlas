import Mathlib
import ImplicitAtlas.Specs.Full.EL.FloerSectionModels
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Bound.Compact.Assemble

/-!
# Norm control on an arbitrary compact patch (Pardon C.4.1, Remark C.4.2)

For a periodic section of order `m ≥ 4` with weighted tails, the chart Sobolev norm on any patch
is bounded by the norm along the cylinder, with a constant which does not depend on the section.
The local estimates on the compact part and on the tails and their finite assembly are in the
submodules of `Compact`.
-/

noncomputable section
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL MeasureTheory Filter
open scoped Manifold ContDiff ENNReal Topology

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Bound

/-- The norm of a periodic section on any patch is bounded by its norm along the cylinder. -/
theorem patchBound :
    ∀ (x : FloerOperatorDatum) (c : FloerNormChoice x.raw) (m : ℕ), 4 ≤ m → m ≤ x.raw.k →
    ∀ P : FloerPatch x.raw, ∃ C : ℝ, 0 ≤ C ∧ ∀ f : FloerAlong x.raw, IsPeriodicAE f →
      x.raw.IsLocalSobolev m f →
      (∀ b, IsFloerTail m x.raw.δ c.cut (x.raw.tubeExpr b (c.tube b) f)) →
      chartSobolevNormVec P.region m 2 (P.expr f) ≤ C * c.alongNorm m x.raw.δ f :=
  Compact.Assemble.patchBoundLocal

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Bound

end
