import Mathlib
import ImplicitAtlas.Specs.Full.EL.FloerSectionModels
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Bound.Compact.Core.Assemble

/-!
# Local bound of a periodic section near a point of the compact part (C.4.2)

The sink of the compact-part estimate: near every point of the closure of a patch which lies in
the compact part `|y 1| ≤ cut` (the points on the cut included), the local Sobolev norm of a
periodic section of order `m ≥ 4` is bounded by the norm along the cylinder.  The integer
translation into the covered fundamental domain, the overlap estimate and their assembly are in the
submodules `Core.Shift`, `Core.Overlap` and `Core.Assemble`.
-/

noncomputable section
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL MeasureTheory Filter
open scoped Manifold ContDiff ENNReal Topology

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Bound.Compact.Core

/-- Near every point of the compact part, the patch norm of a periodic section is bounded by its
norm along the cylinder. -/
theorem coreLocalBound :
    ∀ (x : FloerOperatorDatum) (c : FloerNormChoice x.raw) (m : ℕ), 4 ≤ m → m ≤ x.raw.k →
    ∀ (P : FloerPatch x.raw) (y : PlaneCoord), y ∈ closure P.region → |y 1| ≤ c.cut →
      ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ f : FloerAlong x.raw, IsPeriodicAE f → x.raw.IsLocalSobolev m f →
      (∀ b, IsFloerTail m x.raw.δ c.cut (x.raw.tubeExpr b (c.tube b) f)) →
      chartSobolevNormVec (P.region ∩ Metric.ball y r) m 2 (P.expr f) ≤
        C * c.alongNorm m x.raw.δ f :=
  Assemble.coreLocalBoundAssemble

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Bound.Compact.Core

end
