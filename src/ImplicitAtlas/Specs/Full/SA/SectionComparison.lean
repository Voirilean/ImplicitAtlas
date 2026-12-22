import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import VirtualFundamentalClass.Specs.VirtualFundamentalClass
import ImplicitAtlas.Specs.Full.SA.DerivedVirtualClass
import ImplicitAtlas.Specs.Full.SA.SectionEuler
import ImplicitAtlas.Specs.Full.SA.NeighborhoodShadow
import ImplicitAtlas.Specs.Full.SA.SectionComparisonCore
import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement

/-!
# Card SA08: Pardon §5.3–5.4 and roadmap §7 — section virtual class, perturbation neighbourhood class and ambient class comparison

This is the SA-group sink (parent card SA08).  It defines nothing of its own: it imports the two
child-card specification files, both already in the namespace `ImplicitAtlas.Full.SA`,

* `ImplicitAtlas.Specs.Full.SA.SectionComparisonCore` (SA08A): `SectionAgreement` — the locked
  target of this card, read as "the rational Steenrod class `z` of the zero locus of the section
  `s`, lifted from the actual virtual class of SA05, casts a window shadow `v` that realises the
  virtual fundamental class, is the only local class doing so, and has the ambient class of every
  realising class" — together with `SectionModelComparison`, `SectionComparisonStatement` (for
  every admissible section atlas), `orientationClass` and `KernelSignIdentification`;
* `ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement` (SA08B): the transparent
  parameter-free proposition `SteenrodAndComparison : Prop`, the right-nested conjunction
  `SteenrodModelStatement ∧ DerivedDualityStatement ∧ VirtualClassLiftStatement ∧
  LiftedInvarianceStatement ∧ SectionEulerSummary ∧ NeighborhoodShadowSummary`, where
  `NeighborhoodShadowSummary := NeighborhoodShadowStatement ∧ SectionComparisonSummary ∧
  KernelSignSummary`.

Because both files live in `ImplicitAtlas.Full.SA`, every name above is already visible in that
namespace through this import alone, so no `export` is needed or issued.  The locked target of
this card imports only this file among the SA specifications and closes by `Iff.rfl`.
-/

noncomputable section
namespace ImplicitAtlas.Full.SA

open Bundle
open scoped Manifold ContDiff

end ImplicitAtlas.Full.SA
end
