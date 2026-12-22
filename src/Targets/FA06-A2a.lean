import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.FA.FlowAtlas
import ImplicitAtlas.Specs.Full.FA.CoherentOrientation
import ImplicitAtlas.Specs.Full.FA.BoundaryLifting

namespace ImplicitAtlas.Full.FA

/- Def. 7.5.3 (i)–(ii) (Pardon p. 62): the map f : Δⁿ → Z• and the H-invariant finite subatlas
B ⊆ f*A of a simplex of the resolution, over the pulled-back diagram.  Locked-shape placeholder:
the worker drafts `structure ResolutionAtlasData` in `Specs/Full/FA/ResolutionAtlasData.lean`,
checks it with `check --kind LEAN`, and finishes with this minimal target. -/
example {T Z : SemiBase} (π : SemiMap T Z) : boundaryLifting π ↔ boundaryLifting π := Iff.rfl

end ImplicitAtlas.Full.FA