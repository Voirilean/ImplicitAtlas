import Mathlib
import ImplicitAtlas.Specs.Full.GA.OrientationExistence
import ImplicitAtlas.Specs.Full.GA.RelativeExtension
import ImplicitAtlas.Specs.Full.GA.BoundaryRestriction
import ImplicitAtlas.Impl.Full.GA.BoundaryExact.OpenSections
import ImplicitAtlas.Impl.Full.GA.BoundaryExact.CompactSections

open CategoryTheory TopologicalSpace

noncomputable section

namespace ImplicitAtlas.Full.GA

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R]

example {ι : Type} [DecidableEq ι] [CompactSpace X] [T2Space X] {d : ℤ}
    (A : Atlas X ι d) (O : OrientationSystem X R) :
    ∃ φ : (relativeOpen A O).Hom O.openModule,
      RelativeOpenSections A O φ ∧
      (∀ x : X, x ∉ A.boundary → Function.Bijective ⇑(HA.aroundStalkMap φ {x})) ∧
      RelativeCompactSections A O φ :=
  Impl.BoundaryExact.compactSections A O

end ImplicitAtlas.Full.GA
end
