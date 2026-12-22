import Mathlib
import ImplicitAtlas.Specs.Full.GA.OrientationExistence

open CategoryTheory TopologicalSpace

noncomputable section

namespace ImplicitAtlas.Full.GA

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R]

example {ι : Type} [DecidableEq ι] [CompactSpace X] [T2Space X] {d : ℤ} (A : Atlas X ι d) :
    OrientationExists A R ↔
      (UnitsAt A.lab R → LocallyOrientable A → ∃ O : OrientationSystem X R, IsOrientation A R O) :=
  Iff.rfl

example {ι : Type} [DecidableEq ι] [CompactSpace X] [T2Space X] {d : ℤ} (A : Atlas X ι d)
    (h : BoundaryRestrictionValid A) :
    BoundaryOrientationExists A R h ↔
      (OrientationExists A R → LocallyOrientable (boundaryAtlas A h) →
        ∃ Obd : OrientationSystem ↥A.boundary R, IsOrientation (boundaryAtlas A h) R Obd) :=
  Iff.rfl

end ImplicitAtlas.Full.GA
end