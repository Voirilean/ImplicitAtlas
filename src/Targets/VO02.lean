import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.GA.StabilizerOrientation
import ImplicitAtlas.Specs.Full.GA.OrientationDescent
import ImplicitAtlas.Specs.Full.GA.RelativeVirtualOrientation
noncomputable section
namespace ImplicitAtlas.Full.GA
variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R]
example {ι : Type} [DecidableEq ι] [CompactSpace X] [T2Space X] {d : ℤ}
    (A : Atlas X ι d) : OrientationExists A R ↔
      (UnitsAt A.lab R → LocallyOrientable A → ∃ O : OrientationSystem X R, IsOrientation A R O) := Iff.rfl
end ImplicitAtlas.Full.GA
end
