import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.GA.OrientationSystem
import ImplicitAtlas.Specs.Full.GA.StabilizerOrientation
import ImplicitAtlas.Specs.Full.GA.OrientationDescent

/-!
# Existence of the virtual orientation sheaf (Pardon, Definition 4.1.2–4.1.3, Convention 4.0.1)

`OrientationExists A R` asserts that, over a ring `R` in which the orders of all stabilizer
groups are invertible (`UnitsAt A.lab R`, Convention 4.0.1), a locally orientable implicit atlas
`A` with boundary (Definition 4.1.2, GA06 `LocallyOrientable`) admits a virtual orientation
sheaf `o_{X,A}` (Definition 4.1.3), i.e. an `OrientationSystem X R` (VO01) satisfying
`IsOrientation A R O`.  No particular `o_X` is fixed by this file: existence is only asserted.
`BoundaryOrientationExists` is Definition 4.1.3 applied to the boundary atlas `boundaryAtlas A h`
(Definition 3.2.3, GA05).
-/

noncomputable section

namespace ImplicitAtlas.Full.GA

open CategoryTheory TopologicalSpace

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R]
variable {ι : Type} [DecidableEq ι] [CompactSpace X] [T2Space X] {d : ℤ}

/-- Pardon, Definition 4.1.3 together with Convention 4.0.1: for a space `X` with finite
implicit atlas `A` with boundary which is locally orientable (Definition 4.1.2), there exists a
sheaf `o_{X,A}` on `X` (locally isomorphic to the constant sheaf `R`) equipped with
`Γ_I`-equivariant isomorphisms `ψ*_{∅I} o_{X,A} ≅ o_{X^{reg}_I} ⊗ o^∨_{E_I}` compatible with the
maps `ψ_{IJ}`; this is `∃ O, IsOrientation A R O` (VO01). -/
def OrientationExists (A : Atlas X ι d) (R : Type) [CommRing R] : Prop :=
  UnitsAt A.lab R → LocallyOrientable A → ∃ O : OrientationSystem X R, IsOrientation A R O

/-- Definition 4.1.3 applied to the boundary: the boundary atlas `boundaryAtlas A h`
(Definition 3.2.3) inherits `UnitsAt` from `A` (same labels), so the virtual orientation sheaf
`o_{∂X}` exists as soon as the atlas on `X` is orientable and its restriction to `∂X` is
locally orientable. -/
def BoundaryOrientationExists (A : Atlas X ι d) (R : Type) [CommRing R]
    (h : BoundaryRestrictionValid A) : Prop :=
  OrientationExists A R → LocallyOrientable (boundaryAtlas A h) →
    ∃ Obd : OrientationSystem ↥A.boundary R, IsOrientation (boundaryAtlas A h) R Obd

end ImplicitAtlas.Full.GA
end
