import Mathlib
import ImplicitAtlas.Specs.Full.GA.OrientationExistence
import ImplicitAtlas.Specs.Full.GA.RelativeExtension
import ImplicitAtlas.Specs.Full.GA.BoundaryRestriction
import ImplicitAtlas.Impl.Full.GA.BoundaryExact.DirectStalk

open CategoryTheory TopologicalSpace

noncomputable section

namespace ImplicitAtlas.Full.GA

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R]

example {ι : Type} [DecidableEq ι] [CompactSpace X] [T2Space X] {d : ℤ}
    (A : Atlas X ι d) (Obd : OrientationSystem ↥A.boundary R) :
    ∃ σ : ∀ x : ↥A.boundary,
        HA.openStalk (HA.directOpen (boundaryInclusion A) Obd.openModule) x.val ≃ₗ[R]
          Obd.fiber x,
      BoundaryStalkId A Obd σ :=
  Impl.BoundaryExact.directStalk A Obd

end ImplicitAtlas.Full.GA
end
