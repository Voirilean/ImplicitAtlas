import Mathlib
import ImplicitAtlas.Specs.Full.GA.OrientationExistence
import ImplicitAtlas.Specs.Full.GA.RelativeExtension
import ImplicitAtlas.Specs.Full.GA.BoundaryRestriction
import ImplicitAtlas.Impl.Full.GA.BoundaryExact.DirectStalk
import ImplicitAtlas.Impl.Full.GA.BoundaryExact.ChartTransport
import ImplicitAtlas.Impl.Full.GA.BoundaryExact.BoundaryArrow

open CategoryTheory TopologicalSpace

noncomputable section

namespace ImplicitAtlas.Full.GA

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R]

example {ι : Type} [DecidableEq ι] [CompactSpace X] [T2Space X] {d : ℤ}
    (A : Atlas X ι d) (h : BoundaryRestrictionValid A) (O : OrientationSystem X R)
    (Obd : OrientationSystem ↥A.boundary R) (e : OrientationIdentification A R O)
    (he : CompatibleIdentification A R O e)
    (eb : OrientationIdentification (boundaryAtlas A h) R Obd)
    (heb : CompatibleIdentification (boundaryAtlas A h) R Obd eb) :
    ∃ (ψ : O.openModule.Hom (HA.directOpen (boundaryInclusion A) Obd.openModule))
      (σ : ∀ x : ↥A.boundary,
        HA.openStalk (HA.directOpen (boundaryInclusion A) Obd.openModule) x.val ≃ₗ[R]
          Obd.fiber x)
      (β : ∀ (I : Finset ι) (y' : (boundaryAtlas A h).Regular I),
        chartLine A I ⟨y'.val.val, y'.property⟩ R ≃ₗ[R] chartLine (boundaryAtlas A h) I y' R),
      BoundaryStalkId A Obd σ ∧ BoundaryRestrictionEven A h O Obd e eb ψ σ β ∧
      (∀ x : ↥A.boundary, Function.Bijective ⇑(HA.aroundStalkMap ψ {x.val})) :=
  Impl.BoundaryExact.boundaryArrow A h O Obd e he eb heb

end ImplicitAtlas.Full.GA
end
