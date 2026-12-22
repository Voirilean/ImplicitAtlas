import Mathlib
import ImplicitAtlas.Specs.Full.GA.BoundaryRestriction

open CategoryTheory TopologicalSpace

noncomputable section

namespace ImplicitAtlas.Full.GA

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R]

example {ι : Type} [DecidableEq ι] [CompactSpace X] [T2Space X] {d : ℤ} (A : Atlas X ι d)
    (Obd : OrientationSystem ↥A.boundary R)
    (σ : ∀ x : ↥A.boundary,
      HA.openStalk (HA.directOpen (boundaryInclusion A) Obd.openModule) x.val ≃ₗ[R] Obd.fiber x) :
    BoundaryStalkId A Obd σ ↔
      ∀ (x : ↥A.boundary) (U : Opens X) (hx : x.val ∈ U),
        ∀ s : (HA.directOpen (boundaryInclusion A) Obd.openModule).obj U,
          ⇑(σ x) (HA.openGerm (HA.directOpen (boundaryInclusion A) Obd.openModule) U x.val hx s)
              = HA.openGerm Obd.openModule
                  ⟨Subtype.val ⁻¹' U.1, U.2.preimage continuous_subtype_val⟩ x hx s :=
  Iff.rfl

example {ι : Type} [DecidableEq ι] [CompactSpace X] [T2Space X] {d : ℤ} (A : Atlas X ι d)
    (h : BoundaryRestrictionValid A) (O : OrientationSystem X R)
    (Obd : OrientationSystem ↥A.boundary R) (e : OrientationIdentification A R O)
    (eb : OrientationIdentification (boundaryAtlas A h) R Obd)
    (ψ : O.openModule.Hom (HA.directOpen (boundaryInclusion A) Obd.openModule))
    (σ : ∀ x : ↥A.boundary,
      HA.openStalk (HA.directOpen (boundaryInclusion A) Obd.openModule) x.val ≃ₗ[R] Obd.fiber x)
    (β : ∀ (I : Finset ι) (y' : (boundaryAtlas A h).Regular I),
      chartLine A I ⟨y'.val.val, y'.property⟩ R ≃ₗ[R] chartLine (boundaryAtlas A h) I y' R) :
    BoundaryRestrictionEven A h O Obd e eb ψ σ β ↔
      ∀ (x : ↥A.boundary) (I : Finset ι) (y' : (boundaryAtlas A h).Regular I)
        (hf : Foot A.transitions ∅ I y'.val.val (A.base x.val))
        (hfb : Foot (boundaryAtlas A h).transitions ∅ I y'.val ((boundaryAtlas A h).base x)),
        ∀ L : ObsLine A.lab I R →ₗ[R] chartLine A I ⟨y'.val.val, y'.property⟩ R,
          ⇑(eb I x y' hfb) (⇑(σ x) (⇑(HA.aroundStalkMap ψ {x.val})
              (⇑(e I x.val ⟨y'.val.val, y'.property⟩ hf).symm L)))
              = (β I y').toLinearMap ∘ₗ L :=
  Iff.rfl

example {ι : Type} [DecidableEq ι] [CompactSpace X] [T2Space X] {d : ℤ} (A : Atlas X ι d)
    (h : BoundaryRestrictionValid A) (O : OrientationSystem X R)
    (Obd : OrientationSystem ↥A.boundary R) (e : OrientationIdentification A R O)
    (he : CompatibleIdentification A R O e)
    (eb : OrientationIdentification (boundaryAtlas A h) R Obd)
    (heb : CompatibleIdentification (boundaryAtlas A h) R Obd eb) :
    RelativeBoundaryExact A h O Obd e he eb heb ↔
      ∃ (φ : (relativeOpen A O).Hom O.openModule)
        (ψ : O.openModule.Hom (HA.directOpen (boundaryInclusion A) Obd.openModule))
        (σ : ∀ x : ↥A.boundary,
          HA.openStalk (HA.directOpen (boundaryInclusion A) Obd.openModule) x.val ≃ₗ[R] Obd.fiber x)
        (β : ∀ (I : Finset ι) (y' : (boundaryAtlas A h).Regular I),
          chartLine A I ⟨y'.val.val, y'.property⟩ R ≃ₗ[R] chartLine (boundaryAtlas A h) I y' R),
        RelativeStalkExact A O Obd φ ψ ∧ RelativeOpenSections A O φ ∧
          RelativeCompactSections A O φ ∧ BoundaryStalkId A Obd σ ∧
          BoundaryRestrictionEven A h O Obd e eb ψ σ β :=
  Iff.rfl

end ImplicitAtlas.Full.GA
end