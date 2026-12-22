import Mathlib
import ImplicitAtlas.Specs.Full.GA.RelativeExtension

open CategoryTheory TopologicalSpace

noncomputable section

namespace ImplicitAtlas.Full.GA

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R]

example {ι : Type} [DecidableEq ι] [CompactSpace X] [T2Space X] {d : ℤ} (A : Atlas X ι d)
    (O : OrientationSystem X R) :
    relativeOpen A O =
      HA.extensionByZero (interiorInclusion A) (interiorInclusion_isOpenEmbedding A)
        (interiorOpen A O) := rfl

example {ι : Type} [DecidableEq ι] [CompactSpace X] [T2Space X] {d : ℤ} (A : Atlas X ι d)
    (O : OrientationSystem X R) (φ : (relativeOpen A O).Hom O.openModule) :
    RelativeOpenSections A O φ ↔
      (∀ U : Opens X, ∀ a : (relativeOpen A O).obj U, IsRelativeSection O A.boundary U.1
          (fun x : ↥U.1 => HA.openGerm O.openModule U x.val x.property (φ.app (Opposite.op U) a)))
      ∧ ∀ U : Opens X, ∀ s : ∀ x : ↥U.1, O.fiber x.val,
        IsRelativeSection O A.boundary U.1 s →
        ∃ a : (relativeOpen A O).obj U, ∀ x : ↥U.1,
          HA.openGerm O.openModule U x.val x.property (φ.app (Opposite.op U) a) = s x :=
  Iff.rfl

example {ι : Type} [DecidableEq ι] [CompactSpace X] [T2Space X] {d : ℤ} (A : Atlas X ι d)
    (O : OrientationSystem X R) (Obd : OrientationSystem ↥A.boundary R)
    (φ : (relativeOpen A O).Hom O.openModule)
    (ψ : O.openModule.Hom (HA.directOpen (boundaryInclusion A) Obd.openModule)) :
    RelativeStalkExact A O Obd φ ψ ↔
      ∀ x : X, Function.Injective ⇑(HA.aroundStalkMap φ {x})
        ∧ Function.Exact ⇑(HA.aroundStalkMap φ {x}) ⇑(HA.aroundStalkMap ψ {x})
        ∧ Function.Surjective ⇑(HA.aroundStalkMap ψ {x}) :=
  Iff.rfl

end ImplicitAtlas.Full.GA
end