import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.SA.RigidCover
import ImplicitAtlas.Specs.Full.SA.FaceCech
import ImplicitAtlas.Specs.Full.SA.RigidKCech

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
noncomputable section
namespace ImplicitAtlas.Full.SA

variable {R : Type} [CommRing R] {X : Type} [TopologicalSpace X]

section KPresheaves
variable [CompactSpace X]
example (F : KPresheaf X) (V : RigidCover X) (S : Finset (RigidIndex X)) :
    (kSystem F V).obj S = F.obj (rigidFace V S) := kSystem_obj F V S
example (F : KPresheaf X) {V W : RigidCover X} (h : V ≤ W) :
    FaceSystem.Hom (kSystem F V) (kSystem F W) := kRefine F h
example (F : KPresheaf X) (V : RigidCover X) : (kCechFunctor F).obj V = (kSystem F V).total := rfl
example (F : KPresheaf X) : kCech F = colimit (kCechFunctor F) := rfl
example (F : KPresheaf X) (V : RigidCover X) : kCechIn F V = colimit.ι (kCechFunctor F) V := rfl

example (F : KPresheaf X) {V W : RigidCover X} (h : V ≤ W) :
    (kCechFunctor F).map (homOfLE h) = (kRefine F h).total := rfl
end KPresheaves

end ImplicitAtlas.Full.SA
end
