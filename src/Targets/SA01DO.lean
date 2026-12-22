import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.SA.RigidCover
import ImplicitAtlas.Specs.Full.SA.FaceCech
import ImplicitAtlas.Specs.Full.SA.RigidOpenCech

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
noncomputable section
namespace ImplicitAtlas.Full.SA

variable {R : Type} [CommRing R] {X : Type} [TopologicalSpace X]

example (F : OpenPresheaf R X) (V : RigidCover X) (S : Finset (RigidIndex X)) :
    (sheafSystem F V).obj S =
      (HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).obj
        (F.obj (op (rigidOpenFace V S))) := sheafSystem_obj F V S
example (F : OpenPresheaf R X) {V W : RigidCover X} (h : V ≤ W) :
    FaceSystem.Hom (sheafSystem F V) (sheafSystem F W) := sheafRefine F h
example (F : OpenPresheaf R X) (V : RigidCover X) :
    (sheafCechFunctor F).obj V = (sheafSystem F V).total := rfl
example (F : OpenPresheaf R X) : sheafCech F = colimit (sheafCechFunctor F) := rfl
example (F : OpenPresheaf R X) (V : RigidCover X) :
    sheafCechIn F V = colimit.ι (sheafCechFunctor F) V := rfl


example (F : OpenPresheaf R X) {V W : RigidCover X} (h : V ≤ W) :
    (sheafCechFunctor F).map (homOfLE h) = (sheafRefine F h).total := rfl

end ImplicitAtlas.Full.SA
end
