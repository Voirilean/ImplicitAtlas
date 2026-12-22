import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.SA.RigidCover
import ImplicitAtlas.Specs.Full.SA.FaceCech
import ImplicitAtlas.Specs.Full.SA.RigidCechComplexes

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

section Supports
variable [T2Space X]
example (K : KSet X) : (openCompl K : Set X) = (K.1)ᶜ := rfl
example (F : OpenPresheaf R X) (K : KSet X) (V : RigidCover X) (S : Finset (RigidIndex X)) :
    (supportSystem F K V).obj S =
      (HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).obj
        (kernel (F.map (homOfLE (inf_le_left : rigidOpenFace V S ⊓ openCompl K ≤
          rigidOpenFace V S)).op)) := supportSystem_obj F K V S
example (F : OpenPresheaf R X) (K : KSet X) : supportCech F K = colimit (supportCechFunctor F K) :=
  rfl
example (F : OpenPresheaf R X) {K L : KSet X} (h : K ≤ L) : supportCech F K ⟶ supportCech F L :=
  supportMono F h
example (F : OpenPresheaf R X) : compactSupportCech F = colimit (compactSupportFunctor F) := rfl
example (F : OpenPresheaf R X) (K : KSet X) :
    supportCech F K ⟶ compactSupportCech F := compactSupportCechIn F K
end Supports

section KPresheaves
variable [CompactSpace X]
example (F : KPresheaf X) (V : RigidCover X) (S : Finset (RigidIndex X)) :
    (kSystem F V).obj S = F.obj (rigidFace V S) := kSystem_obj F V S
example (F : KPresheaf X) {V W : RigidCover X} (h : V ≤ W) :
    FaceSystem.Hom (kSystem F V) (kSystem F W) := kRefine F h
example (F : KPresheaf X) (V : RigidCover X) : (kCechFunctor F).obj V = (kSystem F V).total := rfl
example (F : KPresheaf X) : kCech F = colimit (kCechFunctor F) := rfl
example (F : KPresheaf X) (V : RigidCover X) : kCechIn F V = colimit.ι (kCechFunctor F) V := rfl
end KPresheaves

end ImplicitAtlas.Full.SA
end
