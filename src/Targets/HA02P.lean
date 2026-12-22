import ImplicitAtlas.Specs.Full.HA.SheafInverseImage

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
noncomputable section
namespace ImplicitAtlas.Full.HA
variable {R X Y : Type} [CommRing R] [TopologicalSpace X] [TopologicalSpace Y]
example (f : C(X,Y)) (F : OpenModule R Y) (U : Opens X) :
    (rawInverseOpen f F).obj U = aroundSections F (f '' U.1) := rfl
example (F : OpenModule R X) : F.Hom (sheafifyOpen F) := toSheafification F
example (f : C(X,Y)) (F : OpenModule R Y) :
    inverseOpen f F = sheafifyOpen (rawInverseOpen f F) := rfl

end ImplicitAtlas.Full.HA
end
