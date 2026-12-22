import ImplicitAtlas.Specs.Full.HA.LocalCoefficientOperations

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
noncomputable section
namespace ImplicitAtlas.Full.HA
variable {R X Y : Type} [CommRing R] [TopologicalSpace X] [TopologicalSpace Y]
example (F : OpenModule R X) (U : Opens X) : OpenModule R U := restrictOpen F U
example (F : OpenModule R X) : Prop := LocallyConstantModule F
example (F G : OpenModule R X) : tensorOpen F G = sheafifyOpen (rawTensorOpen F G) := rfl
example (F : OpenModule R X) : OpenModule R X := dualOpen F

end ImplicitAtlas.Full.HA
end
