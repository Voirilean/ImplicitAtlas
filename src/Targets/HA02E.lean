import ImplicitAtlas.Specs.Full.HA.OpenExtensionByZero

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
noncomputable section
namespace ImplicitAtlas.Full.HA
variable {R X Y : Type} [CommRing R] [TopologicalSpace X] [TopologicalSpace Y]
example (j : C(X,Y)) (hj : Topology.IsOpenEmbedding j) (F : OpenModule R X) :
    (extensionByZero j hj F).Hom (directOpen j F) := extensionInclusion j hj F
example (j : C(X,Y)) (F : OpenModule R X) (U : Opens Y) (s : (directOpen j F).obj U) :
    Prop := zeroNearOutside j F U s

end ImplicitAtlas.Full.HA
end
