import ImplicitAtlas.Specs.Full.SA.RigidProperPullback
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
noncomputable section
namespace ImplicitAtlas.Full.SA
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {R : Type} [CommRing R] [T2Space X] [T2Space Y]
variable (f : C(X,Y)) (hf : IsProperMap f) (F : OpenPresheaf R X)

example (f : C(X,Y)) (hf : IsProperMap f) (F : OpenPresheaf R X) :
    compactSupportCech (pushforward f F) ⟶ compactSupportCech F := compactSupportPull f hf F

example (K : KSet Y) :
    compactSupportCechIn (pushforward f F) K ≫ compactSupportPull f hf F =
      supportPull f hf F K ≫ compactSupportCechIn F (supportInverse f hf K) := compactSupportPull_ι f hf F K


end ImplicitAtlas.Full.SA
end
