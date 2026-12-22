import ImplicitAtlas.Impl.Full.SA.PullOpenComposition
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
noncomputable section
namespace ImplicitAtlas.Full.SA
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {R : Type} [CommRing R]

example (F : OpenPresheaf R X) (V : RigidCover X) :
    PullDatum.IsIdentity (sheafPullDatum (ContinuousMap.id X) F V) := sheafPull_identity F V

example (f : C(X,Y)) (g : C(Y,Z)) (F : OpenPresheaf R X) (V : RigidCover Z) :
    PullDatum.IsComposite (sheafPullDatum f F (rigidPull g V))
      (sheafPullDatum g (pushforward f F) V) (sheafPullDatum (g.comp f) F V) := sheafPull_composite f g F V


end ImplicitAtlas.Full.SA
end
