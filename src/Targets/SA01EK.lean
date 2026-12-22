import ImplicitAtlas.Impl.Full.SA.PullCompactComposition
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
noncomputable section
namespace ImplicitAtlas.Full.SA
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable [CompactSpace X] [CompactSpace Y] [CompactSpace Z] [T2Space Y] [T2Space Z]

example [T2Space X] (F : KPresheaf X) (V : RigidCover X) :
    PullDatum.IsIdentity (kPullDatum (ContinuousMap.id X) F V) := kPull_identity F V

example (f : C(X,Y)) (g : C(Y,Z)) (F : KPresheaf X) (V : RigidCover Z) :
    PullDatum.IsComposite (kPullDatum f F (rigidPull g V))
      (kPullDatum g (kPush f F) V) (kPullDatum (g.comp f) F V) := kPull_composite f g F V


end ImplicitAtlas.Full.SA
end
