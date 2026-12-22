import ImplicitAtlas.Impl.Full.SA.PullOrientationComp
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
noncomputable section
namespace ImplicitAtlas.Full.SA
variable {I J L : Type} [LinearOrder I] [LinearOrder J] [LinearOrder L]

example (S : Finset I) : pullSign id S = 1 := pullSign_identity S

example (a : I → J) (b : J → L) (S : Finset I)
    (h : Set.InjOn (b ∘ a) (S : Set I)) :
    pullSign (b ∘ a) S = pullSign a S * pullSign b (S.image a) := pullSign_composite a b S h


end ImplicitAtlas.Full.SA
end
