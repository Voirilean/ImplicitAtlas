import ImplicitAtlas.Impl.Full.SA.PullTotalComp
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
noncomputable section
namespace ImplicitAtlas.Full.SA
variable {I J L : Type} [LinearOrder I] [LinearOrder J] [LinearOrder L]
variable {R : Type} [CommRing R] {A : FaceSystem R I} {B : FaceSystem R J}
  {C : FaceSystem R L} {a : I → J} {b : J → L}

example (D : PullDatum id A A) (h : D.IsIdentity) :
    D.pullback = 𝟙 A.total := PullDatum.pullback_identity D h

example (D : PullDatum a A B) (E : PullDatum b B C)
    (H : PullDatum (b ∘ a) A C) (h : D.IsComposite E H) :
    E.pullback ≫ D.pullback = H.pullback := PullDatum.pullback_composite D E H h


end ImplicitAtlas.Full.SA
end
