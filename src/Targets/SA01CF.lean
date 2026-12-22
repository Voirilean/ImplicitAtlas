import ImplicitAtlas.Impl.Full.SA.PullFaces

open CategoryTheory
noncomputable section
namespace ImplicitAtlas.Full.SA
variable {I J : Type} [LinearOrder I] [LinearOrder J]

example (g : I → J) (T : Finset I) (U : Finset J) (h : U.card + 1 = T.card) :
    (∑ a ∈ T, if (T.erase a).image g = U then
      faceSign ℤ T a * pullSign g (T.erase a) else 0) =
    if (T.image g).card = T.card then
      ∑ b ∈ T.image g, if (T.image g).erase b = U then
        pullSign g T * faceSign ℤ (T.image g) b else 0
    else 0 := pullSign_face g T U h

end ImplicitAtlas.Full.SA
end
