import ImplicitAtlas.Impl.Full.SA.PullSigns

open CategoryTheory
noncomputable section
namespace ImplicitAtlas.Full.SA
variable {I J : Type} [LinearOrder I] [LinearOrder J]

example (g : I → J) {T : Finset I} {a : I} (ha : a ∈ T)
    (hu : ∀ x ∈ T, x ≠ a → g x ≠ g a) :
    pullSign g T = pullSign g (T.erase a) * faceSign ℤ T a *
      (-1 : ℤ) ^ (T.filter (fun x => g x < g a)).card := pullSign_erase g ha hu

example (g : I → J) {T : Finset I} {a b : I} (ha : a ∈ T) (hb : b ∈ T)
    (hab : a < b) (he : g a = g b)
    (hu : ∀ x ∈ T, x ≠ a → x ≠ b → g x ≠ g a) :
    faceSign ℤ T a * pullSign g (T.erase a) +
      faceSign ℤ T b * pullSign g (T.erase b) = 0 := pullSign_pair g ha hb hab he hu

end ImplicitAtlas.Full.SA
end
