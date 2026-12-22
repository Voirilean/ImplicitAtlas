import ImplicitAtlas.Specs.Full.SA.PullColumns

open CategoryTheory
noncomputable section
namespace ImplicitAtlas.Full.SA
variable {I J : Type} [LinearOrder I] [LinearOrder J]
variable {R : Type} [CommRing R] {g : I → J}
    {A : FaceSystem R I} {B : FaceSystem R J} (D : PullDatum g A B)

example (p : ℕ) (i : ℤ) (x : B.Column p i) (S : {S : Finset I // S.card = p + 1}) :
    D.column p i x S =
      if e : (S.val.image g).card = p + 1 then
        pullSign g S.val • (D.app S.val).f i (x ⟨S.val.image g, e⟩)
      else 0 := D.column_apply p i x S

example (p : ℕ) (i j : ℤ) (x : B.Column p i) :
    D.column p j (B.vertical p i j x) = A.vertical p i j (D.column p i x) := D.column_vertical p i j x

example {A' : FaceSystem R I} {B' : FaceSystem R J} (D' : PullDatum g A' B')
    (u : FaceSystem.Hom A A') (u' : FaceSystem.Hom B B')
    (h : ∀ S : Finset I, D.app S ≫ u.app S = u'.app (S.image g) ≫ D'.app S)
    (p : ℕ) (i : ℤ) (x : B.Column p i) :
    D'.column p i (u'.column p i x) = u.column p i (D.column p i x) := D.column_natural D' u u' h p i x

end ImplicitAtlas.Full.SA
end
