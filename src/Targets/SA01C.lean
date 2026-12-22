import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.SA.FaceCech
import ImplicitAtlas.Specs.Full.SA.FacePullback

open CategoryTheory
open scoped DirectSum
noncomputable section
namespace ImplicitAtlas.Full.SA

variable {R : Type} [CommRing R] {I J : Type} [LinearOrder I] [LinearOrder J]

example (g : I → J) (S : Finset I) :
    inversions g S = ((S ×ˢ S).filter (fun ab => ab.1 < ab.2 ∧ g ab.2 < g ab.1)).card := rfl
example (g : I → J) (S : Finset I) : pullSign g S = (-1) ^ inversions g S := rfl

variable {g : I → J} {A : FaceSystem R I} {B : FaceSystem R J} (D : PullDatum g A B)

example (S T : Finset I) (h : S ⊆ T) :
    B.map _ _ (Finset.image_subset_image h) ≫ D.app T = D.app S ≫ A.map S T h :=
  D.naturality S T h
example (p : ℕ) (i : ℤ) (x : B.Column p i) (S : {S : Finset I // S.card = p + 1}) :
    D.column p i x S =
      if e : (S.val.image g).card = p + 1 then
        pullSign g S.val • (D.app S.val).f i (x ⟨S.val.image g, e⟩)
      else 0 := D.column_apply p i x S
example (q : ℤ) (p : ℕ) (x : B.Column p (q - (p : ℤ))) :
    (D.pullback.f q) (DirectSum.lof R ℕ (fun p : ℕ => B.Column p (q - (p : ℤ))) p x) =
      DirectSum.lof R ℕ (fun p : ℕ => A.Column p (q - (p : ℤ))) p
        (D.column p (q - (p : ℤ)) x) := D.pullback_lof q p x
example {A' : FaceSystem R I} {B' : FaceSystem R J} (D' : PullDatum g A' B')
    (u : FaceSystem.Hom A A') (u' : FaceSystem.Hom B B')
    (h : ∀ S : Finset I, D.app S ≫ u.app S = u'.app (S.image g) ≫ D'.app S) :
    u'.total ≫ D'.pullback = D.pullback ≫ u.total := PullDatum.pullback_natural D D' u u' h

end ImplicitAtlas.Full.SA
end
