import Mathlib
import ImplicitAtlas.Specs.Full.SA.FaceMorphism

open CategoryTheory
open scoped DirectSum
noncomputable section
namespace ImplicitAtlas.Full.SA

variable {R : Type} [CommRing R] {I : Type} [LinearOrder I] (A : FaceSystem R I)

variable {B C : FaceSystem R I}
example (app : ∀ S, A.obj S ⟶ B.obj S)
    (hn : ∀ S T (h : S ⊆ T), A.map S T h ≫ app T = app S ≫ B.map S T h) :
    FaceSystem.Hom A B := {app := app, naturality := hn}
example (u : FaceSystem.Hom A B) (S T : Finset I) (h : S ⊆ T) :
    A.map S T h ≫ u.app T = u.app S ≫ B.map S T h := u.naturality S T h
example (S : Finset I) : (FaceSystem.Hom.id A).app S = 𝟙 (A.obj S) := rfl
variable (u : FaceSystem.Hom A B)
example (v : FaceSystem.Hom B C) (S : Finset I) :
    (u.comp v).app S = u.app S ≫ v.app S := rfl
example (p : ℕ) (i : ℤ) (x : A.Column p i) (S : {S : Finset I // S.card = p + 1}) :
    u.column p i x S = (u.app S.val).f i (x S) := rfl
example (p : ℕ) (i : ℤ) (x : A.Column p i) :
    u.column (p+1) i (A.horizontal p i x) = B.horizontal p i (u.column p i x) :=
  u.column_horizontal p i x
example (p : ℕ) (i j : ℤ) (x : A.Column p i) :
    u.column p j (A.vertical p i j x) = B.vertical p i j (u.column p i x) :=
  u.column_vertical p i j x

end ImplicitAtlas.Full.SA
end
