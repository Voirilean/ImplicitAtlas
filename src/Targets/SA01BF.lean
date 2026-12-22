import Mathlib
import ImplicitAtlas.Specs.Full.SA.FaceColumns

open CategoryTheory
open scoped DirectSum
noncomputable section
namespace ImplicitAtlas.Full.SA

variable {R : Type} [CommRing R] {I : Type} [LinearOrder I] (A : FaceSystem R I)

example (obj : Finset I → CochainComplex (ModuleCat.{0} R) ℤ)
    (map : ∀ S T : Finset I, S ⊆ T → (obj S ⟶ obj T))
    (hid : ∀ S, map S S (Finset.Subset.refl S) = 𝟙 (obj S))
    (hcomp : ∀ S T U (h : S ⊆ T) (g : T ⊆ U), map S T h ≫ map T U g = map S U (h.trans g)) :
    FaceSystem R I := {obj := obj, map := map, map_id := hid, map_comp := hcomp}
example (S : Finset I) : A.map S S (Finset.Subset.refl S) = 𝟙 (A.obj S) := A.map_id S
example (S T U : Finset I) (h : S ⊆ T) (g : T ⊆ U) :
    A.map S T h ≫ A.map T U g = A.map S U (h.trans g) := A.map_comp S T U h g
example (p : ℕ) (i : ℤ) : A.Column p i =
    ((T : {T : Finset I // T.card = p+1}) → (A.obj T.val).X i) := rfl
example (p : ℕ) (i : ℤ) : A.hStep p (rfl : i = i) = A.horizontal p i := rfl
example (p : ℕ) (i : ℤ) (x : A.Column p i) (T : {T : Finset I // T.card = p + 1 + 1}) :
    A.horizontal p i x T = ∑ a : ↥T.val,
      ((-1 : R) ^ (T.val.filter (fun b => b < a.val)).card) •
        (A.map (T.val.erase a.val) T.val (Finset.erase_subset _ _)).f i
          (x ⟨T.val.erase a.val, by
            rw [Finset.card_erase_of_mem a.property, T.property]; rfl⟩) :=
  A.horizontal_apply p i x T
example (p : ℕ) (i j : ℤ) (x : A.Column p i) (T : {T : Finset I // T.card = p + 1}) :
    A.vertical p i j x T = ((-1 : R) ^ p) • (A.obj T.val).d i j (x T) :=
  A.vertical_apply p i j x T

example (p : ℕ) (i j k : ℤ) (x : A.Column p i) :
    A.vertical p j k (A.vertical p i j x) = 0 := A.vertical_sq p i j k x
example (p : ℕ) (i j : ℤ) (x : A.Column p i) :
    A.vertical (p+1) i j (A.horizontal p i x) +
      A.horizontal p j (A.vertical p i j x) = 0 := A.mixed p i j x

end ImplicitAtlas.Full.SA
end
