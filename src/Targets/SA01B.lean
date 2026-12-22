import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.SA.FaceCech

open CategoryTheory
open scoped DirectSum
noncomputable section
namespace ImplicitAtlas.Full.SA

variable {R : Type} [CommRing R] {I : Type} [LinearOrder I] (A : FaceSystem R I)

example (S T U : Finset I) (h : S ⊆ T) (g : T ⊆ U) :
    A.map S T h ≫ A.map T U g = A.map S U (h.trans g) := A.map_comp S T U h g
example (q : ℤ) (x : A.Cochains q) : A.cechD (q + 1) (A.cechD q x) = 0 := A.cechD_sq q x
example (q : ℤ) : A.total.X q = ModuleCat.of R (⨁ p : ℕ, A.Column p (q - (p : ℤ))) :=
  A.total_X q
example (q : ℤ) : A.total.d q (q + 1) = ModuleCat.ofHom (A.cechD q) := A.total_d q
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
example (q : ℤ) (p : ℕ) (x : A.Column p (q - (p : ℤ))) :
    A.cechD q (DirectSum.lof R ℕ (fun p : ℕ => A.Column p (q - (p : ℤ))) p x) =
      DirectSum.lof R ℕ (fun p : ℕ => A.Column p (q + 1 - (p : ℤ))) (p + 1)
          (A.hStep p (show q - (p : ℤ) = q + 1 - ((p + 1 : ℕ) : ℤ) by omega) x) +
        DirectSum.lof R ℕ (fun p : ℕ => A.Column p (q + 1 - (p : ℤ))) p
          (A.vertical p (q - (p : ℤ)) (q + 1 - (p : ℤ)) x) := A.cechD_lof q p x

variable {B C : FaceSystem R I}
example (u : FaceSystem.Hom A B) (S T : Finset I) (h : S ⊆ T) :
    A.map S T h ≫ u.app T = u.app S ≫ B.map S T h := u.naturality S T h
example (u : FaceSystem.Hom A B) (q : ℤ) (p : ℕ) (x : A.Column p (q - (p : ℤ))) :
    (u.total.f q) (DirectSum.lof R ℕ (fun p : ℕ => A.Column p (q - (p : ℤ))) p x) =
      DirectSum.lof R ℕ (fun p : ℕ => B.Column p (q - (p : ℤ))) p
        (u.column p (q - (p : ℤ)) x) := u.total_lof q p x
example : (FaceSystem.Hom.id A).total = 𝟙 A.total := FaceSystem.Hom.total_id A
example (u : FaceSystem.Hom A B) (v : FaceSystem.Hom B C) :
    (u.comp v).total = u.total ≫ v.total := FaceSystem.Hom.total_comp u v

end ImplicitAtlas.Full.SA
end
