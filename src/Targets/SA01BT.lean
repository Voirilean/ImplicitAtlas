import Mathlib
import ImplicitAtlas.Specs.Full.SA.FaceTotal

open CategoryTheory
open scoped DirectSum
noncomputable section
namespace ImplicitAtlas.Full.SA

variable {R : Type} [CommRing R] {I : Type} [LinearOrder I] (A : FaceSystem R I)
example (q : ℤ) (x : A.Cochains q) : A.cechD (q + 1) (A.cechD q x) = 0 := A.cechD_sq q x
example (q : ℤ) : A.total.X q = ModuleCat.of R (⨁ p : ℕ, A.Column p (q - (p : ℤ))) :=
  A.total_X q
example (q : ℤ) : A.total.d q (q + 1) = ModuleCat.ofHom (A.cechD q) := A.total_d q
example (q : ℤ) (p : ℕ) (x : A.Column p (q - (p : ℤ))) :
    A.cechD q (DirectSum.lof R ℕ (fun p : ℕ => A.Column p (q - (p : ℤ))) p x) =
      DirectSum.lof R ℕ (fun p : ℕ => A.Column p (q + 1 - (p : ℤ))) (p + 1)
          (A.hStep p (show q - (p : ℤ) = q + 1 - ((p + 1 : ℕ) : ℤ) by omega) x) +
        DirectSum.lof R ℕ (fun p : ℕ => A.Column p (q + 1 - (p : ℤ))) p
          (A.vertical p (q - (p : ℤ)) (q + 1 - (p : ℤ)) x) := A.cechD_lof q p x

example (q : ℤ) : A.total.X q = ModuleCat.of R (A.Cochains q) := rfl

end ImplicitAtlas.Full.SA
end
