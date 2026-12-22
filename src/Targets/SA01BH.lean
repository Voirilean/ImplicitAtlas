import Mathlib
import ImplicitAtlas.Impl.Full.SA.FaceHorizontal

open CategoryTheory
open scoped DirectSum
noncomputable section
namespace ImplicitAtlas.Full.SA

variable {R : Type} [CommRing R] {I : Type} [LinearOrder I] (A : FaceSystem R I)
example (p : ℕ) (i : ℤ) (x : A.Column p i) :
    A.horizontal (p+1) i (A.horizontal p i x) = 0 := A.horizontal_sq p i x

end ImplicitAtlas.Full.SA
end
