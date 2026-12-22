import ImplicitAtlas.Impl.Full.SA.PullHorizontal

open CategoryTheory
noncomputable section
namespace ImplicitAtlas.Full.SA
variable {I J : Type} [LinearOrder I] [LinearOrder J]
variable {R : Type} [CommRing R] {g : I → J}
    {A : FaceSystem R I} {B : FaceSystem R J} (D : PullDatum g A B)

example (p : ℕ) (i : ℤ) (x : B.Column p i) :
    D.column (p + 1) i (B.horizontal p i x) = A.horizontal p i (D.column p i x) := D.column_horizontal p i x

end ImplicitAtlas.Full.SA
end
