import ImplicitAtlas.Impl.Full.EQ.MFWellPosed.Face.Basic
import ImplicitAtlas.Impl.Full.EQ.MFWellPosed.Product.Basic

/-! # Well-definedness of the face and product orientations of MF chains (Pardon, §8.7.1) -/

namespace ImplicitAtlas.Full.EQ.MFWellPosed

/-- The induced orientation of codimension one faces and the product orientation both exist
and are unique. -/
theorem proved : FaceOrientationWellPosed ∧ ProductOrientationWellPosed :=
  ⟨@Face.proved, @Product.proved⟩

end ImplicitAtlas.Full.EQ.MFWellPosed
