import ImplicitAtlas.Specs.Full.HF.CappedGeometrySplit
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.SphereTriangle.SphereImage
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.SphereTriangle.TriangleChart

/-!
# Entry point for `XT3_HF_CAP_SPHERE_TRIANGLE`

Proves `ImplicitAtlas.Full.HF.CappedGeometrySplit.SphereTriangleStep` (Pardon Defs. 10.1.1,
10.2.1 & App. C.1, pp. 101–102, 160): for every topological space `X`,
`SphereImageStatement X ∧ TriangleStatement X`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.SphereTriangle.Basic

open ImplicitAtlas.Full.HF.CappedGeometrySplit
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.SphereTriangle.SphereImage
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.SphereTriangle.TriangleChart

/-- Spherical Hurewicz image and triangular cap comparison for arbitrary topological spaces. -/
theorem proved : SphereTriangleStep :=
  fun X _ => ⟨sphereImage_proved X, triangleStatement_proved X⟩

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.SphereTriangle.Basic

end
