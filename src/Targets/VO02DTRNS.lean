import Mathlib
import ImplicitAtlas.Specs.Full.GA.OrientationExistence
import ImplicitAtlas.Specs.Full.GA.RelativeExtension
import ImplicitAtlas.Specs.Full.GA.BoundaryRestriction
import ImplicitAtlas.Impl.Full.GA.BoundaryExact.EdgeOrbit
import ImplicitAtlas.Impl.Full.GA.BoundaryExact.EdgeModel
import ImplicitAtlas.Impl.Full.GA.BoundaryExact.EdgeExcision
import ImplicitAtlas.Impl.Full.GA.BoundaryExact.EdgePointCross
import ImplicitAtlas.Impl.Full.GA.BoundaryExact.EdgeExtension

open CategoryTheory TopologicalSpace
open scoped TensorProduct
noncomputable section
namespace ImplicitAtlas.Full.GA
namespace Impl.BoundaryExact
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 2000000
variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R]

example {ι : Type} [DecidableEq ι] [CompactSpace X] [T2Space X] {d : ℤ}
    (A : Atlas X ι d) (h : BoundaryRestrictionValid A)
    (I J : Finset ι) (hIJ : I ⊆ J)
    (y : (boundaryAtlas A h).Regular I) (z : (boundaryAtlas A h).Regular J)
    (r : Foot (boundaryAtlas A h).transitions I J z.val y.val)
    (c : NormalModel A I J ⟨y.val.val, y.property⟩ ⟨z.val.val, z.property⟩)
    (u : NormalProductLaws A R) (ub : NormalProductLaws (boundaryAtlas A h) R)
    (rA : Foot A.transitions I J z.val.val y.val.val) :
    ∃ cb : NormalModel (boundaryAtlas A h) I J y z,
      ∀ f : ObsLine A.lab I R →ₗ[R] chartLine A I ⟨y.val.val, y.property⟩ R,
      (edgeLine A h R J z).toLinearMap ∘ₗ
        normalExtension A R u I J hIJ ⟨y.val.val, y.property⟩ ⟨z.val.val, z.property⟩ rA c f =
      normalExtension (boundaryAtlas A h) R ub I J hIJ y z r cb
        ((edgeLine A h R I y).toLinearMap ∘ₗ f) :=
  extensionSquare A h I J hIJ y z r c u ub rA

end Impl.BoundaryExact
end ImplicitAtlas.Full.GA
end
