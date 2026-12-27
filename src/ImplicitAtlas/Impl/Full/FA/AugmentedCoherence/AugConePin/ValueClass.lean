import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.Squares.Boundary
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.BoundaryId.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.LongExact.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.BoundaryOrientation.Basic
import ImplicitAtlas.Impl.Full.FA.RegularMatrixCoefficient.Augmented.Basic
import ImplicitAtlas.Impl.Full.VA.PartialOrientation.Abs.BdStalk.Geometry
import ImplicitAtlas.Impl.Full.VA.AbsoluteIdentification.Basic
import ImplicitAtlas.Specs.Full.GA.OrientationBaseChange
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugConePin.ValueGen

/-!
# The class and the section of a cone cycle
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas ImplicitAtlas.Full
open scoped TensorProduct Classical

set_option synthInstance.maxHeartbeats 40000
set_option maxHeartbeats 100000

namespace ImplicitAtlas.Full.FA.AugmentedCoherence.AugConePin

open ImplicitAtlas.Full.VA
open ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk
open ImplicitAtlas.Impl.Full.VA.PartialOrientation.Abs
open ImplicitAtlas.Full.HA.Impl.LocalExcision (lift_cycle)
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
  (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)
  (φ : VirtualCone A R h)

attribute [local irreducible] virtualBoundaryArrow virtualAbs

/-- The class in `H⁰_vir(K)` of a class of the cone. -/
def absClass (K : KSet X) :
    ((HA.kCone (virtualBoundaryArrow A R h)).obj K).homology 0 →ₗ[R]
      ((virtualAbs A R h).obj K).homology 0 :=
  gClass φ.iso K

theorem absClass_res (K L : KSet X) (hKL : L.1 ⊆ K.1)
    (z : ((HA.kCone (virtualBoundaryArrow A R h)).obj K).homology 0) :
    absClass A R h φ L
        (HomologicalComplex.homologyMap
          ((HA.kCone (virtualBoundaryArrow A R h)).res K L hKL) 0 z) =
      HomologicalComplex.homologyMap ((virtualAbs A R h).res K L hKL) 0
        (absClass A R h φ K z) :=
  gClass_res φ.iso φ.natural K L hKL z

theorem absClass_cancel (K : KSet X) (z : ((virtualAbs A R h).obj K).homology 0) :
    absClass A R h φ K (HomologicalComplex.homologyMap (φ.iso K).hom 0 z) = z :=
  gClass_cancel φ.iso K z

theorem absClass_inv (K : KSet X)
    (z : ((HA.kCone (virtualBoundaryArrow A R h)).obj K).homology 0) :
    HomologicalComplex.homologyMap (φ.iso K).hom 0 (absClass A R h φ K z) = z :=
  gClass_inv φ.iso K z

end ImplicitAtlas.Full.FA.AugmentedCoherence.AugConePin

end
