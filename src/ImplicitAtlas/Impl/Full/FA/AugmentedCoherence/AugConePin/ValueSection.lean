import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.Squares.Boundary
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.Squares.Points
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.BoundaryId.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.LongExact.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.BoundaryOrientation.Basic
import ImplicitAtlas.Impl.Full.FA.RegularMatrixCoefficient.Augmented.Basic
import ImplicitAtlas.Impl.Full.VA.PartialOrientation.Abs.BdStalk.Geometry
import ImplicitAtlas.Impl.Full.VA.AbsoluteIdentification.Basic
import ImplicitAtlas.Specs.Full.GA.OrientationBaseChange
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugConePin.ValueClass

/-!
# The section of a cone cycle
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

variable (O : GA.OrientationSystem X R) (u : GA.NormalProductLaws A R)
  (e : GA.OrientationIdentification A R O)
  (ja : HA.KArrow (HA.degreeZero (virtualAbs A R h)) (orientationComplex O ∅))
  (W : ((HA.kCone (virtualBoundaryArrow A R h)).obj ⟨Set.univ, isCompact_univ⟩).cycles 0)

/-- The section of `o_X` given by the class of `W`. -/
def coneSection : (orientationSections O ∅).obj ⟨Set.univ, isCompact_univ⟩ :=
  zerothMap ja ⟨Set.univ, isCompact_univ⟩
    (absClass A R h φ ⟨Set.univ, isCompact_univ⟩
      (((HA.kCone (virtualBoundaryArrow A R h)).obj ⟨Set.univ, isCompact_univ⟩).homologyπ 0 W))

theorem valueAt_coneSection (x : X)
    (Wx : ((HA.kCone (virtualBoundaryArrow A R h)).obj (pointK x)).cycles 0)
    (hres : HomologicalComplex.homologyMap
          ((HA.kCone (virtualBoundaryArrow A R h)).res ⟨Set.univ, isCompact_univ⟩ (pointK x)
            (Set.subset_univ _)) 0
          (((HA.kCone (virtualBoundaryArrow A R h)).obj ⟨Set.univ, isCompact_univ⟩).homologyπ
            0 W) =
        ((HA.kCone (virtualBoundaryArrow A R h)).obj (pointK x)).homologyπ 0 Wx) :
    valueAt O ∅ ⟨Set.univ, isCompact_univ⟩ x (Set.mem_univ x) (coneSection A R h φ O ja W) =
      valueAt O ∅ (pointK x) x (Set.mem_singleton x)
        (zerothMap ja (pointK x) (absClass A R h φ (pointK x)
          (((HA.kCone (virtualBoundaryArrow A R h)).obj (pointK x)).homologyπ 0 Wx))) :=
  valueAt_gClass φ.iso φ.natural O ja ⟨Set.univ, isCompact_univ⟩ (pointK x)
    (Set.subset_univ _) x (Set.mem_singleton x) _ _ hres

/-- The degree of the boundary slice chains. -/
theorem chainDeg_one (I : Finset ι) (y : GA.BoundaryRegular A I) :
    (chainIndex (chainShift A)).f
        (GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I)) = 1 ∧
      (chainIndex (chainShift A)).f
        (GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I) + 1) = 0 := by
  have hreg : 1 ≤ GA.regDim A I := by
    have := (A.regular_dimension I y.val.val y.val.property).2 y.property
    unfold GA.regDim
    omega
  have hN := Pair.Squares.chainDeg_zero A I y.val
  have hM1 : (chainIndex (chainShift A)).f
      (GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I) + 1) = 0 := by
    have e1 : GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I) + 1 =
        GA.regDim A I + GA.dimE A.lab (Finset.univ \ I) := by
      omega
    rw [e1]
    exact hN
  refine ⟨?_, hM1⟩
  change chainShift A -
    ((GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I) + 1 : ℕ) : ℤ) = 0 at hM1
  change chainShift A - ((GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I) : ℕ) : ℤ) = 1
  omega

end ImplicitAtlas.Full.FA.AugmentedCoherence.AugConePin

end
