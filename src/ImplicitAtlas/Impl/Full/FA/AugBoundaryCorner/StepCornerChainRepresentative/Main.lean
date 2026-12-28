import ImplicitAtlas.Specs.Full.FA.AugCornerStepChainParts
import ImplicitAtlas.Impl.Full.FA.AugBoundaryStratum.Orient
import ImplicitAtlas.Impl.Full.VA.AbsoluteIdentification.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.BoundaryOrientation.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.LongExact.Basic
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugConePin.ValueBoundary

/-!
# Upper boundary slice representatives

For a locally orientable atlas `A` over a ring `R` with units `h`, a local cone cycle `Wx` at `x`
and a boundary regular point `y` over `x`, there exist boundary data `(hM, a, W')` representing
the class of `Wx` with first component the boundary vertex of `a`, and slice cycles `ζ` realizing
`a` along any pair of observation lines.  This is Pardon §4.3 (4.3.1)–(4.3.4) at a boundary point,
in the local form needed for the corner value step.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas ImplicitAtlas.Full
open scoped TensorProduct Classical DirectSum

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCornerChainRepresentative

open ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.FA
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerStepParts
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerStepCornerParts
open ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk
open ImplicitAtlas.Impl.Full.VA.PartialOrientation.Abs
open ImplicitAtlas.Full.HA.Impl.LocalExcision (lift_cycle)
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugConePin

/-- Local boundary slice representatives of a cone homology class. -/
private theorem exists_boundary_local
    {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
    (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)
    (φ : VirtualCone A R h) (O : GA.OrientationSystem X R)
    (u : GA.NormalProductLaws A R) (e : GA.OrientationIdentification A R O)
    (ja : HA.KArrow (HA.degreeZero (virtualAbs A R h)) (orientationComplex O ∅))
    (he : GA.CompatibleIdentification A R O e) (hlo : GA.LocallyOrientable A)
    (hja : IsAbsoluteOrientationIdentification A R h O u e ja)
    (x : X) (η : ((HA.cone ((virtualBoundaryArrow A R h).app (pointK x))).homology 0))
    (I : Finset ι) (y : GA.BoundaryRegular A I)
    (p : GA.Foot A.transitions ∅ I y.val.val (A.base x)) :
    ∃ (hM : (chainIndex (chainShift A)).f
        (GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I)) = 1)
      (a : (boundarySliceChains A R I (pointK x)).X
        (GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I)))
      (Wx : (HA.cone ((virtualBoundaryArrow A R h).app (pointK x))).cycles 0),
      (((HA.cone ((virtualBoundaryArrow A R h).app (pointK x))).iCycles 0).hom Wx).1 =
        ((HA.vertexIncl (bdDiagram A R h (pointK x)) I).f (0 + 1)).hom
          (((boundaryChains A R I I (pointK x)).extendXIso (chainIndex (chainShift A)) hM).inv.hom
            (((boundarySliceChainMap A R I (pointK x)).f _).hom a)) ∧
      η = ((HA.cone ((virtualBoundaryArrow A R h).app (pointK x))).homologyπ 0).hom Wx ∧
      ∀ (w : GA.ObsLine A.lab I R) (v : GA.ObsLine A.lab (Finset.univ \ I) R),
        ∃ ζ : (boundarySlicePair A R I y).cycles
            (GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I)),
          ((boundarySlicePair A R I y).iCycles
              (GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I))).hom ζ =
            ((evalChains A.lab Finset.univ _ (boundarySliceChainAct A R I (pointK x))
                (obsCross A R u I w v) ≫
              toPoint (boundarySliceSupport A I (pointK x)) (y, 0)
                (boundarySlice_point_mem A I (pointK x) x (Set.mem_singleton x) y p)).f
                (GA.regDim A I - 1 + GA.dimE A.lab (Finset.univ \ I))).hom a := by
  have hx : x ∈ A.boundary :=
    (A.compatible.2.2.2.2.2.2 ∅ I y.val.val (A.base x) p).1 y.property
  have hyI : x ∈ A.regularImage I := ⟨y.val.val, y.val.property, p⟩
  have hv := Pair.Squares.vertex_bijective A R h O hlo u e he ja hja I x hyI
  obtain ⟨hM, hM1⟩ := chainDeg_one A I y
  let res : ((HA.cone ((virtualBoundaryArrow A R h).app (pointK x))).homology 0) := η
  obtain ⟨w0, hw⟩ := hv.2 (absClass A R h φ (pointK x) res)
  obtain ⟨a, b, zP, ha, hzP, hπ⟩ :=
    Pair.Squares.representative A R h hlo I x hx _ hM hM1 w0
  let zv := HomologicalComplex.cyclesMap (HA.vertexIncl (absDiagram A R h (pointK x)) I) 0 zP
  let Wx := HomologicalComplex.cyclesMap (φ.iso (pointK x)).hom 0 zv
  refine ⟨hM, a, Wx, ?_, ?_, ?_⟩
  · have h1 : ((HA.cone ((virtualBoundaryArrow A R h).app (pointK x))).iCycles 0) Wx =
        (φ.iso (pointK x)).hom.f 0 ((HA.vertexIncl (absDiagram A R h (pointK x)) I).f 0
          (((partialAbs A R I I).obj (pointK x)).iCycles 0 zP)) :=
      (LongExact.iCycles_map (φ.iso (pointK x)).hom 0 zv).trans
        (congrArg _ (LongExact.iCycles_map _ 0 zP))
    have h2 := h1.trans ((congrArg (fun t => (φ.iso (pointK x)).hom.f 0
      ((HA.vertexIncl (absDiagram A R h (pointK x)) I).f 0 t)) hzP).trans
        (φ.vertex I (pointK x) 0 _ _))
    exact congrArg Prod.fst h2
  · have h1 : (HA.cone ((virtualBoundaryArrow A R h).app (pointK x))).homologyπ 0 Wx =
        HomologicalComplex.homologyMap (φ.iso (pointK x)).hom 0
          (absClass A R h φ (pointK x) res) := by
      refine (LongExact.map_π (φ.iso (pointK x)).hom 0 zv).symm.trans (congrArg _ ?_)
      refine (LongExact.map_π (HA.vertexIncl (absDiagram A R h (pointK x)) I) 0 zP).symm.trans ?_
      exact (congrArg _ hπ).trans hw
    exact (h1.trans (absClass_inv A R h φ (pointK x) res)).symm
  · intro w v
    let fx := evalChains A.lab Finset.univ _ (boundarySliceChainAct A R I (pointK x))
        (obsCross A R u I w v) ≫
      toPoint (boundarySliceSupport A I (pointK x)) (y, 0)
        (boundarySlice_point_mem A I (pointK x) x (Set.mem_singleton x) y p)
    exact lift_cycle (boundarySlicePair A R I y) _ (fx.f _ a) (DiagPoint.map_cycle _ _ fx a ha)

theorem proved : ImplicitAtlas.Full.FA.AugmentedCoherence.CornerStepCornerParts.UpperSliceRepresentativeStatement := by
  intro c t s0 s1 u hlt hs1 hs0 p hx_lt u1 W1 I y0 p1 w v
  set A := closedA c.data t hs1 with hA
  set x : ↥(VA.closedStratum (c.subB.atlas t u).baseStrata ⟨s1, hs1⟩) :=
    closedPt c t hs1 p (hx_lt.le.trans hlt.le)
  set y : GA.BoundaryRegular A I :=
    inclBd (c.subB.atlas t u) (c.data.valid t u) ⟨s0, hs0⟩ ⟨s1, hs1⟩ hlt I y0
  have hlo : GA.LocallyOrientable A :=
    ImplicitAtlas.Full.FA.AugBoundaryStratum.locallyOrientable_closedA c t hs1
  obtain ⟨O, hO⟩ :=
    ImplicitAtlas.Impl.Full.XP.TerminalAtlas.BoundaryOrientation.existsOrientation_of_locallyOrientable
      (cornerIndex c.F.toFlowCategoryDiagram c.subB.index t u) _ _ A c.R hlo
  obtain ⟨e, he⟩ := hO
  obtain ⟨-, ja, hja, -⟩ :=
    ImplicitAtlas.Impl.Full.VA.AbsoluteIdentification.proved _ _ _ A c.R (c.data.units t u) O hlo u1 e he
  let φ : VirtualCone A c.R (c.data.units t u) :=
    LongExact.cone_data A c.R (c.data.units t u)
  obtain ⟨hM, a, Wx, hWx, hη, hζ⟩ :=
    exists_boundary_local A c.R (c.data.units t u) φ O u1 e ja he hlo hja x
      (((HA.cone ((virtualBoundaryArrow A c.R (c.data.units t u)).app (pointK x))).homologyπ 0).hom W1)
      I y p1
  obtain ⟨ζ, hζ'⟩ := hζ w v
  exact ⟨ζ, hM, a, Wx, hWx, hη, hζ'⟩

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.StepCornerChainRepresentative
